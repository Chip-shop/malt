//! Linux process groups. Keep the group leader waitable until after killpg
//! so even a leader which exits early cannot have its PID reused.
use std::{
    cell::RefCell,
    fs::File,
    io::{self, Read, Seek},
    os::unix::process::{CommandExt, ExitStatusExt},
    process::{Child, Command, ExitStatus, Stdio},
    sync::{
        Arc, OnceLock,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};

static TERMINATING: AtomicBool = AtomicBool::new(false);
static DEADLINE: OnceLock<Instant> = OnceLock::new();

/// Opt in at CLI startup. The whole process then has this much time, and a
/// tool that is still running at the end of it has timed out.
pub fn limit(budget: Duration) {
    DEADLINE.get_or_init(|| Instant::now() + budget);
}

/// The time that the limit leaves, if there is one.
pub fn remaining() -> Option<Duration> {
    Some(DEADLINE.get()?.saturating_duration_since(Instant::now()))
}

thread_local! {
    static ANSWERED: RefCell<Option<Arc<AtomicBool>>> = const { RefCell::new(None) };
}

/// The work of this thread is of no use once the flag is set: another
/// thread then has the answer. The tools and searches of this thread end.
pub fn give_way(to: Option<Arc<AtomicBool>>) {
    ANSWERED.set(to);
}

fn interrupted() -> bool {
    TERMINATING.load(Ordering::Relaxed)
        || ANSWERED.with_borrow(|a| a.as_ref().is_some_and(|a| a.load(Ordering::Relaxed)))
}

/// Whether the work of this thread has to end: the process was told to
/// end or is out of time, or another thread has the answer. A search
/// inside the process has to ask, as no signal stops it.
pub fn stopping() -> bool {
    interrupted() || remaining().is_some_and(|d| d.is_zero())
}

/// Opt in at CLI startup. An external timeout signals the CLI's group,
/// while each tool runs in a separate group owned by its waiting thread.
pub fn handle_termination() -> io::Result<()> {
    extern "C" fn cancel(_: libc::c_int) {
        TERMINATING.store(true, Ordering::Relaxed);
    }
    for signal in [libc::SIGTERM, libc::SIGINT] {
        // SAFETY: the handler only performs a lock-free atomic store.
        if unsafe { libc::signal(signal, cancel as *const () as libc::sighandler_t) }
            == libc::SIG_ERR
        {
            return Err(io::Error::last_os_error());
        }
    }
    Ok(())
}

/// The error of a search that had to stop, if it has to.
pub fn check_cancelled() -> io::Result<()> {
    if interrupted() {
        return Err(io::Error::new(
            io::ErrorKind::Interrupted,
            "tool run interrupted",
        ));
    }
    if remaining().is_some_and(|d| d.is_zero()) {
        return Err(io::Error::new(io::ErrorKind::TimedOut, "out of time"));
    }
    Ok(())
}

struct Group(Child, bool);
impl Group {
    fn ready(&self) -> io::Result<bool> {
        let mut info = std::mem::MaybeUninit::<libc::siginfo_t>::zeroed();
        // SAFETY: waitid writes siginfo_t, WNOWAIT preserves exclusive ownership by Child.
        unsafe {
            if libc::waitid(
                libc::P_PID,
                self.0.id(),
                info.as_mut_ptr(),
                libc::WEXITED | libc::WNOHANG | libc::WNOWAIT,
            ) != 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(info.assume_init().si_pid() != 0)
        }
    }
    fn finish(&mut self) -> io::Result<ExitStatus> {
        // SAFETY: process_group(0) made the owned child the group leader.
        self.1 = true;
        unsafe {
            libc::killpg(self.0.id() as i32, libc::SIGKILL);
        }
        self.0.wait()
    }
}
impl Drop for Group {
    fn drop(&mut self) {
        if !self.1 {
            let _ = self.finish();
        }
    }
}
#[derive(Debug)]
pub struct Output {
    pub status: ExitStatus,
    pub stdout: String,
    pub stderr: String,
}
fn read(mut f: File) -> io::Result<String> {
    f.rewind()?;
    let mut data = vec![];
    f.take(96 << 20).read_to_end(&mut data)?;
    Ok(String::from_utf8_lossy(&data).into_owned())
}

#[derive(Debug)]
struct ToolKilled {
    program: std::ffi::OsString,
    signal: i32,
}

impl std::fmt::Display for ToolKilled {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}: tool killed by signal {}",
            self.program.display(),
            self.signal
        )
    }
}
impl std::error::Error for ToolKilled {}

/// Only the child died. A signal alone does not identify an OOM kill.
pub fn tool_killed(e: &io::Error) -> bool {
    e.get_ref().is_some_and(|cause| cause.is::<ToolKilled>())
}

/// Execute one tool, killing its process group before returning on success,
/// timeout or early error. Capture up to 96 MiB per output stream.
pub fn run(cmd: &mut Command, timeout: Duration) -> io::Result<Output> {
    check_cancelled()?;
    let stdout = tempfile::tempfile()?;
    let stderr = tempfile::tempfile()?;
    let mut group = Group(
        cmd.process_group(0)
            .stdin(Stdio::null())
            .stdout(stdout.try_clone()?)
            .stderr(stderr.try_clone()?)
            .spawn()?,
        false,
    );
    let start = Instant::now();
    while !group.ready()? {
        check_cancelled()?;
        if start.elapsed() >= timeout {
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "process group timed out",
            ));
        }
        std::thread::sleep(Duration::from_millis(5))
    }
    let status = group.finish()?;
    check_cancelled()?;
    if let Some(signal) = status.signal() {
        return Err(io::Error::other(ToolKilled {
            program: cmd.get_program().to_owned(),
            signal,
        }));
    }
    Ok(Output {
        status,
        stdout: read(stdout)?,
        stderr: read(stderr)?,
    })
}
/// Resolve tool paths before changing to an isolated work directory.
pub fn tool(path: Option<std::path::PathBuf>, name: &str) -> std::path::PathBuf {
    let p = path.unwrap_or_else(|| name.into());
    if p.components().count() == 1
        && let Some(paths) = std::env::var_os("PATH")
        && let Some(found) = std::env::split_paths(&paths)
            .map(|d| d.join(&p))
            .find(|f| f.is_file())
    {
        return std::path::absolute(&found).unwrap_or(found);
    }
    std::path::absolute(&p).unwrap_or(p)
}

#[test]
fn parent_termination_interrupts_the_run() {
    // Isolate the process-wide signal handler and cancellation flag.
    if std::env::var_os("MALT_TEST_TERMINATE").is_none() {
        let status = Command::new(std::env::current_exe().unwrap())
            .arg("parent_termination_interrupts_the_run")
            .env("MALT_TEST_TERMINATE", "1")
            .status()
            .unwrap();
        assert!(status.success());
        return;
    }
    handle_termination().unwrap();
    let err = run(
        Command::new("sh").args(["-c", "kill -TERM $PPID; exec sleep 5"]),
        Duration::from_secs(2),
    )
    .unwrap_err();
    assert_eq!(err.kind(), io::ErrorKind::Interrupted);
    assert!(stopping() && !tool_killed(&err));
}

#[test]
fn timeout() {
    let d = tempfile::tempdir().unwrap();
    run(
        Command::new("sh")
            .current_dir(d.path())
            .args(["-c", "(sleep 0.3; touch leaked) &"]),
        Duration::from_secs(1),
    )
    .unwrap();
    let result = run(
        Command::new("sh")
            .current_dir(d.path())
            .args(["-c", "(sleep 0.3; touch survived) & wait"]),
        Duration::from_millis(100),
    );
    assert_eq!(result.unwrap_err().kind(), io::ErrorKind::TimedOut);
    std::thread::sleep(Duration::from_millis(350));
    assert!(!d.path().join("survived").exists());
    assert!(!d.path().join("leaked").exists());
}
