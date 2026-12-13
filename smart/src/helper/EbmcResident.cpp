#include "EbmcResident.h"

#include "Shell.h"

#include <nlohmann/json.hpp>

#include <algorithm>
#include <atomic>
#include <cctype>
#include <cerrno>
#include <chrono>
#include <csignal>
#include <cstring>
#include <fcntl.h>
#include <filesystem>
#include <map>
#include <mutex>
#include <poll.h>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string_view>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#include <sys/wait.h>
#include <thread>
#include <unistd.h>
#include <unordered_map>

namespace smart::helper {
namespace {

namespace fs = std::filesystem;
using json = nlohmann::json;

std::atomic<std::uint64_t> gResidentSessionSeq{1};
std::atomic<std::uint64_t> gResidentLogSeq{1};

void ignoreSigpipeOnce() {
    static std::once_flag once;
    std::call_once(once, [] { std::signal(SIGPIPE, SIG_IGN); });
}

std::int64_t steadyNowMs() {
    return std::chrono::duration_cast<std::chrono::milliseconds>(
        std::chrono::steady_clock::now().time_since_epoch()).count();
}

bool setFdFlags(int fd, int addFlags) {
    const int flags = ::fcntl(fd, F_GETFL, 0);
    if (flags < 0) return false;
    return ::fcntl(fd, F_SETFL, flags | addFlags) == 0;
}

bool setCloseOnExec(int fd) {
    const int flags = ::fcntl(fd, F_GETFD, 0);
    if (flags < 0) return false;
    return ::fcntl(fd, F_SETFD, flags | FD_CLOEXEC) == 0;
}

bool writeAllBounded(int fd, const char* data, std::size_t size,
                     bool hasDeadline, std::int64_t deadlineSteadyMs,
                     bool* timedOut, std::string* errorOut) {
    if (timedOut) *timedOut = false;
    std::size_t written = 0;
    while (written < size) {
        int pollTimeout = -1;
        if (hasDeadline) {
            const auto rem = deadlineSteadyMs - steadyNowMs();
            if (rem <= 0) {
                if (timedOut) *timedOut = true;
                if (errorOut) *errorOut = "EBMC resident worker timed out during request write";
                return false;
            }
            pollTimeout = static_cast<int>(std::max<std::int64_t>(1, rem));
        }

        pollfd pfd{fd, POLLOUT, 0};
        const int pr = ::poll(&pfd, 1, pollTimeout);
        if (pr == 0) {
            if (timedOut) *timedOut = true;
            if (errorOut) *errorOut = "EBMC resident worker timed out during request write";
            return false;
        }
        if (pr < 0) {
            if (errno == EINTR) continue;
            if (errorOut) *errorOut = std::string("poll(POLLOUT) failed: ") + std::strerror(errno);
            return false;
        }
        if (pfd.revents & (POLLERR | POLLHUP | POLLNVAL)) {
            if (errorOut) *errorOut = "EBMC resident worker closed stdin pipe";
            return false;
        }

        const ssize_t n = ::write(fd, data + written, size - written);
        if (n > 0) {
            written += static_cast<std::size_t>(n);
        } else if (n < 0) {
            if (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK) continue;
            if (errorOut) *errorOut = std::string("write to EBMC resident worker failed: ") + std::strerror(errno);
            return false;
        }
    }
    return true;
}

bool moveOrCopyFile(const fs::path& src, const fs::path& dst, std::string* errorOut) {
    std::error_code ec;
    fs::rename(src, dst, ec);
    if (!ec) return true;
    ec.clear();
    fs::copy_file(src, dst, fs::copy_options::overwrite_existing, ec);
    if (ec) {
        if (errorOut) *errorOut = ec.message();
        return false;
    }
    std::error_code ignored;
    fs::remove(src, ignored);
    return true;
}

bool isRefutedStatus(const std::string& status) {
    return status == "REFUTED" || status == "REFUTED_WITH_BOUND";
}

bool isProvedStatus(const std::string& status, bool unbounded) {
    if (status == "PROVED") return true;
    if (!unbounded && status == "PROVED_WITH_BOUND") return true;
    return false;
}

bool isUnknownStatus(const std::string& status) {
    return status == "UNKNOWN" || status == "INCONCLUSIVE";
}

}  // namespace

std::string normalizeUnclockedExpression(const std::string& assertion) {
    const std::string_view text(assertion);
    const auto reject = [&](std::string_view reason) {
        throw std::runtime_error("cannot emit unclocked assertion '" + assertion +
                                 "': " + std::string(reason));
    };
    const auto word = [](char c) {
        return std::isalnum(static_cast<unsigned char>(c)) || c == '_' || c == '$';
    };
    const auto space = [](char c) {
        return std::isspace(static_cast<unsigned char>(c));
    };
    static const std::set<std::string_view> temporal{
        "accept_on", "and", "always", "disable", "eventually", "first_match",
        "iff", "implies", "intersect", "nexttime", "not", "or", "reject_on",
        "s_always", "s_eventually", "s_nexttime", "s_until", "s_until_with",
        "strong", "sync_accept_on", "sync_reject_on", "throughout", "until",
        "until_with", "weak", "within", "$changed", "$fell", "$past", "$rose",
        "$sampled", "$stable", "$future_gclk", "$past_gclk", "$rose_gclk",
        "$fell_gclk", "$stable_gclk", "$changed_gclk",
    };
    struct Token {
        std::string_view spelling;
        std::size_t position, depth;
        std::size_t close = std::string_view::npos;
    };
    std::vector<Token> tokens;
    std::vector<std::size_t> opens;
    for (std::size_t at = 0; at < text.size();) {
        const auto begin = at;
        const auto c = text[at++];
        if (space(c)) continue;
        if (c == '\\') {
            while (at < text.size() && !space(text[at])) ++at;
        } else if (c == '"') {
            while (at < text.size()) {
                if (text[at++] == '"') break;
                if (text[at - 1] == '\\' && at < text.size()) ++at;
            }
        } else if (word(c)) {
            while (at < text.size() && word(text[at])) ++at;
            if (temporal.count(text.substr(begin, at - begin)))
                reject("temporal operators require a clock");
        } else if (text.substr(begin, 3) == "|->") {
            at = begin + 3;
        } else if (c == '#' || c == '@' ||
                   text.substr(begin, 3) == "|=>" || text.substr(begin, 2) == "->") {
            reject("temporal operators require a clock");
        }
        if (c == '[') {
            auto next = at;
            while (next < text.size() && space(text[next])) ++next;
            auto afterPlus = next;
            if (afterPlus < text.size() && text[afterPlus] == '+') {
                ++afterPlus;
                while (afterPlus < text.size() && space(text[afterPlus])) ++afterPlus;
            }
            if (next < text.size() &&
                (text[next] == '*' || text[next] == '=' || text.substr(next, 2) == "->" ||
                 (afterPlus != next && afterPlus < text.size() && text[afterPlus] == ']')))
                reject("sequence repetition requires a clock");
        }
        if (c == ')' || c == ']' || c == '}') {
            if (opens.empty() ||
                std::string_view("([{").find(tokens[opens.back()].spelling) !=
                std::string_view(")]}").find(c))
                reject("unbalanced expression delimiters");
            tokens[opens.back()].close = tokens.size();
            opens.pop_back();
        }
        tokens.push_back({text.substr(begin, at - begin), begin, opens.size()});
        if (c == '(' || c == '[' || c == '{') opens.push_back(tokens.size() - 1);
    }
    if (!opens.empty()) reject("unbalanced expression delimiters");

    std::size_t begin = 0, end = tokens.size();
    while (begin < end && tokens[begin].spelling == "(" && tokens[begin].close == end - 1) {
        ++begin;
        --end;
    }
    std::size_t implication = end;
    for (auto i = begin; i < end; ++i) {
        if (tokens[i].spelling != "|->") continue;
        if (i == begin || i + 1 == end || tokens[i].depth != tokens[begin].depth ||
            implication != end)
            reject("only one outermost Boolean |-> is supported without a clock");
        implication = i;
    }
    if (implication == end) return assertion;

    const auto leftAt = tokens[begin].position;
    const auto leftEnd = tokens[implication - 1].position + tokens[implication - 1].spelling.size();
    const auto rightAt = tokens[implication + 1].position;
    const auto rightEnd = tokens[end - 1].position + tokens[end - 1].spelling.size();
    return "(!(" + std::string(text.substr(leftAt, leftEnd - leftAt)) +
           ") || (" + std::string(text.substr(rightAt, rightEnd - rightAt)) + "))";
}

std::string formatResidentPropertyItem(const std::string& kind,
                                       const std::string& label,
                                       const std::string& expr,
                                       const std::string& clock) {
    if (kind != "assert" && kind != "assume")
        throw std::runtime_error("unsupported resident property kind: " + kind);
    if (label.empty())
        throw std::runtime_error("resident property item requires a non-empty label");

    std::ostringstream os;
    os << label << ": " << kind << " property (";
    if (clock.empty()) {
        os << normalizeUnclockedExpression(expr);
    } else {
        os << "@(posedge " << clock << ") " << expr;
    }
    os << ");";
    return os.str();
}

bool supportsResidentWorker(const std::string& ebmcPath) {
    const std::string exe = ebmcPath.empty() ? ebmcExecutable() : ebmcPath;
    if (exe.empty()) return false;

    static std::mutex cacheMutex;
    static std::unordered_map<std::string, bool> cache;
    {
        std::lock_guard<std::mutex> lock(cacheMutex);
        auto it = cache.find(exe);
        if (it != cache.end()) return it->second;
    }

    ignoreSigpipeOnce();
    bool supported = false;

    int inPipe[2] = {-1, -1};
    int outPipe[2] = {-1, -1};
    if (::pipe(inPipe) == 0 && ::pipe(outPipe) == 0) {
        setCloseOnExec(inPipe[1]);
        setCloseOnExec(outPipe[0]);
        const pid_t parent = ::getpid();
        const pid_t pid = ::fork();
        if (pid == 0) {
#ifdef __linux__
            if (::prctl(PR_SET_PDEATHSIG, SIGKILL) != 0 || ::getppid() != parent)
                ::_exit(127);
#endif
            ::setpgid(0, 0);
            ::dup2(inPipe[0], STDIN_FILENO);
            ::dup2(outPipe[1], STDOUT_FILENO);
            const int nullFd = ::open("/dev/null", O_WRONLY | O_CLOEXEC);
            if (nullFd >= 0) {
                ::dup2(nullFd, STDERR_FILENO);
                ::close(nullFd);
            }
            ::close(inPipe[0]);
            ::close(inPipe[1]);
            ::close(outPipe[0]);
            ::close(outPipe[1]);
            char* const argv[] = {
                const_cast<char*>(exe.c_str()),
                const_cast<char*>("--resident-worker"),
                nullptr
            };
            ::execv(exe.c_str(), argv);
            ::_exit(127);
        }
        ::close(inPipe[0]);
        ::close(outPipe[1]);
        if (pid > 0) {
            ::setpgid(pid, pid);
            const bool nbOk = setFdFlags(inPipe[1], O_NONBLOCK) && setFdFlags(outPipe[0], O_NONBLOCK);
            const auto probeDeadlineMs = steadyNowMs() + 5000;
            if (nbOk) {
                const std::string closeReq = "{\"id\":1,\"op\":\"close\"}\n";
                (void)writeAllBounded(inPipe[1], closeReq.data(), closeReq.size(),
                                      true, probeDeadlineMs, nullptr, nullptr);
            }
            ::close(inPipe[1]);
            inPipe[1] = -1;

            std::string response;
            while (nbOk && steadyNowMs() < probeDeadlineMs) {
                const auto rem = probeDeadlineMs - steadyNowMs();
                pollfd pfd{outPipe[0], POLLIN, 0};
                const int pr = ::poll(&pfd, 1, static_cast<int>(std::max<std::int64_t>(1, rem)));
                if (pr <= 0) {
                    if (pr < 0 && errno == EINTR) continue;
                    break;
                }
                char buf[512];
                const ssize_t n = ::read(outPipe[0], buf, sizeof(buf));
                if (n > 0) {
                    response.append(buf, static_cast<std::size_t>(n));
                    if (response.find('\n') != std::string::npos) break;
                } else if (n == 0) {
                    break;
                } else if (errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK) {
                    break;
                }
            }
            ::close(outPipe[0]);
            outPipe[0] = -1;

            int status = 0;
            bool reaped = false;
            const auto reapDeadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(500);
            while (std::chrono::steady_clock::now() < reapDeadline) {
                const pid_t w = ::waitpid(pid, &status, WNOHANG);
                if (w == pid) {
                    reaped = true;
                    break;
                }
                if (w < 0 && errno != EINTR) break;
                std::this_thread::sleep_for(std::chrono::milliseconds(10));
            }
            if (!reaped) {
                ::kill(-pid, SIGKILL);
                while (::waitpid(pid, &status, 0) < 0 && errno == EINTR) {}
            }

            if (reaped && WIFEXITED(status) && WEXITSTATUS(status) == 0) {
                const auto nl = response.find('\n');
                const std::string line = nl == std::string::npos ? response : response.substr(0, nl);
                try {
                    const auto parsed = json::parse(line);
                    if (parsed.is_object() && parsed.value("ok", false) &&
                        parsed.contains("id") && parsed["id"] == 1) {
                        supported = true;
                    }
                } catch (...) {
                    supported = false;
                }
            }
        } else {
            ::close(inPipe[1]);
            ::close(outPipe[0]);
        }
    } else {
        if (inPipe[0] >= 0) ::close(inPipe[0]);
        if (inPipe[1] >= 0) ::close(inPipe[1]);
        if (outPipe[0] >= 0) ::close(outPipe[0]);
        if (outPipe[1] >= 0) ::close(outPipe[1]);
    }

    {
        std::lock_guard<std::mutex> lock(cacheMutex);
        cache[exe] = supported;
    }
    return supported;
}

EbmcResident::EbmcResident(ResidentOpenOptions options)
    : options_(std::move(options)),
      sessionId_(gResidentSessionSeq.fetch_add(1, std::memory_order_relaxed)) {
    if (options_.ebmc.empty())
        options_.ebmc = ebmcExecutable();
}

EbmcResident::~EbmcResident() {
    close();
}

std::string EbmcResident::nextScratchLog(const std::string& tag) {
    if (options_.scratchDir.empty()) return {};
    std::error_code ec;
    fs::create_directories(options_.scratchDir, ec);
    const auto seq = gResidentLogSeq.fetch_add(1, std::memory_order_relaxed);
    return (fs::path(options_.scratchDir) /
            ("ebmc_resident_" + tag + "_" + std::to_string(::getpid()) + "_s" +
             std::to_string(sessionId_) + "_" + std::to_string(seq) + ".log"))
        .string();
}

bool EbmcResident::spawnWorker(std::string* errorOut) {
    ignoreSigpipeOnce();
    killAndReap();
    readBuffer_.clear();

    int inPipe[2] = {-1, -1};
    int outPipe[2] = {-1, -1};
    if (::pipe(inPipe) != 0) {
        if (errorOut) *errorOut = std::string("pipe() failed: ") + std::strerror(errno);
        return false;
    }
    if (::pipe(outPipe) != 0) {
        const int err = errno;
        ::close(inPipe[0]);
        ::close(inPipe[1]);
        if (errorOut) *errorOut = std::string("pipe() failed: ") + std::strerror(err);
        return false;
    }

    setCloseOnExec(inPipe[1]);
    setCloseOnExec(outPipe[0]);

    const pid_t parent = ::getpid();
    const pid_t pid = ::fork();
    if (pid < 0) {
        const int err = errno;
        ::close(inPipe[0]);
        ::close(inPipe[1]);
        ::close(outPipe[0]);
        ::close(outPipe[1]);
        if (errorOut) *errorOut = std::string("fork() failed: ") + std::strerror(err);
        return false;
    }

    if (pid == 0) {
#ifdef __linux__
        if (::prctl(PR_SET_PDEATHSIG, SIGKILL) != 0 || ::getppid() != parent)
            ::_exit(127);
#endif
        ::setpgid(0, 0);
        ::dup2(inPipe[0], STDIN_FILENO);
        ::dup2(outPipe[1], STDOUT_FILENO);
        const int nullFd = ::open("/dev/null", O_WRONLY | O_CLOEXEC);
        if (nullFd >= 0) {
            ::dup2(nullFd, STDERR_FILENO);
            ::close(nullFd);
        }
        ::close(inPipe[0]);
        ::close(inPipe[1]);
        ::close(outPipe[0]);
        ::close(outPipe[1]);

        char* const argv[] = {
            const_cast<char*>(options_.ebmc.c_str()),
            const_cast<char*>("--resident-worker"),
            nullptr
        };
        ::execv(options_.ebmc.c_str(), argv);
        ::_exit(127);
    }

    ::close(inPipe[0]);
    ::close(outPipe[1]);
    ::setpgid(pid, pid);

    pid_ = pid;
    inFd_ = inPipe[1];
    outFd_ = outPipe[0];
    alive_ = true;
    poisoned_ = false;

    if (!setFdFlags(inFd_, O_NONBLOCK) || !setFdFlags(outFd_, O_NONBLOCK)) {
        if (errorOut) *errorOut = std::string("fcntl(O_NONBLOCK) failed: ") + std::strerror(errno);
        killAndReap();
        return false;
    }
    return true;
}

EbmcResident::IoStatus EbmcResident::writeLineWithDeadline(
    const std::string& line, bool hasDeadline, std::int64_t deadlineSteadyMs,
    std::string* errorOut) {
    if (!alive_ || inFd_ < 0) {
        if (errorOut) *errorOut = "EBMC resident worker is not running";
        return IoStatus::Error;
    }
    const std::string payload = line + "\n";
    bool timedOut = false;
    if (!writeAllBounded(inFd_, payload.data(), payload.size(),
                         hasDeadline, deadlineSteadyMs, &timedOut, errorOut)) {
        return timedOut ? IoStatus::TimedOut : IoStatus::Error;
    }
    return IoStatus::Ok;
}

EbmcResident::IoStatus EbmcResident::readLineWithDeadline(
    std::string& lineOut, bool hasDeadline, std::int64_t deadlineSteadyMs,
    std::string* errorOut) {
    lineOut.clear();

    for (;;) {
        const auto nl = readBuffer_.find('\n');
        if (nl != std::string::npos) {
            lineOut = readBuffer_.substr(0, nl);
            if (!lineOut.empty() && lineOut.back() == '\r')
                lineOut.pop_back();
            readBuffer_.erase(0, nl + 1);
            return IoStatus::Ok;
        }

        int pollTimeout = -1;
        if (hasDeadline) {
            const auto rem = deadlineSteadyMs - steadyNowMs();
            if (rem <= 0) {
                if (errorOut) *errorOut = "EBMC resident worker timed out";
                return IoStatus::TimedOut;
            }
            pollTimeout = static_cast<int>(std::max<std::int64_t>(1, rem));
        }

        pollfd pfd{outFd_, POLLIN, 0};
        const int pr = ::poll(&pfd, 1, pollTimeout);
        if (pr == 0) {
            if (errorOut) *errorOut = "EBMC resident worker timed out";
            return IoStatus::TimedOut;
        }
        if (pr < 0) {
            if (errno == EINTR) continue;
            if (errorOut) *errorOut = std::string("poll() failed: ") + std::strerror(errno);
            return IoStatus::Error;
        }

        char buf[4096];
        const ssize_t n = ::read(outFd_, buf, sizeof(buf));
        if (n > 0) {
            readBuffer_.append(buf, static_cast<std::size_t>(n));
        } else if (n == 0) {
            if (!readBuffer_.empty()) {
                lineOut = std::move(readBuffer_);
                readBuffer_.clear();
                return IoStatus::Ok;
            }
            if (errorOut) *errorOut = "EBMC resident worker closed stdout unexpectedly";
            return IoStatus::Eof;
        } else {
            if (errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK)
                continue;
            if (errorOut) *errorOut = std::string("read() failed: ") + std::strerror(errno);
            return IoStatus::Error;
        }
    }
}

void EbmcResident::killAndReap() {
    if (inFd_ >= 0) {
        ::close(inFd_);
        inFd_ = -1;
    }
    if (outFd_ >= 0) {
        ::close(outFd_);
        outFd_ = -1;
    }
    if (pid_ > 0) {
        ::kill(-pid_, SIGKILL);
        int status = 0;
        while (::waitpid(pid_, &status, 0) < 0 && errno == EINTR) {}
        pid_ = -1;
    }
    alive_ = false;
    poisoned_ = false;
    readBuffer_.clear();
}

void EbmcResident::close() {
    if (pid_ <= 0) {
        killAndReap();
        return;
    }

    if (alive_ && inFd_ >= 0) {
        json req;
        req["id"] = nextRequestId_++;
        req["op"] = "close";
        const auto closeDeadlineMs = steadyNowMs() + 200;
        (void)writeLineWithDeadline(req.dump(), true, closeDeadlineMs, nullptr);
        ::close(inFd_);
        inFd_ = -1;

        if (outFd_ >= 0) {
            std::string ignored;
            (void)readLineWithDeadline(ignored, true, steadyNowMs() + 300, nullptr);
            ::close(outFd_);
            outFd_ = -1;
        }

        int status = 0;
        const auto deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(500);
        while (std::chrono::steady_clock::now() < deadline) {
            const pid_t w = ::waitpid(pid_, &status, WNOHANG);
            if (w == pid_) {
                pid_ = -1;
                alive_ = false;
                poisoned_ = false;
                readBuffer_.clear();
                return;
            }
            if (w < 0 && errno != EINTR) break;
            std::this_thread::sleep_for(std::chrono::milliseconds(10));
        }
    }

    killAndReap();
}

bool EbmcResident::open(std::string* errorOut, int timeoutSeconds) {
    if (!spawnWorker(errorOut)) return false;

    json args = json::array();
    // FORMAL is only the default: EBMC would ignore a user's own definition.
    const bool userFormal = std::any_of(
        options_.defines.begin(), options_.defines.end(),
        [](const std::string& d) { return macroName(d) == "FORMAL"; });
    if (!userFormal) {
        args.push_back("-D");
        args.push_back("FORMAL");
    }
    for (const auto& def : options_.defines) {
        args.push_back("-D");
        args.push_back(def);
    }
    for (const auto& dir : options_.includeDirs) {
        args.push_back("-I");
        args.push_back(dir);
    }
    args.push_back("--systemverilog");
    if (options_.allowConstantOobRead)
        args.push_back("--allow-constant-oob-read");
    if (!options_.topModule.empty()) {
        args.push_back("--top");
        args.push_back(options_.topModule);
    }
    for (const auto& file : options_.files)
        args.push_back(file);

    const auto reqId = nextRequestId_++;
    json req;
    req["id"] = reqId;
    req["op"] = "open_design";
    req["args"] = std::move(args);
    const auto openLog = nextScratchLog("open");
    if (!openLog.empty()) req["log"] = openLog;

    const bool hasDeadline = timeoutSeconds > 0;
    const auto deadlineMs = hasDeadline ? (steadyNowMs() + static_cast<std::int64_t>(timeoutSeconds) * 1000) : 0;

    std::string ioErr;
    const auto ws = writeLineWithDeadline(req.dump(), hasDeadline, deadlineMs, &ioErr);
    if (ws != IoStatus::Ok) {
        if (errorOut) *errorOut = ioErr + (openLog.empty() ? "" : " (" + openLog + ")");
        killAndReap();
        return false;
    }

    std::string line;
    const auto rs = readLineWithDeadline(line, hasDeadline, deadlineMs, &ioErr);
    if (rs != IoStatus::Ok) {
        if (errorOut) *errorOut = ioErr + (openLog.empty() ? "" : " (" + openLog + ")");
        killAndReap();
        return false;
    }

    try {
        const auto resp = json::parse(line);
        if (!resp.is_object() || !resp.contains("id") || resp["id"] != reqId) {
            if (errorOut) *errorOut = "protocol mismatch in EBMC open_design response";
            killAndReap();
            return false;
        }
        if (!resp.value("ok", false)) {
            std::string msg = "EBMC open_design failed";
            if (resp.contains("error") && resp["error"].is_object()) {
                const auto kind = resp["error"].value("kind", "");
                const auto text = resp["error"].value("message", "");
                msg = kind.empty() ? text : (kind + ": " + text);
            }
            if (!openLog.empty()) msg += " (" + openLog + ")";
            if (errorOut) *errorOut = msg;
            killAndReap();
            return false;
        }
        if (!resp.contains("protocol") || !resp["protocol"].is_number_integer() ||
            resp["protocol"].get<int>() != 1) {
            if (errorOut) *errorOut = "unsupported or missing EBMC resident protocol version (expected 1)";
            killAndReap();
            return false;
        }
        if (!resp.contains("worker_state") || !resp["worker_state"].is_string() ||
            resp["worker_state"].get<std::string>() != "clean") {
            if (errorOut) *errorOut = "EBMC open_design did not return clean worker_state";
            killAndReap();
            return false;
        }
        ebmcVersion_ = resp.value("ebmc_version", "");
        resolvedTop_ = resp.value("top", "");
        if (!openLog.empty()) {
            std::error_code ignored;
            fs::remove(openLog, ignored);
        }
        return true;
    } catch (const std::exception& e) {
        if (errorOut) *errorOut = std::string("invalid JSON from EBMC open_design: ") + e.what();
        killAndReap();
        return false;
    }
}

std::string EbmcResident::addAssumption(const std::string& module,
                                        const std::string& expr,
                                        const std::string& clock) {
    const std::string label = "__smart_resident_asm_" + std::to_string(nextAssumptionId_++);
    const std::string item = formatResidentPropertyItem("assume", label, expr, clock);
    assumptions_.push_back({label, {module, item}});
    return label;
}

bool EbmcResident::removeAssumption(const std::string& label) {
    const auto it = std::find_if(assumptions_.begin(), assumptions_.end(),
                                 [&](const ActiveAssumption& a) { return a.label == label; });
    if (it == assumptions_.end()) return false;
    assumptions_.erase(it);
    return true;
}

void EbmcResident::clearAssumptions() {
    assumptions_.clear();
}

void EbmcResident::setAssumptions(const std::string& module,
                                  const std::vector<std::string>& exprs,
                                  const std::string& clock) {
    clearAssumptions();
    for (const auto& expr : exprs)
        addAssumption(module, expr, clock);
}

ResidentCheckResponse EbmcResident::checkRaw(
    const std::vector<ResidentInjectItem>& extraInject,
    const ResidentCheckOptions& opts) {
    ResidentCheckResponse out;
    if (!isOpen()) {
        out.errorKind = poisoned_ ? "poisoned" : "not-open";
        out.errorMessage = poisoned_ ? "EBMC resident worker is poisoned"
                                     : "EBMC resident worker is not open";
        out.poisoned = poisoned_;
        return out;
    }

    json args = json::array();
    if (opts.unbounded) {
        args.push_back("--k-induction");
    } else {
        args.push_back("--bound");
        args.push_back(std::to_string(opts.bound));
    }
    for (const auto& prop : opts.properties) {
        args.push_back("--property");
        args.push_back(prop);
    }
    if (!opts.vcdPrefix.empty()) {
        args.push_back("--vcd");
        args.push_back(opts.vcdPrefix);
    }

    json inject = json::array();
    for (const auto& asmItem : assumptions_) {
        inject.push_back({{"module", asmItem.item.module}, {"item", asmItem.item.item}});
    }
    for (const auto& item : extraInject) {
        inject.push_back({{"module", item.module}, {"item", item.item}});
    }

    const auto reqId = nextRequestId_++;
    json req;
    req["id"] = reqId;
    req["op"] = "check";
    req["args"] = std::move(args);
    if (!inject.empty()) req["inject"] = std::move(inject);
    if (!opts.logPath.empty()) req["log"] = opts.logPath;

    // EBMC's `deadline_ms` is supported only for bounded BMC (rejected under --k-induction).
    const bool useEbmcDeadline = !opts.unbounded && opts.timeoutSeconds > 0;
    if (useEbmcDeadline) {
        req["deadline_ms"] = opts.timeoutSeconds * 1000;
    }

    // Shared wall-clock deadline across BOTH nonblocking request write and response read.
    const bool hasDeadline = opts.timeoutSeconds > 0;
    const std::int64_t waitMs = hasDeadline
        ? (static_cast<std::int64_t>(opts.timeoutSeconds) * 1000 + (useEbmcDeadline ? 2000 : 0))
        : 0;
    const std::int64_t deadlineMs = hasDeadline ? (steadyNowMs() + waitMs) : 0;

    std::string ioErr;
    const auto ws = writeLineWithDeadline(req.dump(), hasDeadline, deadlineMs, &ioErr);
    if (ws == IoStatus::TimedOut) {
        out.timedOut = true;
        out.poisoned = true;
        out.errorKind = "timeout";
        out.errorMessage = opts.logPath.empty() ? ioErr : opts.logPath;
        killAndReap();
        return out;
    }
    if (ws != IoStatus::Ok) {
        out.poisoned = true;
        out.errorKind = "io-error";
        out.errorMessage = ioErr;
        killAndReap();
        return out;
    }

    std::string line;
    const auto rs = readLineWithDeadline(line, hasDeadline, deadlineMs, &ioErr);
    if (rs == IoStatus::TimedOut) {
        out.timedOut = true;
        out.poisoned = true;
        out.errorKind = "timeout";
        out.errorMessage = opts.logPath.empty() ? ioErr : opts.logPath;
        killAndReap();
        return out;
    }
    if (rs != IoStatus::Ok) {
        out.poisoned = true;
        out.errorKind = "io-error";
        out.errorMessage = ioErr;
        killAndReap();
        return out;
    }

    try {
        const auto resp = json::parse(line);
        if (!resp.is_object() || !resp.contains("id") || resp["id"] != reqId) {
            out.poisoned = true;
            out.errorKind = "protocol-error";
            out.errorMessage = "protocol mismatch in EBMC check response";
            killAndReap();
            return out;
        }

        const bool hasState = resp.contains("worker_state") && resp["worker_state"].is_string();
        const std::string workerState = hasState ? resp["worker_state"].get<std::string>() : "";
        const bool stateClean = hasState && workerState == "clean";

        if (!resp.value("ok", false)) {
            if (resp.contains("error") && resp["error"].is_object()) {
                out.errorKind = resp["error"].value("kind", "error");
                out.errorMessage = resp["error"].value("message", "EBMC check failed");
            } else {
                out.errorKind = "error";
                out.errorMessage = "EBMC check failed";
            }
            if (out.errorKind == "timeout")
                out.timedOut = true;
            if (!stateClean) {
                poisoned_ = true;
                out.poisoned = true;
                killAndReap();
            }
            return out;
        }

        // Strict fail-closed check: never trust an `ok: true` reply unless
        // `worker_state` is explicitly `"clean"`.
        if (!stateClean) {
            poisoned_ = true;
            out.poisoned = true;
            out.errorKind = (workerState == "poisoned") ? "poisoned" : "protocol-error";
            out.errorMessage = hasState
                ? ("EBMC resident worker reported non-clean worker_state: " + workerState)
                : "EBMC resident worker response missing worker_state";
            killAndReap();
            return out;
        }

        out.ok = true;
        out.exitCode = resp.value("exit_code", -1);
        if (resp.contains("properties") && resp["properties"].is_array()) {
            for (const auto& p : resp["properties"]) {
                if (!p.is_object()) continue;
                ResidentPropertyVerdict v;
                v.identifier = p.value("identifier", "");
                v.name = p.value("name", "");
                v.status = p.value("status", "");
                if (p.contains("witness_path") && p["witness_path"].is_string())
                    v.witnessPath = p["witness_path"].get<std::string>();
                if (p.contains("reason") && p["reason"].is_string())
                    v.reason = p["reason"].get<std::string>();
                if (p.contains("bound") && p["bound"].is_number_unsigned()) {
                    v.hasBound = true;
                    v.bound = p["bound"].get<std::size_t>();
                }
                out.properties.push_back(std::move(v));
            }
        }
        return out;
    } catch (const std::exception& e) {
        out.poisoned = true;
        out.errorKind = "protocol-error";
        out.errorMessage = std::string("invalid JSON from EBMC check: ") + e.what();
        killAndReap();
        return out;
    }
}

EbmcResult EbmcResident::checkAssertion(const std::string& injectModule,
                                        const std::string& expr,
                                        const std::string& clock,
                                        const std::string& label,
                                        const ResidentCheckOptions& opts,
                                        const std::string& traceDest,
                                        const std::string& preferredScope) {
    std::string item;
    try {
        item = formatResidentPropertyItem("assert", label, expr, clock);
    } catch (const std::exception& e) {
        return {EbmcStatus::Error, e.what()};
    }

    ResidentCheckOptions reqOpts = opts;
    if (reqOpts.logPath.empty())
        reqOpts.logPath = nextScratchLog("check");

    static std::atomic<unsigned> traceSeq{0};
    if (!traceDest.empty() && reqOpts.vcdPrefix.empty()) {
        const fs::path baseDir = !options_.scratchDir.empty()
            ? fs::path(options_.scratchDir)
            : fs::path(traceDest).parent_path();
        std::error_code ec;
        fs::create_directories(baseDir, ec);
        reqOpts.vcdPrefix = (baseDir /
            ("ebmc_trace_" + std::to_string(::getpid()) + "_s" + std::to_string(sessionId_) +
             "_" + std::to_string(traceSeq.fetch_add(1, std::memory_order_relaxed))))
            .string();
    }

    const auto resp = checkRaw({{injectModule, item}}, reqOpts);
    if (!resp.ok) {
        if (resp.timedOut)
            return {EbmcStatus::TimedOut, reqOpts.logPath.empty() ? resp.errorMessage : reqOpts.logPath};
        std::string detail = resp.errorKind.empty()
            ? resp.errorMessage
            : (resp.errorKind + ": " + resp.errorMessage);
        if (!reqOpts.logPath.empty())
            detail += " (" + reqOpts.logPath + ")";
        return {EbmcStatus::Error, detail};
    }
    if (resp.exitCode != 0 && resp.exitCode != 10) {
        return {EbmcStatus::Error,
                "EBMC resident check exited with status " + std::to_string(resp.exitCode) +
                (reqOpts.logPath.empty() ? "" : " (" + reqOpts.logPath + ")")};
    }

    const std::string suffix = "." + label;
    const std::string root = "Verilog::$root.";
    const std::string preferredName = preferredScope + suffix;

    std::map<std::string, std::string> refuted;
    std::vector<std::string> allWitnessFiles;
    std::size_t found = 0;
    bool preferredFound = false;
    bool unknown = false;

    for (const auto& prop : resp.properties) {
        if (!prop.witnessPath.empty())
            allWitnessFiles.push_back(prop.witnessPath);

        std::string display = prop.name;
        if (display.empty() && prop.identifier.rfind(root, 0) == 0)
            display = prop.identifier.substr(root.size());

        if (display.size() <= suffix.size() ||
            display.compare(display.size() - suffix.size(), suffix.size(), suffix) != 0)
            continue;

        ++found;
        if (display == preferredName)
            preferredFound = true;

        if (isProvedStatus(prop.status, reqOpts.unbounded)) {
            continue;
        }
        if (isRefutedStatus(prop.status)) {
            refuted.emplace(display, prop.witnessPath);
        } else if (isUnknownStatus(prop.status)) {
            unknown = true;
        } else {
            return {EbmcStatus::Error,
                    prop.status + " for " + prop.identifier +
                    (prop.reason.empty() ? "" : " (" + prop.reason + ")") +
                    (reqOpts.logPath.empty() ? "" : " (" + reqOpts.logPath + ")")};
        }
    }

    const auto cleanupUnusedWitnesses = [&](const std::string& keepPath) {
        for (const auto& wf : allWitnessFiles) {
            if (!wf.empty() && wf != keepPath) {
                std::error_code ignored;
                fs::remove(wf, ignored);
            }
        }
    };

    if (found == 0) {
        cleanupUnusedWitnesses({});
        return {EbmcStatus::Error,
                "no result for " + label +
                (reqOpts.logPath.empty() ? "" : " (" + reqOpts.logPath + ")")};
    }
    if (!preferredScope.empty() && !preferredFound) {
        cleanupUnusedWitnesses({});
        return {EbmcStatus::Error,
                "no result for " + preferredName +
                (reqOpts.logPath.empty() ? "" : " (" + reqOpts.logPath + ")")};
    }

    if (!refuted.empty()) {
        if (traceDest.empty()) {
            cleanupUnusedWitnesses({});
            return {EbmcStatus::Refuted, {}};
        }
        const auto selected = preferredScope.empty()
            ? (found == 1 ? refuted.begin() : refuted.end())
            : refuted.find(preferredName);
        if (selected == refuted.end()) {
            cleanupUnusedWitnesses({});
            return {EbmcStatus::Refuted, "no counterexample for the mined instance"};
        }
        const std::string& witnessPath = selected->second;
        if (witnessPath.empty() || !fs::is_regular_file(witnessPath)) {
            cleanupUnusedWitnesses({});
            return {EbmcStatus::Error,
                    "missing EBMC counterexample witness for " + selected->first +
                    (reqOpts.logPath.empty() ? "" : " (" + reqOpts.logPath + ")")};
        }
        std::string moveErr;
        if (!moveOrCopyFile(witnessPath, traceDest, &moveErr)) {
            cleanupUnusedWitnesses({});
            return {EbmcStatus::Error,
                    "failed to move EBMC counterexample " + witnessPath + ": " + moveErr};
        }
        cleanupUnusedWitnesses(witnessPath);
        return {EbmcStatus::Refuted, {}, traceDest};
    }

    cleanupUnusedWitnesses({});
    if (unknown)
        return {EbmcStatus::Unknown, reqOpts.logPath};

    if (!reqOpts.logPath.empty()) {
        std::error_code ignored;
        fs::remove(reqOpts.logPath, ignored);
    }
    return {EbmcStatus::Verified, {}};
}

}  // namespace smart::helper
