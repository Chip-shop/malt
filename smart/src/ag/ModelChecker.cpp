#include "ModelChecker.h"

#include <chrono>
#include <csignal>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <thread>

#include <fcntl.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#include <sys/wait.h>
#include <unistd.h>

namespace smart {
namespace ag {
namespace {

using Clock = std::chrono::steady_clock;

// A child process in a group of its own, so that stopping it never reaches
// any other process.
pid_t start(const std::vector<std::string>& command, const std::string& log) {
    std::vector<char*> argv;
    for (const auto& word : command) argv.push_back(const_cast<char*>(word.c_str()));
    argv.push_back(nullptr);
    const auto parent = getpid();
    const pid_t pid = fork();
    if (pid < 0) throw std::runtime_error("cannot start " + command.front());
    if (pid == 0) {
#ifdef __linux__
        if (prctl(PR_SET_PDEATHSIG, SIGKILL) != 0 || getppid() != parent) _exit(127);
#endif
        setpgid(0, 0);
        const int out = open(log.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
        if (out < 0 || dup2(out, 1) < 0 || dup2(out, 2) < 0) _exit(127);
        execvp(argv[0], argv.data());
        _exit(127);
    }
    setpgid(pid, pid);
    return pid;
}

void killGroup(pid_t pid) {
    kill(-pid, SIGKILL);
    while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {}
}

std::string readFile(const std::string& path) {
    std::ifstream in(path);
    std::ostringstream text;
    text << in.rdbuf();
    return text.str();
}

std::string statusOf(const std::string& output, const std::string& property) {
    std::istringstream lines(output);
    std::string line, status;
    while (std::getline(lines, line)) {
        const auto colon = line.rfind(": ");
        if (line.rfind("[" + property + "] ", 0) == 0 && colon != std::string::npos)
            status = line.substr(colon + 2);
    }
    return status;
}

bool conclusive(const std::string& status) {
    return status == "REFUTED" || status == "PROVED";  // not "PROVED up to bound N"
}

}  // namespace

ModelChecker::ModelChecker(Design design, std::string ebmc, std::string workDir,
                           int timeoutSeconds, int jobs)
    : design_(std::move(design)), ebmc_(std::move(ebmc)), workDir_(std::move(workDir)),
      timeoutSeconds_(timeoutSeconds), idle_(jobs) {}

bool ModelChecker::supportsCuts(const std::string& ebmc) {
    int pipe[2];
    if (::pipe(pipe) != 0) return false;
    const pid_t pid = fork();
    if (pid == 0) {
        dup2(pipe[1], 1);
        dup2(pipe[1], 2);
        close(pipe[0]);
        execlp(ebmc.c_str(), ebmc.c_str(), "--help", nullptr);
        _exit(127);
    }
    close(pipe[1]);
    std::string help;
    char buffer[4096];
    for (ssize_t n = 0; (n = read(pipe[0], buffer, sizeof buffer)) > 0;) help.append(buffer, n);
    close(pipe[0]);
    if (pid > 0) waitpid(pid, nullptr, 0);
    return help.find("--cutpoint") != std::string::npos;
}

std::vector<std::string> ModelChecker::command(const Question& question, int id) const {
    std::vector<std::string> words = {ebmc_, "--frontend", "slang-strict"};
    words.insert(words.end(), design_.files.begin(), design_.files.end());
    if (!question.monitor.empty()) {
        words.push_back(workDir_ + "/monitor" + std::to_string(id) + ".sv");
        std::ofstream(words.back()) << question.monitor;
    }
    for (const auto& define : design_.defines) words.insert(words.end(), {"-D", define});
    for (const auto& dir : design_.includeDirs) words.insert(words.end(), {"-I", dir});
    words.insert(words.end(), {"--top", design_.top});
    if (!design_.reset.empty())
        words.insert(words.end(), {"--reset", design_.top + "." + design_.reset +
                                                  (design_.resetActiveHigh ? "==1" : "==0")});
    if (question.property.empty()) return words;
    words.insert(words.end(), {"--property", question.property});
    for (const auto& net : question.cuts) words.insert(words.end(), {"--cutpoint", net});
    return words;
}

std::string ModelChecker::waveform(const Question& question, int id) const {
    return workDir_ + "/cex" + std::to_string(id) + "." + question.property + "_counterexample.vcd";
}

std::vector<std::string> ModelChecker::searching(const Question& question, int id,
                                                 int bound) const {
    auto words = command(question, id);
    words.insert(words.end(), {"--buechi", "--finite-prefix", "--bound", std::to_string(bound),
                               "--vcd", workDir_ + "/cex" + std::to_string(id)});
    return words;
}

ModelChecker::Verdict ModelChecker::race(const std::vector<std::vector<std::string>>& commands,
                                         int id, const std::string& property, int seconds) {
    {
        std::unique_lock<std::mutex> lock(mutex_);
        freed_.wait(lock, [&] { return idle_ > 0; });
        --idle_;
    }
    const auto begin = Clock::now();
    const auto deadline = begin + std::chrono::seconds(seconds > 0 ? seconds : timeoutSeconds_);
    struct Run {
        pid_t pid;
        std::string log;
    };
    std::vector<Run> running;
    for (const auto& command : commands) {
        const auto log = workDir_ + "/ebmc" + std::to_string(id) + "-" +
                         std::to_string(running.size()) + ".log";
        running.push_back({start(command, log), log});
        ++runs_;
    }

    Verdict verdict;
    std::string failure;
    std::size_t left = running.size();
    while (left > 0 && !conclusive(verdict.status) && Clock::now() < deadline) {
        for (std::size_t i = 0; i < running.size() && !conclusive(verdict.status); ++i) {
            auto& run = running[i];
            if (run.pid == 0 || waitpid(run.pid, nullptr, WNOHANG) != run.pid) continue;
            run.pid = 0;
            --left;
            const auto output = readFile(run.log);
            const auto status = statusOf(output, property);
            if (status.empty())
                failure = output.size() > 2000 ? output.substr(output.size() - 2000) : output;
            else
                verdict = {i, status};
        }
        if (left > 0 && !conclusive(verdict.status))
            std::this_thread::sleep_for(std::chrono::milliseconds(2));
    }
    for (const auto& run : running)
        if (run.pid != 0) killGroup(run.pid);
    {
        const std::lock_guard<std::mutex> lock(mutex_);
        ++idle_;
    }
    freed_.notify_one();
    microseconds_ +=
        std::chrono::duration_cast<std::chrono::microseconds>(Clock::now() - begin).count();
    std::error_code ignored;
    for (const auto& run : running) std::filesystem::remove(run.log, ignored);
    if (verdict.status.empty() && left == 0)
        throw std::runtime_error("EBMC gave no verdict on " + property + ":\n" + failure);
    return verdict;
}

ModelChecker::Properties ModelChecker::properties() {
    auto words = command({}, 0);
    words.insert(words.end(), {"--bound", "0"});
    const auto log = workDir_ + "/properties.log";
    const pid_t pid = start(words, log);
    while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {}
    const auto output = readFile(log);
    Properties properties;
    std::istringstream lines(output);
    for (std::string line; std::getline(lines, line);) {  // "[<name>] <expression>: <status>"
        const auto end = line.find("] "), colon = line.rfind(": ");
        if (line.rfind("[", 0) != 0 || end == std::string::npos || colon == std::string::npos)
            continue;
        const bool assumed = line.compare(colon, std::string::npos, ": ASSUMED") == 0;
        (assumed ? properties.assumed : properties.asserted).push_back(line.substr(1, end - 1));
    }
    if (properties.asserted.empty())
        throw std::runtime_error("EBMC finds no assertion in the design:\n" + output);
    return properties;
}

std::optional<std::string> ModelChecker::refute(const Question& question, int bound) {
    const int id = questions_++;
    if (race({searching(question, id, bound)}, id, question.property, 0).status != "REFUTED")
        return std::nullopt;
    return waveform(question, id);
}

Proof ModelChecker::prove(const Question& question, int bound, int seconds) {
    const int id = questions_++;
    constexpr int depths[] = {2, 8};
    std::vector<std::vector<std::string>> commands = {searching(question, id, bound)};
    const auto add = [&](const std::vector<std::string>& engine) {
        commands.push_back(command(question, id));
        commands.back().insert(commands.back().end(), {"--buechi", "--coi-seed"});
        commands.back().insert(commands.back().end(), engine.begin(), engine.end());
    };
    for (const int depth : depths) add({"--k-induction", "--bound", std::to_string(depth)});
    add({"--new-ic3"});
    const auto verdict = race(commands, id, question.property, seconds);
    if (verdict.status == "PROVED")
        return {Proof::Status::Proved, {}, verdict.command < 3 ? depths[verdict.command - 1] : 0};
    if (verdict.status != "REFUTED") return {};
    if (verdict.command == 0) return {Proof::Status::Refuted, waveform(question, id), 0};
    for (int deeper = bound; deeper <= 16 * bound; deeper *= 2)
        if (auto path = refute(question, deeper)) return {Proof::Status::Refuted, *path, 0};
    return {};
}

}  // namespace ag
}  // namespace smart
