#include "ModelChecker.h"

#include <algorithm>
#include <cerrno>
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

std::string readFile(const std::string& path) {
    std::ifstream in(path);
    std::ostringstream text;
    text << in.rdbuf();
    return text.str();
}

// Running processes, and what they started. None outlives this object.
class Processes {
public:
    ~Processes() {
        for (const auto& run : runs_)
            if (run.pid != 0) end(run.pid);
        std::error_code ignored;
        for (const auto& run : runs_) std::filesystem::remove(run.log, ignored);
    }
    void add(const std::vector<std::string>& command, const std::string& log) {
        runs_.push_back({0, log});
        runs_.back().pid = start(command, log);
    }
    std::size_t size() const { return runs_.size(); }
    // The output of process i once it has ended, and only then. Empty text if it
    // did not end by itself: what it printed before a crash is no answer.
    std::optional<std::string> finished(std::size_t i) {
        siginfo_t info{};
        // It is left unreaped until its group is gone, so that the number of the
        // group cannot be another one's by then.
        if (runs_[i].pid == 0 ||
            waitid(P_PID, static_cast<id_t>(runs_[i].pid), &info, WEXITED | WNOHANG | WNOWAIT) != 0 ||
            info.si_pid == 0)
            return std::nullopt;
        end(runs_[i].pid);
        runs_[i].pid = 0;
        return info.si_code == CLD_EXITED ? readFile(runs_[i].log) : std::string();
    }

private:
    static void end(pid_t pid) {
        kill(-pid, SIGKILL);
        while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {}
    }
    struct Run {
        pid_t pid;
        std::string log;
    };
    std::vector<Run> runs_;
};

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
    if (::pipe2(pipe, O_CLOEXEC) != 0) return false;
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
    if (!design_.reset.empty())  // sized: a signed bit that is set does not equal 1
        words.insert(words.end(), {"--reset", design_.top + "." + design_.reset +
                                                  (design_.resetActiveHigh ? "==1'b1" : "==1'b0")});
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
    struct Turn {  // one of `jobs`, given back whatever happens
        explicit Turn(ModelChecker& checker) : checker(checker) {
            std::unique_lock<std::mutex> lock(checker.mutex_);
            checker.freed_.wait(lock, [&] { return checker.idle_ > 0; });
            --checker.idle_;
        }
        ~Turn() {
            {
                const std::lock_guard<std::mutex> lock(checker.mutex_);
                ++checker.idle_;
            }
            checker.freed_.notify_one();
        }
        ModelChecker& checker;
    } turn(*this);
    const auto begin = Clock::now();
    const auto deadline = begin + std::chrono::seconds(seconds > 0 ? seconds : timeoutSeconds_);

    Verdict verdict;
    std::string failure;
    std::size_t left = commands.size();
    {
        Processes running;
        for (const auto& command : commands) {
            running.add(command, workDir_ + "/ebmc" + std::to_string(id) + "-" +
                                     std::to_string(running.size()) + ".log");
            ++runs_;
        }
        while (left > 0 && !conclusive(verdict.status) && Clock::now() < deadline) {
            for (std::size_t i = 0; i < running.size() && !conclusive(verdict.status); ++i) {
                const auto output = running.finished(i);
                if (!output) continue;
                --left;
                const auto status = statusOf(*output, property);
                if (status.empty())
                    failure = output->size() > 2000 ? output->substr(output->size() - 2000) : *output;
                else
                    verdict = {i, status};
            }
            if (left > 0 && !conclusive(verdict.status))
                std::this_thread::sleep_for(std::chrono::milliseconds(2));
        }
    }
    microseconds_ +=
        std::chrono::duration_cast<std::chrono::microseconds>(Clock::now() - begin).count();
    if (verdict.status.empty() && left == 0)
        throw std::runtime_error("EBMC gave no verdict on " + property + ":\n" + failure);
    return verdict;
}

ModelChecker::Properties ModelChecker::properties() {
    auto words = command({}, 0);
    words.insert(words.end(), {"--bound", "0"});
    Processes running;
    running.add(words, workDir_ + "/properties.log");
    const auto deadline = Clock::now() + std::chrono::seconds(timeoutSeconds_);
    std::optional<std::string> output;
    while (!(output = running.finished(0))) {
        if (Clock::now() >= deadline)
            throw std::runtime_error("EBMC did not list the properties within " +
                                     std::to_string(timeoutSeconds_) + " s");
        std::this_thread::sleep_for(std::chrono::milliseconds(2));
    }
    return parseProperties(*output);
}

ModelChecker::Properties ModelChecker::parseProperties(const std::string& output) {
    Properties properties;
    std::istringstream lines(output);
    for (std::string line; std::getline(lines, line);) {  // "[<name>] <expression>: <status>"
        const auto end = line.find("] "), colon = line.rfind(": ");
        if (line.rfind("[", 0) != 0 || end == std::string::npos || colon == std::string::npos)
            continue;
        // PROVED says of a cover property that it can happen, which it may do only
        // because nets are cut.
        if (line.compare(end + 2, 6, "cover ") == 0) continue;
        const bool assumed = line.compare(colon, std::string::npos, ": ASSUMED") == 0;
        (assumed ? properties.assumed : properties.asserted).push_back(line.substr(1, end - 1));
    }
    if (properties.asserted.empty())
        throw std::runtime_error("EBMC finds no assertion in the design:\n" + output);
    return properties;
}

std::optional<bool> ModelChecker::hasRun(int cycles, int seconds) {
    const std::string name = "smart_ag_run", last = std::to_string(cycles);
    const std::string source =
        "module " + name + " (input wire clk);\n"
        "  reg [31:0] cycle = 0;\n"
        "  always @(posedge clk) cycle <= cycle + 1;\n"
        "  ends: assert property (@(posedge clk) cycle != 32'd" + last + ");\n"
        "endmodule\n"
        "bind " + design_.top + " " + name + " " + name + " (.clk(" + design_.clock + "));\n";
    const Question question{source, design_.top + "." + name + ".ends", {}};
    const int id = questions_++;
    const auto status = race({searching(question, id, cycles)}, id, question.property, seconds).status;
    std::error_code ignored;
    std::filesystem::remove(waveform(question, id), ignored);
    if (status.empty()) return std::nullopt;
    return status == "REFUTED";
}

std::optional<std::string> ModelChecker::refute(const Question& question, int bound, int seconds) {
    const int id = questions_++;
    if (race({searching(question, id, bound)}, id, question.property, seconds).status != "REFUTED")
        return std::nullopt;
    return waveform(question, id);
}

std::optional<std::string> ModelChecker::refuteFrom(const Question& question, int bound) {
    const auto begin = Clock::now();
    for (int deeper = std::max(bound, 1), i = 0; i < 5; ++i, deeper *= 2) {
        const auto spent = std::chrono::duration_cast<std::chrono::seconds>(Clock::now() - begin).count();
        if (spent >= timeoutSeconds_) break;
        if (auto path = refute(question, deeper, timeoutSeconds_ - static_cast<int>(spent))) return path;
    }
    return std::nullopt;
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
    if (auto path = refuteFrom(question, bound)) return {Proof::Status::Refuted, *path, 0};
    return {};
}

}  // namespace ag
}  // namespace smart
