// Spec tests for the MUS/MSA port. The properties that matter: which
// variables an assertion set leaves free, and that the minimiser drops only
// assertions the rest already imply.

#include <algorithm>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

#include "Mus.h"

namespace {

int failures = 0;

void check(bool condition, const std::string& what) {
    if (condition) {
        std::cout << "ok  " << what << "\n";
    } else {
        std::cout << "FAIL " << what << "\n";
        ++failures;
    }
}

std::string tempDir() {
    const char* dir = std::getenv("TMPDIR");
    return dir != nullptr ? dir : "/tmp";
}

std::string write(const std::string& name, const std::string& content) {
    const std::string path = tempDir() + "/smart_mus_" + name;
    std::ofstream out(path);
    out << content;
    return path;
}

void testUnderspecified() {
    // b is pinned by the assertion; a and c are not mentioned at all, so they
    // stay underspecified and are what the next round should draw from.
    const auto variables = write("vars.txt", "a\nb\nc\n");
    const auto sl = write("res.sl",
        "(define-fun inv ((a Bool) (b Bool)) Bool b)\n");

    const auto result = smart::mus::getMus(variables, sl, 30);
    check(result.underspecified.count("a") == 1, "an unconstrained variable is underspecified");
    check(result.underspecified.count("c") == 1, "so is one the assertions never mention");
    check(result.underspecified.count("b") == 0, "a pinned variable is not");
    std::remove(variables.c_str());
    std::remove(sl.c_str());
}

void testBitVectorBodies() {
    // Parsing has to cope with BitVec sorts and their operators, not just Bool.
    const auto variables = write("vars_bv.txt", "w\nx\n");
    const auto sl = write("res_bv.sl",
        "(define-fun inv ((w (_ BitVec 8)) (x Bool)) Bool "
        "(and x (bvult w (_ bv7 8))))\n");

    const auto result = smart::mus::getMus(variables, sl, 30);
    check(result.groups >= 1, "a bit-vector body parses and yields a group");
    std::remove(variables.c_str());
    std::remove(sl.c_str());
}

void testEmptyInputs() {
    const auto variables = write("vars_empty.txt", "a\nb\n");
    const auto sl = write("res_empty.sl", "");
    const auto result = smart::mus::getMus(variables, sl, 30);
    check(result.underspecified.size() == 2,
          "with no assertions every variable is underspecified");
    std::remove(variables.c_str());
    std::remove(sl.c_str());
}

void testMinimiser() {
    // The second line is implied by the first, so it should go; a third,
    // independent one must stay.
    const auto in = write("min_in.sl",
        "(define-fun inv ((a Bool) (b Bool)) Bool (and a b))\n"
        "(define-fun inv ((a Bool) (b Bool)) Bool a)\n"
        "(define-fun inv ((c Bool)) Bool c)\n");
    const auto out = write("min_out.sl", "");

    const auto result = smart::mus::minimiseAssertions(in, out, 30);
    check(result.before == 3, "all three definitions were read");
    check(result.after < result.before, "an implied assertion is dropped");
    check(result.after >= 2, "and the independent one is kept");

    std::ifstream check_out(out);
    std::string written((std::istreambuf_iterator<char>(check_out)),
                        std::istreambuf_iterator<char>());
    check(written.find("(and a b)") != std::string::npos,
          "the strongest assertion survives");
    std::remove(in.c_str());
    std::remove(out.c_str());
}

void testExpiredDeadlineSkipsGroups() {
    // Three independent nontrivial groups under an already-expired deadline
    // must mark timedOut without launching fresh solver queries for each group.
    const auto variables = write("vars_timeout.txt", "a1\na2\nb1\nb2\nc1\nc2\n");
    const auto sl = write("res_timeout.sl",
        "(define-fun inv ((a1 Bool) (a2 Bool)) Bool (or a1 a2))\n"
        "(define-fun inv ((b1 Bool) (b2 Bool)) Bool (or b1 b2))\n"
        "(define-fun inv ((c1 Bool) (c2 Bool)) Bool (or c1 c2))\n");

    const auto result = smart::mus::getMus(variables, sl, 0);
    check(result.groups == 3, "three independent groups are detected");
    check(result.timedOut, "expired deadline sets timedOut");
    check(result.assignments.empty(),
          "expired deadline skips solver queries across all nontrivial groups");
    std::remove(variables.c_str());
    std::remove(sl.c_str());

    // Minimiser with an already-expired deadline conservatively keeps all assertions.
    const auto in = write("min_timeout_in.sl",
        "(define-fun inv ((a Bool) (b Bool)) Bool (and a b))\n"
        "(define-fun inv ((a Bool) (b Bool)) Bool a)\n");
    const auto out = write("min_timeout_out.sl", "");
    const auto minResult = smart::mus::minimiseAssertions(in, out, 0);
    check(minResult.before == 2 && minResult.after == 2,
          "minimiser under expired deadline conservatively keeps all assertions");
    std::remove(in.c_str());
    std::remove(out.c_str());
}

void testMinimalSubset() {
    using Set = std::vector<int>;
    int asked = 0;
    // Has 1 and one of 4 and 5.
    const auto holds = [&](const Set& s) {
        ++asked;
        const auto has = [&](int i) { return std::find(s.begin(), s.end(), i) != s.end(); };
        return has(1) && (has(4) || has(5));
    };
    check(smart::mus::minimalSubset({0, 1, 2, 3, 4, 5}, holds) == Set({1, 5}) && asked == 6,
          "a minimal subset is found with one question for each element");
    check(smart::mus::minimalSubset({5, 3, 0, 1, 2, 4}, holds) == Set({1, 4}),
          "the order decides between two minimal subsets");
    check(smart::mus::minimalSubset({2, 0, 1}, [](const Set&) { return true; }).empty(),
          "what always holds needs no element");
    check(smart::mus::minimalSubset({2, 0, 1}, [](const Set& s) { return s.size() == 3; }) ==
              Set({0, 1, 2}),
          "nothing is given up when every element is needed");

    // Exhaustively over 4 elements: every monotone property given by two sets
    // of which it needs one.
    bool minimal = true;
    for (int a = 0; a < 16; ++a)
        for (int b = 0; b < 16; ++b) {
            const auto needs = [&](const Set& s) {
                int bits = 0;
                for (const int i : s) bits |= 1 << i;
                return (bits & a) == a || (bits & b) == b;
            };
            const auto found = smart::mus::minimalSubset({3, 1, 0, 2}, needs);
            minimal = minimal && needs(found);
            for (std::size_t i = 0; i < found.size(); ++i) {
                auto less = found;
                less.erase(less.begin() + static_cast<std::ptrdiff_t>(i));
                minimal = minimal && !needs(less);
            }
        }
    check(minimal, "no result can do without one of its elements");
}

}  // namespace

void testCausalCut() {
    // Violated once signal 2 is free together with signal 0 or 3.
    const auto refute = [](const std::vector<int>& freed) -> std::optional<std::string> {
        const auto has = [&](int i) { return std::count(freed.begin(), freed.end(), i) != 0; };
        if (!has(2) || !(has(0) || has(3))) return std::nullopt;
        std::string trace;
        for (const int i : freed) trace += std::to_string(i);
        return trace;
    };
    const auto cut = smart::mus::minimalCausalCut({4, 3, 1, 0, 2}, refute);
    check(cut && cut->signals == std::vector<int>({0, 2}) && cut->counterexample == "02",
          "the causal cut is minimal and comes with its own counterexample");
    check(!smart::mus::minimalCausalCut({0, 1, 3}, refute), "no violation, no causal cut");
}

int main() {
    testMinimalSubset();
    testCausalCut();
    testUnderspecified();
    testBitVectorBodies();
    testEmptyInputs();
    testMinimiser();
    testExpiredDeadlineSkipsGroups();

    if (failures != 0) {
        std::cout << failures << " mus test(s) failed\n";
        return 1;
    }
    std::cout << "all mus tests passed\n";
    return 0;
}
