#include "AutomatonToSva.h"

#include <algorithm>
#include <cctype>
#include <map>
#include <sstream>
#include <tuple>

namespace smart {
namespace automaton {
namespace {

std::string number(int width, const std::vector<std::uint64_t>& limbs) {
    std::ostringstream os;
    os << width;
    if (width <= 64) {
        os << "'d" << limbs.front();
        return os.str();
    }
    os << "'h" << std::hex;
    std::string digits;
    for (auto limb = limbs.rbegin(); limb != limbs.rend(); ++limb) {
        std::ostringstream part;
        part << std::hex << *limb;
        digits += std::string(16 - part.str().size(), '0') + part.str();
    }
    const auto first = digits.find_first_not_of('0');
    os << (first == std::string::npos ? "0" : digits.substr(first));
    return os.str();
}

// Whether the text is one name, with selects at most, and so an operand as it is.
bool isReference(const std::string& text) {
    int depth = 0;
    for (const char c : text) {
        if (c == ']') --depth;
        if (depth == 0 && !std::isalnum(static_cast<unsigned char>(c)) &&
            std::string("_$.[]").find(c) == std::string::npos)
            return false;
        if (c == '[') ++depth;
    }
    return true;
}

bool isHistory(const Cube& cube) {
    return std::any_of(cube.begin(), cube.end(),
                       [](const Literal& literal) { return literal.atom.isHistory(); });
}

class Writer {
public:
    Writer(const std::vector<InterfaceSignal>& signals, const SvaOptions& options)
        : signals_(signals), options_(options) {}

    std::string literal(const Literal& literal, bool negate = false) const {
        using Kind = Atom::Kind;
        const Atom& atom = literal.atom;
        const bool plain = literal.positive != negate;
        const auto& a = signals_[atom.a];
        const std::string left = operand(a);
        const auto compare = [&](const std::string& x, const char* yes, const char* no,
                                 const std::string& y) { return x + (plain ? yes : no) + y; };
        switch (atom.kind) {
            case Kind::True:
            case Kind::Past: return (plain ? "" : "!") + left;
            case Kind::Stable: return (plain ? "$stable(" : "!$stable(") + left + ")";
            case Kind::Equal: return compare(left, " == ", " != ", operand(signals_[atom.b]));
            case Kind::Less: return compare(left, " < ", " >= ", operand(signals_[atom.b]));
            case Kind::EqualConst:
                return compare(left, " == ", " != ", number(a.width, atom.constant));
            case Kind::AtMostConst: {
                const bool zero = std::all_of(atom.constant.begin(), atom.constant.end(),
                                              [](std::uint64_t limb) { return limb == 0; });
                return compare(left, zero ? " == " : " <= ", zero ? " != " : " > ",
                               number(a.width, atom.constant));
            }
            case Kind::SumAtMostConst: {  // widened by a bit: the sum must not wrap
                const auto& b = signals_[atom.b];
                const int width = std::max(a.width, b.width) + 1;
                const auto extend = [&](const InterfaceSignal& signal) {
                    return "{" + std::to_string(width - signal.width) + "'d0, " + operand(signal) + "}";
                };
                return compare(extend(a) + " + " + extend(b), " <= ", " > ",
                               number(width, atom.constant));
            }
        }
        return {};
    }

    std::string all(const Cube& cube) const { return join(cube, " && ", false); }

    // What must hold for the cube not to: a |-> b where that reads better than
    // !(a && b). `given` is one more condition, or empty.
    std::string forbid(const std::string& given, const Cube& cube) const {
        // The consequent is the least simple literal, if its negation is not
        // just a negated signal.
        const Literal* consequent = nullptr;
        for (const auto& literal : cube) {
            if (literal.atom.kind == Atom::Kind::True && literal.positive) continue;
            if (consequent == nullptr || literal.atom.kind >= consequent->atom.kind)
                consequent = &literal;
        }
        Cube rest;
        for (const auto& literal : cube)
            if (&literal != consequent) rest.push_back(literal);
        std::string then;
        if (consequent != nullptr) {
            then = literal(*consequent, true);
        } else {
            then = rest.size() == 1 ? literal(rest.front(), true) : "!(" + all(rest) + ")";
            if (rest.empty()) then = "1'b0";
            rest.clear();
        }
        std::string when = given;
        if (!rest.empty()) when += (when.empty() ? "" : " && ") + all(rest);
        return when.empty() ? then : "(" + when + ") |-> (" + then + ")";
    }
    // The same without |->, for where only a Boolean may stand.
    std::string forbidBoolean(const Cube& cube) const {
        return cube.empty() ? "1'b0" : "(" + join(cube, " || ", true) + ")";
    }

    std::string property(const std::string& body) const {
        return options_.reset.empty() ? body : "disable iff (" + options_.reset + ") " + body;
    }

    static std::string operand(const InterfaceSignal& signal) {
        const bool reference = isReference(signal.name);
        if (reference && !signal.isSigned) return signal.name;
        // An escaped identifier ends at white space only.
        const std::string text =
            signal.name + (signal.name.find('\\') == std::string::npos ? "" : " ");
        return signal.width == 1 && !signal.isSigned ? "(" + text + ")" : "{" + text + "}";
    }

private:
    std::string join(const Cube& cube, const char* separator, bool negate) const {
        std::string text;
        for (const auto& part : cube) {
            if (!text.empty()) text += separator;
            const bool compound = part.atom.kind > Atom::Kind::Stable && cube.size() > 1;
            text += compound ? "(" + literal(part, negate) + ")" : literal(part, negate);
        }
        return text.empty() ? "1'b1" : text;
    }

    const std::vector<InterfaceSignal>& signals_;
    const SvaOptions& options_;
};

// Whether the second state says no more than "edges[0][1] held in the previous
// cycle": wherever state 1 does not reject, it stays in state 1 exactly when
// state 0 would enter it. With `everywhere`, also where it does. Decided over
// all valuations of the predicates, as if they were independent, so a yes is
// always right.
bool remembersOneCycle(const SafetyAutomaton& automaton, bool everywhere = false) {
    if (automaton.states != 2 || !automaton.violations[0].empty()) return false;
    const auto key = [](const Atom& a) { return std::tie(a.kind, a.a, a.b, a.constant); };
    std::map<decltype(key(Atom{})), int> index;
    const auto &enter = automaton.edges[0][1], &leave = automaton.edges[1][0];
    for (const auto* guard : {&enter, &leave, &automaton.violations[1], &automaton.always})
        for (const auto& cube : *guard)
            for (const auto& literal : cube)
                index.emplace(key(literal.atom), static_cast<int>(index.size()));
    if (index.size() > 16) return false;
    for (std::uint32_t valuation = 0; valuation >> index.size() == 0; ++valuation) {
        const auto holds = [&](const Guard& guard) {
            return std::any_of(guard.begin(), guard.end(), [&](const Cube& cube) {
                return std::all_of(cube.begin(), cube.end(), [&](const Literal& literal) {
                    return (valuation >> index.at(key(literal.atom)) & 1) == literal.positive;
                });
            });
        };
        const bool rejects = holds(automaton.always) || holds(automaton.violations[1]);
        if ((everywhere || !rejects) && holds(enter) == holds(leave)) return false;
    }
    return true;
}

// The learner may as well start in the state that remembers the condition, if
// that state rejects by history only and so never in the first cycle. The same
// automaton with its states exchanged then has the form above.
SafetyAutomaton startIdle(const SafetyAutomaton& automaton) {
    if (automaton.states != 2 || automaton.violations[0].empty()) return automaton;
    const auto plainEdge = [](const Guard& guard) {
        return std::none_of(guard.begin(), guard.end(), isHistory);
    };
    if (!std::all_of(automaton.violations[0].begin(), automaton.violations[0].end(), isHistory) ||
        !plainEdge(automaton.edges[0][1]) || !plainEdge(automaton.edges[1][0]))
        return automaton;
    auto swapped = automaton;
    std::swap(swapped.violations[0], swapped.violations[1]);
    std::swap(swapped.edges[0][1], swapped.edges[1][0]);
    return remembersOneCycle(swapped, true) ? swapped : automaton;
}

}  // namespace

std::string numberText(int width, const std::vector<std::uint64_t>& limbs) {
    return number(width, limbs);
}
std::string operandText(const InterfaceSignal& signal) { return Writer::operand(signal); }

Sva toSva(const std::vector<InterfaceSignal>& signals, const SafetyAutomaton& learned,
          const SvaOptions& options) {
    const auto automaton = startIdle(learned);
    const Writer writer(signals, options);
    Sva sva;
    const std::string state = options.name + "_state", started = options.name + "_started";
    bool needsStarted = false;
    // A cube with a history literal says nothing about a first cycle.
    const auto startedIf = [&](bool condition) {
        needsStarted = needsStarted || condition;
        return condition ? started : std::string();
    };

    const auto rejectsOn = [&](const std::string& given, const Cube& cube) {
        if (!options.plain) return;
        sva.rejects += (sva.rejects.empty() ? "(" : " || (") +
                       (given.empty() ? "" : given + " && ") + writer.all(cube) + ")";
    };

    Guard invariants = automaton.always;
    if (automaton.states == 1)  // what a single state rejects is one as well
        for (const auto& guard : automaton.violations)
            invariants.insert(invariants.end(), guard.begin(), guard.end());
    for (const auto& cube : invariants) {
        if (options.plain) rejectsOn(startedIf(isHistory(cube)), cube);
        if (isHistory(cube) && !options.plain)
            sva.properties.push_back(writer.property("##1 " + writer.forbidBoolean(cube)));
        else
            sva.properties.push_back(
                writer.property(writer.forbid(startedIf(isHistory(cube)), cube)));
    }

    const bool monitor =
        automaton.states > 1 && (options.plain || !remembersOneCycle(automaton));
    if (automaton.states > 1 && !monitor) {
        for (const auto& trigger : automaton.edges[0][1])
            for (const auto& cube : automaton.violations[1])
                sva.properties.push_back(writer.property(
                    (isHistory(trigger) ? "##1 (" : "(") + writer.all(trigger) + ") |=> " +
                    writer.forbidBoolean(cube)));
    }

    std::ostringstream moves;
    int bits = 1;
    while (1 << bits < automaton.states) ++bits;
    const auto value = [&](int q) { return std::to_string(bits) + "'d" + std::to_string(q); };
    if (monitor) {
        for (int q = 0; q < automaton.states; ++q) {
            // Only state 0 can be the state of a first cycle.
            for (const auto& cube : automaton.violations[q]) {
                std::string given = state + " == " + value(q);
                if (const auto guard = startedIf(q == 0 && isHistory(cube)); !guard.empty())
                    given += " && " + guard;
                rejectsOn(given, cube);
                sva.properties.push_back(writer.property(writer.forbid(given, cube)));
            }
            std::string arm;
            for (int r = 0; r < automaton.states; ++r) {
                std::string condition;
                bool certain = false;
                for (const auto& cube : automaton.edges[q][r]) {
                    certain = certain || cube.empty();
                    auto text = writer.all(cube);
                    if (const auto guard = startedIf(q == 0 && isHistory(cube)); !guard.empty())
                        text = guard + " && " + text;
                    condition += (condition.empty() ? "(" : " || (") + text + ")";
                }
                if (condition.empty()) continue;
                arm += arm.empty() ? "" : " else ";
                if (!certain)
                    arm += "if (" + (automaton.edges[q][r].size() == 1
                                         ? condition.substr(1, condition.size() - 2)
                                         : condition) + ") ";
                arm += state + " <= " + value(r) + ";";
                if (certain) break;  // later targets are never reached
            }
            if (!arm.empty()) moves << "      " << value(q) << ": " << arm << "\n";
        }
    }

    if (options.plain && sva.rejects.empty()) sva.rejects = "1'b0";
    if (!monitor && !needsStarted) return sva;
    std::ostringstream os;
    if (monitor)
        os << "  logic [" << bits - 1 << ":0] " << state << " = " << value(0) << ";\n";
    if (needsStarted) os << "  logic " << started << " = 1'b0;\n";
    os << "  always @(posedge " << options.clock << ")\n    ";
    if (!options.reset.empty()) {
        os << "if (" << options.reset << ") begin";
        if (monitor) os << " " << state << " <= " << value(0) << ";";
        if (needsStarted) os << " " << started << " <= 1'b0;";
        os << " end\n    else ";
    }
    os << "begin\n";
    if (needsStarted) os << "      " << started << " <= 1'b1;\n";
    if (!moves.str().empty())
        os << "      case (" << state << ")\n" << moves.str() << "      default: ;\n      endcase\n";
    os << "    end\n";
    sva.monitor = os.str();
    return sva;
}

std::string toModuleItems(const Sva& sva, const SvaOptions& options) {
    std::string text = sva.monitor;
    for (const auto& property : sva.properties)
        text += "  assert property (@(posedge " + options.clock + ") " + property + ");\n";
    return text;
}

}  // namespace automaton
}  // namespace smart
