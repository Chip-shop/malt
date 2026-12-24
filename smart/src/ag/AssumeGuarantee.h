// `smart --ag`: prove an assertion inside one child of a design from a learned
// contract between the child and the rest of the design.
//
// Writes, into the working directory, a report to read (report.md), the
// contract as a module that is bound into the design (contract.sv), and a
// Crisp task that proves the same again without this program (proof.salt).

#ifndef SMART_AG_ASSUMEGUARANTEE_H
#define SMART_AG_ASSUMEGUARANTEE_H

#include "Engine.h"
#include "Options.h"
#include "Pipeline.h"

namespace smart {
namespace ag {

// Success only when the goal is proved. `outcome`, if given, says more.
pipeline::ExitCode proveWithContract(const pipeline::Options& options,
                                     Outcome* outcome = nullptr);

}  // namespace ag
}  // namespace smart

#endif  // SMART_AG_ASSUMEGUARANTEE_H
