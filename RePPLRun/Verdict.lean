module

public import Lean.Util.CollectAxioms
public import RePPLRun.Candidate
public meta import Lean.Util.CollectAxioms
public meta import RePPL.Choir.Run.Packed

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Checking a provisional run

Suppose we run a sampler extracted from an answer while Lean is checking its
proof. To confirm the run we have to check both the proof's assumptions and
the identity of the program we compiled.

1. Check that the kernel accepted each declaration from this file that the
   original term names. For a projection such as `answer.exhibit`, this
   includes the definition of `answer` and hence its proof.
2. Collect the axioms used by those declarations, the imported constants in
   the term, and `Delivered.packed`. We allow `propext`, `Classical.choice`
   and `Quot.sound`.
3. Reflect the packed program back into a Lean expression and ask the kernel
   whether it is definitionally equal to `Delivered.packed` applied to the
   original term. This comparison includes the argument and result types.

A failed check invalidates the run. If the kernel runs out of resources or
raises an exception during the comparison, the run remains unconfirmed.

A reactive notebook process can install unchecked declarations. It can import
`RePPLRun.Candidate` on its own to prepare programs. Even if it imports this
module, `requireClean` prevents it from issuing a verdict once it has called
`enterReactive`. -/

set_option autoImplicit false

open Lean Elab Meta

namespace RePPLRun.Verdict

open RePPL.Ch

/-- Reject a request for a verdict in a reactive notebook process. -/
def requireClean : CoreM Unit := do
  unless (← Candidate.lane) == .clean do
    throwError "a verdict is computed only in a clean lane, and this process is reactive"

/-- Axioms allowed in the dependencies of a confirmed run. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The result of checking a candidate against its source. -/
inductive _root_.RePPLRun.Verdict where
  | confirmed
  | invalidated (reason : MessageData)
  | unconfirmed (reason : MessageData)

/-- Collect each constant to audit once. We inspect the term before extracting
the program so that `answer.exhibit` still names the answer and its proof.
Include `sources` and the packing function the kernel unfolds during the
comparison. -/
def auditRoots (source : Expr) (sources : Array Name) : Array Name := Id.run do
  let mut roots := source.getUsedConstants
  for constant in sources.push ``RePPL.Choir.Run.Packed.Delivered.packed do
    unless roots.contains constant do roots := roots.push constant
  return roots

/-- Check that `checked` contains the declarations in `sources` and that all
the dependencies of the run use only `standardAxioms`. If the audit fails,
report the offending declarations and their axioms. Otherwise compare
`lowered` with the packed source term in the kernel. -/
def judge (checked : Kernel.Environment) (sources : Array Name) (source : Expr)
    (lowered : RePPL.Choir.Run.Packed) : CoreM Verdict := do
  requireClean
  let missing := sources.filter fun constant => (checked.find? constant).isNone
  unless missing.isEmpty do return .invalidated m!"{missing} failed to check"
  let mut resting : Array MessageData := #[]
  for constant in auditRoots source sources do
    let outside := (← collectAxioms constant).filter (!standardAxioms.contains ·)
    unless outside.isEmpty do resting := resting.push m!"`{constant}` rests on {outside}"
  unless resting.isEmpty do return .invalidated (.joinSep resting.toList "; ")
  let packedSource := mkApp (mkConst ``RePPL.Choir.Run.Packed.Delivered.packed) source
  try
    match Kernel.isDefEq (← getEnv) {} (toExpr lowered) packedSource with
    | .ok true => return .confirmed
    | .ok false => return .invalidated m!"the program lowered differs from the term"
    | .error error =>
      return .unconfirmed m!"the kernel could not compare the program lowered with the term: \
        {error.toMessageData {}}"
  catch error =>
    return .unconfirmed m!"the comparison of the program lowered with the term failed: \
      {error.toMessageData}"

/-- Check the candidate's packed program against the source term recorded
before evaluation. -/
def _root_.RePPLRun.Candidate.judge (candidate : Candidate) (checked : Kernel.Environment) :
    CoreM Verdict :=
  Verdict.judge checked candidate.source.current candidate.source.term candidate.packed

end RePPLRun.Verdict
