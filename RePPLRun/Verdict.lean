module

public import Lean.Util.CollectAxioms
public import RePPLRun.Candidate
public meta import Lean.Util.CollectAxioms
public meta import RePPL.Choir.Run.Packed

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! The verdict on a candidate, computed only where every check has passed.

A run is confirmed when three things hold. Each constant the term names from
the current file has checked, which covers the certificate because an answer's
definition checks only when its proofs do. No constant the term names, imported
ones included, rests on an axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. And the kernel finds the packed program that was lowered, its
argument and result types included, definitionally equal to `Delivered.packed`
of the term it came from, by reflecting the evaluated value back into an
`Expr` (`RePPL.Ch.Surface.Reflect`) and comparing. That comparison trusts only
the kernel: exposure, the compiler and the evaluation are all checked by it. A
comparison that cannot finish, for a resource limit or an exception, leaves the
run *unconfirmed*, which is neither confirmed nor invalidated.

The environment a verdict reads must be one in which every constant passed the
kernel: ordinary elaboration once its checks resolve, or a clean checker's. A
notebook's reactive lane may add constants without checking them, so it never
computes a verdict. Two things hold that line. `RePPLRun.Candidate`,
which is all a reactive lane needs, does not import this module. And every
function here that computes a verdict refuses once its process has entered the
reactive lane (`RePPLRun.Candidate.enterReactive`), whatever imported it. -/

set_option autoImplicit false

open Lean Elab Meta

namespace RePPLRun.Verdict

open RePPL.Ch

/-- Refuse in a process that has entered the reactive lane. -/
def requireClean : CoreM Unit := do
  unless (← Candidate.lane) == .clean do
    throwError "a verdict is computed only in a clean lane, and this process is reactive"

/-- The axioms a confirmed run's certificate may rest on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The verdict on a run, once every earlier check has resolved. -/
inductive _root_.RePPLRun.Verdict where
  | confirmed
  | invalidated (reason : MessageData)
  | unconfirmed (reason : MessageData)

/-- The constants whose axioms `judge` audits, each once: every constant the
term names before exposure, imported ones included, then `sources` and
`Delivered.packed`, which the kernel comparison unfolds. A term that selects
an answer's exhibit still names the answer, so its certificate is audited. -/
def auditRoots (source : Expr) (sources : Array Name) : Array Name := Id.run do
  let mut roots := source.getUsedConstants
  for constant in sources.push ``RePPL.Choir.Run.Packed.Delivered.packed do
    unless roots.contains constant do roots := roots.push constant
  return roots

/-- Judge a run whose packed program `lowered` came from `source`, where
`sources` are the constants `source` names from the current file. Each of
`sources` must have checked, and no constant `auditRoots` lists may rest on
an axiom outside `standardAxioms`; an invalidation names each one that does,
program definitions and certificates alike, with the axioms it rests on. Only
then does the kernel compare `lowered` with `source`, packed. -/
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

/-- Judge a candidate's packed program against its source. -/
def _root_.RePPLRun.Candidate.judge (candidate : Candidate) (checked : Kernel.Environment) :
    CoreM Verdict :=
  Verdict.judge checked candidate.source.current candidate.source.term candidate.packed

end RePPLRun.Verdict
