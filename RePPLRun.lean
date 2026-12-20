module

public import RePPLRun.Candidate
public import RePPLRun.Verdict
public import RePPLRun.State
public meta import RePPLRun.Candidate
public meta import RePPLRun.State
public meta import RePPLRun.Verdict
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.Match
import all Lean.ReservedNameAction
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.ReservedNameAction
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Run a delivered program while its certificate is still being checked.

A request answered by `derive` or `apply_rule` holds two things: the exhibit, the
Church program the answer delivers, and the certificate, the proof that the
program answers the request. We want the program's artifact as soon as it
exists, and we want no result to count until the certificate has checked.
`#run name := term` gives both. It prepares `term`'s candidate within moments
of its elaboration (`RePPLRun.Candidate`), reports it *provisional*, and
later reports it *confirmed*, *invalidated* or *unconfirmed* when the checks
resolve (`RePPLRun.Verdict`).

Lean already checks each declaration in the kernel on a task beside
elaboration, so the checks are not what delays a run. The delay comes from the
compiler: its environment extensions are read in the `sync` mode, which waits
for every kernel check earlier in the file. A candidate keeps the compiler off
the file's environment, so nothing it does waits.

What a run does with its candidate depends on what the file imports. Ordinary
Lake over this library writes the module and reports its size: it executes
nothing and needs no native code. A module that executes programs registers
an `Executor` from its `initialize` (`registerExecutor`), and the run hands it
the candidate. The
church package's executor compiles the written bytes and calls them from a
fixed seed (`Church.Run`). Either way the verdict follows from the same
candidate, through one elaborator.

The verdict is computed only in a clean lane, by a task that waits for every
kernel check before `#run`. A notebook's reactive lane builds candidates and
never reaches this elaborator: it refuses there.

`set_option church.run.timing true` adds each phase's wall-clock time to the
messages, counted from the last `#run_clock` when there is one.
`church.run.budget` sets the attempts a guarded loop may take, which the
lowering writes into the module, so a changed budget is a new artifact.

This library, `RePPLRun`, holds what evaluates: a candidate is prepared by
compiling and evaluating its program, which is unsafe Lean, so it stays out of
the `RePPL` package that the trust audit keeps free of unsafe declarations.
It imports `RePPL`, never the reverse, and nothing native. `RePPLRun.Axioms`
pins the set of unsafe declarations it owns: the audit's expected error names
them, so that set cannot grow unseen. The pin is not a passing audit of the
axioms this library reaches, which the audit stops before reading. Nothing it
evaluates is trusted: a verdict compares the evaluated program with its source
in the kernel. -/

set_option autoImplicit false

open Lean Elab Command Meta

namespace RePPLRun

/-- Start the clock that later `#run` timings count from, for a harness that
wants the elaboration before a run in its figures. -/
elab "#run_clock" : command => do State.runClock.set (some (← IO.monoNanosNow))

/-- Milliseconds with one decimal, from nanoseconds. -/
def ms (nanos : Nat) : String :=
  let tenths := (nanos + 50000) / 100000
  s!"{tenths / 10}.{tenths % 10} ms"

/-- Register `executor`, named `name`, for every `#run` in a process that
imports the registering module. Call it from that module's `initialize`, which
runs when a file imports it, so the executor is the imports' and is never
evaluated by name. -/
def registerExecutor (name : Name) (executor : State.Executor) : IO Unit :=
  State.executorRegistry.modify (·.push (name, executor))

/-- The executors this process's imports registered, in registration order. -/
def executors : IO (Array (Name × State.Executor)) := State.executorRegistry.get

/-- The provisional message's timing lines for a candidate's own phases. -/
def Candidate.timing (candidate : Candidate) : Array String :=
  let phases := candidate.phases
  #[s!"elaboration {ms (phases.elaborated - phases.start)}",
    s!"exposure {ms (phases.exposed - phases.elaborated)}",
    s!"compilation and evaluation {ms (phases.evaluated - phases.exposed)}",
    s!"lowering and writing {ms (phases.written - phases.evaluated)} \
      ({candidate.written.bytes.size} bytes)"]

/-- Report `candidate` provisional, executed by the environment's executor if
it has one, then report its verdict once every earlier check resolves. -/
def report (candidate : Candidate) (clock : Nat) : CommandElabM Unit := do
  let label := candidate.source.label
  let timing := RePPLRun.Candidate.church.run.timing.get (← getOptions)
  let execution ← match ← executors with
    | #[] => pure { summary := s!"{candidate.written.bytes.size} bytes written", timing := #[] }
    | #[(_, executor)] => executor.execute candidate clock
    | several => throwError "{label}: several run executors are registered: {several.map (·.1)}"
  let mut message := m!"{label}: provisional, {execution.summary}"
  if timing then
    for line in candidate.timing ++ execution.timing do
      message := message ++ m!"\n{line}"
  logInfo message
  let start := candidate.phases.start
  liftCoreM do
    let confirm ← Core.wrapAsyncAsSnapshot (cancelTk? := none)
      fun (checked : Kernel.Environment) => do
        let resolved ← IO.monoNanosNow
        let verdict ← candidate.judge checked
        let judged ← IO.monoNanosNow
        let times :=
          if timing then
            m!"\n\
          checks resolved {ms (resolved - start)} after the command began, \
          {ms (resolved - clock)} from the clock\n\
          comparison {ms (judged - resolved)}\n\
          verdict {ms (judged - start)} after the command began, \
          {ms (judged - clock)} from the clock"
          else m!""
        match verdict with
        | .confirmed => logInfo (m!"{label}: confirmed" ++ times)
        | .invalidated reason => logError (m!"{label}: invalidated, {reason}" ++ times)
        | .unconfirmed reason => logWarning (m!"{label}: unconfirmed, {reason}" ++ times)
    let task ← BaseIO.mapTask confirm (← getEnv).checked
    Core.logSnapshotTask { stx? := none, reportingRange := .skip, task, cancelTk? := none }

/-- `#run name := term` prepares the program `term` denotes before its
certificate is checked, and reports the run provisional, then confirmed,
invalidated, or unconfirmed. `term` is a program in any context, `Γ ⊢ Prob τ`. -/
@[command_elab RePPL.Choir.Run.Syntax.runCommand] meta def elabRun : CommandElab := fun stx => do
  unless (← Candidate.lane) == .clean do
    throwError "`#run` reports verdicts only in a clean lane; a reactive lane \
      prepares its candidate with `RePPLRun.Candidate.ofSyntax`"
  let start ← IO.monoNanosNow
  let clock := (← State.runClock.get).getD start
  report (← Candidate.ofSyntax stx) clock

end RePPLRun

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
