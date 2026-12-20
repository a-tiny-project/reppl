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

/-! # Running an inference algorithm while Lean checks its proof

An answer to an inference problem contains a program (the *exhibit*) and a
proof that the program meets the specification (the *certificate*). We can
often start evaluating the program while Lean is still checking the proof.

`import RePPLRun` provides the command `#run name := term`. For example, after
importing `Examples.WeightedCoin`, try

```lean
#run coin := Examples.WeightedCoin.sampler.exhibit
```

The command prepares a program for execution and reports its size in bytes. We
call this program and the record of how we obtained it a *candidate*. If we
also import `Church.Run` from the Church runtime, its executor compiles the
candidate and draws samples from a fixed seed.

The first report is *provisional*. Once Lean has checked the preceding
declarations, `RePPLRun.Verdict` checks the assumptions of the source term and
asks the kernel to compare it with the packed program we prepared for the
compiler. It reports *confirmed* if the checks succeed, *invalidated* if one
fails, and *unconfirmed* if the comparison cannot finish. The verdict covers
the input to the compiler. Verifying native execution or bounding Monte Carlo
error requires a separate argument.

Lean checks declarations asynchronously, but compiling in the current
environment would wait for those checks. `RePPLRun.Candidate` instead
evaluates the program in a temporary environment built from the file's
imports. This step uses unsafe Lean, so we keep it in a separate library. The
proofs in `RePPL` can be checked without importing the evaluator. A notebook
process that accepts unchecked declarations can prepare candidates. Only a
process with a checked environment can issue verdicts.

Use `set_option church.run.timing true` to time each phase. `#run_clock` also
measures elapsed time from an earlier point in the file. `church.run.budget`
bounds the number of attempts in a guarded loop and is part of the compiled
program. -/

set_option autoImplicit false

open Lean Elab Command Meta

namespace RePPLRun

/-- Start the clock for subsequent `#run` commands. Place `#run_clock` before
a definition to include the time Lean spends elaborating it. -/
elab "#run_clock" : command => do State.runClock.set (some (← IO.monoNanosNow))

/-- Format a duration in nanoseconds as milliseconds with one decimal place.
-/
def ms (nanos : Nat) : String :=
  let tenths := (nanos + 50000) / 100000
  s!"{tenths / 10}.{tenths % 10} ms"

/-- Register `executor` under `name` for this process. Call this from the
executor module's `initialize` so that importing the module installs the
executor. A run uses the registered value directly. -/
def registerExecutor (name : Name) (executor : State.Executor) : IO Unit :=
  State.executorRegistry.modify (·.push (name, executor))

/-- Executors installed by the process's imports, in registration order. -/
def executors : IO (Array (Name × State.Executor)) := State.executorRegistry.get

/-- Time spent in each phase of preparing the candidate. -/
def Candidate.timing (candidate : Candidate) : Array String :=
  let phases := candidate.phases
  #[s!"elaboration {ms (phases.elaborated - phases.start)}",
    s!"exposure {ms (phases.exposed - phases.elaborated)}",
    s!"compilation and evaluation {ms (phases.evaluated - phases.exposed)}",
    s!"lowering and writing {ms (phases.written - phases.evaluated)} \
      ({candidate.written.bytes.size} bytes)"]

/-- Report the size of the written program or the result of running it with
the registered executor. At most one executor may be registered. Schedule the
verdict to run when Lean finishes checking the preceding declarations. -/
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

/-- `#run name := term` prepares a program of type `Γ ⊢ Prob τ`. It reports a
provisional result immediately and a verdict once the kernel checks finish. -/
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
