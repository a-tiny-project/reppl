import Church.Sampler
import RePPLRun

/-! Run a `#run`'s candidate natively.

`#run` (`RePPLRun`) prepares a candidate, written bytes included, and
reports its verdict once the checks resolve. Importing this module registers
the church runtime as its executor: each run's written module is compiled by
Choir and called from a fixed seed (`Church/Sampler.lean`), and the
provisional report counts the calls. The verdict is unchanged by execution,
because it compares the candidate's packed program with its source, never the
calls' answers.

A run with parameters passes their defaults, in the order the context packs
them (`RePPL.Choir.Run.words`). A run of an open program without parameters
passes zeros. A closed program takes no words.

`church.run.calls` sets how many calls a run makes. The harness in `latency/`
uses it with `church.run.timing` to time the reference programs. -/

set_option autoImplicit false

open Lean Elab Command

register_option church.run.calls : Nat := {
  defValue := 1000
  descr := "The number of calls a `#run` makes."
}

namespace RePPL.Church

open RePPL.Choir RePPL.Choir.Run

/-- The church runtime as the executor of every `#run`. -/
def runExecutor : Executor where
  execute candidate clock := do
    let label := candidate.source.label
    let calls := max (church.run.calls.get (← getOptions)) 1
    let program ← match ← candidate.written.compile with
      | .ok program => pure program
      | .error refusal => throwError "{label}: {refusal.describe}"
    let compiled ← IO.monoNanosNow
    let lanes := candidate.module.signature.argument.lanes
    let parameters := candidate.source.parameters
    let arguments : ByteArray :=
      if parameters.isEmpty then ⟨Array.replicate (8 * lanes) 0⟩
      else words parameters (parameters.map (·.default))
    unless arguments.size == 8 * lanes do
      throwError "{label}: its parameters fill {arguments.size / 8} words of an argument \
        of {lanes}"
    let answered ← try
        program.foldLanes arguments 0x5eed calls none fun first _ => do
          match first with
          | some first => return some first
          | none => return some (← IO.monoNanosNow)
      catch error => throwError "{label}: {error.toMessageData}"
    let finished ← IO.monoNanosNow
    let first := answered.getD finished
    let start := candidate.phases.start
    return {
      summary := s!"{calls} calls ran"
      timing := #[
        s!"Choir compilation {ms (compiled - candidate.phases.written)}",
        s!"first call {ms (first - compiled)}",
        s!"throughput {(calls - 1) * 1000000000 / max (finished - first) 1} calls/s",
        s!"first call after the command began {ms (first - start)}",
        s!"from the clock to the first call {ms (first - clock)}"] }

initialize registerExecutor ``runExecutor runExecutor

end RePPL.Church
