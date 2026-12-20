import RePPL.Api
import Church.Sampler
import RePPLRun

/-! # Executing a sampler from a Lean file

Importing `Church.Run` registers the native executor for `#run`. When we run a
sampler, Choir compiles the candidate and the executor calls it repeatedly
from a fixed seed. The provisional report gives the number of calls. Lean
checks the packed program against the source independently of the values
sampled.

For a parameterized run we pass the default values in the order
`RePPL.Choir.Run.Schema.words` packs them. For an open program with no
parameter declarations we fill the input words with zeros. A closed program
takes no input. -/

set_option autoImplicit false

open Lean Elab Command

namespace Church.Run

register_option church.run.calls : Nat := {
  defValue := 1000
  descr := "The number of calls a `#run` makes."
}

end Church.Run

namespace Church.Run

open RePPL.Choir.Deliver RePPL.Choir.Dialect RePPL.Choir.Dialect.Limits RePPL.Choir.Dialect.Signature RePPL.Choir.Lower RePPL.Choir.Lower.Fragment RePPL.Choir.Lower.Fusion RePPL.Choir.Lower.Wellformed RePPL.Choir.Run RePPL.Choir.Run.Packed RePPL.Choir.Writer RePPL.Choir.Writer.KeySpan RePPL.Choir.Run RePPLRun RePPLRun.State RePPL.Choir.Run.Schema

/-- Import `Church.Run` to execute a sampler with `#run name := sampler`. The
executor compiles the candidate and calls it `church.run.calls` times (1,000
by default, with at least one call). The packed parameter defaults must fill
the argument exactly.

When timing is enabled we report the compilation time, latency to the first
call and throughput over the remaining calls. -/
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

end Church.Run

attribute [api execution]
  Church.Run.runExecutor
