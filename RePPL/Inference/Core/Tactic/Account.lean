module

public import Lean.Elab.Tactic.Basic

@[expose] public section

set_option autoImplicit false

/-! # A step's own account

A declaration elaborates within `maxHeartbeats`. A step whose work grows with
the program it is given, and not with the proof around it, runs on an account
of its own: a line of heartbeats that is not charged to the declaration. What
the step uses beyond its line is charged as usual. -/

namespace RePPL.Inference.Core.Tactic.Account

open Lean Elab Tactic

/-- The option a `request` sets on its declaration when it lifts `maxHeartbeats`
to cover its line: the request's size. -/
def liftedSizeKey : Name := `reppl.derive.liftedSize

/-- Whether the declaration's limit is one a person wrote: `maxHeartbeats` is
set, and not by a `request` lifting it. A step takes no account of its own
under such a limit. -/
def limitWritten (options : Options) : Bool :=
  options.contains `maxHeartbeats && !options.contains liftedSizeKey

initialize refundObserver : EnvExtension (Option (UInt64 × IO.Ref Nat)) ←
  registerEnvExtension (pure none)

def observeRefunds (env : Environment) (refunds : IO.Ref Nat) : BaseIO Environment := do
  return refundObserver.setState env (some (← IO.getTID, refunds))

/-- Run `step` on an account of `line` heartbeats. The step runs within the
line and what the declaration has left. When it returns or fails, what it
used, up to the line, is taken off the count: the declaration is charged what
the step used beyond its line. A line of 0 is no account. -/
def onOwnAccount {α : Type} (line : Nat) (step : TacticM α) : TacticM α := do
  if line == 0 then return ← step
  let observer := refundObserver.getState (← getEnv)
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let limit := if context.maxHeartbeats == 0 then 0
    else context.maxHeartbeats - (start - context.initHeartbeats) + line
  try
    withTheReader Core.Context
      (fun context => { context with initHeartbeats := start, maxHeartbeats := limit }) step
  finally
    let now ← IO.getNumHeartbeats
    let refund := min (now - start) line
    IO.setNumHeartbeats (now - refund)
    if let some (tid, total) := observer then
      if tid == (← IO.getTID) then total.modify (· + refund)

end RePPL.Inference.Core.Tactic.Account
