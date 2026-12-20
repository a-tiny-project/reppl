module

public meta import Lean.Elab.GuardMsgs

public section

open Lean Elab Command Parser

syntax guardMsgsResetBody := (docComment)? "#guard_msgs_reset" (guardMsgsSpec)? " in " command

@[command_parser]
meta def guardMsgsReset : ParserDescr :=
  match guardMsgsResetBody with
  | .nodeWithAntiquot _ _ body =>
      .node `guardMsgsReset maxPrec (.node ``Lean.guardMsgsCmd maxPrec body)
  | other => other

@[command_elab guardMsgsReset]
meta def elabGuardMsgsReset : CommandElab := fun stx => do
  let saved ← get
  let command := stx[0]
  try
    Lean.Elab.Tactic.GuardMsgs.elabGuardMsgs
      (command.setArg 1 (mkAtomFrom command[1] "#guard_msgs"))
  finally
    modify fun current => { saved with
      messages := current.messages
      infoState := current.infoState
      traceState := current.traceState }
