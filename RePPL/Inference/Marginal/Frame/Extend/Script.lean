module

public import RePPL.Inference.Marginal.Frame.Script
public import RePPL.Inference.Marginal.Frame.Extend

@[expose] public section

namespace RePPL.Inference.Marginal.Frame.Extend.Script

open RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Extend
open RePPL.Inference.Marginal.Frame.CallFacts

syntax "extended_cell" : tactic

macro_rules
  | `(tactic| extended_cell) => `(tactic| first
      | exact Cells.Extended.head
      | exact Cells.Extended.behind
      | (apply Cells.Extended.tail; extended_cell))

syntax "extend_call " term " using " term (" drawing " term)? : tactic

macro_rules
  | `(tactic| extend_call $chain:term using $flips:term) =>
      `(tactic| extend_call $chain using $flips drawing chains_call₂ ($chain).kernelSafe rfl rfl)
  | `(tactic| extend_call $chain:term using $flips:term drawing $fact:term) => `(tactic| (
      seq_step
      focus
        apply J.extend $chain (flips := $flips) (chains := $fact)
        extended_cell))

end RePPL.Inference.Marginal.Frame.Extend.Script
