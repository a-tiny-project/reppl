module

public import RePPL.Inference.Marginal.Frame.Script
public import RePPL.Inference.Marginal.Frame.Through
public import RePPL.Inference.Marginal.Frame.Through.Within

@[expose] public section

namespace RePPL.Inference.Marginal.Frame.Through.Script

open RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.CallFacts

syntax "through_cell" : tactic

macro_rules
  | `(tactic| through_cell) => `(tactic| first
      | (apply Through.Cells.Through.head
         case observes => rfl
         case behindSafe => value_safe)
      | (apply Through.Cells.Through.tail
         case observes => rfl
         case behindSafe => value_safe
         case inner => through_cell))

syntax "absorb_through " term " using " term " by " tacticSeq : tactic

macro_rules
  | `(tactic| absorb_through $family:term using $absorbs:term by $body:tacticSeq) =>
    `(tactic| (
      seq_step
      focus
        with_names (
          apply Exchange.J.exchange
          case' restates =>
            apply Through.Cells.Through.restates (F := $family) (absorbs := $absorbs))
        case' scores => exact scores_call₂_reads $family
        case' readsAt => rfl
        case' through => through_cell
        case' inner => focus $body))

end RePPL.Inference.Marginal.Frame.Through.Script
