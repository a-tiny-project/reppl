module

public import RePPL.Inference.Marginal.Frame.Script
public import RePPL.Inference.Marginal.Frame.Join
public import RePPL.Inference.Marginal.Frame.Return

@[expose] public section

namespace RePPL.Inference.Marginal.Frame.Join.Script

open RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Leaves

macro "joined_value" : tactic => `(tactic| first
  | (apply Join.Joins.kept
     case' foundFirst => rfl
     case' foundSecond => rfl
     case' safe => value_safe)
  | exact Join.Joins.tagged _ _)

syntax "joined_cells" : tactic
macro_rules
  | `(tactic| joined_cells) => `(tactic| first
      | exact Join.Cells.Joins.nil
      | (apply Join.Cells.Joins.cons
         · joined_value
         joined_cells))

syntax "joined_reads" : tactic
macro_rules
  | `(tactic| joined_reads) => `(tactic| first
      | apply Join.joined_nil
      | (apply Join.joined_cons
         case' head => joined_value
         case' rest => joined_reads))

macro "return_value" : tactic => `(tactic| (
  settle_frame
  try apply J.lift
  apply J.returned
  value_safe))

syntax "join_arms " "(" tacticSeq ")" " (" tacticSeq ")" : tactic

macro_rules
  | `(tactic| join_arms ($left:tacticSeq) ($right:tacticSeq)) => `(tactic| (
      seq_step
      focus
        with_names apply Join.J.join
        case' translates => rfl
        case' first => focus $left
        case' second => focus $right
        case' joinsCells => joined_cells
        case' joinsReads => joined_reads
        all_goals value_safe))

end RePPL.Inference.Marginal.Frame.Join.Script
