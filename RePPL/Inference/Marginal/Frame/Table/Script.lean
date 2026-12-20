module

public import RePPL.Inference.Marginal.Frame.Script
public import RePPL.Inference.Marginal.Frame.Table
public import RePPL.Ch.Syntax.FirstOrderDecision

@[expose] public section

namespace RePPL.Inference.Marginal.Frame.Table.Script

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Binding
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Leaves
open RePPL.Inference.Marginal.Frame.Absorb
open RePPL.Inference.Marginal.Frame.CallFacts

syntax "defer_mem " term (" drawing " term)? : tactic

macro_rules
  | `(tactic| defer_mem $family:term) => `(tactic| (
      seq_step
      focus
        apply J.defer
        (try dsimp only [Phrase.call])
        apply draws_table (F := $family)
          (bodySafe := ($family).toDrawFamily.call_safe _ (by value_safe))
        case' ignoresKey =>
          try exact Call.ignores_args ($family).draw (.cons rfl .nil)
        case' draws =>
          try exact draws_call₁ (D := ($family).toDrawFamily) rfl
        all_goals try first | rfl | first_order))
  | `(tactic| defer_mem $family:term drawing $fact:term) => `(tactic| (
      seq_step
      focus
        apply J.defer
        apply draws_table (F := $family) (bodySafe := ?bodySafe)
        case' ignoresKey => read_call
        case' draws => exact $fact
        case' bodySafe => safe
        all_goals try first | rfl | first_order))

syntax "absorb_entry " term " using " term (" scoring " term)? : tactic

macro_rules
  | `(tactic| absorb_entry $family:term using $absorbs:term $[scoring $fact:term]?) => do
      let scores ← match fact with
        | some fact => `(tactic| exact $fact)
        | none => `(tactic| first
            | exact scores_call₂ $family rfl
            | apply ScoresAt.renamedCall $family
            | skip)
      `(tactic| (
        try (seq_step; apply J.absorb)
        focus
          apply Cells.Rebase.absorbs (family := ($family).table _ ?valueEvidence)
          case' scores =>
            apply ScoresAt.atKey
            (try dsimp only [Phrase.call])
            $scores
          case' reads => rfl
          case' rebase =>
            try selected_cell
          case' absorbs =>
            exact CellFamily.table_absorbs _ $family _ $absorbs
          all_goals try first | rfl | value_safe | selected_cell | first_order))

end RePPL.Inference.Marginal.Frame.Table.Script
