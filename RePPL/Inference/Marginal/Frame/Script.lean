module

public import RePPL.Inference.Marginal.Frame.Build
public import RePPL.Inference.Marginal.Frame.Step
public import RePPL.Inference.Marginal.Frame.Absorb
public import RePPL.Inference.Marginal.Frame.Observe
public import RePPL.Inference.Marginal.Frame.Loop
public import RePPL.Inference.Marginal.Frame.Tactic
public import RePPL.Inference.Marginal.Frame.Plain
public meta import RePPL.Inference.Marginal.Frame.Plain

@[expose] public section

namespace RePPL.Inference.Marginal.Frame.Script

open RePPL.Ch.Syntax.Binding
open RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Leaves
open RePPL.Inference.Marginal.Frame.Absorb
open RePPL.Inference.Marginal.Frame.CallFacts
open RePPL.Inference.Marginal.Frame.Loop
open RePPL.Inference.Marginal.Frame.Plain

syntax "selected_cell" : tactic

macro_rules
  | `(tactic| selected_cell) =>
      `(tactic| first
        | exact Cells.Rebase.head
        | (apply Cells.Rebase.tail; selected_cell))

syntax "read_call" : tactic

syntax "read_args" : tactic

open scoped Step in
macro_rules
  | `(tactic| read_call) => `(tactic| first
      | (apply Call.translate_args; read_args)
      | (apply Call.ignores_args; read_args)
      | read_code
      | rfl)

macro_rules
  | `(tactic| read_args) => `(tactic| first
      | exact Call.ArgsRead.nil
      | (apply Call.ArgsRead.cons; (case' reads => read_call); (case' more => read_args)))

macro "pass" : tactic => `(tactic| (
  seq_step
  focus
    try apply J.lift
    apply J.pass
    case' reads => read_call
    all_goals first | safe | value_safe))

macro "marginal_step " rule:term : tactic => `(tactic| (
  seq_step
  focus refine $rule))

syntax "defer_call " term (" drawing " term)? : tactic

macro_rules
  | `(tactic| defer_call $family:term $[drawing $fact:term]?) => do
      let draws ← match fact with
        | some fact => `(tactic| exact $fact)
        | none => `(tactic| try (first | exact draws_call₁ (D := $family) rfl | exact draws_reads (D := $family)))
      `(tactic| (
        seq_step
        focus
          apply J.defer (D := $family)
          $draws:tactic))

syntax "absorb_call " term " using " term (" scoring " term)? : tactic

macro_rules
  | `(tactic| absorb_call $family:term using $absorbs:term $[scoring $fact:term]?) => do
      let scores ← match fact with
        | some fact => `(tactic| unrecovered exact $fact)
        | none => `(tactic| first
            | exact scores_call₂ $family rfl
            | apply ScoresAt.renamedCall $family
            | skip)
      `(tactic| (
        try (seq_step; apply J.absorb)
        focus
          apply Cells.Rebase.absorbs (family := $family) (absorbs := $absorbs)
          case' scores => $scores:tactic
          case' reads => rfl
          all_goals try first
            | rfl
            | value_safe
            | selected_cell))

macro "readback" : tactic => `(tactic| (settle_frame; apply J.returned; (try value_safe); plain_exhibit))

end RePPL.Inference.Marginal.Frame.Script
