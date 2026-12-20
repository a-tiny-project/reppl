module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Lands
public import RePPL.Ch.Meaning.Fold.TabulateM
public import RePPL.Ch.Syntax.Shape
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.All

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Syntax.Binding
open Safe.Meaning Space.Types Surface.Derived.TabulateM
open Lands (Lands)

variable {context : Ctx} {shape : Shape} (predicate : Val (.index shape :: context) .bool)

def step : Val (.index shape :: .bool :: context) .bool :=
  let test := predicate.rename (Renaming.lift (Renaming.weaken .bool))
  ch% passed, lane ⊢ if test then passed else false

def check : Code context .prob .bool :=
  ch% Code.foldM (pure true) (fun passed lane => pure (step predicate)) (lanes shape)

variable {predicate} (safe : Safe predicate Measure.Set.univ)

include safe

theorem step_safe : Safe (step predicate) Measure.Set.univ :=
  Safe.ite (Safe.rename _ _ safe) (Safe.var _) (Safe.bool false)

theorem check_safe : Safe (check predicate) Measure.Set.univ :=
  Rule.Fold.foldM_safe (Safe.ret (Safe.bool true)) (Safe.ret (step_safe safe)) TabulateM.lanes_safe

theorem step_iff (input : (environment context).Carrier) (i : Shape.Index shape) (b : Bool) :
    meaning (step predicate) (step_safe safe) (i, b, input) = true ↔
      b = true ∧ meaning predicate safe (i, input) = true := by
  have renamed := Safe.rename predicate (Renaming.lift (Renaming.weaken .bool)) safe
  erw [Safe.Values.ite_apply _ _ _ _ renamed (Safe.var _) (Safe.bool false),
    Safe.Values.var_apply, Safe.Rules.bool_apply,
    rename_at _ safe _ renamed (i, b, input) (i, input) (fun x => by cases x <;> rfl)]
  change cond (meaning predicate safe (i, input)) b false = true ↔ _
  cases meaning predicate safe (i, input) <;> simp

private theorem remaining (input : (environment context).Carrier)
    (rows : List (Shape.Index shape)) (b : Bool) :
    SFinite.Concentrated (Rule.Fold.rest (.ret (step predicate)) (Safe.ret (step_safe safe)) input rows b)
      (fun answer => answer = true ↔ b = true ∧ ∀ i ∈ rows, meaning predicate safe (i, input) = true) := by
  induction rows generalizing b with
  | nil => exact SFinite.concentrated_pure _ (by simp)
  | cons i rows ih =>
    erw [Rule.Fold.rest_cons, Rule.Fold.unit_embed (grade := .prob) _ _ (step_safe safe), SFinite.pure_bind]
    refine SFinite.concentrated_mono (ih _) fun answer held => ?_
    rw [held, step_iff safe, List.forall_mem_cons, and_assoc]

@[trust_claim] theorem check_iff :
    Lands (target := context) (ty := .bool)
      (fun input answer => answer = true ↔ ∀ i, meaning predicate safe (i, input) = true)
      (check predicate) (check_safe safe) := by
  intro input
  erw [Rule.foldM_embed _ _ _ _ (Safe.ret (Safe.bool true)) (Safe.ret (step_safe safe)) TabulateM.lanes_safe,
    TabulateM.lanes_apply, Rule.Fold.unit_embed (grade := .prob) _ _ (Safe.bool true),
    Safe.Rules.bool_apply, SFinite.pure_bind]
  refine SFinite.concentrated_mono (remaining safe input _ true) fun answer held => ?_
  exact held.trans ⟨fun h i => h.2 i (Shape.mem_enumerate _ _), fun h => ⟨rfl, fun i _ => h i⟩⟩

end RePPL.Ch.Meaning.Fold.All
