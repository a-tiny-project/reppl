module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.State
public import Probability.QuasiBorel.SFinite.Scale
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Emission

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Syntax.Binding
open Space.Types Safe.Meaning

variable {context : Ctx} {element state output : Ty} {grade : Grade}

def after : {g : Grade} → Code context g state → Code (state :: context) .prob output → Code context g output
  | .prob, first, draw => ch% do
    let state ← first
    draw
  | .sfin, first, draw => ch% do
    let state ← first
    draw

theorem after_safe {first : Code context grade state} {draw : Code (state :: context) .prob output}
    (firstSafe : Safe first Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ) :
    Safe (after first draw) Measure.Set.univ := by
  cases grade <;> exact Safe.bind firstSafe drawSafe

theorem after_embed {first : Code context grade state} {draw : Code (state :: context) .prob output}
    (firstSafe : Safe first Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed grade (space output) (meaning (after first draw) (after_safe firstSafe drawSafe) input) =
      SFinite.bind (Space.Monad.Laws.embed grade (space state) (meaning first firstSafe input))
        (Laws.Fold.afterKernel draw drawSafe input) := by
  cases grade <;> exact bind_embed_everywhere _ _ (Safe.bind firstSafe drawSafe) firstSafe drawSafe input

def previous : Val [.product state output] state := ch% step ⊢ step.1

theorem previous_safe : Safe (previous (state := state) (output := output)) Measure.Set.univ :=
  Safe.projectFirst (Safe.var _)

def under : Renaming (state :: context) (state :: element :: .product state output :: context)
  | _, .head => .head
  | _, .tail x => .tail (.tail (.tail x))

def pair : Code (output :: state :: context) .prob (.product state output) :=
  ch% state, output ⊢ pure (state, output)

theorem pair_safe : Safe (pair (state := state) (output := output) (context := context)) Measure.Set.univ :=
  Safe.ret (Safe.pair (Safe.var _) (Safe.var _))

variable (p : Program context element output grade .prob)

def last : Program context element (.product p.State output) grade .prob where
  State := p.State
  initial := p.initial
  step := p.step
  finish := ch% do
    let output ← p.finish
    pair
  initialSafe := p.initialSafe
  stepSafe := p.stepSafe
  finishSafe := Safe.bind p.finishSafe pair_safe

def each : Program context element (.product p.State output) grade .prob where
  State := .product p.State output
  initial := after p.initial (last p).finish
  step := after (p.step.subst (State.atStep previous)) ((last p).finish.rename under)
  finish := ch% step ⊢ pure step
  initialSafe := after_safe p.initialSafe (last p).finishSafe
  stepSafe := after_safe (Safe.subst _ _ (State.atStep_safe previous_safe) p.stepSafe) (Safe.rename _ _ (last p).finishSafe)
  finishSafe := Safe.ret (Safe.var _)

variable (input : (environment context).Carrier)

theorem last_finish (s : (space p.State).Carrier) :
    ((last p).model input).finish s =
      SFinite.bind ((p.model input).finish s) (Hom.comp (SFinite.unit (space (.product p.State output)))
        (Space.pair (Hom.constant (space output) (space p.State) s) (Hom.identity _))) := by
  refine (bind_embed_everywhere p.finish pair (last p).finishSafe p.finishSafe pair_safe (s, input)).trans ?_
  refine SFinite.bind_congr rfl fun x => ?_
  refine (Rule.Fold.unit_embed (grade := .prob) _ pair_safe
    (Safe.pair (Safe.var _) (Safe.var _)) (x, s, input)).trans ?_
  erw [Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

theorem each_step (row : (space element).Carrier) (old : (space (.product p.State output)).Carrier) :
    ((each p).model input).step row old =
      SFinite.bind ((p.model input).step row old.1) ((last p).model input).finish := by
  have stepSafe := Safe.subst _ _ (State.atStep_safe (previous_safe (output := output))) p.stepSafe
  have drawSafe := Safe.rename (last p).finish (under (element := element) (output := output)) (last p).finishSafe
  refine (after_embed stepSafe drawSafe (row, old, input)).trans ?_
  have equal := State.step_apply previous_safe p.stepSafe input row old
  erw [Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply] at equal
  rw [equal]
  refine SFinite.bind_congr rfl fun s => ?_
  refine congrArg (Space.Monad.Laws.embed .prob (space (.product p.State output)))
    (Safe.Meaning.rename_at _ (last p).finishSafe _ drawSafe (s, row, old, input) (s, input) ?_)
  intro ty x
  cases x <;> rfl

@[trust_claim] theorem implements : (last p).Implements (each p).model := by
  intro env
  let view := ((last p).model env).finish
  refine ⟨view, _, Model.Represents.total (after_embed p.initialSafe (last p).finishSafe env).symm ?_ ?_⟩
  · intro row s
    unfold Square.Commutes view
    erw [last_finish p env s, SFinite.bind_assoc]
    refine Eq.trans ?_ (SFinite.bind_probability_const ((p.model env).finish s)
      (SFinite.ofProbability_probability _) (SFinite.bind ((p.model env).step row s) ((last p).model env).finish))
    refine SFinite.bind_congr rfl fun x => ?_
    exact (SFinite.pure_bind (domain := space (.product p.State output)) (s, x)
      (((each p).model env).step row)).trans (each_step p env row (s, x))
  · intro s
    refine (SFinite.bind_congr rfl ?_).trans (SFinite.bind_unit (view s))
    intro drawn
    refine (Rule.Fold.unit_embed (grade := .prob) _ (each p).finishSafe (Safe.var _) (drawn, env)).trans ?_
    erw [Safe.Values.var_apply]
    rfl

@[trust_claim] theorem refines {rows : Val context (.list element)} (safe : Safe rows Measure.Set.univ) :
    Rewrite.LawRefines ((each p).run rows) ((last p).run rows) :=
  (each p).implements_self.refines (implements p) safe

end RePPL.Ch.Meaning.Fold.Emission
