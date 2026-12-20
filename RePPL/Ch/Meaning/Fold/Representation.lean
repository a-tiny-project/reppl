module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Meaning.Square.Composition
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Space.Types Safe.Meaning

structure Program (context : Ctx) (element result : Ty) (grade finalGrade : Grade) where
  State : Ty
  initial : Code context grade State
  step : Code (element :: State :: context) grade State
  finish : Code (State :: context) finalGrade result
  initialSafe : Safe initial Measure.Set.univ
  stepSafe : Safe step Measure.Set.univ
  finishSafe : Safe finish Measure.Set.univ

structure Model (element result : Ty) (State : Space.{0, 0} SFinite.realSource) where
  initial : SFinite.Law State
  step : (space element).Carrier → Hom State (SFinite.object State)
  finish : Hom State (SFinite.object (space result))

namespace Model

variable {element result : Ty} {X S : Space.{0, 0} SFinite.realSource}

noncomputable def run (m : Model element result X) (rows : List (space element).Carrier) :
    SFinite.Law (space result) :=
  SFinite.bind (SFinite.bind m.initial (FirstOrder.Fold.kernel m.step rows)) m.finish

structure Represents (concrete : Model element result S) (spec : Model element result X)
    (view : Hom S (SFinite.object X)) (valid : S.Carrier → Prop := fun _ => True) : Prop where
  initial : SFinite.bind concrete.initial view = spec.initial
  starts : SFinite.Concentrated concrete.initial valid
  step : ∀ row s, valid s → Square.Commutes view (spec.step row) (concrete.step row) view s
  stays : ∀ row s, valid s → SFinite.Concentrated (concrete.step row s) valid
  finish : ∀ s, valid s → SFinite.bind (view s) spec.finish = concrete.finish s

@[trust_claim] theorem Represents.run_eq {concrete : Model element result S} {spec : Model element result X}
    {view : Hom S (SFinite.object X)} {valid : S.Carrier → Prop}
    (proof : concrete.Represents spec view valid) (rows : List (space element).Carrier) :
    concrete.run rows = spec.run rows := by
  unfold run
  rw [← proof.initial, SFinite.bind_assoc, SFinite.bind_assoc, SFinite.bind_assoc]
  refine proof.starts _ _ fun s here => ?_
  obtain ⟨commutes, stays⟩ := Square.Commutes.foldM_guarded
    (family := fun _ => view) (step := spec.step) (target := concrete.step)
    (Good := fun _ _ => valid) rows
    (fun _ row _ point _ => proof.step row point)
    (fun _ row _ point _ => proof.stays row point) rows [] s rfl here
  change SFinite.bind (FirstOrder.Fold.kernel concrete.step rows s) concrete.finish =
    SFinite.bind (view s) (Hom.comp (SFinite.extend spec.finish) (FirstOrder.Fold.kernel spec.step rows))
  unfold Square.Commutes at commutes
  rw [← SFinite.bind_assoc, commutes, SFinite.bind_assoc]
  exact stays _ _ fun point held => (proof.finish point held).symm

@[trust_claim] theorem Represents.trans {Y : Space.{0, 0} SFinite.realSource}
    {concrete : Model element result S} {middle : Model element result X} {spec : Model element result Y}
    {first : Hom S (SFinite.object X)} {second : Hom X (SFinite.object Y)}
    {valid : S.Carrier → Prop} {good : X.Carrier → Prop}
    (left : concrete.Represents middle first valid) (right : middle.Represents spec second good)
    (reaches : ∀ s, valid s → SFinite.Concentrated (first s) good) :
    concrete.Represents spec (Hom.comp (SFinite.extend second) first) valid where
  initial := by rw [← SFinite.bind_assoc, left.initial, right.initial]
  starts := left.starts
  step row s here := (left.step row s here).comp (reaches s here) (right.step row)
  stays := left.stays
  finish s here := by
    change SFinite.bind (SFinite.bind (first s) second) spec.finish = _
    rw [SFinite.bind_assoc, ← left.finish s here]
    exact reaches s here _ _ fun x held => right.finish x held

theorem Represents.total {concrete : Model element result S} {spec : Model element result X}
    {view : Hom S (SFinite.object X)}
    (initial : SFinite.bind concrete.initial view = spec.initial)
    (step : ∀ row s, Square.Commutes view (spec.step row) (concrete.step row) view s)
    (finish : ∀ s, SFinite.bind (view s) spec.finish = concrete.finish s) :
    concrete.Represents spec view (fun _ => True) :=
  ⟨initial, SFinite.concentrated_of_forall _ fun _ => trivial, fun row s _ => step row s,
    fun _ _ _ => SFinite.concentrated_of_forall _ fun _ => trivial, fun s _ => finish s⟩

theorem Represents.refl (m : Model element result X) : m.Represents m (SFinite.unit X) (fun _ => True) :=
  .total (SFinite.bind_unit _)
    (fun row s => (SFinite.pure_bind s (m.step row)).trans (SFinite.bind_unit _).symm)
    (fun s => SFinite.pure_bind s m.finish)

end Model

namespace Program

variable {context : Ctx} {element result : Ty} {grade finalGrade : Grade}
  (p : Program context element result grade finalGrade)

def run (rows : Val context (.list element)) : Code context (grade.join finalGrade) result :=
  ch% do
    let state ← Code.foldM p.initial p.step rows
    p.finish

theorem run_safe {rows : Val context (.list element)} (safe : Safe rows Measure.Set.univ) :
    Safe (p.run rows) Measure.Set.univ :=
  Safe.bind (Rule.Fold.foldM_safe p.initialSafe p.stepSafe safe) p.finishSafe

noncomputable def model (input : (environment context).Carrier) : Model element result (space p.State) where
  initial := Space.Monad.Laws.embed grade (space p.State) (meaning p.initial p.initialSafe input)
  step := Rule.Fold.stepKernel p.step p.stepSafe input
  finish := Laws.Fold.afterKernel p.finish p.finishSafe input

theorem run_embed {rows : Val context (.list element)} (safe : Safe rows Measure.Set.univ)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (grade.join finalGrade) (space result) (meaning (p.run rows) (p.run_safe safe) input) =
      (p.model input).run (FirstOrder.List.decode (meaning rows safe input)) := by
  refine (bind_embed_everywhere _ _ (p.run_safe safe)
    (Rule.Fold.foldM_safe p.initialSafe p.stepSafe safe) p.finishSafe input).trans ?_
  rw [Rule.foldM_embed p.initial p.step rows _ p.initialSafe p.stepSafe safe input]
  rfl

def Implements {X : Space.{0, 0} SFinite.realSource}
    (spec : (environment context).Carrier → Model element result X) : Prop :=
  ∀ input, ∃ (view : Hom (space p.State) (SFinite.object X)) (valid : (space p.State).Carrier → Prop),
    (p.model input).Represents (spec input) view valid

theorem implements_self : p.Implements p.model :=
  fun input => ⟨_, _, Model.Represents.refl (p.model input)⟩

variable {p} {X : Space.{0, 0} SFinite.realSource}
  {spec : (environment context).Carrier → Model element result X}

theorem Implements.run_eq (proof : p.Implements spec)
    {rows : Val context (.list element)} (safe : Safe rows Measure.Set.univ)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (grade.join finalGrade) (space result) (meaning (p.run rows) (p.run_safe safe) input) =
      (spec input).run (FirstOrder.List.decode (meaning rows safe input)) := by
  obtain ⟨_, _, holds⟩ := proof input
  exact (p.run_embed safe input).trans (holds.run_eq _)

@[trust_claim] theorem Implements.refines {q : Program context element result grade finalGrade}
    (original : p.Implements spec) (replacement : q.Implements spec)
    {rows : Val context (.list element)} (safe : Safe rows Measure.Set.univ) :
    Rewrite.LawRefines (p.run rows) (q.run rows) :=
  Rewrite.LawRefines.of_meaning_eq (p.run_safe safe) (q.run_safe safe)
    (Hom.ext fun input => Space.Monad.Laws.embed_injective (grade.join finalGrade) (space result)
      ((replacement.run_eq safe input).trans (original.run_eq safe input).symm))

section Values

variable {state : Ty}
  {initial : Val context state} {step : Val (element :: state :: context) state}
  {finish : Val (state :: context) result}
  (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
  (finishSafe : Safe finish Measure.Set.univ)

def values : Program context element result .prob .prob where
  State := state
  initial := .ret initial
  step := .ret step
  finish := .ret finish
  initialSafe := Safe.ret initialSafe
  stepSafe := Safe.ret stepSafe
  finishSafe := Safe.ret finishSafe

theorem values_initial (input : (environment context).Carrier) :
    ((values initialSafe stepSafe finishSafe).model input).initial =
      SFinite.pure (space state) (meaning initial initialSafe input) :=
  Rule.Fold.unit_embed (grade := .prob) initial _ initialSafe input

theorem values_step (input : (environment context).Carrier)
    (row : (space element).Carrier) (s : (space state).Carrier) :
    ((values initialSafe stepSafe finishSafe).model input).step row s =
      SFinite.pure (space state) (meaning step stepSafe (row, s, input)) :=
  Rule.Fold.unit_embed (grade := .prob) step _ stepSafe _

theorem values_finish (input : (environment context).Carrier) (s : (space state).Carrier) :
    ((values initialSafe stepSafe finishSafe).model input).finish s =
      SFinite.pure (space result) (meaning finish finishSafe (s, input)) :=
  Rule.Fold.unit_embed (grade := .prob) finish _ finishSafe _

end Values
end Program
end RePPL.Ch.Meaning.Fold
