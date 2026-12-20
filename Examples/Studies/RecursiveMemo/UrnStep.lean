module

public import Examples.Studies.RecursiveMemo.UrnCollapse
public import RePPL.Ch.Meaning.Fold.Laws
import RePPL.Ch.Meaning.Safe.Reading
import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section
set_option autoImplicit false
namespace Examples.Studies.RecursiveMemo.UrnCollapse
open RePPL Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal.Distributions.Normal.Weight

def rowMap : Val (PairLabel :: TailCtx) PairReal :=
  ch% α, variance, observations, means, labels, seen ⊢ (means seen.1, seen.2)

def scoreStep : Code (PairReal :: .unit :: TailCtx) .sfin .unit :=
  ch% α, variance, observations, means, labels, state, seen ⊢ do
    score (itemWeight seen.2 seen.1 variance)
    lift (pure ())

theorem rowMap_safe : Safe rowMap Measure.Set.univ := Safe.of_pure rfl _
theorem scoreStep_safe : Safe scoreStep Measure.Set.univ := by unfold scoreStep; safe
theorem labelStep_safe : Safe labelStep Measure.Set.univ := by unfold labelStep; safe

attribute [local safe_rule] rowMap_safe Fold.Laws.Fold.mapSubst_safe

theorem mappedScore_safe :
    Safe (scoreStep.subst (FirstOrder.Fold.mapSubst rowMap)) Measure.Set.univ :=
  Safe.subst scoreStep _ (Fold.Laws.Fold.mapSubst_safe rowMap_safe) scoreStep_safe

def valueWeight : Val (PairReal :: .unit :: TailCtx) (.real .nonneg) :=
  ch% α, variance, observations, means, labels, state, seen ⊢
    itemWeight seen.2 seen.1 variance

def labelWeight : Val (PairLabel :: .unit :: TailCtx) (.real .nonneg) :=
  ch% α, variance, observations, means, labels, state, seen ⊢
    itemWeight seen.2 (means seen.1) variance

theorem valueWeight_safe : Safe valueWeight Measure.Set.univ := Safe.of_pure rfl _
theorem labelWeight_safe : Safe labelWeight Measure.Set.univ := Safe.of_pure rfl _

theorem valueWeight_meaning (input : (environment (PairReal :: .unit :: TailCtx)).Carrier) :
    meaning valueWeight valueWeight_safe input =
      Analysis.Gaussian.density input.1.1.val input.2.2.2.2.2.1.val input.1.2.val := by
  unfold valueWeight
  apply (itemWeight_subst_at _ (by intro ty boundVar; cases boundVar <;> safe) _ input).trans
  simp only [Assignment.substitution, Assignment.get, phrase_walk]
  simp (disch := safe) only [meaning_simps]

theorem labelWeight_meaning (input : (environment (PairLabel :: .unit :: TailCtx)).Carrier) :
    meaning labelWeight labelWeight_safe input =
      Analysis.Gaussian.density (input.2.2.2.1 input.1.1).val
        input.2.2.2.2.2.1.val input.1.2.val := by
  unfold labelWeight
  apply (itemWeight_subst_at _ (by intro ty boundVar; cases boundVar <;> safe) _ input).trans
  simp only [Assignment.substitution, Assignment.get, phrase_walk]
  simp (disch := safe) only [meaning_simps]

theorem scoreUnit_meaning {context : Ctx} (weight : Val context (.real .nonneg))
    (weightSafe : Safe weight Measure.Set.univ)
    (safe : Safe (.bind (.score weight) (.lift (.ret .unit))) Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (.bind (.score weight) (.lift (.ret .unit))) safe input =
      Space.Primitive.scoreValue (meaning weight weightSafe input) := by
  refine (bind_embed_everywhere _ _ safe (Safe.score weightSafe)
    (Safe.lift (Safe.ret Safe.unit)) input).trans ?_
  rw [Safe.Rules.score_apply weight _ weightSafe input]
  change SFinite.bind _ _ = _
  have after : Hom.comp
      (meaning (.lift (.ret (.unit : Val (.unit :: context) .unit)))
        (Safe.lift (Safe.ret Safe.unit)))
      (Space.pair (Hom.identity (space .unit)) (Hom.constant _ _ input)) =
        SFinite.unit (space .unit) := by
    apply Hom.ext
    intro point
    cases point
    exact (Safe.Rules.lift_ret_apply (context := .unit :: context) .unit _ Safe.unit ((), input)).trans
      (congrArg (SFinite.unit (space .unit)) (Safe.Rules.unit_apply (context := .unit :: context) _ ((), input)))
  rw [after]
  exact SFinite.bind_unit _

theorem rowMap_meaning (input : (environment (PairLabel :: TailCtx)).Carrier) :
    meaning rowMap rowMap_safe input = (input.2.2.1 input.1.1, input.1.2) := by
  refine (Safe.Rules.pair_apply _ _ rowMap_safe (by safe) (by safe) input).trans ?_
  simp (disch := safe) only [meaning_simps]

theorem mappedScore_meaning :
    meaning (scoreStep.subst (FirstOrder.Fold.mapSubst rowMap)) mappedScore_safe =
      meaning labelStep labelStep_safe := by
  apply Hom.ext
  intro input
  have mapped := subst_at scoreStep scoreStep_safe (FirstOrder.Fold.mapSubst rowMap)
    (Fold.Laws.Fold.mapSubst_safe rowMap_safe) mappedScore_safe input
    (meaning rowMap rowMap_safe (input.1, input.2.2), input.2) (by
      intro ty boundVar
      cases boundVar with
      | head =>
        exact rename_at rowMap rowMap_safe (Renaming.lift (Renaming.weaken .unit))
          (Safe.rename rowMap _ rowMap_safe) input (input.1, input.2.2) (by
            intro ty boundVar
            cases boundVar <;> rfl)
      | tail rest => exact Safe.Values.var_apply rest.tail (Safe.var _) input)
  rw [mapped]
  have first := scoreUnit_meaning valueWeight valueWeight_safe scoreStep_safe
    (meaning rowMap rowMap_safe (input.1, input.2.2), input.2)
  have second := scoreUnit_meaning labelWeight labelWeight_safe labelStep_safe input
  refine first.trans ((congrArg Space.Primitive.scoreValue ?_).trans second.symm)
  rw [valueWeight_meaning, labelWeight_meaning]
  rw [rowMap_meaning]

end Examples.Studies.RecursiveMemo.UrnCollapse
