module

public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Inference.Core.Query
public import RePPL.Inference.Exact.Integral.Law
import RePPL.Ch.Meaning.Safe.Equations
import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.Counterfactual

open RePPL RePPL.Ch RePPL.Distributions.Prelude.Bernoulli
open RePPL.Inference.Core RePPL.Inference.Core.Law

ch def response : Prob (𝔹 → 𝔹) := do
  let b ← bernoulli (1/2)
  let c ← bernoulli (1/2)
  return fun (present : 𝔹) => b || (present && c)

ch def askAbsent (y : 𝔹 → 𝔹) ⊢ Measure 𝔹 := do
  require (y true)
  return y false

ch def indicator (b : 𝔹) ⊢ ℝ≥0 := if b then 1 else 0

ch def joint (y : 𝔹 → 𝔹) ⊢ Prob 𝔹 := do
  return y false && y true

ch def untreated (y : 𝔹 → 𝔹) ⊢ Prob 𝔹 := do
  return y false

ch def treated (y : 𝔹 → 𝔹) ⊢ ℝ≥0 := if y true then 1 else 0

open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel

theorem response_safe : Safe response Measure.Set.univ := by
  unfold response bernoulli
  safe

theorem ask_safe : Safe askAbsent Measure.Set.univ := by unfold askAbsent; safe
theorem joint_safe : Safe joint Measure.Set.univ := by unfold joint; safe
theorem untreated_safe : Safe untreated Measure.Set.univ := by unfold untreated; safe

abbrev Response := ty% (𝔹 → 𝔹)

def noPrevention (y : (space Response).Carrier) : Prop := y false = true → y true = true

@[trust_claim] theorem joint_eq_untreated (μ : LawFamily (environment []) (space Response))
    (support : ∀ x, SFinite.Concentrated (μ x) noPrevention) :
    bindView joint joint_safe μ = bindView untreated untreated_safe μ := by
  apply bindView_congr (P := fun _ => noPrevention) support
  intro x y hy
  simp (disch := safe) only [joint, untreated, meaning_simps, Space.Laws.embed_unit]
  apply congrArg (SFinite.pure (space (ty% 𝔹)))
  change (bif y false then y true else false) = y false
  cases e : y false
  · rfl
  · exact hy e

open RePPL.Ch.Meaning.Safe.Equations

@[trust_claim] theorem response_support (x : (environment []).Carrier) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed .prob (space Response) (meaning response response_safe x))
      noPrevention := by
  unfold response
  refine concentrated_bind_embed (left := .prob) (right := .prob) (first := ty% 𝔹) _ _ _ ?_ ?_ x ?_
  · unfold bernoulli; safe
  · unfold bernoulli; safe
  intro b
  refine concentrated_bind_embed (left := .prob) (right := .prob) (first := ty% 𝔹) _ _ _ ?_ ?_ _ ?_
  · unfold bernoulli; safe
  · safe
  intro c
  simp (disch := safe) only [meaning_simps]
  apply SFinite.concentrated_pure
  unfold noPrevention
  simp (disch := safe) only [meaning_simps]
  cases b
  · intro h
    cases h
  · intro
    rfl

@[trust_claim] def reduceJoint : QueryModel response joint joint_safe :=
  Answer.model (lawDenotation response response_safe)
    (sem_bind (lawDenotation response response_safe) untreated untreated_safe)
    (joint_eq_untreated _ response_support)

open Probability.Real RePPL.Inference.Exact.Encoded
open RePPL.Inference.Exact.Law RePPL.Inference.Exact.Law.Continuous.Law

private theorem finite_indicator (b : Bool) :
    ENNReal.finite (bif b then NNReal.ofRat 1 (by decide) else NNReal.ofRat 0 (by decide)) =
      (bif b then ENNReal.one else ENNReal.zero) := by
  cases b
  · exact congrArg ENNReal.finite NNReal.ofRat_zero
  · exact congrArg ENNReal.finite NNReal.ofRat_one

private theorem score_read (y : (space Response).Carrier) (x : (environment []).Carrier)
    {f : (space .bool).Carrier → ENNReal}
    (hf : Measure.ENNRealMeasurable (space .bool).toMeasurable f) :
    Measure.lintegral (Space.Monad.Laws.embed .sfin (space .bool)
      (meaning askAbsent ask_safe (y, x))).val f =
      (bif y true then f (y false) else ENNReal.zero) := by
  unfold askAbsent
  erw [bind_embed_everywhere (left := .sfin) (right := .prob) (first := .unit) _ _ ask_safe
    (by safe) (by safe)]
  simp (disch := safe) only [require_call, meaning_simps, Space.Primitive.scoreValue_apply]
  erw [SFinite.bind_map, SFinite.score_bind, SFinite.scale_val, Measure.lintegral_smul_measure]
  simp (disch := safe) only [Hom.comp_apply, meaning_simps, Space.Laws.embed_unit, SFinite.pure_val,
    Measure.lintegral_dirac _ _ hf]
  erw [finite_indicator (y.toFun true)]
  cases y.toFun true
  · exact ENNReal.zero_mul _
  · exact ENNReal.one_mul _

private theorem indicator_read (y : (space .bool).Carrier) :
    Observable.lawIntegrand indicator (by rfl) y =
      (bif y then ENNReal.one else ENNReal.zero) := by
  simp (disch := safe) only [Observable.lawIntegrand, Scalar.eval, indicator, meaning_simps]
  exact finite_indicator y

private theorem bool_measurable (f : (space .bool).Carrier → ENNReal) :
    Measure.ENNRealMeasurable (space .bool).toMeasurable f :=
  Measure.ENNRealMeasurable.of_measurableMap fun {_} _ => by
    rw [show (space .bool).toMeasurable = Measure.Space.discrete Bool from
      QuasiBorel.Space.toMeasurable_of_standardBorel_real Syntax.FirstOrder.bool.standardBorel]
    exact Measure.Space.discrete_measurable _

@[trust_claim] theorem numerator_eq_joint (μ : LawFamily (environment []) (space Response))
    (x : (environment []).Carrier) :
    Measure.lintegral (bindView askAbsent ask_safe μ x).val (Observable.lawIntegrand indicator) =
    Measure.lintegral (bindView joint joint_safe μ x).val (Observable.lawIntegrand indicator) := by
  rw [lintegral_bindView _ _ _ _ (bool_measurable _), lintegral_bindView _ _ _ _ (bool_measurable _)]
  apply congrArg (Measure.lintegral (μ x).val)
  funext y
  rw [score_read y x (bool_measurable _)]
  simp (disch := safe) only [joint, meaning_simps, Space.Laws.embed_unit, SFinite.pure_val,
    Measure.lintegral_dirac _ _ (bool_measurable _), indicator_read]
  cases y.toFun true <;> cases y.toFun false <;> rfl

@[trust_claim] theorem evidence_eq_treated (μ : LawFamily (environment []) (space Response))
    (x : (environment []).Carrier) :
    Measure.lintegral (bindView askAbsent ask_safe μ x).val (fun _ => ENNReal.one) =
    Measure.lintegral (μ x).val (Observable.lawIntegrand treated) := by
  rw [lintegral_bindView _ _ _ _ (bool_measurable _)]
  apply congrArg (Measure.lintegral (μ x).val)
  funext y
  rw [score_read y x (bool_measurable _)]
  simp (disch := safe) only [Observable.lawIntegrand, Scalar.eval, treated, meaning_simps]
  exact (finite_indicator (y.toFun true)).symm

noncomputable abbrev scoredIntegral {X : QSpace} (encode : Hom X (environment []))
    (f : (space .bool).Carrier → ENNReal) :=
  (lawIntegralRequest (Y := space .bool) (scalarFamily encode) f).pullback
    (fun μ => Hom.comp (bindView askAbsent ask_safe μ) encode)

variable {X : QSpace} {encode : Hom X (environment [])} {m : Syntax.Core.Code [] .prob Response}

@[trust_claim] def numeratorFromJoint (d : QueryModel m joint joint_safe)
    (a : Continuous.Law.IntegralAnswer encode d.exhibit (Observable.lawIntegrand indicator)) :
    LawAnswer (scoredIntegral encode (Observable.lawIntegrand indicator)) m :=
  d.throughFor
    (r := lawIntegralRequest (Y := space .bool) (scalarFamily encode)
      (Observable.lawIntegrand indicator))
    (fun μ => Hom.comp (bindView askAbsent ask_safe μ) encode) (fun ν => Hom.comp ν encode)
    (by
      intro μ ν h w hw x
      rw [← h] at hw
      exact (numerator_eq_joint μ (encode x)).trans (hw x)) a

@[trust_claim] noncomputable def evidenceFromRate
    (a : Continuous.Law.IntegralAnswer encode m (Observable.lawIntegrand treated)) :
    LawAnswer (scoredIntegral encode (fun _ => ENNReal.one)) m :=
  a.mapCore id fun μ b =>
    ⟨b.witness, fun x => (evidence_eq_treated μ (encode x)).trans (b.satisfaction x), b.realization⟩

end Examples.Counterfactual
