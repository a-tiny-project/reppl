module

public import RePPL
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.WeightedCoin
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Encoded

open RePPL
open Ch.Syntax.Core Ch.Syntax Ch.Carrier.Base Ch.Carrier.Space
open Ch.Meaning.Safe.FirstOrder
open Probability.Measure Probability.Real

/-- A Boolean draw with probability `p` of returning true. -/
ch def flip (p : 𝕀) ⊢ Prob 𝔹 := do
  let u ← uniform
  return u < p

/-- A fair Boolean draw scored by `3/4` at true and `1/4` at false. -/
ch def weighted_coin : Measure 𝔹 := do
  let x ← flip 0.5
  score (if x then 0.75 else 0.25)
  return x

/-- The score retained by a Boolean outcome. -/
ch def weight (x : 𝔹) ⊢ ℝ≥0 := if x then 0.75 else 0.25

theorem weight_pure : Ch.Syntax.Core.Pure weight := rfl

/-- The scored continuation after the fair draw. -/
ch def continuation (x : 𝔹) ⊢ Measure 𝔹 := do
  score (if x then 0.75 else 0.25)
  return x

/-- The continuation denotes a point mass scaled by the outcome's score. -/
theorem continuation_kernel
    (reading : FirstOrderInterpretation (FirstOrderContext.cons .bool .nil) .bool continuation)
    (input : Env base [.bool]) :
    reading.kernel input = Measure.smul (ENNReal.finite (weight.eval base weight_pure input))
      (Measure.dirac FirstOrder.bool.space input.1) := by
  refine (FirstOrderInterpretation.kernel_bind_apply .unit reading
    (FirstOrderInterpretation.ret rfl) input).trans ?_
  rw [FirstOrderInterpretation.kernel_score_apply _ rfl,
    Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_eval rfl]
  simp only [weight, phrase_eval, Var.get]

/-- The continuation's mass is its conditional score expression. -/
noncomputable def continuationMass : Mass continuation where
  exhibit := ⟨weight, weight_pure⟩
  holds := by
    refine (Inference.Exact.Integral.Kernel.massToLaw (o := .bool)
      ⟨⟨weight, ⟨rfl, Ch.Meaning.Measurable.Evidence.valueMeasurable _ _ weight rfl⟩⟩,
        ?_⟩).holds
    let reading : FirstOrderInterpretation (FirstOrderContext.cons .bool .nil) .bool continuation :=
      .ofBuildable _ _ _
    apply law_view_of reading
    refine ⟨fun input => ENNReal.finite (weight.eval base weight_pure (input.2, input.1)), ?_, ?_⟩
    · intro input
      rw [Kernel.precomp_apply, lintegral_const, ENNReal.one_mul,
        continuation_kernel, Measure.smul_apply_measurable _ _ (Space.univ _),
        Measure.dirac_apply_univ, ENNReal.mul_one]
      rfl
    · intro input
      rfl

/-- The normalized continuation returns its Boolean input, for every supplied
candidate mass. Its normalization guarantee applies when that candidate is the
continuation's finite nonzero mass. -/
noncomputable def continuationSampler : NormalizedSampler continuation :=
  Inference.Exact.Blocks.ExactBlock.Law.toLaw (result := .bool) {
    exhibit := ch% x, z ⊢ pure x
    holds := by
      let reading : FirstOrderInterpretation (FirstOrderContext.cons .bool .nil) .bool continuation :=
        .ofBuildable _ _ _
      let weakened := reading.rename (target := FirstOrderContext.cons (.real .nonneg)
        (FirstOrderContext.cons .bool .nil)) (Ch.Syntax.Binding.Renaming.weaken (.real .nonneg))
      let sampled : FirstOrderInterpretation (FirstOrderContext.cons (.real .nonneg)
          (FirstOrderContext.cons .bool .nil)) .bool (ch% x, z ⊢ pure x) := .ret rfl
      apply law_view_of (measurable := (Encoding.extend (.real .nonneg)).measurable) weakened
      refine ⟨sampled.kernel.precomp _ (Encoding.extend (.real .nonneg)).measurable, ?_, sampled, rfl⟩
      intro point _ defined
      simp only [Kernel.precomp_apply]
      have sourceLaw := FirstOrderInterpretation.kernel_rename_apply weakened reading
        (point.2, point.1.2, point.1.1)
      rw [Ch.Syntax.Binding.Renaming.eval_weaken, continuation_kernel] at sourceLaw
      rw [FirstOrderInterpretation.kernel_ret_eval rfl]
      simp only [phrase_eval, Var.get]
      change Measure.dirac FirstOrder.bool.space point.1.2 = _
      have normalized := Measure.normalize_congr sourceLaw defined (sourceLaw ▸ defined)
      symm
      refine normalized.trans ?_
      rw [Measure.normalize_smul _ (Measure.IsProbability.dirac _ _).to_normalizable,
        Measure.normalize_eq_self (Measure.IsProbability.dirac _ _)]
  }

/-- The weighted continuation is assembled from its mass and normalized sampler. -/
noncomputable def continuationWeighted : WeightedSampler continuation :=
  Inference.Exact.Blocks.ExactBlock.exactBlock continuation continuationMass continuationSampler

ch def fairCoin : Prob 𝔹 := flip 0.5

/-- The fair prefix is sampled exactly and returned with unit weight. -/
noncomputable def prefixWeighted : WeightedSampler fairCoin := by
  apply_rule Inference.SMC.Prefixes.unitWeighted

/-- Weighted composition of the fair prefix and the exact scored continuation. -/
noncomputable def composed : WeightedSampler weighted_coin :=
  Inference.Exact.Blocks.ExactBlock.weightedBind
    (initial := prefixWeighted) (next := continuationWeighted)

/-- The raw composition runs the prefix at unit weight, binds the continuation
mass once, and multiplies the two returned weights. -/
theorem composed_exhibit : composed.exhibit = (ch% do
    let first ← do
      let x ← flip 0.5
      return (x, (1 : ℝ≥0))
    let next ← do
      let total := if first.1 then (0.75 : ℝ≥0) else 0.25
      let x ← pure first.1
      return (x, total)
    return (next.1, first.2 * next.2)) := by
  rfl

/-- The sampler draws a fair Boolean and returns its conditional score. -/
ch def delivered : Prob (𝔹 × ℝ≥0) := do
  let x ← flip 0.5
  return (x, if x then 0.75 else 0.25)

private theorem composed_rewrites :
    ∃ value : [𝔹] ⊢ (𝔹 × ℝ≥0),
      Ch.Meaning.Rewrite.LawRefines composed.exhibit (.bind fairCoin (.ret value)) ∧
        Ch.Syntax.Core.Pure value ∧
        ∀ pure : Ch.Syntax.Core.Pure value, ∀ input : Env base [.bool],
          value.eval base pure input = (input.1, weight.eval base weight_pure input) := by
  refine ⟨?value, ?_, ?_, ?_⟩
  rotate_left
  · rw [composed_exhibit]
    refine (Ch.Meaning.Rewrite.bind_assoc_lawRefines _ _ _).trans ?_
    apply Ch.Meaning.Rewrite.bind_congr_lawRefines
    refine (Ch.Meaning.Rewrite.ret_bind_lawRefines (.refl _) _).trans ?_
    refine (Ch.Meaning.Rewrite.bind_assoc_lawRefines _ _ _).trans ?_
    refine (Ch.Meaning.Rewrite.ret_bind_lawRefines (.refl _) _).trans ?_
    refine (Ch.Meaning.Rewrite.bind_assoc_lawRefines _ _ _).trans ?_
    refine (Ch.Meaning.Rewrite.ret_bind_lawRefines (.refl _) _).trans ?_
    exact Ch.Meaning.Rewrite.ret_bind_lawRefines (.refl _) _
  · decide +kernel
  · intro pure input
    let first : Val [.bool] (.product .bool (.real .nonneg)) := ch% x ⊢ (x, 1)
    let score : Val [.bool] (.real .nonneg) := ch% if first.1 then 0.75 else 0.25
    let next : Val [.bool] (.product .bool (.real .nonneg)) := ch% (first.1, score)
    let expanded : Val [.bool] (.product .bool (.real .nonneg)) :=
      ch% (next.1, first.2 * next.2)
    change expanded.eval base (by decide +kernel) input = _
    simp only [expanded, next, score, first, phrase_eval, Var.get, weight]
    change (input.1, NNReal.mul (NNReal.ofRat 1 (by decide +kernel)) _) = _
    rw [NNReal.ofRat_one, NNReal.one_mul]

/-- The composed sampler and the direct scored-coin sampler have the same
probability kernel. Reassociation, substitution of returned values, and the
unit-weight identity remove the intermediate bindings. -/
theorem composed_delivered
    (reading : FirstOrderInterpretation .nil (.product .bool (.real .nonneg)) composed.exhibit) :
    ∃ direct : FirstOrderInterpretation .nil (.product .bool (.real .nonneg)) delivered,
      direct.kernel = reading.kernel := by
  obtain ⟨value, refines, pure, evaluates⟩ := composed_rewrites
  obtain ⟨flat, same⟩ := refines.kernel reading
  let body : FirstOrderInterpretation (FirstOrderContext.cons .bool .nil)
      (.product .bool (.real .nonneg)) (.ret value) := .ret pure
  let directBody : FirstOrderInterpretation (FirstOrderContext.cons .bool .nil)
      (.product .bool (.real .nonneg)) (ch% x ⊢ pure (x, if x then 0.75 else 0.25)) := .ret rfl
  have bodySame : ∀ input, directBody.kernel input = body.kernel input := by
    intro input
    rw [FirstOrderInterpretation.kernel_ret_eval rfl,
      FirstOrderInterpretation.kernel_ret_eval pure, evaluates]
    simp only [phrase_eval, Var.get, weight]
  obtain ⟨direct, directSame⟩ := Ch.Meaning.Rewrite.Spine.bind_congr_firstOrder fairCoin
    .bool flat body ⟨directBody, bodySame⟩
  exact ⟨direct, Kernel.ext fun input => (directSame input).trans (same input)⟩

/-- A weighted-sampler answer with the direct fair-draw-and-score code as its
exhibit. Its guarantee is transported from the composed answer along equality
of the samplers' probability kernels. -/
noncomputable def sampler : WeightedSampler weighted_coin :=
  RePPL.Inference.Weighted.Law.toLaw (o := .bool) ⟨delivered, by
    obtain ⟨source, witness, satisfies, sampled, realized⟩ :=
      RePPL.Inference.Weighted.Law.view .bool composed
    obtain ⟨direct, same⟩ := composed_delivered sampled
    apply law_view_of source
    exact ⟨witness, satisfies, direct, by rw [same]; exact realized⟩⟩

/-- The answer's exhibit is the fair coin draw paired with its conditional score. -/
theorem sampler_exhibit : sampler.exhibit = (ch% do
    let x ← flip 0.5
    return (x, if x then 0.75 else 0.25)) := rfl

/-- The direct sampler's weighted expectations recover the scored model's
unnormalized integrals for every nonnegative measurable statistic. -/
theorem delivered_properlyWeighted :
    ∃ source : FirstOrderInterpretation .nil .bool weighted_coin,
      ∃ sampled : FirstOrderInterpretation .nil (.product .bool (.real .nonneg)) delivered,
        Probability.Inference.ProperlyWeighted (source.kernel ()) (sampled.kernel ()) := by
  obtain ⟨source, witness, weighted, sampled, realized⟩ :=
    RePPL.Inference.Weighted.Law.view .bool sampler
  refine ⟨source, sampled, ?_⟩
  rw [← realized] at weighted
  exact weighted ()

private noncomputable def referenceMass : Mass weighted_coin := by
  apply_rule Inference.Exact.Enumerated.enumeratedMass

private theorem referenceMass_value :
    referenceMass.exhibit.eval () = NNReal.ofRat (1 / 2) (by decide +kernel) := by
  have ran : Ch.Exact.Representation.Quote.value? referenceMass.exhibit.value =
      some (Ch.Exact.Term.NNTerm.ofNNRat ⟨1 / 2, by decide +kernel⟩) := by decide +kernel
  obtain ⟨pure, equal⟩ := Ch.Exact.Representation.Quote.value?_embed (.real .nonneg) ran
  refine (Inference.Exact.Law.Continuous.Law.Scalar.eval_ofAtomic .nil referenceMass.exhibit
    ()).trans ?_
  refine equal.trans ?_
  change (Ch.Exact.Term.NNTerm.ofNNRat ⟨1 / 2, by decide +kernel⟩).denote = _
  exact Ch.Exact.Term.NNTerm.denote_ofNNRat _

/-- The model's total mass, delivered as the pure literal `0.5`. -/
noncomputable def mass : Mass weighted_coin where
  exhibit := ⟨ch% 0.5, rfl⟩
  holds := by
    refine (Inference.Exact.Integral.Kernel.massToLaw (o := .bool)
      ⟨⟨ch% 0.5, ⟨rfl, Ch.Meaning.Measurable.Evidence.valueMeasurable _ _ _ rfl⟩⟩, ?_⟩).holds
    let reading : FirstOrderInterpretation .nil .bool weighted_coin := .ofBuildable _ _ _
    apply law_view_of reading
    refine ⟨fun _ => ENNReal.finite (NNReal.ofRat (1 / 2) (by decide +kernel)), ?_, ?_⟩
    · intro input
      have correct := referenceMass.correct_eval reading input
      cases input
      have value :=
        (Inference.Exact.Law.Continuous.Law.Scalar.toChurchValue_eval .nil referenceMass.exhibit
          ()).trans referenceMass_value
      change ENNReal.finite ((referenceMass.exhibit.toChurchValue .nil).eval ()) =
        reading.kernel () Set.univ at correct
      rw [value] at correct
      simp only [Kernel.precomp_apply, lintegral_const, ENNReal.one_mul]
      have inputEq : (Encoding.closed FirstOrderContext.nil).encode () = () := by
        cases (Encoding.closed FirstOrderContext.nil).encode ()
        rfl
      rw [inputEq]
      exact correct.symm
    · intro input
      simp only [ChurchValue.eval, phrase_eval]
      apply congrArg ENNReal.finite
      apply NNReal.ofRat_congr <;> decide +kernel

/-- The mass answer's code is the literal `0.5`. -/
theorem mass_exhibit : mass.exhibit.value = (ch% (0.5 : ℝ≥0)) := rfl

/-- The mass answer evaluates to exactly one half. -/
theorem mass_value : mass.exhibit.eval () = NNReal.ofRat (1 / 2) (by decide +kernel) := by
  refine (Inference.Exact.Law.Continuous.Law.Scalar.eval_ofAtomic .nil mass.exhibit ()).trans ?_
  change (ch% (0.5 : ℝ≥0) : Val [] (.real .nonneg)).eval base (by decide +kernel) () = _
  simp only [phrase_eval]
  apply NNReal.ofRat_congr <;> decide +kernel

end Examples.WeightedCoin
