module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Enumerate.Threshold
public import RePPL.Inference.Exact.Enumerate.Listed
public import RePPL.Inference.Exact.Inner.Normalize
public import RePPL.Ch.Meaning.Measurable.Condition

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Inner.ThresholdCondition

open Ch Ch.Syntax.Core Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Meaning
open Probability.Measure Probability.Real Probability.Real.Construction

variable {context : Ctx} {environment : FirstOrderContext context}
  {threshold : Val context (.real .unitInterval)}
  {likelihood : Val (.bool :: context) (.real .nonneg)}

def source (threshold : Val context (.real .unitInterval))
    (likelihood : Val (.bool :: context) (.real .nonneg)) : Code context .sfin .bool :=
  ch% do
    let selected ← Enumerate.Threshold.valueSource threshold
    score (likelihood selected)
    return selected

noncomputable def priorTrue (thresholdPure : Core.Pure threshold) (input : Env base context) :
    NNReal :=
  NNReal.ofReal (threshold.eval base thresholdPure input).val

noncomputable def priorFalse (thresholdPure : Core.Pure threshold) (input : Env base context) :
    NNReal :=
  NNReal.ofReal (Dedekind.sub Dedekind.one (threshold.eval base thresholdPure input).val)

noncomputable def trueWeight (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood) (input : Env base context) : NNReal :=
  NNReal.mul (priorTrue thresholdPure input) (likelihood.eval base likelihoodPure (true, input))

noncomputable def falseWeight (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood) (input : Env base context) : NNReal :=
  NNReal.mul (priorFalse thresholdPure input) (likelihood.eval base likelihoodPure (false, input))

noncomputable def totalWeight (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood) (input : Env base context) : NNReal :=
  NNReal.add (falseWeight thresholdPure likelihoodPure input)
    (trueWeight thresholdPure likelihoodPure input)

theorem trueWeight_toReal (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood) (input : Env base context) :
    NNReal.toReal (trueWeight thresholdPure likelihoodPure input) =
      Dedekind.mul (threshold.eval base thresholdPure input).val
        (likelihood.eval base likelihoodPure (true, input)).val := by
  rw [trueWeight, NNReal.toReal_mul, priorTrue,
    NNReal.toReal_ofReal (threshold.eval base thresholdPure input).property.1]
  rfl

theorem falseWeight_toReal (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood) (input : Env base context) :
    NNReal.toReal (falseWeight thresholdPure likelihoodPure input) =
      Dedekind.mul (Dedekind.sub Dedekind.one (threshold.eval base thresholdPure input).val)
        (likelihood.eval base likelihoodPure (false, input)).val := by
  rw [falseWeight, NNReal.toReal_mul, priorFalse,
    NNReal.toReal_ofReal
      (Dedekind.sub_nonnegative (threshold.eval base thresholdPure input).property.2)]
  rfl

theorem totalWeight_toReal (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood) (input : Env base context) :
    NNReal.toReal (totalWeight thresholdPure likelihoodPure input) =
      Dedekind.add
        (Dedekind.mul (Dedekind.sub Dedekind.one (threshold.eval base thresholdPure input).val)
          (likelihood.eval base likelihoodPure (false, input)).val)
        (Dedekind.mul (threshold.eval base thresholdPure input).val
          (likelihood.eval base likelihoodPure (true, input)).val) := by
  rw [totalWeight, NNReal.toReal_add, falseWeight_toReal, trueWeight_toReal]

theorem quotient_toReal (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood) (input : Env base context) :
    NNReal.toReal (NNReal.div (trueWeight thresholdPure likelihoodPure input)
        (totalWeight thresholdPure likelihoodPure input)) =
      Dedekind.div
        (Dedekind.mul (threshold.eval base thresholdPure input).val
          (likelihood.eval base likelihoodPure (true, input)).val)
        (Dedekind.add
          (Dedekind.mul (Dedekind.sub Dedekind.one (threshold.eval base thresholdPure input).val)
            (likelihood.eval base likelihoodPure (false, input)).val)
          (Dedekind.mul (threshold.eval base thresholdPure input).val
            (likelihood.eval base likelihoodPure (true, input)).val)) := by
  rw [NNReal.toReal_div, trueWeight_toReal, totalWeight_toReal]

theorem trueMass_value (thresholdPure : Core.Pure threshold)
    (pure : Core.Pure (Retry.Threshold.trueMass threshold)) (input : Env base context) :
    (Retry.Threshold.trueMass threshold).eval base pure input = priorTrue thresholdPure input := by
  simp only [Retry.Threshold.trueMass, phrase_eval, UnaryOp.eval]
  rfl

theorem falseMass_value (thresholdPure : Core.Pure threshold)
    (pure : Core.Pure (Retry.Threshold.falseMass threshold)) (input : Env base context) :
    (Retry.Threshold.falseMass threshold).eval base pure input =
      priorFalse thresholdPure input := by
  apply Subtype.ext
  rw [Retry.Threshold.falseMass_val threshold thresholdPure pure input]
  exact (NNReal.toReal_ofReal (Dedekind.sub_nonnegative
    (threshold.eval base thresholdPure input).property.2)).symm

theorem prior_law (environment : FirstOrderContext context) (thresholdPure : Core.Pure threshold)
    (input : Env base context) :
    (Enumerate.Threshold.valueMeaning environment threshold thresholdPure).kernel input =
      RuntimeTable.measure FirstOrder.bool.space
        [(false, priorFalse thresholdPure input), (true, priorTrue thresholdPure input)] := by
  rw [Enumerate.Threshold.value_kernel environment threshold thresholdPure input,
    falseMass_value thresholdPure, trueMass_value thresholdPure]

theorem bodyMeaning (environment : FirstOrderContext context)
    (likelihoodPure : Core.Pure likelihood) :
    FirstOrderInterpretation (.cons .bool environment) .bool
      (.bind (.score likelihood) (.ret (.var (.tail .head)))) :=
  .bind (a := .unit) (.score likelihoodPure) (.ret rfl)

theorem sourceMeaning (environment : FirstOrderContext context)
    (thresholdPure : Core.Pure threshold) (likelihoodPure : Core.Pure likelihood) :
    FirstOrderInterpretation environment .bool (source threshold likelihood) :=
  .bind (a := .bool) (Enumerate.Threshold.valueMeaning environment threshold thresholdPure)
    (bodyMeaning environment likelihoodPure)

theorem source_law (thresholdPure : Core.Pure threshold) (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool (source threshold likelihood))
    (input : Env base context) :
    reading.kernel input =
      RuntimeTable.measure FirstOrder.bool.space
        [(false, falseWeight thresholdPure likelihoodPure input),
          (true, trueWeight thresholdPure likelihoodPure input)] := by
  have conditioned : reading.kernel input =
      ((Enumerate.Threshold.valueMeaning environment threshold thresholdPure).kernel
          input).withDensity
        (fun point => ENNReal.finite (likelihood.eval base likelihoodPure (point, input))) :=
    FirstOrderInterpretation.kernel_condition_apply reading
      (Enumerate.Threshold.valueMeaning environment threshold thresholdPure)
      (bodyMeaning environment likelihoodPure) likelihoodPure input
  rw [conditioned]
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro test measurable
  rw [lintegral_withDensity _ (ENNRealMeasurable.from_discrete _) measurable,
    prior_law environment thresholdPure input, Enumerate.Discrete.lintegral_rows .bool,
    Enumerate.Discrete.lintegral_rows .bool]
  simp only [List.map_cons, List.map_nil, Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum,
    ENNReal.add_zero, falseWeight, trueWeight]
  rw [← ENNReal.mul_assoc, ← ENNReal.mul_assoc, ENNReal.finite_mul_finite,
    ENNReal.finite_mul_finite]

theorem source_false (thresholdPure : Core.Pure threshold) (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool (source threshold likelihood))
    (input : Env base context) :
    reading.kernel input (Set.singleton false) =
      ENNReal.finite (falseWeight thresholdPure likelihoodPure input) := by
  rw [source_law thresholdPure likelihoodPure reading input,
    Enumerate.Discrete.measure_singleton .bool .bool]
  simp [Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum, Enumerate.Discrete.equal,
    NNReal.add_zero]

theorem source_true (thresholdPure : Core.Pure threshold) (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool (source threshold likelihood))
    (input : Env base context) :
    reading.kernel input (Set.singleton true) =
      ENNReal.finite (trueWeight thresholdPure likelihoodPure input) := by
  rw [source_law thresholdPure likelihoodPure reading input,
    Enumerate.Discrete.measure_singleton .bool .bool]
  simp [Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum, Enumerate.Discrete.equal,
    NNReal.add_zero, NNReal.zero_add]

theorem source_total (thresholdPure : Core.Pure threshold) (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool (source threshold likelihood))
    (input : Env base context) :
    reading.kernel input Set.univ =
      ENNReal.finite (totalWeight thresholdPure likelihoodPure input) := by
  rw [source_law thresholdPure likelihoodPure reading input, RuntimeTable.measure_univ]
  unfold RuntimeTable.mass
  simp only [List.map_cons, List.map_nil, Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum,
    NNReal.add_zero]
  rfl

theorem normalizable (thresholdPure : Core.Pure threshold) (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool (source threshold likelihood))
    (input : Env base context)
    (nonzero : totalWeight thresholdPure likelihoodPure input ≠ NNReal.zero) :
    Measure.IsNormalizable (reading.kernel input) :=
  Measure.IsNormalizable.of_finite_mass (source_total thresholdPure likelihoodPure reading input)
    nonzero

theorem reciprocal_mul (numerator denominator : NNReal) :
    NNReal.mul (NNReal.div NNReal.one denominator) numerator =
      NNReal.div numerator denominator := by
  apply NNReal.ext
  rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_one,
    ← Dedekind.div_mul_right, Dedekind.one_mul]

theorem normalized_true (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool
      (Code.normalizeOk (source threshold likelihood)))
    (input : Env base context)
    (nonzero : totalWeight thresholdPure likelihoodPure input ≠ NNReal.zero) :
    reading.kernel input (Set.singleton true) =
      ENNReal.finite (NNReal.div (trueWeight thresholdPure likelihoodPure input)
        (totalWeight thresholdPure likelihoodPure input)) := by
  let meaning := sourceMeaning environment thresholdPure likelihoodPure
  let ready := normalizable thresholdPure likelihoodPure meaning input nonzero
  have normalized : reading.kernel input = Measure.normalize (meaning.kernel input) ready :=
    Normalize.kernel_normalizeOk_normalized meaning input ready
  rw [normalized,
    Measure.normalize_eq_of_total_eq _ _ (source_total thresholdPure likelihoodPure meaning input),
    Measure.smul_apply_measurable _ _ (FirstOrder.bool.singleton_measurable true),
    source_true thresholdPure likelihoodPure meaning input, ENNReal.finite_mul_finite,
    reciprocal_mul]

theorem normalized_true_integral (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool
      (Code.normalizeOk (source threshold likelihood)))
    (input : Env base context)
    (nonzero : totalWeight thresholdPure likelihoodPure input ≠ NNReal.zero) :
    lintegral (reading.kernel input)
        (fun (point : Bool) => if point then ENNReal.one else ENNReal.zero) =
      ENNReal.finite (NNReal.div (trueWeight thresholdPure likelihoodPure input)
        (totalWeight thresholdPure likelihoodPure input)) := by
  rw [lintegral_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true, ENNReal.mul_zero, ENNReal.zero_add,
    ENNReal.mul_one]
  exact normalized_true thresholdPure likelihoodPure reading input nonzero

theorem normalized_zero (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool
      (Code.normalizeOk (source threshold likelihood)))
    (input : Env base context)
    (zero : totalWeight thresholdPure likelihoodPure input = NNReal.zero) :
    reading.kernel input = Measure.zero FirstOrder.bool.space := by
  let meaning := sourceMeaning environment thresholdPure likelihoodPure
  have massZero : meaning.kernel input Set.univ = ENNReal.zero := by
    rw [source_total thresholdPure likelihoodPure meaning input, zero]
    rfl
  exact Normalize.kernel_normalizeOk_zero meaning input massZero

theorem normalized_zero_integral (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool
      (Code.normalizeOk (source threshold likelihood)))
    (input : Env base context)
    (zero : totalWeight thresholdPure likelihoodPure input = NNReal.zero) :
    lintegral (reading.kernel input)
        (fun (point : Bool) => if point then ENNReal.one else ENNReal.zero) = ENNReal.zero := by
  rw [normalized_zero thresholdPure likelihoodPure reading input zero]
  exact lintegral_zero_measure _

theorem promoted_true (thresholdPure : Core.Pure threshold) (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool
      (.promote (Code.normalizeOk (source threshold likelihood))))
    (input : Env base context)
    (nonzero : totalWeight thresholdPure likelihoodPure input ≠ NNReal.zero) :
    reading.kernel input (Set.singleton true) =
      ENNReal.finite (NNReal.div (trueWeight thresholdPure likelihoodPure input)
        (totalWeight thresholdPure likelihoodPure input)) := by
  let meaning := sourceMeaning environment thresholdPure likelihoodPure
  let normalized : FirstOrderInterpretation environment .bool
      (Code.normalizeOk (source threshold likelihood)) := ⟨Safe.normalizeOk meaning.safe⟩
  let ready := normalizable thresholdPure likelihoodPure meaning input nonzero
  have same : reading.kernel input = normalized.kernel input :=
    (FirstOrderInterpretation.kernel_promoteNormalizeOk_apply reading meaning input ready).trans
      (Normalize.kernel_normalizeOk_normalized meaning input ready).symm
  rw [same]
  exact normalized_true thresholdPure likelihoodPure normalized input nonzero

theorem promoted_true_integral (thresholdPure : Core.Pure threshold)
    (likelihoodPure : Core.Pure likelihood)
    (reading : FirstOrderInterpretation environment .bool
      (.promote (Code.normalizeOk (source threshold likelihood))))
    (input : Env base context)
    (nonzero : totalWeight thresholdPure likelihoodPure input ≠ NNReal.zero) :
    lintegral (reading.kernel input)
        (fun (point : Bool) => if point then ENNReal.one else ENNReal.zero) =
      ENNReal.finite (NNReal.div (trueWeight thresholdPure likelihoodPure input)
        (totalWeight thresholdPure likelihoodPure input)) := by
  rw [lintegral_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true, ENNReal.mul_zero, ENNReal.zero_add,
    ENNReal.mul_one]
  exact promoted_true thresholdPure likelihoodPure reading input nonzero

end RePPL.Inference.Exact.Inner.ThresholdCondition
