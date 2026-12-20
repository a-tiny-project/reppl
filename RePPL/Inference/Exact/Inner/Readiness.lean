module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Inner.Normalize
public import RePPL.Inference.Exact.Enumerate.Threshold
public import Probability.Measure.Integral.Density.Atoms
public import RePPL.Ch.Meaning.Measurable.Condition
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Inner.Readiness

open Ch Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Meaning Probability.Measure Probability.Real

variable (ops : Enumerate.ListOps.Carrier) {context : Ctx} {ty : Ty} {grade : Grade}

@[trust_claim] theorem totalCode_eq {source : Code context grade ty}
    {code : Val context (Enumerate.Walk.Accum ops ty)}
    (emits : Enumerate.Walk.Emits ops source code) {environment : FirstOrderContext context}
    {result : FirstOrder ty} (reading : FirstOrderInterpretation environment result source)
    (mass : Env base context → NNReal)
    (law : ∀ input, reading.kernel input Set.univ = ENNReal.finite (mass input))
    (input : Env base context) :
    (Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops result.total emits.pure)
        input = mass input := by
  obtain ⟨_, totalLaw⟩ := Runtime.totalCode_correct ops emits environment result
  exact ENNReal.finite_injective ((totalLaw input).trans (law input))

@[trust_claim] theorem condition_flip_total {threshold : (RatIn .unitInterval)}
    {likelihood : Val (.bool :: context) (.real .nonneg)} (pure : Core.Pure likelihood)
    {code : Val context (Enumerate.Walk.Accum ops .bool)}
    (emits : Enumerate.Walk.Emits ops (Code.condition (Code.flip threshold) likelihood) code)
    (environment : FirstOrderContext context) (input : Env base context) :
    (Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops rfl emits.pure) input =
      NNReal.add
        (NNReal.mul
          (Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdComplement threshold))
          (likelihood.eval base pure (false, input)))
        (NNReal.mul (Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdValue threshold))
          (likelihood.eval base pure (true, input))) := by
  have body : FirstOrderInterpretation (.cons .bool environment) .bool
      (.bind (.score likelihood) (.ret (.var (.tail .head)))) :=
    (FirstOrderInterpretation.score pure).bind (FirstOrderInterpretation.ret rfl)
  have reading : FirstOrderInterpretation environment .bool
      (Code.condition (Code.flip threshold) likelihood) :=
    (Enumerate.Threshold.thresholdMeaning environment threshold).bind body
  apply totalCode_eq ops emits reading
  intro input
  refine (congrArg (fun measure : Measure FirstOrder.bool.space => measure Set.univ)
      (FirstOrderInterpretation.kernel_condition_apply reading
        (Enumerate.Threshold.thresholdMeaning environment threshold) body pure input)).trans
    ?_
  rw [Enumerate.Threshold.threshold_kernel,
    Measure.withDensity_apply _ _ FirstOrder.bool.space.univ, Measure.restrict_univ]
  refine (RuntimeTable.integral FirstOrder.bool.space _ _
      (show ENNRealMeasurable FirstOrder.bool.space _ from ENNRealMeasurable.from_discrete _)).trans
    ?_
  simp only [List.map_cons, List.map_nil, ENNReal.additiveLaws.listSum_cons,
    ENNReal.additiveLaws.listSum_nil, ENNReal.add_zero, ENNReal.finite_mul_finite]
  rfl

@[trust_claim] theorem condition_flip_point {threshold : (RatIn .unitInterval)}
    {likelihood : Val (.bool :: context) (.real .nonneg)} (pure : Core.Pure likelihood)
    {environment : FirstOrderContext context}
    (reading : FirstOrderInterpretation environment .bool
      (Code.condition (Code.flip threshold) likelihood))
    (input : Env base context) (point : Bool) :
    reading.kernel input (Set.singleton point) =
      ENNReal.finite (NNReal.mul (likelihood.eval base pure (point, input))
        (if point then
          Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdValue threshold)
        else
          Enumerate.Threshold.thresholdMass
            (Carrier.Threshold.thresholdComplement threshold))) := by
  have body : FirstOrderInterpretation (.cons .bool environment) .bool
      (.bind (.score likelihood) (.ret (.var (.tail .head)))) :=
    (FirstOrderInterpretation.score pure).bind (FirstOrderInterpretation.ret rfl)
  rw [FirstOrderInterpretation.kernel_condition_apply reading
      (Enumerate.Threshold.thresholdMeaning environment threshold) body pure input,
    Measure.withDensity_singleton _ _ (FirstOrder.bool.singleton_measurable point),
    Enumerate.Threshold.threshold_kernel]
  change ENNReal.mul _ (Measure.add _ (Measure.add _ (Measure.zero _)) _) = _
  rw [Measure.add_apply_measurable _ _ (FirstOrder.bool.singleton_measurable point),
    Measure.add_apply_measurable _ _ (FirstOrder.bool.singleton_measurable point),
    Measure.zero_apply, ENNReal.add_zero,
    Measure.smul_apply_measurable _ _ (FirstOrder.bool.singleton_measurable point),
    Measure.smul_apply_measurable _ _ (FirstOrder.bool.singleton_measurable point),
    Measure.dirac_apply _ _ (FirstOrder.bool.singleton_measurable point),
    Measure.dirac_apply _ _ (FirstOrder.bool.singleton_measurable point)]
  cases point <;>
    simp [Set.singleton, ENNReal.mul_one, ENNReal.mul_zero, ENNReal.zero_add, ENNReal.add_zero,
      ENNReal.finite_mul_finite]

@[trust_claim] theorem normalized_point {source : Code context .sfin ty}
    {code : Val context (Enumerate.Walk.Accum ops ty)}
    (emits : Enumerate.Walk.Emits ops source code) {environment : FirstOrderContext context}
    {result : FirstOrder ty} (reading : FirstOrderInterpretation environment result source)
    (input : Env base context) (point : ty.denote base)
    (nonzero : (Runtime.totalCode ops code).eval base
        (Runtime.totalCode_pure ops result.total emits.pure) input ≠ NNReal.zero)
    (mass : NNReal) (law : reading.kernel input (Set.singleton point) = ENNReal.finite mass) :
    (⟨Safe.normalizeOk reading.safe⟩ : FirstOrderInterpretation environment result
          (Code.normalizeOk source)).kernel
        input (Set.singleton point) =
      ENNReal.finite (NNReal.mul
        (NNReal.div NNReal.one
          ((Runtime.totalCode ops code).eval base
            (Runtime.totalCode_pure ops result.total emits.pure) input))
        mass) := by
  obtain ⟨_, totalLaw⟩ := Runtime.totalCode_correct ops emits environment result
  have ready := Measure.IsNormalizable.of_finite_mass (totalLaw input).symm nonzero
  rw [Normalize.kernel_normalizeOk_normalized reading input ready,
    Measure.normalize_eq_of_total_eq _ ready (totalLaw input).symm,
    Measure.smul_apply_measurable _ _ (result.singleton_measurable point), law,
    ENNReal.finite_mul_finite]

@[trust_claim] theorem promoted_point {source : Code context .sfin ty}
    {code : Val context (Enumerate.Walk.Accum ops ty)}
    (emits : Enumerate.Walk.Emits ops source code) {environment : FirstOrderContext context}
    {result : FirstOrder ty} (sourceReading : FirstOrderInterpretation environment result source)
    (reading : FirstOrderInterpretation environment result (.promote (Code.normalizeOk source)))
    (input : Env base context) (point : ty.denote base)
    (nonzero : (Runtime.totalCode ops code).eval base
        (Runtime.totalCode_pure ops result.total emits.pure) input ≠ NNReal.zero)
    (mass : NNReal) (law : sourceReading.kernel input (Set.singleton point) = ENNReal.finite mass) :
    reading.kernel input (Set.singleton point) =
      ENNReal.finite (NNReal.mul
        (NNReal.div NNReal.one
          ((Runtime.totalCode ops code).eval base
            (Runtime.totalCode_pure ops result.total emits.pure) input))
        mass) := by
  obtain ⟨_, totalLaw⟩ := Runtime.totalCode_correct ops emits environment result
  have ready := Measure.IsNormalizable.of_finite_mass (totalLaw input).symm nonzero
  rw [FirstOrderInterpretation.kernel_promoteNormalizeOk_apply reading sourceReading input ready,
    Measure.normalize_eq_of_total_eq _ ready (totalLaw input).symm,
    Measure.smul_apply_measurable _ _ (result.singleton_measurable point), law,
    ENNReal.finite_mul_finite]

@[trust_claim] theorem condition_flip_nonzero {threshold : (RatIn .unitInterval)}
    {likelihood : Val (.bool :: context) (.real .nonneg)} (pure : Core.Pure likelihood)
    {code : Val context (Enumerate.Walk.Accum ops .bool)}
    (emits : Enumerate.Walk.Emits ops (Code.condition (Code.flip threshold) likelihood) code)
    (environment : FirstOrderContext context)
    (supported : ∀ input : Env base context,
      (Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdComplement threshold) ≠
            NNReal.zero ∧ likelihood.eval base pure (false, input) ≠ NNReal.zero) ∨
        (Enumerate.Threshold.thresholdMass (Carrier.Threshold.thresholdValue threshold) ≠
            NNReal.zero ∧ likelihood.eval base pure (true, input) ≠ NNReal.zero))
    (input : Env base context) :
    (Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops rfl emits.pure) input ≠
      NNReal.zero := by
  rw [condition_flip_total ops pure emits environment]
  intro zero
  obtain ⟨left, right⟩ := NNReal.add_eq_zero_iff.mp zero
  rcases supported input with ⟨prior, likelihood⟩ | ⟨prior, likelihood⟩
  · exact (NNReal.mul_eq_zero_iff.mp left).elim prior likelihood
  · exact (NNReal.mul_eq_zero_iff.mp right).elim prior likelihood

@[trust_claim] theorem emits_condition_return {parameter : Ty} {source : Code context .prob ty}
    {value : Val (ty :: context) parameter}
    {likelihood : Val (parameter :: ty :: context) (.real .nonneg)}
    (parameterOrder : FirstOrder parameter) (valuePure : Core.Pure value)
    (likelihoodPure : Core.Pure likelihood) {code : Val context (Enumerate.Walk.Accum ops ty)}
    (emits : Enumerate.Walk.Emits ops
      (.bind source
        (.bind (.ret value) (.bind (.score likelihood) (.ret (.var (.tail (.tail .head)))))))
      code) :
    Enumerate.Walk.Emits ops (Code.condition source (.app (.lam likelihood) value)) code := by
  have composedPure : Core.Pure (.app (.lam likelihood) value) := by
    simp only [Core.Pure] at valuePure likelihoodPure
    simp [Core.Pure, Phrase.admitted, total_reads, parameterOrder.total, valuePure, likelihoodPure]
  refine ⟨emits.pure, fun environment result => ?_⟩
  obtain ⟨original, law⟩ := emits.sound environment result
  have originalReturned : FirstOrderInterpretation
      (.cons .unit (.cons parameterOrder (.cons result environment))) result
      (.ret (.var (.tail (.tail .head)))) := .ret result.total
  have originalScored :=
    (FirstOrderInterpretation.score (e := .cons parameterOrder (.cons result environment))
        likelihoodPure).bind
      originalReturned
  have bound :=
    (FirstOrderInterpretation.ret (e := .cons result environment) (o := parameterOrder)
        valuePure).bind
      originalScored
  have returned : FirstOrderInterpretation (.cons .unit (.cons result environment)) result
      (.ret (.var (.tail .head))) := .ret result.total
  have scored :=
    (FirstOrderInterpretation.score (e := .cons result environment) composedPure).bind returned
  have conditioned : FirstOrderInterpretation environment result
      (Code.condition source (.app (.lam likelihood) value)) :=
    (original.source (a := result)).bind scored
  refine ⟨conditioned, fun input weight rest => ?_⟩
  have equal : original.kernel input = conditioned.kernel input := by
    erw [FirstOrderInterpretation.kernel_bind_apply result original bound input,
      FirstOrderInterpretation.kernel_bind_apply result conditioned scored input]
    apply congrArg (Measure.bind _)
    apply Kernel.ext
    intro sampled
    rw [Kernel.precomp_apply, Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_ret_bind parameterOrder valuePure bound originalScored,
      FirstOrderInterpretation.kernel_bind_apply .unit originalScored originalReturned,
      FirstOrderInterpretation.kernel_bind_apply .unit scored returned,
      FirstOrderInterpretation.kernel_score_apply _ likelihoodPure,
      FirstOrderInterpretation.kernel_score_apply _ composedPure, Measure.smul_bind,
      Measure.smul_bind, Measure.dirac_bind, Measure.dirac_bind, Kernel.precomp_apply,
      Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_ret_eval
        (value := (.var (.tail (.tail .head)) : Val (.unit :: parameter :: ty :: context) ty))
        result.total originalReturned,
      FirstOrderInterpretation.kernel_ret_eval
        (value := (.var (.tail .head) : Val (.unit :: ty :: context) ty)) result.total returned]
    simp only [phrase_eval, Var.get]
  rw [← equal]
  exact law input weight rest

end RePPL.Inference.Exact.Inner.Readiness
