module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Plan
public import RePPL.Ch.Meaning.Measurable.WeightQuotient
public import RePPL.Ch.Meaning.Retry.Threshold
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Blocks.BooleanDraw

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space Exact.Plan Probability.Measure Probability.Real
open Probability.Measure.Real

variable {context : Ctx} {environment : FirstOrderContext context}

def drawCode {source : Ctx} (weight : source ⊢ ℝ≥0) (place : Renaming source context)
    (mass : context ⊢ ℝ≥0) : context ⊢ Prob 𝔹 :=
  let ratio := Code.weightQuotient weight (Renaming.skip (.real .unitInterval) place)
    (mass.rename (Renaming.weaken (.real .unitInterval)))
  ch% do
    let draw ← Uniform
    return toReal draw < toReal ratio

theorem drawReturn_pure {source : Ctx} {sourceEnvironment : FirstOrderContext source}
    (weight : ChurchValue sourceEnvironment (.real .nonneg)) (place : Renaming source context)
    (mass : ChurchValue environment (.real .nonneg)) :
    Pure (context := (.real .unitInterval) :: context)
      (.lt .all (.widen rfl (.var .head))
        (.widen rfl
          (Code.weightQuotient weight.value (Renaming.skip (.real .unitInterval) place)
            (mass.value.rename (Renaming.weaken (.real .unitInterval)))))) :=
  Bool.and_eq_true_iff.mpr ⟨rfl,
    Code.weightQuotient_pure weight.evidence.pure
      ((mass.value.admitted_rename _).trans mass.evidence.pure)⟩

theorem drawReturn_measurable {source : Ctx} {sourceEnvironment : FirstOrderContext source}
    (weight : ChurchValue sourceEnvironment (.real .nonneg)) (place : Renaming source context)
    (mass : ChurchValue environment (.real .nonneg)) :
    ValueMeasurable (FirstOrderContext.cons (.real .unitInterval) environment) .bool
      (.lt .all (.widen rfl (.var .head))
        (.widen rfl
          (Code.weightQuotient weight.value (Renaming.skip (.real .unitInterval) place)
            (mass.value.rename (Renaming.weaken (.real .unitInterval))))))
      (drawReturn_pure weight place mass) :=
  ValueMeasurable.binary (.lt .all)
    (ValueMeasurable.unary (.widen rfl)
      (ValueMeasurable.var (FirstOrderContext.cons (.real .unitInterval) environment) .head))
    (ValueMeasurable.unary (.widen rfl)
      (Meaning.Measurable.WeightQuotient.weightQuotient_measurable weight.evidence.measurable
        (Renaming.skip (.real .unitInterval) place)
        (ValueMeasurable.rename mass.evidence.measurable
          (FirstOrderContext.cons (.real .unitInterval) environment)
          (Renaming.weaken (.real .unitInterval)))))

theorem drawInterpretation {source : Ctx} {sourceEnvironment : FirstOrderContext source}
    (weight : ChurchValue sourceEnvironment (.real .nonneg)) (place : Renaming source context)
    (mass : ChurchValue environment (.real .nonneg)) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment .bool
      (drawCode weight.value place mass.value) :=
  Meaning.Safe.FirstOrder.FirstOrderInterpretation.bind (a := (.real .unitInterval))
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.uniform
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (drawReturn_pure weight place mass))

private theorem weaken_eval {ty : Ty} (value : ChurchValue environment (.real .nonneg))
    (pure : Pure (value.value.rename (Renaming.weaken ty))) (sampled : ty.denote base)
    (input : Env base context) :
    (value.value.rename (Renaming.weaken ty)).eval base pure (sampled, input) =
      value.eval input := by
  rw [Phrase.eval_rename]
  change value.value.eval base _ (Renaming.eval base (Renaming.weaken ty) (sampled, input)) = _
  rw [Renaming.eval_weaken]
  rfl

theorem drawInterpretation_true {source : Ctx} {sourceEnvironment : FirstOrderContext source}
    (weight : ChurchValue sourceEnvironment (.real .nonneg)) (place : Renaming source context)
    (mass : ChurchValue environment (.real .nonneg)) (input : Env base context)
    (atMostOne : Probability.Real.NNReal.le
      (Probability.Real.NNReal.div (weight.eval (Renaming.eval base place input)) (mass.eval input))
      Probability.Real.NNReal.one) :
    (drawInterpretation weight place mass).kernel input (Set.singleton true) =
      ENNReal.finite (Probability.Real.NNReal.div (weight.eval (Renaming.eval base place input))
        (mass.eval input)) := by
  let ratio :=
    Probability.Real.NNReal.div (weight.eval (Renaming.eval base place input)) (mass.eval input)
  have mapped := Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret
    (.real .unitInterval) (drawReturn_pure weight place mass) (drawInterpretation weight place mass)
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (drawReturn_pure weight place mass)) input
    (MeasurableMap.comp (drawReturn_measurable weight place mass)
      (Space.pair_measurable (MeasurableMap.identity (FirstOrder.real .unitInterval).space)
        (MeasurableMap.constant (FirstOrder.real .unitInterval).space environment.space input)))
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply] at mapped
  refine (congrArg (fun measure => measure (Set.singleton true)) mapped).trans ?_
  refine (Measure.map_apply _ _ _ (Space.discrete_measurable _)).trans ?_
  have same : Set.preimage
        (fun sampled : UnitInterval =>
          Phrase.eval base _ (drawReturn_pure weight place mass) (sampled, input))
        (Set.singleton true) =
      fun sampled : UnitInterval =>
        Probability.Real.Construction.Dedekind.lt sampled.val
          (Probability.Real.NNReal.toReal ratio) := by
    apply Set.ext
    intro sampled
    simp only [phrase_eval, Var.get]
    have massPure :=
      (mass.value.admitted_rename (Renaming.weaken (.real .unitInterval))).trans mass.evidence.pure
    change base.lt sampled.val
      ((Code.weightQuotient weight.value (Renaming.skip (.real .unitInterval) place)
        (mass.value.rename (Renaming.weaken (.real .unitInterval)))).eval base
        (Code.weightQuotient_pure weight.evidence.pure massPure) (sampled, input)).val = true ↔ _
    rw [Code.weightQuotient_eval _ _ _ _ weight.evidence.pure massPure, Renaming.eval_skip,
      weaken_eval]
    have quotient : Probability.Real.NNReal.ofReal (Probability.Real.Construction.Dedekind.div
          (Probability.Real.NNReal.toReal
            (weight.value.eval base weight.evidence.pure (Renaming.eval base place input)))
          (Probability.Real.NNReal.toReal (mass.eval input))) = ratio :=
      Probability.Real.NNReal.ofReal_toReal ratio
    change base.lt sampled.val (Probability.Real.NNReal.toReal (Probability.Real.NNReal.ofReal
      (Probability.Real.Construction.Dedekind.div
        (Probability.Real.NNReal.toReal
          (weight.value.eval base weight.evidence.pure (Renaming.eval base place input)))
        (Probability.Real.NNReal.toReal (mass.eval input))))) = true ↔ _
    rw [quotient]
    simp [base, boolIndicator]
  refine (congrArg (fun set => uniform01 set) same).trans ?_
  exact (uniform01_real_initial _ atMostOne).trans (ENNReal.ofReal_toReal_finite ratio)

end RePPL.Inference.Exact.Blocks.BooleanDraw
