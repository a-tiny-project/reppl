import RePPL.Distributions.Beta.Density
import RePPL.Distributions.Gamma.Realizer
import RePPL.Functions.Gamma
import Trust.Claim

/-! # The Beta density as Church code

A model scores an observation `x` in `(0, 1)` under Beta(`a`, `b`) with its log
density `(a-1) log x + (b-1) log (1-x) - log B(a, b)`. The library's
`logBetaOf` reads `log B(a, b)` through the `lgamma` row, and its equation is
Problib's `logBeta`.
The sampler returns `ℝ>0`, so the code first reads the gap `1 - x` as a
positive with `toPositive?`. Its positive branch binds the gap, which the log
density reads, and its other branch is the zero density at `x ≥ 1`. The value is
Problib's Beta density at every positive point (`density_eval`).

At a call `beta first second` the code realizes `betaCallDensity`, the density
`betaCallCertificate` names, and registers under `@[church]` keyed by that
density (`betaCallRealizer`). The log density has no registry kind, so it stays
a tagged claim (`betaLogDensity_realizes`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Beta

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag RePPL.Ag.Continuous
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- Inside the unit interval the Beta density is the exponential of its log
density. -/
theorem density_of_inside {first second value : Carrier} (firstPositive : lt zero first)
    (secondPositive : lt zero second) (positive : lt zero value) (gap : lt zero (sub one value)) :
    Analysis.Beta.density first second value =
      ENNReal.ofReal (Analysis.exp (sub
        (add (mul (sub first one) (Analysis.Logarithm.logIntegral value))
          (mul (sub second one) (Analysis.Logarithm.logIntegral (sub one value))))
        (Analysis.logBeta first second))) := by
  unfold Analysis.Beta.density Analysis.Beta.weight
  rw [Analysis.shapePower_of_positive _ positive, Analysis.shapePower_of_positive _ gap,
    Analysis.rpow_of_positive positive, Analysis.rpow_of_positive gap,
    ← Analysis.exp_logBeta firstPositive secondPositive, ← Analysis.exp_neg,
    ← ofReal_mul (Analysis.exp_positive _).1 (Analysis.exp_positive _).1,
    ← ofReal_mul (Analysis.exp_positive _).1 (mul_nonnegative (Analysis.exp_positive _).1
      (Analysis.exp_positive _).1),
    ← Analysis.exp_add, ← Analysis.exp_add]
  congr 2
  real_grind

/-- At or above one the Beta density is zero. -/
theorem density_of_outside (first second : Carrier) {value : Carrier}
    (gap : ¬lt zero (sub one value)) :
    Analysis.Beta.density first second value = ENNReal.zero := by
  unfold Analysis.Beta.density Analysis.Beta.weight
  rw [Analysis.shapePower_of_nonpositive _ (not_lt_iff_le.mp gap), ENNReal.mul_zero,
    ENNReal.mul_zero]

section Code

variable {context : Ctx}

/-- The log density at shapes `a` and `b`, read at a point and its positive gap
`1 - x`, the gap at the head: `(a-1) log x + (b-1) log (1-x) - logBeta a b`. -/
@[trust_claim] def logDensityValue (first second : context ⊢ ℝ>0) :
    Val (.positive :: .positive :: context) .real :=
  let a := (first.weaken .positive).weaken .positive
  let b := (second.weaken .positive).weaken .positive
  .realSub
    (.realAdd
      (.realMul (.realSub (.positiveToReal a) (.real 1)) (.logPositive (.var (.tail .head))))
      (.realMul (.realSub (.positiveToReal b) (.real 1)) (.logPositive (.var .head))))
    (RePPL.Functions.logBetaOf a b)

/-- The density at shapes `a` and `b`, read at the point at the head: the
exponential of the log density where the gap `1 - x` is positive, and zero
elsewhere. -/
@[trust_claim] def densityValue (first second : context ⊢ ℝ>0) : (context, ℝ>0) ⊢ ℝ≥0 :=
  .sumCases (.toPositive (.realSub (.real 1) (.positiveToReal (.var .head))))
    (.nnrat 0)
    (.positiveToNNReal (.expPositive (logDensityValue first second)))

end Code

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- A shape read beneath the point and the gap. -/
abbrev Weakened (shape : ChurchValue environment .positive) :
    ChurchValue (FirstOrderContext.cons .positive (FirstOrderContext.cons .positive environment))
      .positive :=
  (shape.weaken .positive).weaken .positive

theorem shape_eval (shape : ChurchValue environment .positive) (gap point : base.positive)
    (input : Env base context) :
    (Weakened shape).eval (gap, point, input) = shape.eval input := by
  rw [ChurchValue.weaken_eval, ChurchValue.weaken_eval]

/-- The log density's code is measurable where its shapes are. -/
theorem logDensityValue_measurable (first second : ChurchValue environment .positive) :
    ∃ pure, ValueMeasurable (FirstOrderContext.cons .positive
      (FirstOrderContext.cons .positive environment)) .real
      (logDensityValue first.value second.value) pure :=
  have a : ValueMeasurable (FirstOrderContext.cons .positive (FirstOrderContext.cons .positive environment))
      .positive ((first.value.weaken .positive).weaken .positive) (Weakened first).evidence.pure :=
    (Weakened first).evidence.measurable
  have b : ValueMeasurable (FirstOrderContext.cons .positive (FirstOrderContext.cons .positive environment))
      .positive ((second.value.weaken .positive).weaken .positive) (Weakened second).evidence.pure :=
    (Weakened second).evidence.measurable
  ⟨_, ValueMeasurable.realSub
    (ValueMeasurable.realAdd
      (ValueMeasurable.realMul
        (ValueMeasurable.realSub (ValueMeasurable.positiveToReal a) (ValueMeasurable.real _ _))
        (ValueMeasurable.logPositive (ValueMeasurable.var _ (.tail .head))))
      (ValueMeasurable.realMul
        (ValueMeasurable.realSub (ValueMeasurable.positiveToReal b) (ValueMeasurable.real _ _))
        (ValueMeasurable.logPositive (ValueMeasurable.var _ .head))))
    (ValueMeasurable.realSub
      (ValueMeasurable.realAdd (ValueMeasurable.lgamma a) (ValueMeasurable.lgamma b))
      (ValueMeasurable.lgamma (ValueMeasurable.positiveAdd a b)))⟩

/-- The density at delivered shapes, as a delivered value over the point. -/
@[trust_claim] def density (first second : ChurchValue environment .positive) :
    ChurchValue (FirstOrderContext.cons .positive environment) .nnreal where
  value := densityValue first.value second.value
  evidence :=
    ⟨_, ValueMeasurable.sumCases .unit .positive
      (ValueMeasurable.toPositive (ValueMeasurable.realSub (ValueMeasurable.real _ _)
        (ValueMeasurable.positiveToReal (ValueMeasurable.var _ .head))))
      (ValueMeasurable.nnrat _ _)
      (ValueMeasurable.positiveToNNReal (ValueMeasurable.expPositive
        (logDensityValue_measurable first second).choose_spec))⟩

/-- The log density's code at a point and its positive gap. -/
theorem logDensityValue_eval (first second : ChurchValue environment .positive)
    (pure : Pure (logDensityValue first.value second.value)) (gap point : base.positive)
    (input : Env base context) :
    (logDensityValue first.value second.value).eval base pure (gap, point, input) =
      sub (add (mul (sub (first.eval input).val one) (Analysis.Logarithm.logIntegral point.val))
          (mul (sub (second.eval input).val one) (Analysis.Logarithm.logIntegral gap.val)))
        (Analysis.logBeta (first.eval input).val (second.eval input).val) := by
  have firstRead : ∀ pure, Phrase.eval base
      (Phrase.weaken Ty.positive (Phrase.weaken Ty.positive first.value)) pure (gap, point, input) =
        first.eval input := fun _ => shape_eval first gap point input
  have secondRead : ∀ pure, Phrase.eval base
      (Phrase.weaken Ty.positive (Phrase.weaken Ty.positive second.value)) pure (gap, point, input) =
        second.eval input := fun _ => shape_eval second gap point input
  have betaRead : ∀ pure, (RePPL.Functions.logBetaOf
      (Phrase.weaken Ty.positive (Phrase.weaken Ty.positive first.value))
      (Phrase.weaken Ty.positive (Phrase.weaken Ty.positive second.value))).eval base pure
        (gap, point, input) =
      Analysis.logBeta (first.eval input).val (second.eval input).val := fun pure => by
    rw [RePPL.Functions.logBetaOf_eval _ _ pure (Weakened first).evidence.pure
      (Weakened second).evidence.pure, firstRead, secondRead]
  simp only [logDensityValue, Phrase.eval, firstRead, secondRead, betaRead, Gamma.realLiteral_one]
  rfl

/-- The density's code is Problib's Beta density at every positive point. -/
theorem density_eval (first second : ChurchValue environment .positive) (point : base.positive)
    (input : Env base context) :
    ENNReal.finite ((density first second).eval (point, input)) =
      Analysis.Beta.density (first.eval input).val (second.eval input).val point.val := by
  show ENNReal.finite (Phrase.eval base (densityValue first.value second.value) _ (point, input)) = _
  simp only [densityValue, Phrase.eval]
  split
  next value read =>
    change base.toPositive (sub (base.realLiteral 1) point.val) = _ at read
    rw [Gamma.realLiteral_one] at read
    by_cases gap : lt zero (sub one point.val)
    · have known : base.toPositive (sub one point.val) = .inr ⟨_, gap⟩ :=
        toPositive_of_positive gap
      rw [known] at read
      cases read
    · rw [density_of_outside _ _ gap]
      exact congrArg ENNReal.finite NNReal.ofRat_zero
  next gap read =>
    change base.toPositive (sub (base.realLiteral 1) point.val) = _ at read
    rw [Gamma.realLiteral_one] at read
    by_cases inside : lt zero (sub one point.val)
    · have known : base.toPositive (sub one point.val) = .inr ⟨_, inside⟩ :=
        toPositive_of_positive inside
      rw [known] at read
      cases read
      rw [density_of_inside (first.eval input).property (second.eval input).property point.property
        inside, logDensityValue_eval]
      exact Gamma.finite_expWeight _
    · have known : base.toPositive (sub one point.val) = .inl () :=
        toPositive_of_not_positive inside
      rw [known] at read
      cases read

/-- A call's density as Church code: `densityValue` at the call's shapes. -/
@[church, macro_inline, trust_claim]
def betaCallRealizer {first second : context ⊢ ℝ>0}
    {firstEvidence : ValueEvidence environment .positive first}
    {secondEvidence : ValueEvidence environment .positive second} {encode : α → Env base context} :
    Realizer (churchDensityCode environment .positive encode)
      (betaCallDensity first second firstEvidence secondEvidence encode) :=
  densityCodeRealizer (density ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩).toCode
    (fun pair => (density ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩).eval
      (densityEncode encode pair))
    ((density ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter point =>
      density_eval ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩ point (encode parameter))

end Call

/-! ### The log density -/

/-- The log density as Church code over a point and two shapes, the order a
call `beta first second` binds them in. It is zero off `(0, 1)`. -/
@[trust_claim] def betaLogDensity : Val [.positive, .positive, .positive] .real :=
  .sumCases (.toPositive (.realSub (.real 1) (.positiveToReal (.var .head))))
    (.real 0)
    (logDensityValue (.var (.tail .head)) (.var .head))

/-- Inside `(0, 1)` the code is the logarithm of the Beta density. -/
@[trust_claim] theorem betaLogDensity_realizes (pure : Pure betaLogDensity)
    (point second first : base.positive) (inside : lt zero (sub one point.val)) :
    betaLogDensity.eval base pure (point, second, first, ()) =
      Analysis.Logarithm.logIntegral
        (ENNReal.toReal (Analysis.Beta.density first.val second.val point.val)) := by
  rw [density_of_inside first.property second.property point.property inside,
    ENNReal.toReal_ofReal (Analysis.exp_positive _).1, Analysis.log_exp]
  have known : base.toPositive (sub one point.val) = .inr ⟨_, inside⟩ :=
    toPositive_of_positive inside
  simp only [betaLogDensity, Phrase.eval]
  split
  next value read =>
    change base.toPositive (sub (base.realLiteral 1) point.val) = _ at read
    rw [Gamma.realLiteral_one, known] at read
    cases read
  next gap read =>
    change base.toPositive (sub (base.realLiteral 1) point.val) = _ at read
    rw [Gamma.realLiteral_one, known] at read
    cases read
    exact logDensityValue_eval (environment := betaEnvironment)
      ⟨.var (.tail .head), ⟨rfl, ValueMeasurable.var _ _⟩⟩ ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩
      _ _ point (second, first, ())

end RePPL.Distributions.Beta
