module
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind

public import RePPL.Inference.Density.Distributions.Beta
public import RePPL.Inference.Density.Distributions.GammaRealizer
public import RePPL.Distributions.Functions.Gamma
public import RePPL.Distributions.Functions.LogComplement
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The Beta density as Church code

A model scores an observation `x` in `(0, 1)` under Beta(`a`, `b`) with its log
density `(a-1) log x + (b-1) log (1-x) - log B(a, b)`. The library's
`logBetaOf` reads `log B(a, b)` through the `lgamma` row, and its equation is
Probability's `logBeta`.
The Gamma ratio returns `ℝ>0`, so the code classifies `-x` above `-1` and
reads the complement term through `log1p(-x)`. The other branch is the zero
density at `x ≥ 1`. The value is
Probability's Beta density at every positive point (`density_eval`).

At a call `gammaRatio first second` the code realizes `gammaRatioCallDensity`,
the density `gammaRatioCallCertificate` names, and registers under `@[church]`
keyed by that density (`gammaRatioCallRealizer`). A call `beta first second`
reads its point on the unit interval: the code classifies the point as positive
and reads the same density there, and zero at the point zero, where the Beta
density is zero (`unitDensity_eval`, `betaCallRealizer`). The log density has no registry
kind, so it stays a tagged claim (`betaLogDensity_realizes`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.BetaRealizer

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Request RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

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
    ← ofReal_mul (Analysis.exp_positive _).1
      (mul_nonnegative (Analysis.exp_positive _).1 (Analysis.exp_positive _).1),
    ← Analysis.exp_add, ← Analysis.exp_add]
  congr 2
  real_grind

/-- At or above one the Beta density is zero. -/
theorem density_of_outside (first second : Carrier) {value : Carrier}
    (gap : ¬lt zero (sub one value)) : Analysis.Beta.density first second value = ENNReal.zero := by
  unfold Analysis.Beta.density Analysis.Beta.weight
  rw [Analysis.shapePower_of_nonpositive _ (not_lt_iff_le.mp gap), ENNReal.mul_zero,
    ENNReal.mul_zero]

/-- At or below zero the Beta density is zero. -/
theorem density_of_nonpositive (first second : Carrier) {value : Carrier}
    (nonpositive : le value zero) : Analysis.Beta.density first second value = ENNReal.zero := by
  unfold Analysis.Beta.density Analysis.Beta.weight
  rw [Analysis.shapePower_of_nonpositive _ nonpositive, ENNReal.zero_mul, ENNReal.mul_zero]

section Code

variable {context : Ctx}

/-- At independent inputs `x>0` and `t>-1`, the value is
`(a-1) log x + (b-1) log(1+t) - logBeta a b`. The actual density passes
`t=-x`; the helper and its law impose no relation between these inputs. -/
@[trust_claim] def logDensityValue (first second : context ⊢ ℝ>0) :
    Val (.real .aboveMinusOne :: .real .positive :: context) (.real .all) :=
  let a := (first.weaken (.real .positive)).weaken (.real .aboveMinusOne)
  let b := (second.weaken (.real .positive)).weaken (.real .aboveMinusOne)
  ch% point, gap ⊢
    ((toReal a - 1) * log point + (toReal b - 1) * log1p gap) -
      RePPL.Distributions.Functions.Gamma.logBetaOf a b

/-- The density at shapes `a` and `b`, read at the point at the head: the
exponential of the log density where the gap `1 - x` is positive, and zero
elsewhere. -/
@[trust_claim] def densityValue (first second : context ⊢ ℝ>0) : (context, ℝ>0) ⊢ ℝ≥0 :=
  ch% point ⊢ match toAboveMinusOne? (-toReal point) with
    | inl rejected => 0
    | inr gap => toNNReal (exp (logDensityValue first second) : ℝ>0)

/-- The density at a point of the unit interval: `densityValue` where the point
is positive, and zero at zero. -/
def unitDensityValue (first second : context ⊢ ℝ>0) : (context, 𝕀) ⊢ ℝ≥0 :=
  let inner : Val (.real .positive :: .real .unitInterval :: context) (.real .nonneg) :=
    densityValue (first.weaken (.real .unitInterval)) (second.weaken (.real .unitInterval))
  ch% point ⊢ match toPositive? (toReal point) with
    | inl rejected => 0
    | inr positive => inner

end Code

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- A shape read beneath the point and the gap. -/
abbrev Weakened (shape : ChurchValue environment (.real .positive)) :
    ChurchValue
      (FirstOrderContext.cons (.real .aboveMinusOne)
        (FirstOrderContext.cons (.real .positive) environment))
      (.real .positive) :=
  (shape.weaken (.real .positive)).weaken (.real .aboveMinusOne)

theorem shape_eval (shape : ChurchValue environment (.real .positive))
    (gap : base.Refined .aboveMinusOne) (point : base.Refined .positive)
    (input : Env base context) : (Weakened shape).eval (gap, point, input) = shape.eval input := by
  rw [ChurchValue.weaken_eval, ChurchValue.weaken_eval]

/-- The log density's code is measurable where its shapes are. -/
theorem logDensityValue_measurable (first second : ChurchValue environment (.real .positive)) :
    ∃ pure,
      ValueMeasurable
        (FirstOrderContext.cons (.real .aboveMinusOne)
          (FirstOrderContext.cons (.real .positive) environment))
        (.real .all) (logDensityValue first.value second.value) pure :=
  have a : ValueMeasurable
      (FirstOrderContext.cons (.real .aboveMinusOne)
        (FirstOrderContext.cons (.real .positive) environment))
      (.real .positive) ((first.value.weaken (.real .positive)).weaken (.real .aboveMinusOne))
      (Weakened first).evidence.pure := (Weakened first).evidence.measurable
  have b : ValueMeasurable
      (FirstOrderContext.cons (.real .aboveMinusOne)
        (FirstOrderContext.cons (.real .positive) environment))
      (.real .positive) ((second.value.weaken (.real .positive)).weaken (.real .aboveMinusOne))
      (Weakened second).evidence.pure := (Weakened second).evidence.measurable
  ⟨_,
    ValueMeasurable.binary .sub
      (ValueMeasurable.binary (.add rfl)
        (ValueMeasurable.binary (.mul rfl)
          (ValueMeasurable.binary .sub (ValueMeasurable.unary (.widen (e := .all) rfl) a)
            (ValueMeasurable.literal _ (.real .all) ⟨1, rfl⟩))
          (ValueMeasurable.unary .log (ValueMeasurable.var _ (.tail .head))))
        (ValueMeasurable.binary (.mul rfl)
          (ValueMeasurable.binary .sub (ValueMeasurable.unary (.widen (e := .all) rfl) b)
            (ValueMeasurable.literal _ (.real .all) ⟨1, rfl⟩))
          (ValueMeasurable.unary .log1p (ValueMeasurable.var _ .head))))
      (ValueMeasurable.binary .sub
        (ValueMeasurable.binary (.add rfl) (ValueMeasurable.unary .lgamma a)
          (ValueMeasurable.unary .lgamma b))
        (ValueMeasurable.unary .lgamma (ValueMeasurable.binary (.add rfl) a b)))⟩

/-- The density at delivered shapes, as a delivered value over the point. -/
@[trust_claim] def density (first second : ChurchValue environment (.real .positive)) :
    ChurchValue (FirstOrderContext.cons (.real .positive) environment) (.real .nonneg) where
  value := densityValue first.value second.value
  evidence :=
    ⟨_,
      ValueMeasurable.sumCases .unit (.real .aboveMinusOne)
        (ValueMeasurable.unary (.classify .aboveMinusOne)
          (ValueMeasurable.unary .neg
            (ValueMeasurable.unary (.widen (e := .all) rfl) (ValueMeasurable.var _ .head))))
        (ValueMeasurable.literal _ (.real .nonneg) ⟨0, rfl⟩)
        (ValueMeasurable.unary (.widen rfl)
          (ValueMeasurable.unary .exp (logDensityValue_measurable first second).choose_spec))⟩

/-- The log density at every independent positive point and above-minus-one coordinate. -/
theorem logDensityValue_eval (first second : ChurchValue environment (.real .positive))
    (pure : Pure (logDensityValue first.value second.value)) (gap : base.Refined .aboveMinusOne)
    (point : base.Refined .positive) (input : Env base context) :
    ((logDensityValue first.value second.value).eval base pure (gap, point, input)).val =
      sub
        (add (mul (sub (first.eval input).val one) (Analysis.Logarithm.logIntegral point.val))
          (mul (sub (second.eval input).val one)
            (Analysis.Logarithm.logIntegral (add one gap.val))))
        (Analysis.logBeta (first.eval input).val (second.eval input).val) := by
  have firstRead : ∀ pure,
      Phrase.eval base
          (Phrase.weaken (Ty.real .aboveMinusOne) (Phrase.weaken (Ty.real .positive) first.value))
          pure (gap, point, input) = first.eval input := fun _ => shape_eval first gap point input
  have secondRead : ∀ pure,
      Phrase.eval base
          (Phrase.weaken (Ty.real .aboveMinusOne) (Phrase.weaken (Ty.real .positive) second.value))
          pure (gap, point, input) = second.eval input := fun _ => shape_eval second gap point input
  have betaRead : ∀ pure,
      ((RePPL.Distributions.Functions.Gamma.logBetaOf
            (Phrase.weaken (Ty.real .aboveMinusOne) (Phrase.weaken (Ty.real .positive) first.value))
            (Phrase.weaken (Ty.real .aboveMinusOne)
              (Phrase.weaken (Ty.real .positive) second.value))).eval
          base pure (gap, point, input)).val =
        Analysis.logBeta (first.eval input).val (second.eval input).val := fun pure => by
    rw [RePPL.Distributions.Functions.Gamma.logBetaOf_eval _ _ pure (Weakened first).evidence.pure
        (Weakened second).evidence.pure,
      firstRead, secondRead]
  simp only [logDensityValue, phrase_eval, firstRead, secondRead, betaRead, LiteralForm.denote,
    RePPL.Inference.Density.Distributions.GammaRealizer.realLiteral_one]
  change sub (add _ (mul _ (Analysis.Logarithm.logIntegral (add (selection.ofRat 1) gap.val)))) _ = _
  rw [ofRat_one]
  rfl

/-- Specializing the new coordinate to `q-1` recovers the former law for
EVERY independent positive gap `q` and point `x`. This is exact-real algebra. -/
@[trust_claim] theorem logDensityValue_positiveGap_eval
    (first second : ChurchValue environment (.real .positive))
    (pure : Pure (logDensityValue first.value second.value)) (gap point : base.Refined .positive)
    (input : Env base context) :
    ((logDensityValue first.value second.value).eval base pure
        (⟨sub gap.val one, RePPL.Distributions.Functions.LogComplement.aboveMinusOne_gap gap.val gap.property⟩,
          point, input)).val =
      sub
        (add (mul (sub (first.eval input).val one) (Analysis.Logarithm.logIntegral point.val))
          (mul (sub (second.eval input).val one) (Analysis.Logarithm.logIntegral gap.val)))
        (Analysis.logBeta (first.eval input).val (second.eval input).val) := by
  rw [logDensityValue_eval, add_sub_cancel]

/-- The density's code is Probability's Beta density at every positive point. -/
theorem density_eval (first second : ChurchValue environment (.real .positive))
    (point : base.Refined .positive) (input : Env base context) :
    ENNReal.finite ((density first second).eval (point, input)) =
      Analysis.Beta.density (first.eval input).val (second.eval input).val point.val := by
  show ENNReal.finite (Phrase.eval base (densityValue first.value second.value) _ (point, input)) =
    _
  simp only [densityValue, phrase_eval]
  by_cases inside : lt zero (sub one point.val)
  · have chosen : base.classify .aboveMinusOne (base.neg point.val) =
        .inr ⟨neg point.val,
          (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside⟩ :=
      classify_of_holds _
    simp only [UnaryOp.eval, Var.get, chosen]
    change ENNReal.finite (UnaryOp.eval base (.widen (d := .positive) (e := .nonneg) rfl)
      (UnaryOp.eval base .exp ⟨((logDensityValue first.value second.value).eval base _
        (⟨neg point.val, (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside⟩,
          point, input)).val, True.intro⟩)) = _
    rw [logDensityValue_eval, ← sub_eq_add_neg,
      density_of_inside (first.eval input).property (second.eval input).property point.property
        inside]
    exact RePPL.Inference.Density.Distributions.GammaRealizer.finite_expWeight _
  · have chosen : base.classify .aboveMinusOne (base.neg point.val) = .inl () :=
      classify_of_not_holds (fun holds =>
        inside ((RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mp holds))
    simp only [UnaryOp.eval, Var.get, chosen, LiteralForm.denote]
    rw [density_of_outside _ _ inside]
    exact congrArg ENNReal.finite NNReal.ofRat_zero

/-- The density on the unit interval at delivered shapes, as a delivered value
over the point. -/
def unitDensity (first second : ChurchValue environment (.real .positive)) :
    ChurchValue (FirstOrderContext.cons (.real .unitInterval) environment) (.real .nonneg) where
  value := unitDensityValue first.value second.value
  evidence :=
    ⟨_,
      ValueMeasurable.sumCases .unit (.real .positive)
        (ValueMeasurable.unary (.classify .positive)
          (ValueMeasurable.unary (.widen (e := .all) rfl) (ValueMeasurable.var _ .head)))
        (ValueMeasurable.literal _ (.real .nonneg) ⟨0, rfl⟩)
        (density (first.weaken (.real .unitInterval))
          (second.weaken (.real .unitInterval))).evidence.measurable⟩

/-- The code is Probability's Beta density at every point of the unit interval. -/
theorem unitDensity_eval (first second : ChurchValue environment (.real .positive))
    (point : base.Refined .unitInterval) (input : Env base context) :
    ENNReal.finite ((unitDensity first second).eval (point, input)) =
      Analysis.Beta.density (first.eval input).val (second.eval input).val point.val := by
  show ENNReal.finite (Phrase.eval base (unitDensityValue first.value second.value) _
    (point, input)) = _
  simp only [unitDensityValue, phrase_eval]
  by_cases positive : lt zero point.val
  · have chosen : base.classify .positive point.val = .inr ⟨point.val, positive⟩ :=
      classify_of_holds positive
    simp only [UnaryOp.eval, Var.get, chosen]
    have read := density_eval (first.weaken (.real .unitInterval))
      (second.weaken (.real .unitInterval)) ⟨point.val, positive⟩ (point, input)
    rw [ChurchValue.weaken_eval, ChurchValue.weaken_eval] at read
    exact read
  · have chosen : base.classify .positive point.val = .inl () := classify_of_not_holds positive
    simp only [UnaryOp.eval, Var.get, chosen, LiteralForm.denote]
    rw [density_of_nonpositive _ _ (not_lt_iff_le.mp positive)]
    exact congrArg ENNReal.finite NNReal.ofRat_zero

/-- A call's density as Church code: `densityValue` at the call's shapes. -/
@[church, macro_inline, trust_claim]
def gammaRatioCallRealizer {first second : context ⊢ ℝ>0}
    {firstEvidence : ValueEvidence environment (.real .positive) first}
    {secondEvidence : ValueEvidence environment (.real .positive) second}
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment (.real .positive) encode)
      (RePPL.Inference.Density.Distributions.Beta.gammaRatioCallDensity first second firstEvidence secondEvidence encode) :=
  densityCodeRealizer (density ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩).toCode
    (fun pair =>
      (density ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩).eval (densityEncode encode pair))
    ((density ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter point =>
      density_eval ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩ point (encode parameter))

/-- A `beta` call's density as Church code: `unitDensityValue` at the
call's shapes. -/
@[church, macro_inline]
def betaCallRealizer {first second : context ⊢ ℝ>0}
    {firstEvidence : ValueEvidence environment (.real .positive) first}
    {secondEvidence : ValueEvidence environment (.real .positive) second}
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment (.real .unitInterval) encode)
      (RePPL.Inference.Density.Distributions.Beta.betaCallDensity first second firstEvidence secondEvidence encode) :=
  densityCodeRealizer (unitDensity ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩).toCode
    (fun pair =>
      (unitDensity ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩).eval
        (densityEncode encode pair))
    ((unitDensity ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter point =>
      unitDensity_eval ⟨first, firstEvidence⟩ ⟨second, secondEvidence⟩ point (encode parameter))

end Call

/-! ### The log density -/

/-- The log density as Church code over a point and two shapes, the order a
call `beta first second` binds them in. It is zero off `(0, 1)`. -/
@[trust_claim] def betaLogDensity :
    Val [.real .positive, .real .positive, .real .positive] (.real .all) :=
  let logarithm : Val [.real .aboveMinusOne, .real .positive, .real .positive, .real .positive]
      (.real .all) := logDensityValue (ch% first, second ⊢ first) (ch% first, second ⊢ second)
  ch% first, second, point ⊢ match toAboveMinusOne? (-toReal point) with
    | inl rejected => 0
    | inr gap => logarithm

/-- Inside `(0, 1)` the code is the logarithm of the Beta density. -/
@[trust_claim] theorem betaLogDensity_realizes (pure : Pure betaLogDensity)
    (point second first : base.Refined .positive) (inside : lt zero (sub one point.val)) :
    (betaLogDensity.eval base pure (point, second, first, ())).val =
      Analysis.Logarithm.logIntegral
        (ENNReal.toReal (Analysis.Beta.density first.val second.val point.val)) := by
  rw [density_of_inside first.property second.property point.property inside,
    ENNReal.toReal_ofReal (Analysis.exp_positive _).1, Analysis.log_exp]
  have known : base.classify .aboveMinusOne (base.neg point.val) =
      .inr ⟨base.neg point.val,
        (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside⟩ :=
    classify_of_holds _
  simp only [betaLogDensity, phrase_eval]
  simp only [UnaryOp.eval, Var.get]
  rw [known]
  change ((logDensityValue (context := [.real .positive, .real .positive])
    (.var (.tail .head)) (.var .head)).eval base _
    (⟨base.neg point.val, (RePPL.Distributions.Functions.LogComplement.aboveMinusOne_neg_iff point.val).mpr inside⟩,
      point, second, first, ())).val = _
  rw [logDensityValue_eval (environment := RePPL.Distributions.Beta.Code.betaEnvironment)
      ⟨.var (.tail .head), ⟨rfl, ValueMeasurable.var _ _⟩⟩
      ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩]
  simp only [ChurchValue.eval, phrase_eval, Var.get] <;> rfl

end RePPL.Inference.Density.Distributions.BetaRealizer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
