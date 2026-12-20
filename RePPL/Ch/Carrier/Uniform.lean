module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Base
public import Probability.Measure.Uniform
public import Probability.Discrete.Finite.Interpretation
public import RePPL.Ch.Carrier.Threshold
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Uniform

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Discrete
open Probability.Real.Construction

structure UniformModel (base : Syntax.Core.Base) where
  intervalSpace : Space (base.Refined .unitInterval)
  uniform : Measure intervalSpace
  probability : Measure.IsProbability uniform
  threshold_measurable : ∀ literal : Syntax.Type.Domain.RatIn .unitInterval,
    MeasurableMap intervalSpace (Space.discrete Bool)
      (fun value => base.lt value.val (base.rat literal.val))
  threshold_law : ∀ literal : Syntax.Type.Domain.RatIn .unitInterval,
    uniform.map (fun value => base.lt value.val (base.rat literal.val))
      (threshold_measurable literal) = (Threshold.thresholdMeasure literal).toMeasure (Space.discrete Bool)

noncomputable def intervalLiteral (literal : Syntax.Type.Domain.RatIn .unitInterval) :
    UnitInterval :=
  ⟨Base.base.rat literal.val, Syntax.Type.Domain.holdsRat_sound literal.property⟩

@[trust_claim] theorem sqrt_ofReal_positive (value : Carrier)
    (positive : Dedekind.lt Dedekind.zero value) :
    Dedekind.lt Dedekind.zero (Probability.Analysis.sqrt (NNReal.ofReal value)).val :=
  Syntax.Type.Domain.sqrtRow_sound (d := .positive) (r := .positive) rfl positive

@[trust_claim] theorem ne_zero_of_positive {value : Carrier}
    (positive : Dedekind.lt Dedekind.zero value) : value ≠ Dedekind.zero :=
  fun equal => positive.2 (by rw [equal]; exact Dedekind.le_refl _)

@[trust_claim] theorem toPositive_of_positive {value : Carrier}
    (positive : Dedekind.lt Dedekind.zero value) :
    Base.base.classify .positive value = .inr ⟨value, positive⟩ :=
  Base.classify_of_holds positive

@[trust_claim] theorem toPositive_of_not_positive {value : Carrier}
    (notPositive : ¬Dedekind.lt Dedekind.zero value) :
    Base.base.classify .positive value = .inl () :=
  Base.classify_of_not_holds notPositive

@[trust_claim] theorem ofReal_div {numerator denominator : Carrier}
    (positive : Dedekind.lt Dedekind.zero denominator) :
    ENNReal.ofReal (Dedekind.div numerator denominator) =
      ENNReal.mul (ENNReal.ofReal (Dedekind.inverse denominator)) (ENNReal.ofReal numerator) := by
  have inverseNonnegative := Dedekind.inverse_nonnegative positive.left
  by_cases nonnegative : Dedekind.le Dedekind.zero numerator
  · rw [ENNReal.ofReal_of_nonnegative (Dedekind.div_nonnegative nonnegative positive.left),
      ENNReal.ofReal_of_nonnegative inverseNonnegative, ENNReal.ofReal_of_nonnegative nonnegative]
    apply congrArg ENNReal.finite
    apply Subtype.ext
    exact Dedekind.mul_comm _ _
  · have nonzero : denominator ≠ Dedekind.zero := fun zero =>
      positive.right (zero ▸ Dedekind.le_refl _)
    have quotient : ¬Dedekind.le Dedekind.zero (Dedekind.div numerator denominator) := fun quotientNonnegative =>
      nonnegative (Dedekind.div_mul_cancel numerator nonzero ▸
        Dedekind.mul_nonnegative quotientNonnegative positive.left)
    rw [ENNReal.ofReal_of_not_nonnegative quotient, ENNReal.ofReal_of_not_nonnegative nonnegative,
      ENNReal.mul_zero]

@[trust_claim] theorem realLt_ofRat (left right : Rat) :
    Base.base.lt (Base.base.rat left) (Base.base.rat right) = decide (left < right) := by
  by_cases less : left < right
  · rw [decide_eq_true less]
    exact @decide_eq_true _ (Classical.propDecidable _)
      ((Dedekind.ofRat_lt_iff left right).mpr less)
  · rw [decide_eq_false less]
    exact @decide_eq_false _ (Classical.propDecidable _)
      (mt (Dedekind.ofRat_lt_iff left right).mp less)

@[trust_claim] theorem toNNReal_nnrealToReal (value : Base.base.Refined .nonneg) :
    (⟨Base.base.clamp value.val, Base.base.clamp_mem value.val⟩ : Base.base.Refined .nonneg) =
      value :=
  NNReal.ofReal_toReal value

@[trust_claim] theorem toNNReal_nnrealToReal_eval {context : Syntax.Core.Ctx}
    (weight : Syntax.Core.Val context (.real .nonneg))
    (pure : Syntax.Core.Pure (Syntax.Core.Val.clamp (Syntax.Core.Val.widen (e := .all) rfl weight)))
    (environment : Syntax.Core.Env Base.base context) :
    (Syntax.Core.Val.clamp (Syntax.Core.Val.widen (e := .all) rfl weight)).eval Base.base pure
        environment =
      weight.eval Base.base
        (by simpa only [Syntax.Core.Pure, Syntax.Core.Phrase.admitted] using pure) environment := by
  simp only [phrase_eval]
  exact toNNReal_nnrealToReal (weight.eval Base.base _ environment)

@[trust_claim] theorem threshold_measurable (literal : Syntax.Type.Domain.RatIn .unitInterval) :
    MeasurableMap unitBorel (Space.discrete Bool)
      (fun value => Base.base.lt value.val (Base.base.rat literal.val)) :=
  unitThreshold_measurable (intervalLiteral literal)

@[trust_claim] theorem uniform_threshold (literal : Syntax.Type.Domain.RatIn .unitInterval) :
    uniform01.map (fun value => Base.base.lt value.val (Base.base.rat literal.val))
        (threshold_measurable literal) =
      (Threshold.thresholdMeasure literal).toMeasure (Space.discrete Bool) := by
  apply Measure.IsProbability.bool_ext
    (uniform01_isProbability.map _ (threshold_measurable literal))
    ((Threshold.thresholdMeasure literal).toMeasure_isProbability _
      (Threshold.thresholdMeasure_total literal))
  change (uniform01.map (unitThreshold (intervalLiteral literal)) _ ) (Set.singleton true) = _
  rw [uniform01_threshold_true, FiniteMeasure.toMeasure_apply _ _ (Space.discrete_measurable _)]
  have integral : (Threshold.thresholdMeasure literal).integral (fun value =>
        if @decide ((Set.singleton true) value) (Classical.propDecidable _) then 1 else 0) =
      Threshold.thresholdValue literal := by
    change Threshold.thresholdComplement literal *
      (if @decide (false = true) (Classical.propDecidable _) then 1 else 0) +
      (Threshold.thresholdValue literal * (if @decide (true = true) (Classical.propDecidable _) then 1 else 0) + 0) =
        Threshold.thresholdValue literal
    simp
  rw [integral]
  exact ENNReal.ofReal_toReal (NNRat.toENNReal_finite (Threshold.thresholdValue literal))

@[trust_claim] noncomputable def uniformModel : UniformModel Base.base where
  intervalSpace := unitBorel
  uniform := uniform01
  probability := uniform01_isProbability
  threshold_measurable := threshold_measurable
  threshold_law := uniform_threshold

end RePPL.Ch.Carrier.Uniform
