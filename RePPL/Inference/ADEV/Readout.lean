module

public import Probability.Inference.Derivative.Continuous.Interchange
public import Probability.Analysis.Real.Dominated
public import Probability.Measure.Integral.Lebesgue.Transport
meta import Trust.Claim

@[expose] public section

/-! Readings of independent draws.

A generated program that delivers several entries reads their sum. When the
entries come from independent draws, the law of the pair is the first law
binding the second, and the mean of a sum of readings, one of each draw, is the
sum of their means. This file proves that estimate once, from certified means
of the two draws and the probability of both laws. The size premise of the bind
is not assumed: a certified integrand has finite size, and the triangle
inequality bounds the pair's readings by the two sizes.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Readout

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Inference.Derivative.Continuous

universe u v w

variable {First : Type u} {Second : Type v} {Pair : Type w} {firstSpace : Space First}
  {secondSpace : Space Second} {pairSpace : Space Pair}

/-- A certified integrand has finite size: its absolute value is bounded by
the sum of the two parts that certify it. -/
theorem size_finite {measure : Measure firstSpace} {integrand : First → selection.Carrier}
    {value : selection.Carrier} (integral : HasRealIntegral measure integrand value) :
    ENNReal.Finite (lintegral measure fun point => ENNReal.ofReal (abs (integrand point))) := by
  obtain ⟨parts, _⟩ := integral
  have bound : ENNReal.le (lintegral measure fun point => ENNReal.ofReal (abs (integrand point)))
      (lintegral measure fun point =>
        ENNReal.add (ENNReal.finite (parts.positive point))
          (ENNReal.finite (parts.negative point))) := by
    refine lintegral_mono measure fun point => ?_
    rw [parts.decomposition point]
    refine ENNReal.le_trans
      (ENNReal.ofReal_monotone
        (abs_sub_le_add (parts.positive point).property (parts.negative point).property))
      ?_
    rw [ENNReal.ofReal_add (left := (parts.positive point).toReal)
        (right := (parts.negative point).toReal) (parts.positive point).property
        (parts.negative point).property,
      ← ENNReal.ofReal_toReal_finite (parts.positive point),
      ← ENNReal.ofReal_toReal_finite (parts.negative point)]
    exact ENNReal.le_refl _
  rw [lintegral_add measure parts.positive_measurable parts.negative_measurable,
    parts.positive_integral, parts.negative_integral] at bound
  exact ENNReal.finite_of_le bound (ENNReal.add_finite True.intro True.intro)

/-- The size of a sum is at most the sum of the sizes. -/
theorem size_add_le (left right : selection.Carrier) :
    ENNReal.le (ENNReal.ofReal (abs (add left right)))
      (ENNReal.add (ENNReal.ofReal (abs left)) (ENNReal.ofReal (abs right))) := by
  rw [← ENNReal.ofReal_add (abs_nonnegative left) (abs_nonnegative right)]
  exact ENNReal.ofReal_monotone (abs_add_le left right)

/-- The size of a constant under a probability is the constant's size. -/
theorem lintegral_const_probability {measure : Measure firstSpace}
    (probability : Measure.IsProbability measure) (value : ENNReal) :
    lintegral measure (fun _ : First => value) = value := by
  rw [lintegral_const, probability.univ_eq_one, ENNReal.mul_one]

/-- Independent draws estimate the sum of their readings. The first law binds
a kernel that draws the second law at every point and combines the pair, and a
reading of the combination splits into a reading of each draw. Both laws are
probabilities, so each draw's mean passes through the other unchanged. -/
@[trust_claim] theorem Estimates.independent (first : Measure firstSpace)
    (second : Measure secondSpace) (kernel : Kernel firstSpace pairSpace)
    (combine : First → Second → Pair)
    (combineMeasurable : ∀ point, MeasurableMap secondSpace pairSpace (combine point))
    (fiber : ∀ point, kernel point = second.map (combine point) (combineMeasurable point))
    (firstProbability : Measure.IsProbability first)
    (secondProbability : Measure.IsProbability second) {primal tangent : Pair → selection.Carrier}
    (primalMeasurable : MeasurableMap pairSpace borel primal)
    (tangentMeasurable : MeasurableMap pairSpace borel tangent)
    {firstPrimal firstTangent : First → selection.Carrier}
    {secondPrimal secondTangent : Second → selection.Carrier}
    (primalSplit : ∀ point other,
      primal (combine point other) = add (firstPrimal point) (secondPrimal other))
    (tangentSplit : ∀ point other,
      tangent (combine point other) = add (firstTangent point) (secondTangent other))
    {firstValue firstSlope secondValue secondSlope : selection.Carrier}
    (firstEstimates : Estimates first firstPrimal firstTangent firstValue firstSlope)
    (secondEstimates : Estimates second secondPrimal secondTangent secondValue secondSlope) :
    Estimates (first.bind kernel) primal tangent (add firstValue secondValue)
      (add firstSlope secondSlope) := by
  have fibers : ∀ point,
      Estimates (kernel point) primal tangent (add (firstPrimal point) secondValue)
        (add (firstTangent point) secondSlope) := by
    intro point
    rw [fiber point, Estimates.map_iff _ _ _ primalMeasurable tangentMeasurable]
    exact ⟨((HasRealIntegral.const secondProbability (firstPrimal point)).add
          secondEstimates.primalMean).congr
        fun other => (primalSplit point other).symm,
      ((HasRealIntegral.const secondProbability (firstTangent point)).add
          secondEstimates.tangentMean).congr
        fun other => (tangentSplit point other).symm⟩
  have outer : Estimates first (fun point => add (firstPrimal point) secondValue)
      (fun point => add (firstTangent point) secondSlope) (add firstValue secondValue)
      (add firstSlope secondSlope) :=
    ⟨firstEstimates.primalMean.add (HasRealIntegral.const firstProbability secondValue),
      firstEstimates.tangentMean.add (HasRealIntegral.const firstProbability secondSlope)⟩
  have size : ∀ {reading : Pair → selection.Carrier} {firstReading : First → selection.Carrier}
      {secondReading : Second → selection.Carrier} {firstMean secondMean : selection.Carrier},
      MeasurableMap pairSpace borel reading →
        (∀ point other,
          reading (combine point other) = add (firstReading point) (secondReading other)) →
        HasRealIntegral first firstReading firstMean →
        HasRealIntegral second secondReading secondMean →
        ENNReal.Finite (lintegral first fun point =>
          lintegral (kernel point) fun outcome => ENNReal.ofReal (abs (reading outcome))) := by
    intro reading firstReading secondReading firstMean secondMean measurable split
      firstIntegral secondIntegral
    let secondSize := lintegral second fun other => ENNReal.ofReal (abs (secondReading other))
    have inner : ∀ point,
        ENNReal.le (lintegral (kernel point) fun outcome => ENNReal.ofReal (abs (reading outcome)))
          (ENNReal.add (ENNReal.ofReal (abs (firstReading point))) secondSize) := by
      intro point
      rw [fiber point, lintegral_map _ _ _ (abs_measurable measurable)]
      refine ENNReal.le_trans
        (middle := lintegral second fun other =>
          ENNReal.add (ENNReal.ofReal (abs (firstReading point)))
            (ENNReal.ofReal (abs (secondReading other))))
        (lintegral_mono second fun other => ?_) ?_
      · rw [split point other]
        exact size_add_le _ _
      · rw [lintegral_add second (ENNRealMeasurable.constant _ _)
            (abs_measurable secondIntegral.measurable),
          lintegral_const_probability secondProbability]
        exact ENNReal.le_refl _
    have secondFinite : ENNReal.Finite secondSize := size_finite secondIntegral
    refine ENNReal.finite_of_le (ENNReal.le_trans (lintegral_mono first inner) ?_)
      (ENNReal.add_finite (size_finite firstIntegral) secondFinite)
    rw [lintegral_add first (abs_measurable firstIntegral.measurable)
        (ENNRealMeasurable.constant _ _),
      lintegral_const_probability firstProbability]
    exact ENNReal.le_refl _
  exact Estimates.bind first kernel primalMeasurable tangentMeasurable
    (size primalMeasurable primalSplit firstEstimates.primalMean secondEstimates.primalMean)
    (size tangentMeasurable tangentSplit firstEstimates.tangentMean secondEstimates.tangentMean)
    (Probability.Measure.Measure.ae_of_forall fibers) outer

end RePPL.Inference.ADEV.Readout
