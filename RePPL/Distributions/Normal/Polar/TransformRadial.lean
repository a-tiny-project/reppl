import RePPL.Distributions.Normal.Polar
import RePPL.Distributions.Normal.Polar.Radial
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis Problib.Analysis.Logarithm

/-- The exact squared output radius corresponding to an accepted squared input radius. -/
noncomputable def radialEnergy (value : Carrier) : Carrier :=
  mul (selection.ofRat 2) (neg (logIntegral value))

@[trust_claim] theorem radialEnergy_measurable : MeasurableMap borel borel radialEnergy :=
  measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 2))
    (neg_measurable.comp log_measurable)

private theorem energy_expression (value : Carrier) :
    mul (selection.ofRat (-2)) (realFunction .log value) = radialEnergy value := by
  change mul (selection.ofRat (-2)) (logIntegral value) = mul (selection.ofRat 2) (neg (logIntegral value))
  rw [ofRat_neg]
  exact (multiplicativeSelection.ring.neg_mul _ _).trans
    (multiplicativeSelection.ring.mul_neg _ _).symm

@[trust_claim] theorem radialEnergy_positive {value : Carrier} (inside : Ioo zero one value) :
    lt zero (radialEnergy value) := by
  have negative := log_strict value one inside.1 inside.2
  rw [log_one] at negative
  have positive := neg_lt_neg_iff.mpr negative
  rw [neg_zero] at positive
  exact mul_positive ofRat_two_positive positive

/-- On its proved input domain, the source transform has squared radius -2 log(radius). -/
@[trust_claim] theorem transformPoint_radius {point : Carrier × Carrier} (inside : disk point) :
    radius (transformPoint point) = radialEnergy (radius point) := by
  have nonnegative := div_nonnegative (radialEnergy_positive inside).1 inside.1.1
  have squared := congrArg (fun number : NNReal => number.val)
    (sqrt_square (NNReal.ofReal (div (radialEnergy (radius point)) (radius point))))
  change mul (realFunction .sqrt (div (radialEnergy (radius point)) (radius point)))
      (realFunction .sqrt (div (radialEnergy (radius point)) (radius point))) =
    (NNReal.ofReal (div (radialEnergy (radius point)) (radius point))).val at squared
  have factorValue := squared.trans (NNReal.toReal_ofReal nonnegative)
  have factorSquare : mul (factor point) (factor point) = div (radialEnergy (radius point)) (radius point) := by
    unfold factor
    rw [energy_expression]
    exact factorValue
  have transformed : transformPoint point = dilation (factor point) point := by
    apply Prod.ext
    · exact mul_comm _ _
    · exact mul_comm _ _
  rw [transformed, radius_dilation, factorSquare]
  exact div_mul_cancel _ (positive_iff_nonnegative_and_nonzero.mp inside.1).2

private theorem energy_tail (value threshold : Carrier) (positive : lt zero value) :
    lt threshold (radialEnergy value) ↔ lt value (exp (neg (div threshold (selection.ofRat 2)))) := by
  have scaled := mul_lt_mul_left_iff (left := div threshold (selection.ofRat 2))
    (right := neg (logIntegral value)) ofRat_two_positive
  rw [mul_div_cancel _ (positive_iff_nonnegative_and_nonzero.mp ofRat_two_positive).2] at scaled
  have negated := @neg_lt_neg_iff (div threshold (selection.ofRat 2)) (neg (logIntegral value))
  rw [neg_neg] at negated
  have logarithm : lt value (exp (neg (div threshold (selection.ofRat 2)))) ↔
      lt (logIntegral value) (neg (div threshold (selection.ofRat 2))) := by
    constructor
    · intro below
      have bound := log_strict value _ positive below
      rw [log_exp] at bound
      exact bound
    · intro below
      have bound := exp_strict below
      rw [exp_log value positive] at bound
      exact bound
  exact scaled.trans (negated.symm.trans logarithm.symm)

/-- The actual ideal output has the exact two-dimensional Gaussian squared-radius tail. -/
@[trust_claim] theorem limitingLaw_radius_tail (threshold : Carrier) (nonnegative : le zero threshold) :
    limitingLaw (Set.preimage radius (Ioi threshold)) =
      ENNReal.ofReal (exp (neg (div threshold (selection.ofRat 2)))) := by
  have measured := radius_measurable (measurable_ioi threshold)
  rw [limitingLaw, Measure.map_apply _ _ _ measured]
  let cutoff := exp (neg (div threshold (selection.ofRat 2)))
  have cutoffPositive : lt zero cutoff := exp_positive _
  have cutoffBounded : le cutoff one := by
    have negative := neg_le_neg_iff.mpr (div_nonnegative nonnegative ofRat_two_positive.1)
    rw [neg_zero] at negative
    have bounded := exp_monotone negative
    rw [exp_zero] at bounded
    exact bounded
  have same := acceptedLimit_congr_on_disk (transformPoint_measurable measured)
    (radialRegion_measurable cutoff) (fun point inside => by
      change lt threshold (radius (transformPoint point)) ↔
        lt zero (radius point) ∧ lt (radius point) cutoff
      rw [transformPoint_radius inside]
      exact ⟨fun above => ⟨inside.1, (energy_tail _ _ inside.1).mp above⟩,
        fun member => (energy_tail _ _ inside.1).mpr member.2⟩)
  exact same.trans (acceptedLimit_radius_cdf cutoff cutoffPositive cutoffBounded)

@[trust_claim] theorem factor_positive {point : Carrier × Carrier} (inside : disk point) : lt zero (factor point) := by
  have positive := div_positive (radialEnergy_positive inside) inside.1
  have numberPositive : NNReal.lt NNReal.zero (NNReal.ofReal (div (radialEnergy (radius point)) (radius point))) := by
    change lt zero (NNReal.ofReal (div (radialEnergy (radius point)) (radius point))).toReal
    rw [NNReal.toReal_ofReal positive.1]
    exact positive
  have rootPositive := sqrt_positive _ numberPositive
  unfold factor
  rw [energy_expression]
  exact rootPositive

/-- The radial transform preserves every direction event on its nonsingular input domain. -/
@[trust_claim] theorem transformPoint_direction {point : Carrier × Carrier} (inside : disk point)
    {region : Set (Carrier × Carrier)} (invariant : DirectionInvariant region) :
    region (transformPoint point) ↔ region point := by
  have transformed : transformPoint point = dilation (factor point) point := by
    apply Prod.ext <;> exact mul_comm _ _
  rw [transformed]
  exact invariant _ (factor_positive inside) point

/-- The limiting output retains the accepted disk's direction law. -/
@[trust_claim] theorem limitingLaw_direction {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region) (invariant : DirectionInvariant region) :
    limitingLaw region = acceptedLimit region := by
  rw [limitingLaw, Measure.map_apply _ _ _ measurable]
  exact acceptedLimit_congr_on_disk (transformPoint_measurable measurable) measurable
    (fun _ inside => transformPoint_direction inside invariant)

/-- Radial tails and measurable direction events factor under the actual limiting output law. -/
@[trust_claim] theorem limitingLaw_radius_direction_tail (threshold : Carrier) (nonnegative : le zero threshold)
    {region : Set (Carrier × Carrier)} (measurable : (Space.product borel borel).Measurable region)
    (invariant : DirectionInvariant region) :
    limitingLaw (Set.inter (Set.preimage radius (Ioi threshold)) region) =
      ENNReal.mul (ENNReal.ofReal (exp (neg (div threshold (selection.ofRat 2))))) (limitingLaw region) := by
  have tailMeasurable := radius_measurable (measurable_ioi threshold)
  have intersection := (Space.product borel borel).inter tailMeasurable measurable
  rw [limitingLaw_direction measurable invariant, limitingLaw, Measure.map_apply _ _ _ intersection]
  let cutoff := exp (neg (div threshold (selection.ofRat 2)))
  have cutoffPositive : lt zero cutoff := exp_positive _
  have cutoffBounded : le cutoff one := by
    have negative := neg_le_neg_iff.mpr (div_nonnegative nonnegative ofRat_two_positive.1)
    rw [neg_zero] at negative
    have bounded := exp_monotone negative
    rw [exp_zero] at bounded
    exact bounded
  have same := acceptedLimit_congr_on_disk (transformPoint_measurable intersection)
    ((Space.product borel borel).inter (radialRegion_measurable cutoff) measurable)
    (fun point inside => by
      change (lt threshold (radius (transformPoint point)) ∧ region (transformPoint point)) ↔
        (lt zero (radius point) ∧ lt (radius point) cutoff) ∧ region point
      rw [transformPoint_radius inside, transformPoint_direction inside invariant]
      exact and_congr
        ⟨fun above => ⟨inside.1, (energy_tail _ _ inside.1).mp above⟩,
          fun member => (energy_tail _ _ inside.1).mpr member.2⟩ Iff.rfl)
  exact same.trans (acceptedLimit_radial cutoff cutoffPositive cutoffBounded measurable invariant)

/-- Every positive-budget Church sample has the exact radial tail after conditioning on success. -/
@[trust_claim] theorem sample_radius_tail (count : Nat) (threshold : Carrier) (nonnegative : le zero threshold) :
    (Measure.normalize (Interpretation.retryAccepted pointOrder (sampleMeaning (count + 1)) ())
      (sample_success_normalizable count)) (Set.preimage radius (Ioi threshold)) =
      ENNReal.ofReal (exp (neg (div threshold (selection.ofRat 2)))) :=
  (congrArg (fun measure : Measure (Space.product borel borel) =>
    measure (Set.preimage radius (Ioi threshold))) (sample_normalize_eq_limit count)).trans
      (limitingLaw_radius_tail threshold nonnegative)

end RePPL.Distributions.Normal.Polar
