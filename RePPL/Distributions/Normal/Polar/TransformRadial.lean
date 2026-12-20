module

public import RePPL.Distributions.Normal.Polar
public import RePPL.Distributions.Normal.Polar.Radial
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.TransformRadial

open Ch Ch.Carrier.Base Ch.Carrier.Kernel Ch.Carrier.Lanes Ch.Carrier.Law.Function Ch.Carrier.Law.Giry Ch.Carrier.Presentation Ch.Carrier.Scalar Ch.Carrier.Space Ch.Carrier.Uniform Ch.Meaning.FirstOrder.Buildable Ch.Meaning.Measurable.Substitution Ch.Meaning.Measurable Ch.Meaning.Space.Keys Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Syntax Ch.Syntax.FirstOrder Ch.Syntax.FirstOrderDecision
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Analysis.Logarithm

/-- The exact squared output radius corresponding to an accepted squared input radius. -/
noncomputable def radialEnergy (value : Carrier) : Carrier :=
  mul (selection.ofRat 2) (neg (logIntegral value))

@[trust_claim] theorem radialEnergy_measurable : MeasurableMap borel borel radialEnergy :=
  measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 2))
    (neg_measurable.comp log_measurable)

private theorem energy_expression (value : Carrier) :
    mul (selection.ofRat (-2)) (Probability.Analysis.Logarithm.logIntegral value) =
      radialEnergy value := by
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
@[trust_claim] theorem transformPoint_radius {point : Carrier × Carrier}
    (inside : Proposal.disk point) :
    Proposal.radius (transformPoint point) = radialEnergy (Proposal.radius point) := by
  have nonnegative := div_nonnegative (radialEnergy_positive inside).1 inside.1.1
  have squared := congrArg (fun number : NNReal => number.val)
    (sqrt_square
      (NNReal.ofReal (div (radialEnergy (Proposal.radius point)) (Proposal.radius point))))
  change mul ((Probability.Analysis.sqrt (NNReal.ofReal (div (radialEnergy (Proposal.radius point)) (Proposal.radius point)))).val)
      ((Probability.Analysis.sqrt (NNReal.ofReal (div (radialEnergy (Proposal.radius point)) (Proposal.radius point)))).val) =
    (NNReal.ofReal (div (radialEnergy (Proposal.radius point)) (Proposal.radius point))).val at squared
  have factorValue := squared.trans (NNReal.toReal_ofReal nonnegative)
  have factorSquare : mul (factor point) (factor point) =
      div (radialEnergy (Proposal.radius point)) (Proposal.radius point) := by
    unfold factor
    rw [energy_expression]
    exact factorValue
  have transformed : transformPoint point = Radial.dilation (factor point) point := by
    apply Prod.ext
    · exact mul_comm _ _
    · exact mul_comm _ _
  rw [transformed, Radial.radius_dilation, factorSquare]
  exact div_mul_cancel _ (positive_iff_nonnegative_and_nonzero.mp inside.1).2

private theorem energy_tail (value threshold : Carrier) (positive : lt zero value) :
    lt threshold (radialEnergy value) ↔
      lt value (exp (neg (div threshold (selection.ofRat 2)))) := by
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
@[trust_claim] theorem limitingLaw_radius_tail (threshold : Carrier)
    (nonnegative : le zero threshold) :
    limitingLaw (Set.preimage Proposal.radius (Ioi threshold)) =
      ENNReal.ofReal (exp (neg (div threshold (selection.ofRat 2)))) := by
  have measured := Proposal.radius_measurable (measurable_ioi threshold)
  rw [limitingLaw, Measure.map_apply _ _ _ measured]
  let cutoff := exp (neg (div threshold (selection.ofRat 2)))
  have cutoffPositive : lt zero cutoff := exp_positive _
  have cutoffBounded : le cutoff one := by
    have negative := neg_le_neg_iff.mpr (div_nonnegative nonnegative ofRat_two_positive.1)
    rw [neg_zero] at negative
    have bounded := exp_monotone negative
    rw [exp_zero] at bounded
    exact bounded
  have same :=
    Radial.acceptedLimit_congr_on_disk (transformPoint_measurable measured)
      (Radial.radialRegion_measurable cutoff) (fun point inside => by
        change lt threshold (Proposal.radius (transformPoint point)) ↔
          lt zero (Proposal.radius point) ∧ lt (Proposal.radius point) cutoff
        rw [transformPoint_radius inside]
        exact ⟨fun above => ⟨inside.1, (energy_tail _ _ inside.1).mp above⟩,
          fun member => (energy_tail _ _ inside.1).mpr member.2⟩)
  exact same.trans (Radial.acceptedLimit_radius_cdf cutoff cutoffPositive cutoffBounded)

@[trust_claim] theorem factor_positive {point : Carrier × Carrier} (inside : Proposal.disk point) :
    lt zero (factor point) := by
  have positive := div_positive (radialEnergy_positive inside) inside.1
  have numberPositive : NNReal.lt NNReal.zero
      (NNReal.ofReal (div (radialEnergy (Proposal.radius point)) (Proposal.radius point))) := by
    change lt zero (NNReal.ofReal (div (radialEnergy (Proposal.radius point)) (Proposal.radius point))).toReal
    rw [NNReal.toReal_ofReal positive.1]
    exact positive
  have rootPositive := sqrt_positive _ numberPositive
  unfold factor
  rw [energy_expression]
  exact rootPositive

/-- The radial transform preserves every direction event on its nonsingular input domain. -/
@[trust_claim] theorem transformPoint_direction {point : Carrier × Carrier}
    (inside : Proposal.disk point) {region : Set (Carrier × Carrier)}
    (invariant : Radial.DirectionInvariant region) :
    region (transformPoint point) ↔ region point := by
  have transformed : transformPoint point = Radial.dilation (factor point) point := by
    apply Prod.ext <;> exact mul_comm _ _
  rw [transformed]
  exact invariant _ (factor_positive inside) point

/-- The limiting output retains the accepted disk's direction law. -/
@[trust_claim] theorem limitingLaw_direction {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : Radial.DirectionInvariant region) :
    limitingLaw region = Acceptance.acceptedLimit region := by
  rw [limitingLaw, Measure.map_apply _ _ _ measurable]
  exact Radial.acceptedLimit_congr_on_disk (transformPoint_measurable measurable) measurable
    (fun _ inside => transformPoint_direction inside invariant)

/-- Radial tails and measurable direction events factor under the actual limiting output law. -/
@[trust_claim] theorem limitingLaw_radius_direction_tail (threshold : Carrier)
    (nonnegative : le zero threshold) {region : Set (Carrier × Carrier)}
    (measurable : (Space.product borel borel).Measurable region)
    (invariant : Radial.DirectionInvariant region) :
    limitingLaw (Set.inter (Set.preimage Proposal.radius (Ioi threshold)) region) =
      ENNReal.mul (ENNReal.ofReal (exp (neg (div threshold (selection.ofRat 2)))))
        (limitingLaw region) := by
  have tailMeasurable := Proposal.radius_measurable (measurable_ioi threshold)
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
  have same :=
    Radial.acceptedLimit_congr_on_disk (transformPoint_measurable intersection)
      ((Space.product borel borel).inter (Radial.radialRegion_measurable cutoff) measurable)
      (fun point inside => by
        change (lt threshold (Proposal.radius (transformPoint point)) ∧ region (transformPoint point)) ↔
          (lt zero (Proposal.radius point) ∧ lt (Proposal.radius point) cutoff) ∧ region point
        rw [transformPoint_radius inside, transformPoint_direction inside invariant]
        exact and_congr
          ⟨fun above => ⟨inside.1, (energy_tail _ _ inside.1).mp above⟩,
            fun member => (energy_tail _ _ inside.1).mpr member.2⟩
          Iff.rfl)
  exact same.trans
    (Radial.acceptedLimit_radial cutoff cutoffPositive cutoffBounded measurable invariant)

end RePPL.Distributions.Normal.Polar.TransformRadial
