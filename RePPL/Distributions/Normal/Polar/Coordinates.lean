import RePPL.Distributions.Normal.Polar.Cone
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis

@[trust_claim] theorem radius_nonnegative (point : Carrier × Carrier) : le zero (radius point) := by
  have right := (add_le_add_left_iff (shift := mul point.1 point.1)).mpr (mul_self_nonnegative point.2)
  simp only [add_zero] at right
  exact le_trans (mul_self_nonnegative point.1) right

/-- The nonnegative geometric radius, distinct from the squared-radius function. -/
noncomputable def radialRoot (point : Carrier × Carrier) : Carrier := realFunction .sqrt (radius point)

@[trust_claim] theorem radialRoot_measurable : MeasurableMap (Space.product borel borel) borel radialRoot :=
  MeasurableMap.comp (realFunction_measurable .sqrt) radius_measurable

@[trust_claim] theorem radialRoot_nonnegative (point : Carrier × Carrier) : le zero (radialRoot point) :=
  (sqrt (NNReal.ofReal (radius point))).property

@[trust_claim] theorem radialRoot_square (point : Carrier × Carrier) : mul (radialRoot point) (radialRoot point) = radius point :=
  (congrArg (fun number : NNReal => number.val) (sqrt_square (NNReal.ofReal (radius point)))).trans
    (NNReal.toReal_ofReal (radius_nonnegative point))

@[trust_claim] theorem radialRoot_positive {point : Carrier × Carrier} (positive : puncturedPlane point) :
    lt zero (radialRoot point) := by
  have embedded : NNReal.lt NNReal.zero (NNReal.ofReal (radius point)) := by
    change lt zero (NNReal.ofReal (radius point)).toReal
    rw [NNReal.toReal_ofReal (radius_nonnegative point)]
    exact positive
  exact sqrt_positive _ embedded

/-- Positive dilation rescales geometric radius by the same factor. -/
@[trust_claim] theorem radialRoot_dilation (scale : Carrier) (positive : lt zero scale) (point : Carrier × Carrier) :
    radialRoot (dilation scale point) = mul scale (radialRoot point) := by
  let candidate : NNReal := ⟨mul scale (radialRoot point), mul_nonnegative positive.1 (radialRoot_nonnegative point)⟩
  have squared : NNReal.mul candidate candidate = NNReal.ofReal (radius (dilation scale point)) := by
    apply NNReal.ext
    change mul (mul scale (radialRoot point)) (mul scale (radialRoot point)) =
      (NNReal.ofReal (radius (dilation scale point))).toReal
    rw [mul_mul_mul_comm, radialRoot_square, NNReal.toReal_ofReal (radius_nonnegative _), radius_dilation]
  have same := sqrt_unique (NNReal.ofReal (radius (dilation scale point))) candidate squared
  exact (congrArg (fun number : NNReal => number.val) same).symm

/-- The normalized direction vector, totalized to zero at the origin. -/
noncomputable def direction (point : Carrier × Carrier) : Carrier × Carrier :=
  dilation (inverse (radialRoot point)) point

@[trust_claim] theorem direction_measurable : MeasurableMap (Space.product borel borel) (Space.product borel borel) direction :=
  Space.pair_measurable
    (measurable_mul (Real.inverse_measurable.comp radialRoot_measurable) (Space.first_measurable borel borel))
    (measurable_mul (Real.inverse_measurable.comp radialRoot_measurable) (Space.second_measurable borel borel))

private theorem dilation_comp (left right : Carrier) (point : Carrier × Carrier) :
    dilation left (dilation right point) = dilation (mul left right) point := by
  apply Prod.ext <;> exact (mul_assoc _ _ _).symm

private theorem inverse_product_cancel (scale root : Carrier) (positive : lt zero scale) :
    mul (inverse (mul scale root)) scale = inverse root := by
  by_cases zeroRoot : root = zero
  · rw [zeroRoot]
    have zeroProduct : mul scale zero = zero := multiplicativeSelection.ring.mul_zero _
    rw [zeroProduct, inverse_zero]
    exact multiplicativeSelection.ring.zero_mul _
  · have scaleNonzero := (positive_iff_nonnegative_and_nonzero.mp positive).2
    have productNonzero : mul scale root ≠ zero := fun equal =>
      (mul_eq_zero_iff.mp equal).elim scaleNonzero zeroRoot
    apply mul_right_cancel_of_nonzero (factor := root) zeroRoot
    rw [mul_assoc, inverse_mul_cancel productNonzero, inverse_mul_cancel zeroRoot]

/-- The direction coordinate is invariant under every positive dilation, including at zero. -/
@[trust_claim] theorem direction_dilation (scale : Carrier) (positive : lt zero scale) (point : Carrier × Carrier) :
    direction (dilation scale point) = direction point := by
  unfold direction
  rw [radialRoot_dilation scale positive, dilation_comp, inverse_product_cancel scale _ positive]

/-- Pulling back an arbitrary direction-space event gives a dilation-invariant event. -/
@[trust_claim] theorem direction_preimage_invariant (region : Set (Carrier × Carrier)) :
    DirectionInvariant (Set.preimage direction region) := by
  intro scale positive point
  change region (direction (dilation scale point)) ↔ region (direction point)
  rw [direction_dilation scale positive]

/-- A measurable coordinate encoding by squared radius and normalized direction. -/
noncomputable def radialCoordinates (point : Carrier × Carrier) : Carrier × (Carrier × Carrier) :=
  (radius point, direction point)

@[trust_claim] theorem radialCoordinates_measurable : MeasurableMap (Space.product borel borel)
    (Space.product borel (Space.product borel borel)) radialCoordinates :=
  Space.pair_measurable radius_measurable direction_measurable

/-- Reconstruct a planar point from squared radius and direction. -/
noncomputable def radialReconstruction (point : Carrier × (Carrier × Carrier)) : Carrier × Carrier :=
  dilation (realFunction .sqrt point.1) point.2

@[trust_claim] theorem radialReconstruction_measurable : MeasurableMap (Space.product borel (Space.product borel borel))
    (Space.product borel borel) radialReconstruction :=
  Space.pair_measurable
    (measurable_mul (MeasurableMap.comp (realFunction_measurable .sqrt) (Space.first_measurable borel (Space.product borel borel)))
      (MeasurableMap.comp (Space.first_measurable borel borel) (Space.second_measurable borel (Space.product borel borel))))
    (measurable_mul (MeasurableMap.comp (realFunction_measurable .sqrt) (Space.first_measurable borel (Space.product borel borel)))
      (MeasurableMap.comp (Space.second_measurable borel borel) (Space.second_measurable borel (Space.product borel borel))))

/-- The coordinate encoding loses no information away from the null zero-radius fiber. -/
@[trust_claim] theorem radialReconstruction_coordinates {point : Carrier × Carrier} (positive : puncturedPlane point) :
    radialReconstruction (radialCoordinates point) = point := by
  change dilation (radialRoot point) (dilation (inverse (radialRoot point)) point) = point
  rw [dilation_comp, mul_inverse_cancel_of_positive (radialRoot_positive positive)]
  apply Prod.ext <;> exact multiplicativeSelection.ring.multiplicative.one_mul _

end RePPL.Distributions.Normal.Polar
