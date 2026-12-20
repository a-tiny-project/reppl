module

public import RePPL.Distributions.Normal.Polar.Joint
public import Probability.Analysis.Trigonometric.Circle
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

/-! # The angle law of a uniform point in the disk

Polar proves that the squared radius of a uniform point in the unit disk is
uniform and independent of every event about its direction. It never says what
the direction's law is. This file names that law: the direction of a uniform
disk point is a uniform turn `(cos 2πt, sin 2πt)`, Probability's `circleLaw`
(`acceptedLimit_direction`).

The proof needs no angle. Rotations keep plane volume (Probability's
`planeVolume_rotation`) and keep the disk, so they keep the normalized disk law
`acceptedLimit`. Taking a direction commutes with a rotation, so the direction
law is also kept by every rotation, and it lives on the unit circle. Probability's
`eq_circleLaw_of_rotation_invariant` says the circle law is the only such law.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Direct.Angle

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis (rotation rotation_measurable squaredNorm squaredNorm_rotation rotation_scale
  circleLaw eq_circleLaw_of_rotation_invariant)
open Polar Polar.Proposal Polar.Cone Polar.Geometry Polar.Radial Polar.Acceptance Polar.Coordinates

/-- A rotation keeps the squared radius. -/
theorem radius_rotation {c s : Carrier} (unit : squaredNorm (c, s) = one)
    (point : Carrier × Carrier) : radius (rotation c s point) = radius point :=
  squaredNorm_rotation unit point

private theorem map_congr_function {f g : Carrier × Carrier → Carrier × Carrier}
    (fMeasurable : MeasurableMap (Space.product borel borel) (Space.product borel borel) f)
    (gMeasurable : MeasurableMap (Space.product borel borel) (Space.product borel borel) g)
    (equal : f = g) (measure : Measure (Space.product borel borel)) :
    measure.map f fMeasurable = measure.map g gMeasurable := by
  subst equal
  rfl

/-- A rotation keeps plane volume on the disk. -/
private theorem diskVolume_rotation {c s : Carrier} (unit : squaredNorm (c, s) = one) :
    (planeVolume.restrict disk).map (rotation c s) (rotation_measurable c s) =
      planeVolume.restrict disk := by
  apply Measure.ext
  intro region measurable
  have inside := (Space.product borel borel).inter measurable disk_measurable
  rw [Measure.map_apply _ _ _ measurable,
    Measure.restrict_apply _ _ (rotation_measurable c s measurable),
    Measure.restrict_apply _ _ measurable]
  have same : Set.inter (Set.preimage (rotation c s) region) disk =
      Set.preimage (rotation c s) (Set.inter region disk) := by
    apply Set.ext
    intro point
    change (region (rotation c s point) ∧ lt zero (radius point) ∧ lt (radius point) one) ↔
      (region (rotation c s point) ∧ lt zero (radius (rotation c s point)) ∧
        lt (radius (rotation c s point)) one)
    rw [radius_rotation unit]
  have kept := congrArg
    (fun measure : Measure (Space.product borel borel) => measure (Set.inter region disk))
    (Probability.Analysis.planeVolume_rotation unit)
  rw [Measure.map_apply _ _ _ inside] at kept
  rw [same]
  exact kept

/-- A rotation keeps the uniform law on the disk. -/
@[trust_claim] theorem acceptedLimit_rotation {c s : Carrier} (unit : squaredNorm (c, s) = one) :
    acceptedLimit.map (rotation c s) (rotation_measurable c s) = acceptedLimit := by
  rw [acceptedLimit_volume, ← Measure.normalize_map _ disk_normalizable]
  exact Measure.normalize_congr (diskVolume_rotation unit) _ _

/-- Taking a direction commutes with a rotation. -/
@[trust_claim] theorem direction_rotation {c s : Carrier} (unit : squaredNorm (c, s) = one)
    (point : Carrier × Carrier) :
    direction (rotation c s point) = rotation c s (direction point) := by
  unfold direction radialRoot dilation
  rw [radius_rotation unit]
  exact (rotation_scale c s _ point).symm

/-- The direction of a point off the origin lies on the unit circle. -/
@[trust_claim] theorem radius_direction {point : Carrier × Carrier}
    (positive : puncturedPlane point) : radius (direction point) = one := by
  have square := radialRoot_square point
  have nonzero := nonzero_of_positive (radialRoot_positive positive)
  unfold direction
  rw [radius_dilation, ← square]
  generalize radialRoot point = root at *
  real_grind

theorem acceptedLimit_complement_disk : acceptedLimit (Set.complement disk) = ENNReal.zero := by
  have sum := acceptedLimit.add_complement disk_measurable
  rw [acceptedLimit_disk, acceptedLimit_probability.univ_eq_one] at sum
  exact ENNReal.add_left_cancel_of_finite (show ENNReal.Finite ENNReal.one from True.intro)
    (sum.trans (ENNReal.add_zero ENNReal.one).symm)

/-- The disk's direction law lives on the unit circle. -/
private theorem directionLaw_onCircle :
    (acceptedLimit.map direction direction_measurable).AE
      (fun point => squaredNorm point = one) := by
  have offCircle := (Space.product borel borel).complement
    (Probability.Analysis.squaredNorm_measurable (measurable_icc one one))
  apply ENNReal.eq_zero_of_le_zero
  refine ENNReal.le_trans
    (Measure.mono _ (right := Set.complement (Set.preimage squaredNorm (Icc one one))) ?_) ?_
  · intro point off inCircle
    exact off (le_antisymm inCircle.2 inCircle.1)
  rw [Measure.map_apply _ _ _ offCircle, ← acceptedLimit_complement_disk]
  apply Measure.mono
  intro point off inside
  have onCircle : radius (direction point) = one := radius_direction inside.1
  exact off ⟨onCircle ▸ le_refl one, onCircle ▸ le_refl one⟩

/-- Every rotation keeps the disk's direction law. -/
private theorem directionLaw_rotation {c s : Carrier} (unit : squaredNorm (c, s) = one) :
    (acceptedLimit.map direction direction_measurable).map (rotation c s)
        (rotation_measurable c s) = acceptedLimit.map direction direction_measurable := by
  rw [Measure.map_comp,
    map_congr_function _ (MeasurableMap.comp direction_measurable (rotation_measurable c s))
      (funext fun point => (direction_rotation unit point).symm),
    ← Measure.map_comp _ _ _ (rotation_measurable c s) direction_measurable,
    acceptedLimit_rotation unit]

/-- The angle law of a uniform point in the disk: its direction is a uniform
turn. -/
@[trust_claim] theorem acceptedLimit_direction :
    acceptedLimit.map direction direction_measurable = circleLaw :=
  eq_circleLaw_of_rotation_invariant (acceptedLimit_probability.map _ _) directionLaw_onCircle
    (fun _ _ unit => directionLaw_rotation unit)

end RePPL.Distributions.Normal.Direct.Angle
