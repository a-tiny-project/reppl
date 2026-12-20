module
import RePPL.Ch.Carrier.Reduce

public import RePPL.Distributions.Normal.Direct.Angle
public import RePPL.Distributions.Normal.Density
public import Probability.Analysis.Sqrt
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

/-! # The Box–Muller pair

Two independent uniform draws `u` and `w` give the Box–Muller pair
`√(-2 log(1 - u)) · (cos 2πw, sin 2πw)`. Its law is the standard Normal pair
(`drawLaw_pairPoint`), so its first coordinate, scaled and shifted, has the
Normal law (`drawLaw_sample`).

The proof goes through Polar. The point `g(u, w) = √(1 - u) · turn w` is
uniform in the disk (`drawLaw_diskPoint`): in radius and direction coordinates
its law is a uniform squared radius times an independent uniform turn, and so is
the disk's, because its direction law is the circle law (`acceptedLimit_direction`).
Polar's transform sends `g` to the Box–Muller pair, and Polar proves the
transform of a uniform disk point is the standard Normal pair.

The draws read `1 - u`, never `u`. The native uniform lies on `[0, 1)`, so
`1 - u` is positive there. The line `u = 1` has no mass, and every equation here
holds off it.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Direct.Pair

open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.PAP.Analytic RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis (turn turn_measurable squaredNorm_turn circleLaw circleLaw_isProbability)
open Probability.Analysis.Logarithm (logIntegral log_one log_strict)
open Polar Polar.Proposal Polar.Joint Polar.Cone Polar.Radial Polar.Standard Polar.Acceptance Polar.Coordinates

/-! ### Two uniform draws -/

/-- The uniform law on the unit interval is σ-finite. -/
noncomputable def unitSigma : Measure.SigmaFinite restrictedUnit :=
  Measure.SigmaFinite.ofFinite restrictedUnit_isProbability.to_finite

/-- Two independent uniform draws. -/
noncomputable def drawLaw : Measure (Space.product borel borel) :=
  Measure.prod restrictedUnit restrictedUnit unitSigma.toSFinite

/-- A uniform draw lies in `[0, 1)` almost surely. -/
private theorem unit_ae : restrictedUnit.AE (Ico zero one) := by
  apply ENNReal.eq_zero_of_le_zero
  have outside := borel.complement (measurable_ico zero one)
  refine ENNReal.le_trans
    (Measure.mono _ (right := Set.complement (Ico zero one)) (fun _ off => off)) ?_
  rw [restrictedUnit, Measure.restrict_apply _ _ outside]
  refine ENNReal.le_trans (Measure.mono _ (right := Set.singleton one) ?_) ?_
  · intro value member
    have notBelow := not_lt_iff_le.mp (fun below => member.1 ⟨member.2.1, below⟩)
    exact le_antisymm member.2.2 notBelow
  · rw [volume_singleton]
    exact ENNReal.le_refl _

/-- Two events with the same draws in `[0, 1) × ℝ` have equal mass. -/
private theorem drawLaw_congr {left right : Set (Carrier × Carrier)}
    (leftMeasurable : (Space.product borel borel).Measurable left)
    (rightMeasurable : (Space.product borel borel).Measurable right)
    (agree : ∀ draws : Carrier × Carrier, Ico zero one draws.1 → (left draws ↔ right draws)) :
    drawLaw left = drawLaw right := by
  rw [drawLaw, Measure.prod_apply _ _ _ leftMeasurable, Measure.prod_apply _ _ _ rightMeasurable]
  apply lintegral_congr_ae
  apply Measure.AE.mono unit_ae
  intro first inside
  apply congrArg restrictedUnit
  apply Set.ext
  intro second
  exact agree (first, second) inside

/-- Two maps that agree on `[0, 1) × ℝ` push the draws forward alike. -/
private theorem drawLaw_map_congr {β : Type} {target : Space β} {f g : Carrier × Carrier → β}
    (fMeasurable : MeasurableMap (Space.product borel borel) target f)
    (gMeasurable : MeasurableMap (Space.product borel borel) target g)
    (agree : ∀ draws : Carrier × Carrier, Ico zero one draws.1 → f draws = g draws) :
    drawLaw.map f fMeasurable = drawLaw.map g gMeasurable := by
  apply Measure.ext
  intro region measurable
  rw [Measure.map_apply _ _ _ measurable, Measure.map_apply _ _ _ measurable]
  apply drawLaw_congr (fMeasurable measurable) (gMeasurable measurable)
  intro draws inside
  change region (f draws) ↔ region (g draws)
  rw [agree draws inside]

/-- `1 - u` is uniform when `u` is. -/
private theorem restrictedUnit_flip :
    restrictedUnit.map (sub one) (MeasurableMap.comp (translate_measurable one) neg_measurable) =
      restrictedUnit := by
  have invariant : volume.map (sub one)
        (MeasurableMap.comp (translate_measurable one) neg_measurable) = volume := by
    change volume.map (fun value => add one (neg value))
      (MeasurableMap.comp (translate_measurable one) neg_measurable) = volume
    rw [← Measure.map_comp volume neg (add one) neg_measurable (translate_measurable one),
      map_volume_neg, map_volume_translate]
  have restricted := Measure.map_restrict volume (sub one)
    (MeasurableMap.comp (translate_measurable one) neg_measurable) (measurable_icc zero one)
  have preimage : Set.preimage (sub one) (Icc zero one) = Icc zero one := by
    apply Set.ext
    intro value
    change (le zero (sub one value) ∧ le (sub one value) one) ↔ (le zero value ∧ le value one)
    constructor
    · intro member
      exact ⟨by real_grind, by real_grind⟩
    · intro member
      exact ⟨by real_grind, by real_grind⟩
  rw [preimage, invariant] at restricted
  exact restricted

/-! ### A uniform point in the disk -/

/-- `√(1 - u) · turn w`. -/
noncomputable def diskPoint (draws : Carrier × Carrier) : Carrier × Carrier :=
  dilation ((Probability.Analysis.sqrt (NNReal.ofReal (sub one draws.1))).val) (turn draws.2)

theorem diskPoint_measurable :
    MeasurableMap (Space.product borel borel) (Space.product borel borel) diskPoint := by
  have scale : MeasurableMap (Space.product borel borel) borel (fun draws : Carrier × Carrier =>
    (Probability.Analysis.sqrt (NNReal.ofReal (sub one draws.1))).val) :=
    MeasurableMap.comp
      (monotone_measurable fun _ _ bound =>
        Probability.Analysis.sqrt_monotone (NNReal.ofReal_monotone bound))
      (MeasurableMap.comp (MeasurableMap.comp (translate_measurable one) neg_measurable)
        (Space.first_measurable borel borel))
  have turned : MeasurableMap (Space.product borel borel) (Space.product borel borel)
      (fun draws : Carrier × Carrier => turn draws.2) :=
    MeasurableMap.comp turn_measurable (Space.second_measurable borel borel)
  unfold diskPoint dilation
  apply Space.pair_measurable
  · exact measurable_mul scale (MeasurableMap.comp (Space.first_measurable borel borel) turned)
  · exact measurable_mul scale (MeasurableMap.comp (Space.second_measurable borel borel) turned)

/-- The root of a nonnegative real squares back to it. -/
private theorem sqrt_square_real {value : Carrier} (nonnegative : le zero value) :
    mul ((Probability.Analysis.sqrt (NNReal.ofReal value)).val)
        ((Probability.Analysis.sqrt (NNReal.ofReal value)).val) = value :=
  (congrArg (fun number : NNReal => number.val)
      (Probability.Analysis.sqrt_square (NNReal.ofReal value))).trans
    (NNReal.toReal_ofReal nonnegative)

/-- A turn is its own direction. -/
private theorem direction_turn (turns : Carrier) : direction (turn turns) = turn turns := by
  have square := radialRoot_square (turn turns)
  have nonnegative := radialRoot_nonnegative (turn turns)
  have onCircle : radius (turn turns) = one := squaredNorm_turn turns
  rw [onCircle] at square
  have root : radialRoot (turn turns) = one := by
    have factored : mul (sub (radialRoot (turn turns)) one) (add (radialRoot (turn turns)) one) =
        zero := by
      generalize radialRoot (turn turns) = r at *
      real_grind
    rcases mul_eq_zero_iff.mp factored with same | opposite
    · generalize radialRoot (turn turns) = r at *
      real_grind
    · exfalso
      generalize radialRoot (turn turns) = r at *
      real_grind
  unfold direction dilation
  rw [root, inverse_one]
  apply Prod.ext <;> exact multiplicativeSelection.ring.multiplicative.one_mul _

/-- Off the line `u = 1`, the disk point has squared radius `1 - u` and
direction `turn w`. -/
private theorem diskPoint_coordinates {draws : Carrier × Carrier} (inside : Ico zero one draws.1) :
    radialCoordinates (diskPoint draws) = (sub one draws.1, turn draws.2) := by
  have positive : lt zero (sub one draws.1) := by
    have below := inside.2
    real_grind
  have scalePositive := Ch.Carrier.Uniform.sqrt_ofReal_positive _ positive
  apply Prod.ext
  · change radius (dilation _ _) = _
    rw [radius_dilation, sqrt_square_real positive.1]
    change mul _ (radius (turn draws.2)) = _
    rw [show radius (turn draws.2) = one from squaredNorm_turn draws.2, mul_one]
  · change direction (dilation _ _) = _
    rw [direction_dilation _ scalePositive, direction_turn]

/-! ### The disk in radius and direction coordinates -/

/-- The disk law puts no mass at the origin. -/
private theorem acceptedLimit_restrict_punctured :
    acceptedLimit.restrict puncturedPlane = acceptedLimit := by
  apply acceptedLimit.restrict_eq_self_of_complement_null
  apply ENNReal.eq_zero_of_le_zero
  rw [← Angle.acceptedLimit_complement_disk]
  apply Measure.mono
  intro point off inside
  exact off inside.1

/-- In the disk, a squared-radius event and a direction event are independent. -/
private theorem acceptedLimit_independent {radial : Set Carrier}
    (radialMeasurable : borel.Measurable radial) {angular : Set (Carrier × Carrier)}
    (angularMeasurable : (Space.product borel borel).Measurable angular) :
    acceptedLimit (Set.inter (Set.preimage radius radial) (Set.preimage direction angular)) =
      ENNReal.mul (acceptedLimit (Set.preimage radius radial))
        (acceptedLimit (Set.preimage direction angular)) := by
  have directionMeasurable := direction_measurable angularMeasurable
  have invariant := direction_preimage_invariant angular
  have finite : ENNReal.Finite (acceptedLimit (Set.preimage direction angular)) :=
    acceptedLimit_probability.to_finite.apply _
  have joint : (acceptedLimit.restrict (Set.preimage direction angular)).map radius
        radius_measurable =
      Measure.smul (acceptedLimit (Set.preimage direction angular))
        (acceptedLimit.map radius radius_measurable) := by
    apply finite_measure_ext_iio
      ((acceptedLimit_probability.to_finite.restrict _).map radius radius_measurable)
      (Measure.IsFinite.smul _ finite
        (acceptedLimit_probability.to_finite.map radius radius_measurable))
    · rw [Measure.map_apply _ _ _ borel.univ, Set.preimage_univ, Measure.restrict_apply_univ,
        Measure.smul_apply_measurable _ _ borel.univ, Measure.map_apply _ _ _ borel.univ,
        Set.preimage_univ, acceptedLimit_probability.univ_eq_one, ENNReal.mul_one]
    · intro upper
      have below := radius_measurable (measurable_iio upper)
      rw [Measure.map_apply _ _ _ (measurable_iio upper), Measure.restrict_apply _ _ below,
        Measure.smul_apply_measurable _ _ (measurable_iio upper),
        Measure.map_apply _ _ _ (measurable_iio upper)]
      have inside := (Space.product borel borel).inter below directionMeasurable
      by_cases positive : lt zero upper
      · by_cases bounded : le upper one
        · have region := acceptedLimit_congr_on_disk inside
            ((Space.product borel borel).inter (radialRegion_measurable upper) directionMeasurable)
            (fun point onDisk =>
              ⟨fun member => ⟨⟨onDisk.1, member.1⟩, member.2⟩,
                fun member => ⟨member.1.2, member.2⟩⟩)
          have whole := acceptedLimit_congr_on_disk below (radialRegion_measurable upper)
            (fun point onDisk => ⟨fun member => ⟨onDisk.1, member⟩, fun member => member.2⟩)
          rw [region, acceptedLimit_radial upper positive bounded directionMeasurable invariant,
            whole, acceptedLimit_radius_cdf upper positive bounded, ENNReal.mul_comm]
        · have above := not_le_iff_lt.mp bounded
          have region := acceptedLimit_congr_on_disk inside directionMeasurable (fun point onDisk =>
            ⟨fun member => member.2, fun member => ⟨lt_of_lt_of_le onDisk.2 above.1, member⟩⟩)
          have whole := acceptedLimit_congr_on_disk below (Space.product borel borel).univ
            (fun point onDisk => ⟨fun _ => True.intro, fun _ => lt_of_lt_of_le onDisk.2 above.1⟩)
          rw [region, whole, acceptedLimit_probability.univ_eq_one, ENNReal.mul_one]
      · have nonpositive := not_lt_iff_le.mp positive
        have region := acceptedLimit_congr_on_disk inside (Space.product borel borel).empty
          (fun point onDisk =>
            ⟨fun member => onDisk.1.2 (le_trans member.1.1 nonpositive), False.elim⟩)
        have whole := acceptedLimit_congr_on_disk below (Space.product borel borel).empty
          (fun point onDisk =>
            ⟨fun member => onDisk.1.2 (le_trans member.1 nonpositive), False.elim⟩)
        rw [region, whole, acceptedLimit.empty_apply, ENNReal.mul_zero]
  have mass := congrArg (fun measure : Measure borel => measure radial) joint
  rw [Measure.map_apply _ _ _ radialMeasurable,
    Measure.restrict_apply _ _ (radius_measurable radialMeasurable),
    Measure.smul_apply_measurable _ _ radialMeasurable,
    Measure.map_apply _ _ _ radialMeasurable] at mass
  rw [mass, ENNReal.mul_comm]

noncomputable def circleSigma : Measure.SigmaFinite circleLaw :=
  Measure.SigmaFinite.ofFinite circleLaw_isProbability.to_finite

/-- A uniform squared radius and an independent uniform turn. -/
noncomputable def radialLaw : Measure (Space.product borel (Space.product borel borel)) :=
  Measure.prod restrictedUnit circleLaw circleSigma.toSFinite

/-- In radius and direction coordinates, the disk law is a uniform squared
radius times an independent uniform turn. -/
@[trust_claim] theorem acceptedLimit_radialCoordinates :
    acceptedLimit.map radialCoordinates radialCoordinates_measurable = radialLaw := by
  apply Measure.prod_unique unitSigma circleSigma
  intro radial angular radialMeasurable angularMeasurable
  rw [Measure.map_apply _ _ _
      (Space.product_set_measurable borel (Space.product borel borel) radialMeasurable
        angularMeasurable)]
  change acceptedLimit (Set.inter (Set.preimage radius radial) (Set.preimage direction angular)) = _
  rw [acceptedLimit_independent radialMeasurable angularMeasurable, ← acceptedLimit_radius_law,
    ← Angle.acceptedLimit_direction, Measure.map_apply _ _ _ radialMeasurable,
    Measure.map_apply _ _ _ angularMeasurable]

/-- `1 - u` and `turn w`. -/
private noncomputable def drawCoordinates (draws : Carrier × Carrier) :
    Carrier × (Carrier × Carrier) :=
  (sub one draws.1, turn draws.2)

private theorem drawCoordinates_measurable :
    MeasurableMap (Space.product borel borel) (Space.product borel (Space.product borel borel))
      drawCoordinates :=
  Space.pair_measurable
    (MeasurableMap.comp (MeasurableMap.comp (translate_measurable one) neg_measurable)
      (Space.first_measurable borel borel))
    (MeasurableMap.comp turn_measurable (Space.second_measurable borel borel))

/-- In radius and direction coordinates, the disk point has the same law. -/
@[trust_claim] theorem diskPoint_radialCoordinates :
    (drawLaw.map diskPoint diskPoint_measurable).map radialCoordinates
        radialCoordinates_measurable = radialLaw := by
  rw [Measure.map_comp,
    drawLaw_map_congr (MeasurableMap.comp radialCoordinates_measurable diskPoint_measurable)
      drawCoordinates_measurable (fun draws inside => diskPoint_coordinates inside)]
  apply Measure.prod_unique unitSigma circleSigma
  intro radial angular radialMeasurable angularMeasurable
  have flipped : borel.Measurable (Set.preimage (sub one) radial) :=
    MeasurableMap.comp (translate_measurable one) neg_measurable radialMeasurable
  rw [Measure.map_apply _ _ _
      (Space.product_set_measurable borel (Space.product borel borel) radialMeasurable
        angularMeasurable)]
  change drawLaw (Set.product (Set.preimage (sub one) radial) (Set.preimage turn angular)) = _
  have unit : restrictedUnit (Set.preimage (sub one) radial) = restrictedUnit radial :=
    (Measure.map_apply _ _ _ radialMeasurable).symm.trans
      (congrArg (fun measure : Measure borel => measure radial) restrictedUnit_flip)
  have circle : circleLaw angular = restrictedUnit (Set.preimage turn angular) :=
    Measure.map_apply _ _ _ angularMeasurable
  rw [drawLaw, Measure.prod_apply_product _ _ _ flipped (turn_measurable angularMeasurable), unit,
    circle]

/-- The disk point puts no mass at the origin. -/
private theorem diskLaw_restrict_punctured :
    (drawLaw.map diskPoint diskPoint_measurable).restrict puncturedPlane =
      drawLaw.map diskPoint diskPoint_measurable := by
  apply (drawLaw.map diskPoint diskPoint_measurable).restrict_eq_self_of_complement_null
  unfold Measure.NullSet
  have off := (Space.product borel borel).complement puncturedPlane_measurable
  rw [Measure.map_apply _ _ _ off,
    drawLaw_congr (diskPoint_measurable off) (Space.product borel borel).empty, drawLaw.empty_apply]
  intro draws inside
  refine ⟨fun outside => outside ?_, False.elim⟩
  have squared := congrArg Prod.fst (diskPoint_coordinates inside)
  change radius (diskPoint draws) = sub one draws.1 at squared
  change lt zero (radius (diskPoint draws))
  rw [squared]
  have below := inside.2
  real_grind

/-- `√(1 - u) · turn w` is a uniform point in the disk. -/
@[trust_claim] theorem drawLaw_diskPoint :
    drawLaw.map diskPoint diskPoint_measurable = acceptedLimit :=
  (reconstruct_measure _ diskLaw_restrict_punctured).symm.trans
    ((congrArg
        (fun measure : Measure (Space.product borel (Space.product borel borel)) =>
          measure.map radialReconstruction radialReconstruction_measurable)
        (diskPoint_radialCoordinates.trans acceptedLimit_radialCoordinates.symm)).trans
      (reconstruct_measure acceptedLimit acceptedLimit_restrict_punctured))

/-! ### The Box–Muller pair -/

/-- `√(-2 log(1 - u)) · turn w`. -/
noncomputable def pairPoint (draws : Carrier × Carrier) : Carrier × Carrier :=
  dilation
    ((Probability.Analysis.sqrt (NNReal.ofReal (mul (selection.ofRat (-2))
      (Probability.Analysis.Logarithm.logIntegral (sub one draws.1))))).val)
    (turn draws.2)

theorem pairPoint_measurable :
    MeasurableMap (Space.product borel borel) (Space.product borel borel) pairPoint := by
  have scale : MeasurableMap (Space.product borel borel) borel (fun draws : Carrier × Carrier =>
    (Probability.Analysis.sqrt (NNReal.ofReal (mul (selection.ofRat (-2))
      (Probability.Analysis.Logarithm.logIntegral (sub one draws.1))))).val) :=
    MeasurableMap.comp
      (monotone_measurable fun _ _ bound =>
        Probability.Analysis.sqrt_monotone (NNReal.ofReal_monotone bound))
      (measurable_mul (MeasurableMap.constant _ borel (selection.ofRat (-2)))
        (MeasurableMap.comp Probability.Analysis.Logarithm.log_measurable
          (MeasurableMap.comp (MeasurableMap.comp (translate_measurable one) neg_measurable)
            (Space.first_measurable borel borel))))
  have turned : MeasurableMap (Space.product borel borel) (Space.product borel borel)
      (fun draws : Carrier × Carrier => turn draws.2) :=
    MeasurableMap.comp turn_measurable (Space.second_measurable borel borel)
  unfold pairPoint dilation
  apply Space.pair_measurable
  · exact measurable_mul scale (MeasurableMap.comp (Space.first_measurable borel borel) turned)
  · exact measurable_mul scale (MeasurableMap.comp (Space.second_measurable borel borel) turned)

/-- Two nonnegative reals with equal squares are equal. -/
private theorem eq_of_square_eq {left right : Carrier} (leftNonnegative : le zero left)
    (rightNonnegative : le zero right) (square : mul left left = mul right right) :
    left = right := by
  have factored : mul (sub left right) (add left right) = zero := by real_grind
  rcases mul_eq_zero_iff.mp factored with same | opposite
  · real_grind
  · real_grind

/-- `-2 log v` is nonnegative on `(0, 1]`. -/
private theorem energy_nonnegative {value : Carrier} (positive : lt zero value)
    (bounded : le value one) :
    le zero (mul (selection.ofRat (-2)) (Probability.Analysis.Logarithm.logIntegral value)) := by
  have logarithm : le (Probability.Analysis.Logarithm.logIntegral value) zero := by
    change le (logIntegral value) zero
    by_cases below : lt value one
    · have strict := log_strict value one positive below
      rw [log_one] at strict
      exact strict.1
    · rw [le_antisymm bounded (not_lt_iff_le.mp below), log_one]
      exact le_refl zero
  have two := ofRat_two_positive
  rw [ofRat_neg]
  generalize Probability.Analysis.Logarithm.logIntegral value = l at *
  generalize selection.ofRat 2 = t at *
  have product := mul_nonnegative two.1 (show le zero (neg l) by real_grind)
  real_grind

/-- `√v · √(e / v) = √e` for `v > 0` and `e ≥ 0`. -/
private theorem sqrt_mul_div {value energy : Carrier} (positive : lt zero value)
    (nonnegative : le zero energy) :
    mul ((Probability.Analysis.sqrt (NNReal.ofReal value)).val)
        ((Probability.Analysis.sqrt (NNReal.ofReal (div energy value))).val) =
      (Probability.Analysis.sqrt (NNReal.ofReal energy)).val := by
  have quotient := div_nonnegative nonnegative positive.1
  have valueSquare := sqrt_square_real positive.1
  have quotientSquare := sqrt_square_real quotient
  have energySquare := sqrt_square_real nonnegative
  have cancel := mul_div_cancel energy (nonzero_of_positive positive)
  refine eq_of_square_eq
    (left := mul ((Probability.Analysis.sqrt (NNReal.ofReal value)).val)
      ((Probability.Analysis.sqrt (NNReal.ofReal (div energy value))).val))
    (right := (Probability.Analysis.sqrt (NNReal.ofReal energy)).val) ?_ ?_ ?_
  · exact mul_nonnegative (Probability.Analysis.sqrt (NNReal.ofReal value)).property
      (Probability.Analysis.sqrt (NNReal.ofReal (div energy value))).property
  · exact (Probability.Analysis.sqrt (NNReal.ofReal energy)).property
  rw [energySquare]
  generalize (Probability.Analysis.sqrt (NNReal.ofReal value)).val = a at *
  generalize (Probability.Analysis.sqrt (NNReal.ofReal (div energy value))).val = b at *
  generalize div energy value = q at *
  real_grind

/-- Polar's transform sends the disk point to the Box–Muller pair. -/
private theorem transformPoint_diskPoint {draws : Carrier × Carrier}
    (inside : Ico zero one draws.1) : transformPoint (diskPoint draws) = pairPoint draws := by
  have positive : lt zero (sub one draws.1) := by
    have below := inside.2
    real_grind
  have bounded : le (sub one draws.1) one := by
    have above := inside.1
    real_grind
  have squared := congrArg Prod.fst (diskPoint_coordinates inside)
  change radius (diskPoint draws) = sub one draws.1 at squared
  have root := sqrt_mul_div positive (energy_nonnegative positive bounded)
  unfold transformPoint factor
  rw [squared]
  unfold diskPoint pairPoint dilation
  generalize (Probability.Analysis.sqrt (NNReal.ofReal (sub one draws.1))).val = a at *
  generalize (Probability.Analysis.sqrt (NNReal.ofReal (div (mul (selection.ofRat (-2)) (Probability.Analysis.Logarithm.logIntegral (sub one draws.1)))
    (sub one draws.1)))).val = b at *
  generalize (Probability.Analysis.sqrt (NNReal.ofReal (mul (selection.ofRat (-2)) (Probability.Analysis.Logarithm.logIntegral (sub one draws.1))))).val = c at *
  rw [← root]
  apply Prod.ext <;> real_grind

/-- The Box–Muller pair has the standard Normal pair law. -/
@[trust_claim] theorem drawLaw_pairPoint :
    drawLaw.map pairPoint pairPoint_measurable = standardPair :=
  calc
    drawLaw.map pairPoint pairPoint_measurable =
      drawLaw.map (fun draws => transformPoint (diskPoint draws))
        (MeasurableMap.comp transformPoint_measurable diskPoint_measurable) :=
      drawLaw_map_congr _ _ (fun _ inside => (transformPoint_diskPoint inside).symm)
    _ = (drawLaw.map diskPoint diskPoint_measurable).map transformPoint transformPoint_measurable :=
      (Measure.map_comp _ _ _ _ _).symm
    _ = standardPair := by
      rw [drawLaw_diskPoint]
      exact limitingLaw_eq_standardPair

/-- The first Box–Muller coordinate, scaled and shifted, has the Normal law. -/
@[trust_claim] theorem drawLaw_sample (parameters : Normal.Parameters) :
    drawLaw.map (fun draws => Family.Kernel.pointMap (Normal.encode parameters) (pairPoint draws))
        (MeasurableMap.comp (Family.Kernel.pointMap_measurable _) pairPoint_measurable) =
      Normal.kernel parameters :=
  (Measure.map_comp drawLaw pairPoint (Family.Kernel.pointMap (Normal.encode parameters))
      pairPoint_measurable (Family.Kernel.pointMap_measurable _)).symm.trans
    ((congrArg
        (fun measure : Measure (Space.product borel borel) =>
          measure.map (Family.Kernel.pointMap (Normal.encode parameters))
            (Family.Kernel.pointMap_measurable _))
        drawLaw_pairPoint).trans
      (Family.Kernel.standardPair_affine parameters))

end RePPL.Distributions.Normal.Direct.Pair
