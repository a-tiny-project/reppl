module

public import RePPL.Ch.Syntax.Shape
public import Probability.Measure.Kernel.Composition
import RePPL.Ch.Syntax.Notation
public import Probability.Inference.ExtendedTarget
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Lanes

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference Probability.Analysis

variable (count : Nat) [NeZero count]

/-- The lanes of a one-axis index, in enumeration order. -/
@[trust_claim] def indexLanes : Lanes (Syntax.Type.Shape.Index [count]) where
  list := Syntax.Type.Shape.enumerate [count]
  enumeration := ⟨Syntax.Shape.enumerate_nodup [count], Syntax.Type.Shape.mem_enumerate [count]⟩
  nonempty := List.ne_nil_of_length_pos (by
    rw [show (Syntax.Type.Shape.enumerate [count]).length = count by
        simp [Syntax.Type.Shape.enumerate, List.map_const']]
    exact Nat.pos_of_neZero count)

/-- The weights read as a population of unit draws. -/
@[trust_claim] def weightDraws (weights : Syntax.Type.Shape.Index [count] → NNReal) :
    Syntax.Type.Shape.Index [count] → Unit × NNReal :=
  fun lane => ((), weights lane)

omit [NeZero count] in
@[trust_claim] theorem weightDraws_measurable :
    MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index [count] => nonnegativeBorel)
      (populationSpace (Syntax.Type.Shape.Index [count]) (Space.discrete Unit))
      (weightDraws count) :=
  Space.pi_measurable fun lane =>
    Space.pair_measurable (MeasurableMap.constant _ _ ())
      (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index [count] => nonnegativeBorel)
        lane)

/-- The uniform law over the lanes: the draw at total weight zero. -/
@[trust_claim] noncomputable def uniformLanes :
    Kernel (populationSpace (Syntax.Type.Shape.Index [count]) (Space.discrete Unit))
      (Space.discrete (Syntax.Type.Shape.Index [count])) :=
  Kernel.const _ (categorical (indexLanes count).list fun _ => NNReal.one)

@[trust_claim] theorem uniformLanes_markov
    (draws : Syntax.Type.Shape.Index [count] → Unit × NNReal) :
    Measure.IsProbability (uniformLanes count draws) := by
  rw [uniformLanes, Kernel.const_apply]
  refine categorical_isProbability _ ?_
  cases listed : (indexLanes count).list with
  | nil => exact absurd listed (indexLanes count).nonempty
  | cons _ _ =>
      intro total
      exact NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp total).1

/-- The categorical draw of a lane from its weights: categorical in the weights,
and uniform at total weight zero. -/
@[trust_claim] noncomputable def laneDraw :
    Kernel (Space.pi fun _ : Syntax.Type.Shape.Index [count] => nonnegativeBorel)
      (Space.discrete (Syntax.Type.Shape.Index [count])) :=
  (laneLaw (indexLanes count) (Space.discrete Unit) (uniformLanes count)).precomp
    (weightDraws count) (weightDraws_measurable count)

@[trust_claim] theorem laneDraw_apply (weights : Syntax.Type.Shape.Index [count] → NNReal) :
    laneDraw count weights =
      laneLaw (indexLanes count) (Space.discrete Unit) (uniformLanes count)
        (weightDraws count weights) :=
  Kernel.precomp_apply _ _ _ _

@[trust_claim] theorem laneDraw_markov (weights : Syntax.Type.Shape.Index [count] → NNReal) :
    Measure.IsProbability (laneDraw count weights) := by
  rw [laneDraw_apply]
  exact laneLaw_markov _ _ (uniformLanes_markov count) _

/-- The total weight of the lanes. -/
@[trust_claim] noncomputable def laneTotal (weights : Syntax.Type.Shape.Index [count] → NNReal) :
    NNReal :=
  NNReal.additiveLaws.listSum ((indexLanes count).list.map weights)

@[trust_claim] theorem totalWeight_weightDraws
    (weights : Syntax.Type.Shape.Index [count] → NNReal) :
    totalWeight (indexLanes count) (weightDraws count weights) = laneTotal count weights :=
  rfl

/-- At positive total weight the draw is the categorical law of the weights.

There are `count` lanes, represented by the indices of a one-axis tensor,
and `NeZero count` requires at least one. `weights` assigns each lane a finite
nonnegative real weight (`NNReal`). `laneTotal` sums those weights. The
`positive` premise says this sum is nonzero, which is equivalent to positivity
for nonnegative weights. The equality identifies the measure returned by
`laneDraw` with the law assigning each lane its weight divided by the total.
`indexLanes` lists each lane exactly once. -/
@[trust_claim] theorem laneDraw_positive (weights : Syntax.Type.Shape.Index [count] → NNReal)
    (positive : laneTotal count weights ≠ NNReal.zero) :
    laneDraw count weights = categorical (indexLanes count).list weights := by
  rw [laneDraw_apply]
  exact laneLaw_positive _ _ _ _ positive

/-- At total weight zero the draw is uniform over the lanes.

The `count` lanes are the indices of a one-axis tensor, with `NeZero count`
requiring at least one lane. `weights` assigns finite nonnegative real weights
(`NNReal`), and the `zero` premise states that their sum `laneTotal` is zero.
`laneDraw` then uses the categorical law with weight one at every lane, so each
has probability `1 / count`. This is the specified fallback for zero total,
rather than a normalization of the all-zero measure. -/
@[trust_claim] theorem laneDraw_zero (weights : Syntax.Type.Shape.Index [count] → NNReal)
    (zero : laneTotal count weights = NNReal.zero) :
    laneDraw count weights = categorical (indexLanes count).list fun _ => NNReal.one := by
  rw [laneDraw_apply]
  unfold laneLaw
  rw [Kernel.piecewise_apply_of_mem _ _ _ _ (weightDraws count weights)
      ((zeroTotal_iff (indexLanes count) (weightDraws count weights)).mpr zero)]
  rfl

end RePPL.Ch.Carrier.Lanes
