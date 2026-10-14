import RePPL.Ch.Shape
import Problib.Measure.Kernel.Composition
import RePPL.Ch.TypeNotation
import Problib.Inference.ExtendedTarget
import Trust.Claim

/-! # The categorical draw over lanes

`Code.categorical weights` draws a lane of a one-axis index from nonnegative
weights, one per lane. Its law is the categorical law of the weights, each lane
carrying its share `w_i / Σ w`. When every weight is zero there are no shares,
and the draw is uniform over the lanes. Resampling in SMC needs exactly this
law, and it is the law `ancestorDraw` had when it was a normalized scored
superposition.

The law is Problib's `laneLaw` at the lanes of `[count]`, with the uniform
fallback, read at the population whose weights are the draw's weights
(`laneDraw`). The lanes must exist: an empty index carries no probability law,
so the primitive asks `NeZero count`.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference Problib.Analysis

variable (count : Nat) [NeZero count]

/-- The lanes of a one-axis index, in enumeration order. -/
@[trust_claim] def indexLanes : Lanes (Shape.Index [count]) where
  list := Shape.enumerate [count]
  enumeration := ⟨enumerate_nodup [count], Shape.mem_enumerate [count]⟩
  nonempty := List.ne_nil_of_length_pos (by
    rw [show (Shape.enumerate [count]).length = count by simp [Shape.enumerate, List.map_const']]
    exact Nat.pos_of_neZero count)

/-- The weights read as a population of unit draws. -/
@[trust_claim] def weightDraws (weights : Shape.Index [count] → NNReal) :
    Shape.Index [count] → Unit × NNReal :=
  fun lane => ((), weights lane)

omit [NeZero count] in
@[trust_claim] theorem weightDraws_measurable :
    MeasurableMap (Space.pi fun _ : Shape.Index [count] => weightSpace)
      (populationSpace (Shape.Index [count]) (Space.discrete Unit)) (weightDraws count) :=
  Space.pi_measurable fun lane =>
    Space.pair_measurable (MeasurableMap.constant _ _ ())
      (Space.coordinate_measurable (fun _ : Shape.Index [count] => weightSpace) lane)

/-- The uniform law over the lanes: the draw at total weight zero. -/
@[trust_claim] noncomputable def uniformLanes :
    Kernel (populationSpace (Shape.Index [count]) (Space.discrete Unit))
      (Space.discrete (Shape.Index [count])) :=
  Kernel.const _ (categorical (indexLanes count).list fun _ => NNReal.one)

@[trust_claim] theorem uniformLanes_markov (draws : Shape.Index [count] → Unit × NNReal) :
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
    Kernel (Space.pi fun _ : Shape.Index [count] => weightSpace)
      (Space.discrete (Shape.Index [count])) :=
  (laneLaw (indexLanes count) (Space.discrete Unit) (uniformLanes count)).precomp
    (weightDraws count) (weightDraws_measurable count)

@[trust_claim] theorem laneDraw_apply (weights : Shape.Index [count] → NNReal) :
    laneDraw count weights =
      laneLaw (indexLanes count) (Space.discrete Unit) (uniformLanes count)
        (weightDraws count weights) :=
  Kernel.precomp_apply _ _ _ _

@[trust_claim] theorem laneDraw_markov (weights : Shape.Index [count] → NNReal) :
    Measure.IsProbability (laneDraw count weights) := by
  rw [laneDraw_apply]
  exact laneLaw_markov _ _ (uniformLanes_markov count) _

/-- The total weight of the lanes. -/
@[trust_claim] noncomputable def laneTotal (weights : Shape.Index [count] → NNReal) : NNReal :=
  NNReal.additiveLaws.listSum ((indexLanes count).list.map weights)

@[trust_claim] theorem totalWeight_weightDraws (weights : Shape.Index [count] → NNReal) :
    totalWeight (indexLanes count) (weightDraws count weights) = laneTotal count weights :=
  rfl

/-- At positive total weight the draw is the categorical law of the weights. -/
@[trust_claim] theorem laneDraw_positive (weights : Shape.Index [count] → NNReal)
    (positive : laneTotal count weights ≠ NNReal.zero) :
    laneDraw count weights = categorical (indexLanes count).list weights := by
  rw [laneDraw_apply]
  exact laneLaw_positive _ _ _ _ positive

/-- At total weight zero the draw is uniform over the lanes. -/
@[trust_claim] theorem laneDraw_zero (weights : Shape.Index [count] → NNReal)
    (zero : laneTotal count weights = NNReal.zero) :
    laneDraw count weights = categorical (indexLanes count).list fun _ => NNReal.one := by
  rw [laneDraw_apply]
  unfold laneLaw
  rw [Kernel.piecewise_apply_of_mem _ _ _ _ (weightDraws count weights)
    ((zeroTotal_iff (indexLanes count) (weightDraws count weights)).mpr zero)]
  rfl

end RePPL.Ch.Semantics
