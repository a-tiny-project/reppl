module

public import Probability.QuasiBorel.SFinite.Counting
public import Probability.QuasiBorel.SFinite.Weight
public import Probability.QuasiBorel.SFinite.Product.Marginal
public import Probability.QuasiBorel.Sum
meta import Trust.Claim

set_option autoImplicit false

/-!
# Weighted couplings of s-finite laws

A pushforward keeps total mass, so two s-finite laws of different masses have
no joint law with them as marginals. A weighted coupling is a law on outcomes
that carry one weight per side instead. An outcome is a coupled payload, which
reads a point and a weight for each side, or one side's point alone.

A side's law is its payload points scaled by its payload weights, plus its own
one-sided points; the other side's one-sided points contribute nothing. It is
the Kleisli extension of one kernel on outcomes, so it is a morphism of laws,
it commutes with zero, scaling and countable sums, and it carries a bind whose
continuation projects sidewise.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v w x y z t

/-- How a coupled payload reads each side's point and weight. -/
structure Payload (pairs : Space.{0, u} realSource) (left : Space.{0, v} realSource)
    (right : Space.{0, w} realSource) where
  first : Hom pairs left
  second : Hom pairs right
  leftWeight : Hom pairs weightSpace
  rightWeight : Hom pairs weightSpace

/-- Outcomes of a weighted coupling: a coupled payload, a left point alone, or
a right point alone. -/
abbrev Weighted (pairs : Space.{0, u} realSource) (left : Space.{0, v} realSource)
    (right : Space.{0, w} realSource) : Space realSource :=
  Space.sum pairs (Space.sum left right)

namespace Weighted

variable {pairs : Space.{0, u} realSource} {left : Space.{0, v} realSource}
  {right : Space.{0, w} realSource}

/-- A coupled payload as an outcome. -/
@[expose] def coupled : Hom pairs (Weighted pairs left right) :=
  Space.inl pairs (Space.sum left right)

/-- A left point alone as an outcome. -/
@[expose] def leftOnly : Hom left (Weighted pairs left right) :=
  Hom.comp (Space.inr pairs (Space.sum left right)) (Space.inl left right)

/-- A right point alone as an outcome. -/
@[expose] def rightOnly : Hom right (Weighted pairs left right) :=
  Hom.comp (Space.inr pairs (Space.sum left right)) (Space.inr left right)

end Weighted

namespace Payload

variable {pairs : Space.{0, u} realSource} {left : Space.{0, v} realSource}
  {right : Space.{0, w} realSource} (payload : Payload pairs left right)

/-- An outcome's left weight: its payload's, one for a left point alone, and
zero for a right point alone. -/
@[expose] noncomputable def leftWeightAt : Hom (Weighted pairs left right) weightSpace :=
  Space.copair payload.leftWeight
    (Space.copair (Hom.constant left weightSpace ENNReal.one)
      (Hom.constant right weightSpace ENNReal.zero))

/-- An outcome's right weight: its payload's, zero for a left point alone, and
one for a right point alone. -/
@[expose] noncomputable def rightWeightAt : Hom (Weighted pairs left right) weightSpace :=
  Space.copair payload.rightWeight
    (Space.copair (Hom.constant left weightSpace ENNReal.zero)
      (Hom.constant right weightSpace ENNReal.one))

/-- An outcome's left point as a law: the Dirac law at its payload's or its own
left point, and the zero law at a right point alone. -/
@[expose] noncomputable def leftPoint : Hom (Weighted pairs left right) (object left) :=
  Space.copair (Hom.comp (unit left) payload.first)
    (Space.copair (unit left) (Hom.constant right (object left) (zero left)))

/-- An outcome's right point as a law: the Dirac law at its payload's or its own
right point, and the zero law at a left point alone. -/
@[expose] noncomputable def rightPoint : Hom (Weighted pairs left right) (object right) :=
  Space.copair (Hom.comp (unit right) payload.second)
    (Space.copair (Hom.constant left (object right) (zero right)) (unit right))

/-- An outcome's contribution to the left law: its left point scaled by its
left weight. -/
@[expose] noncomputable def leftKernel : Hom (Weighted pairs left right) (object left) :=
  Hom.comp (scale left) (Space.pair payload.leftWeightAt payload.leftPoint)

/-- An outcome's contribution to the right law: its right point scaled by its
right weight. -/
@[expose] noncomputable def rightKernel : Hom (Weighted pairs left right) (object right) :=
  Hom.comp (scale right) (Space.pair payload.rightWeightAt payload.rightPoint)

/-- The left law of a weighted coupling. -/
@[expose] noncomputable def leftLaw : Hom (object (Weighted pairs left right)) (object left) :=
  extend payload.leftKernel

/-- The right law of a weighted coupling. -/
@[expose] noncomputable def rightLaw : Hom (object (Weighted pairs left right)) (object right) :=
  extend payload.rightKernel

@[trust_claim] theorem leftLaw_apply (law : Law (Weighted pairs left right)) :
    payload.leftLaw law = bind law payload.leftKernel := rfl

@[trust_claim] theorem rightLaw_apply (law : Law (Weighted pairs left right)) :
    payload.rightLaw law = bind law payload.rightKernel := rfl

@[trust_claim] theorem leftKernel_coupled (point : pairs.Carrier) :
    payload.leftKernel (Sum.inl point) =
      scale left (payload.leftWeight point, pure left (payload.first point)) := rfl

@[trust_claim] theorem leftKernel_leftOnly (point : left.Carrier) :
    payload.leftKernel (Sum.inr (Sum.inl point)) = pure left point :=
  scale_one (pure left point)

@[trust_claim] theorem leftKernel_rightOnly (point : right.Carrier) :
    payload.leftKernel (Sum.inr (Sum.inr point)) = zero left :=
  scale_zero (zero left)

@[trust_claim] theorem rightKernel_coupled (point : pairs.Carrier) :
    payload.rightKernel (Sum.inl point) =
      scale right (payload.rightWeight point, pure right (payload.second point)) := rfl

@[trust_claim] theorem rightKernel_leftOnly (point : left.Carrier) :
    payload.rightKernel (Sum.inr (Sum.inl point)) = zero right :=
  scale_zero (zero right)

@[trust_claim] theorem rightKernel_rightOnly (point : right.Carrier) :
    payload.rightKernel (Sum.inr (Sum.inr point)) = pure right point :=
  scale_one (pure right point)

/-- An outcome's left point has mass one wherever its left weight can be
nonzero, so scaling by the weight already accounts for the point's mass. -/
@[trust_claim] theorem leftWeightAt_mul_mass (outcome : (Weighted pairs left right).Carrier) :
    ENNReal.mul (payload.leftWeightAt outcome) (mass left (payload.leftPoint outcome)) =
      payload.leftWeightAt outcome := by
  rcases outcome with point | point | point
  · exact (congrArg (ENNReal.mul _) (mass_pure (payload.first point))).trans (ENNReal.mul_one _)
  · exact (congrArg (ENNReal.mul _) (mass_pure point)).trans (ENNReal.mul_one _)
  · exact ENNReal.zero_mul _

/-- An outcome's right point has mass one wherever its right weight can be
nonzero. -/
@[trust_claim] theorem rightWeightAt_mul_mass (outcome : (Weighted pairs left right).Carrier) :
    ENNReal.mul (payload.rightWeightAt outcome) (mass right (payload.rightPoint outcome)) =
      payload.rightWeightAt outcome := by
  rcases outcome with point | point | point
  · exact (congrArg (ENNReal.mul _) (mass_pure (payload.second point))).trans (ENNReal.mul_one _)
  · exact ENNReal.zero_mul _
  · exact (congrArg (ENNReal.mul _) (mass_pure point)).trans (ENNReal.mul_one _)

@[trust_claim] theorem mass_leftKernel (outcome : (Weighted pairs left right).Carrier) :
    mass left (payload.leftKernel outcome) = payload.leftWeightAt outcome :=
  (mass_scale (payload.leftWeightAt outcome) (payload.leftPoint outcome)).trans
    (payload.leftWeightAt_mul_mass outcome)

@[trust_claim] theorem mass_rightKernel (outcome : (Weighted pairs left right).Carrier) :
    mass right (payload.rightKernel outcome) = payload.rightWeightAt outcome :=
  (mass_scale (payload.rightWeightAt outcome) (payload.rightPoint outcome)).trans
    (payload.rightWeightAt_mul_mass outcome)

/-- The left law's mass integrates the left weights. -/
@[trust_claim] theorem mass_leftLaw (law : Law (Weighted pairs left right)) :
    mass left (payload.leftLaw law) = lintegral law.val payload.leftWeightAt :=
  (mass_bind law payload.leftKernel).trans
    (lintegral_congr law.val fun outcome => payload.mass_leftKernel outcome)

/-- The right law's mass integrates the right weights. -/
@[trust_claim] theorem mass_rightLaw (law : Law (Weighted pairs left right)) :
    mass right (payload.rightLaw law) = lintegral law.val payload.rightWeightAt :=
  (mass_bind law payload.rightKernel).trans
    (lintegral_congr law.val fun outcome => payload.mass_rightKernel outcome)

/-- Coupled payloads contribute their left points reweighted by their left
weights. -/
@[trust_claim] theorem leftLaw_coupled (law : Law pairs) :
    payload.leftLaw (map Weighted.coupled law) = map payload.first (weight payload.leftWeight law) := by
  rw [leftLaw_apply, bind_map, weight_apply, map_bind]
  apply congrArg (bind law)
  apply Hom.ext
  intro point
  change scale left (payload.leftWeight point, pure left (payload.first point)) =
    map payload.first (scale pairs (payload.leftWeight point, pure pairs point))
  rw [scale_natural, map_pure]

/-- Coupled payloads contribute their right points reweighted by their right
weights. -/
@[trust_claim] theorem rightLaw_coupled (law : Law pairs) :
    payload.rightLaw (map Weighted.coupled law) =
      map payload.second (weight payload.rightWeight law) := by
  rw [rightLaw_apply, bind_map, weight_apply, map_bind]
  apply congrArg (bind law)
  apply Hom.ext
  intro point
  change scale right (payload.rightWeight point, pure right (payload.second point)) =
    map payload.second (scale pairs (payload.rightWeight point, pure pairs point))
  rw [scale_natural, map_pure]

/-- Left points alone make up their own law on the left. -/
@[trust_claim] theorem leftLaw_leftOnly (law : Law left) :
    payload.leftLaw (map (Weighted.leftOnly (pairs := pairs) (right := right)) law) = law := by
  rw [leftLaw_apply, bind_map]
  have equal : Hom.comp payload.leftKernel (Weighted.leftOnly (pairs := pairs) (right := right)) =
      unit left :=
    Hom.ext fun point => payload.leftKernel_leftOnly point
  rw [equal, bind_unit]

/-- Right points alone contribute nothing on the left. -/
@[trust_claim] theorem leftLaw_rightOnly (law : Law right) :
    payload.leftLaw (map (Weighted.rightOnly (pairs := pairs) (left := left)) law) = zero left := by
  rw [leftLaw_apply, bind_map]
  have equal : Hom.comp payload.leftKernel (Weighted.rightOnly (pairs := pairs) (left := left)) =
      Hom.constant right (object left) (zero left) :=
    Hom.ext fun point => payload.leftKernel_rightOnly point
  rw [equal, bind_zero]

/-- Left points alone contribute nothing on the right. -/
@[trust_claim] theorem rightLaw_leftOnly (law : Law left) :
    payload.rightLaw (map (Weighted.leftOnly (pairs := pairs) (right := right)) law) =
      zero right := by
  rw [rightLaw_apply, bind_map]
  have equal : Hom.comp payload.rightKernel (Weighted.leftOnly (pairs := pairs) (right := right)) =
      Hom.constant left (object right) (zero right) :=
    Hom.ext fun point => payload.rightKernel_leftOnly point
  rw [equal, bind_zero]

/-- Right points alone make up their own law on the right. -/
@[trust_claim] theorem rightLaw_rightOnly (law : Law right) :
    payload.rightLaw (map (Weighted.rightOnly (pairs := pairs) (left := left)) law) = law := by
  rw [rightLaw_apply, bind_map]
  have equal : Hom.comp payload.rightKernel (Weighted.rightOnly (pairs := pairs) (left := left)) =
      unit right :=
    Hom.ext fun point => payload.rightKernel_rightOnly point
  rw [equal, bind_unit]

@[trust_claim] theorem leftLaw_zero :
    payload.leftLaw (zero (Weighted pairs left right)) = zero left :=
  zero_bind payload.leftKernel

@[trust_claim] theorem rightLaw_zero :
    payload.rightLaw (zero (Weighted pairs left right)) = zero right :=
  zero_bind payload.rightKernel

@[trust_claim] theorem leftLaw_scale (factor : ENNReal) (law : Law (Weighted pairs left right)) :
    payload.leftLaw (scale (Weighted pairs left right) (factor, law)) =
      scale left (factor, payload.leftLaw law) :=
  (scale_bind factor law payload.leftKernel).symm

@[trust_claim] theorem rightLaw_scale (factor : ENNReal) (law : Law (Weighted pairs left right)) :
    payload.rightLaw (scale (Weighted pairs left right) (factor, law)) =
      scale right (factor, payload.rightLaw law) :=
  (scale_bind factor law payload.rightKernel).symm

@[trust_claim] theorem leftLaw_sum (laws : Nat → Law (Weighted pairs left right)) :
    payload.leftLaw (Law.sum laws) = Law.sum (fun index => payload.leftLaw (laws index)) := by
  apply Law.ext
  change (Law.sum laws).val.bind (toKernel payload.leftKernel) =
    Measure.sum (fun index => (laws index).val.bind (toKernel payload.leftKernel))
  rw [Law.sum_val, Measure.bind_sum_left]

@[trust_claim] theorem rightLaw_sum (laws : Nat → Law (Weighted pairs left right)) :
    payload.rightLaw (Law.sum laws) = Law.sum (fun index => payload.rightLaw (laws index)) := by
  apply Law.ext
  change (Law.sum laws).val.bind (toKernel payload.rightKernel) =
    Measure.sum (fun index => (laws index).val.bind (toKernel payload.rightKernel))
  rw [Law.sum_val, Measure.bind_sum_left]

section Bind

variable {pairs' : Space.{0, x} realSource} {left' : Space.{0, y} realSource}
  {right' : Space.{0, z} realSource} (payload' : Payload pairs' left' right')

/-- The left law of a bind is the left law bound against one left
continuation, when each outcome's continuation has as its left law that
outcome's left kernel bound against the same continuation. -/
@[trust_claim] theorem leftLaw_bind (law : Law (Weighted pairs left right))
    (kernel : Hom (Weighted pairs left right) (object (Weighted pairs' left' right')))
    (next : Hom left (object left'))
    (step : ∀ outcome, payload'.leftLaw (kernel outcome) = bind (payload.leftKernel outcome) next) :
    payload'.leftLaw (bind law kernel) = bind (payload.leftLaw law) next := by
  rw [leftLaw_apply, leftLaw_apply, bind_assoc, bind_assoc]
  exact bind_congr rfl step

/-- The right law of a bind is the right law bound against one right
continuation, when each outcome's continuation has as its right law that
outcome's right kernel bound against the same continuation. -/
@[trust_claim] theorem rightLaw_bind (law : Law (Weighted pairs left right))
    (kernel : Hom (Weighted pairs left right) (object (Weighted pairs' left' right')))
    (next : Hom right (object right'))
    (step : ∀ outcome,
      payload'.rightLaw (kernel outcome) = bind (payload.rightKernel outcome) next) :
    payload'.rightLaw (bind law kernel) = bind (payload.rightLaw law) next := by
  rw [rightLaw_apply, rightLaw_apply, bind_assoc, bind_assoc]
  exact bind_congr rfl step

/-- The contextual form of `leftLaw_bind`, as an equation of morphisms. -/
@[trust_claim] theorem leftLaw_bindContext {context : Space.{0, t} realSource}
    (laws : Hom context (object (Weighted pairs left right)))
    (kernel : Hom (Space.product context (Weighted pairs left right))
      (object (Weighted pairs' left' right')))
    (next : Hom (Space.product context left) (object left'))
    (step : ∀ point outcome, payload'.leftLaw (kernel (point, outcome)) =
      bind (payload.leftKernel outcome) (Space.curry next point)) :
    Hom.comp payload'.leftLaw (bindContext laws kernel) =
      bindContext (Hom.comp payload.leftLaw laws) next := by
  apply Hom.ext
  intro point
  change payload'.leftLaw (bindContext laws kernel point) =
    bindContext (Hom.comp payload.leftLaw laws) next point
  rw [bindContext_apply, bindContext_apply]
  exact payload.leftLaw_bind payload' (laws point) (Space.curry kernel point)
    (Space.curry next point) (step point)

/-- The contextual form of `rightLaw_bind`, as an equation of morphisms. -/
@[trust_claim] theorem rightLaw_bindContext {context : Space.{0, t} realSource}
    (laws : Hom context (object (Weighted pairs left right)))
    (kernel : Hom (Space.product context (Weighted pairs left right))
      (object (Weighted pairs' left' right')))
    (next : Hom (Space.product context right) (object right'))
    (step : ∀ point outcome, payload'.rightLaw (kernel (point, outcome)) =
      bind (payload.rightKernel outcome) (Space.curry next point)) :
    Hom.comp payload'.rightLaw (bindContext laws kernel) =
      bindContext (Hom.comp payload.rightLaw laws) next := by
  apply Hom.ext
  intro point
  change payload'.rightLaw (bindContext laws kernel point) =
    bindContext (Hom.comp payload.rightLaw laws) next point
  rw [bindContext_apply, bindContext_apply]
  exact payload.rightLaw_bind payload' (laws point) (Space.curry kernel point)
    (Space.curry next point) (step point)

end Bind

end Payload

/-! ### Why one weight per side

`score a` and `score b` mean `a·δ()` and `b·δ()`. A joint law has marginals of
one mass, so at `a = 1` and `b = 2` no joint law couples them. One coupled
payload carrying both weights does. -/

/-- The two marginals of a joint law have one mass. -/
@[trust_claim] theorem mass_first_eq_mass_second {left : Space.{0, v} realSource}
    {right : Space.{0, w} realSource} (joint : Law (Space.product left right)) :
    mass left (map (Space.first left right) joint) =
      mass right (map (Space.second left right) joint) := by
  rw [mass_map, mass_map]

/-- No joint law has the laws of `score 1` and `score 2` as its marginals. -/
@[trust_claim] theorem no_joint_scores :
    ¬ ∃ joint : Law (Space.product (Space.terminal realSource) (Space.terminal realSource)),
      map (Space.first _ _) joint = scale (Space.terminal realSource) (ENNReal.one, pure _ ()) ∧
        map (Space.second _ _) joint = scale (Space.terminal realSource)
          (ENNReal.add ENNReal.one ENNReal.one, pure _ ()) := by
  rintro ⟨joint, first, second⟩
  have equal := mass_first_eq_mass_second joint
  rw [first, second, mass_scale, mass_scale, mass_pure, ENNReal.mul_one, ENNReal.mul_one] at equal
  have collapse : ENNReal.sub (ENNReal.add ENNReal.one ENNReal.one) ENNReal.one = ENNReal.one :=
    ENNReal.add_sub_cancel_right (by exact True.intro)
  rw [← equal, ENNReal.sub_self] at collapse
  exact ENNReal.one_ne_zero collapse.symm

/-- Payloads of two scores on the point: the pair of weights. -/
@[expose] def Payload.scores :
    Payload (Space.product weightSpace weightSpace) (Space.terminal realSource)
      (Space.terminal realSource) where
  first := Space.terminate _
  second := Space.terminate _
  leftWeight := Space.first weightSpace weightSpace
  rightWeight := Space.second weightSpace weightSpace

/-- One payload carrying both weights couples `score a` with `score b`, at any
weights, `1` and `2` included. -/
@[trust_claim] theorem scores_coupled (first second : ENNReal) :
    Payload.scores.leftLaw (pure _ (Sum.inl (first, second))) =
        scale (Space.terminal realSource) (first, pure _ ()) ∧
      Payload.scores.rightLaw (pure _ (Sum.inl (first, second))) =
        scale (Space.terminal realSource) (second, pure _ ()) :=
  ⟨(Payload.scores.leftLaw_apply _).trans (pure_bind _ _),
    (Payload.scores.rightLaw_apply _).trans (pure_bind _ _)⟩

end

end Probability.QuasiBorel.SFinite
