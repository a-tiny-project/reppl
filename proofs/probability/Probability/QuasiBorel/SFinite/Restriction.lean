module

public import Probability.QuasiBorel.SFinite.Product
public import Probability.QuasiBorel.SFinite.Iteration.Bounds
public import Probability.Measure.Integral.Lebesgue.Algebra
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

@[expose] public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v w

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}

@[reducible] def AgreeOn (region : Set X.Carrier) (first second : Law X) : Prop :=
  ∀ set, X.toMeasurable.Measurable set → (∀ value, set value → region value) →
    first.val set = second.val set

@[trust_claim] theorem AgreeOn.restrict {region : Set X.Carrier} {first second : Law X}
    (agree : AgreeOn region first second) (measurable : X.toMeasurable.Measurable region) :
    first.val.restrict region = second.val.restrict region := by
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.restrict_apply _ _ @setMeasurable, Measure.restrict_apply _ _ @setMeasurable]
  exact agree (Set.inter set region) (X.toMeasurable.inter setMeasurable measurable)
    (fun _ member => member.2)

@[trust_claim] theorem AgreeOn.lintegral_eq {region : Set X.Carrier} {first second : Law X}
    (agree : AgreeOn region first second) (measurable : X.toMeasurable.Measurable region)
    (test : X.Carrier → ENNReal) (vanishes : ∀ value, ¬region value → test value = ENNReal.zero) :
    lintegral first.val test = lintegral second.val test := by
  have indicator : ennrealIndicator region test = test := by
    funext value
    by_cases member : region value
    · simp [ennrealIndicator, ennrealPiecewise, member]
    · simp [ennrealIndicator, ennrealPiecewise, member, vanishes value member]
  calc
    lintegral first.val test = lintegral (first.val.restrict region) test := by
      conv => lhs; rw [← indicator]
      exact lintegral_indicator first.val region measurable test
    _ = lintegral (second.val.restrict region) test := congrArg (fun law => lintegral law test)
      (agree.restrict measurable)
    _ = lintegral second.val test := by
      conv => rhs; rw [← indicator]
      exact (lintegral_indicator second.val region measurable test).symm

@[trust_claim] theorem AgreeOn.map {region : Set X.Carrier} {target : Set Y.Carrier}
    {first second : Law X} (agree : AgreeOn region first second) (function : Hom X Y)
    (bounded : ∀ value, target (function value) → region value) :
    AgreeOn target (SFinite.map function first) (SFinite.map function second) := by
  intro set measurable included
  rw [map_val, map_val, Measure.map_apply _ _ _ @measurable, Measure.map_apply _ _ _ @measurable]
  exact agree _ (by exact function.toMeasurable @measurable)
    (fun value member => bounded value (included _ member))

@[trust_claim] theorem AgreeOn.bind {region : Set Y.Carrier} (source : Law X)
    (first second : FamilyHom X Y) (agree : ∀ value, AgreeOn region (first value) (second value)) :
    AgreeOn region (SFinite.bind source first) (SFinite.bind source second) := by
  intro set measurable included
  rw [bind_val, bind_val, Measure.bind_apply _ _ @measurable, Measure.bind_apply _ _ @measurable]
  exact lintegral_congr source.val (fun value => agree value set @measurable included)

@[trust_claim] theorem product_apply_set (first : Law X) (second : Law Y)
    {set : Set (Space.product X Y).Carrier}
    (measurable : (Space.product X Y).toMeasurable.Measurable set) :
    (product X Y (first, second)).val set =
      lintegral first.val (fun left => second.val (fun right => set (left, right))) := by
  rw [product_apply, bind_val, Measure.bind_apply _ _ @measurable]
  apply lintegral_congr
  intro value
  change (strength X Y (value, second)).val set = _
  rw [strength_val, Measure.map_apply _ _ _ @measurable]
  rfl

@[trust_claim] theorem AgreeOn.product {leftRegion : Set X.Carrier} {rightRegion : Set Y.Carrier}
    {first first' : Law X} {second second' : Law Y}
    (leftAgree : AgreeOn leftRegion first first') (rightAgree : AgreeOn rightRegion second second')
    (leftMeasurable : X.toMeasurable.Measurable leftRegion) :
    AgreeOn (fun pair : X.Carrier × Y.Carrier => leftRegion pair.1 ∧ rightRegion pair.2)
      (product X Y (first, second)) (product X Y (first', second')) := by
  intro set measurable included
  rw [product_apply_set _ _ @measurable, product_apply_set _ _ @measurable]
  have inner : ∀ value, second.val (fun right => set (value, right)) =
      second'.val (fun right => set (value, right)) := fun value =>
    rightAgree _ (by exact (Space.pairLeft X Y value).toMeasurable @measurable)
      (fun right member => (included (value, right) member).2)
  refine (lintegral_congr first.val inner).trans ?_
  apply leftAgree.lintegral_eq leftMeasurable
  intro value outside
  have empty : (fun right => set (value, right)) = Set.empty := by
    funext right
    exact propext ⟨fun member => (outside (included (value, right) member).1).elim, False.elim⟩
  rw [empty, Measure.empty_apply]

end

end Probability.QuasiBorel.SFinite
