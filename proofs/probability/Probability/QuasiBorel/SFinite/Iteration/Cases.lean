module

public import Probability.QuasiBorel.SFinite.Iteration
public import Probability.QuasiBorel.SFinite.Glue
meta import Trust.Claim

/-!
# Case assembly of positive readings

A positive reading on a measurable region's subspace and one on its
complement's subspace glue into a positive reading on the whole space, depth by
depth, as `Hom.cases` glues morphisms (`cases`). Every field is checked point
by point on the side the point lies on. With the empty reading off the region
it is the zero extension (`extendZero`) that a bind's continuation needs when
it is read only on the region its source reaches.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v w z

namespace PositiveMap

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}
  {U : Space.{0, w} realSource} {V : Space.{0, z} realSource}
  {region : Set U.Carrier}

/-- Case assembly at every depth: each point reads the side its region puts it
on. -/
@[expose] noncomputable def cases (measurable : U.toMeasurable.Measurable region)
    (inside : PositiveMap X Y (U.subtype region) V)
    (outside : PositiveMap X Y (U.subtype (Set.complement region)) V) :
    PositiveMap X Y U V where
  operator := fun f => Hom.cases measurable (inside.operator f) (outside.operator f)
  monotone := by
    intro f g below point A measurableA
    by_cases member : region point
    · rw [Hom.cases_inside measurable _ _ point member,
        Hom.cases_inside measurable _ _ point member]
      exact inside.monotone f g below _ A @measurableA
    · rw [Hom.cases_outside measurable _ _ point member,
        Hom.cases_outside measurable _ _ point member]
      exact outside.monotone f g below _ A @measurableA
  action := fun d n => Hom.cases measurable (inside.action d n) (outside.action d n)
  causal := by intro d e n h; rw [inside.causal d e n h, outside.causal d e n h]
  prefix_eq := by
    intro d n
    apply Hom.ext
    intro point
    apply Law.ext
    apply Measure.ext
    intro A measurableA
    rw [prefix_apply _ (n+1) point @measurableA]
    by_cases member : region point
    · have equal := congrArg (fun f : FamilyHom (U.subtype region) V => (f ⟨point, member⟩).val A)
        (inside.prefix_eq d n)
      rw [prefix_apply (inside.action d) (n+1) ⟨point, member⟩ @measurableA] at equal
      rw [Hom.cases_inside measurable _ _ point member]
      refine equal.trans ?_
      simp only [Hom.cases_inside measurable _ _ point member]
    · have equal := congrArg
        (fun f : FamilyHom (U.subtype (Set.complement region)) V => (f ⟨point, member⟩).val A)
        (outside.prefix_eq d n)
      rw [prefix_apply (outside.action d) (n+1) ⟨point, member⟩ @measurableA] at equal
      rw [Hom.cases_outside measurable _ _ point member]
      refine equal.trans ?_
      simp only [Hom.cases_outside measurable _ _ point member]
  continuous := by
    intro d point A measurableA
    by_cases member : region point
    · simp only [Hom.cases_inside measurable _ _ point member]
      exact inside.continuous d _ A @measurableA
    · simp only [Hom.cases_outside measurable _ _ point member]
      exact outside.continuous d _ A @measurableA

@[trust_claim] theorem cases_inside (measurable : U.toMeasurable.Measurable region)
    (inside : PositiveMap X Y (U.subtype region) V)
    (outside : PositiveMap X Y (U.subtype (Set.complement region)) V)
    (f : FamilyHom X Y) (point : U.Carrier) (member : region point) :
    (cases measurable inside outside).operator f point = inside.operator f ⟨point, member⟩ :=
  Hom.cases_inside measurable _ _ point member

@[trust_claim] theorem cases_outside (measurable : U.toMeasurable.Measurable region)
    (inside : PositiveMap X Y (U.subtype region) V)
    (outside : PositiveMap X Y (U.subtype (Set.complement region)) V)
    (f : FamilyHom X Y) (point : U.Carrier) (nonmember : ¬region point) :
    (cases measurable inside outside).operator f point =
      outside.operator f ⟨point, nonmember⟩ :=
  Hom.cases_outside measurable _ _ point nonmember

/-- A reading on a measurable region, extended by the empty law off it. -/
@[expose] noncomputable def extendZero (measurable : U.toMeasurable.Measurable region)
    (inside : PositiveMap X Y (U.subtype region) V) : PositiveMap X Y U V :=
  cases measurable inside (constant X Y (zeroFamily _ V))

@[trust_claim] theorem extendZero_inside (measurable : U.toMeasurable.Measurable region)
    (inside : PositiveMap X Y (U.subtype region) V) (f : FamilyHom X Y) (point : U.Carrier)
    (member : region point) :
    (extendZero measurable inside).operator f point = inside.operator f ⟨point, member⟩ :=
  cases_inside measurable inside _ f point member

@[trust_claim] theorem extendZero_outside (measurable : U.toMeasurable.Measurable region)
    (inside : PositiveMap X Y (U.subtype region) V) (f : FamilyHom X Y) (point : U.Carrier)
    (nonmember : ¬region point) :
    (extendZero measurable inside).operator f point = zero V :=
  cases_outside measurable inside _ f point nonmember

/-- A bind whose continuation is read on a measurable region and zero off it
reads, at each approximant, the glue of the source with the continuation. -/
@[trust_claim] theorem bindContext_extendZero_operator {W : Space.{0, w} realSource}
    (F : PositiveMap X Y U V) {region : Set (Space.product U V).Carrier}
    (measurable : (Space.product U V).toMeasurable.Measurable region)
    (continuation : PositiveMap X Y ((Space.product U V).subtype region) W)
    (f : FamilyHom X Y) :
    (F.bindContext (extendZero measurable continuation)).operator f =
      glue (F.operator f) measurable (continuation.operator f) := by
  rw [bindContext_operator]
  rfl

/-- Two such binds agree at two points where their sources agree, when each
source puts no mass off its region there and the continuations agree wherever
both regions hold. -/
@[trust_claim] theorem bindContext_extendZero_congr_at {X' : Space.{0, u} realSource}
    {U' : Space.{0, w} realSource} {W : Space.{0, w} realSource}
    (F : PositiveMap X Y U V) (F' : PositiveMap X' Y U' V)
    {region : Set (Space.product U V).Carrier} {region' : Set (Space.product U' V).Carrier}
    (measurable : (Space.product U V).toMeasurable.Measurable region)
    (measurable' : (Space.product U' V).toMeasurable.Measurable region')
    (continuation : PositiveMap X Y ((Space.product U V).subtype region) W)
    (continuation' : PositiveMap X' Y ((Space.product U' V).subtype region') W)
    (f : FamilyHom X Y) (f' : FamilyHom X' Y) {point : U.Carrier} {point' : U'.Carrier}
    (sources : F.operator f point = F'.operator f' point')
    (safeHere : safe (F.operator f) region point) (safeThere : safe (F'.operator f') region' point')
    (agrees : ∀ value (member : region (point, value)) (member' : region' (point', value)),
      continuation.operator f ⟨(point, value), member⟩ =
        continuation'.operator f' ⟨(point', value), member'⟩) :
    (F.bindContext (extendZero measurable continuation)).operator f point =
      (F'.bindContext (extendZero measurable' continuation')).operator f' point' := by
  rw [bindContext_extendZero_operator, bindContext_extendZero_operator]
  exact glue_congr_at _ _ measurable measurable' _ _ sources safeHere safeThere agrees

end PositiveMap

end

end Probability.QuasiBorel.SFinite
