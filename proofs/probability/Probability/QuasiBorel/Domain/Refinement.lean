module

public import Probability.QuasiBorel.Domain.Exponential

/-!
# Refinements of predomains

A refinement of a predomain is a predicate on its carrier that is closed under
suprema of chains. Its points form a predomain with the induced random
families, order and suprema, and every continuous map that lands in the
predicate lifts uniquely through the inclusion. Refinements may be empty and
need no measurability premise. They are closed under arbitrary meets and
preimages, so every predicate has a least refinement containing it.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

open Probability.Domain

universe u v w y

variable {Ω : Type u} {source : Source Ω}

/-- An induced refinement: a predicate closed under chain suprema. -/
structure Refinement (A : Predomain.{u, v} source) where
  holds : A.space.Carrier → Prop
  closed : A.order.Admissible holds

namespace Predomain

/-- The refinement as a predomain, with the induced space, order and suprema. -/
@[expose] def Refine (A : Predomain.{u, v} source) (r : Refinement A) : Predomain.{u, v} source where
  space := A.space.subtype r.holds
  order := A.order.subtype r.holds r.closed
  random_sup := fun chain increasing accepted =>
    A.random_sup (fun index seed => (chain index seed).val) increasing accepted

variable {A : Predomain.{u, v} source} {E : Predomain.{u, w} source} {r : Refinement A}

/-- The random families of a refinement are the families of `A` that land in it. -/
theorem refine_random_iff (family : Ω → (Refine A r).space.Carrier) :
    (Refine A r).space.Random family ↔ A.space.Random (fun seed => (family seed).val) :=
  Iff.rfl

theorem refine_le_iff (left right : (Refine A r).space.Carrier) :
    (Refine A r).order.le left right ↔ A.order.le left.val right.val :=
  Iff.rfl

theorem refine_sup_val (chain : Nat → (Refine A r).space.Carrier)
    (increasing : (Refine A r).order.Chain chain) :
    ((Refine A r).order.sup chain increasing).val =
      A.order.sup (fun index => (chain index).val) increasing :=
  rfl

/-- The inclusion. -/
@[expose] def forget (A : Predomain.{u, v} source) (r : Refinement A) : Hom (Refine A r) A :=
  ⟨Space.subtypeVal A.space r.holds, ⟨fun below => below, fun _ _ => rfl⟩⟩

/-- The unique lift of a map that lands in the predicate. -/
@[expose] def refine (function : Hom E A) (holds : ∀ point, r.holds (function point)) :
    Hom E (Refine A r) :=
  ⟨function.val.subtypeLift r.holds holds,
    ⟨fun below => function.property.monotone below,
     fun chain increasing => Subtype.ext (function.property.preserves chain increasing)⟩⟩

theorem forget_refine (function : Hom E A) (holds : ∀ point, r.holds (function point)) :
    Hom.comp (forget A r) (refine function holds) = function :=
  Hom.ext (fun _ => rfl)

theorem refinement_lift_unique (function : Hom E A) (holds : ∀ point, r.holds (function point))
    (lift : Hom E (Refine A r)) (equal : Hom.comp (forget A r) lift = function) :
    lift = refine function holds :=
  Hom.ext (fun point =>
    Subtype.ext (congrArg (fun morphism : Hom E A => morphism point) equal))

end Predomain

namespace Refinement

variable {A : Predomain.{u, v} source} {E : Predomain.{u, w} source}

/-- Empty refinements are refinements, with no premise. -/
def empty (A : Predomain.{u, v} source) : Refinement A where
  holds := fun _ => False
  closed := fun _ _ inside => inside 0

theorem empty_carrier : (Predomain.Refine A (empty A)).space.Carrier → False :=
  fun point => point.property

/-- Every predicate refines a discrete predomain, measurable or not. -/
def ofDiscrete (space : Space.{u, v} source) (holds : space.Carrier → Prop) :
    Refinement (Predomain.discrete space) where
  holds := holds
  closed := fun _ _ inside => inside 0

theorem ofDiscrete_holds (space : Space.{u, v} source) (holds : space.Carrier → Prop)
    (point : space.Carrier) : (ofDiscrete space holds).holds point ↔ holds point :=
  Iff.rfl

/-- A closure contract: maps whose values on `C` satisfy a chain-closed result
relation. Exponential suprema are pointwise, so it is an induced refinement. -/
def closureContract (C : A.space.Carrier → Prop)
    (R : A.space.Carrier → E.space.Carrier → Prop)
    (closed : ∀ point, E.order.Admissible (R point)) : Refinement (Predomain.exponential A E) where
  holds := fun function => ∀ point, C point → R point (function.val.toFun point)
  closed := fun chain increasing inside point member =>
    closed point (fun index => (chain index).val.toFun point)
      (fun first second order => increasing first second order point)
      (fun index => inside index point member)

theorem closureContract_holds (C : A.space.Carrier → Prop)
    (R : A.space.Carrier → E.space.Carrier → Prop)
    (closed : ∀ point, E.order.Admissible (R point))
    (function : (Predomain.exponential A E).space.Carrier) :
    (closureContract C R closed).holds function ↔
      ∀ point, C point → R point (function.val.toFun point) :=
  Iff.rfl

/-! ### The lattice of refinements -/

/-- Inclusion of refinements. -/
@[expose] def le (left right : Refinement A) : Prop :=
  ∀ point, left.holds point → right.holds point

/-- The meet of any family of refinements. -/
@[expose] def meet {ι : Sort y} (family : ι → Refinement A) : Refinement A where
  holds := fun point => ∀ index, (family index).holds point
  closed := fun chain increasing inside index =>
    (family index).closed chain increasing (fun stage => inside stage index)

theorem meet_holds {ι : Sort y} (family : ι → Refinement A) (point : A.space.Carrier) :
    (meet family).holds point ↔ ∀ index, (family index).holds point :=
  Iff.rfl

/-- The meet is the greatest refinement below every member. -/
theorem le_meet {ι : Sort y} (family : ι → Refinement A) (lower : Refinement A) :
    lower.le (meet family) ↔ ∀ index, lower.le (family index) :=
  ⟨fun below index point inside => below point inside index,
   fun below point inside index => below index point inside⟩

/-- The preimage of a refinement along a continuous map. -/
@[expose] def preimage (function : Hom E A) (r : Refinement A) : Refinement E where
  holds := fun point => r.holds (function point)
  closed := fun chain increasing inside => by
    show r.holds (function (E.order.sup chain increasing))
    rw [function.property.preserves chain increasing]
    exact r.closed _ _ inside

theorem preimage_holds (function : Hom E A) (r : Refinement A) (point : E.space.Carrier) :
    (preimage function r).holds point ↔ r.holds (function point) :=
  Iff.rfl

/-- The preimage is the greatest refinement that the map sends into `r`. -/
theorem le_preimage (function : Hom E A) (r : Refinement A) (lower : Refinement E) :
    lower.le (preimage function r) ↔ ∀ point, lower.holds point → r.holds (function point) :=
  Iff.rfl

/-- The least refinement containing a predicate: the meet of all that contain it. -/
def closure (predicate : A.space.Carrier → Prop) : Refinement A :=
  meet (fun r : {r : Refinement A // ∀ point, predicate point → r.holds point} => r.val)

theorem closure_holds (predicate : A.space.Carrier → Prop) (point : A.space.Carrier)
    (inside : predicate point) : (closure predicate).holds point :=
  fun r => r.property point inside

theorem closure_least (predicate : A.space.Carrier → Prop) (r : Refinement A)
    (contains : ∀ point, predicate point → r.holds point) : (closure predicate).le r :=
  fun _ inside => inside ⟨r, contains⟩

end Refinement

end

end Probability.QuasiBorel.Domain
