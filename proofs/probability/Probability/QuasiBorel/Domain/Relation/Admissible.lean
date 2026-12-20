module

public import Probability.QuasiBorel.Domain.Refinement

/-!
# Admissible relations between predomains

A logical relation relates the meanings of a type in two models. To survive
recursion, a relation between predomains must contain the supremum of every
chain of related pairs. Such a relation is a chain-closed predicate on the
product `A × B`, which is an induced refinement of the product, so
`Relation A B` is `Refinement (product A B)`. Intersections, preimages along
continuous maps and the least admissible closure of a predicate come from the
refinement interface.

Each type constructor acts on relations, and this module gives the actions
the value relation needs:
- `product`: componentwise;
- `exponential`: continuous maps that send related arguments to related
  results;
- `refine`: related inside the refined carriers, before any effect;
- `pi`: the product over a family of codes. A pair of tuples is related when
  every pair of components is related under every witness. With the
  relations between decoded codes as witnesses, this is `∀ α. F α`.

`graph`, `equality` and `singleton` are the basic relations. The coproduct
and ∃ clauses are in `Relation/Coproduct.lean`, and the lifting of `T` in
`Relation/Powerdomain.lean`.

Not claimed: a fundamental lemma for any language, and relations for
recursive types or stores.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

open Probability.Domain

universe u v w x y z t s

variable {Ω : Type u} {source : Source Ω}

/-- An admissible relation: a chain-closed predicate on `A × B`. -/
abbrev Relation (A : Predomain.{u, v} source) (B : Predomain.{u, w} source) :=
  Refinement (Predomain.product A B)

namespace Relation

open Predomain

variable {A : Predomain.{u, v} source} {B : Predomain.{u, w} source}
  {C : Predomain.{u, x} source} {D : Predomain.{u, y} source}

/-- The graph of a continuous map. -/
@[expose] def graph (map : Hom A B) : Relation A B where
  holds := fun pair => map pair.1 = pair.2
  closed := fun chain increasing inside => by
    show map (A.order.sup _ _) = B.order.sup _ _
    rw [map.property.preserves]
    have equal : (fun index => map (chain index).1) = (fun index => (chain index).2) :=
      funext inside
    simp only [equal]

theorem graph_holds (map : Hom A B) (a : A.space.Carrier) (b : B.space.Carrier) :
    (graph map).holds (a, b) ↔ map a = b := Iff.rfl

/-- The equality relation, the graph of the identity. -/
@[expose] def equality (A : Predomain.{u, v} source) : Relation A A :=
  graph (Hom.identity A)

theorem equality_holds (a b : A.space.Carrier) : (equality A).holds (a, b) ↔ a = b := Iff.rfl

/-- One related pair. -/
@[expose] def singleton (a : A.space.Carrier) (b : B.space.Carrier) : Relation A B where
  holds := fun pair => pair.1 = a ∧ pair.2 = b
  closed := fun chain increasing inside => by
    have equal : chain = fun _ => (a, b) := funext fun index => Prod.ext (inside index).1 (inside index).2
    subst equal
    exact ⟨A.order.sup_const a, B.order.sup_const b⟩

theorem singleton_holds (a a' : A.space.Carrier) (b b' : B.space.Carrier) :
    (singleton a b).holds (a', b') ↔ a' = a ∧ b' = b := Iff.rfl

/-- The preimage of a relation along a pair of continuous maps. -/
@[expose] def comap (left : Hom A C) (right : Hom B D) (R : Relation C D) : Relation A B :=
  Refinement.preimage (pair (Hom.comp left (first A B)) (Hom.comp right (second A B))) R

theorem comap_holds (left : Hom A C) (right : Hom B D) (R : Relation C D)
    (a : A.space.Carrier) (b : B.space.Carrier) :
    (comap left right R).holds (a, b) ↔ R.holds (left a, right b) := Iff.rfl

/-- The product clause: componentwise. -/
@[expose] def product (R : Relation A B) (S : Relation C D) :
    Relation (Predomain.product A C) (Predomain.product B D) where
  holds := fun pair => R.holds (pair.1.1, pair.2.1) ∧ S.holds (pair.1.2, pair.2.2)
  closed := fun chain increasing inside =>
    ⟨R.closed (fun index => ((chain index).1.1, (chain index).2.1))
        (fun first second order => ⟨(increasing first second order).1.1,
          (increasing first second order).2.1⟩)
        (fun index => (inside index).1),
     S.closed (fun index => ((chain index).1.2, (chain index).2.2))
        (fun first second order => ⟨(increasing first second order).1.2,
          (increasing first second order).2.2⟩)
        (fun index => (inside index).2)⟩

theorem product_holds (R : Relation A B) (S : Relation C D)
    (left : (Predomain.product A C).space.Carrier) (right : (Predomain.product B D).space.Carrier) :
    (product R S).holds (left, right) ↔ R.holds (left.1, right.1) ∧ S.holds (left.2, right.2) :=
  Iff.rfl

/-- The continuous-exponential clause: related arguments go to related results. -/
@[expose] def exponential (R : Relation A B) (S : Relation C D) :
    Relation (Predomain.exponential A C) (Predomain.exponential B D) where
  holds := fun pair => ∀ a b, R.holds (a, b) → S.holds (pair.1.val.toFun a, pair.2.val.toFun b)
  closed := fun chain increasing inside a b related =>
    S.closed (fun index => ((chain index).1.val.toFun a, (chain index).2.val.toFun b))
      (fun first second order => ⟨(increasing first second order).1 a,
        (increasing first second order).2 b⟩)
      (fun index => inside index a b related)

theorem exponential_holds (R : Relation A B) (S : Relation C D) (f : Hom A C) (g : Hom B D) :
    (exponential R S).holds (f, g) ↔ ∀ a b, R.holds (a, b) → S.holds (f a, g b) := Iff.rfl

/-- The refinement clause: related inside the refined carriers. -/
@[expose] def refine (r : Refinement A) (s : Refinement B) (R : Relation A B) :
    Relation (Refine A r) (Refine B s) :=
  comap (forget A r) (forget B s) R

theorem refine_holds (r : Refinement A) (s : Refinement B) (R : Relation A B)
    (a : (Refine A r).space.Carrier) (b : (Refine B s).space.Carrier) :
    (refine r s R).holds (a, b) ↔ R.holds (a.val, b.val) := Iff.rfl

/-- The product-over-codes clause (∀): every pair of components is related
under every witness. With `witness := Eq` it is the pointwise product. -/
@[expose] def pi {ι : Type z} {κ : Type t}
    {A : ι → Predomain.{u, v} source} {B : κ → Predomain.{u, w} source}
    (witness : ι → κ → Sort s) (body : ∀ i j, witness i j → Relation (A i) (B j)) :
    Relation (Predomain.pi A) (Predomain.pi B) :=
  Refinement.meet (fun index : (i : ι) ×' (j : κ) ×' witness i j =>
    comap (project A index.1) (project B index.2.1) (body index.1 index.2.1 index.2.2))

theorem pi_holds {ι : Type z} {κ : Type t}
    {A : ι → Predomain.{u, v} source} {B : κ → Predomain.{u, w} source}
    (witness : ι → κ → Sort s) (body : ∀ i j, witness i j → Relation (A i) (B j))
    (f : (Predomain.pi A).space.Carrier) (g : (Predomain.pi B).space.Carrier) :
    (pi witness body).holds (f, g) ↔ ∀ i j (w : witness i j), (body i j w).holds (f i, g j) :=
  ⟨fun related i j w => related ⟨i, j, w⟩, fun related index => related index.1 index.2.1 index.2.2⟩

end Relation

end

end Probability.QuasiBorel.Domain
