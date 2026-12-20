module

public import Probability.QuasiBorel.Domain.Relation.Admissible

/-!
# The full product over codes is not parametric

Read `∀ α. α ⇒ α` over a universe of codes as the full product
`∏_c (A_c ⇒ A_c)`. Its elements are arbitrary families of continuous
endomorphisms, one per code, and nothing ties the components together. A
family can be the identity at one code and move a point at another. The
relational reading of the type relates every pair of components under every
relation between their codes, and the one-pair relation `{(u, b)}` refutes
that family: the identity keeps `u`, while the other component sends `b`
elsewhere.

So the bare product is not a parametric model (Pro, types report §4.4).
Parametricity of definable clients requires a language-specific fundamental
lemma using these clauses; none is proved here. Pro's instance is negation at
`Predomain.boolean` and the identity at the unit, with `{(*, true)}`.

`U` and `B` share one carrier universe, because a single decoding family
sends both codes into it.

Not claimed: that parametric definable terms fail to exist.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

open Probability.Domain

universe u v z

namespace Relation

open Predomain

variable {Ω : Type u} {source : Source Ω}

/-- Two codes: one where the family is the identity, one where it moves a point. -/
inductive WitnessCode
  | fixed
  | moved

@[expose] def witnessDecode (U B : Predomain.{u, v} source) : WitnessCode → Predomain.{u, v} source
  | .fixed => U
  | .moved => B

/-- The relational reading of `∀ α. α ⇒ α` over a universe of codes. -/
@[expose] def polymorphicIdentity {ι : Type z} (decode : ι → Predomain.{u, v} source) :
    Relation (Predomain.pi (fun i => Predomain.exponential (decode i) (decode i)))
      (Predomain.pi (fun i => Predomain.exponential (decode i) (decode i))) :=
  pi (fun i j => Relation (decode i) (decode j)) (fun _ _ R => exponential R R)

/-- The identity at `U` and `endo` at `B`: an element of the full product,
each component continuous. -/
@[expose] def witnessFamily (U B : Predomain.{u, v} source) (endo : Hom B B) :
    (Predomain.pi (fun c => Predomain.exponential (witnessDecode U B c)
      (witnessDecode U B c))).space.Carrier :=
  fun c => match c with
    | .fixed => Hom.identity U
    | .moved => endo

/-- A family that is the identity at one code and moves `point` at the other
is not related to itself: it violates `{(fixedPoint, point)}`. -/
theorem not_parametric (U B : Predomain.{u, v} source) (fixedPoint : U.space.Carrier)
    (point : B.space.Carrier) (endo : Hom B B) (moves : endo point ≠ point) :
    ¬ (polymorphicIdentity (witnessDecode U B)).holds
      (witnessFamily U B endo, witnessFamily U B endo) := by
  intro related
  exact moves (related ⟨.fixed, .moved, singleton fixedPoint point⟩ fixedPoint point ⟨rfl, rfl⟩).2

/-- Pro §4.4: negation at Booleans and the identity at the unit violate
`{(*, true)}`. -/
theorem boolean_not_parametric :
    ¬ (polymorphicIdentity (witnessDecode (terminal source) (boolean source))).holds
      (witnessFamily (terminal source) (boolean source) (negation source),
        witnessFamily (terminal source) (boolean source) (negation source)) :=
  not_parametric (terminal source) (boolean source) () (Sum.inl ()) (negation source)
    (fun swapped => nomatch swapped)

end Relation

end

end Probability.QuasiBorel.Domain
