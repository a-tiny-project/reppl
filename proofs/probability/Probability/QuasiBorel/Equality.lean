module

public import Probability.QuasiBorel.CartesianClosed
public import Probability.QuasiBorel.Sum
public import Probability.QuasiBorel.Subtype

/-!
# Semantic key equality

The equality test of a quasi-Borel space is a function into the Booleans, the
sum of two terminal spaces. `KeyEquality K` says that this test is a
quasi-Borel morphism of pairs. The test is determined by its specification, so
`KeyEquality` is a property, and `KeyEquality.decide` is the morphism, chosen
classically and unique (`KeyEquality.decide_unique`).

This is semantic equality only. A program that computes equality is separate
data with its own correctness obligation; existence of this morphism says
nothing about any particular program.

Equality is a morphism on every QBS-discrete index (`KeyEquality.tags`), with
no countability or inhabitant, and the property is closed under binary products
and dependent sums over any index (`KeyEquality.product`,
`KeyEquality.sigma`).
-/

set_option autoImplicit false

namespace Probability.QuasiBorel

public section

universe u v w

variable {Ω : Type u} {source : Source Ω}

/-- The equality test of `K` is a quasi-Borel morphism of pairs into the
Booleans, `inr ()` for equal points and `inl ()` otherwise. -/
def KeyEquality (K : Space.{u, v} source) : Prop :=
  ∃ test : Hom (Space.product K K) (Space.sum (Space.terminal source) (Space.terminal source)),
    ∀ x y, test (x, y) = Sum.inr () ↔ x = y

namespace KeyEquality

variable {K : Space.{u, v} source}

/-- A morphism meeting the specification gives the property. -/
theorem of_test
    (test : Hom (Space.product K K) (Space.sum (Space.terminal source) (Space.terminal source)))
    (specification : ∀ x y, test (x, y) = Sum.inr () ↔ x = y) : KeyEquality K :=
  ⟨test, specification⟩

/-- The equality morphism, chosen from the property. -/
noncomputable def decide (key : KeyEquality K) :
    Hom (Space.product K K) (Space.sum (Space.terminal source) (Space.terminal source)) :=
  Classical.choose key

theorem decide_iff (key : KeyEquality K) (x y : K.Carrier) :
    key.decide (x, y) = Sum.inr () ↔ x = y :=
  Classical.choose_spec key x y

/-- Two Boolean outcomes with the same `inr` condition are equal. -/
private theorem boolean_eq {first second : _root_.Sum Unit Unit}
    (same : first = Sum.inr () ↔ second = Sum.inr ()) : first = second := by
  cases first <;> cases second <;> simp_all

/-- The equality morphism is unique: its two Boolean outcomes are fixed by the
specification. -/
theorem decide_unique (key : KeyEquality K)
    (test : Hom (Space.product K K) (Space.sum (Space.terminal source) (Space.terminal source)))
    (specification : ∀ x y, test (x, y) = Sum.inr () ↔ x = y) : test = key.decide :=
  Hom.ext fun pair => boolean_eq ((specification pair.1 pair.2).trans
    (key.decide_iff pair.1 pair.2).symm)

open Classical in
theorem decide_eq_ite (key : KeyEquality K) (x y : K.Carrier) :
    key.decide (x, y) = if x = y then Sum.inr () else Sum.inl () := by
  apply boolean_eq
  exact (key.decide_iff x y).trans (by by_cases equal : x = y <;> simp [equal])

/-- Equality on a product is the conjunction of the two tests. -/
theorem product {L : Space.{u, w} source} (left : KeyEquality K) (right : KeyEquality L) :
    KeyEquality (Space.product K L) := by
  let boolean := Space.sum (Space.terminal source) (Space.terminal source)
  let conjunction : Hom (Space.product boolean boolean) boolean :=
    Space.uncurry (Space.copair
      (Hom.constant _ (Space.exponential boolean boolean) (Hom.constant boolean boolean (Sum.inl ())))
      (Hom.constant _ (Space.exponential boolean boolean) (Hom.identity boolean)))
  refine of_test (Hom.comp conjunction (Space.pair
    (Hom.comp left.decide (Space.productMap (Space.first K L) (Space.first K L)))
    (Hom.comp right.decide (Space.productMap (Space.second K L) (Space.second K L))))) ?_
  intro x y
  have leftSpec := left.decide_iff x.1 y.1
  have rightSpec := right.decide_iff x.2 y.2
  change _root_.Sum.elim (fun _ => Hom.constant boolean boolean (Sum.inl ()))
      (fun _ => Hom.identity boolean) (left.decide (x.1, y.1)) (right.decide (x.2, y.2)) =
    Sum.inr () ↔ x = y
  revert leftSpec
  cases left.decide (x.1, y.1) with
  | inl _ =>
      intro leftSpec
      refine ⟨fun impossible => (nomatch impossible), fun equal => ?_⟩
      exact absurd (leftSpec.mpr (congrArg Prod.fst equal)) (fun impossible => (nomatch impossible))
  | inr _ =>
      intro leftSpec
      refine rightSpec.trans ⟨fun equal => Prod.ext (leftSpec.mp rfl) equal,
        fun equal => congrArg Prod.snd equal⟩

/-- Equality on a subspace is the test of the whole space on the inclusions. -/
theorem subtype (key : KeyEquality K) (predicate : K.Carrier → Prop) :
    KeyEquality (K.subtype predicate) :=
  of_test (Hom.comp key.decide
      (Space.productMap (K.subtypeVal predicate) (K.subtypeVal predicate)))
    fun x y => (key.decide_iff x.val y.val).trans ⟨Subtype.ext, congrArg Subtype.val⟩

/-- Equality on a dependent sum over any index compares tags, then the fibre
points when the tags agree. -/
theorem sigma {ι : Type w} {spaces : ι → Space.{u, v} source}
    (each : ∀ index, KeyEquality (spaces index)) : KeyEquality (Space.sigma spaces) := by
  classical
  let boolean := Space.sum (Space.terminal source) (Space.terminal source)
  -- Against a fixed summand `index`, a point of summand `other` is tested by the
  -- summand's own equality when the tags agree, and is refuted otherwise.
  let against : ∀ index other, Hom (spaces other) (Space.exponential (spaces index) boolean) :=
    fun index other => if same : other = index then by
        subst same
        exact Space.curry (Hom.comp (each other).decide (Space.swap _ _))
      else Hom.constant _ _ (Hom.constant _ boolean (Sum.inl ()))
  let fixed : ∀ index, Hom (spaces index) (Space.exponential (Space.sigma spaces) boolean) :=
    fun index => Space.curry (Hom.comp (Space.uncurry (Space.sigmaCopair (against index)))
      (Space.swap _ _))
  refine of_test (Space.uncurry (Space.sigmaCopair fixed)) ?_
  rintro ⟨index, x⟩ ⟨other, y⟩
  change against index other y x = Sum.inr () ↔ _
  by_cases same : other = index
  · subst same
    simp only [against, dite_eq_left rfl]
    exact ((each other).decide_iff x y).trans
      ⟨fun equal => equal ▸ rfl, fun equal => eq_of_heq (Sigma.mk.inj equal).2⟩
  · simp only [against, dite_eq_right same]
    exact ⟨fun impossible => (nomatch impossible),
      fun equal => absurd (congrArg Sigma.fst equal).symm same⟩

/-- Equality on a QBS-discrete index is a morphism, over any source and any
index type. Each classifier is a copairing over the tags; currying and
evaluation give the joint test. -/
theorem tags (source : Source Ω) (ι : Type w) : KeyEquality (Space.tags source ι) := by
  have unit : ∀ index : ι, KeyEquality (Space.terminal source) := fun _ =>
    of_test (Hom.constant _ _ (Sum.inr ())) (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩)
  let embed : Hom (Space.tags source ι) (Space.sigma (fun _ : ι => Space.terminal source)) :=
    Space.ofTags (fun index => ⟨index, ()⟩)
  refine of_test (Hom.comp (sigma unit).decide (Space.productMap embed embed)) ?_
  intro x y
  change (sigma unit).decide (embed x, embed y) = _ ↔ _
  rw [show embed x = ⟨x, ()⟩ from Space.ofTags_apply _ x,
    show embed y = ⟨y, ()⟩ from Space.ofTags_apply _ y]
  refine ((sigma unit).decide_iff ⟨x, ()⟩ ⟨y, ()⟩).trans ⟨fun equal => ?_, fun equal => ?_⟩
  · exact congrArg Sigma.fst equal
  · rw [equal]

end KeyEquality

end

end Probability.QuasiBorel
