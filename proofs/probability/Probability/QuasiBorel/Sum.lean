module

public import Probability.QuasiBorel.Space
public import Probability.Countable.Bijection

set_option autoImplicit false

/-!
# Binary coproducts of quasi-Borel spaces

This module constructs binary coproducts of quasi-Borel spaces.
Accepted random elements are generated inductively from summand injections,
measurable reparameterizations, and countable partition gluing.
No inhabitant is required in either summand or the source.
-/
namespace Probability.QuasiBorel

public section

universe u v w x y z t

variable {Ω : Type u} {source : Source Ω}

/-- Inductive predicate characterizing accepted random elements into the sum space.
Closes accepted summand random elements under reparameterization and countable gluing. -/
inductive SumRandom (left : Space.{u, v} source) (right : Space.{u, w} source) :
    (Ω → _root_.Sum left.Carrier right.Carrier) → Prop where
  | inl {random} : left.Random random →
      SumRandom left right (fun seed => _root_.Sum.inl (random seed))
  | inr {random} : right.Random random →
      SumRandom left right (fun seed => _root_.Sum.inr (random seed))
  | reparam {parameter random} : source.Measurable parameter →
      SumRandom left right random →
        SumRandom left right (fun seed => random (parameter seed))
  | piecewise {partition : Ω → Nat}
      {branches : Nat → Ω → _root_.Sum left.Carrier right.Carrier} :
      source.Partition partition → (∀ index, SumRandom left right (branches index)) →
        SumRandom left right (fun seed => branches (partition seed) seed)

/-- The left payloads of an accepted sum random element, with a fixed point
standing in for its right values, form a random element of the left summand. -/
theorem SumRandom.elimLeft {left : Space.{u, v} source} {right : Space.{u, w} source}
    {random : Ω → _root_.Sum left.Carrier right.Carrier} (accepted : SumRandom left right random)
    (anchor : left.Carrier) :
    left.Random (fun seed => _root_.Sum.elim id (fun _ => anchor) (random seed)) := by
  induction accepted with
  | inl accepted => exact accepted
  | inr _ => exact left.constant anchor
  | reparam measurable _ induction => exact left.reparam measurable induction
  | piecewise partition _ induction => exact left.piecewise partition induction

/-- The right payloads of an accepted sum random element, with a fixed point
standing in for its left values, form a random element of the right summand. -/
theorem SumRandom.elimRight {left : Space.{u, v} source} {right : Space.{u, w} source}
    {random : Ω → _root_.Sum left.Carrier right.Carrier} (accepted : SumRandom left right random)
    (anchor : right.Carrier) :
    right.Random (fun seed => _root_.Sum.elim (fun _ => anchor) id (random seed)) := by
  induction accepted with
  | inl _ => exact right.constant anchor
  | inr accepted => exact accepted
  | reparam measurable _ induction => exact right.reparam measurable induction
  | piecewise partition _ induction => exact right.piecewise partition induction

namespace Space

/-- Binary coproduct of two quasi-Borel spaces over an abstract random source.
Carrier universes `v` and `w` may vary independently. -/
@[expose] def sum (left : Space.{u, v} source) (right : Space.{u, w} source) :
    Space source where
  Carrier := _root_.Sum left.Carrier right.Carrier
  Random := SumRandom left right
  constant := by
    intro point
    cases point with
    | inl point => exact SumRandom.inl (left.constant point)
    | inr point => exact SumRandom.inr (right.constant point)
  reparam := SumRandom.reparam
  piecewise := SumRandom.piecewise

/-- Canonical left injection morphism into the coproduct space. -/
@[expose] def inl (left : Space.{u, v} source) (right : Space.{u, w} source) :
    Hom left (sum left right) where
  toFun := _root_.Sum.inl
  map_random := SumRandom.inl

/-- Canonical right injection morphism into the coproduct space. -/
@[expose] def inr (left : Space.{u, v} source) (right : Space.{u, w} source) :
    Hom right (sum left right) where
  toFun := _root_.Sum.inr
  map_random := SumRandom.inr

@[simp] theorem inl_apply (left : Space.{u, v} source) (right : Space.{u, w} source)
    (value : left.Carrier) : inl left right value = _root_.Sum.inl value := rfl

@[simp] theorem inr_apply (left : Space.{u, v} source) (right : Space.{u, w} source)
    (value : right.Carrier) : inr left right value = _root_.Sum.inr value := rfl

/-- Mediating morphism `[leftMap, rightMap]` out of a coproduct space. -/
@[expose] def copair {left : Space.{u, v} source} {right : Space.{u, w} source}
    {target : Space.{u, x} source} (leftMap : Hom left target) (rightMap : Hom right target) :
    Hom (sum left right) target where
  toFun := _root_.Sum.elim leftMap rightMap
  map_random := by
    intro random accepted
    induction accepted with
    | inl accepted => exact leftMap.map_random accepted
    | inr accepted => exact rightMap.map_random accepted
    | reparam measurable _ induction => exact target.reparam measurable induction
    | piecewise measurable _ induction => exact target.piecewise measurable induction

@[simp] theorem copair_inl {left : Space.{u, v} source} {right : Space.{u, w} source}
    {target : Space.{u, x} source} (leftMap : Hom left target) (rightMap : Hom right target) :
    Hom.comp (copair leftMap rightMap) (inl left right) = leftMap := by
  apply Hom.ext
  intro point
  rfl

@[simp] theorem copair_inr {left : Space.{u, v} source} {right : Space.{u, w} source}
    {target : Space.{u, x} source} (leftMap : Hom left target) (rightMap : Hom right target) :
    Hom.comp (copair leftMap rightMap) (inr left right) = rightMap := by
  apply Hom.ext
  intro point
  rfl

/-- Proves uniqueness of the mediating copair morphism. -/
theorem copair_unique {left : Space.{u, v} source} {right : Space.{u, w} source}
    {target : Space.{u, x} source} (morphism : Hom (sum left right) target) :
    copair (Hom.comp morphism (inl left right)) (Hom.comp morphism (inr left right)) =
      morphism := by
  apply Hom.ext
  intro point
  cases point <;> rfl

/-- Extensionality principle for morphisms from a coproduct space.
Two morphisms are equal when they agree on both summand injections. -/
theorem sum_hom_ext {left : Space.{u, v} source} {right : Space.{u, w} source}
    {target : Space.{u, x} source} {first second : Hom (sum left right) target}
    (leftEqual : Hom.comp first (inl left right) = Hom.comp second (inl left right))
    (rightEqual : Hom.comp first (inr left right) = Hom.comp second (inr left right)) :
    first = second := by
  rw [← copair_unique first, leftEqual, rightEqual, copair_unique]

/-- Functorial coproduct action mapping a pair of morphisms across summands. -/
@[expose] def sumMap {first : Space.{u, v} source} {second : Space.{u, w} source}
    {third : Space.{u, x} source} {fourth : Space.{u, y} source}
    (leftMap : Hom first third) (rightMap : Hom second fourth) :
    Hom (sum first second) (sum third fourth) :=
  copair (Hom.comp (inl third fourth) leftMap) (Hom.comp (inr third fourth) rightMap)

@[simp] theorem sumMap_inl {first : Space.{u, v} source} {second : Space.{u, w} source}
    {third : Space.{u, x} source} {fourth : Space.{u, y} source}
    (leftMap : Hom first third) (rightMap : Hom second fourth) (value : first.Carrier) :
    sumMap leftMap rightMap (_root_.Sum.inl value) = _root_.Sum.inl (leftMap value) := rfl

@[simp] theorem sumMap_inr {first : Space.{u, v} source} {second : Space.{u, w} source}
    {third : Space.{u, x} source} {fourth : Space.{u, y} source}
    (leftMap : Hom first third) (rightMap : Hom second fourth) (value : second.Carrier) :
    sumMap leftMap rightMap (_root_.Sum.inr value) = _root_.Sum.inr (rightMap value) := rfl

/-- Proves that the sum map of identity morphisms is the identity morphism. -/
theorem sumMap_identity (left : Space.{u, v} source) (right : Space.{u, w} source) :
    sumMap (Hom.identity left) (Hom.identity right) = Hom.identity (sum left right) := by
  apply Hom.ext
  intro point
  cases point <;> rfl

/-- Proves functorial composition for sum maps. -/
theorem sumMap_comp {first : Space.{u, v} source} {second : Space.{u, w} source}
    {third : Space.{u, x} source} {fourth : Space.{u, y} source}
    {fifth : Space.{u, z} source} {sixth : Space.{u, t} source}
    (afterLeft : Hom third fifth) (afterRight : Hom fourth sixth)
    (beforeLeft : Hom first third) (beforeRight : Hom second fourth) :
    sumMap (Hom.comp afterLeft beforeLeft) (Hom.comp afterRight beforeRight) =
      Hom.comp (sumMap afterLeft afterRight) (sumMap beforeLeft beforeRight) := by
  apply Hom.ext
  intro point
  cases point <;> rfl

end Space

/-- Accepted random elements of a dependent coproduct: one summand's random
elements, closed under reparameterization and countable gluing. -/
inductive SigmaRandom {ι : Type w} (spaces : ι → Space.{u, v} source) :
    (Ω → Σ index, (spaces index).Carrier) → Prop where
  | mk (index : ι) {random} : (spaces index).Random random →
      SigmaRandom spaces (fun seed => ⟨index, random seed⟩)
  | reparam {parameter random} : source.Measurable parameter →
      SigmaRandom spaces random → SigmaRandom spaces (fun seed => random (parameter seed))
  | piecewise {partition : Ω → Nat} {branches : Nat → Ω → Σ index, (spaces index).Carrier} :
      source.Partition partition → (∀ index, SigmaRandom spaces (branches index)) →
        SigmaRandom spaces (fun seed => branches (partition seed) seed)

namespace Space

/-- Dependent coproduct of a family of quasi-Borel spaces. -/
@[expose] def sigma {ι : Type w} (spaces : ι → Space.{u, v} source) : Space source where
  Carrier := Σ index, (spaces index).Carrier
  Random := SigmaRandom spaces
  constant := fun point => SigmaRandom.mk point.1 ((spaces point.1).constant point.2)
  reparam := SigmaRandom.reparam
  piecewise := SigmaRandom.piecewise

/-- Injection of one summand into the dependent coproduct. -/
@[expose] def sigmaMk {ι : Type w} (spaces : ι → Space.{u, v} source) (index : ι) :
    Hom (spaces index) (sigma spaces) where
  toFun := fun value => (⟨index, value⟩ : Σ index, (spaces index).Carrier)
  map_random := fun accepted => SigmaRandom.mk index accepted

end Space

open Classical in
/-- Fibre elimination, the dependent form of `SumRandom.elimLeft`: the payloads
of an accepted random element at one tag, with a fixed point standing in at
every other tag, form a random element of that fibre. -/
theorem SigmaRandom.elim {ι : Type w} {spaces : ι → Space.{u, v} source}
    {random : Ω → Σ index, (spaces index).Carrier} (accepted : SigmaRandom spaces random)
    (index : ι) (anchor : (spaces index).Carrier) :
    (spaces index).Random (fun seed =>
      if h : (random seed).1 = index then
        cast (congrArg (fun index => (spaces index).Carrier) h) (random seed).2
      else anchor) := by
  induction accepted with
  | mk tag accepted =>
      by_cases equal : tag = index
      · subst equal
        simpa using accepted
      · simpa [equal] using (spaces index).constant anchor
  | reparam measurable _ induction => exact (spaces index).reparam measurable induction
  | piecewise partition _ induction => exact (spaces index).piecewise partition induction

namespace Space

/-- Mediating morphism `[maps]` out of a dependent coproduct. -/
@[expose] def sigmaCopair {ι : Type w} {spaces : ι → Space.{u, v} source}
    {target : Space.{u, x} source} (maps : ∀ index, Hom (spaces index) target) :
    Hom (sigma spaces) target where
  toFun := fun point => maps point.1 point.2
  map_random := by
    intro random accepted
    induction accepted with
    | mk index accepted => exact (maps index).map_random accepted
    | reparam measurable _ induction => exact target.reparam measurable induction
    | piecewise partition _ induction => exact target.piecewise partition induction

@[simp] theorem sigmaCopair_mk {ι : Type w} {spaces : ι → Space.{u, v} source}
    {target : Space.{u, x} source} (maps : ∀ index, Hom (spaces index) target) (index : ι) :
    Hom.comp (sigmaCopair maps) (sigmaMk spaces index) = maps index := by
  apply Hom.ext
  intro point
  rfl

/-- Proves uniqueness of the mediating morphism out of a dependent coproduct. -/
theorem sigmaCopair_unique {ι : Type w} {spaces : ι → Space.{u, v} source}
    {target : Space.{u, x} source} (morphism : Hom (sigma spaces) target) :
    sigmaCopair (fun index => Hom.comp morphism (sigmaMk spaces index)) = morphism := by
  apply Hom.ext
  intro point
  rfl

/-- The QBS-discrete index space of an external type: carrier `ι`, with random
elements the `SigmaRandom` plots of the coproduct of units. Over any source
these have countable tag range. Over a measurable source such as `realSource`,
their tag fibres are also measurable. -/
@[expose] def tags (source : Source Ω) (ι : Type w) : Space source where
  Carrier := ι
  Random := fun random =>
    SigmaRandom (fun _ : ι => terminal source) (fun seed => ⟨random seed, ()⟩)
  constant := fun index => SigmaRandom.mk index ((terminal source).constant ())
  reparam := fun measurable accepted => SigmaRandom.reparam measurable accepted
  piecewise := fun partition accepted => SigmaRandom.piecewise partition accepted

/-- Every random element of a dependent coproduct has a tag range enumerated by
`Nat`, over any source and any index: a generator has one tag,
reparameterization keeps the range, and gluing takes a countable union. -/
theorem sigma_random_countable_range {ι : Type w} (spaces : ι → Space.{u, v} source)
    {random : Ω → Σ index, (spaces index).Carrier} (accepted : (Space.sigma spaces).Random random) :
    ∃ enumerate : Nat → ι, ∀ seed, ∃ index, (random seed).1 = enumerate index := by
  have general : ∀ {random : Ω → Σ index, (spaces index).Carrier}, SigmaRandom spaces random →
      ∃ enumerate : Nat → ι, ∀ seed, ∃ index, (random seed).1 = enumerate index := by
    intro random generated
    induction generated with
    | mk index _ => exact ⟨fun _ => index, fun _ => ⟨0, rfl⟩⟩
    | reparam _ _ previous =>
        obtain ⟨enumerate, covered⟩ := previous
        exact ⟨enumerate, fun seed => covered _⟩
    | @piecewise partition branches _ _ previous =>
        obtain ⟨choice, covered⟩ : ∃ choice : Nat → Nat → ι,
            ∀ branch seed, ∃ index, (branches branch seed).1 = choice branch index :=
          ⟨fun branch => Classical.choose (previous branch),
            fun branch => Classical.choose_spec (previous branch)⟩
        refine ⟨fun code => choice (Countable.Pair.decode code).1 (Countable.Pair.decode code).2,
          fun seed => ?_⟩
        obtain ⟨index, equal⟩ := covered (partition seed) seed
        refine ⟨Countable.Pair.encode (partition seed, index), ?_⟩
        show (branches (partition seed) seed).1 = choice
          (Countable.Pair.decode (Countable.Pair.encode (partition seed, index))).1
          (Countable.Pair.decode (Countable.Pair.encode (partition seed, index))).2
        rw [Countable.Pair.decode_encode]
        exact equal
  exact general accepted

/-- Every function out of a tag space is a morphism: the copairing of the
constant maps on the terminal summands. -/
def ofTags {ι : Type w} {K : Space.{u, v} source} (f : ι → K.Carrier) : Hom (tags source ι) K :=
  ⟨f, fun accepted =>
    (sigmaCopair (fun index => Hom.constant (terminal source) K (f index))).map_random accepted⟩

theorem ofTags_apply {ι : Type w} {K : Space.{u, v} source} (f : ι → K.Carrier) (index : ι) :
    ofTags f index = f index :=
  id rfl

end Space

end

end Probability.QuasiBorel
