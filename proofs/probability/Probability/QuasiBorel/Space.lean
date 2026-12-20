module

public import Probability.QuasiBorel.Source

namespace Probability.QuasiBorel

public section

universe u v w x

/-- A space of values that can serve as inputs, outputs, or higher-order
functions inside a probabilistic program, defined by which random variables
(maps from a seed space `Ω`) are valid in it (a *quasi-Borel space*).

Unlike ordinary measurable spaces, quasi-Borel spaces support higher-order
functions cleanly, so programs can pass models, distributions, and functions as
first-class values. Formally, a `Space` over `source` specifies a `Carrier` and
admissible random elements `Random : (Ω → Carrier) → Prop` closed under
constants, measurable reparameterization, and countable piecewise selection.
The usual real-source spaces use `realSource`, and no probability measure is
built into a space itself. -/
structure Space {Ω : Type u} (source : Source Ω) where
  /-- The underlying Lean type of values living in this quasi-Borel space. -/
  Carrier : Type v
  /-- Predicate selecting the admissible random variables (`Ω → Carrier`) valued
  in this space. -/
  Random : (Ω → Carrier) → Prop
  constant : ∀ value, Random (fun _ => value)
  reparam : ∀ {reparam random}, source.Measurable reparam → Random random →
    Random (fun value => random (reparam value))
  piecewise : ∀ {partition : Ω → Nat} {branches : Nat → Ω → Carrier},
    source.Partition partition → (∀ index, Random (branches index)) →
      Random (fun value => branches (partition value) value)

/-- A well-behaved (measurable) function between two quasi-Borel spaces,
representing a deterministic computation or a parameterized probabilistic model
that maps random inputs to valid random outputs (a *quasi-Borel morphism*).

Its `toFun` maps carrier values, and `map_random` requires composition with
every admissible random element of `domain` to be admissible in `codomain`.
This condition guarantees measurability rather than preservation of any fixed
probability law. -/
structure Hom {Ω : Type u} {source : Source Ω}
    (domain : Space source) (codomain : Space source) where
  /-- The underlying function mapping values of `domain` to values of
  `codomain`. -/
  toFun : domain.Carrier → codomain.Carrier
  map_random : ∀ {random}, domain.Random random →
    codomain.Random (fun value => toFun (random value))

namespace Hom

/-- Applies a quasi-Borel morphism `f` to a concrete input value in `domain`.

Unwraps `f.toFun` and backs the function-application coercion `f x`. -/
@[expose, reducible, macro_inline] def apply {Ω : Type u} {source : Source Ω}
    {domain codomain : Space source} (f : Hom domain codomain) :
    domain.Carrier → codomain.Carrier :=
  f.toFun

instance {Ω : Type u} {source : Source Ω} {domain codomain : Space source} :
    CoeFun (Hom domain codomain) (fun _ => domain.Carrier → codomain.Carrier) where
  coe := Hom.apply

@[ext] theorem ext {Ω : Type u} {source : Source Ω} {domain codomain : Space source}
    {left right : Hom domain codomain} (equal : ∀ value, left value = right value) :
    left = right := by
  cases left with
  | mk leftFunction leftRandom =>
      cases right with
      | mk rightFunction rightRandom =>
          have functionsEqual : leftFunction = rightFunction := funext equal
          cases functionsEqual
          rfl

@[expose] def identity {Ω : Type u} {source : Source Ω} (space : Space source) : Hom space space where
  toFun := fun value => value
  map_random := fun random => random

/-- Constant quasi-Borel morphism mapping every point of the domain to a fixed target point. -/
@[expose] def constant {Ω : Type u} {source : Source Ω}
    (domain codomain : Space source) (point : codomain.Carrier) : Hom domain codomain where
  toFun := fun _ => point
  map_random := fun _ => codomain.constant point

@[expose] def comp {Ω : Type u} {source : Source Ω} {first second third : Space source}
    (after : Hom second third) (before : Hom first second) : Hom first third where
  toFun := fun value => after.toFun (before.toFun value)
  map_random := fun random => after.map_random (before.map_random random)

@[simp] theorem identity_apply {Ω : Type u} {source : Source Ω} (space : Space source)
    (value : space.Carrier) : identity space value = value := rfl

@[simp] theorem comp_apply {Ω : Type u} {source : Source Ω}
    {first second third : Space source} (after : Hom second third) (before : Hom first second)
    (value : first.Carrier) : comp after before value = after (before value) := rfl

theorem identity_left {Ω : Type u} {source : Source Ω} {domain codomain : Space source}
    (morphism : Hom domain codomain) : comp (identity codomain) morphism = morphism := by
  ext value
  rfl

theorem identity_right {Ω : Type u} {source : Source Ω} {domain codomain : Space source}
    (morphism : Hom domain codomain) : comp morphism (identity domain) = morphism := by
  ext value
  rfl

theorem comp_assoc {Ω : Type u} {source : Source Ω}
    {first second third fourth : Space source}
    (thirdMap : Hom third fourth) (secondMap : Hom second third) (firstMap : Hom first second) :
    comp (comp thirdMap secondMap) firstMap = comp thirdMap (comp secondMap firstMap) := by
  ext value
  rfl

end Hom

namespace Space

@[reducible, expose] def unrestricted {Ω : Type u} (source : Source Ω) (Carrier : Type v) : Space source where
  Carrier := Carrier
  Random := fun _ => True
  constant := fun _ => True.intro
  reparam := fun _ _ => True.intro
  piecewise := fun _ _ => True.intro

@[expose] def sourceObject {Ω : Type u} (source : Source Ω) : Space source where
  Carrier := Ω
  Random := source.Measurable
  constant := source.constant
  reparam := fun outer inner => source.comp outer inner
  piecewise := fun partition branches => source.piecewise partition branches

/-- The one-point quasi-Borel space (`Unit`), used for programs or contexts that
carry no additional input data. -/
@[expose, implicit_reducible] def terminal {Ω : Type u} (source : Source Ω) : Space source where
  Carrier := Unit
  Random := fun _ => True
  constant := fun _ => True.intro
  reparam := fun _ _ => True.intro
  piecewise := fun _ _ => True.intro

@[expose] def terminate {Ω : Type u} {source : Source Ω} (space : Space source) :
    Hom space (terminal source) where
  toFun := fun _ => ()
  map_random := fun _ => True.intro

theorem terminate_unique {Ω : Type u} {source : Source Ω} {space : Space source}
    (morphism : Hom space (terminal source)) : morphism = terminate space := by
  ext value
  cases morphism value
  rfl

/-- The joint quasi-Borel space of pairs `(a, b)` combining two spaces, used to
represent multiple parameters, latent variables, or a variable paired with its
importance weight.

Its carrier is `left.Carrier × right.Carrier`, and a random pair `Ω → A × B` is
admissible exactly when both component projections are admissible in `left` and
`right`. -/
@[expose, implicit_reducible] def product {Ω : Type u} {source : Source Ω} (left right : Space source) : Space source where
  Carrier := left.Carrier × right.Carrier
  Random := fun random =>
    left.Random (fun value => (random value).1) ∧
      right.Random (fun value => (random value).2)
  constant := fun value => ⟨left.constant value.1, right.constant value.2⟩
  reparam := by
    intro reparam random reparamMeasurable randomMeasurable
    exact ⟨left.reparam reparamMeasurable randomMeasurable.1,
      right.reparam reparamMeasurable randomMeasurable.2⟩
  piecewise := by
    intro partition branches partitionMeasurable branchesRandom
    exact ⟨left.piecewise partitionMeasurable
        (fun index => (branchesRandom index).1),
      right.piecewise partitionMeasurable
        (fun index => (branchesRandom index).2)⟩

/-- Projects a pair `(a, b)` onto its first component `a`. -/
@[expose] def first {Ω : Type u} {source : Source Ω} (left right : Space source) :
    Hom (product left right) left where
  toFun := Prod.fst
  map_random := fun random => random.1

/-- Projects a pair `(a, b)` onto its second component `b`. -/
@[expose] def second {Ω : Type u} {source : Source Ω} (left right : Space source) :
    Hom (product left right) right where
  toFun := Prod.snd
  map_random := fun random => random.2

/-- Combines two morphisms sharing the same input into a single morphism
returning the pair `(leftMap x, rightMap x)`. -/
@[expose] def pair {Ω : Type u} {source : Source Ω} {domain left right : Space source}
    (leftMap : Hom domain left) (rightMap : Hom domain right) :
    Hom domain (product left right) where
  toFun := fun value => (leftMap.toFun value, rightMap.toFun value)
  map_random := fun random => ⟨leftMap.map_random random, rightMap.map_random random⟩

@[simp] theorem first_pair {Ω : Type u} {source : Source Ω}
    {domain left right : Space source} (leftMap : Hom domain left) (rightMap : Hom domain right) :
    Hom.comp (first left right) (pair leftMap rightMap) = leftMap := by
  ext value
  rfl

/-- Morphism pairing a fixed left coordinate with the incoming right coordinate. -/
@[expose] def pairLeft {Ω : Type u} {source : Source Ω}
    (left right : Space source) (point : left.Carrier) : Hom right (product left right) :=
  pair (Hom.constant right left point) (Hom.identity right)

/-- Cartesian product of two quasi-Borel morphisms acting componentwise. -/
@[expose] def productMap {Ω : Type u} {source : Source Ω}
    {first second third fourth : Space source}
    (left : Hom first third) (right : Hom second fourth) :
    Hom (product first second) (product third fourth) :=
  pair (Hom.comp left (Space.first first second)) (Hom.comp right (Space.second first second))

/-- Canonical symmetry morphism exchanging coordinates of a binary product. -/
@[expose] def swap {Ω : Type u} {source : Source Ω} (left right : Space source) :
    Hom (product left right) (product right left) :=
  pair (second left right) (first left right)

/-- Canonical associator morphism for nested binary products in quasi-Borel spaces. -/
@[expose] def associate {Ω : Type u} {source : Source Ω} (first second third : Space source) :
    Hom (product (product first second) third) (product first (product second third)) :=
  pair (Hom.comp (Space.first first second) (Space.first (product first second) third))
    (pair (Hom.comp (Space.second first second) (Space.first (product first second) third))
      (Space.second (product first second) third))

@[simp] theorem second_pair {Ω : Type u} {source : Source Ω}
    {domain left right : Space source} (leftMap : Hom domain left) (rightMap : Hom domain right) :
    Hom.comp (second left right) (pair leftMap rightMap) = rightMap := by
  ext value
  rfl

theorem pair_unique {Ω : Type u} {source : Source Ω}
    {domain left right : Space source} (morphism : Hom domain (product left right)) :
    pair (Hom.comp (first left right) morphism) (Hom.comp (second left right) morphism) =
      morphism := by
  ext value
  rfl

end Space

end

end Probability.QuasiBorel
