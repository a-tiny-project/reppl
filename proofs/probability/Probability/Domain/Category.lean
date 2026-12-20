module

public import Probability.Domain.Chain

/-!
# Order-enriched categories

An order-enriched category has a CPO of morphisms between any two objects,
and composition is continuous in each argument. Continuity in each argument
gives joint continuity: composing two chains is the supremum of the stagewise
composites. Opposites, binary products and products of families are again
order-enriched. On `Kᵒᵖ × K`, exchanging the two components is a
contravariant involution, `swap`.

A functor between order-enriched categories preserves identities and
composition. Local continuity, continuity of its action on each hom-CPO, is a
separate property. A mixed-variance functor is a functor out of `Kᵒᵖ × K`. A
natural transformation between two functors, `OrderFunctor.Hom`, is a morphism
at each object commuting with their actions; it needs no local continuity.
-/

set_option autoImplicit false

namespace Probability.Domain

public section

universe u v w x y

/-- An `ωCpo`-enriched category on objects `Obj`: every hom-set is a CPO, and
composition is continuous in each argument. -/
structure OrderCategory (Obj : Type u) where
  Hom : Obj → Obj → Type v
  order : (source target : Obj) → CPO (Hom source target)
  identity : (object : Obj) → Hom object object
  comp : {first second third : Obj} → Hom second third → Hom first second → Hom first third
  identity_left : ∀ {source target : Obj} (morphism : Hom source target),
    comp (identity target) morphism = morphism
  identity_right : ∀ {source target : Obj} (morphism : Hom source target),
    comp morphism (identity source) = morphism
  comp_assoc : ∀ {first second third fourth : Obj} (last : Hom third fourth)
    (middle : Hom second third) (initial : Hom first second),
    comp (comp last middle) initial = comp last (comp middle initial)
  comp_continuous_left : ∀ {first second third : Obj} (before : Hom first second),
    (order second third).Continuous (order first third) (fun after => comp after before)
  comp_continuous_right : ∀ {first second third : Obj} (after : Hom second third),
    (order first second).Continuous (order first third) (fun before => comp after before)

namespace OrderCategory

variable {Obj : Type u}

/-- The enrichment order on one hom-set. -/
abbrev le (K : OrderCategory.{u, v} Obj) {source target : Obj}
    (left right : K.Hom source target) : Prop :=
  (K.order source target).le left right

section Laws

variable (K : OrderCategory.{u, v} Obj)

theorem le_refl {source target : Obj} (morphism : K.Hom source target) :
    K.le morphism morphism :=
  (K.order source target).refl morphism

theorem le_trans {source target : Obj} {first second third : K.Hom source target}
    (below : K.le first second) (above : K.le second third) : K.le first third :=
  (K.order source target).trans below above

theorem le_antisymm {source target : Obj} {left right : K.Hom source target}
    (below : K.le left right) (above : K.le right left) : left = right :=
  (K.order source target).antisymm below above

/-- Composition is monotone in both arguments. -/
theorem comp_mono {first second third : Obj} {after after' : K.Hom second third}
    {before before' : K.Hom first second} (afterBelow : K.le after after')
    (beforeBelow : K.le before before') : K.le (K.comp after before) (K.comp after' before') :=
  K.le_trans ((K.comp_continuous_left before).monotone afterBelow)
    ((K.comp_continuous_right after').monotone beforeBelow)

/-- Composing two chains gives the supremum of the stagewise composites. -/
theorem comp_sup {first second third : Obj} (after : Nat → K.Hom second third)
    (afterChain : (K.order second third).Chain after) (before : Nat → K.Hom first second)
    (beforeChain : (K.order first second).Chain before) :
    K.comp ((K.order second third).sup after afterChain)
        ((K.order first second).sup before beforeChain) =
      (K.order first third).sup (fun index => K.comp (after index) (before index))
        (fun _ _ below => K.comp_mono (afterChain _ _ below) (beforeChain _ _ below)) := by
  rw [(K.comp_continuous_left _).preserves after afterChain]
  simp only [(K.comp_continuous_right _).preserves before beforeChain]
  exact CPO.sup_diagonal (K.order first third) (fun outer inner => K.comp (after outer) (before inner))
    (fun outerBelow innerBelow => K.comp_mono (afterChain _ _ outerBelow)
      (beforeChain _ _ innerBelow))

end Laws

/-- An isomorphism in an enriched category. -/
structure Iso (K : OrderCategory.{u, v} Obj) (source target : Obj) where
  hom : K.Hom source target
  inv : K.Hom target source
  inv_hom : K.comp inv hom = K.identity source
  hom_inv : K.comp hom inv = K.identity target

/-- The opposite category, with the same hom orders. -/
@[expose] def opposite (K : OrderCategory.{u, v} Obj) : OrderCategory.{u, v} Obj where
  Hom := fun source target => K.Hom target source
  order := fun source target => K.order target source
  identity := K.identity
  comp := fun after before => K.comp before after
  identity_left := fun morphism => K.identity_right morphism
  identity_right := fun morphism => K.identity_left morphism
  comp_assoc := fun last middle initial => (K.comp_assoc initial middle last).symm
  comp_continuous_left := fun before => K.comp_continuous_right before
  comp_continuous_right := fun after => K.comp_continuous_left after

/-- The product of two enriched categories, ordered componentwise. -/
@[expose] def product {Obj' : Type x} (K : OrderCategory.{u, v} Obj)
    (L : OrderCategory.{x, y} Obj') : OrderCategory.{max u x, max v y} (Obj × Obj') where
  Hom := fun source target => K.Hom source.1 target.1 × L.Hom source.2 target.2
  order := fun source target => (K.order source.1 target.1).product (L.order source.2 target.2)
  identity := fun object => (K.identity object.1, L.identity object.2)
  comp := fun after before => (K.comp after.1 before.1, L.comp after.2 before.2)
  identity_left := fun morphism =>
    Prod.ext (K.identity_left morphism.1) (L.identity_left morphism.2)
  identity_right := fun morphism =>
    Prod.ext (K.identity_right morphism.1) (L.identity_right morphism.2)
  comp_assoc := fun last middle initial =>
    Prod.ext (K.comp_assoc last.1 middle.1 initial.1) (L.comp_assoc last.2 middle.2 initial.2)
  comp_continuous_left := fun before =>
    ⟨fun below => ⟨(K.comp_continuous_left before.1).monotone below.1,
        (L.comp_continuous_left before.2).monotone below.2⟩,
      fun _ _ => Prod.ext ((K.comp_continuous_left before.1).preserves _ _)
        ((L.comp_continuous_left before.2).preserves _ _)⟩
  comp_continuous_right := fun after =>
    ⟨fun below => ⟨(K.comp_continuous_right after.1).monotone below.1,
        (L.comp_continuous_right after.2).monotone below.2⟩,
      fun _ _ => Prod.ext ((K.comp_continuous_right after.1).preserves _ _)
        ((L.comp_continuous_right after.2).preserves _ _)⟩

/-- The product of a family of enriched categories, ordered pointwise. -/
@[expose] def pi {I : Type w} {Obj : I → Type u}
    (K : ∀ index, OrderCategory.{u, v} (Obj index)) :
    OrderCategory.{max w u, max w v} (∀ index, Obj index) where
  Hom := fun source target => ∀ index, (K index).Hom (source index) (target index)
  order := fun source target =>
    CPO.pi (fun index => (K index).order (source index) (target index))
  identity := fun object index => (K index).identity (object index)
  comp := fun after before index => (K index).comp (after index) (before index)
  identity_left := fun morphism =>
    funext (fun index => (K index).identity_left (morphism index))
  identity_right := fun morphism =>
    funext (fun index => (K index).identity_right (morphism index))
  comp_assoc := fun last middle initial =>
    funext (fun index => (K index).comp_assoc (last index) (middle index) (initial index))
  comp_continuous_left := fun before =>
    ⟨fun below index => ((K index).comp_continuous_left (before index)).monotone (below index),
      fun _ _ => funext (fun index =>
        ((K index).comp_continuous_left (before index)).preserves _ _)⟩
  comp_continuous_right := fun after =>
    ⟨fun below index => ((K index).comp_continuous_right (after index)).monotone (below index),
      fun _ _ => funext (fun index =>
        ((K index).comp_continuous_right (after index)).preserves _ _)⟩

/-! ### The swap of `Kᵒᵖ × K` -/

/-- The contravariant involution `(A, B) ↦ (B, A)` of `Kᵒᵖ × K`, on morphisms. -/
@[expose] def swap (K : OrderCategory.{u, v} Obj) {source target : Obj × Obj}
    (morphism : (K.opposite.product K).Hom source target) :
    (K.opposite.product K).Hom (target.2, target.1) (source.2, source.1) :=
  (morphism.2, morphism.1)

/-- The component of a morphism of `Kᵒᵖ × K` in `Kᵒᵖ`, as a morphism of `K`. -/
@[expose] def first (K : OrderCategory.{u, v} Obj) {source target : Obj × Obj}
    (morphism : (K.opposite.product K).Hom source target) : K.Hom target.1 source.1 :=
  morphism.1

/-- The component of a morphism of `Kᵒᵖ × K` in `K`. -/
@[expose] def second (K : OrderCategory.{u, v} Obj) {source target : Obj × Obj}
    (morphism : (K.opposite.product K).Hom source target) : K.Hom source.2 target.2 :=
  morphism.2

end OrderCategory

/-- A functor between enriched categories. Local continuity is a separate
property, `OrderFunctor.LocallyContinuous`. -/
structure OrderFunctor {Obj : Type u} {Obj' : Type x} (K : OrderCategory.{u, v} Obj)
    (L : OrderCategory.{x, y} Obj') where
  obj : Obj → Obj'
  map : {source target : Obj} → K.Hom source target → L.Hom (obj source) (obj target)
  map_identity : ∀ object, map (K.identity object) = L.identity (obj object)
  map_comp : ∀ {first second third : Obj} (after : K.Hom second third)
    (before : K.Hom first second), map (K.comp after before) = L.comp (map after) (map before)

namespace OrderFunctor

variable {Obj : Type u} {Obj' : Type x} {K : OrderCategory.{u, v} Obj}
  {L : OrderCategory.{x, y} Obj'}

/-- The action on each hom-set is continuous. -/
@[expose] def LocallyContinuous (F : OrderFunctor K L) : Prop :=
  ∀ source target, (K.order source target).Continuous (L.order (F.obj source) (F.obj target))
    (fun morphism => F.map morphism)

/-- A locally continuous functor is monotone on each hom-set. -/
theorem LocallyContinuous.monotone {F : OrderFunctor K L} (continuous : F.LocallyContinuous)
    {source target : Obj} {left right : K.Hom source target} (below : K.le left right) :
    L.le (F.map left) (F.map right) :=
  (continuous source target).monotone below

/-- The constant functor at `object`: every morphism goes to its identity. -/
@[expose] def constant (K : OrderCategory.{u, v} Obj) (L : OrderCategory.{x, y} Obj')
    (object : Obj') : OrderFunctor K L where
  obj _ := object
  map _ := L.identity object
  map_identity _ := rfl
  map_comp _ _ := (L.identity_left _).symm

/-- A natural transformation: a morphism at each object, commuting with the
two functors' actions. -/
structure Hom (A B : OrderFunctor K L) where
  component : ∀ object, L.Hom (A.obj object) (B.obj object)
  natural : ∀ {source target : Obj} (morphism : K.Hom source target),
    L.comp (B.map morphism) (component source) = L.comp (component target) (A.map morphism)

namespace Hom

variable {A B C D : OrderFunctor K L}

/-- Natural transformations are equal when their components are. -/
theorem ext {first second : Hom A B}
    (equal : ∀ object, first.component object = second.component object) : first = second := by
  obtain ⟨component, _⟩ := first
  obtain ⟨component', _⟩ := second
  obtain rfl : component = component' := funext equal
  rfl

/-- The identity transformation. -/
@[expose] def identity (A : OrderFunctor K L) : Hom A A where
  component object := L.identity (A.obj object)
  natural _ := (L.identity_right _).trans (L.identity_left _).symm

/-- Composition of transformations, `after` after `before`. -/
@[expose] def comp (after : Hom B C) (before : Hom A B) : Hom A C where
  component object := L.comp (after.component object) (before.component object)
  natural morphism :=
    ((L.comp_assoc _ _ _).symm.trans
      (congrArg (fun composite => L.comp composite _) (after.natural morphism))).trans
      ((L.comp_assoc _ _ _).trans
        ((congrArg (L.comp _) (before.natural morphism)).trans (L.comp_assoc _ _ _).symm))

theorem identity_comp (transformation : Hom A B) :
    (identity B).comp transformation = transformation :=
  ext fun _ => L.identity_left _

theorem comp_identity (transformation : Hom A B) :
    transformation.comp (identity A) = transformation :=
  ext fun _ => L.identity_right _

theorem comp_assoc (last : Hom C D) (middle : Hom B C) (initial : Hom A B) :
    (last.comp middle).comp initial = last.comp (middle.comp initial) :=
  ext fun _ => L.comp_assoc _ _ _

end Hom

end OrderFunctor

/-- A mixed-variance functor `Kᵒᵖ × K → L`. -/
abbrev MixedVariance {Obj : Type u} {Obj' : Type x} (K : OrderCategory.{u, v} Obj)
    (L : OrderCategory.{x, y} Obj') :=
  OrderFunctor (K.opposite.product K) L

/-! ### Initial objects and algebras -/

namespace OrderCategory

variable {Obj : Type u}

/-- An initial object: exactly one morphism to every object. -/
@[expose] def IsInitial (K : OrderCategory.{u, v} Obj) (zero : Obj) : Prop :=
  ∀ target, Nonempty (K.Hom zero target) ∧ ∀ left right : K.Hom zero target, left = right

end OrderCategory

namespace OrderFunctor

variable {Obj : Type u} {K : OrderCategory.{u, v} Obj}

/-- An algebra of an endofunctor: a carrier with a structure morphism. -/
structure Algebra (F : OrderFunctor K K) where
  carrier : Obj
  structureMap : K.Hom (F.obj carrier) carrier

/-- A morphism of algebras: a carrier morphism commuting with the structure
morphisms. -/
structure Algebra.Hom {F : OrderFunctor K K} (first second : Algebra F) where
  map : K.Hom first.carrier second.carrier
  commutes : K.comp map first.structureMap = K.comp second.structureMap (F.map map)

/-- An initial algebra: exactly one carrier morphism of algebras to every
algebra. -/
def Algebra.IsInitial {F : OrderFunctor K K} (algebra : Algebra F) : Prop :=
  ∀ target : Algebra F, Nonempty (Algebra.Hom algebra target) ∧
    ∀ left right : Algebra.Hom algebra target, left.map = right.map

/-- When `zero` and `F zero` are both initial, every structure morphism makes
`zero` the initial algebra: the carrier morphism out of `zero` is unique, and
both sides of its square are morphisms out of `F zero`. -/
theorem initial_algebra (F : OrderFunctor K K) (zero : Obj) (isInitial : K.IsInitial zero)
    (image : K.IsInitial (F.obj zero)) (structureMap : K.Hom (F.obj zero) zero) :
    (⟨zero, structureMap⟩ : Algebra F).IsInitial := fun target =>
  have map : K.Hom zero target.carrier := Classical.choice (isInitial target.carrier).1
  ⟨⟨⟨map, (image target.carrier).2 _ _⟩⟩,
    fun left right => (isInitial target.carrier).2 left.map right.map⟩

end OrderFunctor

end

end Probability.Domain
