module

public import Probability.Domain.Function
public import Probability.QuasiBorel.CartesianClosed
public import Probability.QuasiBorel.Pi
public import Probability.QuasiBorel.Subtype
public import Probability.QuasiBorel.Sum
public import Probability.QuasiBorel.Initial

namespace Probability.QuasiBorel.Domain

public section

universe u v w

open Probability.Domain

structure Predomain {Ω : Type u} (source : Source Ω) where
  space : Space.{u, v} source
  order : CPO space.Carrier
  random_sup : ∀ (c : Nat → Ω → space.Carrier)
    (hc : ∀ seed, order.Chain (fun n => c n seed)),
    (∀ n, space.Random (c n)) →
    space.Random (fun seed => order.sup (fun n => c n seed) (hc seed))

variable {Ω : Type u} {source : Source Ω}

abbrev Hom (D E : Predomain source) :=
  {f : QuasiBorel.Hom D.space E.space // D.order.Continuous E.order f.toFun}

namespace Hom

variable {D E F : Predomain source}

instance : CoeFun (Hom D E) (fun _ => D.space.Carrier → E.space.Carrier) where
  coe := fun f => f.val.toFun

 theorem ext {f g : Hom D E} (h : ∀ x, f x = g x) : f = g :=
  Subtype.ext (QuasiBorel.Hom.ext h)

@[expose] def identity (D : Predomain source) : Hom D D :=
  ⟨QuasiBorel.Hom.identity D.space, CPO.Continuous.identity D.order⟩

@[expose] def constant (D E : Predomain source) (x : E.space.Carrier) : Hom D E :=
  ⟨QuasiBorel.Hom.constant D.space E.space x, CPO.Continuous.constant D.order E.order x⟩

@[expose] def comp (g : Hom E F) (f : Hom D E) : Hom D F :=
  ⟨QuasiBorel.Hom.comp g.val f.val, g.property.comp f.property⟩

 theorem identity_left (f : Hom D E) : comp (identity E) f = f := ext (fun _ => rfl)
 theorem identity_right (f : Hom D E) : comp f (identity D) = f := ext (fun _ => rfl)
 theorem comp_assoc {G : Predomain source} (h : Hom F G) (g : Hom E F) (f : Hom D E) :
    comp (comp h g) f = comp h (comp g f) := ext (fun _ => rfl)

/-- Composition with an injective map cancels on the left. -/
theorem cancel_left {first second : Hom D E} (function : Hom E F)
    (injective : ∀ left right, function left = function right → left = right)
    (equal : comp function first = comp function second) : first = second :=
  ext (fun point => injective _ _ (congrArg (fun composite : Hom D F => composite point) equal))

end Hom

/-- A fixed function between predomains preserves random elements and is
continuous. This is the property that makes it a `Hom`, without choosing one. -/
@[expose] def IsHom (D E : Predomain source) (f : D.space.Carrier → E.space.Carrier) : Prop :=
  (∀ {random : Ω → D.space.Carrier}, D.space.Random random →
      E.space.Random (fun seed => f (random seed))) ∧
    D.order.Continuous E.order f

namespace IsHom

variable {D E : Predomain source} {f g : D.space.Carrier → E.space.Carrier}

/-- The morphism of a function with `IsHom`. -/
@[expose] def hom (holds : IsHom D E f) : Hom D E := ⟨⟨f, holds.1⟩, holds.2⟩

theorem hom_apply (holds : IsHom D E f) (point : D.space.Carrier) : holds.hom point = f point :=
  rfl

theorem congr (equal : ∀ point, f point = g point) (holds : IsHom D E f) : IsHom D E g :=
  funext equal ▸ holds

end IsHom

theorem Hom.isHom {D E : Predomain source} (f : Hom D E) : IsHom D E f :=
  ⟨f.val.map_random, f.property⟩

theorem IsHom.hom_isHom {D E : Predomain source} (f : Hom D E) : (Hom.isHom f).hom = f :=
  Hom.ext (fun _ => rfl)

namespace Predomain

/-- A predomain on a space is determined by its order. -/
theorem eq_of_order {space : Space.{u, v} source} {first second : CPO space.Carrier}
    (same : first.le = second.le) {firstSup secondSup} :
    Predomain.mk space first firstSup = Predomain.mk space second secondSup := by
  obtain rfl := CPO.eq_of_le same
  rfl

@[expose] def discrete (space : Space source) : Predomain source where
  space := space
  order := CPO.discrete space.Carrier
  random_sup := fun _ _ hr => hr 0

/-- The order of `discrete space` is equality. -/
theorem discrete_le_iff (space : Space source) (first second : space.Carrier) :
    (discrete space).order.le first second ↔ first = second :=
  Iff.rfl

/-- The random families of `discrete space` are those of `space`. -/
theorem discrete_random_iff (space : Space source) (family : Ω → space.Carrier) :
    (discrete space).space.Random family ↔ space.Random family :=
  Iff.rfl

/-- A quasi-Borel morphism out of a space is continuous from its discrete
predomain into any predomain. -/
@[expose] def discreteMap {D : Space source} {B : Predomain source} (f : QuasiBorel.Hom D B.space) :
    Hom (discrete D) B :=
  ⟨f, CPO.continuous_from_discrete _ _⟩

/-- Every continuous map out of a discrete predomain is `discreteMap` of its
quasi-Borel morphism. -/
theorem discrete_full {D : Space source} {B : Predomain source} (f : Hom (discrete D) B) :
    discreteMap f.val = f := Hom.ext (fun _ => rfl)

@[expose, implicit_reducible] def unrestricted (source : Source Ω) {α : Type v} (D : CPO α) : Predomain source where
  space := Space.unrestricted source α
  order := D
  random_sup := fun _ _ _ => True.intro

@[expose, implicit_reducible] def powerset (source : Source Ω) (α : Type v) : Predomain source :=
  unrestricted source (CPO.powerset α)

@[expose] def product (D E : Predomain source) : Predomain source where
  space := Space.product D.space E.space
  order := D.order.product E.order
  random_sup := fun c hc hr =>
    ⟨D.random_sup (fun n seed => (c n seed).1) (fun seed i j h => (hc seed i j h).1)
      (fun n => (hr n).1),
     E.random_sup (fun n seed => (c n seed).2) (fun seed i j h => (hc seed i j h).2)
      (fun n => (hr n).2)⟩

@[expose] def pi {ι : Type w} (D : ι → Predomain source) : Predomain source where
  space := Space.pi (fun i => (D i).space)
  order := CPO.pi (fun i => (D i).order)
  random_sup := fun c hc hr i => (D i).random_sup (fun n seed => c n seed i)
    (fun seed n m h => hc seed n m h i) (fun n => hr n i)

@[expose] def first (D E : Predomain source) : Hom (product D E) D :=
  ⟨Space.first D.space E.space, CPO.continuous_first _ _⟩

@[expose] def second (D E : Predomain source) : Hom (product D E) E :=
  ⟨Space.second D.space E.space, CPO.continuous_second _ _⟩

@[expose] def pair {D E F : Predomain source} (f : Hom D E) (g : Hom D F) :
    Hom D (product E F) := ⟨Space.pair f.val g.val, f.property.pair g.property⟩

 theorem first_pair {D E F : Predomain source} (f : Hom D E) (g : Hom D F) :
    Hom.comp (first E F) (pair f g) = f := Hom.ext (fun _ => rfl)

 theorem second_pair {D E F : Predomain source} (f : Hom D E) (g : Hom D F) :
    Hom.comp (second E F) (pair f g) = g := Hom.ext (fun _ => rfl)

/-- The symmetry `D × E → E × D`, exchanging the coordinates. -/
@[expose] def swap (D E : Predomain source) : Hom (product D E) (product E D) :=
  pair (second D E) (first D E)

 theorem pair_unique {D E F : Predomain source} (f : Hom D (product E F)) :
    pair (Hom.comp (first E F) f) (Hom.comp (second E F) f) = f := Hom.ext (fun _ => rfl)

/-- The product of two maps, acting on each coordinate. -/
def productMap {D E D' E' : Predomain source} (f : Hom D D') (g : Hom E E') :
    Hom (product D E) (product D' E') :=
  pair (Hom.comp f (first D E)) (Hom.comp g (second D E))

theorem productMap_apply {D E D' E' : Predomain source} (f : Hom D D') (g : Hom E E')
    (x : D.space.Carrier) (y : E.space.Carrier) : productMap f g (x, y) = (f x, g y) :=
  id rfl

theorem productMap_identity (D E : Predomain source) :
    productMap (Hom.identity D) (Hom.identity E) = Hom.identity (product D E) :=
  Hom.ext (fun _ => rfl)

theorem productMap_comp {D E D' E' D'' E'' : Predomain source} (f' : Hom D' D'')
    (g' : Hom E' E'') (f : Hom D D') (g : Hom E E') :
    productMap (Hom.comp f' f) (Hom.comp g' g) = Hom.comp (productMap f' g') (productMap f g) :=
  Hom.ext (fun _ => rfl)

@[expose] def terminal (source : Source Ω) : Predomain source :=
  discrete (Space.terminal source)

@[expose] def terminate (D : Predomain source) : Hom D (terminal source) :=
  Hom.constant D (terminal source) ()

 theorem terminate_unique (D : Predomain source) (f : Hom D (terminal source)) :
    f = terminate D := by
  apply Hom.ext
  intro x
  exact @Subsingleton.elim Unit _ (f x) ()

/-- The empty predomain. -/
@[expose] def initial (source : Source Ω) : Predomain.{u, v} source :=
  discrete (Space.initial source)

/-- Booleans, the two-point coproduct of the terminal space, ordered by equality. -/
@[expose] def boolean (source : Source Ω) : Predomain.{u, 0} source :=
  discrete (Space.sum (Space.terminal source) (Space.terminal source))

/-- Negation, the swap of the two summands. -/
@[expose] def negation (source : Source Ω) : Hom (boolean source) (boolean source) :=
  discreteMap (Space.copair (Space.inr (Space.terminal source) (Space.terminal source))
    (Space.inl (Space.terminal source) (Space.terminal source)))

@[expose] def project {ι : Type w} (D : ι → Predomain source) (i : ι) :
    Hom (pi D) (D i) :=
  ⟨Space.project (fun i => (D i).space) i,
    ⟨fun h => h i, fun _ _ => rfl⟩⟩

@[expose] def tuple {ι : Type w} {D : Predomain source} {E : ι → Predomain source}
    (f : ∀ i, Hom D (E i)) : Hom D (pi E) :=
  ⟨Space.tuple (fun i => (f i).val),
    ⟨fun h i => (f i).property.monotone h,
     fun c hc => funext (fun i => (f i).property.preserves c hc)⟩⟩

 theorem project_tuple {ι : Type w} {D : Predomain source} {E : ι → Predomain source}
    (f : ∀ i, Hom D (E i)) (i : ι) : Hom.comp (project E i) (tuple f) = f i :=
  Hom.ext (fun _ => rfl)

 theorem tuple_unique {ι : Type w} {D : Predomain source} {E : ι → Predomain source}
    (f : Hom D (pi E)) : tuple (fun i => Hom.comp (project E i) f) = f :=
  Hom.ext (fun _ => rfl)

/-- The identity along an equation of indices, between the predomains a family
assigns to them. -/
def transport {α : Sort w} (F : α → Predomain.{u, v} source) {i j : α} (same : i = j) :
    Hom (F i) (F j) :=
  same ▸ Hom.identity (F i)

theorem transport_rfl {α : Sort w} (F : α → Predomain.{u, v} source) (i : α) :
    transport F (rfl : i = i) = Hom.identity (F i) :=
  id rfl

theorem transport_trans {α : Sort w} (F : α → Predomain.{u, v} source) {i j k : α}
    (first : i = j) (second : j = k) :
    Hom.comp (transport F second) (transport F first) = transport F (first.trans second) := by
  subst first
  subst second
  rfl

theorem transport_apply {α : Sort w} (F : α → Predomain.{u, v} source) {i j : α} (same : i = j)
    (point : (F i).space.Carrier) :
    transport F same point = cast (congrArg (fun index => (F index).space.Carrier) same) point := by
  subst same
  rfl

open Classical in
/-- Replacement of one component of a product over any index type. Indices are
compared classically against the one fixed index `j`. -/
noncomputable def piUpdate {ι : Type w} (D : ι → Predomain.{u, v} source) (j : ι) :
    Hom (product (pi D) (D j)) (pi D) :=
  tuple fun i => if same : j = i then Hom.comp (transport D same) (second (pi D) (D j))
    else Hom.comp (project D i) (first (pi D) (D j))

open Classical in
theorem piUpdate_same {ι : Type w} (D : ι → Predomain.{u, v} source) (j : ι)
    (function : (pi D).space.Carrier) (point : (D j).space.Carrier) :
    piUpdate D j (function, point) j = point := by
  show (if same : j = j then Hom.comp (transport D same) (second (pi D) (D j))
    else Hom.comp (project D j) (first (pi D) (D j))) (function, point) = point
  rw [dite_eq_left rfl]
  rfl

open Classical in
theorem piUpdate_other {ι : Type w} (D : ι → Predomain.{u, v} source) {i j : ι}
    (function : (pi D).space.Carrier) (point : (D j).space.Carrier) (other : i ≠ j) :
    piUpdate D j (function, point) i = function i := by
  show (if same : j = i then Hom.comp (transport D same) (second (pi D) (D j))
    else Hom.comp (project D i) (first (pi D) (D j))) (function, point) = function i
  rw [dite_eq_right (fun same => other same.symm)]
  rfl

end Predomain

end

end Probability.QuasiBorel.Domain
