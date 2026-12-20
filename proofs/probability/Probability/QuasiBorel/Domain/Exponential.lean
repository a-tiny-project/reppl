module

public import Probability.Domain.Category
public import Probability.QuasiBorel.Domain.Space

namespace Probability.QuasiBorel.Domain.Predomain

public section

universe u v

open Probability.Domain

variable {Ω : Type u} {source : Source Ω}

@[expose] def homSup (D E : Predomain source) (c : Nat → Hom D E)
    (hc : ∀ x, E.order.Chain (fun n => c n x)) : Hom D E :=
  ⟨{ toFun := fun x => E.order.sup (fun n => c n x) (hc x)
     map_random := fun {random} hr => E.random_sup (fun n seed => c n (random seed))
       (fun seed => hc (random seed)) (fun n => (c n).val.map_random hr) },
   CPO.continuous_sup (fun n => (c n).val.toFun) (fun n => (c n).property) hc⟩

@[expose] def homOrder (D E : Predomain source) : CPO (Hom D E) where
  le := fun f g => ∀ x, E.order.le (f x) (g x)
  refl := fun f x => E.order.refl (f x)
  trans := fun h k x => E.order.trans (h x) (k x)
  antisymm := fun h k => Hom.ext (fun x => E.order.antisymm (h x) (k x))
  sup := fun c hc => homSup D E c (fun x i j h => hc i j h x)
  below_sup := fun c _ n x => E.order.below_sup (fun n => c n x) _ n
  sup_least := fun _ _ b h x => E.order.sup_least _ _ (b x) (fun n => h n x)

@[expose] def exponential (D E : Predomain source) : Predomain source where
  space := (Space.exponential D.space E.space).subtype
    (fun f => D.order.Continuous E.order f.toFun)
  order := homOrder D E
  random_sup := by
    intro c hc hr pair hp
    exact E.random_sup (fun n seed => (c n (pair seed).1).val.toFun (pair seed).2)
      (fun seed i j h => hc (pair seed).1 i j h (pair seed).2)
      (fun n => hr n hp)

@[expose] def forgetContinuous (D E : Predomain source) (f : Hom D E) :
    CPO.Hom D.order E.order := ⟨f.val.toFun, f.property⟩

 theorem continuous_forget (D E : Predomain source) :
    (homOrder D E).Continuous (D.order.function E.order) (forgetContinuous D E) where
  monotone := fun h => h
  preserves := fun _ _ => rfl

@[expose] def evaluate (D E : Predomain source) : Hom (product (exponential D E) D) E :=
  ⟨{ toFun := fun p => p.1.val.toFun p.2
     map_random := fun {random} hr => hr.1
       (randomPair := fun seed => (seed, (random seed).2)) ⟨source.identity, hr.2⟩ },
   (CPO.continuous_evaluate D.order E.order).comp
     (((continuous_forget D E).comp (CPO.continuous_first _ _)).pair
       (CPO.continuous_second _ _))⟩

@[expose] def curry {D E F : Predomain source} (f : Hom (product D E) F) :
    Hom D (exponential E F) := by
  let g : QuasiBorel.Hom D.space (exponential E F).space :=
    (Space.curry f.val).subtypeLift _ (fun x =>
      f.property.comp ((CPO.Continuous.constant E.order D.order x).pair
        (CPO.Continuous.identity E.order)))
  refine ⟨g, ?_⟩
  refine { monotone := ?_, preserves := ?_ }
  · intro x y h z
    exact f.property.monotone ⟨h, E.order.refl z⟩
  · intro c hc
    apply Hom.ext
    intro y
    have h := f.property.preserves (fun n => (c n, y))
      (fun i j h => ⟨hc i j h, E.order.refl y⟩)
    change f.val (D.order.sup c hc, y) = F.order.sup (fun n => f.val (c n, y)) _
    simpa only [product, CPO.product, E.order.sup_const] using h

@[expose] def uncurry {D E F : Predomain source} (f : Hom D (exponential E F)) :
    Hom (product D E) F :=
  Hom.comp (evaluate E F) (pair (Hom.comp f (first D E)) (second D E))

 theorem uncurry_curry {D E F : Predomain source} (f : Hom (product D E) F) :
    uncurry (curry f) = f := Hom.ext (fun _ => rfl)

 theorem curry_uncurry {D E F : Predomain source} (f : Hom D (exponential E F)) :
    curry (uncurry f) = f := Hom.ext (fun _ => Hom.ext (fun _ => rfl))

 theorem curry_unique {D E F : Predomain source} (f : Hom (product D E) F)
    (g : Hom D (exponential E F)) (h : uncurry g = f) : g = curry f := by
  rw [← h, curry_uncurry]

/-! ### The category of predomains -/

/-- Predomains over `source` and continuous maps, ordered pointwise. -/
@[expose, reducible] def totalCategory (source : Source Ω) :
    OrderCategory.{max u (v + 1), v} (Predomain.{u, v} source) where
  Hom := fun D E => Hom D E
  order := fun D E => homOrder D E
  identity := fun D => Hom.identity D
  comp := fun after before => Hom.comp after before
  identity_left := fun morphism => Hom.identity_left morphism
  identity_right := fun morphism => Hom.identity_right morphism
  comp_assoc := fun last middle initial => Hom.comp_assoc last middle initial
  comp_continuous_left := fun before =>
    ⟨fun below point => below (before point), fun _ _ => Hom.ext (fun _ => rfl)⟩
  comp_continuous_right := fun after =>
    ⟨fun below point => after.property.monotone (below point),
      fun _ _ => Hom.ext (fun _ => after.property.preserves _ _)⟩

/-! ### Pointwise products of functors into predomains -/

section Pointwise

universe x y z

variable {Obj : Type x} {K : OrderCategory.{x, y} Obj}

/-- The pointwise product of two functors into predomains, at independent
carrier universes. -/
@[expose] def pointwiseProduct (A : OrderFunctor K (totalCategory.{u, v} source))
    (B : OrderFunctor K (totalCategory.{u, z} source)) :
    OrderFunctor K (totalCategory.{u, max v z} source) where
  obj object := product (A.obj object) (B.obj object)
  map morphism := productMap (A.map morphism) (B.map morphism)
  map_identity object := by
    rw [A.map_identity, B.map_identity]
    exact productMap_identity _ _
  map_comp after before := by
    rw [A.map_comp, B.map_comp]
    exact productMap_comp _ _ _ _

/-- The pointwise product of two natural transformations. -/
@[expose] def pointwiseProductMap {A C : OrderFunctor K (totalCategory.{u, v} source)}
    {B D : OrderFunctor K (totalCategory.{u, z} source)}
    (f : OrderFunctor.Hom A C) (g : OrderFunctor.Hom B D) :
    OrderFunctor.Hom (pointwiseProduct A B) (pointwiseProduct C D) where
  component object := productMap (f.component object) (g.component object)
  natural morphism := (productMap_comp _ _ _ _).symm.trans
    (((congrArg (fun left => productMap left _) (f.natural morphism)).trans
      (congrArg (productMap _) (g.natural morphism))).trans (productMap_comp _ _ _ _))

theorem pointwiseProductMap_identity (A : OrderFunctor K (totalCategory.{u, v} source))
    (B : OrderFunctor K (totalCategory.{u, z} source)) :
    pointwiseProductMap (OrderFunctor.Hom.identity A) (OrderFunctor.Hom.identity B) =
      OrderFunctor.Hom.identity (pointwiseProduct A B) :=
  OrderFunctor.Hom.ext fun _ => productMap_identity _ _

theorem pointwiseProductMap_comp {A C E : OrderFunctor K (totalCategory.{u, v} source)}
    {B D F : OrderFunctor K (totalCategory.{u, z} source)}
    (f' : OrderFunctor.Hom C E) (g' : OrderFunctor.Hom D F) (f : OrderFunctor.Hom A C)
    (g : OrderFunctor.Hom B D) :
    pointwiseProductMap (f'.comp f) (g'.comp g) =
      (pointwiseProductMap f' g').comp (pointwiseProductMap f g) :=
  OrderFunctor.Hom.ext fun _ => productMap_comp _ _ _ _

end Pointwise

/-- A predomain is initial exactly when it accepts no random element. A point
would give an accepted constant element, and a map into `initial` carries every
accepted element to one that `initial` refuses. -/
theorem isInitial_iff_no_random (D : Predomain.{u, v} source) :
    (totalCategory source).IsInitial D ↔ ∀ plot, ¬ D.space.Random plot := by
  constructor
  · intro isInitial plot accepted
    obtain ⟨map⟩ := (isInitial (initial.{u, v} source)).1
    exact Space.initial_no_random _ (map.val.map_random accepted)
  · intro noPlot target
    have empty : D.space.Carrier → False := fun point => noPlot _ (D.space.constant point)
    exact ⟨⟨⟨⟨fun point => (empty point).elim, fun accepted => (noPlot _ accepted).elim⟩,
        ⟨fun {lower} _ => (empty lower).elim, fun chain _ => (empty (chain 0)).elim⟩⟩⟩,
      fun left right => Hom.ext (fun point => (empty point).elim)⟩

/-- Over an inhabited source, a predomain with no points is initial. -/
theorem isInitial_of_empty [Nonempty Ω] (D : Predomain.{u, v} source)
    (empty : D.space.Carrier → False) : (totalCategory source).IsInitial D :=
  (isInitial_iff_no_random D).mpr fun plot _ => empty (plot (Classical.choice inferInstance))

/-- The empty predomain is initial over every source. -/
theorem initial_isInitial (source : Source Ω) :
    (totalCategory source).IsInitial (initial.{u, v} source) :=
  (isInitial_iff_no_random _).mpr fun plot => Space.initial_no_random plot

/-- Evaluation at the empty tuple: maps out of the nullary product are their
one value, `(1 ⇒ X) ≅ X`. -/
def exponentialUnit {source : Source Ω} (X : Predomain.{u, v} source) :
    (totalCategory source).Iso
      (exponential (Predomain.pi (fun index : PEmpty.{v + 1} => index.elim)) X) X where
  hom := Hom.comp (evaluate _ X)
    (pair (Hom.identity _) (Hom.constant _ _ (fun index => index.elim)))
  inv := curry (first X _)
  inv_hom := Hom.ext (fun morphism => Hom.ext (fun _ =>
    congrArg morphism.val.toFun (funext (fun index => index.elim))))
  hom_inv := Hom.ext (fun _ => rfl)

/-- Lawvere's fixed-point argument: if `B` has an endomap `flip` with no fixed
point, then `D ⇒ B` is not a retract of `D`: there is no `roll : (D ⇒ B) → D`
with a left inverse `unroll : D → (D ⇒ B)`. The diagonal
`d x = flip (unroll x x)` is a morphism, and at `x = roll d` the retraction
gives `d x = flip (d x)`. So the pure recursive type `μ D. D ⇒ B` has no model,
over any source; with `B` the Booleans and `flip` negation, `μ D. D ⇒ Bool` has
none. -/
theorem no_pure_negative_type (D B : Predomain source) (flip : Hom B B)
    (moves : ∀ value, flip value ≠ value) :
    ¬ ∃ (roll : Hom (exponential D B) D) (unroll : Hom D (exponential D B)),
      Hom.comp unroll roll = Hom.identity _ := by
  rintro ⟨roll, unroll, retraction⟩
  let diagonal : Hom D B :=
    Hom.comp flip (Hom.comp (evaluate D B) (pair unroll (Hom.identity D)))
  have back : unroll (roll diagonal) = diagonal :=
    congrArg (fun morphism : Hom (exponential D B) (exponential D B) => morphism diagonal)
      retraction
  have fixed : flip (diagonal (roll diagonal)) = diagonal (roll diagonal) := by
    change _ = flip ((unroll (roll diagonal)).val.toFun (roll diagonal))
    rw [back]
  exact moves _ fixed

end

end Probability.QuasiBorel.Domain.Predomain
