module

public import Probability.QuasiBorel.Domain.Relation.Admissible
public import Probability.QuasiBorel.Domain.Free

/-!
# Displays and dependent products

A display over a predomain `B` is a predomain with a continuous map to `B`, and
a map of displays commutes with the maps to `B`. Pullback along `p : E → B` is
the refinement of the product `X × E` to the pairs over one point of `B`, the
preimage `Relation.comap X.map p (Relation.equality B)` of equality on `B`. A
dependent product along `p` is a right adjoint to pullback, stated as a
universal arrow: a display `Π_p Y` over `B` with a counit `p^* Π_p Y → Y`
through which every map `p^* X → Y` factors uniquely.

Not every display has one (Pro §5.2, `not_all_displays_have_pi`). Over any
source, let `B = {0 < 1 < 2}` and let `p` include the endpoint chain
`{0 < 2}`, both free predomains, and let `Y` be the equality-ordered pair over
`{0 < 2}`:

- Pulled back along `p`, the halves `{0 < 1}` and `{1 < 2}` of `B` become
  single points over `0` and `2`, and each has a map to `Y`.
- The middle point `{1}` of `B` pulls back to the empty predomain, so the two
  transposes agree there by uniqueness.
- Their values form a chain in `Π_p Y`, which glues to a map out of `B` over
  `B`. Its pullback, composed with the counit, is a section of `Y` over
  `{0 < 2}` that is monotone, which the equality order forbids.

Every map this argument builds out of a finite chain is continuous, and
`Predomain.freeLift` makes it a morphism, so no step needs a measurable source.

Displays are maps of predomains, not a second notion of family: a
`PredomainFamily` is indexed by a quasi-Borel space and its fibres carry their
own orders, while a display is ordered over an ordered base.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

open Probability.Domain

universe u v

variable {Ω : Type u}

namespace Predomain

/-- The chain `0 < 1 < ⋯ < n - 1` as a free predomain over any source. -/
@[expose] noncomputable def finChain (source : Source Ω) (n : Nat) : Predomain.{u, v} source :=
  Predomain.free source (CPO.finOrder.{v} n)

/-- A monotone map of naturals that keeps `[0, m)` inside `[0, n)`, as a map of
finite chains. -/
@[expose] noncomputable def finMap (source : Source Ω) {m n : Nat} (function : Nat → Nat)
    (bounded : ∀ index, index < m → function index < n)
    (monotone : ∀ {first second}, first ≤ second → function first ≤ function second) :
    Hom (finChain.{u, v} source m) (finChain.{u, v} source n) :=
  Predomain.freeLift (finChain source n)
    (fun point => ⟨⟨function point.down.val, bounded _ point.down.isLt⟩⟩)
    (CPO.finOrder_continuous (CPO.finOrder n) _ fun below => monotone below)

/-- A display over `B`: a predomain with a continuous map to `B`. -/
structure Display {source : Source Ω} (B : Predomain.{u, v} source) where
  total : Predomain.{u, v} source
  map : Hom total B

namespace Display

variable {source : Source Ω} {B : Predomain.{u, v} source}

/-- A map of displays over `B`. -/
@[ext] structure Over (X Y : Display B) where
  hom : Hom X.total Y.total
  over : Hom.comp Y.map hom = X.map

/-- Composition of maps over `B`. -/
@[expose] def Over.comp {X Y Z : Display B} (second : Over Y Z) (first : Over X Y) : Over X Z where
  hom := Hom.comp second.hom first.hom
  over := by
    rw [← Hom.comp_assoc, second.over, first.over]

variable {E : Predomain.{u, v} source}

/-- The refinement of `X × E` to the pairs over one point of `B`: the preimage
of equality on `B` along the two maps. -/
@[expose] def pullbackRefinement (p : Hom E B) (X : Display B) :
    Refinement (Predomain.product X.total E) :=
  Relation.comap X.map p (Relation.equality B)

/-- Pullback of a display along `p : E → B`. -/
@[expose] def pullback (p : Hom E B) (X : Display B) : Display E where
  total := Predomain.Refine (Predomain.product X.total E) (pullbackRefinement p X)
  map := Hom.comp (Predomain.second X.total E)
    (Predomain.forget (Predomain.product X.total E) (pullbackRefinement p X))

/-- A point of a pullback lies over one point of `B`. -/
theorem pullback_over (p : Hom E B) (X : Display B) (point : (pullback p X).total.space.Carrier) :
    X.map point.val.1 = p point.val.2 :=
  point.property

/-- Pullback of a map over `B`. -/
@[expose] def pullbackMap (p : Hom E B) {X X' : Display B} (map : Over X X') :
    Over (pullback p X) (pullback p X') where
  hom := Predomain.refine
    (Predomain.pair
      (Hom.comp map.hom (Hom.comp (Predomain.first X.total E)
        (Predomain.forget (Predomain.product X.total E) (pullbackRefinement p X))))
      (Hom.comp (Predomain.second X.total E)
        (Predomain.forget (Predomain.product X.total E) (pullbackRefinement p X))))
    (fun point => (congrArg (fun morphism : Hom X.total B => morphism point.val.1) map.over).trans
      point.property)
  over := Hom.ext fun _ => rfl

/-- Pullback preserves composition. -/
theorem pullbackMap_comp (p : Hom E B) {X Y Z : Display B} (second : Over Y Z)
    (first : Over X Y) :
    pullbackMap p (Over.comp second first) =
      Over.comp (pullbackMap p second) (pullbackMap p first) :=
  Over.ext (Hom.ext fun _ => rfl)

end Display

/-- A dependent product along `p`: a right adjoint to pullback, as a universal
arrow. For every display `Y` over `E` there is a display `Π_p Y` over `B` and a
counit `p^* Π_p Y → Y` through which every map `p^* X → Y` factors uniquely. -/
@[expose] def HasDependentProduct {source : Source Ω} {E B : Predomain.{u, v} source}
    (p : Hom E B) : Prop :=
  ∀ Y : Display E, ∃ (P : Display B) (counit : Display.Over (Display.pullback p P) Y),
    ∀ (X : Display B) (map : Display.Over (Display.pullback p X) Y),
      ∃ transpose : Display.Over X P,
        Display.Over.comp counit (Display.pullbackMap p transpose) = map ∧
          ∀ other : Display.Over X P,
            Display.Over.comp counit (Display.pullbackMap p other) = map → other = transpose

/-- The endpoint chain `{0 < 2}` included in `{0 < 1 < 2}`. -/
@[expose] noncomputable def endpoints (source : Source Ω) :
    Hom (finChain.{u, v} source 2) (finChain.{u, v} source 3) :=
  finMap source (fun index => 2 * index) (fun _ below => by omega)
    (fun below => Nat.mul_le_mul_left 2 below)

namespace Endpoints

variable (source : Source Ω)

/-- The point `k` of the chain `0 < ⋯ < n - 1`. -/
private abbrev at' {n : Nat} (k : Nat) (below : k < n) :
    (finChain.{u, v} source n).space.Carrier :=
  ⟨⟨k, below⟩⟩

private theorem fin_ext {n : Nat} {first second : ULift.{v} (Fin n)}
    (equal : first.down.val = second.down.val) : first = second :=
  congrArg ULift.up (Fin.ext equal)

/-- The equality-ordered pair over `{0 < 2}`. -/
private noncomputable def twoPoint : Display (finChain.{u, v} source 2) where
  total := Predomain.free source (CPO.discrete (ULift.{v} (Fin 2)))
  map := Predomain.freeLift (finChain source 2) (fun point => point)
    (CPO.continuous_from_discrete _ _)

/-- A sub-chain of `{0 < 1 < 2}` as a display. -/
private noncomputable def part (m offset : Nat) (bounded : m + offset ≤ 3) :
    Display (finChain.{u, v} source 3) where
  total := finChain source m
  map := finMap source (fun index => index + offset) (fun _ below => by omega)
    (fun below => Nat.add_le_add_right below offset)

/-- The middle point `{1}` sits in both halves. -/
private noncomputable def middle (offset : Nat) (bounded : 2 + offset ≤ 3) :
    Display.Over (part.{u, v} source 1 1 (by omega)) (part source 2 offset bounded) where
  hom := finMap source (fun _ => 1 - offset) (fun _ _ => by omega) (fun _ => Nat.le_refl _)
  over := Hom.ext fun point => by
    obtain ⟨⟨index, inside⟩⟩ := point
    exact fin_ext (show 1 - offset + offset = index + 1 by omega)

end Endpoints

open Endpoints in
/-- Predomains are not locally cartesian closed: pullback along the endpoint
inclusion has no right adjoint, over every source. -/
theorem not_all_displays_have_pi (source : Source Ω) :
    ¬ HasDependentProduct (endpoints.{u, v} source) := by
  intro product
  obtain ⟨P, counit, universal⟩ := product (Endpoints.twoPoint source)
  -- A point of a pullback along the endpoints lies over an even point of `B`.
  have even : ∀ {m offset : Nat} (bounded : m + offset ≤ 3)
      (point : (Display.pullback (endpoints source)
        (part.{u, v} source m offset bounded)).total.space.Carrier),
      point.val.1.down.val + offset = 2 * point.val.2.down.val := fun _ point =>
    congrArg (fun value => value.down.val)
      (Display.pullback_over (endpoints source) (part source _ _ _) point)
  -- Each half pulls back to one point, which has a map to the pair over it.
  have toPair : ∀ (offset : Nat) (bounded : 2 + offset ≤ 3) (label : Nat) (inside : label < 2),
      (∀ point : (Display.pullback (endpoints source)
        (part.{u, v} source 2 offset bounded)).total.space.Carrier,
          point.val.2.down.val = label) →
      Display.Over (Display.pullback (endpoints source) (part source 2 offset bounded))
        (Endpoints.twoPoint source) := fun offset bounded label inside fixed =>
    { hom := Hom.constant _ _ ⟨⟨label, inside⟩⟩
      over := Hom.ext fun point => fin_ext (fixed point).symm }
  have leftFixed : ∀ point : (Display.pullback (endpoints source)
      (part.{u, v} source 2 0 (by omega))).total.space.Carrier,
        point.val.2.down.val = 0 := fun point => by
    have := even (m := 2) (offset := 0) (by omega) point
    have := point.val.1.down.isLt
    show point.val.2.down.val = 0
    omega
  have rightFixed : ∀ point : (Display.pullback (endpoints source)
      (part.{u, v} source 2 1 (by omega))).total.space.Carrier,
        point.val.2.down.val = 1 := fun point => by
    have := even (m := 2) (offset := 1) (by omega) point
    have := point.val.1.down.isLt
    show point.val.2.down.val = 1
    omega
  obtain ⟨left, _, _⟩ := universal (part source 2 0 (by omega))
    (toPair 0 (by omega) 0 (by omega) leftFixed)
  obtain ⟨right, _, _⟩ := universal (part source 2 1 (by omega))
    (toPair 1 (by omega) 1 (by omega) rightFixed)
  -- The middle point pulls back to nothing, so the transposes agree on it.
  have empty : ∀ point : (Display.pullback (endpoints source)
      (part.{u, v} source 1 1 (by omega))).total.space.Carrier, False := fun point => by
    have := even (m := 1) (offset := 1) (by omega) point
    have := point.val.1.down.isLt
    omega
  let restricted := Display.Over.comp left (middle source 0 (by omega))
  obtain ⟨_, _, unique⟩ := universal (part source 1 1 (by omega))
    (Display.Over.comp counit (Display.pullbackMap (endpoints source) restricted))
  have agree : Display.Over.comp right (middle source 1 (by omega)) = restricted :=
    (unique _ (Display.Over.ext (Hom.ext fun point => (empty point).elim))).trans
      (unique restricted rfl).symm
  have joined : right.hom (at' source 0 (by omega)) = left.hom (at' source 1 (by omega)) :=
    congrArg (fun over : Display.Over _ P => over.hom (at' source 0 (by omega))) agree
  -- The transposes glue to a map out of `B` over `B`.
  let values : Nat → P.total.space.Carrier := fun index =>
    match index with
    | 0 => left.hom (at' source 0 (by omega))
    | 1 => left.hom (at' source 1 (by omega))
    | _ => right.hom (at' source 1 (by omega))
  have leftRises : P.total.order.le (values 0) (values 1) :=
    left.hom.property.monotone (x := at' source 0 (by omega)) (y := at' source 1 (by omega))
      (show 0 ≤ 1 by omega)
  have rightRises : P.total.order.le (values 1) (values 2) :=
    (congrArg (fun value => P.total.order.le value (values 2)) joined).mp
      (right.hom.property.monotone (x := at' source 0 (by omega)) (y := at' source 1 (by omega))
        (show 0 ≤ 1 by omega))
  have rises : ∀ {first second : Nat}, first < 3 → second < 3 → first ≤ second →
      P.total.order.le (values first) (values second) := by
    intro first second firstBelow secondBelow below
    match first, second, firstBelow, secondBelow, below with
    | 0, 0, _, _, _ => exact P.total.order.refl _
    | 1, 1, _, _, _ => exact P.total.order.refl _
    | 2, 2, _, _, _ => exact P.total.order.refl _
    | 0, 1, _, _, _ => exact leftRises
    | 1, 2, _, _, _ => exact rightRises
    | 0, 2, _, _, _ => exact P.total.order.trans leftRises rightRises
    | _ + 1, 0, _, _, below => omega
    | 2, 1, _, _, below => omega
    | _ + 3, _, below, _, _ => omega
    | _, _ + 3, _, below, _ => omega
  let glued : Display.Over ⟨finChain source 3, Hom.identity _⟩ P :=
    { hom := Predomain.freeLift P.total (fun point => values point.down.val)
        (CPO.finOrder_continuous _ _ fun {first second} below =>
          rises first.down.isLt second.down.isLt below)
      over := Hom.ext fun point => by
        obtain ⟨⟨index, inside⟩⟩ := point
        have overLeft := fun point : (part.{u, v} source 2 0 (by omega)).total.space.Carrier =>
          congrArg (fun morphism : Hom _ _ => morphism point) left.over
        have overRight := fun point : (part.{u, v} source 2 1 (by omega)).total.space.Carrier =>
          congrArg (fun morphism : Hom _ _ => morphism point) right.over
        match index, inside with
        | 0, _ => exact overLeft (at' source 0 (by omega))
        | 1, _ => exact overLeft (at' source 1 (by omega))
        | 2, _ => exact overRight (at' source 1 (by omega))
        | _ + 3, inside => omega }
  -- Its pullback, through the counit, is a monotone section of the pair.
  let section' := Display.Over.comp counit (Display.pullbackMap (endpoints source) glued)
  let diagonal : Hom (finChain source 2)
      (Display.pullback (endpoints source) ⟨finChain source 3, Hom.identity _⟩).total :=
    Predomain.refine (Predomain.pair (endpoints source) (Hom.identity _)) (fun _ => rfl)
  have lies : ∀ point, (Endpoints.twoPoint source).map (section'.hom (diagonal point)) = point :=
    fun point => congrArg (fun morphism : Hom _ _ => morphism (diagonal point)) section'.over
  have same : section'.hom (diagonal (at' source 0 (by omega))) =
      section'.hom (diagonal (at' source 1 (by omega))) :=
    (Hom.comp section'.hom diagonal).property.monotone (x := at' source 0 (by omega))
      (y := at' source 1 (by omega)) (show 0 ≤ 1 by omega)
  have collapsed := congrArg (fun value => value.down.val)
    (((lies _).symm.trans (congrArg (Endpoints.twoPoint source).map same)).trans (lies _))
  exact Nat.zero_ne_one collapsed

end Predomain

end

end Probability.QuasiBorel.Domain
