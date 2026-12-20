module

public import Probability.QuasiBorel.Domain.Refinement

/-!
# Regional readings over arbitrary logical regions

A region of a predomain is an arbitrary predicate on its carrier, with no
closure or measurability premise. Its subtype need not carry a predomain: the
induced order may fail to be a CPO. Continuity on a region is therefore tested
by probes, continuous maps whose image lies in the region. A regional reading
is one pointwise function on the region whose composite with every probe is a
morphism of predomains (`IsHom`). Uniform precomposition of readings at a fixed
probe level uses a regional argument whose values land in the region read
(`Regional.precomp`, `Regional.precompHom`).

Probes live at one fixed carrier level `q`, independent of the context's level.
Composition with a probe never changes its domain, so precomposition,
weakening and substitution keep `q`. A user fixes one `q` at least as large as
every context, argument and result carrier level it reads; finite products and
exponentials of those stay at that bound. The subspace and refinement
comparisons hold for readings tested at the level `max v q`, where `v` is the
context's carrier level: they read along the inclusion, widened by a product
with the nullary-product unit at `q`. Independence of the readings from `q` is
not claimed.

Constant probes identify the pointwise function with the natural family of
probe readings (`Regional.ofNatural_toNatural`, `Regional.toNatural_ofNatural`).
At the level `max v q`, the quasi-Borel subspace reading is a consequence,
through the equality-ordered subspace probe domain (`Regional.toSubspace`), and
on a region where the order is equality the two coincide
(`Regional.ofSubspaceDiscrete`). At the same level, on a refinement's predicate,
the regional predomain is the exponential out of the refinement
(`Regional.ofRefineHom_toRefineHom`). A binder
extends a region by ignoring the bound coordinate; readings over the extension,
tested at `max b q`, are readings into the exponential at `q`, and at the common
level `max b q` the two regional predomains correspond (`Regional.curryHom`,
`Regional.uncurryHom`). A regional argument substitutes into them.

The readings form a predomain, with the pointwise order and the joint plot
condition: a random family of readings is random in the exponential along every
probe (`regional`).
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain

public section

universe u v w x y b q

open Probability.Domain
open Predomain

variable {Ω : Type u} {source : Source Ω}

set_option hygiene false in
set_option quotPrecheck false in
/-- The nullary product, the unit predomain at the probe level `q`. -/
local notation "unit" =>
  Predomain.pi (fun index : PEmpty.{q + 1} => PEmpty.elim (C := Predomain.{u, q} _) index)

/-- A logical region of a predomain: an arbitrary predicate on its carrier. -/
abbrev Region (D : Predomain.{u, v} source) : Type v := D.space.Carrier → Prop

/-- A probe of a region at the probe level `q`: a continuous map whose image
lies in the region. -/
structure Probe {D : Predomain.{u, v} source} (S : Region D)
    (E : Predomain.{u, q} source) where
  map : Hom E D
  lands : ∀ point, S (map point)

namespace Probe

variable {D : Predomain.{u, v} source} {S : Region D}

theorem ext {E : Predomain.{u, q} source} {first second : Probe S E}
    (equal : first.map = second.map) : first = second := by
  cases first
  cases second
  cases equal
  rfl

/-- A probe composed with a morphism between probe-level predomains. -/
def comp {E F : Predomain.{u, q} source} (probe : Probe S E) (g : Hom F E) : Probe S F :=
  ⟨Hom.comp probe.map g, fun point => probe.lands (g point)⟩

theorem comp_map {E F : Predomain.{u, q} source} (probe : Probe S E) (g : Hom F E) :
    (probe.comp g).map = Hom.comp probe.map g :=
  id rfl

/-- The point of the probe, as an element of the region. -/
def at_ {E : Predomain.{u, q} source} (probe : Probe S E) (point : E.space.Carrier) :
    {d // S d} :=
  ⟨probe.map point, probe.lands point⟩

theorem at_val {E : Predomain.{u, q} source} (probe : Probe S E) (point : E.space.Carrier) :
    (probe.at_ point).val = probe.map point :=
  id rfl

end Probe

/-- A regional reading at the probe level `q`: one pointwise value on the
logical subtype, whose composite with every probe is a morphism. The value
carrier is small; the quantification over probes sits inside a Prop. -/
structure Regional {D : Predomain.{u, v} source} (S : Region D)
    (Y : Predomain.{u, y} source) : Type (max v y) where
  value : {d // S d} → Y.space.Carrier
  along : ∀ {E : Predomain.{u, q} source} (probe : Probe S E),
    IsHom E Y (fun point => value (probe.at_ point))

namespace Regional

variable {D : Predomain.{u, v} source} {S : Region D} {Y : Predomain.{u, y} source}

theorem ext {f g : Regional.{u, v, y, q} S Y} (equal : ∀ d, f.value d = g.value d) :
    f = g := by
  cases f
  cases g
  cases funext equal
  rfl

/-- The reading along a probe, recovered from `along` with no choice. -/
def read (f : Regional.{u, v, y, q} S Y) {E : Predomain.{u, q} source} (probe : Probe S E) :
    Hom E Y :=
  (f.along probe).hom

theorem read_apply (f : Regional.{u, v, y, q} S Y) {E : Predomain.{u, q} source}
    (probe : Probe S E) (point : E.space.Carrier) :
    f.read probe point = f.value (probe.at_ point) :=
  id rfl

theorem read_comp (f : Regional.{u, v, y, q} S Y) {E F : Predomain.{u, q} source}
    (probe : Probe S E) (g : Hom F E) :
    f.read (probe.comp g) = Hom.comp (f.read probe) g :=
  Hom.ext (fun _ => rfl)

/-- A morphism defined on the whole context is regional on every region. -/
def ofHom (S : Region D) (f : Hom D Y) : Regional.{u, v, y, q} S Y :=
  ⟨fun d => f d.val, fun probe => Hom.isHom (Hom.comp f probe.map)⟩

theorem ofHom_value (S : Region D) (f : Hom D Y) (d : {d // S d}) :
    (ofHom.{u, v, y, q} S f).value d = f d.val :=
  id rfl

/-- A reading on the full region, tested at the level `max v q`, is a
morphism: read along the identity probe widened by the unit, then insert the
unit. -/
def toHom (f : Regional.{u, v, y, max v q} (fun _ : D.space.Carrier => True) Y) : Hom D Y :=
  Hom.comp (f.read ⟨first D unit, fun _ => trivial⟩)
    (Predomain.pair (Hom.identity D) (Hom.constant _ _ (fun index => index.elim)))

theorem toHom_apply (f : Regional.{u, v, y, max v q} (fun _ : D.space.Carrier => True) Y)
    (point : D.space.Carrier) : toHom.{u, v, y, q} f point = f.value ⟨point, trivial⟩ :=
  id rfl

/-- On the full region at the level `max v q`, readings are exactly
morphisms. -/
theorem toHom_ofHom (f : Hom D Y) :
    toHom.{u, v, y, q} (ofHom.{u, v, y, max v q} (fun _ => True) f) = f :=
  Hom.ext fun _ => rfl

theorem ofHom_toHom (f : Regional.{u, v, y, max v q} (fun _ : D.space.Carrier => True) Y) :
    ofHom (fun _ => True) (toHom.{u, v, y, q} f) = f :=
  Regional.ext fun _ => rfl

/-- Postcomposition with a morphism. -/
def postcomp {Z : Predomain.{u, x} source} (h : Hom Y Z) (f : Regional.{u, v, y, q} S Y) :
    Regional.{u, v, x, q} S Z :=
  ⟨fun d => h (f.value d), fun probe => Hom.isHom (Hom.comp h (f.read probe))⟩

theorem postcomp_value {Z : Predomain.{u, x} source} (h : Hom Y Z)
    (f : Regional.{u, v, y, q} S Y) (d : {d // S d}) :
    (f.postcomp h).value d = h (f.value d) :=
  id rfl

/-- Pairing of two readings on the same region. -/
def pair {Z : Predomain.{u, x} source} (f : Regional.{u, v, y, q} S Y)
    (g : Regional.{u, v, x, q} S Z) : Regional.{u, v, max y x, q} S (product Y Z) :=
  ⟨fun d => (f.value d, g.value d),
    fun probe => Hom.isHom (Predomain.pair (f.read probe) (g.read probe))⟩

theorem pair_value {Z : Predomain.{u, x} source} (f : Regional.{u, v, y, q} S Y)
    (g : Regional.{u, v, x, q} S Z) (d : {d // S d}) :
    (f.pair g).value d = (f.value d, g.value d) :=
  id rfl

end Regional

/-! ### The natural-family presentation -/

/-- The constant probe at a point of the region, from the nullary-product unit at
the probe level. -/
def constantProbe {D : Predomain.{u, v} source} {S : Region D} (d : {d // S d}) :
    Probe.{u, v, q} S unit :=
  ⟨Hom.constant _ D d.val, fun _ => d.property⟩

/-- Natural families of morphisms over the probes of a region. -/
structure NaturalFamily {D : Predomain.{u, v} source} (S : Region D)
    (Y : Predomain.{u, y} source) where
  along : ∀ {E : Predomain.{u, q} source}, Probe S E → Hom E Y
  natural : ∀ {E F : Predomain.{u, q} source} (probe : Probe S E) (g : Hom F E),
    along (probe.comp g) = Hom.comp (along probe) g

namespace Regional

variable {D : Predomain.{u, v} source} {S : Region D} {Y : Predomain.{u, y} source}

/-- A natural family is read pointwise at the constant probes. -/
theorem natural_constant (family : NaturalFamily.{u, v, y, q} S Y)
    {E : Predomain.{u, q} source} (probe : Probe S E) (e : E.space.Carrier) :
    family.along (constantProbe (probe.at_ e)) (fun index => index.elim) =
      family.along probe e := by
  have equal : constantProbe.{u, v, q} (probe.at_ e) = probe.comp (Hom.constant _ E e) :=
    Probe.ext (Hom.ext (fun _ => rfl))
  rw [equal, family.natural]
  rfl

/-- The natural family of probe readings. -/
def toNatural (f : Regional.{u, v, y, q} S Y) : NaturalFamily.{u, v, y, q} S Y :=
  ⟨fun probe => f.read probe, fun probe g => f.read_comp probe g⟩

/-- The pointwise value of a natural family, read at the constant probes. -/
def ofNatural (family : NaturalFamily.{u, v, y, q} S Y) : Regional.{u, v, y, q} S Y :=
  ⟨fun d => family.along (constantProbe.{u, v, q} d) (fun index => index.elim), fun probe =>
    IsHom.congr (fun e => (natural_constant family probe e).symm)
      (Hom.isHom (family.along probe))⟩

/-- Constant probes identify the pointwise value of a natural family: the two
presentations are one datum. -/
theorem ofNatural_toNatural (f : Regional.{u, v, y, q} S Y) : ofNatural (toNatural f) = f :=
  Regional.ext (fun _ => rfl)

theorem toNatural_ofNatural (family : NaturalFamily.{u, v, y, q} S Y) :
    toNatural (ofNatural family) = family := by
  cases family with
  | mk along natural =>
    simp only [toNatural, NaturalFamily.mk.injEq]
    exact funext fun E => funext fun probe =>
      Hom.ext (fun e => natural_constant ⟨along, natural⟩ probe e)

end Regional

/-! ### The quasi-Borel subspace reading -/

/-- The equality-ordered subspace probe domain of a region: its quasi-Borel
subspace ordered by equality, not by the order the context induces, widened to
the probe level by a product with the nullary-product unit. -/
def subspace {D : Predomain.{u, v} source} (S : Region D) : Predomain.{u, max v q} source :=
  product (discrete (D.space.subtype S)) unit

/-- The inclusion of the widened subspace is a probe. -/
def subspaceProbe {D : Predomain.{u, v} source} (S : Region D) :
    Probe.{u, v, max v q} S (subspace.{u, v, q} S) :=
  ⟨Hom.comp (⟨D.space.subtypeVal S, CPO.continuous_from_discrete _ _⟩ :
      Hom (discrete (D.space.subtype S)) D) (first _ _),
    fun pair => pair.1.property⟩

namespace Regional

variable {D : Predomain.{u, v} source} {S : Region D} {Y : Predomain.{u, y} source}

/-- Every regional reading tested at the level `max v q` is a quasi-Borel map on
the subspace of its region, read along the widened inclusion. -/
def toSubspace (f : Regional.{u, v, y, max v q} S Y) :
    QuasiBorel.Hom (D.space.subtype S) Y.space where
  toFun := f.value
  map_random := fun {random} accepted =>
    (f.along (subspaceProbe.{u, v, q} S)).1
      (random := fun seed => (random seed, fun index => index.elim))
      ⟨accepted, (unit).space.constant (fun index => index.elim)⟩

theorem toSubspace_apply (f : Regional.{u, v, y, max v q} S Y) (d : {d // S d}) :
    toSubspace.{u, v, y, q} f d = f.value d :=
  id rfl

/-- A subspace map continuous along every probe is a regional reading. -/
def ofSubspace (g : QuasiBorel.Hom (D.space.subtype S) Y.space)
    (continuous : ∀ {E : Predomain.{u, q} source} (probe : Probe S E),
      E.order.Continuous Y.order (fun e => g (probe.at_ e))) :
    Regional.{u, v, y, q} S Y :=
  ⟨g.toFun, fun probe =>
    ⟨fun accepted => g.map_random (probe.map.val.map_random accepted), continuous probe⟩⟩

theorem ofSubspace_value (g : QuasiBorel.Hom (D.space.subtype S) Y.space)
    (continuous : ∀ {E : Predomain.{u, q} source} (probe : Probe S E),
      E.order.Continuous Y.order (fun e => g (probe.at_ e))) (d : {d // S d}) :
    (ofSubspace g continuous).value d = g d :=
  id rfl

/-- A subspace map is a regional reading at the level `max v q` exactly when it
is continuous along every probe at that level. -/
theorem subspace_iff (g : QuasiBorel.Hom (D.space.subtype S) Y.space) :
    (∃ f : Regional.{u, v, y, max v q} S Y, toSubspace.{u, v, y, q} f = g) ↔
      ∀ {E : Predomain.{u, max v q} source} (probe : Probe S E),
        E.order.Continuous Y.order (fun e => g (probe.at_ e)) := by
  constructor
  · rintro ⟨f, rfl⟩ E probe
    exact (f.along probe).2
  · intro continuous
    exact ⟨ofSubspace g continuous, QuasiBorel.Hom.ext (fun _ => rfl)⟩

end Regional

/-- On a region where the context's order is equality, a probe sends every
chain to a constant chain, so every function on the region is continuous along
it. -/
theorem Probe.continuous_of_discrete {D : Predomain.{u, v} source} {S : Region D}
    (equality : ∀ a b, S a → S b → D.order.le a b → a = b) {Y : Predomain.{u, y} source}
    {E : Predomain.{u, q} source} (probe : Probe S E) (g : {d // S d} → Y.space.Carrier) :
    E.order.Continuous Y.order (fun e => g (probe.at_ e)) := by
  have constant : ∀ {a b}, E.order.le a b → probe.at_ a = probe.at_ b :=
    fun below => Subtype.ext
      (equality _ _ (probe.lands _) (probe.lands _) (probe.map.property.monotone below))
  refine ⟨fun below => constant below ▸ Y.order.refl _, fun chain increasing => ?_⟩
  have top : probe.at_ (E.order.sup chain increasing) = probe.at_ (chain 0) :=
    (constant (E.order.below_sup chain increasing 0)).symm
  have rest : (fun n => g (probe.at_ (chain n))) = fun _ => g (probe.at_ (chain 0)) :=
    funext fun n => congrArg g (constant (increasing 0 n (Nat.zero_le n))).symm
  show g (probe.at_ (E.order.sup chain increasing)) = _
  rw [top, CPO.sup_congr _ _ (fun _ _ _ => Y.order.refl _) rest, CPO.sup_const]

namespace Regional

variable {D : Predomain.{u, v} source} {S : Region D} {Y : Predomain.{u, y} source}

/-- On a region where the context's order is equality, every quasi-Borel map on
the subspace is a regional reading. -/
def ofSubspaceDiscrete (equality : ∀ a b, S a → S b → D.order.le a b → a = b)
    (g : QuasiBorel.Hom (D.space.subtype S) Y.space) : Regional.{u, v, y, q} S Y :=
  ofSubspace g (fun probe => probe.continuous_of_discrete equality g)

/-- On a region where the context's order is equality, regional readings tested
at the level `max v q` are exactly the quasi-Borel maps on the subspace. -/
theorem ofSubspaceDiscrete_toSubspace (equality : ∀ a b, S a → S b → D.order.le a b → a = b)
    (f : Regional.{u, v, y, max v q} S Y) :
    ofSubspaceDiscrete equality (toSubspace.{u, v, y, q} f) = f :=
  Regional.ext (fun _ => rfl)

theorem toSubspace_ofSubspaceDiscrete (equality : ∀ a b, S a → S b → D.order.le a b → a = b)
    (g : QuasiBorel.Hom (D.space.subtype S) Y.space) :
    toSubspace.{u, v, y, q} (ofSubspaceDiscrete.{u, v, y, max v q} equality g) = g :=
  QuasiBorel.Hom.ext (fun _ => rfl)

end Regional

/-! ### Restriction, precomposition and substitution -/

/-- A probe pushed through a regional argument whose values land in another
region: its map is the argument's reading along the probe, at the same probe
level. -/
def Probe.push {D : Predomain.{u, v} source} {S : Region D} {D' : Predomain.{u, x} source}
    {S' : Region D'} (argument : Regional.{u, v, x, q} S D') (lands : ∀ d, S' (argument.value d))
    {E : Predomain.{u, q} source} (probe : Probe S E) : Probe S' E :=
  ⟨argument.read probe, fun point => lands (probe.at_ point)⟩

theorem Probe.push_map {D : Predomain.{u, v} source} {S : Region D}
    {D' : Predomain.{u, x} source} {S' : Region D'} (argument : Regional.{u, v, x, q} S D')
    (lands : ∀ d, S' (argument.value d)) {E : Predomain.{u, q} source} (probe : Probe S E) :
    (probe.push argument lands).map = argument.read probe :=
  id rfl

namespace Regional

variable {D : Predomain.{u, v} source} {Y : Predomain.{u, y} source}

/-- Precomposition along a regional argument whose values land in the region
read. Each probe of the argument's region is pushed through the argument, at the
same probe level. A morphism carrying one region into another is the argument
`ofHom`. -/
def precomp {D' : Predomain.{u, x} source} {S : Region D} {S' : Region D'}
    (f : Regional.{u, v, y, q} S Y) (argument : Regional.{u, x, v, q} S' D)
    (lands : ∀ d, S (argument.value d)) : Regional.{u, x, y, q} S' Y :=
  ⟨fun d => f.value ⟨argument.value d, lands d⟩, fun probe => f.along (probe.push argument lands)⟩

theorem precomp_value {D' : Predomain.{u, x} source} {S : Region D} {S' : Region D'}
    (f : Regional.{u, v, y, q} S Y) (argument : Regional.{u, x, v, q} S' D)
    (lands : ∀ d, S (argument.value d)) (d : {d // S' d}) :
    (f.precomp argument lands).value d = f.value ⟨argument.value d, lands d⟩ :=
  id rfl

theorem read_precomp {D' : Predomain.{u, x} source} {S : Region D} {S' : Region D'}
    (f : Regional.{u, v, y, q} S Y) (argument : Regional.{u, x, v, q} S' D)
    (lands : ∀ d, S (argument.value d)) {E : Predomain.{u, q} source} (probe : Probe S' E) :
    (f.precomp argument lands).read probe = f.read (probe.push argument lands) :=
  id rfl

/-- Restriction along an inclusion of regions: the same underlying morphism along
each probe. -/
def restrict {S T : Region D} (inclusion : ∀ d, S d → T d) (f : Regional.{u, v, y, q} T Y) :
    Regional.{u, v, y, q} S Y :=
  f.precomp (ofHom S (Hom.identity D)) (fun d => inclusion d.val d.property)

theorem restrict_value {S T : Region D} (inclusion : ∀ d, S d → T d)
    (f : Regional.{u, v, y, q} T Y) (d : {d // S d}) :
    (f.restrict inclusion).value d = f.value ⟨d.val, inclusion d.val d.property⟩ :=
  id rfl

theorem restrict_id {S : Region D} (f : Regional.{u, v, y, q} S Y) :
    f.restrict (fun _ holds => holds) = f :=
  Regional.ext (fun _ => rfl)

theorem restrict_restrict {S T V : Region D} (first : ∀ d, S d → T d)
    (second : ∀ d, T d → V d) (f : Regional.{u, v, y, q} V Y) :
    (f.restrict second).restrict first = f.restrict (fun d holds => second d (first d holds)) :=
  Regional.ext (fun _ => rfl)

/-- Precomposing twice is precomposing once, along the first argument
precomposed with the second. -/
theorem precomp_precomp {D' : Predomain.{u, x} source} {D'' : Predomain.{u, w} source}
    {S : Region D} {S' : Region D'} {S'' : Region D''} (f : Regional.{u, v, y, q} S Y)
    (first : Regional.{u, x, v, q} S' D) (second : Regional.{u, w, x, q} S'' D')
    (lands : ∀ d, S (first.value d)) (lands' : ∀ d, S' (second.value d)) :
    (f.precomp first lands).precomp second lands' =
      f.precomp (first.precomp second lands')
        (fun d => (first.precomp_value second lands' d) ▸ lands _) :=
  Regional.ext (fun _ => rfl)

/-- The extension of a region by a binder: a pair lies in it when its context
coordinate does, matching RePPL's `point.2` convention. -/
abbrev extend {D : Predomain.{u, v} source} (S : Region D) (B : Predomain.{u, b} source) :
    Region (product B D) :=
  fun pair => S pair.2

/-- Weakening: a reading ignores the bound coordinate. -/
def weaken {S : Region D} (B : Predomain.{u, b} source) (f : Regional.{u, v, y, q} S Y) :
    Regional.{u, max b v, y, q} (extend S B) Y :=
  f.precomp (ofHom (extend S B) (second B D)) (fun d => d.property)

theorem weaken_value {S : Region D} (B : Predomain.{u, b} source)
    (f : Regional.{u, v, y, q} S Y) (pair : {d // extend S B d}) :
    (f.weaken B).value pair = f.value ⟨pair.val.2, pair.property⟩ :=
  id rfl

/-- Substitution of a regional argument into a reading over the extended region:
precomposition along the argument paired with the context, which keeps their
correlation along every probe. -/
def substitute {S : Region D} {B : Predomain.{u, b} source} (a : Regional.{u, v, b, q} S B)
    (body : Regional.{u, max b v, y, q} (extend S B) Y) : Regional.{u, v, y, q} S Y :=
  body.precomp (a.pair (ofHom S (Hom.identity D))) (fun d => d.property)

theorem substitute_value {S : Region D} {B : Predomain.{u, b} source}
    (a : Regional.{u, v, b, q} S B) (body : Regional.{u, max b v, y, q} (extend S B) Y)
    (d : {d // S d}) :
    (a.substitute body).value d = body.value ⟨(a.value d, d.val), d.property⟩ :=
  id rfl

/-- Substituting into a weakened reading returns the reading. -/
theorem substitute_weaken {S : Region D} {B : Predomain.{u, b} source}
    (a : Regional.{u, v, b, q} S B) (f : Regional.{u, v, y, q} S Y) :
    a.substitute (f.weaken B) = f :=
  Regional.ext (fun _ => rfl)

/-- Uncurrying: a reading into the exponential evaluates at the bound
coordinate. -/
def uncurry {S : Region D} {B : Predomain.{u, b} source}
    (f : Regional.{u, v, max b y, q} S (exponential B Y)) :
    Regional.{u, max b v, y, q} (extend S B) Y :=
  ⟨fun pair => (f.value ⟨pair.val.2, pair.property⟩).val.toFun pair.val.1, fun probe =>
    Hom.isHom (Hom.comp (evaluate B Y)
      (Predomain.pair (f.read (probe.push (ofHom (extend S B) (second B D)) (fun d => d.property)))
        (Hom.comp (first B D) probe.map)))⟩

theorem uncurry_value {S : Region D} {B : Predomain.{u, b} source}
    (f : Regional.{u, v, max b y, q} S (exponential B Y)) (pair : {d // extend S B d}) :
    (uncurry f).value pair = (f.value ⟨pair.val.2, pair.property⟩).val.toFun pair.val.1 :=
  id rfl

/-- The probe of the extended region at a context point, from `B` widened to the
probe level. -/
def pointProbe {S : Region D} (B : Predomain.{u, b} source) (d : {d // S d}) :
    Probe.{u, max b v, max b q} (extend S B) (product B unit) :=
  ⟨Predomain.pair (first B _) (Hom.constant _ D d.val), fun _ => d.property⟩

/-- The probe of the extended region over a context probe: the bound coordinate
varies freely beside the probe. -/
def productProbe {S : Region D} (B : Predomain.{u, b} source) {E : Predomain.{u, q} source}
    (probe : Probe S E) : Probe.{u, max b v, max b q} (extend S B) (product B E) :=
  ⟨Predomain.pair (first B E) (Hom.comp probe.map (second B E)), fun pair => probe.lands pair.2⟩

/-- Currying: a reading over the extended region, tested at the raised level
`max b q`, is a reading into the exponential at level `q`. -/
def curry {S : Region D} {B : Predomain.{u, b} source}
    (f : Regional.{u, max b v, y, max b q} (extend S B) Y) :
    Regional.{u, v, max b y, q} S (exponential B Y) :=
  ⟨fun d => Hom.comp (f.read (pointProbe B d))
      (Predomain.pair (Hom.identity B) (Hom.constant _ _ (fun index => index.elim))),
    fun probe => IsHom.congr (fun _ => Hom.ext (fun _ => rfl))
      (Hom.isHom (Predomain.curry (Hom.comp (f.read (productProbe B probe))
        (swap _ B))))⟩

theorem curry_value {S : Region D} {B : Predomain.{u, b} source}
    (f : Regional.{u, max b v, y, max b q} (extend S B) Y) (d : {d // S d})
    (point : B.space.Carrier) :
    ((curry f).value d).val.toFun point = f.value ⟨(point, d.val), d.property⟩ :=
  id rfl

/-- Over the extended region, curried readings and readings into the exponential
are one datum, at the level `max b q` on both sides. -/
theorem uncurry_curry {S : Region D} {B : Predomain.{u, b} source}
    (f : Regional.{u, max b v, y, max b q} (extend S B) Y) :
    uncurry (curry.{u, v, y, b, max b q} f) = f :=
  Regional.ext (fun _ => rfl)

theorem curry_uncurry {S : Region D} {B : Predomain.{u, b} source}
    (f : Regional.{u, v, max b y, max b q} S (exponential B Y)) :
    curry.{u, v, y, b, max b q} (uncurry f) = f :=
  Regional.ext (fun _ => Hom.ext (fun _ => rfl))

end Regional

/-! ### Refinement regions -/

namespace Regional

variable {D : Predomain.{u, v} source} {Y : Predomain.{u, y} source}

/-- The inclusion of a refinement, widened to the probe level. -/
def refineProbe (r : Refinement D) :
    Probe.{u, v, max v q} r.holds (product (Refine D r) unit) :=
  ⟨Hom.comp (forget D r) (first (Refine D r) unit), fun pair => pair.1.property⟩

/-- A regional reading on a refinement's predicate, tested at the level
`max v q`, as a morphism out of the refinement: read along the widened
inclusion. -/
def toRefine (r : Refinement D) (f : Regional.{u, v, y, max v q} r.holds Y) :
    Hom (Refine D r) Y :=
  Hom.comp (f.read (refineProbe.{u, v, q} r))
    (Predomain.pair (Hom.identity _) (Hom.constant _ _ (fun index => index.elim)))

/-- A morphism out of the refinement is regional on its predicate: lift each
probe by `refine`. -/
def ofRefine (r : Refinement D) (g : Hom (Refine D r) Y) : Regional.{u, v, y, q} r.holds Y :=
  ⟨fun d => g d, fun probe => Hom.isHom (Hom.comp g (refine probe.map probe.lands))⟩

theorem toRefine_apply (r : Refinement D) (f : Regional.{u, v, y, max v q} r.holds Y)
    (d : (Refine D r).space.Carrier) : toRefine.{u, v, y, q} r f d = f.value d :=
  id rfl

theorem ofRefine_value (r : Refinement D) (g : Hom (Refine D r) Y) (d : {d // r.holds d}) :
    (ofRefine.{u, v, y, q} r g).value d = g d :=
  id rfl

/-- On a refinement's predicate, regional readings tested at the level `max v q`
are exactly the morphisms out of the refinement. -/
theorem ofRefine_toRefine (r : Refinement D) (f : Regional.{u, v, y, max v q} r.holds Y) :
    ofRefine r (toRefine.{u, v, y, q} r f) = f :=
  Regional.ext (fun _ => rfl)

theorem toRefine_ofRefine (r : Refinement D) (g : Hom (Refine D r) Y) :
    toRefine.{u, v, y, q} r (ofRefine r g) = g :=
  Hom.ext (fun _ => rfl)

end Regional

/-! ### The regional predomain -/

namespace Regional

variable {D : Predomain.{u, v} source} {S : Region D} {Y : Predomain.{u, y} source}

/-- The pointwise order, with pointwise suprema. -/
def order : CPO (Regional.{u, v, y, q} S Y) where
  le f g := ∀ d, Y.order.le (f.value d) (g.value d)
  refl f d := Y.order.refl (f.value d)
  trans first second d := Y.order.trans (first d) (second d)
  antisymm first second := Regional.ext (fun d => Y.order.antisymm (first d) (second d))
  sup chain increasing :=
    ⟨fun d => Y.order.sup (fun n => (chain n).value d) (fun i j h => increasing i j h d),
      fun probe => Hom.isHom (homSup _ Y (fun n => (chain n).read probe)
        (fun e i j h => increasing i j h (probe.at_ e)))⟩
  below_sup chain increasing n d :=
    Y.order.below_sup (fun n => (chain n).value d) (fun i j h => increasing i j h d) n
  sup_least _ _ bound below d :=
    Y.order.sup_least _ _ (bound.value d) (fun n => below n d)

theorem order_le_iff (f g : Regional.{u, v, y, q} S Y) :
    order.le f g ↔ ∀ d, Y.order.le (f.value d) (g.value d) :=
  Iff.rfl

theorem order_sup_value (chain : Nat → Regional.{u, v, y, q} S Y)
    (increasing : order.Chain chain) (d : {d // S d}) :
    (order.sup chain increasing).value d =
      Y.order.sup (fun n => (chain n).value d) (fun i j h => (order_le_iff _ _).mp (increasing i j h) d) :=
  id rfl

theorem read_sup (chain : Nat → Regional.{u, v, y, q} S Y) (increasing : order.Chain chain)
    {E : Predomain.{u, q} source} (probe : Probe S E) :
    (order.sup chain increasing).read probe =
      (exponential E Y).order.sup (fun n => (chain n).read probe)
        (fun i j h e => by
          rw [read_apply, read_apply]
          exact (order_le_iff _ _).mp (increasing i j h) (probe.at_ e)) :=
  Hom.ext (fun _ => rfl)

end Regional

/-- Regional readings as a predomain: the pointwise order and the joint plot
condition. A family of readings is random when, along every probe, its readings
form a random family in the exponential. -/
@[expose] def regional {D : Predomain.{u, v} source} (S : Region D)
    (Y : Predomain.{u, y} source) : Predomain.{u, max v y} source where
  space :=
    { Carrier := Regional.{u, v, y, q} S Y
      Random := fun family => ∀ {E : Predomain.{u, q} source} (probe : Probe S E),
        (exponential E Y).space.Random (fun seed => (family seed).read probe)
      constant := by
        intro f E probe
        exact (exponential E Y).space.constant (f.read probe)
      reparam := by
        intro reparam random measurable accepted E probe
        exact (exponential E Y).space.reparam measurable (no_implicit_lambda% (@accepted E probe))
      piecewise := by
        intro partition branches measurable accepted E probe
        exact (exponential E Y).space.piecewise measurable
          (fun branch => no_implicit_lambda% (@accepted branch E probe)) }
  order := Regional.order
  random_sup := by
    intro chain increasing accepted E probe
    exact (exponential E Y).random_sup (fun n seed => (chain n seed).read probe)
      (fun seed i j h e => increasing seed i j h (probe.at_ e))
      (fun n => no_implicit_lambda% (@accepted n E probe))

namespace Regional

variable {D : Predomain.{u, v} source} {S : Region D} {Y : Predomain.{u, y} source}

theorem regional_random_iff (family : Ω → (regional.{u, v, y, q} S Y).space.Carrier) :
    (regional S Y).space.Random family ↔ ∀ {E : Predomain.{u, q} source} (probe : Probe S E),
      (exponential E Y).space.Random (fun seed => (family seed).read probe) :=
  Iff.rfl

/-- Reading along a fixed probe is a morphism into the exponential. -/
def readHom {E : Predomain.{u, q} source} (probe : Probe S E) :
    Hom (regional.{u, v, y, q} S Y) (exponential E Y) :=
  ⟨⟨fun f => f.read probe, fun accepted => accepted probe⟩,
    ⟨fun below e => below (probe.at_ e), fun _ _ => Hom.ext (fun _ => rfl)⟩⟩

theorem readHom_apply {E : Predomain.{u, q} source} (probe : Probe S E)
    (f : Regional.{u, v, y, q} S Y) : readHom probe f = f.read probe :=
  id rfl

/-- Precomposition, as a morphism of regional predomains. Along each probe of
the argument's region, a random family of readings is read at the pushed
probe. -/
def precompHom {D' : Predomain.{u, x} source} {S' : Region D'}
    (argument : Regional.{u, x, v, q} S' D) (lands : ∀ d, S (argument.value d)) :
    Hom (regional.{u, v, y, q} S Y) (regional.{u, x, y, q} S' Y) :=
  ⟨⟨fun f => f.precomp argument lands, by
      intro _ accepted E probe
      exact accepted (probe.push argument lands)⟩,
    ⟨fun below d => below _, fun _ _ => Regional.ext (fun _ => rfl)⟩⟩

theorem precompHom_apply {D' : Predomain.{u, x} source} {S' : Region D'}
    (argument : Regional.{u, x, v, q} S' D) (lands : ∀ d, S (argument.value d))
    (f : Regional.{u, v, y, q} S Y) :
    precompHom argument lands f = f.precomp argument lands :=
  id rfl

/-- Restriction along an inclusion, as a morphism of regional predomains. -/
def restrictHom {T : Region D} (inclusion : ∀ d, S d → T d) :
    Hom (regional.{u, v, y, q} T Y) (regional.{u, v, y, q} S Y) :=
  precompHom (ofHom S (Hom.identity D)) (fun d => inclusion d.val d.property)

theorem restrictHom_apply {T : Region D} (inclusion : ∀ d, S d → T d)
    (f : Regional.{u, v, y, q} T Y) : restrictHom inclusion f = f.restrict inclusion :=
  id rfl

/-- Precomposition in the exponential, from the landed currying and evaluation. -/
private def precomposeHom {E F : Predomain source} (Z : Predomain source) (k : Hom E F) :
    Hom (exponential F Z) (exponential E Z) :=
  Predomain.curry (Hom.comp (evaluate F Z)
    (Predomain.pair (first _ E) (Hom.comp k (second _ E))))

/-- Currying, as a morphism of regional predomains. A random family over the
extended region is read along each `productProbe`, and the landed currying with
the coordinate swap carries that joint plot into the iterated exponential. -/
def curryHom {S : Region D} (B : Predomain.{u, b} source) :
    Hom (regional.{u, max b v, y, max b q} (extend S B) Y)
      (regional.{u, v, max b y, q} S (exponential B Y)) :=
  ⟨⟨fun f => curry f, by
      intro family accepted E probe
      have equal : (fun seed => (curry (family seed)).read probe) =
          fun seed => Predomain.curry (Predomain.curry (Hom.comp (evaluate (product B E) Y)
            (Predomain.pair (Hom.comp (first _ E) (first _ B))
              (Predomain.pair (second _ B) (Hom.comp (second _ E) (first _ B))))))
            ((family seed).read (productProbe B probe)) :=
        funext fun _ => Hom.ext fun _ => Hom.ext fun _ => rfl
      rw [equal]
      exact no_implicit_lambda% (@QuasiBorel.Hom.map_random _ _ _ _ (Predomain.curry _).val _
        (@accepted _ (productProbe B probe)))⟩,
    ⟨fun below _ _ => below _, fun _ _ => Regional.ext (fun _ => Hom.ext (fun _ => rfl))⟩⟩

theorem curryHom_apply {S : Region D} (B : Predomain.{u, b} source)
    (f : Regional.{u, max b v, y, max b q} (extend S B) Y) : curryHom B f = curry f :=
  id rfl

/-- Uncurrying, as a morphism of regional predomains. Along a probe of the
extended region, a random family into the exponential is read along the pushed
context probe and evaluated at the bound coordinate. -/
def uncurryHom {S : Region D} (B : Predomain.{u, b} source) :
    Hom (regional.{u, v, max b y, q} S (exponential B Y))
      (regional.{u, max b v, y, q} (extend S B) Y) :=
  ⟨⟨fun f => uncurry f, by
      intro family accepted E probe
      have equal : (fun seed => (uncurry (family seed)).read probe) =
          fun seed => Predomain.curry (Hom.comp (evaluate B Y)
            (Predomain.pair (evaluate E (exponential B Y))
              (Hom.comp (first B D) (Hom.comp probe.map (second _ E)))))
            ((family seed).read (probe.push (ofHom (extend S B) (second B D)) (fun d => d.property))) :=
        funext fun _ => Hom.ext fun _ => rfl
      rw [equal]
      exact no_implicit_lambda% (@QuasiBorel.Hom.map_random _ _ _ _ (Predomain.curry _).val _
        (@accepted _ (probe.push (ofHom (extend S B) (second B D)) (fun d => d.property))))⟩,
    ⟨fun below _ => below _ _, fun _ _ => Regional.ext (fun _ => rfl)⟩⟩

theorem uncurryHom_apply {S : Region D} (B : Predomain.{u, b} source)
    (f : Regional.{u, v, max b y, q} S (exponential B Y)) : uncurryHom B f = uncurry f :=
  id rfl

/-- The binder at predomain level: currying and uncurrying are inverse morphisms
at the level `max b q` on both sides. -/
theorem uncurryHom_curryHom {S : Region D} (B : Predomain.{u, b} source) :
    Hom.comp (uncurryHom.{u, v, y, b, max b q} (S := S) (Y := Y) B)
      (curryHom.{u, v, y, b, max b q} B) = Hom.identity _ :=
  Hom.ext fun f => uncurry_curry f

theorem curryHom_uncurryHom {S : Region D} (B : Predomain.{u, b} source) :
    Hom.comp (curryHom.{u, v, y, b, max b q} (S := S) (Y := Y) B)
      (uncurryHom.{u, v, y, b, max b q} B) = Hom.identity _ :=
  Hom.ext fun f => curry_uncurry f

end Regional

namespace Regional

variable {D : Predomain.{u, v} source} {Y : Predomain.{u, y} source}

/-- Readings on a refinement's predicate, tested at the level `max v q`, as a
morphism into the exponential out of the refinement: read along the widened
inclusion, then insert the unit. -/
def toRefineHom (r : Refinement D) :
    Hom (regional.{u, v, y, max v q} r.holds Y) (exponential (Refine D r) Y) :=
  ⟨⟨fun f => toRefine.{u, v, y, q} r f, by
      intro family accepted
      have equal : (fun seed => toRefine.{u, v, y, q} r (family seed)) =
          fun seed => precomposeHom Y
            (Predomain.pair (Hom.identity (Refine D r))
              (Hom.constant _ unit (fun index => index.elim)))
            ((family seed).read (refineProbe.{u, v, q} r)) :=
        funext fun _ => Hom.ext fun _ => rfl
      rw [equal]
      exact no_implicit_lambda% (@QuasiBorel.Hom.map_random _ _ _ _ (precomposeHom _ _).val _
        (@accepted _ (refineProbe.{u, v, q} r)))⟩,
    ⟨fun below _ => below _, fun _ _ => Hom.ext (fun _ => rfl)⟩⟩

theorem toRefineHom_apply (r : Refinement D) (f : Regional.{u, v, y, max v q} r.holds Y) :
    toRefineHom.{u, v, y, q} r f = toRefine.{u, v, y, q} r f :=
  id rfl

/-- Morphisms out of the refinement, as a morphism into the regional predomain
on its predicate: each probe lifts by `refine`. -/
def ofRefineHom (r : Refinement D) :
    Hom (exponential (Refine D r) Y) (regional.{u, v, y, q} r.holds Y) :=
  ⟨⟨fun g => ofRefine r g, by
      intro family accepted E probe
      have equal : (fun seed => (ofRefine r (family seed)).read probe) =
          fun seed => precomposeHom Y (refine probe.map probe.lands) (family seed) :=
        funext fun _ => Hom.ext fun _ => rfl
      rw [equal]
      exact no_implicit_lambda% (@QuasiBorel.Hom.map_random _ _ _ _ (precomposeHom _ _).val _
        (@accepted))⟩,
    ⟨fun below _ => below _, fun _ _ => Regional.ext (fun _ => rfl)⟩⟩

theorem ofRefineHom_apply (r : Refinement D) (g : Hom (Refine D r) Y) :
    ofRefineHom.{u, v, y, q} r g = ofRefine r g :=
  id rfl

/-- On a refinement's predicate, the regional predomain at the level `max v q`
is the exponential out of the refinement. -/
theorem ofRefineHom_toRefineHom (r : Refinement D) :
    Hom.comp (ofRefineHom.{u, v, y, max v q} (Y := Y) r) (toRefineHom.{u, v, y, q} r) =
      Hom.identity _ :=
  Hom.ext fun f => ofRefine_toRefine r f

theorem toRefineHom_ofRefineHom (r : Refinement D) :
    Hom.comp (toRefineHom.{u, v, y, q} (Y := Y) r) (ofRefineHom.{u, v, y, max v q} r) =
      Hom.identity _ :=
  Hom.ext fun g => toRefine_ofRefine r g

end Regional

/-- Regional readings have the constant bottom reading whenever their result
object is pointed, for every logical region and probe level. -/
def regionalPointed {D : Predomain.{u, v} source} {Y : Predomain.{u, y} source}
    (S : Region D) (p : Pointed Y.order) : Pointed (regional.{u, v, y, q} S Y).order where
  bottom := Regional.ofHom S (Hom.constant D Y p.bottom)
  below := fun f => (Regional.order_le_iff _ _).mpr (fun d => by
    rw [Regional.ofHom_value]
    exact p.below (f.value d))

theorem regionalPointed_bottom {D : Predomain.{u, v} source} {Y : Predomain.{u, y} source}
    (S : Region D) (p : Pointed Y.order) :
    (regionalPointed.{u, v, y, q} S p).bottom =
      Regional.ofHom S (Hom.constant D Y p.bottom) :=
  id rfl

end

end Probability.QuasiBorel.Domain
