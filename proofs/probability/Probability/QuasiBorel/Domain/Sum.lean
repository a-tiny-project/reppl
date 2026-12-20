module

public import Probability.QuasiBorel.Domain.Exponential
public import Probability.QuasiBorel.Sum

/-!
# Same-tag coproduct predomains

This module constructs the coproduct `∐ i, A i` of predomains over an arbitrary
external index type, the semantics of `∃` over a universe of codes (Pro §4.2).
Its space is `Space.sigma`, and its order is the same-tag order `CPO.sigma`:
`⟨i, a⟩ ≤ ⟨j, b⟩` iff some `e : i = j` carries `a` below `b`. A chain keeps one
tag, and its supremum is the fibre supremum.

The random families are `SigmaRandom` of the fibre spaces. Their random
suprema come from tag synchronization (`sigma_random_sup`): induct on the
stage-zero element's derivation, with a motive quantified over a measurable
reparameterization, take fibre suprema through `SigmaRandom.elim` at a
generator, and glue branch suprema along the same partition. No countability
of the index is assumed.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

universe u v w x y

open Probability.Domain

variable {Ω : Type u} {source : Source Ω}

/-- Partition-and-glue: suprema of random chains glued along one measurable
partition form a random element. -/
theorem random_sup_glue (D : Predomain.{u, v} source) {partition : Ω → Nat}
    (chains : Nat → Nat → Ω → D.space.Carrier)
    (increasing : ∀ branch seed, D.order.Chain (fun n => chains branch n seed))
    (measurable : source.Partition partition)
    (accepted : ∀ branch n, D.space.Random (chains branch n)) :
    D.space.Random (fun seed =>
      D.order.sup (fun n => chains (partition seed) n seed)
        (increasing (partition seed) seed)) :=
  D.space.piecewise measurable (fun branch =>
    D.random_sup (chains branch) (increasing branch) (accepted branch))

/-- The induction behind `sigma_random_sup`. The motive quantifies over a
measurable reparameterization and over every chain whose stage-zero tags agree
with the reparameterized element, because tags constrain a chain only on the
image of the reparameterization. -/
theorem sigma_random_sup_along {ι : Type w} (A : ι → Predomain.{u, v} source)
    {random : Ω → Σ index, (A index).space.Carrier}
    (accepted : SigmaRandom (fun index => (A index).space) random) :
    ∀ {parameter : Ω → Ω}, source.Measurable parameter →
    ∀ (chain : Nat → Ω → Σ index, (A index).space.Carrier)
      (increasing : ∀ seed,
        (CPO.sigma (fun index => (A index).order)).Chain (fun n => chain n seed)),
      (∀ n, SigmaRandom (fun index => (A index).space) (chain n)) →
      (∀ seed, (chain 0 seed).1 = (random (parameter seed)).1) →
      SigmaRandom (fun index => (A index).space) (fun seed =>
        (CPO.sigma (fun index => (A index).order)).sup (fun n => chain n seed)
          (increasing seed)) := by
  induction accepted with
  | mk tag _ =>
      classical
      intro parameter _ chain increasing chainRandom tags
      have stageTag : ∀ n seed, (chain n seed).1 = tag := fun n seed =>
        (CPO.sigma_chain_tag _ (fun n => chain n seed) (increasing seed) n).trans (tags seed)
      by_cases inhabited : Nonempty Ω
      · obtain ⟨point⟩ := inhabited
        let payload : Nat → Ω → (A tag).space.Carrier := fun n seed =>
          cast (congrArg (fun index => (A index).space.Carrier) (stageTag n seed))
            (chain n seed).2
        have payloadRandom : ∀ n, (A tag).space.Random (payload n) := by
          intro n
          have eliminated := SigmaRandom.elim (chainRandom n) tag (payload n point)
          have equal : (fun seed =>
              if h : (chain n seed).1 = tag then
                cast (congrArg (fun index => (A index).space.Carrier) h) (chain n seed).2
              else payload n point) = payload n := by
            funext seed
            split
            · rfl
            · exact absurd (stageTag n seed) ‹_›
          exact equal ▸ eliminated
        have payloadChain : ∀ seed, (A tag).order.Chain (fun n => payload n seed) :=
          fun seed i j le => (CPO.sigmaLe_transport (fun index => (A index).order)
            (x := chain i seed) (y := chain j seed) (stageTag i seed) (stageTag j seed)).mp
              (increasing seed i j le)
        have supEqual : (fun seed =>
            (CPO.sigma (fun index => (A index).order)).sup (fun n => chain n seed)
              (increasing seed)) = (fun seed =>
            (⟨tag, (A tag).order.sup (fun n => payload n seed) (payloadChain seed)⟩ :
              Σ index, (A index).space.Carrier)) :=
          funext fun seed => CPO.sigma_sup_eq _ (fun n => chain n seed) (increasing seed) tag
            (fun n => stageTag n seed) (payloadChain seed)
        rw [supEqual]
        exact SigmaRandom.mk tag
          ((A tag).random_sup payload payloadChain payloadRandom)
      · have equal : (fun seed =>
            (CPO.sigma (fun index => (A index).order)).sup (fun n => chain n seed)
              (increasing seed)) = chain 0 :=
          funext fun seed => absurd ⟨seed⟩ inhabited
        rw [equal]
        exact chainRandom 0
  | reparam measurable _ induction =>
      intro parameter parameterMeasurable chain increasing chainRandom tags
      exact induction (source.comp parameterMeasurable measurable) chain increasing
        chainRandom tags
  | @piecewise partition branches measurable branchRandom induction =>
      intro parameter parameterMeasurable chain increasing chainRandom tags
      let block : Ω → Nat := fun seed => partition (parameter seed)
      have blockMeasurable : source.Partition block :=
        source.partition_reparam measurable parameterMeasurable
      let assembled : Nat → Nat → Nat → Ω → Σ index, (A index).space.Carrier :=
        fun branch n other =>
          if other = branch then chain n else fun seed => branches branch (parameter seed)
      let branchChain : Nat → Nat → Ω → Σ index, (A index).space.Carrier :=
        fun branch n seed => assembled branch n (block seed) seed
      have branchIncreasing : ∀ branch seed,
          (CPO.sigma (fun index => (A index).order)).Chain
            (fun n => branchChain branch n seed) := by
        intro branch seed i j le
        by_cases inBlock : block seed = branch
        · simp only [branchChain, assembled, inBlock, ↓reduceIte]
          exact increasing seed i j le
        · simp only [branchChain, assembled, inBlock, ↓reduceIte]
          exact (CPO.sigma (fun index => (A index).order)).refl _
      have branchChainRandom : ∀ branch n,
          SigmaRandom (fun index => (A index).space) (branchChain branch n) := by
        intro branch n
        apply SigmaRandom.piecewise blockMeasurable
        intro other
        by_cases same : other = branch
        · simp only [assembled, same, ↓reduceIte]
          exact chainRandom n
        · simp only [assembled, same, ↓reduceIte]
          exact SigmaRandom.reparam (random := branches branch) parameterMeasurable
            (branchRandom branch)
      have branchTags : ∀ branch seed,
          (branchChain branch 0 seed).1 = (branches branch (parameter seed)).1 := by
        intro branch seed
        by_cases inBlock : block seed = branch
        · have inPartition : partition (parameter seed) = branch := inBlock
          simp only [branchChain, assembled, inBlock, ↓reduceIte]
          rw [tags seed]
          show (branches (partition (parameter seed)) (parameter seed)).1 = _
          rw [inPartition]
        · simp only [branchChain, assembled, inBlock, ↓reduceIte]
      have glued := SigmaRandom.piecewise blockMeasurable (fun branch =>
        induction branch parameterMeasurable (branchChain branch) (branchIncreasing branch)
          (branchChainRandom branch) (branchTags branch))
      have equal : (fun seed =>
          (CPO.sigma (fun index => (A index).order)).sup
            (fun n => branchChain (block seed) n seed) (branchIncreasing (block seed) seed)) =
          (fun seed =>
            (CPO.sigma (fun index => (A index).order)).sup (fun n => chain n seed)
              (increasing seed)) := by
        funext seed
        congr 1
        funext n
        simp [branchChain, assembled]
      exact equal ▸ glued

/-- Tag synchronization (Pro §4.2): a random chain in the same-tag order has a
random supremum. No countability of the index is assumed. -/
theorem sigma_random_sup {ι : Type w} (A : ι → Predomain.{u, v} source)
    (chain : Nat → Ω → Σ index, (A index).space.Carrier)
    (increasing : ∀ seed,
      (CPO.sigma (fun index => (A index).order)).Chain (fun n => chain n seed))
    (accepted : ∀ n, SigmaRandom (fun index => (A index).space) (chain n)) :
    SigmaRandom (fun index => (A index).space) (fun seed =>
      (CPO.sigma (fun index => (A index).order)).sup (fun n => chain n seed)
        (increasing seed)) :=
  sigma_random_sup_along A (accepted 0) source.identity chain increasing accepted
    (fun _ => rfl)

/-- The same-tag coproduct `∐ i, A i` over an arbitrary external index type. -/
@[expose] def sigma {ι : Type w} (A : ι → Predomain.{u, v} source) : Predomain source where
  space := Space.sigma (fun index => (A index).space)
  order := CPO.sigma (fun index => (A index).order)
  random_sup := sigma_random_sup A

/-- The random families of `∐ i, A i` are `SigmaRandom` of the fibre spaces:
fibre families, measurable reparameterization and countable measurable gluing. -/
theorem sigma_random_iff {ι : Type w} (A : ι → Predomain.{u, v} source)
    (random : Ω → (sigma A).space.Carrier) :
    (sigma A).space.Random random ↔ SigmaRandom (fun index => (A index).space) random :=
  Iff.rfl

/-- The continuous injection `A i → ∐ i, A i`. -/
@[expose] def sigmaMk {ι : Type w} (A : ι → Predomain.{u, v} source) (index : ι) :
    Hom (A index) (sigma A) :=
  ⟨Space.sigmaMk (fun index => (A index).space) index,
    CPO.continuous_sigmaMk (fun index => (A index).order) index⟩

@[simp] theorem sigmaMk_apply {ι : Type w} (A : ι → Predomain.{u, v} source) (index : ι)
    (value : (A index).space.Carrier) : sigmaMk A index value = ⟨index, value⟩ := rfl

theorem sigma_transport_apply {ι : Type w} {α : ι → Type v} {β : Type x}
    (maps : ∀ index, α index → β) {i j : ι} (e : i = j) (a : α i) :
    maps j (cast (congrArg α e) a) = maps i a := by
  subst e
  rfl

/-- The copairing `[maps] : ∐ i, A i → B`. -/
@[expose] def sigmaCopair {ι : Type w} {A : ι → Predomain.{u, v} source}
    {B : Predomain.{u, x} source} (maps : ∀ index, Hom (A index) B) : Hom (sigma A) B :=
  ⟨Space.sigmaCopair (fun index => (maps index).val),
    { monotone := by
        intro first second h
        obtain ⟨i, a⟩ := first
        obtain ⟨j, b⟩ := second
        obtain ⟨e, h⟩ : CPO.SigmaLe (fun index => (A index).order) ⟨i, a⟩ ⟨j, b⟩ := h
        simp only at e
        subst e
        exact (maps i).property.monotone h
      preserves := by
        intro chain increasing
        change (maps (chain 0).1) ((A (chain 0).1).order.sup _ _) = _
        rw [(maps (chain 0).1).property.preserves]
        congr 1
        funext n
        exact sigma_transport_apply (fun index => (maps index).val.toFun)
          (CPO.SigmaLe.tag (D := fun index => (A index).order) (x := chain 0) (y := chain n)
            (increasing 0 n (Nat.zero_le n))).symm (chain n).2 }⟩

@[simp] theorem sigmaCopair_sigmaMk {ι : Type w} {A : ι → Predomain.{u, v} source}
    {B : Predomain.{u, x} source} (maps : ∀ index, Hom (A index) B) (index : ι) :
    Hom.comp (sigmaCopair maps) (sigmaMk A index) = maps index :=
  Hom.ext (fun _ => rfl)

/-- Proves uniqueness of the mediating copairing. -/
theorem sigmaCopair_unique {ι : Type w} {A : ι → Predomain.{u, v} source}
    {B : Predomain.{u, x} source} (morphism : Hom (sigma A) B) :
    sigmaCopair (fun index => Hom.comp morphism (sigmaMk A index)) = morphism :=
  Hom.ext (fun _ => rfl)

/-- Two morphisms out of `∐ i, A i` are equal when they agree on every injection. -/
theorem sigma_hom_ext {ι : Type w} {A : ι → Predomain.{u, v} source}
    {B : Predomain.{u, x} source} {first second : Hom (sigma A) B}
    (equal : ∀ index, Hom.comp first (sigmaMk A index) = Hom.comp second (sigmaMk A index)) :
    first = second :=
  Hom.ext (fun point => congrArg (fun morphism : Hom (A point.1) B => morphism point.2)
    (equal point.1))

/-- Copairing in a context, the semantics of `unpack` under `Γ`. It is built
from `sigmaCopair` and the exponential, so it needs no distributivity law. -/
@[expose] def sigmaCopairWith {ι : Type w} {A : ι → Predomain.{u, v} source}
    {context : Predomain.{u, y} source} {B : Predomain.{u, x} source}
    (maps : ∀ index, Hom (product context (A index)) B) :
    Hom (product context (sigma A)) B :=
  Hom.comp
    (uncurry (sigmaCopair (fun index =>
      curry (Hom.comp (maps index) (pair (second (A index) context) (first (A index) context))))))
    (pair (second context (sigma A)) (first context (sigma A)))

@[simp] theorem sigmaCopairWith_apply {ι : Type w} {A : ι → Predomain.{u, v} source}
    {context : Predomain.{u, y} source} {B : Predomain.{u, x} source}
    (maps : ∀ index, Hom (product context (A index)) B) (point : context.space.Carrier)
    (index : ι) (value : (A index).space.Carrier) :
    sigmaCopairWith maps (point, ⟨index, value⟩) = maps index (point, value) := rfl

/-- Proves uniqueness of copairing in a context. -/
theorem sigmaCopairWith_unique {ι : Type w} {A : ι → Predomain.{u, v} source}
    {context : Predomain.{u, y} source} {B : Predomain.{u, x} source}
    (morphism : Hom (product context (sigma A)) B) :
    sigmaCopairWith (fun index => Hom.comp morphism
      (pair (first context (A index)) (Hom.comp (sigmaMk A index) (second context (A index))))) =
      morphism :=
  Hom.ext (fun _ => rfl)

/-- Fibrewise action `∐ i, A i → ∐ i, B i`. -/
@[expose] def sigmaMap {ι : Type w} {A : ι → Predomain.{u, v} source}
    {B : ι → Predomain.{u, x} source} (maps : ∀ index, Hom (A index) (B index)) :
    Hom (sigma A) (sigma B) :=
  sigmaCopair (fun index => Hom.comp (sigmaMk B index) (maps index))

@[simp] theorem sigmaMap_apply {ι : Type w} {A : ι → Predomain.{u, v} source}
    {B : ι → Predomain.{u, x} source} (maps : ∀ index, Hom (A index) (B index)) (index : ι)
    (value : (A index).space.Carrier) :
    sigmaMap maps ⟨index, value⟩ = ⟨index, maps index value⟩ := rfl

theorem sigmaMap_identity {ι : Type w} (A : ι → Predomain.{u, v} source) :
    sigmaMap (fun index => Hom.identity (A index)) = Hom.identity (sigma A) :=
  Hom.ext (fun _ => rfl)

theorem sigmaMap_comp {ι : Type w} {A : ι → Predomain.{u, v} source}
    {B : ι → Predomain.{u, x} source} {C : ι → Predomain.{u, y} source}
    (after : ∀ index, Hom (B index) (C index)) (before : ∀ index, Hom (A index) (B index)) :
    sigmaMap (fun index => Hom.comp (after index) (before index)) =
      Hom.comp (sigmaMap after) (sigmaMap before) :=
  Hom.ext (fun _ => rfl)

end

end Probability.QuasiBorel.Domain.Predomain
