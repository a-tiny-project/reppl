module

public import Probability.Domain.Bilimit

/-!
# Minimal invariants of parameterized functors

Let `G : P × K → K` be a locally continuous functor of order-enriched
categories, where `K` has an ep-zero. Every hom-CPO of `K` then has a least
element, the morphism through the zero. An algebra at a parameter `p` is an
object `A` with an isomorphism `roll : G(p, A) ≅ A`. It is a minimal invariant
(Pitts) when the identity of `A` lies below every fixed point of
`f ↦ roll ∘ G(id, f) ∘ roll⁻¹`.

For algebras `A` at `p` and `B` at `q` and a parameter map `m : p → q`, the
transfer `A → B` is the least fixed point of `f ↦ roll_B ∘ G(m, f) ∘ roll_A⁻¹`.
When `A` is a minimal invariant it is the only fixed point. So transfers
preserve identities and composites, and a family of minimal invariants is a
functor `P → K`, locally continuous and with `roll` natural.

Smyth–Plotkin: in a bilimit-compact category, the bilimit of the chain
`0 → G(p, 0) → G(p, G(p, 0)) → ⋯` is a minimal invariant at `p`. Its `roll`
is the isomorphism between two bilimits of the shifted chain: the bilimit
itself, and its image under `G(p, -)`. `solve` is the functor of these
minimal invariants.
-/

set_option autoImplicit false

namespace Probability.Domain

public section

universe u v x y

/-! ### Transfers between algebras -/

/-- Pitts's minimal invariant at one parameter: the identity lies below every
fixed point of `f ↦ roll ∘ G(id, f) ∘ roll⁻¹`. -/
@[expose] def MinimalInvariant {PObj : Type x} {Obj : Type u} {P : OrderCategory.{x, y} PObj}
    {K : OrderCategory.{u, v} Obj} (G : OrderFunctor (P.product K) K) (parameter : PObj)
    (solution : Obj) (roll : K.Iso (G.obj (parameter, solution)) solution) : Prop :=
  ∀ endo : K.Hom solution solution,
    K.comp roll.hom (K.comp (G.map (source := (parameter, solution))
      (target := (parameter, solution)) (P.identity parameter, endo)) roll.inv) = endo →
      K.le (K.identity solution) endo

namespace Transfer

variable {PObj : Type x} {Obj : Type u} {P : OrderCategory.{x, y} PObj}
  {K : OrderCategory.{u, v} Obj} {G : OrderFunctor (P.product K) K}

/-- `G` on composites of parameter–morphism pairs. -/
private theorem map_comp_pair (G : OrderFunctor (P.product K) K) {first second third : PObj}
    {source middle target : Obj} (parameterAfter : P.Hom second third)
    (after : K.Hom middle target) (parameterBefore : P.Hom first second)
    (before : K.Hom source middle) :
    K.comp (G.map (source := (second, middle)) (target := (third, target))
        (parameterAfter, after))
      (G.map (source := (first, source)) (target := (second, middle)) (parameterBefore, before)) =
      G.map (source := (first, source)) (target := (third, target))
        (P.comp parameterAfter parameterBefore, K.comp after before) :=
  (G.map_comp (first := (first, source)) (second := (second, middle)) (third := (third, target))
    (parameterAfter, after) (parameterBefore, before)).symm

/-- `f ↦ roll_B ∘ G(m, f) ∘ roll_A⁻¹`. -/
@[expose] def step {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target) (parameter : P.Hom first second)
    (morphism : K.Hom source target) : K.Hom source target :=
  K.comp targetRoll.hom (K.comp (G.map (source := (first, source)) (target := (second, target))
    (parameter, morphism)) sourceRoll.inv)

private theorem step_mono (continuous : G.LocallyContinuous) {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target)
    {parameter parameter' : P.Hom first second} {morphism morphism' : K.Hom source target}
    (parameterBelow : P.le parameter parameter') (morphismBelow : K.le morphism morphism') :
    K.le (step sourceRoll targetRoll parameter morphism)
      (step sourceRoll targetRoll parameter' morphism') :=
  K.comp_mono (K.le_refl _) (K.comp_mono (continuous.monotone (L := K)
    (source := (first, source)) (target := (second, target))
    ⟨parameterBelow, morphismBelow⟩) (K.le_refl _))

/-- The step along a chain of parameter–morphism pairs is the supremum of the
steps. -/
private theorem step_sup (continuous : G.LocallyContinuous) {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target)
    (parameters : Nat → P.Hom first second) (parametersChain : (P.order first second).Chain parameters)
    (morphisms : Nat → K.Hom source target) (morphismsChain : (K.order source target).Chain morphisms) :
    step sourceRoll targetRoll ((P.order first second).sup parameters parametersChain)
        ((K.order source target).sup morphisms morphismsChain) =
      (K.order source target).sup (fun index => step sourceRoll targetRoll (parameters index)
        (morphisms index))
        (fun _ _ below => step_mono continuous sourceRoll targetRoll (parametersChain _ _ below)
          (morphismsChain _ _ below)) := by
  unfold step
  have pairSup := (continuous (first, source) (second, target)).preserves
    (fun index => (parameters index, morphisms index))
    (fun _ _ below => ⟨parametersChain _ _ below, morphismsChain _ _ below⟩)
  change G.map (source := (first, source)) (target := (second, target))
    ((P.order first second).sup parameters parametersChain,
    (K.order source target).sup morphisms morphismsChain) = _ at pairSup
  rw [pairSup, (K.comp_continuous_left _).preserves, (K.comp_continuous_right _).preserves]

theorem step_continuous (continuous : G.LocallyContinuous) {first second : PObj}
    {source target : Obj} (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target) (parameter : P.Hom first second) :
    (K.order source target).Continuous (K.order source target)
      (step sourceRoll targetRoll parameter) where
  monotone := fun below => step_mono continuous sourceRoll targetRoll (P.le_refl _) below
  preserves := fun morphisms morphismsChain => by
    have parameterSup := (P.order first second).sup_const parameter
    conv => lhs; rw [← parameterSup]
    exact step_sup continuous sourceRoll targetRoll _ _ morphisms morphismsChain

/-- `G(m, -)` carries a commuting square to a commuting square with the slice
maps `G(id, -)` on its sides. -/
theorem map_square (G : OrderFunctor (P.product K) K) {first second : PObj}
    {source source' target target' : Obj} (parameter : P.Hom first second)
    (morphism : K.Hom source target) (morphism' : K.Hom source' target')
    (sourceStep : K.Hom source source') (targetStep : K.Hom target target')
    (square : K.comp morphism' sourceStep = K.comp targetStep morphism) :
    K.comp (G.map (source := (first, source')) (target := (second, target'))
        (parameter, morphism'))
      (G.map (source := (first, source)) (target := (first, source'))
        (P.identity first, sourceStep)) =
    K.comp (G.map (source := (second, target)) (target := (second, target'))
        (P.identity second, targetStep))
      (G.map (source := (first, source)) (target := (second, target)) (parameter, morphism)) := by
  rw [map_comp_pair, map_comp_pair, P.identity_right, P.identity_left, square]

/-- `step` of a map factored through stages `eB ∘ θ ∘ pA` factors through the
slice images of the stages. -/
theorem step_comp {first second : PObj} {source target middleSource middleTarget : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target) (parameter : P.Hom first second)
    (embed : K.Hom middleTarget target) (morphism : K.Hom middleSource middleTarget)
    (project : K.Hom source middleSource) :
    step sourceRoll targetRoll parameter (K.comp embed (K.comp morphism project)) =
      K.comp (K.comp targetRoll.hom (G.map (source := (second, middleTarget))
          (target := (second, target)) (P.identity second, embed)))
        (K.comp (G.map (source := (first, middleSource)) (target := (second, middleTarget))
            (parameter, morphism))
          (K.comp (G.map (source := (first, source)) (target := (first, middleSource))
            (P.identity first, project)) sourceRoll.inv)) := by
  have split : G.map (source := (first, source)) (target := (second, target))
      (parameter, K.comp embed (K.comp morphism project)) =
      K.comp (G.map (source := (second, middleTarget)) (target := (second, target))
          (P.identity second, embed))
        (K.comp (G.map (source := (first, middleSource)) (target := (second, middleTarget))
            (parameter, morphism))
          (G.map (source := (first, source)) (target := (first, middleSource))
            (P.identity first, project))) := by
    rw [map_comp_pair, map_comp_pair, P.identity_right, P.identity_left]
  unfold step
  rw [split]
  simp only [K.comp_assoc]

end Transfer

namespace Transfer

variable {PObj : Type x} {Obj : Type u} {P : OrderCategory.{x, y} PObj}
  {K : OrderCategory.{u, v} Obj} {G : OrderFunctor (P.product K) K} {zero : Obj}

/-- The transfer between two algebras along a parameter map: the least fixed
point of `step`. -/
@[expose] noncomputable def transfer (isZero : K.IsEPZero zero) (continuous : G.LocallyContinuous)
    {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target) (parameter : P.Hom first second) :
    K.Hom source target :=
  (isZero.pointed source target).fix (step sourceRoll targetRoll parameter)
    (step_continuous continuous sourceRoll targetRoll parameter)

variable (isZero : K.IsEPZero zero) (continuous : G.LocallyContinuous)

theorem step_transfer {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target) (parameter : P.Hom first second) :
    step sourceRoll targetRoll parameter
        (transfer isZero continuous sourceRoll targetRoll parameter) =
      transfer isZero continuous sourceRoll targetRoll parameter :=
  Pointed.fix_unfold _ _

/-- Transfer along the identity of a minimal invariant is the identity. -/
theorem transfer_identity {parameter : PObj} {source : Obj}
    (roll : K.Iso (G.obj (parameter, source)) source)
    (minimal : MinimalInvariant G parameter source roll) :
    transfer isZero continuous roll roll (P.identity parameter) = K.identity source := by
  have identityFixed : step roll roll (P.identity parameter) (K.identity source) =
      K.identity source := by
    unfold step
    rw [show G.map (source := (parameter, source)) (target := (parameter, source))
        (P.identity parameter, K.identity source) = K.identity _ from
        G.map_identity (parameter, source), K.identity_left, roll.hom_inv]
  apply K.le_antisymm
  · exact Pointed.fix_least _ _ _ identityFixed
  · exact minimal _ (step_transfer isZero continuous roll roll _)

/-- When the source is a minimal invariant, the transfer is the only fixed
point of `step`. -/
theorem eq_transfer {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target)
    (minimal : MinimalInvariant G first source sourceRoll) (parameter : P.Hom first second)
    (morphism : K.Hom source target)
    (fixed : step sourceRoll targetRoll parameter morphism = morphism) :
    morphism = transfer isZero continuous sourceRoll targetRoll parameter := by
  have stages : ∀ index, K.comp morphism ((isZero.pointed source source).iterate
      (step sourceRoll sourceRoll (P.identity first)) index) =
      (isZero.pointed source target).iterate (step sourceRoll targetRoll parameter) index := by
    intro index
    induction index with
    | zero => exact isZero.comp_bottom morphism
    | succ index previous =>
        change K.comp morphism (step sourceRoll sourceRoll (P.identity first) _) =
          step sourceRoll targetRoll parameter _
        rw [← previous]
        conv => lhs; rw [← fixed]
        unfold step
        simp only [K.comp_assoc]
        rw [← K.comp_assoc sourceRoll.inv sourceRoll.hom, sourceRoll.inv_hom, K.identity_left,
          ← K.comp_assoc (G.map (source := (first, source)) (target := (second, target))
            (parameter, morphism)), map_comp_pair, P.identity_right]
  rw [← K.identity_right morphism, ← transfer_identity isZero continuous sourceRoll minimal]
  unfold transfer Pointed.fix
  rw [(K.comp_continuous_right _).preserves]
  congr 1
  funext index
  exact stages index

/-- Transfers compose along composite parameter maps. -/
theorem transfer_comp {first second third : PObj} {source middle target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (middleRoll : K.Iso (G.obj (second, middle)) middle)
    (targetRoll : K.Iso (G.obj (third, target)) target)
    (minimal : MinimalInvariant G first source sourceRoll)
    (after : P.Hom second third) (before : P.Hom first second) :
    K.comp (transfer isZero continuous middleRoll targetRoll after)
        (transfer isZero continuous sourceRoll middleRoll before) =
      transfer isZero continuous sourceRoll targetRoll (P.comp after before) := by
  apply eq_transfer isZero continuous sourceRoll targetRoll minimal
  conv => rhs; rw [← step_transfer isZero continuous middleRoll targetRoll after,
    ← step_transfer isZero continuous sourceRoll middleRoll before]
  unfold step
  rw [← map_comp_pair]
  simp only [K.comp_assoc]
  rw [← K.comp_assoc middleRoll.inv middleRoll.hom, middleRoll.inv_hom, K.identity_left]

/-- `roll` commutes with transfers. -/
theorem transfer_natural {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target) (parameter : P.Hom first second) :
    K.comp targetRoll.hom (G.map (source := (first, source)) (target := (second, target))
        (parameter, transfer isZero continuous sourceRoll targetRoll parameter)) =
      K.comp (transfer isZero continuous sourceRoll targetRoll parameter) sourceRoll.hom := by
  conv => rhs; rw [← step_transfer isZero continuous sourceRoll targetRoll parameter]
  unfold step
  rw [K.comp_assoc, K.comp_assoc, sourceRoll.inv_hom, K.identity_right]

theorem transfer_mono {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target)
    {parameter parameter' : P.Hom first second} (below : P.le parameter parameter') :
    K.le (transfer isZero continuous sourceRoll targetRoll parameter)
      (transfer isZero continuous sourceRoll targetRoll parameter') := by
  apply Pointed.fix_least_prefixed
  conv => rhs; rw [← step_transfer isZero continuous sourceRoll targetRoll parameter']
  exact step_mono continuous sourceRoll targetRoll below (K.le_refl _)

/-- Transfers are continuous in the parameter map. -/
theorem transfer_continuous {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target) :
    (P.order first second).Continuous (K.order source target)
      (transfer isZero continuous sourceRoll targetRoll) where
  monotone := fun below => transfer_mono isZero continuous sourceRoll targetRoll below
  preserves := by
    intro parameters parametersChain
    apply K.le_antisymm
    · apply Pointed.fix_least_prefixed
      rw [step_sup continuous sourceRoll targetRoll parameters parametersChain]
      exact (K.order source target).sup_least _ _ _ (fun index => by
        rw [step_transfer isZero continuous sourceRoll targetRoll]
        exact (K.order source target).below_sup
          (fun index => transfer isZero continuous sourceRoll targetRoll (parameters index)) _
          index)
    · exact (K.order source target).sup_least _ _ _ (fun index =>
        transfer_mono isZero continuous sourceRoll targetRoll
          ((P.order first second).below_sup _ _ index))

/-- The transfer is the supremum of every sequence that starts at the bottom
and follows `step`. -/
theorem transfer_eq_sup {first second : PObj} {source target : Obj}
    (sourceRoll : K.Iso (G.obj (first, source)) source)
    (targetRoll : K.Iso (G.obj (second, target)) target) (parameter : P.Hom first second)
    (terms : Nat → K.Hom source target) (termsZero : terms 0 = isZero.bottom source target)
    (termsSucc : ∀ index,
      terms (index + 1) = step sourceRoll targetRoll parameter (terms index)) :
    ∃ termsChain : (K.order source target).Chain terms,
      transfer isZero continuous sourceRoll targetRoll parameter =
        (K.order source target).sup terms termsChain := by
  have same : terms =
      (isZero.pointed source target).iterate (step sourceRoll targetRoll parameter) := by
    funext index
    induction index with
    | zero => exact termsZero
    | succ index previous => rw [termsSucc, previous]; rfl
  subst same
  exact ⟨_, rfl⟩

end Transfer

namespace Transfer

variable {PObj : Type x} {Obj : Type u} {P : OrderCategory.{x, y} PObj}
  {K : OrderCategory.{u, v} Obj} {G : OrderFunctor (P.product K) K} {zero : Obj}
  (isZero : K.IsEPZero zero) (continuous : G.LocallyContinuous)

/-- A family of minimal invariants, with transfers as its action. -/
@[expose] noncomputable def functor (obj : PObj → Obj)
    (roll : ∀ parameter, K.Iso (G.obj (parameter, obj parameter)) (obj parameter))
    (minimal : ∀ parameter, MinimalInvariant G parameter (obj parameter) (roll parameter)) :
    OrderFunctor P K where
  obj := obj
  map := fun {first second} parameter =>
    transfer isZero continuous (roll first) (roll second) parameter
  map_identity := fun parameter =>
    transfer_identity isZero continuous (roll parameter) (minimal parameter)
  map_comp := fun {first _ _} after before =>
    (transfer_comp isZero continuous _ _ _ (minimal first) after before).symm

theorem functor_locallyContinuous (obj : PObj → Obj)
    (roll : ∀ parameter, K.Iso (G.obj (parameter, obj parameter)) (obj parameter))
    (minimal : ∀ parameter, MinimalInvariant G parameter (obj parameter) (roll parameter)) :
    (functor isZero continuous obj roll minimal).LocallyContinuous := fun first second =>
  transfer_continuous isZero continuous (roll first) (roll second)

end Transfer

/-! ### Existence: the Smyth–Plotkin chain -/

namespace Solve

variable {PObj : Type x} {Obj : Type u} {P : OrderCategory.{x, y} PObj}
  {K : OrderCategory.{u, v} Obj} (G : OrderFunctor (P.product K) K)

/-- `G` at one parameter, as an endofunctor. -/
@[expose, reducible] def slice (parameter : PObj) : OrderFunctor K K where
  obj := fun object => G.obj (parameter, object)
  map := fun {source target} morphism =>
    G.map (source := (parameter, source)) (target := (parameter, target))
      (P.identity parameter, morphism)
  map_identity := fun object => G.map_identity (parameter, object)
  map_comp := fun after before => by
    rw [Transfer.map_comp_pair, P.identity_left]

variable {G}

theorem slice_locallyContinuous (continuous : G.LocallyContinuous) (parameter : PObj) :
    (slice G parameter).LocallyContinuous := fun source target =>
  { monotone := fun below => continuous.monotone (L := K) (source := (parameter, source))
      (target := (parameter, target)) ⟨P.le_refl _, below⟩
    preserves := fun morphisms morphismsChain => by
      have pairSup := (continuous (parameter, source) (parameter, target)).preserves
        (fun index => (P.identity parameter, morphisms index))
        (fun _ _ below => ⟨P.le_refl _, morphismsChain _ _ below⟩)
      change G.map (source := (parameter, source)) (target := (parameter, target))
        ((P.order parameter parameter).sup (fun _ => P.identity parameter) _,
          (K.order source target).sup morphisms morphismsChain) = _ at pairSup
      rw [(P.order parameter parameter).sup_const] at pairSup
      exact pairSup }

variable (compact : K.BilimitCompact) (continuous : G.LocallyContinuous)

/-- The ep-pair from the zero to its image. -/
@[expose] noncomputable def zeroPair (target : Obj) : K.EmbeddingProjection compact.zero target where
  embed := compact.zero_isEPZero.into target
  project := compact.zero_isEPZero.out target
  project_embed := (compact.zero_isEPZero.1 compact.zero).2 _ _
  embed_project := compact.zero_isEPZero.2.2 _ _ _

/-- The stages `0, G(p, 0), G(p, G(p, 0)), …`. -/
@[expose, reducible] def stage (G : OrderFunctor (P.product K) K) (parameter : PObj) : Nat → Obj
  | 0 => compact.zero
  | index + 1 => G.obj (parameter, stage G parameter index)

/-- The pairs between consecutive stages. -/
@[expose] noncomputable def stagePair (parameter : PObj) :
    ∀ index, K.EmbeddingProjection (stage compact G parameter index)
      (stage compact G parameter (index + 1))
  | 0 => zeroPair compact _
  | index + 1 => (slice G parameter).mapPair
      (fun _ _ below => (slice_locallyContinuous continuous parameter).monotone below)
      (stagePair parameter index)

/-- The Smyth–Plotkin chain at a parameter. -/
@[expose, reducible] noncomputable def chain (parameter : PObj) : K.Chain :=
  ⟨stage compact G parameter, stagePair compact continuous parameter⟩

/-- Its bilimit. -/
noncomputable abbrev cocone (parameter : PObj) : K.Cocone (chain compact continuous parameter) :=
  compact.bilimit (chain compact continuous parameter)

/-- The image of the bilimit under `G(p, -)`, a cocone over the shifted chain. -/
@[expose] noncomputable def imageCocone (parameter : PObj) :
    K.Cocone (chain compact continuous parameter).shift :=
  (cocone compact continuous parameter).map (slice G parameter)
    (fun _ _ below => (slice_locallyContinuous continuous parameter).monotone below)

/-- `roll : G(p, D) ≅ D`, between two bilimits of the shifted chain. -/
@[expose] noncomputable def roll (parameter : PObj) :
    K.Iso (G.obj (parameter, (cocone compact continuous parameter).apex))
      (cocone compact continuous parameter).apex :=
  OrderCategory.Cocone.bilimitIso (first := imageCocone compact continuous parameter)
    (second := (cocone compact continuous parameter).shift)
    (OrderCategory.Cocone.map_isBilimit (slice G parameter)
      (slice_locallyContinuous continuous parameter) (compact.bilimit_isBilimit _))
    (OrderCategory.Cocone.shift_isBilimit (compact.bilimit_isBilimit _))

theorem roll_embed (parameter : PObj) (index : Nat) :
    K.comp (roll compact continuous parameter).hom
        ((slice G parameter).map ((cocone compact continuous parameter).leg index).embed) =
      ((cocone compact continuous parameter).leg (index + 1)).embed :=
  OrderCategory.Cocone.bilimitIso_embed (first := imageCocone compact continuous parameter)
    (second := (cocone compact continuous parameter).shift) _ _ index

theorem project_roll (parameter : PObj) (index : Nat) :
    K.comp ((cocone compact continuous parameter).leg (index + 1)).project
        (roll compact continuous parameter).hom =
      (slice G parameter).map ((cocone compact continuous parameter).leg index).project :=
  OrderCategory.Cocone.bilimitIso_project (first := imageCocone compact continuous parameter)
    (second := (cocone compact continuous parameter).shift) _ _ index

theorem project_unroll (parameter : PObj) (index : Nat) :
    K.comp ((slice G parameter).map ((cocone compact continuous parameter).leg index).project)
        (roll compact continuous parameter).inv =
      ((cocone compact continuous parameter).leg (index + 1)).project := by
  rw [← project_roll, K.comp_assoc, (roll compact continuous parameter).hom_inv,
    K.identity_right]

/-- The bilimit is a minimal invariant. -/
theorem minimal (parameter : PObj) :
    MinimalInvariant G parameter (cocone compact continuous parameter).apex
      (roll compact continuous parameter) := by
  intro endo fixed
  apply compact.bilimit_isBilimit
  intro index
  induction index with
  | zero => exact K.zero_least compact.zero_isEPZero _ _ endo
  | succ index previous =>
      change K.le (K.comp ((cocone compact continuous parameter).leg (index + 1)).embed
        ((cocone compact continuous parameter).leg (index + 1)).project) endo
      rw [← roll_embed, ← project_unroll, K.comp_assoc, ← K.comp_assoc
        ((slice G parameter).map _), ← (slice G parameter).map_comp]
      rw [← fixed]
      exact K.comp_mono (K.le_refl _) (K.comp_mono
        ((slice_locallyContinuous continuous parameter).monotone previous) (K.le_refl _))

/-- The stagewise maps `0 → 0, G(m, -), G(m, G(m, -)), …` between the chains
at two parameters. -/
@[expose] def stageMap (G : OrderFunctor (P.product K) K) {first second : PObj}
    (parameter : P.Hom first second) :
    ∀ index, K.Hom (stage compact G first index) (stage compact G second index)
  | 0 => K.identity compact.zero
  | index + 1 => G.map (source := (first, stage compact G first index))
      (target := (second, stage compact G second index))
      (parameter, stageMap G parameter index)

theorem stageMap_embed {first second : PObj} (parameter : P.Hom first second) (index : Nat) :
    K.comp (stageMap compact G parameter (index + 1))
        ((chain compact continuous first).step index).embed =
      K.comp ((chain compact continuous second).step index).embed
        (stageMap compact G parameter index) := by
  induction index with
  | zero => exact (compact.zero_isEPZero.1 _).2 _ _
  | succ index previous =>
      exact Transfer.map_square G parameter _ _ _ _ previous

theorem stageMap_project {first second : PObj} (parameter : P.Hom first second)
    (index : Nat) :
    K.comp (stageMap compact G parameter index)
        ((chain compact continuous first).step index).project =
      K.comp ((chain compact continuous second).step index).project
        (stageMap compact G parameter (index + 1)) := by
  induction index with
  | zero => exact (compact.zero_isEPZero.2.1 _).2 _ _
  | succ index previous =>
      exact Transfer.map_square G parameter _ _ _ _ previous

/-- The transfer between two bilimits is the supremum of the stage maps. -/
theorem transfer_eq_stageMap {first second : PObj} (parameter : P.Hom first second) :
    ∃ increasing, Transfer.transfer compact.zero_isEPZero continuous
        (roll compact continuous first) (roll compact continuous second) parameter =
      (K.order (cocone compact continuous first).apex (cocone compact continuous second).apex).sup
        (fun index => K.comp ((cocone compact continuous second).leg index).embed
          (K.comp (stageMap compact G parameter index)
            ((cocone compact continuous first).leg index).project)) increasing :=
  Transfer.transfer_eq_sup compact.zero_isEPZero continuous _ _ parameter _
    (compact.zero_isEPZero.eq_bottom _ _)
    (fun index => by
      rw [Transfer.step_comp, roll_embed, project_unroll]
      rfl)

end Solve

namespace OrderCategory.BilimitCompact

variable {PObj : Type x} {Obj : Type u} {P : OrderCategory.{x, y} PObj}
  {K : OrderCategory.{u, v} Obj} {G : OrderFunctor (P.product K) K}

/-- Smyth–Plotkin with parameters: the functor of minimal invariants of a
locally continuous `G : P × K → K` on a bilimit-compact `K`. -/
@[expose] noncomputable def solve (compact : K.BilimitCompact) (continuous : G.LocallyContinuous) :
    OrderFunctor P K :=
  Transfer.functor compact.zero_isEPZero continuous
    (fun parameter => (Solve.cocone compact continuous parameter).apex)
    (Solve.roll compact continuous) (Solve.minimal compact continuous)

/-- `roll : G(p, solve p) ≅ solve p`. -/
@[expose] noncomputable def solveRoll (compact : K.BilimitCompact) (continuous : G.LocallyContinuous)
    (parameter : PObj) :
    K.Iso (G.obj (parameter, (compact.solve continuous).obj parameter))
      ((compact.solve continuous).obj parameter) :=
  Solve.roll compact continuous parameter

theorem solve_locallyContinuous (compact : K.BilimitCompact) (continuous : G.LocallyContinuous) :
    (compact.solve continuous).LocallyContinuous :=
  Transfer.functor_locallyContinuous compact.zero_isEPZero continuous _ _ _

theorem solveRoll_natural (compact : K.BilimitCompact) (continuous : G.LocallyContinuous)
    {first second : PObj} (parameter : P.Hom first second) :
    K.comp (compact.solveRoll continuous second).hom
        (G.map (source := (first, (compact.solve continuous).obj first))
          (target := (second, (compact.solve continuous).obj second))
          (parameter, (compact.solve continuous).map parameter)) =
      K.comp ((compact.solve continuous).map parameter)
        (compact.solveRoll continuous first).hom :=
  Transfer.transfer_natural compact.zero_isEPZero continuous _ _ parameter

theorem solve_minimalInvariant (compact : K.BilimitCompact) (continuous : G.LocallyContinuous)
    (parameter : PObj) :
    MinimalInvariant G parameter ((compact.solve continuous).obj parameter)
      (compact.solveRoll continuous parameter) :=
  Solve.minimal compact continuous parameter

end OrderCategory.BilimitCompact

end

end Probability.Domain
