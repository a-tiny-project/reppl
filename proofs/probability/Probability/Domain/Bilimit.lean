module

public import Probability.Domain.Category
public import Probability.Domain.Function

/-!
# Embedding–projection pairs and bilimits

An embedding–projection pair from `A` to `B` in an order-enriched category is
`e : A → B` and `p : B → A` with `p ∘ e = id` and `e ∘ p ≤ id`. The embedding
determines the projection. Pairs compose, and a locally monotone functor
carries pairs to pairs.

A chain is an `ω`-sequence of pairs. A cocone over it is an object with a pair
from every stage, compatible with the chain in both components. It is a
bilimit when the identity is the least upper bound of the approximations
`eₙ ∘ pₙ`, equivalently their supremum. Limit–colimit coincidence (Smyth and
Plotkin): a cocone is a bilimit exactly when its embeddings form a colimit,
and then its projections form a limit. The mediating map to a cocone `fₙ` is
`sup fₙ ∘ pₙ`, and two bilimits of one chain are isomorphic along their legs.

An ep-zero is an object with exactly one morphism to and from every object,
whose composites `A → 0 → A` lie below the identity. A morphism through it is
the least morphism of its hom-CPO, `IsEPZero.bottom`. A bilimit-compact
category has an ep-zero and a bilimit for every chain. Opposites, binary products and products of
families of bilimit-compact categories are bilimit-compact. On `Kᵒᵖ × K`,
`swap` exchanges the embeddings and projections of pairs, chains and cocones,
and preserves bilimits.

A plain `ω`-sequence is a map from every stage to the next, and a cocone over it
is a compatible family of maps into one object. It is a colimit when every other
cocone receives exactly one mediating map. This is the one colimit notion. The
embeddings of a chain form a sequence, so a cocone of pairs is a colimit when
its embeddings form one. Its projections form a sequence in `Kᵒᵖ`, so it is a
limit when they form a colimit there. A cocone of pairs stays its own
structure: its legs are pairs and carry projections and their compatibility,
which a cocone of a sequence does not. A functor maps sequences and their
cocones. The initial sequence of an endofunctor iterates it on a start map
`0 → F 0`.
-/

set_option autoImplicit false

namespace Probability.Domain

public section

universe u v w x y

namespace OrderCategory

variable {Obj : Type u}

/-! ### Embedding–projection pairs -/

/-- An embedding–projection pair: `project ∘ embed = id` and `embed ∘ project ≤ id`. -/
structure EmbeddingProjection (K : OrderCategory.{u, v} Obj) (source target : Obj) where
  embed : K.Hom source target
  project : K.Hom target source
  project_embed : K.comp project embed = K.identity source
  embed_project : K.le (K.comp embed project) (K.identity target)

namespace EmbeddingProjection

variable {K : OrderCategory.{u, v} Obj}

/-- The identity pair. -/
@[expose] def identity (K : OrderCategory.{u, v} Obj) (object : Obj) :
    K.EmbeddingProjection object object where
  embed := K.identity object
  project := K.identity object
  project_embed := K.identity_left _
  embed_project := by rw [K.identity_left]; exact K.le_refl _

/-- The composite of two pairs: embeddings compose forward, projections back. -/
@[expose] def comp {first second third : Obj} (before : K.EmbeddingProjection first second)
    (after : K.EmbeddingProjection second third) : K.EmbeddingProjection first third where
  embed := K.comp after.embed before.embed
  project := K.comp before.project after.project
  project_embed := by
    rw [K.comp_assoc, ← K.comp_assoc after.project, after.project_embed, K.identity_left,
      before.project_embed]
  embed_project := by
    rw [K.comp_assoc, ← K.comp_assoc before.embed]
    refine K.le_trans (K.comp_mono (K.le_refl _)
      (K.comp_mono before.embed_project (K.le_refl after.project))) ?_
    rw [K.identity_left]
    exact after.embed_project

/-- The embedding determines the projection. -/
theorem project_eq {source target : Obj} (left right : K.EmbeddingProjection source target)
    (embed : left.embed = right.embed) : left.project = right.project := by
  have below : ∀ (first second : K.EmbeddingProjection source target),
      first.embed = second.embed → K.le second.project first.project := by
    intro first second same
    have step := K.comp_mono (K.le_refl first.project) second.embed_project
    rw [K.identity_right, ← K.comp_assoc, ← same, first.project_embed, K.identity_left] at step
    exact step
  exact K.le_antisymm (below right left embed.symm) (below left right embed)

/-- Two pairs with one embedding are equal. -/
theorem ext {source target : Obj} {left right : K.EmbeddingProjection source target}
    (embed : left.embed = right.embed) : left = right := by
  have project := project_eq left right embed
  cases left
  cases right
  cases embed
  cases project
  rfl

end EmbeddingProjection

end OrderCategory

namespace OrderFunctor

variable {Obj : Type u} {Obj' : Type x} {K : OrderCategory.{u, v} Obj}
  {L : OrderCategory.{x, y} Obj'}

/-- A locally monotone functor carries embedding–projection pairs to pairs. -/
@[expose] def mapPair (F : OrderFunctor K L)
    (monotone : ∀ {source target : Obj} (left right : K.Hom source target),
      K.le left right → L.le (F.map left) (F.map right))
    {source target : Obj} (pair : K.EmbeddingProjection source target) :
    L.EmbeddingProjection (F.obj source) (F.obj target) where
  embed := F.map pair.embed
  project := F.map pair.project
  project_embed := by rw [← F.map_comp, pair.project_embed, F.map_identity]
  embed_project := by
    rw [← F.map_comp, ← F.map_identity]
    exact monotone _ _ pair.embed_project

end OrderFunctor

namespace OrderCategory

variable {Obj : Type u}

/-! ### Sequences and their colimits -/

/-- An `ω`-sequence of maps. -/
structure Sequence (K : OrderCategory.{u, v} Obj) where
  obj : Nat → Obj
  step : ∀ index, K.Hom (obj index) (obj (index + 1))

namespace Sequence

variable {Obj' : Type x} {K : OrderCategory.{u, v} Obj}

/-- A compatible family of maps from every stage into one object. -/
structure Cocone (sequence : K.Sequence) where
  apex : Obj
  leg : ∀ index, K.Hom (sequence.obj index) apex
  compatible : ∀ index, K.comp (leg (index + 1)) (sequence.step index) = leg index

/-- A colimit: every compatible cocone receives exactly one mediating map. -/
@[expose] def Cocone.IsColimit {sequence : K.Sequence} (cocone : sequence.Cocone) : Prop :=
  ∀ other : sequence.Cocone, ∃ mediating : K.Hom cocone.apex other.apex,
    (∀ index, K.comp mediating (cocone.leg index) = other.leg index) ∧
      ∀ another : K.Hom cocone.apex other.apex,
        (∀ index, K.comp another (cocone.leg index) = other.leg index) → another = mediating

/-- The image of a sequence under a functor. -/
@[expose] def map {L : OrderCategory.{x, y} Obj'} (F : OrderFunctor K L) (sequence : K.Sequence) :
    L.Sequence where
  obj := fun index => F.obj (sequence.obj index)
  step := fun index => F.map (sequence.step index)

/-- The image of a cocone under a functor. -/
@[expose] def Cocone.map {L : OrderCategory.{x, y} Obj'} (F : OrderFunctor K L)
    {sequence : K.Sequence} (cocone : sequence.Cocone) : (sequence.map F).Cocone where
  apex := F.obj cocone.apex
  leg := fun index => F.map (cocone.leg index)
  compatible := fun index => by
    change L.comp (F.map (cocone.leg (index + 1))) (F.map (sequence.step index)) = _
    rw [← F.map_comp, cocone.compatible]

end Sequence

/-- The initial sequence of an endofunctor from a start map `0 → F 0`:
`0 → F 0 → F² 0 → …`, whose steps are the iterates of the start map. -/
@[expose] noncomputable def initialSequence {K : OrderCategory.{u, v} Obj} (F : OrderFunctor K K)
    (zero : Obj) (start : K.Hom zero (F.obj zero)) : K.Sequence where
  obj := fun index => Nat.rec zero (fun _ previous => F.obj previous) index
  step := fun index => Nat.rec (motive := fun index =>
      K.Hom (Nat.rec zero (fun _ previous => F.obj previous) index)
        (Nat.rec zero (fun _ previous => F.obj previous) (index + 1)))
    start (fun _ previous => F.map previous) index

/-! ### Chains and cocones -/

/-- An `ω`-chain of embedding–projection pairs. -/
structure Chain (K : OrderCategory.{u, v} Obj) where
  obj : Nat → Obj
  step : ∀ index, K.EmbeddingProjection (obj index) (obj (index + 1))

namespace Chain

variable {K : OrderCategory.{u, v} Obj}

/-- The composite embedding from stage `index` up `distance` stages. -/
@[expose] def embedding (chain : K.Chain) (index : Nat) :
    (distance : Nat) → K.Hom (chain.obj index) (chain.obj (index + distance))
  | 0 => K.identity _
  | distance + 1 => K.comp (chain.step (index + distance)).embed (chain.embedding index distance)

/-- The composite projection from stage `index + distance` down to `index`. -/
@[expose] def projection (chain : K.Chain) (index : Nat) :
    (distance : Nat) → K.Hom (chain.obj (index + distance)) (chain.obj index)
  | 0 => K.identity _
  | distance + 1 =>
      K.comp (chain.projection index distance) (chain.step (index + distance)).project

/-- The embeddings of a chain, as a sequence. -/
def embeddings (chain : K.Chain) : K.Sequence where
  obj := chain.obj
  step := fun index => (chain.step index).embed

/-- The projections of a chain, as a sequence in `Kᵒᵖ`. -/
def projections (chain : K.Chain) : K.opposite.Sequence where
  obj := chain.obj
  step := fun index => (chain.step index).project

end Chain

/-- A cocone of embedding–projection pairs over a chain, compatible in both
components. -/
structure Cocone (K : OrderCategory.{u, v} Obj) (chain : K.Chain) where
  apex : Obj
  leg : ∀ index, K.EmbeddingProjection (chain.obj index) apex
  embed_compatible : ∀ index,
    K.comp (leg (index + 1)).embed (chain.step index).embed = (leg index).embed
  project_compatible : ∀ index,
    K.comp (chain.step index).project (leg (index + 1)).project = (leg index).project

namespace Cocone

variable {K : OrderCategory.{u, v} Obj} {chain : K.Chain}

/-- The `index`-th approximation of the identity, `eₙ ∘ pₙ`. -/
@[expose] def approximation (cocone : K.Cocone chain) (index : Nat) :
    K.Hom cocone.apex cocone.apex :=
  K.comp (cocone.leg index).embed (cocone.leg index).project

/-- A bilimit: the identity is the least upper bound of the approximations. -/
@[expose] def IsBilimit (cocone : K.Cocone chain) : Prop :=
  ∀ bound : K.Hom cocone.apex cocone.apex,
    (∀ index, K.le (cocone.approximation index) bound) → K.le (K.identity cocone.apex) bound

/-- The embeddings of a cocone of pairs, as a cocone of the chain's embeddings. -/
def embeddings (cocone : K.Cocone chain) : chain.embeddings.Cocone where
  apex := cocone.apex
  leg := fun index => (cocone.leg index).embed
  compatible := cocone.embed_compatible

/-- The projections of a cocone of pairs, as a cocone in `Kᵒᵖ` of the chain's
projections. -/
def projections (cocone : K.Cocone chain) : chain.projections.Cocone where
  apex := cocone.apex
  leg := fun index => (cocone.leg index).project
  compatible := cocone.project_compatible

/-- The embeddings form a colimiting cocone in `K`. -/
@[expose] def IsColimit (cocone : K.Cocone chain) : Prop :=
  cocone.embeddings.IsColimit

/-- The projections form a limiting cone in `K`: a colimit in `Kᵒᵖ`. -/
@[expose] def IsLimit (cocone : K.Cocone chain) : Prop :=
  cocone.projections.IsColimit

/-- Each leg's embedding factors through a later one along the chain. -/
theorem embed_embedding (cocone : K.Cocone chain) (index : Nat) :
    ∀ distance, K.comp (cocone.leg (index + distance)).embed (chain.embedding index distance) =
      (cocone.leg index).embed
  | 0 => K.identity_right _
  | distance + 1 => by
      change K.comp (cocone.leg (index + distance + 1)).embed
        (K.comp (chain.step (index + distance)).embed (chain.embedding index distance)) = _
      rw [← K.comp_assoc, cocone.embed_compatible, cocone.embed_embedding index distance]

/-- Each leg's projection factors through a later one along the chain. -/
theorem projection_project (cocone : K.Cocone chain) (index : Nat) :
    ∀ distance, K.comp (chain.projection index distance) (cocone.leg (index + distance)).project =
      (cocone.leg index).project
  | 0 => K.identity_left _
  | distance + 1 => by
      change K.comp (K.comp (chain.projection index distance)
        (chain.step (index + distance)).project) (cocone.leg (index + distance + 1)).project = _
      rw [K.comp_assoc, cocone.project_compatible, cocone.projection_project index distance]

/-- A later projection after an earlier embedding is the chain's embedding. -/
theorem project_embed_up (cocone : K.Cocone chain) (index distance : Nat) :
    K.comp (cocone.leg (index + distance)).project (cocone.leg index).embed =
      chain.embedding index distance := by
  rw [← cocone.embed_embedding index distance, ← K.comp_assoc,
    (cocone.leg (index + distance)).project_embed, K.identity_left]

/-- An earlier projection after a later embedding is the chain's projection. -/
theorem project_embed_down (cocone : K.Cocone chain) (index distance : Nat) :
    K.comp (cocone.leg index).project (cocone.leg (index + distance)).embed =
      chain.projection index distance := by
  rw [← cocone.projection_project index distance, K.comp_assoc,
    (cocone.leg (index + distance)).project_embed, K.identity_right]

/-- The approximations increase. -/
theorem approximation_le_succ (cocone : K.Cocone chain) (index : Nat) :
    K.le (cocone.approximation index) (cocone.approximation (index + 1)) := by
  unfold approximation
  rw [← cocone.embed_compatible index, ← cocone.project_compatible index, K.comp_assoc,
    ← K.comp_assoc (chain.step index).embed]
  refine K.le_trans (K.comp_mono (K.le_refl _)
    (K.comp_mono (chain.step index).embed_project (K.le_refl _))) ?_
  rw [K.identity_left]
  exact K.le_refl _

/-- The approximations form a chain below the identity. -/
theorem approximation_chain (cocone : K.Cocone chain) :
    (K.order cocone.apex cocone.apex).Chain cocone.approximation ∧
      ∀ index, K.le (cocone.approximation index) (K.identity cocone.apex) :=
  ⟨CPO.chain_of_succ _ cocone.approximation_le_succ, fun index => (cocone.leg index).embed_project⟩

/-- `sup_n eₙ ∘ pₙ = id`, the defining equation of a bilimit. -/
theorem isBilimit_iff_sup (cocone : K.Cocone chain)
    (increasing : (K.order cocone.apex cocone.apex).Chain cocone.approximation) :
    cocone.IsBilimit ↔
      (K.order cocone.apex cocone.apex).sup cocone.approximation increasing =
        K.identity cocone.apex := by
  constructor
  · intro bilimit
    exact K.le_antisymm
      ((K.order _ _).sup_least _ _ _ (cocone.approximation_chain).2)
      (bilimit _ ((K.order _ _).below_sup _ increasing))
  · intro sup bound above
    rw [← sup]
    exact (K.order _ _).sup_least _ _ _ above

/-- In a bilimit the identity is the supremum of the approximations. -/
theorem sup_approximation {cocone : K.Cocone chain} (bilimit : cocone.IsBilimit) :
    (K.order cocone.apex cocone.apex).sup cocone.approximation
        (cocone.approximation_chain).1 = K.identity cocone.apex :=
  (cocone.isBilimit_iff_sup _).mp bilimit

/-- Composites `fₙ ∘ pₙ` of a compatible family `fₙ` increase. -/
theorem mediating_chain (cocone : K.Cocone chain) {target : Obj}
    (legs : ∀ index, K.Hom (chain.obj index) target)
    (compatible : ∀ index, K.comp (legs (index + 1)) (chain.step index).embed = legs index) :
    (K.order cocone.apex target).Chain
      (fun index => K.comp (legs index) (cocone.leg index).project) := by
  apply CPO.chain_of_succ
  intro index
  change K.le (K.comp (legs index) (cocone.leg index).project) _
  rw [← compatible index, ← cocone.project_compatible index, K.comp_assoc,
    ← K.comp_assoc (chain.step index).embed]
  refine K.le_trans (K.comp_mono (K.le_refl _)
    (K.comp_mono (chain.step index).embed_project (K.le_refl _))) ?_
  rw [K.identity_left]
  exact K.le_refl _

/-- The mediating map out of a cocone, `sup fₙ ∘ pₙ`. -/
@[expose] def mediate (cocone : K.Cocone chain) {target : Obj}
    (legs : ∀ index, K.Hom (chain.obj index) target)
    (compatible : ∀ index, K.comp (legs (index + 1)) (chain.step index).embed = legs index) :
    K.Hom cocone.apex target :=
  (K.order cocone.apex target).sup _ (cocone.mediating_chain legs compatible)

/-- A compatible family is constant along the chain's embeddings. -/
private theorem legs_embedding {target : Obj} (legs : ∀ index, K.Hom (chain.obj index) target)
    (compatible : ∀ index, K.comp (legs (index + 1)) (chain.step index).embed = legs index)
    (index : Nat) :
    ∀ distance, K.comp (legs (index + distance)) (chain.embedding index distance) = legs index
  | 0 => K.identity_right _
  | distance + 1 => by
      change K.comp (legs (index + distance + 1))
        (K.comp (chain.step (index + distance)).embed (chain.embedding index distance)) = _
      rw [← K.comp_assoc, compatible, legs_embedding legs compatible index distance]

/-- The mediating map restricts to each leg of the family. -/
theorem mediate_embed (cocone : K.Cocone chain) {target : Obj}
    (legs : ∀ index, K.Hom (chain.obj index) target)
    (compatible : ∀ index, K.comp (legs (index + 1)) (chain.step index).embed = legs index)
    (index : Nat) :
    K.comp (cocone.mediate legs compatible) (cocone.leg index).embed = legs index := by
  unfold mediate
  rw [(K.comp_continuous_left _).preserves]
  refine CPO.sup_eventually _ _ _ index _ (fun distance => ?_)
  change K.comp (K.comp (legs (distance + index)) (cocone.leg (distance + index)).project)
    (cocone.leg index).embed = legs index
  rw [Nat.add_comm distance index, K.comp_assoc, cocone.project_embed_up,
    legs_embedding legs compatible]

/-- In a bilimit, a map out of the apex is determined by its restrictions to
the legs. -/
theorem eq_of_embed {cocone : K.Cocone chain} (bilimit : cocone.IsBilimit) {target : Obj}
    {left right : K.Hom cocone.apex target}
    (same : ∀ index, K.comp left (cocone.leg index).embed =
      K.comp right (cocone.leg index).embed) : left = right := by
  have expand : ∀ morphism : K.Hom cocone.apex target, morphism =
      (K.order cocone.apex target).sup
        (fun index => K.comp (K.comp morphism (cocone.leg index).embed)
          (cocone.leg index).project)
        (fun first second below => by
          simp only [K.comp_assoc]
          exact K.comp_mono (K.le_refl _) ((cocone.approximation_chain).1 first second below)) := by
    intro morphism
    conv => lhs; rw [← K.identity_right morphism, ← sup_approximation bilimit]
    rw [(K.comp_continuous_right _).preserves]
    simp only [K.comp_assoc]
    rfl
  rw [expand left, expand right]
  simp only [same]

/-- A bilimit's mediating map is the unique map restricting to each leg. -/
theorem eq_mediate {cocone : K.Cocone chain} (bilimit : cocone.IsBilimit) {target : Obj}
    (legs : ∀ index, K.Hom (chain.obj index) target)
    (compatible : ∀ index, K.comp (legs (index + 1)) (chain.step index).embed = legs index)
    (other : K.Hom cocone.apex target)
    (restricts : ∀ index, K.comp other (cocone.leg index).embed = legs index) :
    other = cocone.mediate legs compatible :=
  eq_of_embed bilimit (fun index => by rw [restricts, mediate_embed])

/-- Limit–colimit coincidence (Smyth–Plotkin): a cocone of pairs is a bilimit
exactly when its embeddings form a colimit. -/
theorem isBilimit_iff_isColimit (cocone : K.Cocone chain) :
    cocone.IsBilimit ↔ cocone.IsColimit := by
  constructor
  · rintro bilimit ⟨target, legs, compatible⟩
    exact ⟨cocone.mediate legs compatible, cocone.mediate_embed legs compatible,
      fun other restricts => eq_mediate bilimit legs compatible other restricts⟩
  · intro colimit bound above
    have legsCompatible : ∀ index, K.comp (cocone.leg (index + 1)).embed (chain.step index).embed =
        (cocone.leg index).embed := cocone.embed_compatible
    obtain ⟨_, _, unique⟩ := colimit cocone.embeddings
    have supEmbed : ∀ index, K.comp ((K.order cocone.apex cocone.apex).sup cocone.approximation
        (cocone.approximation_chain).1) (cocone.leg index).embed = (cocone.leg index).embed :=
      cocone.mediate_embed (fun index => (cocone.leg index).embed) legsCompatible
    have identityEmbed : ∀ index, K.comp (K.identity cocone.apex) (cocone.leg index).embed =
        (cocone.leg index).embed := fun _ => K.identity_left _
    have equal := (unique _ supEmbed).trans (unique _ identityEmbed).symm
    rw [← equal]
    exact (K.order _ _).sup_least _ _ _ above

/-- A compatible family into the chain is constant along its projections. -/
theorem projection_legs {source : Obj} (legs : ∀ index, K.Hom source (chain.obj index))
    (compatible : ∀ index, K.comp (chain.step index).project (legs (index + 1)) = legs index)
    (index : Nat) :
    ∀ distance, K.comp (chain.projection index distance) (legs (index + distance)) = legs index
  | 0 => K.identity_left _
  | distance + 1 => by
      change K.comp (K.comp (chain.projection index distance)
        (chain.step (index + distance)).project) (legs (index + distance + 1)) = _
      rw [K.comp_assoc, compatible, projection_legs legs compatible index distance]

/-- A bilimit's projections form a limit; the mediating map is `sup eₙ ∘ gₙ`. -/
theorem isBilimit_isLimit {cocone : K.Cocone chain} (bilimit : cocone.IsBilimit) :
    cocone.IsLimit := by
  rintro ⟨source, legs, compatible⟩
  suffices limit : ∀ (legs : ∀ index, K.Hom source (chain.obj index)),
      (∀ index, K.comp (chain.step index).project (legs (index + 1)) = legs index) →
      ∃ mediating : K.Hom source cocone.apex,
        (∀ index, K.comp (cocone.leg index).project mediating = legs index) ∧
          ∀ other : K.Hom source cocone.apex,
            (∀ index, K.comp (cocone.leg index).project other = legs index) → other = mediating from
    limit legs compatible
  clear legs compatible
  intro legs compatible
  have increasing : (K.order source cocone.apex).Chain
      (fun index => K.comp (cocone.leg index).embed (legs index)) := by
    apply CPO.chain_of_succ
    intro index
    change K.le (K.comp (cocone.leg index).embed (legs index)) _
    rw [← compatible index, ← cocone.embed_compatible index, ← K.comp_assoc,
      K.comp_assoc (cocone.leg (index + 1)).embed]
    refine K.le_trans (K.comp_mono
      (K.comp_mono (K.le_refl _) (chain.step index).embed_project) (K.le_refl _)) ?_
    rw [K.identity_right]
    exact K.le_refl _
  have restricts : ∀ index, K.comp (cocone.leg index).project
      ((K.order source cocone.apex).sup _ increasing) = legs index := by
    intro index
    rw [(K.comp_continuous_right _).preserves]
    refine CPO.sup_eventually _ _ _ index _ (fun distance => ?_)
    change K.comp (cocone.leg index).project
      (K.comp (cocone.leg (distance + index)).embed (legs (distance + index))) = legs index
    rw [Nat.add_comm distance index, ← K.comp_assoc, cocone.project_embed_down,
      projection_legs legs compatible]
  refine ⟨_, restricts, fun other otherRestricts => ?_⟩
  rw [← K.identity_left other, ← sup_approximation bilimit,
    (K.comp_continuous_left _).preserves]
  congr 1
  funext index
  change K.comp (K.comp (cocone.leg index).embed (cocone.leg index).project) other = _
  rw [K.comp_assoc, otherRestricts]

/-- Two bilimits of one chain are isomorphic, compatibly with the legs. -/
@[expose] def bilimitIso {first second : K.Cocone chain} (firstBilimit : first.IsBilimit)
    (secondBilimit : second.IsBilimit) : K.Iso first.apex second.apex where
  hom := first.mediate (fun index => (second.leg index).embed) second.embed_compatible
  inv := second.mediate (fun index => (first.leg index).embed) first.embed_compatible
  inv_hom := eq_of_embed firstBilimit (fun index => by
    rw [K.comp_assoc, mediate_embed, mediate_embed, K.identity_left])
  hom_inv := eq_of_embed secondBilimit (fun index => by
    rw [K.comp_assoc, mediate_embed, mediate_embed, K.identity_left])

theorem bilimitIso_embed {first second : K.Cocone chain} (firstBilimit : first.IsBilimit)
    (secondBilimit : second.IsBilimit) (index : Nat) :
    K.comp (bilimitIso firstBilimit secondBilimit).hom (first.leg index).embed =
      (second.leg index).embed :=
  first.mediate_embed (fun index => (second.leg index).embed) second.embed_compatible index

end Cocone

end OrderCategory

namespace OrderCategory

variable {Obj : Type u}

/-! ### Ep-zeros and bilimit-compact categories -/

/-- An ep-zero: exactly one morphism to and from every object, and every
composite through it lies below the identity. -/
@[expose] def IsEPZero (K : OrderCategory.{u, v} Obj) (zero : Obj) : Prop :=
  K.IsInitial zero ∧ K.opposite.IsInitial zero ∧
    ∀ (object : Obj) (into : K.Hom zero object) (out : K.Hom object zero),
      K.le (K.comp into out) (K.identity object)

/-- A morphism through an ep-zero is the least morphism of its hom-set. -/
theorem zero_least (K : OrderCategory.{u, v} Obj) {zero : Obj} (isZero : K.IsEPZero zero)
    {source target : Obj} (into : K.Hom zero target) (out : K.Hom source zero)
    (morphism : K.Hom source target) : K.le (K.comp into out) morphism := by
  obtain ⟨sourceInto⟩ := (isZero.1 source).1
  have below := K.comp_mono (K.le_refl morphism) (isZero.2.2 source sourceInto out)
  rw [K.identity_right, ← K.comp_assoc, (isZero.1 target).2 (K.comp morphism sourceInto) into]
    at below
  exact below

namespace IsEPZero

variable {K : OrderCategory.{u, v} Obj} {zero : Obj}

/-- The morphism out of an ep-zero. -/
@[expose] noncomputable def into (isZero : K.IsEPZero zero) (target : Obj) : K.Hom zero target :=
  Classical.choice (isZero.1 target).1

/-- The morphism into an ep-zero. -/
@[expose] noncomputable def out (isZero : K.IsEPZero zero) (source : Obj) : K.Hom source zero :=
  Classical.choice (isZero.2.1 source).1

/-- The least morphism of a hom-CPO, through the zero. -/
@[expose] noncomputable def bottom (isZero : K.IsEPZero zero) (source target : Obj) :
    K.Hom source target :=
  K.comp (isZero.into target) (isZero.out source)

/-- Every morphism through the zero is the bottom. -/
theorem eq_bottom (isZero : K.IsEPZero zero) {source target : Obj}
    (into : K.Hom zero target) (out : K.Hom source zero) :
    K.comp into out = isZero.bottom source target := by
  unfold bottom
  rw [(isZero.1 target).2 into (isZero.into target), (isZero.2.1 source).2 out (isZero.out source)]

/-- The bottom of each hom-CPO. -/
@[expose] noncomputable def pointed (isZero : K.IsEPZero zero) (source target : Obj) :
    Pointed (K.order source target) where
  bottom := isZero.bottom source target
  below := K.zero_least isZero _ _

theorem comp_bottom (isZero : K.IsEPZero zero) {source target final : Obj}
    (after : K.Hom target final) :
    K.comp after (isZero.bottom source target) = isZero.bottom source final := by
  unfold bottom
  rw [← K.comp_assoc]
  exact isZero.eq_bottom _ _

theorem bottom_comp (isZero : K.IsEPZero zero) {initial source target : Obj}
    (before : K.Hom initial source) :
    K.comp (isZero.bottom source target) before = isZero.bottom initial target := by
  unfold bottom
  rw [K.comp_assoc]
  exact isZero.eq_bottom _ _

end IsEPZero

/-- A bilimit-compact category: an ep-zero, and a bilimit for every chain of
pairs. -/
structure BilimitCompact (K : OrderCategory.{u, v} Obj) where
  zero : Obj
  zero_isEPZero : K.IsEPZero zero
  bilimit : (chain : K.Chain) → K.Cocone chain
  bilimit_isBilimit : ∀ chain, (bilimit chain).IsBilimit

/-! ### Opposites -/

namespace EmbeddingProjection

variable {K : OrderCategory.{u, v} Obj}

/-- A pair of the opposite category is a pair of `K` in the same direction,
with embedding and projection exchanged. -/
@[expose] def ofOpposite {source target : Obj}
    (pair : K.opposite.EmbeddingProjection source target) :
    K.EmbeddingProjection source target where
  embed := pair.project
  project := pair.embed
  project_embed := pair.project_embed
  embed_project := pair.embed_project

/-- A pair of `K` as a pair of the opposite category. -/
@[expose] def toOpposite {source target : Obj} (pair : K.EmbeddingProjection source target) :
    K.opposite.EmbeddingProjection source target where
  embed := pair.project
  project := pair.embed
  project_embed := pair.project_embed
  embed_project := pair.embed_project

end EmbeddingProjection

namespace Chain

variable {K : OrderCategory.{u, v} Obj}

/-- A chain of the opposite category as a chain of `K`. -/
@[expose] def ofOpposite (chain : K.opposite.Chain) : K.Chain :=
  ⟨chain.obj, fun index => (chain.step index).ofOpposite⟩

end Chain

namespace Cocone

variable {K : OrderCategory.{u, v} Obj} {chain : K.opposite.Chain}

/-- A cocone of the opposite category as a cocone of `K`. -/
@[expose] def ofOpposite (cocone : K.opposite.Cocone chain) : K.Cocone chain.ofOpposite where
  apex := cocone.apex
  leg := fun index => (cocone.leg index).ofOpposite
  embed_compatible := cocone.project_compatible
  project_compatible := cocone.embed_compatible

/-- The approximations, and so bilimits, are the same in `K` and its opposite. -/
theorem ofOpposite_isBilimit {cocone : K.opposite.Cocone chain} (bilimit : cocone.IsBilimit) :
    cocone.ofOpposite.IsBilimit := bilimit

end Cocone

namespace BilimitCompact

variable {K : OrderCategory.{u, v} Obj}

/-- The opposite of a bilimit-compact category is bilimit-compact. -/
@[expose] def opposite (compact : K.BilimitCompact) : K.opposite.BilimitCompact where
  zero := compact.zero
  zero_isEPZero := ⟨compact.zero_isEPZero.2.1, compact.zero_isEPZero.1,
    fun object into out => compact.zero_isEPZero.2.2 object out into⟩
  bilimit := fun chain =>
    { apex := (compact.bilimit chain.ofOpposite).apex
      leg := fun index => ((compact.bilimit chain.ofOpposite).leg index).toOpposite
      embed_compatible := (compact.bilimit chain.ofOpposite).project_compatible
      project_compatible := (compact.bilimit chain.ofOpposite).embed_compatible }
  bilimit_isBilimit := fun chain => compact.bilimit_isBilimit chain.ofOpposite

end BilimitCompact

/-! ### Products -/

namespace EmbeddingProjection

variable {Obj' : Type x} {K : OrderCategory.{u, v} Obj} {L : OrderCategory.{x, y} Obj'}

/-- The first component of a pair of a product category. -/
@[expose] def first {source target : Obj × Obj'}
    (pair : (K.product L).EmbeddingProjection source target) :
    K.EmbeddingProjection source.1 target.1 where
  embed := pair.embed.1
  project := pair.project.1
  project_embed := congrArg Prod.fst pair.project_embed
  embed_project := pair.embed_project.1

/-- The second component of a pair of a product category. -/
@[expose] def second {source target : Obj × Obj'}
    (pair : (K.product L).EmbeddingProjection source target) :
    L.EmbeddingProjection source.2 target.2 where
  embed := pair.embed.2
  project := pair.project.2
  project_embed := congrArg Prod.snd pair.project_embed
  embed_project := pair.embed_project.2

/-- Componentwise pairs form a pair of the product. -/
@[expose] def pair {source target : Obj × Obj'} (left : K.EmbeddingProjection source.1 target.1)
    (right : L.EmbeddingProjection source.2 target.2) :
    (K.product L).EmbeddingProjection source target where
  embed := (left.embed, right.embed)
  project := (left.project, right.project)
  project_embed := Prod.ext left.project_embed right.project_embed
  embed_project := ⟨left.embed_project, right.embed_project⟩

end EmbeddingProjection

namespace Chain

variable {Obj' : Type x} {K : OrderCategory.{u, v} Obj} {L : OrderCategory.{x, y} Obj'}

/-- The first component of a chain of a product category. -/
@[expose] def first (chain : (K.product L).Chain) : K.Chain :=
  ⟨fun index => (chain.obj index).1, fun index => (chain.step index).first⟩

/-- The second component of a chain of a product category. -/
@[expose] def second (chain : (K.product L).Chain) : L.Chain :=
  ⟨fun index => (chain.obj index).2, fun index => (chain.step index).second⟩

end Chain

namespace Cocone

variable {Obj' : Type x} {K : OrderCategory.{u, v} Obj} {L : OrderCategory.{x, y} Obj'}
  {chain : (K.product L).Chain}

/-- The first component of a cocone of a product category. -/
@[expose] def first (cocone : (K.product L).Cocone chain) : K.Cocone chain.first where
  apex := cocone.apex.1
  leg := fun index => (cocone.leg index).first
  embed_compatible := fun index => congrArg Prod.fst (cocone.embed_compatible index)
  project_compatible := fun index => congrArg Prod.fst (cocone.project_compatible index)

/-- The second component of a cocone of a product category. -/
@[expose] def second (cocone : (K.product L).Cocone chain) : L.Cocone chain.second where
  apex := cocone.apex.2
  leg := fun index => (cocone.leg index).second
  embed_compatible := fun index => congrArg Prod.snd (cocone.embed_compatible index)
  project_compatible := fun index => congrArg Prod.snd (cocone.project_compatible index)

theorem first_isBilimit {cocone : (K.product L).Cocone chain} (bilimit : cocone.IsBilimit) :
    cocone.first.IsBilimit := by
  rw [isBilimit_iff_sup _ (approximation_chain _).1]
  exact congrArg Prod.fst (sup_approximation bilimit)

theorem second_isBilimit {cocone : (K.product L).Cocone chain} (bilimit : cocone.IsBilimit) :
    cocone.second.IsBilimit := by
  rw [isBilimit_iff_sup _ (approximation_chain _).1]
  exact congrArg Prod.snd (sup_approximation bilimit)

end Cocone

namespace BilimitCompact

variable {Obj' : Type x} {K : OrderCategory.{u, v} Obj} {L : OrderCategory.{x, y} Obj'}

/-- The product of two bilimit-compact categories is bilimit-compact. -/
@[expose] def product (left : K.BilimitCompact) (right : L.BilimitCompact) :
    (K.product L).BilimitCompact where
  zero := (left.zero, right.zero)
  zero_isEPZero :=
    ⟨fun target =>
      ⟨let ⟨first⟩ := (left.zero_isEPZero.1 target.1).1
       let ⟨second⟩ := (right.zero_isEPZero.1 target.2).1
       ⟨(first, second)⟩,
       fun one other => Prod.ext ((left.zero_isEPZero.1 target.1).2 one.1 other.1)
        ((right.zero_isEPZero.1 target.2).2 one.2 other.2)⟩,
     fun source =>
      ⟨let ⟨first⟩ := (left.zero_isEPZero.2.1 source.1).1
       let ⟨second⟩ := (right.zero_isEPZero.2.1 source.2).1
       ⟨(first, second)⟩,
       fun one other => Prod.ext ((left.zero_isEPZero.2.1 source.1).2 one.1 other.1)
        ((right.zero_isEPZero.2.1 source.2).2 one.2 other.2)⟩,
     fun object into out => ⟨left.zero_isEPZero.2.2 object.1 into.1 out.1,
      right.zero_isEPZero.2.2 object.2 into.2 out.2⟩⟩
  bilimit := fun chain =>
    { apex := ((left.bilimit chain.first).apex, (right.bilimit chain.second).apex)
      leg := fun index => EmbeddingProjection.pair ((left.bilimit chain.first).leg index)
        ((right.bilimit chain.second).leg index)
      embed_compatible := fun index => Prod.ext ((left.bilimit chain.first).embed_compatible index)
        ((right.bilimit chain.second).embed_compatible index)
      project_compatible := fun index =>
        Prod.ext ((left.bilimit chain.first).project_compatible index)
          ((right.bilimit chain.second).project_compatible index) }
  bilimit_isBilimit := fun chain bound above =>
    ⟨left.bilimit_isBilimit chain.first bound.1 (fun index => (above index).1),
      right.bilimit_isBilimit chain.second bound.2 (fun index => (above index).2)⟩

end BilimitCompact

/-! ### Products of families -/

namespace EmbeddingProjection

variable {I : Type w} {Objs : I → Type u} {K : ∀ index, OrderCategory.{u, v} (Objs index)}

/-- The component of a pair of a product of a family. -/
@[expose] def component {source target : ∀ index, Objs index}
    (pair : (OrderCategory.pi K).EmbeddingProjection source target) (index : I) :
    (K index).EmbeddingProjection (source index) (target index) where
  embed := pair.embed index
  project := pair.project index
  project_embed := congrFun pair.project_embed index
  embed_project := pair.embed_project index

/-- Componentwise pairs form a pair of the product of the family. -/
@[expose] def tuple {source target : ∀ index, Objs index}
    (pairs : ∀ index, (K index).EmbeddingProjection (source index) (target index)) :
    (OrderCategory.pi K).EmbeddingProjection source target where
  embed := fun index => (pairs index).embed
  project := fun index => (pairs index).project
  project_embed := funext (fun index => (pairs index).project_embed)
  embed_project := fun index => (pairs index).embed_project

end EmbeddingProjection

namespace Chain

variable {I : Type w} {Objs : I → Type u} {K : ∀ index, OrderCategory.{u, v} (Objs index)}

/-- One component of a chain of a product of a family. -/
@[expose] def component (chain : (OrderCategory.pi K).Chain) (index : I) : (K index).Chain :=
  ⟨fun stage => chain.obj stage index, fun stage => (chain.step stage).component index⟩

end Chain

namespace Cocone

variable {I : Type w} {Objs : I → Type u} {K : ∀ index, OrderCategory.{u, v} (Objs index)}
  {chain : (OrderCategory.pi K).Chain}

/-- One component of a cocone of a product of a family. -/
@[expose] def component (cocone : (OrderCategory.pi K).Cocone chain) (index : I) :
    (K index).Cocone (chain.component index) where
  apex := cocone.apex index
  leg := fun stage => (cocone.leg stage).component index
  embed_compatible := fun stage => congrFun (cocone.embed_compatible stage) index
  project_compatible := fun stage => congrFun (cocone.project_compatible stage) index

theorem component_isBilimit {cocone : (OrderCategory.pi K).Cocone chain}
    (bilimit : cocone.IsBilimit) (index : I) : (cocone.component index).IsBilimit := by
  rw [isBilimit_iff_sup _ (approximation_chain _).1]
  exact congrFun (sup_approximation bilimit) index

end Cocone

namespace BilimitCompact

variable {I : Type w} {Objs : I → Type u} {K : ∀ index, OrderCategory.{u, v} (Objs index)}

/-- A product of a family of bilimit-compact categories is bilimit-compact. -/
@[expose] def pi (compact : ∀ index, (K index).BilimitCompact) :
    (OrderCategory.pi K).BilimitCompact where
  zero := fun index => (compact index).zero
  zero_isEPZero :=
    ⟨fun target =>
      ⟨⟨fun index => Classical.choice ((compact index).zero_isEPZero.1 (target index)).1⟩,
       fun one other => funext (fun index =>
        ((compact index).zero_isEPZero.1 (target index)).2 (one index) (other index))⟩,
     fun source =>
      ⟨⟨fun index => Classical.choice ((compact index).zero_isEPZero.2.1 (source index)).1⟩,
       fun one other => funext (fun index =>
        ((compact index).zero_isEPZero.2.1 (source index)).2 (one index) (other index))⟩,
     fun object into out index =>
      (compact index).zero_isEPZero.2.2 (object index) (into index) (out index)⟩
  bilimit := fun chain =>
    { apex := fun index => ((compact index).bilimit (chain.component index)).apex
      leg := fun stage => EmbeddingProjection.tuple (fun index =>
        ((compact index).bilimit (chain.component index)).leg stage)
      embed_compatible := fun stage => funext (fun index =>
        ((compact index).bilimit (chain.component index)).embed_compatible stage)
      project_compatible := fun stage => funext (fun index =>
        ((compact index).bilimit (chain.component index)).project_compatible stage) }
  bilimit_isBilimit := fun chain bound above index =>
    (compact index).bilimit_isBilimit (chain.component index) (bound index)
      (fun stage => above stage index)

end BilimitCompact

end OrderCategory

/-! ### The swap of `Kᵒᵖ × K` -/

namespace OrderCategory

variable {Obj : Type u}

namespace EmbeddingProjection

variable {K : OrderCategory.{u, v} Obj}

/-- The swap of a pair: embedding and projection exchange. -/
@[expose] def swap {source target : Obj × Obj}
    (pair : (K.opposite.product K).EmbeddingProjection source target) :
    (K.opposite.product K).EmbeddingProjection (source.2, source.1) (target.2, target.1) where
  embed := K.swap pair.project
  project := K.swap pair.embed
  project_embed := Prod.ext (congrArg Prod.snd pair.project_embed)
    (congrArg Prod.fst pair.project_embed)
  embed_project := ⟨pair.embed_project.2, pair.embed_project.1⟩

end EmbeddingProjection

/-- The swap of a chain. -/
@[expose] def Chain.swap {K : OrderCategory.{u, v} Obj} (chain : (K.opposite.product K).Chain) :
    (K.opposite.product K).Chain :=
  ⟨fun index => ((chain.obj index).2, (chain.obj index).1), fun index => (chain.step index).swap⟩

namespace Cocone

variable {K : OrderCategory.{u, v} Obj} {chain : (K.opposite.product K).Chain}

/-- The swap of a cocone. -/
@[expose] def swap (cocone : (K.opposite.product K).Cocone chain) :
    (K.opposite.product K).Cocone chain.swap where
  apex := (cocone.apex.2, cocone.apex.1)
  leg := fun index => (cocone.leg index).swap
  embed_compatible := fun index => Prod.ext (congrArg Prod.snd (cocone.project_compatible index))
    (congrArg Prod.fst (cocone.project_compatible index))
  project_compatible := fun index => Prod.ext (congrArg Prod.snd (cocone.embed_compatible index))
    (congrArg Prod.fst (cocone.embed_compatible index))

theorem swap_isBilimit {cocone : (K.opposite.product K).Cocone chain}
    (bilimit : cocone.IsBilimit) : cocone.swap.IsBilimit := fun bound above =>
  have below := bilimit (K.swap bound) (fun index => ⟨(above index).2, (above index).1⟩)
  ⟨below.2, below.1⟩

end Cocone

end OrderCategory

namespace OrderCategory

namespace Chain

variable {Obj : Type u} {K : OrderCategory.{u, v} Obj}

/-! ### Moving along a chain -/

/-- The identity between two names of one stage. -/
@[expose] def transport (chain : K.Chain) {first second : Nat} (same : first = second) :
    K.Hom (chain.obj first) (chain.obj second) :=
  same ▸ K.identity (chain.obj first)

private theorem transport_self (chain : K.Chain) {index : Nat} (same : index = index) :
    chain.transport same = K.identity (chain.obj index) := rfl

private theorem transport_embed (chain : K.Chain) {first second : Nat} (same : first = second) :
    K.comp (chain.transport (congrArg Nat.succ same)) (chain.step first).embed =
      K.comp (chain.step second).embed (chain.transport same) := by
  subst same
  rw [transport_self, transport_self, K.identity_left, K.identity_right]

private theorem transport_project (chain : K.Chain) {first second : Nat} (same : first = second) :
    K.comp (chain.transport same) (chain.step first).project =
      K.comp (chain.step second).project (chain.transport (congrArg Nat.succ same)) := by
  subst same
  rw [transport_self, transport_self, K.identity_left, K.identity_right]

/-- Up then down the same distance is the identity. -/
theorem projection_embedding (chain : K.Chain) (index : Nat) :
    ∀ distance, K.comp (chain.projection index distance) (chain.embedding index distance) =
      K.identity (chain.obj index)
  | 0 => K.identity_left _
  | distance + 1 => by
      change K.comp (K.comp (chain.projection index distance)
        (chain.step (index + distance)).project)
        (K.comp (chain.step (index + distance)).embed (chain.embedding index distance)) = _
      rw [K.comp_assoc, ← K.comp_assoc (chain.step (index + distance)).project,
        (chain.step (index + distance)).project_embed, K.identity_left,
        chain.projection_embedding index distance]

/-- Down then up the same distance lies below the identity. -/
theorem embedding_projection_le (chain : K.Chain) (index : Nat) :
    ∀ distance, K.le (K.comp (chain.embedding index distance) (chain.projection index distance))
      (K.identity (chain.obj (index + distance)))
  | 0 => by
      change K.le (K.comp (K.identity _) (K.identity _)) _
      rw [K.identity_left]
      exact K.le_refl _
  | distance + 1 => by
      change K.le (K.comp (K.comp (chain.step (index + distance)).embed
        (chain.embedding index distance)) (K.comp (chain.projection index distance)
        (chain.step (index + distance)).project)) _
      rw [K.comp_assoc, ← K.comp_assoc (chain.embedding index distance)]
      refine K.le_trans (K.comp_mono (K.le_refl _)
        (K.comp_mono (chain.embedding_projection_le index distance) (K.le_refl _))) ?_
      rw [K.identity_left]
      exact (chain.step (index + distance)).embed_project

/-- Projecting one more stage at the bottom is projecting from one stage higher. -/
theorem project_projection (chain : K.Chain) (index : Nat) :
    ∀ distance, K.comp (chain.step index).project (chain.projection (index + 1) distance) =
      K.comp (chain.projection index (distance + 1)) (chain.transport (Nat.succ_add index distance))
  | 0 => by
      change K.comp (chain.step index).project (K.identity _) =
        K.comp (K.comp (K.identity _) (chain.step index).project) (chain.transport _)
      rw [transport_self, K.identity_right, K.identity_left, K.identity_right]
  | distance + 1 => by
      change K.comp (chain.step index).project (K.comp (chain.projection (index + 1) distance)
        (chain.step (index + 1 + distance)).project) =
        K.comp (K.comp (chain.projection index (distance + 1))
          (chain.step (index + (distance + 1))).project) (chain.transport _)
      rw [← K.comp_assoc, chain.project_projection index distance, K.comp_assoc, K.comp_assoc,
        chain.transport_project (Nat.succ_add index distance)]
      rfl

/-- Embedding one more stage at the bottom is embedding from one stage lower. -/
theorem embedding_embed (chain : K.Chain) (index : Nat) :
    ∀ distance, K.comp (chain.embedding (index + 1) distance) (chain.step index).embed =
      K.comp (chain.transport (Nat.succ_add index distance).symm)
        (chain.embedding index (distance + 1))
  | 0 => by
      change K.comp (K.identity _) (chain.step index).embed =
        K.comp (chain.transport _) (K.comp (chain.step index).embed (K.identity _))
      rw [transport_self, K.identity_left, K.identity_left, K.identity_right]
  | distance + 1 => by
      change K.comp (K.comp (chain.step (index + 1 + distance)).embed
        (chain.embedding (index + 1) distance)) (chain.step index).embed =
        K.comp (chain.transport _) (K.comp (chain.step (index + (distance + 1))).embed
          (chain.embedding index (distance + 1)))
      rw [K.comp_assoc, chain.embedding_embed index distance, ← K.comp_assoc, ← K.comp_assoc,
        ← chain.transport_embed (Nat.succ_add index distance).symm]
      rfl

end Chain

end OrderCategory

namespace OrderCategory

namespace Chain

variable {Obj : Type u} {K : OrderCategory.{u, v} Obj}

private theorem transport_trans (chain : K.Chain) {first second third : Nat} (before : first = second)
    (after : second = third) :
    K.comp (chain.transport after) (chain.transport before) =
      chain.transport (before.trans after) := by
  subst before
  subst after
  exact K.identity_left _

private theorem transport_embed' (chain : K.Chain) {first second : Nat} (same : first = second)
    (succSame : first + 1 = second + 1) :
    K.comp (chain.transport succSame) (chain.step first).embed =
      K.comp (chain.step second).embed (chain.transport same) :=
  chain.transport_embed same

/-- The map from stage `index` to stage `target`: up to `index + target`,
then down to `target`. -/
@[expose] def reach (chain : K.Chain) (index target : Nat) :
    K.Hom (chain.obj index) (chain.obj target) :=
  K.comp (chain.projection target index)
    (K.comp (chain.transport (Nat.add_comm index target)) (chain.embedding index target))

theorem reach_self (chain : K.Chain) (index : Nat) :
    chain.reach index index = K.identity (chain.obj index) := by
  unfold reach
  rw [transport_self, K.identity_left, projection_embedding]

/-- Going one stage further up and one further down agrees with `reach`. -/
private theorem reach_succ (chain : K.Chain) (index target : Nat)
    (same : index + (target + 1) = target + (index + 1)) :
    K.comp (chain.projection target (index + 1))
        (K.comp (chain.transport same) (chain.embedding index (target + 1))) =
      chain.reach index target := by
  change K.comp (K.comp (chain.projection target index) (chain.step (target + index)).project)
    (K.comp (chain.transport same) (K.comp (chain.step (index + target)).embed
      (chain.embedding index target))) = _
  rw [← K.comp_assoc (chain.transport same),
    chain.transport_embed' (Nat.add_comm index target) same, K.comp_assoc, K.comp_assoc,
    ← K.comp_assoc (chain.step (target + index)).project,
    (chain.step (target + index)).project_embed, K.identity_left]
  rfl

/-- `reach` is compatible with the chain's projections. -/
theorem project_reach (chain : K.Chain) (index target : Nat) :
    K.comp (chain.step target).project (chain.reach index (target + 1)) =
      chain.reach index target := by
  unfold reach
  rw [← K.comp_assoc, project_projection, K.comp_assoc, ← K.comp_assoc (chain.transport _),
    transport_trans]
  exact chain.reach_succ index target _

/-- `reach` is compatible with the chain's embeddings. -/
theorem reach_embed (chain : K.Chain) (index target : Nat) :
    K.comp (chain.reach (index + 1) target) (chain.step index).embed =
      chain.reach index target := by
  unfold reach
  rw [K.comp_assoc, K.comp_assoc, embedding_embed, ← K.comp_assoc (chain.transport _),
    transport_trans]
  exact chain.reach_succ index target _

/-- A transport of a compatible family's leg is the leg at the other name. -/
private theorem transport_legs (chain : K.Chain) {source : Obj}
    (legs : ∀ index, K.Hom source (chain.obj index)) {first second : Nat}
    (same : first = second) : K.comp (chain.transport same) (legs first) = legs second := by
  subst same
  exact K.identity_left _

/-- `reach` after a compatible family's leg lies below the target leg. -/
theorem reach_legs_le (chain : K.Chain) {source : Obj}
    (legs : ∀ index, K.Hom source (chain.obj index))
    (compatible : ∀ index, K.comp (chain.step index).project (legs (index + 1)) = legs index)
    (index target : Nat) : K.le (K.comp (chain.reach index target) (legs index)) (legs target) := by
  unfold reach
  rw [← Cocone.projection_legs legs compatible index target, K.comp_assoc, K.comp_assoc,
    ← K.comp_assoc (chain.embedding _ _)]
  refine K.le_trans (K.comp_mono (K.le_refl _) (K.comp_mono (K.le_refl _)
    (K.comp_mono (chain.embedding_projection_le index target) (K.le_refl _)))) ?_
  rw [K.identity_left, transport_legs chain legs, Cocone.projection_legs legs compatible]
  exact K.le_refl _

end Chain

end OrderCategory

namespace OrderCategory

variable {Obj : Type u}

/-! ### Shifted and image cocones -/

namespace Chain

variable {K : OrderCategory.{u, v} Obj}

/-- The chain without its first stage. -/
@[expose] def shift (chain : K.Chain) : K.Chain :=
  ⟨fun index => chain.obj (index + 1), fun index => chain.step (index + 1)⟩

end Chain

/-- The image of a chain under a locally monotone functor. -/
@[expose] def Chain.map {Obj' : Type x} {K : OrderCategory.{u, v} Obj}
    {L : OrderCategory.{x, y} Obj'} (F : OrderFunctor K L)
    (monotone : ∀ {source target : Obj} (left right : K.Hom source target),
      K.le left right → L.le (F.map left) (F.map right)) (chain : K.Chain) : L.Chain :=
  ⟨fun index => F.obj (chain.obj index), fun index => F.mapPair monotone (chain.step index)⟩

namespace Cocone

variable {K : OrderCategory.{u, v} Obj} {chain : K.Chain}

/-- A cocone restricted to the shifted chain. -/
@[expose] def shift (cocone : K.Cocone chain) : K.Cocone chain.shift where
  apex := cocone.apex
  leg := fun index => cocone.leg (index + 1)
  embed_compatible := fun index => cocone.embed_compatible (index + 1)
  project_compatible := fun index => cocone.project_compatible (index + 1)

theorem shift_isBilimit {cocone : K.Cocone chain} (bilimit : cocone.IsBilimit) :
    cocone.shift.IsBilimit := fun bound above =>
  bilimit bound (fun index => K.le_trans (cocone.approximation_le_succ index) (above index))

/-- The image of a cocone under a locally monotone functor. -/
@[expose] def map {Obj' : Type x} {L : OrderCategory.{x, y} Obj'} (F : OrderFunctor K L)
    (monotone : ∀ {source target : Obj} (left right : K.Hom source target),
      K.le left right → L.le (F.map left) (F.map right)) (cocone : K.Cocone chain) :
    L.Cocone (chain.map F monotone) where
  apex := F.obj cocone.apex
  leg := fun index => F.mapPair monotone (cocone.leg index)
  embed_compatible := fun index => by
    change L.comp (F.map _) (F.map _) = F.map _
    rw [← F.map_comp, cocone.embed_compatible]
  project_compatible := fun index => by
    change L.comp (F.map _) (F.map _) = F.map _
    rw [← F.map_comp, cocone.project_compatible]

/-- A locally continuous functor carries bilimits to bilimits. -/
theorem map_isBilimit {Obj' : Type x} {L : OrderCategory.{x, y} Obj'} (F : OrderFunctor K L)
    (continuous : F.LocallyContinuous) {cocone : K.Cocone chain} (bilimit : cocone.IsBilimit) :
    (cocone.map F (fun _ _ below => continuous.monotone below)).IsBilimit := by
  rw [isBilimit_iff_sup _ (approximation_chain _).1]
  have approximations : ∀ index,
      (cocone.map F (fun _ _ below => continuous.monotone below)).approximation index =
        F.map (cocone.approximation index) := fun index => (F.map_comp _ _).symm
  have sup := (continuous cocone.apex cocone.apex).preserves cocone.approximation
    (approximation_chain cocone).1
  rw [sup_approximation bilimit, F.map_identity] at sup
  refine Eq.trans ?_ sup.symm
  change (L.order (F.obj cocone.apex) (F.obj cocone.apex)).sup _ _ = _
  congr 1
  funext index
  exact approximations index

/-- A projection after an embedding depends only on the chain. -/
theorem project_embed_eq (first second : K.Cocone chain) (index other : Nat) :
    K.comp (first.leg index).project (first.leg other).embed =
      K.comp (second.leg index).project (second.leg other).embed := by
  rcases Nat.le_total index other with below | above
  · obtain ⟨distance, rfl⟩ := Nat.exists_eq_add_of_le below
    rw [project_embed_down, project_embed_down]
  · obtain ⟨distance, rfl⟩ := Nat.exists_eq_add_of_le above
    rw [project_embed_up, project_embed_up]

theorem bilimitIso_project {first second : K.Cocone chain} (firstBilimit : first.IsBilimit)
    (secondBilimit : second.IsBilimit) (index : Nat) :
    K.comp (second.leg index).project (bilimitIso firstBilimit secondBilimit).hom =
      (first.leg index).project :=
  eq_of_embed firstBilimit (fun other => by
    rw [K.comp_assoc, bilimitIso_embed, project_embed_eq second first])

end Cocone

end OrderCategory

/-! ### The bilimit of CPOs -/

namespace CPO

/-- The enriched category of CPOs and continuous maps. -/
@[expose, reducible] def category : OrderCategory.{u + 1, u} ((α : Type u) × CPO α) where
  Hom := fun source target => CPO.Hom source.2 target.2
  order := fun source target => source.2.function target.2
  identity := fun object => ⟨fun point => point, Continuous.identity object.2⟩
  comp := fun after before =>
    ⟨fun point => after.val (before.val point), after.property.comp before.property⟩
  identity_left := fun _ => rfl
  identity_right := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  comp_continuous_left := fun before =>
    ⟨fun below point => below (before.val point), fun _ _ => Subtype.ext rfl⟩
  comp_continuous_right := fun after =>
    ⟨fun below point => after.property.monotone (below point),
      fun _ _ => Subtype.ext (funext (fun _ => after.property.preserves _ _))⟩

namespace Bilimit

variable (chain : OrderCategory.Chain category.{u})

/-- Compatible sequences: each stage is the projection of the next. -/
abbrev Compatible (sequence : ∀ index, (chain.obj index).1) : Prop :=
  ∀ index, (chain.step index).project.val (sequence (index + 1)) = sequence index

/-- The compatible sequences of a chain. -/
abbrev Carrier : Type u := {sequence : ∀ index, (chain.obj index).1 // Compatible chain sequence}

/-- Compatible sequences ordered pointwise. They are closed under chain
suprema because the projections are continuous. -/
@[expose, reducible] def order : CPO (Carrier chain) :=
  (CPO.pi (fun index => (chain.obj index).2)).subtype (Compatible chain)
    (fun sequences increasing compatible index => by
      change (chain.step index).project.val ((chain.obj (index + 1)).2.sup
        (fun stage => sequences stage (index + 1)) _) =
        (chain.obj index).2.sup (fun stage => sequences stage index) _
      rw [(chain.step index).project.property.preserves]
      congr 1
      funext stage
      exact compatible stage index)

/-- The apex: compatible sequences. -/
abbrev apex : (α : Type u) × CPO α := ⟨Carrier chain, order chain⟩

/-- Reading one stage of a compatible sequence. -/
@[expose] def project (index : Nat) : category.Hom (apex chain) (chain.obj index) :=
  ⟨fun sequence => sequence.val index, ⟨fun below => below index, fun _ _ => rfl⟩⟩

/-- The compatible sequence that a point of one stage generates. -/
@[expose] def embed (index : Nat) : category.Hom (chain.obj index) (apex chain) :=
  ⟨fun point => ⟨fun target => (chain.reach index target).val point, fun target =>
      congrArg (fun morphism : category.Hom _ _ => morphism.val point)
        (chain.project_reach index target)⟩,
    ⟨fun below target => (chain.reach index target).property.monotone below,
      fun _ _ => Subtype.ext (funext (fun target =>
        (chain.reach index target).property.preserves _ _))⟩⟩

/-- The legs of the compatible-sequence cocone. -/
@[expose] def leg (index : Nat) :
    category.EmbeddingProjection (chain.obj index) (apex chain) where
  embed := embed chain index
  project := project chain index
  project_embed := Subtype.ext (funext (fun point =>
    congrArg (fun morphism : category.Hom _ _ => morphism.val point) (chain.reach_self index)))
  embed_project := fun sequence target => chain.reach_legs_le
    (fun stage => project chain stage)
    (fun stage => Subtype.ext (funext (fun sequence => by exact sequence.property stage)))
    index target sequence

/-- The compatible-sequence cocone. -/
@[expose] def cocone : category.Cocone chain where
  apex := apex chain
  leg := leg chain
  embed_compatible := fun index => Subtype.ext (funext (fun point => Subtype.ext (funext
    (fun target => congrArg (fun morphism : category.Hom _ _ => morphism.val point)
      (chain.reach_embed index target)))))
  project_compatible := fun index => Subtype.ext (funext (fun sequence =>
    sequence.property index))

/-- Compatible sequences form a bilimit. -/
theorem isBilimit : (cocone chain).IsBilimit := by
  intro bound above sequence target
  have same : (chain.reach target target).val (sequence.val target) = sequence.val target :=
    congrArg (fun morphism : category.Hom _ _ => morphism.val (sequence.val target))
      (chain.reach_self target)
  have below := above target sequence target
  change (chain.obj target).2.le ((chain.reach target target).val (sequence.val target)) _
    at below
  rw [same] at below
  exact below

/-- Points of the apex are determined by their stages. -/
theorem project_injective (left right : Carrier chain)
    (same : ∀ index, ((cocone chain).leg index).project.val left =
      ((cocone chain).leg index).project.val right) : left = right :=
  Subtype.ext (funext same)

/-- The apex is ordered stagewise. -/
theorem le_iff (left right : Carrier chain) :
    (cocone chain).apex.2.le left right ↔
      ∀ index, (chain.obj index).2.le (((cocone chain).leg index).project.val left)
        (((cocone chain).leg index).project.val right) := Iff.rfl

/-- Every compatible sequence is a point of the apex. -/
theorem exists_project (sequence : ∀ index, (chain.obj index).1)
    (compatible : Compatible chain sequence) :
    ∃ point : Carrier chain, ∀ index,
      ((cocone chain).leg index).project.val point = sequence index :=
  ⟨⟨sequence, compatible⟩, fun _ => rfl⟩

end Bilimit

end CPO

end

end Probability.Domain
