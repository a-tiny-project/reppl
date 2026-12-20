module

public import Probability.Domain.Bilimit
public import Probability.QuasiBorel.Domain.Refinement

/-!
# Bilimits of predomains

In the order-enriched category of predomains over a source and continuous
maps, `totalCategory`, every chain of embedding–projection pairs has a
bilimit. Its apex is the refinement of the product `Predomain.pi` to the
compatible sequences, those whose every stage is the projection of the next.
They are closed under chain suprema because the projections are continuous.
Order, suprema and random elements are stagewise. The leg at a stage reads that
stage, and its embedding sends a point to the sequence it generates along the
chain. No pointedness is needed.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain

universe u v

variable {Ω : Type u}

namespace Bilimit

variable {source : Source Ω} (chain : (totalCategory.{u, v} source).Chain)

/-- Compatible sequences: each stage is the projection of the next. -/
abbrev Compatible (sequence : ∀ index, (chain.obj index).space.Carrier) : Prop :=
  ∀ index, (chain.step index).project (sequence (index + 1)) = sequence index

/-- Compatible sequences are closed under chain suprema, because the
projections are continuous. -/
@[expose] def compatible : Refinement (Predomain.pi chain.obj) where
  holds := Compatible chain
  closed := fun sequences increasing holds index => by
    change (chain.step index).project ((chain.obj (index + 1)).order.sup
      (fun stage => sequences stage (index + 1)) _) =
      (chain.obj index).order.sup (fun stage => sequences stage index) _
    rw [(chain.step index).project.property.preserves]
    congr 1
    funext stage
    exact holds stage index

/-- The apex: compatible sequences. -/
abbrev apex : Predomain.{u, v} source := Refine (Predomain.pi chain.obj) (compatible chain)

/-- Reading one stage of a compatible sequence. -/
@[expose] def project (index : Nat) : (totalCategory source).Hom (apex chain) (chain.obj index) :=
  Hom.comp (Predomain.project chain.obj index) (forget _ (compatible chain))

/-- The compatible sequence that a point of one stage generates. -/
@[expose] def embed (index : Nat) : (totalCategory source).Hom (chain.obj index) (apex chain) :=
  refine (tuple (fun target => chain.reach index target)) (fun point target =>
    congrArg (fun morphism : (totalCategory source).Hom _ _ => morphism point)
      (chain.project_reach index target))

/-- The legs of the compatible-sequence cocone. -/
@[expose] def leg (index : Nat) :
    (totalCategory source).EmbeddingProjection (chain.obj index) (apex chain) where
  embed := embed chain index
  project := project chain index
  project_embed := Hom.ext (fun point =>
    congrArg (fun morphism : (totalCategory source).Hom _ _ => morphism point)
      (chain.reach_self index))
  embed_project := fun sequence target => chain.reach_legs_le
    (fun stage => project chain stage)
    (fun stage => Hom.ext (fun sequence => sequence.property stage))
    index target sequence

/-- The compatible-sequence cocone. -/
@[expose] def cocone : (totalCategory source).Cocone chain where
  apex := apex chain
  leg := leg chain
  embed_compatible := fun index => Hom.ext (fun point => Subtype.ext (funext (fun target =>
    congrArg (fun morphism : (totalCategory source).Hom _ _ => morphism point)
      (chain.reach_embed index target))))
  project_compatible := fun index => Hom.ext (fun sequence => sequence.property index)

/-- Compatible sequences form a bilimit. -/
theorem isBilimit : (cocone chain).IsBilimit := by
  intro bound above sequence target
  have same : chain.reach target target (sequence.val target) = sequence.val target :=
    congrArg (fun morphism : (totalCategory source).Hom _ _ => morphism (sequence.val target))
      (chain.reach_self target)
  have below := above target sequence target
  change (chain.obj target).order.le (chain.reach target target (sequence.val target)) _
    at below
  rw [same] at below
  exact below

/-- Points of the apex are determined by their stages. -/
theorem project_injective (left right : (apex chain).space.Carrier)
    (same : ∀ index, ((cocone chain).leg index).project left =
      ((cocone chain).leg index).project right) : left = right :=
  Subtype.ext (funext same)

/-- The apex is ordered stagewise. -/
theorem le_iff (left right : (apex chain).space.Carrier) :
    (cocone chain).apex.order.le left right ↔
      ∀ index, (chain.obj index).order.le (((cocone chain).leg index).project left)
        (((cocone chain).leg index).project right) := Iff.rfl

/-- The random elements of the apex are the families that are random at every
stage. -/
theorem random_iff (random : Ω → (apex chain).space.Carrier) :
    (cocone chain).apex.space.Random random ↔
      ∀ index, (chain.obj index).space.Random
        (fun seed => ((cocone chain).leg index).project (random seed)) := Iff.rfl

/-- Every compatible sequence is a point of the apex. -/
theorem exists_project (sequence : ∀ index, (chain.obj index).space.Carrier)
    (compatible : Compatible chain sequence) :
    ∃ point : (apex chain).space.Carrier, ∀ index,
      ((cocone chain).leg index).project point = sequence index :=
  ⟨⟨sequence, compatible⟩, fun _ => rfl⟩

end Bilimit

end

end Probability.QuasiBorel.Domain.Predomain
