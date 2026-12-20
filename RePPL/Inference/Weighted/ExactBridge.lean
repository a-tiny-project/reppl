module

public import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Core.Algebra
meta import Trust.Claim
public import RePPL.Inference.Weighted.Request

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Sampler.Law

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- A law family's draws, each beside weight one. -/
noncomputable def unitLane (context : Ctx) (result : Ty)
    (sampler : Core.Law.LawFamily (environment context) (space result)) :
    Core.Law.LawFamily (environment context) (space (.product result (.real .nonneg))) :=
  Hom.comp (SFinite.map (Weighted.ComposeQBS.unitPair result)) sampler

/-- Draws at weight one reweight to the law they were drawn from. -/
@[trust_claim] theorem unitLane_weighted {context : Ctx} {result : Ty}
    (sampler : Core.Law.LawFamily (environment context) (space result))
    (input : (environment context).Carrier) :
    SFinite.bind (unitLane context result sampler input) (SFinite.weightedLane (space result)) =
      sampler input := by
  change SFinite.bind (SFinite.map (Weighted.ComposeQBS.unitPair result) (sampler input))
    (SFinite.weightedLane (space result)) = sampler input
  rw [SFinite.bind_map, Weighted.ComposeQBS.unitPair_weighted, SFinite.bind_unit]

/-- The exact sampling request is the weighted sampling request asked of the
sampler's draws at weight one. -/
@[trust_claim] theorem sat_exactSamplerAt_iff_unit {context : Ctx} {X : Core.Law.QSpace}
    (encode : Hom X (environment context)) (result : Ty)
    (target sampler : Core.Law.LawFamily (environment context) (space result)) :
    Core.Request.Sat (exactSamplerAt encode result) target sampler ↔
      Core.Request.Sat
        (Core.Guarantee.qualify (Exact.Law.weightedSamplerAt encode result)
          (Exact.Law.lawInterface context result) (Core.Guarantee.graph (unitLane context result)))
        target sampler :=
  (forall_congr' fun x => by
    change _ ↔ SFinite.bind (unitLane context result sampler (encode x))
      (SFinite.weightedLane (space result)) = target (encode x)
    rw [unitLane_weighted]).trans
    (Core.Algebra.sat_qualify_graph (Exact.Law.weightedSamplerAt encode result)
      (Exact.Law.lawInterface context result) (unitLane context result) target sampler).symm

/-- An exact sampler of a probability program is, at unit weight, a weighted
sampler of it, at every encoding. The exhibit pairs each draw with weight one
(`Weighted.Law.unitAt`). -/
@[macro_inline, trust_claim] def weightedAt {context : Ctx} {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {result : Ty} {program : Code context .prob result}
    (sampler : Core.Law.LawAnswer
      (exactSamplerAt encode result) program) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode result) program where
  exhibit := Exact.Tools.weightedProgram sampler.exhibit (ch% 1)
  holds := by
    obtain ⟨_, _, ⟨sourceSafe, rfl⟩, satisfied, ⟨samplerSafe, rfl⟩⟩ := sampler.holds
    exact (Weighted.Law.unitAt sourceSafe samplerSafe fun x =>
      Laws.embed_injective .prob (space result) (satisfied x)).holds

end RePPL.Inference.Exact.Sampler.Law
