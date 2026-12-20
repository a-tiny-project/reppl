module

public import RePPL.Inference.SMC.Population.Law
public import RePPL.Inference.Weighted.Approximation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Law

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Core.Law

@[trust_claim] theorem via_weightedPopulationAt {M : Type} {context : Ctx} {X : QSpace}
    (encode : Hom X (environment context)) (result : Ty) (count : Nat) [NeZero count]
    (R : M → LawFamily X (space result) → Prop) (μ : M)
    (population : LawFamily (environment context)
      (space (.tensor [count] (.product result (.real .nonneg))))) :
    Core.Request.Sat
      (Core.Request.via (fun a ν => R a (Hom.comp ν encode)) (weightedPopulationAt encode result count))
      μ population ↔
    R μ (Hom.comp (Hom.comp (SFinite.extend (laneEmpirical count result)) population) encode) :=
  Weighted.via_readback encode R (weightedPopulationAt encode result count) μ population _
    (fun ν => sat_weightedPopulationAt_empirical encode result count ν population)

end RePPL.Inference.SMC.Population.Law
