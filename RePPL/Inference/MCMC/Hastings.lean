module

public import RePPL.Inference.MCMC.Invariant.MetropolisHastings
public import RePPL.Inference.MCMC.Invariant.Reversible
public import RePPL.Inference.Weighted.Law
public meta import Trust.Claim

@[expose] public section

/-! The Hastings template: any step whose law is Metropolis–Hastings.

A step program leaves a target's law invariant when, at every environment an
encoding reaches, its law section is Probability's `SFinite.metropolisHastings`
for the proposal's law section and an acceptance that balances the flux of
the target's and the proposal's densities against one reference law. The
step is a premise with its reading, so the template fixes no program. It is
stated on the general meaning, at any context and any current type, and is
the composition of the requests' own steps: the accepted flux is symmetric
(`symmetric_of_densities`), so the step answers `metropolisHastingsAt`, which
is reversible (`AcceptReject.toReversible`) and so invariant
(`Reversible.toInvariant`).
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Hastings

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open RePPL.Inference.Exact.Requests
open MCMC.Invariant.Law (sectionLaw invariantAt)
open MCMC.Invariant.MetropolisHastings (metropolisHastingsAt pairWeight symmetric_of_densities)
open Density.Law (densityWith sectionWeight target_eq)

variable {context : Ctx} {current : Ty} {grade : Grade} {X : Core.Law.QSpace}

/-- The Hastings template. Density answers for the model and for the
proposal against one reference law, a step whose law section is
Metropolis–Hastings of the proposal's with an acceptance, and the acceptance's
balance of their flux density, answer invariance with the step. -/
@[macro_inline, trust_claim] def hastingsInvariant {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space current)}
    {targetDelivery : Core.Request.Interface
      (Hom (Space.product (space current) X) SFinite.weightSpace)}
    {proposalDelivery : Core.Request.Interface
      (Hom (Space.product (space current) (Space.product (space current) X)) SFinite.weightSpace)}
    {model : Code context grade current} {proposal step : Code (current :: context) .prob current}
    (targetDensity : Core.Law.LawAnswer
      (densityWith targetDelivery encode reference) model)
    {proposalReference : (Space.product (space current) X).Carrier → SFinite.Law (space current)}
    (sameReference : ∀ point, proposalReference point = reference point.2)
    (proposalDensity : Core.Law.LawAnswer
      (densityWith proposalDelivery (Weighted.Law.extendEncoding current encode)
        proposalReference) proposal)
    (stepSafe : Safe step Measure.Set.univ)
    (accept : X.Carrier → Hom (Space.product (space current) (space current)) SFinite.weightSpace)
    (reads : ∀ x, sectionLaw (Hom.comp (Laws.embed .prob (space current)) (meaning step stepSafe))
        (encode x) =
      SFinite.metropolisHastings (sectionLaw proposalDensity.target (encode x)) (accept x))
    (balanced : ∀ x first second,
      Real.ENNReal.mul
          (SFinite.fluxDensity (sectionWeight targetDensity.witness x)
            (pairWeight proposalDensity.witness x) (first, second))
          (accept x (first, second)) =
        Real.ENNReal.mul
          (SFinite.fluxDensity (sectionWeight targetDensity.witness x)
            (pairWeight proposalDensity.witness x) (second, first))
          (accept x (second, first))) :
    Core.Law.LawAnswer (invariantAt encode current)
      model where
  exhibit := step
  holds := (MCMC.Invariant.Reversible.toInvariant
    (MCMC.Invariant.AcceptReject.toReversible
      (show Core.Law.LawAnswer
          (metropolisHastingsAt encode current proposalDensity.target accept) model from
        { exhibit := step
          holds := ⟨targetDensity.target, _, targetDensity.denotation, fun x =>
            ⟨reads x,
              symmetric_of_densities (reference x) _ proposalDensity.target
                targetDensity.witness proposalDensity.witness encode x (accept x)
                (target_eq targetDensity x)
                (fun value => (target_eq proposalDensity (value, x)).trans
                  (congrArg _ (sameReference (value, x)))) (balanced x)⟩,
            stepSafe, rfl⟩ }))).holds

end RePPL.Inference.MCMC.Hastings
