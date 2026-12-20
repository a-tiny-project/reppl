module

public import RePPL.Inference.MCMC.Invariant.Reversible
public import Probability.QuasiBorel.SFinite.Hastings
meta import Trust.Claim

@[expose] public section

/-!
# Accept-reject kernels at the law

`acceptRejectAt` asks for probability code whose section, at each environment
an encoding reaches, is the accept-reject kernel of a proposal's section, an
acceptance and a rejected weight (`SFinite.acceptReject`), and whose accepted
flux under the target's law there is symmetric. Such a kernel is reversible
(`toReversible`), and so invariant (`Reversible.toInvariant`). This is the
Hastings argument on the general meaning, at any context and any current
type. A density against a reference measure is one way to show the flux
symmetric, and is not part of the request.
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.AcceptReject

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Invariant.Reversible (reversibleAt)

variable {context : Ctx} {current : Ty}

/-- Request an accept-reject kernel with a symmetric accepted flux at the
environments an encoding reaches. -/
noncomputable def acceptRejectAt {X : Core.Law.QSpace} (encode : Hom X (environment context))
    (current : Ty)
    (proposal : Core.Law.LawFamily (environment (current :: context)) (space current))
    (accept : X.Carrier → Hom (Space.product (space current) (space current)) SFinite.weightSpace)
    (rejected : X.Carrier → Hom (space current) SFinite.weightSpace) :
    Core.Request (Core.Law.LawFamily (environment context) (space current)) :=
  Core.Request.request (Exact.Law.lawInterface (current :: context) current)
    fun target kernel =>
      ∀ x,
        sectionLaw kernel (encode x) =
            SFinite.acceptReject (sectionLaw proposal (encode x)) (accept x) (rejected x) ∧
          SFinite.map (Space.swap (space current) (space current))
              (SFinite.weight (accept x)
                (SFinite.joint (target (encode x)) (sectionLaw proposal (encode x)))) =
            SFinite.weight (accept x)
              (SFinite.joint (target (encode x)) (sectionLaw proposal (encode x)))

/-- Symmetry of the accepted flux proves reversibility of an accept-reject
kernel. We keep the same transition program. -/
@[macro_inline, trust_claim] def toReversible {X : Core.Law.QSpace}
    {encode : Hom X (environment context)}
    {proposal : Core.Law.LawFamily (environment (current :: context)) (space current)}
    {accept : X.Carrier → Hom (Space.product (space current) (space current)) SFinite.weightSpace}
    {rejected : X.Carrier → Hom (space current) SFinite.weightSpace}
    {grade : Grade} {program : Code context grade current}
    (answer : Core.Law.LawAnswer
      (acceptRejectAt encode current proposal accept rejected) program) :
    Core.Law.LawAnswer
      (reversibleAt encode current) program where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, kernel, denotation, satisfied, realized⟩ := answer.holds
    refine ⟨target, kernel, denotation, fun x => ?_, realized⟩
    obtain ⟨reading, symmetric⟩ := satisfied x
    rw [reading]
    exact SFinite.acceptReject_reversible _ _ _ _ symmetric

end RePPL.Inference.MCMC.Invariant.AcceptReject
