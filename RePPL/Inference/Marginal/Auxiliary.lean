module

public import RePPL.Inference.MCMC.Auxiliary.Law
public import RePPL.Ch.Meaning.Square.Flip
public import RePPL.Inference.Marginal.Family

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Auxiliary

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning.Space.Types (space environment)
open MCMC.Invariant.Law (sectionLaw invariantAt)
open RePPL.Inference.Marginal (CellFamily observeBy)

variable {context : Ctx} {current aux : Ty} {X : Core.Law.QSpace.{0}}
  {encode : Hom X (environment context)} {grade : Grade}
  {target : Code context grade current}
  {observe : Code (current :: context) .prob aux}
  {restore : Code (aux :: context) .prob current}
  {prior : Core.Law.LawFamily (environment context) (space current)}
  {forward : Core.Law.LawFamily (environment (current :: context)) (space aux)}
  {backward : Core.Law.LawFamily (environment (aux :: context)) (space current)}

@[macro_inline] def familyAuxiliary {stat : Ty} (F : CellFamily stat current aux)
    (absorbs : F.Absorbs)
    (targetReads : Core.Answer.Sem (Core.Law.churchLawSubject context grade current) target prior)
    (observeReads : Core.Answer.Sem (Core.Law.churchLawSubject (current :: context) .prob aux)
      observe forward)
    (restoreReads : Core.Answer.Sem (Core.Law.churchLawSubject (aux :: context) .prob current)
      restore backward)
    (base : X.Carrier → SFinite.Law (space aux))
    (statistic : X.Carrier → (space stat).Carrier)
    (draws : ∀ x, prior (encode x) = F.drawLaw (statistic x))
    (observes : ∀ x, sectionLaw forward (encode x) = observeBy (base x) F.likelihoodJoint)
    (restores : ∀ x, sectionLaw backward (encode x) = F.posteriorAt (statistic x)) :
    Core.Law.LawAnswer (invariantAt encode current) target :=
  MCMC.Auxiliary.Law.flipAt targetReads observeReads restoreReads
    (fun x => SFinite.weight (F.evidenceAt (statistic x)) (base x))
    fun x => by
      rw [draws x, observes x, restores x]
      exact F.realizes absorbs (base x) (statistic x)

end RePPL.Inference.Marginal.Auxiliary
