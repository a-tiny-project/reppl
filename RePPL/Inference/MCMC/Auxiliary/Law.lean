module
public import RePPL.Inference.MCMC.Then

public import RePPL.Inference.MCMC.Invariant.Then
public import RePPL.Ch.Meaning.Square.Carries

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Auxiliary.Law

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Square Ch.Meaning.Square.Carries
open MCMC.Invariant.Law (sectionLaw invariantAt)
open MCMC.Invariant.Then (thenProgram_safe sectionLaw_thenProgram)
open MCMC.Then (thenProgram)

variable {context : Ctx} {current aux : Ty} {X : Core.Law.QSpace.{0}}
  {encode : Hom X (environment context)} {grade : Grade}
  {target : Code context grade current}
  {observe : Code (current :: context) .prob aux}
  {restore : Code (aux :: context) .prob current}
  {prior : Core.Law.LawFamily (environment context) (space current)}
  {forward : Core.Law.LawFamily (environment (current :: context)) (space aux)}
  {backward : Core.Law.LawFamily (environment (aux :: context)) (space current)}

@[macro_inline] def throughAt
    (targetReads : Core.Answer.Sem (Core.Law.churchLawSubject context grade current) target prior)
    (observeReads : Core.Answer.Sem (Core.Law.churchLawSubject (current :: context) .prob aux)
      observe forward)
    (restoreReads : Core.Answer.Sem (Core.Law.churchLawSubject (aux :: context) .prob current)
      restore backward)
    (root : X.Carrier → SFinite.Law (space aux))
    (enters : ∀ x, Carries (prior (encode x)) (sectionLaw forward (encode x)) (root x))
    (leaves : ∀ x, Carries (root x) (sectionLaw backward (encode x)) (prior (encode x))) :
    Core.Law.LawAnswer
      (invariantAt encode current) target where
  exhibit := thenProgram observe restore
  holds := by
    obtain ⟨observeSafe, rfl⟩ := observeReads
    obtain ⟨restoreSafe, rfl⟩ := restoreReads
    have safe := thenProgram_safe observeSafe restoreSafe
    refine ⟨prior, _, targetReads, fun x => ?_, ⟨safe, rfl⟩⟩
    rw [sectionLaw_thenProgram observeSafe restoreSafe safe]
    exact Carries.seq (enters x) (leaves x)

theorem section_probability {start finish : Ty} {code : Code (start :: context) .prob finish}
    {law : Core.Law.LawFamily (environment (start :: context)) (space finish)}
    (reads : Core.Answer.Sem (Core.Law.churchLawSubject (start :: context) .prob finish) code law)
    (input : (environment context).Carrier) (value : (space start).Carrier) :
    Measure.Measure.IsProbability (sectionLaw law input value).val := by
  obtain ⟨safe, rfl⟩ := reads
  exact SFinite.ofProbability_probability _

@[macro_inline] def flipAt
    (targetReads : Core.Answer.Sem (Core.Law.churchLawSubject context grade current) target prior)
    (observeReads : Core.Answer.Sem (Core.Law.churchLawSubject (current :: context) .prob aux)
      observe forward)
    (restoreReads : Core.Answer.Sem (Core.Law.churchLawSubject (aux :: context) .prob current)
      restore backward)
    (root : X.Carrier → SFinite.Law (space aux))
    (flips : ∀ x, Flips (prior (encode x)) (sectionLaw forward (encode x)) (root x)
      (sectionLaw backward (encode x))) :
    Core.Law.LawAnswer
      (invariantAt encode current) target :=
  throughAt targetReads observeReads restoreReads root
    (fun x => (flips x).forward (section_probability restoreReads (encode x)))
    (fun x => (flips x).backward (section_probability observeReads (encode x)))

end RePPL.Inference.MCMC.Auxiliary.Law
