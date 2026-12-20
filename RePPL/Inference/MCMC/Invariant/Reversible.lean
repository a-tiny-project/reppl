module

public import RePPL.Inference.MCMC.Invariant.Law
public import Probability.QuasiBorel.SFinite.Reversible
meta import Trust.Claim

@[expose] public section

/-!
# Reversibility at the law

`reversibleAt` asks for probability code over one more variable whose section
at each environment an encoding reaches is reversible for the target's law
there: the joint law of a state and its successor is symmetric
(`SFinite.Reversible`). A reversible kernel is invariant, with the same code
(`toInvariant`). This is detailed balance on the general meaning, at any
context and any current type: the joint law is a law on the quasi-Borel
product, so no reference measure, density or first-order carrier enters.
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.Reversible

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw invariantAt)

variable {context : Ctx} {current : Ty}

/-- Request a reversible kernel at the environments an encoding reaches. -/
noncomputable def reversibleAt {X : Core.Law.QSpace} (encode : Hom X (environment context))
    (current : Ty) : Core.Request (Core.Law.LawFamily (environment context) (space current)) :=
  Core.Request.request (Exact.Law.lawInterface (current :: context) current)
    fun target kernel =>
      ∀ x, SFinite.Reversible (target (encode x)) (sectionLaw kernel (encode x))

/-- Probability code's law has mass one at every environment. -/
@[trust_claim] theorem law_isProbability {context : Ctx} {result : Ty}
    (code : Code context .prob result) (safe : Safe code Measure.Set.univ)
    (point : (environment context).Carrier) :
    Measure.Measure.IsProbability
      (Hom.comp (Laws.embed .prob (space result)) (meaning code safe) point).val :=
  SFinite.ofProbability_probability _

/-- Detailed balance implies invariance. The proof of reversibility lets us
use the same program for an invariant transition. -/
@[macro_inline, trust_claim] def toInvariant {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade} {program : Code context grade current}
    (answer : Core.Law.LawAnswer
      (reversibleAt encode current) program) :
    Core.Law.LawAnswer
      (invariantAt encode current) program where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, kernel, denotation, reversible, stepSafe, law⟩ := answer.holds
    subst law
    exact ⟨target, _, denotation,
      fun x => SFinite.Reversible.invariant (reversible x) fun point =>
        law_isProbability answer.exhibit stepSafe _,
      stepSafe, rfl⟩

end RePPL.Inference.MCMC.Invariant.Reversible
