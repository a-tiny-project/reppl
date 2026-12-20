module
public import RePPL.Inference.MCMC.Invariant.Law

public import RePPL.Inference.Weighted.Answer
public import RePPL.Ch.Meaning.Rewrite.Spine
meta import Trust.Claim

@[expose] public section

/-! Delivering an invariant answer as another program.

A template's body is written once, over its holes, and the program an
instance delivers may differ from it by rewrites: a bind moved, or a
product's factors exchanged. Two programs join when both rewrite to one
program (`LawJoins`, `RePPL.Ch.Meaning.Rewrite`), and then they have one
meaning wherever both are safe (`LawJoins.meaning_eq`). A law answer moves to
any safe program that joins its exhibit (`joinedInvariant`): its delivery
reads only the exhibit's meaning, so no first-order reading of the new
program is asked. `hmcAt` delivers `hmcCode` this way. A program whose law
section agrees with the answer's almost everywhere under the target is
delivered by `aeInvariant`, again at the law.
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Involutive.Simplify

open Probability.Measure
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting

variable {context : Ctx} {current : Ty}

/-- A law answer delivered as `exhibit`, a safe program whose law joins the
answer's exhibit. The delivery reads only the exhibit's meaning, and joining
programs have one meaning, so the target and the satisfaction are the
answer's own. It holds for every request delivered as probability code. -/
@[macro_inline, trust_claim] def joinedInvariant {grade : Grade}
    {target : Code context grade current}
    {satisfies : Core.Law.LawFamily (Ch.Meaning.Space.Types.environment context)
        (Ch.Meaning.Space.Types.space current) →
      Core.Law.LawFamily (Ch.Meaning.Space.Types.environment (current :: context))
        (Ch.Meaning.Space.Types.space current) → Prop}
    (answer : Core.Law.LawAnswer
      (Core.Request.request (Exact.Law.lawInterface (current :: context) current) satisfies)
      target)
    (exhibit : (context, current) ⊢ Prob current)
    (safe : Meaning.Safe exhibit Set.univ)
    (joins : Meaning.Rewrite.LawJoins (answer.exhibit : (context, current) ⊢ Prob current)
      exhibit) :
    Core.Law.LawAnswer
      (Core.Request.request (Exact.Law.lawInterface (current :: context) current) satisfies)
      target where
  exhibit := exhibit
  holds := by
    obtain ⟨law, witness, denotes, satisfied, answerSafe, realized⟩ := answer.holds
    exact ⟨law, witness, denotes, satisfied, safe,
      realized.trans (congrArg (Probability.QuasiBorel.Hom.comp _) (joins.meaning_eq answerSafe safe).symm)⟩

/-- Deliver a program whose law section agrees with the answer's almost
everywhere under the target itself. This transports invariance, not all-start
trajectories or a Church refinement, and it holds at any encoding: both
programs are read only by their laws. -/
@[macro_inline, trust_claim] def aeInvariant {X : Core.Law.QSpace.{0}}
    {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context)}
    {grade : Grade} {target : Code context grade current}
    (answer : Core.Law.LawAnswer (MCMC.Invariant.Law.invariantAt encode current) target)
    (exhibit : (context, current) ⊢ Prob current) (safe : Meaning.Safe exhibit Set.univ)
    (equal : ∀ (answerSafe : Meaning.Safe answer.exhibit Set.univ) (x : X.Carrier),
      (answer.target (encode x)).val.AEEq
        (Probability.QuasiBorel.SFinite.toKernel (MCMC.Invariant.Law.sectionLaw
          (Probability.QuasiBorel.Hom.comp
            (Ch.Meaning.Space.Monad.Laws.embed .prob (Ch.Meaning.Space.Types.space current))
            (Ch.Meaning.Safe.Meaning.meaning answer.exhibit answerSafe)) (encode x)))
        (Probability.QuasiBorel.SFinite.toKernel (MCMC.Invariant.Law.sectionLaw
          (Probability.QuasiBorel.Hom.comp
            (Ch.Meaning.Space.Monad.Laws.embed .prob (Ch.Meaning.Space.Types.space current))
            (Ch.Meaning.Safe.Meaning.meaning exhibit safe)) (encode x)))) :
    Core.Law.LawAnswer (MCMC.Invariant.Law.invariantAt encode current) target where
  exhibit := exhibit
  holds := by
    obtain ⟨answerSafe, realized⟩ := answer.realization
    refine ⟨answer.target, _, answer.denotation, fun x => ?_, ⟨safe, rfl⟩⟩
    have kept := answer.satisfaction x
    change Probability.QuasiBorel.SFinite.bind (answer.target (encode x))
      (MCMC.Invariant.Law.sectionLaw answer.witness (encode x)) = answer.target (encode x) at kept
    rw [realized] at kept
    refine Eq.trans ?_ kept
    apply Probability.QuasiBorel.SFinite.Law.ext
    rw [Probability.QuasiBorel.SFinite.bind_val, Probability.QuasiBorel.SFinite.bind_val]
    exact (Measure.bind_congr_ae _ (equal answerSafe x)).symm

end RePPL.Inference.MCMC.Involutive.Simplify
