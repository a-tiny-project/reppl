module

public import RePPL.Inference.MCMC.Invariant.Scale
public import RePPL.Inference.Weighted.Answer
public import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

set_option autoImplicit false

/-! Scaling an invariant target. A program whose law is a positive multiple of
the target's at every environment has the target's invariant samplers
(`invariantProportional`), and a scored target in particular
(`invariantScored`). Both hold at any encoding: they read the target only by
its law. -/

namespace RePPL.Inference.MCMC.Scale

open Probability Probability.QuasiBorel Probability.Measure
open RePPL
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax Ch.Carrier.Space Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open RePPL.Inference.MCMC.Invariant.Law (invariantAt)
open RePPL.Inference.MCMC.Invariant.Scale (proportionalAt scoredAt)

variable {context : Ctx} {current : Ty} {X : Inference.Core.Law.QSpace.{0}}
  {encode : Hom X (environment context)}

@[macro_inline] def invariantProportional {grade scaledGrade : Grade}
    {target : Code context grade current} {scaled : Code context scaledGrade current}
    (scaledSafe : Safe target Measure.Set.univ → Safe scaled Measure.Set.univ)
    (proportional : ∀ (targetSafe : Safe target Measure.Set.univ)
      (safe : Safe scaled Measure.Set.univ) (input : (Space.Types.environment context).Carrier),
      ∃ weight : Real.ENNReal,
        Laws.embed scaledGrade (space current) (meaning scaled safe input) =
          SFinite.scale (space current)
            (weight, Laws.embed grade (space current) (meaning target targetSafe input)))
    (next : Inference.Core.Law.LawAnswer (invariantAt encode current) target) :
    Inference.Core.Law.LawAnswer (invariantAt encode current) scaled :=
  proportionalAt scaledSafe proportional next

@[macro_inline] def invariantScored {grade : Grade} {weight : Val context (.real .nonneg)}
    {target : Code context grade current}
    (next : Inference.Core.Law.LawAnswer (invariantAt encode current) target)
    (weightSafe : Safe weight Measure.Set.univ := by safe) :
    Inference.Core.Law.LawAnswer (invariantAt encode current)
      (Phrase.bind (Phrase.score weight) (target.weaken .unit)) :=
  scoredAt weightSafe next

end RePPL.Inference.MCMC.Scale
