module

public import RePPL.Ch.Meaning.Safe.Normalize
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Normalize

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx}

/-- Normalizing the lift of an everywhere safe probability program is safe
and has the original program's meaning. -/
@[trust_claim] theorem promote_normalizeOk_lift_defined {result : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .prob result)
    (bodySafe : Safe body Measure.Set.univ) :
    ∃ safe : Safe
        (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk (Syntax.Core.Code.lift body)))
        Measure.Set.univ,
      Meaning.meaning
          (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk (Syntax.Core.Code.lift body)))
          safe = Meaning.meaning body bodySafe := by
  have safe := Safe.promote (Safe.normalizeOk (Safe.lift bodySafe)) fun input => by
    rw [normalizeOk_lift body _ bodySafe]
    exact SFinite.ofProbability_probability _
  exact ⟨safe, promote_normalizeOk_lift body safe bodySafe⟩

/-- A defined promoted normalizer remains defined after a nonzero score that
its body ignores, and the two probability meanings agree. The weight is a
finite nonnegative real at every environment. Safety of the promoted
normalizer supplies safety and finite nonzero mass of its body. -/
@[trust_claim] theorem promote_normalizeOk_score_defined {result : Syntax.Type.Ty}
    (weight : Syntax.Core.Phrase context (.val (.real .nonneg)))
    (body : Syntax.Core.Code context .sfin result)
    (promoted : Safe (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk body))
      Measure.Set.univ)
    (weightSafe : Safe weight Measure.Set.univ)
    (nonzero : ∀ input, Meaning.meaning weight weightSafe input ≠ Real.NNReal.zero) :
    ∃ safe : Safe
        (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk
          (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit))))
        Measure.Set.univ,
      Meaning.meaning
          (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk
            (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit))))
          safe =
        Meaning.meaning (Syntax.Core.Code.promote (Syntax.Core.Code.normalizeOk body)) promoted := by
  have bodySafe : Safe body Measure.Set.univ :=
    Safe.normalizeTotal_body (Safe.bind_source (Safe.promote_body promoted))
  have scaledSafe : Safe
      (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score weight) (body.weaken .unit))
      Measure.Set.univ :=
    Safe.bind (source := Syntax.Core.Phrase.score weight) (Safe.score weightSafe)
      (Safe.rename body _ bodySafe)
  have safe := Safe.promote_normalizeOk scaledSafe fun input => by
    rw [score_weaken_val weight body scaledSafe weightSafe bodySafe input]
    exact (Safe.promote_normalizeOk_ready promoted bodySafe input).smul
      (show Real.ENNReal.Finite (Real.ENNReal.finite (Meaning.meaning weight weightSafe input))
        from trivial)
      (fun vanished => nonzero input (Real.ENNReal.finite_injective vanished))
  exact ⟨safe, promote_normalizeOk_score weight body safe promoted weightSafe bodySafe nonzero⟩

end RePPL.Ch.Meaning.Safe.Normalize
