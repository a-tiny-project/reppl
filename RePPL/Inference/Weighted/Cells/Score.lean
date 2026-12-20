module

import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.Exact.Law

@[expose] public section

/-! The exact rule at `score` for the integral of one: a score's mass is its
weight, at any encoding, so a body's mass can reach its scores through the bind
rules without a first-order interpretation of the parameters. -/

namespace RePPL.Inference.Weighted.Cells.Score

/-- A score of a pure weight answers the integral of one under it with the
weight itself, at any encoding (`scoreMassAt`). -/
@[macro_inline] def scoreMass {X : RePPL.Inference.Core.Law.QSpace} {Γ : RePPL.Ch.Syntax.Core.Ctx}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment Γ)}
    {weight : RePPL.Ch.Syntax.Core.Val Γ (.real .nonneg)}
    (pure : RePPL.Ch.Syntax.Core.Pure weight := by rfl) :
    RePPL.Inference.Exact.Law.Continuous.Law.IntegralAnswer encode
      (RePPL.Ch.Syntax.Core.Phrase.score weight) (fun _ => Probability.Real.ENNReal.one) :=
  RePPL.Inference.Exact.Law.Continuous.Law.scoreMassAt ⟨weight, pure⟩

attribute [decompose score integral] scoreMass

end RePPL.Inference.Weighted.Cells.Score
