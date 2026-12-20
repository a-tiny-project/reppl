module

public import Examples.Categorical
meta import Examples.Categorical

/-! A scored three-state chain. At each step a new category is drawn from the same
prior, then weighted using both the previous and the new state. The retained state is
the new category, so all earlier latent states can be eliminated.
`Tests/Examples/FiniteChain/Laws.lean` proves the law of the chain at every length. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.FiniteChain

open RePPL.Ch

/-- One step: a fresh category, weighted by whether it rose. -/
ch def transition (previous : ℝ) ⊢ Measure ℝ := do
  let next ← Categorical.prior
  score (if previous < next then 2 else 1)
  return next

/-- The first state, from the prior. -/
ch def initial : Measure ℝ := lift Categorical.prior

end Examples.FiniteChain
