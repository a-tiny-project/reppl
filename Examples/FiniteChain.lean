module

public import Examples.Categorical
meta import Examples.Categorical

/-! We start with a draw from `Categorical.prior`. At each step we draw from
the same prior and give the transition twice the weight if the category
increased. To take another step we need only the last category, so we can sum
out the earlier ones. -/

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
