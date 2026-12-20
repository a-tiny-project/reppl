module

import RePPL.Inference.Derive
public import RePPL.Ch.Surface
meta import RePPL.Inference.Derive

/-! How does scoring change the distribution of a categorical variable? The
prior probabilities of `0`, `1` and `2` are `1/4`, `1/4` and `1/2`. Scoring by
`1`, `2` and `3` gives weights proportional to `1`, `2` and `6`. After
normalization the probability of category `2` is `2/3`. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Categorical

open RePPL.Ch

/-- Three categories from one uniform draw. -/
ch def prior : Prob ℝ := do
  let draw ← uniform
  return if draw < 1/4 then 0 else if draw < 1/2 then 1 else 2

/-- How well each category explains the observation. -/
ch def likelihood (category : ℝ) : ℝ≥0 :=
  if category < 1 then 1
  else if category < 2 then 2
  else 3

/-- The prior, scored. -/
ch def model : Measure ℝ := do
  let category ← prior
  score (likelihood category)
  return category

/-- The categories' law given the observation. -/
ch def posterior : Prob ℝ := promote (normalizeOk model)

end Examples.Categorical
