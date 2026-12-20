module

public import RePPL
meta import RePPL

/-! The one import: `import RePPL` loads the whole library, and this example imports
nothing else. A coin and a noisy alarm draw from the Prelude's `bernoulli`. `derive`
answers the coin's sampler request and `apply_rule` the alarm's weighted sampler, each
from the library's full rule set, and `#deliver` writes each answer as a program. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.OneImport

open RePPL

/-- A coin of bias `weight`, shown by its face. -/
ch def coin (weight : 𝕀) ⊢ Prob String := do
  let heads ← bernoulli weight
  return (if heads then "h" else "t")

request coinSampler : ExactSampler coin := derive

#deliver coinProgram : [𝕀] ⊢ Prob String := coinSampler.exhibit

/-- How rare a fault is. -/
ch def prior : 𝕀 := 1/100

/-- How likely the alarm is to ring, given the fault. -/
ch def ringing (fault : 𝔹) ⊢ ℝ≥0 := if fault then 19/20 else 1/20

/-- A fault drawn from its prior, scored by an alarm that rang. -/
ch def alarm : Measure 𝔹 := do
  let fault ← bernoulli prior
  score (ringing fault)
  return fault

/-- The fault's exact table, drawn from with the alarm's mass as the weight. -/
@[trust_claim] noncomputable def inference : WeightedSampler alarm := by
  apply_rule enumeratedBooleanBlock

#deliver alarmProgram : ⊢ Prob (𝔹 × ℝ≥0) := inference.exhibit

end Examples.OneImport
