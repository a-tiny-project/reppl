module

public import RePPL
meta import RePPL

/-! The number of observations can change between calls to the same program.
Here we pass a list of Booleans and multiply a factor of `hit` for each `true`
and `miss` for each `false`. The empty list has likelihood one. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Observations

open scoped RePPL

open RePPL.Ch

/-- Multiply the likelihoods of a runtime list of Boolean observations. -/
ch def likelihood (observations : List 𝔹) (hit : ℝ≥0) (miss : ℝ≥0) : ℝ≥0 :=
  ∏ observed ∈ observations, if observed then hit else miss

/-- One fixed program accepts observation lists of every finite length. -/
ch def model (observations : List 𝔹) (hit : ℝ≥0) (miss : ℝ≥0) ⊢ Measure Unit := do
  score (likelihood observations hit miss)
  return ()

end Examples.Observations
