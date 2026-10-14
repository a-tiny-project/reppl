import RePPL.Ag.Derive
import RePPL.Ch.Surface
import Trust.Claim

/-! One three-category model, with every request reusing certified source tables.
Categories are exact real literals 0, 1, and 2. Density code accepts any scalar
input and returns the selected zero version outside the reference support.
-/

set_option autoImplicit false

namespace RePPL.Examples.Categorical

open Ch Ag Problib.Probability

def quarter : IntervalLiteral := ⟨⟨1 / 4, by decide +kernel⟩, by decide +kernel⟩
def half : IntervalLiteral := ⟨⟨1 / 2, by decide +kernel⟩, by decide +kernel⟩

ch def prior : Prob ℝ := do
  let draw ← uniform
  return if draw < quarter then 0 else if draw < half then 1 else 2

def one : NNRat := 1
def two : NNRat := ⟨2, by decide +kernel⟩
def three : NNRat := ⟨3, by decide +kernel⟩

ch def likelihood (category : ℝ) : ℝ≥0 :=
  if category < 1 then one else if category < 2 then two else three

ch def model : Measure ℝ := do
  let category ← prior
  score (likelihood category)
  return category

ch def posterior : Prob ℝ := normalize model

@[trust_claim] def priorTable : FiniteTable prior := by derive
@[trust_claim] def table : FiniteTable model := by derive
@[trust_claim] def posteriorTable : FiniteTable posterior := by derive

/-- Counting measure names the same three categories, independent of their weights. -/
def counting : Finite.Table Finite.Term :=
  ⟨[(.rat 0, Finite.NNTerm.one), (.rat 1, Finite.NNTerm.one), (.rat 2, Finite.NNTerm.one)]⟩

@[trust_claim] def mass : MassAnswer model := by derive

/-- The weight of each category, the integrand of the posterior expectation. -/
@[trust_claim] def categoryWeight (category : Rat) : NNRat :=
  if category = 0 then 0 else if category = 1 then 1 else two

@[trust_claim] def expectation : IntegralAnswer posterior (.ofRational categoryWeight) := by derive

@[trust_claim] def density : DensityAnswer posterior counting := by derive

@[trust_claim] def ratio : FiniteDensityRatio posterior prior := by derive

@[trust_claim] def sampler : SamplerAnswer model := by derive

end RePPL.Examples.Categorical
