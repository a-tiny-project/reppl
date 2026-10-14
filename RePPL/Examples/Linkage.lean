import RePPL.Ag.Templates.FiniteBlock
import RePPL.Ag.Templates.Prefixes
import RePPL.Ag.Derive
import RePPL.Choir.Fragment
import Trust.Claim

/-! Record linkage: the overview example of the RePPL paper.

Two hospital records read "Smith" and "Smyth". The model asks whether they
belong to one patient or to two. The compiler program asks for a weighted
sampler of the model and answers it with two templates: `weightedBind` draws
`same` and asks for a weighted sampler of the rest of the model, `K`, at every
value of `same`, and `exactBlock` answers that by asking for `K`'s mass and for
exact draws from it, which `derive` computes from the evaluator's tables.

The file states the program `inference` delivers as `delivered`. The checks of
the example's numbers, its mass 7/32, posterior 3/7 and what the delivered
weights estimate, live in `Tests/Linkage.lean`, which `lake build RePPLTests`
builds. -/

set_option autoImplicit false

namespace RePPL.Examples.Linkage

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag RePPL.Ag.Templates
open Problib.Probability
open scoped Rat

def half : IntervalLiteral := ⟨⟨1 /. 2, by decide +kernel⟩, by decide +kernel⟩
def keep : NNRat := ⟨3 /. 4, by decide +kernel⟩
def slip : NNRat := ⟨1 /. 4, by decide +kernel⟩

/-- A coin that lands `true` with probability `p`. -/
ch def flip (p : 𝕀) ⊢ Prob 𝔹 := do
  let u ← uniform
  return u < p

/-- A patient's name, "Smith" or "Smyth" with probability 1/2 each. -/
ch def name : Prob String := do
  let u ← uniform
  return (if u < half then "Smith" else "Smyth")

/-- A record copies its patient's name with probability 3/4. -/
ch def typo (seen : String) (meant : String) ⊢ ℝ≥0 :=
  if seen == meant then keep else slip

/-- One patient or two, and both names, given the two records. -/
ch def linkage :
    Measure (𝔹 × String × String) := do
  let same ← flip half
  let n₁ ← name
  let fresh ← name
  let n₂ := if same then n₁ else fresh
  score (typo "Smith" n₁)
  score (typo "Smyth" n₂)
  return (same, n₁, n₂)

/-- The compiler program. Its answer names the measurable spaces its request is
stated over, which have no code, so it is `noncomputable`. The program it
delivers, `delivered` below, is ordinary λCh code. -/
@[trust_claim] noncomputable def inference :
    WeightedSampler linkage := by
  cut_with weightedBind (next := exactBlock)

/-! ### The delivered program -/

/-- `K`, the rest of the model once `same` is drawn. -/
ch def block (same : 𝔹) ⊢ Measure (𝔹 × String × String) := do
  let n₁ ← name
  let fresh ← name
  let n₂ := if same then n₁ else fresh
  score (typo "Smith" n₁)
  score (typo "Smyth" n₂)
  return (same, n₁, n₂)

/-- The program `inference` delivers. It draws `same` from its prior at weight
1, binds `K`'s mass at `same`, draws the names from `K`'s normalized table at
`same`, and returns the draw with that mass as its weight. -/
def delivered : ⊢ Prob ((𝔹 × String × String) × ℝ≥0) :=
  Weighted.weightedBind (Continuous.weightedProgram (ch% flip half) (.nnrat 1))
    (finiteBlockCode block (FiniteContext.checked _ (by decide +kernel))
      (FiniteContext.checked _ (by decide +kernel)))

end RePPL.Examples.Linkage
