import RePPL.Ch.Substitution
import RePPL.Ch.Surface
import RePPL.Ch.Semantics.Carrier
import Problib.Analysis.Categorical
import Trust.Claim

/-! # A categorical draw over a runtime list of weights

`pick` takes its weights as a runtime `List ℝ≥0` and returns a position in
that list, so its lane count is the list's length at run time rather than a
static extent, as it is for `Categorical.code`.

The code makes one pass that sums the weights and counts them (`summary`). It
then draws one uniform `u` and decides whether the total is positive
(`positive`). The weights it reads are its own at a positive total and one per
position at total zero, and the threshold is `u` times their total
(`threshold`). A last pass scans the positions in order (`scan`): it keeps the
first position whose cumulative weight exceeds the threshold, and the last
position when none does. `listFold` folds from the right, so the scan runs over
the list reversed (`reversed`). The code has no loop.

The law (`law`) is Problib's categorical law on the positions with those
weights: the normalized weights at a positive total, and uniform over the
positions at total zero. On the empty list the draw returns position zero, so
the law there is the Dirac law at zero.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Categorical.Runtime

open RePPL.Ch
open Problib Problib.Measure Problib.Real Problib.Analysis

/-- The weights, a runtime list. -/
abbrev Weights : Ty := .list .nnreal

/-- The first pass's result: the total weight and the number of weights. -/
abbrev Summary : Ty := .product .nnreal .nat

/-- The scan's state: the position tested next and the cumulative weight before
it, then the position kept so far. -/
abbrev ScanState : Ty := .product (.product .nat .nnreal) .nat

/-- The decoder's context: the uniform draw, the summary and the weights. -/
abbrev Drawn : Ctx := [.unitInterval, Summary, Weights]

/-- The context once the total's sign is bound. -/
abbrev Signed : Ctx := .bool :: Drawn

/-- The context once the threshold is bound. -/
abbrev Thresholded : Ctx := .real :: Signed

/-- The total weight and the number of weights, in one pass. -/
ch def summary (weights : Weights) ⊢ Summary :=
  foldr (fun (weight : ℝ≥0) => fun (tally : Summary) => (tally.1 + weight, tally.2 + 1))
    (0, 0) weights

/-- Whether the total weight is positive. -/
ch def positive (weights : Weights) (tally : Summary) (u : 𝕀) ⊢ 𝔹 :=
  0 < toReal tally.1

/-- The total of the weights the draw reads: each weight at a positive total,
and one per position at total zero. -/
ch def readTotal (weights : Weights) (tally : Summary) (u : 𝕀) (live : 𝔹) ⊢ ℝ≥0 :=
  foldr (fun (weight : ℝ≥0) => fun (sum : ℝ≥0) => sum + (if live then weight else 1)) 0 weights

/-- The threshold: the uniform draw times the total the draw reads. -/
ch def threshold (weights : Weights) (tally : Summary) (u : 𝕀) (live : 𝔹) ⊢ ℝ :=
  toReal u * toReal readTotal

/-- The reversal's step: the reversed tail `rest` with `weight` appended at its
end. -/
ch def appendLast (weights : Weights) (tally : Summary) (u : 𝕀) (live : 𝔹) (level : ℝ)
    (weight : ℝ≥0) (rest : Weights) ⊢ Weights :=
  foldr (fun (item : ℝ≥0) => fun (tail : Weights) => item :: tail) [weight] rest

/-- The weights in reverse order: each weight appended behind the reversal of
the weights after it. -/
ch def reversed (weights : Weights) (tally : Summary) (u : 𝕀) (live : 𝔹) (level : ℝ) ⊢ Weights :=
  foldr (fun (weight : ℝ≥0) => fun (rest : Weights) => appendLast) [] weights

/-- The scan's test of one position. It adds the weight read to the cumulative
weight and steps the position. It keeps the tested position when the threshold
lies at or above the cumulative weight before it and below the cumulative
weight after it, and otherwise keeps the position kept so far. -/
ch def scanStep (weights : Weights) (tally : Summary) (u : 𝕀) (live : 𝔹) (level : ℝ)
    (weight : ℝ≥0) (state : ScanState) ⊢ ScanState :=
  ((state.1.1 + 1, state.1.2 + (if live then weight else 1)),
    if level < toReal state.1.2 then state.2
    else if level < toReal (state.1.2 + (if live then weight else 1)) then state.1.1
    else state.2)

/-- The scan's first state: position zero, no cumulative weight, and the last
position kept, which is zero on the empty list. -/
ch def scanStart (weights : Weights) (tally : Summary) (u : 𝕀) (live : 𝔹) (level : ℝ) ⊢
    ScanState :=
  ((0, 0), tally.2 - 1)

/-- The position the scan keeps. -/
ch def scan (weights : Weights) (tally : Summary) (u : 𝕀) (live : 𝔹) (level : ℝ) ⊢ ℕ :=
  (foldr (fun (weight : ℝ≥0) => fun (state : ScanState) => scanStep) scanStart reversed).2

/-- The position read from the uniform draw `u`, the newest variable. -/
ch def decoder (weights : Weights) (tally : Summary) (u : 𝕀) ⊢ ℕ :=
  let live := positive
  let level := threshold
  scan

/-- A position of the weights, drawn by one uniform draw. -/
@[trust_claim] ch def pick (weights : Weights) ⊢ Prob ℕ := do
  let tally := summary
  let u ← uniform
  return decoder

/-! ### The law -/

/-- The total of a list of weights. -/
noncomputable def total (weights : List NNReal) : NNReal :=
  NNReal.additiveLaws.listSum weights

/-- The weight the draw reads at a position: the weight there at a positive
total, and one at total zero. -/
@[trust_claim] noncomputable def readAt (weights : List NNReal) (position : Nat) : NNReal := by
  classical
  exact if total weights = NNReal.zero then NNReal.one else weights.getD position NNReal.zero

/-- The law of the draw: Problib's categorical law on the positions with the
weights the draw reads, and the Dirac law at zero on the empty list. -/
@[trust_claim] noncomputable def law (weights : List NNReal) : Measure (Space.discrete Nat) := by
  classical
  exact if weights = [] then Measure.dirac _ 0
    else categorical (List.range weights.length) (readAt weights)

end RePPL.Distributions.Categorical.Runtime
