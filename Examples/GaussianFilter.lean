module

public import RePPL.Marginal
public import RePPL.Derive
public import RePPL.Exact
public import RePPL.Weighted
public import RePPL.Choir.Deliver

@[expose] public section

set_option autoImplicit false

namespace Examples.GaussianFilter

open RePPL RePPL.Inference.Marginal.Frame
open RePPL.Distributions.GaussianVector.Update (ObservationTy)
open RePPL.Inference.Marginal.Distributions.GaussianVector

ch def model (rows : Rows) (steps : List (Rows × ObservationTy)) ⊢ Measure (List ℝ) := do
  let mut state ← nodesDraw rows
  for step in steps do
    let grown ← growDraw step.1 state
    state ← newestDraw step.1 grown
    score (rowLikelihood step.2 state)
  return state

request collapsed : Collapsed model := by
  apply Collapsed.mk
  fold_cell networkCell.toDrawFamily by
    extend_call growChain using growChain_flips
    extend_call newestChain using newestChain_flips
    absorb_call networkCell using networkCell_absorbs
  plain_exhibit

request evidence : Mass model := derive using collapsed.mass

request sampler : WeightedSampler model := derive using collapsed.weighted

#deliver massCode := evidence
#deliver draw := sampler

end Examples.GaussianFilter
