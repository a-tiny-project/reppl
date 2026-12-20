module

public import Examples.Studies.RecursiveMemo.NormalRows
public import RePPL.Inference.Marginal.Frame.Select
public import RePPL.Inference.Marginal.Frame.State
public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Inference.Marginal
public import RePPL.Inference.Marginal.Mass
public import RePPL.Inference.Derive.Command
public import RePPL.Inference.Marginal.Distributions.GaussianVector
public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.Weighted.Cells.Bind
public import RePPL.Inference.Weighted.Combinators
meta import RePPL.Inference.Derive.Command

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.NormalCollapse

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.CallFacts
open RePPL.Inference.Marginal.Frame.Leaves RePPL.Inference.Marginal.Frame.Loop
open RePPL.Inference.Marginal.Frame.State
open RePPL.Inference.Exact.Requests RePPL.Inference.Weighted.Request
open RePPL.Inference.Marginal.Distributions.GaussianVector
open RePPL.Distributions.GaussianVector.Update (ObservationTy)

@[safe_rule] theorem rowsFn_safe {context : Ctx} :
    Safe (NormalRows.rowsFn (c := context) (α := .unit)) Probability.Measure.Set.univ :=
  Safe.of_pure rfl _

ch def model (parameters : ℝ × ℝ>0) (shape : List Unit)
    (observations : List ObservationTy) ⊢ Measure (List ℝ) := do
  let nodes ← nodesDraw (NormalRows.rowsFn parameters shape)
  for seen in observations do
    score (rowLikelihood seen nodes)
  return nodes

request collapsed : Collapsed model := by
  apply Collapsed.mk
  defer_call networkCell.toDrawFamily
  fold_state by
    absorb_call networkCell using networkCell_absorbs
  readback

theorem one_cell : collapsed.after.latents = [.list (.real .all)] := rfl

theorem cell_family : (collapsed.after.cells.get .head).family = networkCell.toDrawFamily := rfl

theorem model_law (input : (environment _).Carrier) :
    RePPL.Inference.Marginal.law model collapsed.sourceSafe input =
      RePPL.Inference.Marginal.law collapsed.program collapsed.programSafe input :=
  collapsed.law input

request evidence : Mass model := derive using collapsed.mass

request sampler : WeightedSampler model := derive using collapsed.weighted

end Examples.Studies.RecursiveMemo.NormalCollapse
