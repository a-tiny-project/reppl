module
meta import Trust.Claim

public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.Weighted.Enumerated
public meta import RePPL.Inference.Weighted.Enumerated
public import RePPL.Inference.Weighted.Request
import RePPL.Inference.Derive.Command
public import RePPL.Ch.Surface
public meta import RePPL.Inference.Exact.Enumerated
meta import RePPL.Inference.Derive.Command

/-! Alarms observed at the leaves of a runtime tree. The tree is declared with
`ch data`, the likelihood folds over it, and one delivered program accepts trees
of every shape. `Tests/Examples/TreeObservations.lean` checks the delivered draws against
the model's exact posterior at two trees. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.TreeObservations

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.Weighted.Request

/-- A binary tree whose leaves hold an `α`. -/
ch data Tree (α : Ty) where
  | leaf : α → Tree α
  | node : Tree α → Tree α → Tree α

open Examples.TreeObservations.Tree

/-- How rare a fault is. -/
ch def prior : 𝕀 := 1/100

/-- A draw that is true with probability `p`. -/
ch def flip (p : 𝕀) ⊢ Prob 𝔹 := do
  let u ← uniform
  return u < p

/-- How likely one alarm's reading is, given the fault. -/
ch def reading (fault : 𝔹) (rang : 𝔹) ⊢ ℝ≥0 :=
  if fault then (if rang then 19/20 else 1/20) else (if rang then 1/20 else 19/20)

/-- The likelihood of every reading the tree holds. -/
ch def likelihood (readings : Tree 𝔹) (fault : 𝔹) ⊢ ℝ≥0 :=
  fold readings fun
  | leaf rang => reading fault rang
  | node left right => left * right

/-- A fault drawn from its prior, then scored by every alarm's reading. -/
ch def model (readings : Tree 𝔹) ⊢ Measure 𝔹 := do
  let fault ← flip prior
  score (likelihood readings fault)
  return fault

/-- The fault's exact table for every tree of readings, drawn from with its
mass as the weight. -/
@[trust_claim] noncomputable def inference : WeightedSampler model := by
  apply_rule RePPL.Inference.Exact.Enumerated.enumeratedBooleanBlock

end Examples.TreeObservations
