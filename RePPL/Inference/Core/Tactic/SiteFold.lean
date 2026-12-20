module

public import RePPL.Api
public import Lean.Elab.Tactic.Basic
public import RePPL.Inference.Core.Tactic.Decision
public meta import RePPL.Inference.Core.Tactic.Decision

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Core.Tactic.SiteFold

open Lean Elab Tactic Meta

/-- Use `derive` to construct an inference algorithm and a proof that it
answers the current request. The tactic tries registered rules in rank order.
It can leave mathematical premises, e.g. finiteness and positivity of a
normalizing constant, for us to prove. If it cannot construct an answer to a
subrequest it reports where search failed.

To give particular rules priority, write `derive using [r₁, r₂]`. With `derive
only using [r₁, r₂]` the tactic restricts its library search to those rules.
It can still take structural steps and use local hypotheses. -/
@[api commands]
syntax (name := derive) "derive" (&" only")? (" using " "[" term,* "]")? : tactic

structure SiteFold where

  step : MVarId → Expr → Bool → TacticM (Option Bool)

  trial : MVarId → Expr → Bool → TacticM Bool

  refusal : MVarId → MetaM (Option MessageData)

  explain : Array (MVarId × MessageData) → MVarId → TacticM (Option MessageData)

initialize siteFolds : IO.Ref (Array SiteFold) ← IO.mkRef #[]

def registerSiteFold (fold : SiteFold) : IO Unit := siteFolds.modify (·.push fold)

def siteFoldStep? (goal : MVarId) (site : Expr) (only : Bool) : TacticM (Option Bool) := do
  for fold in ← siteFolds.get do
    if let some applied ← fold.step goal site only then return some applied
  return none

def siteFoldTrial (goal : MVarId) (site : Expr) (only : Bool) : TacticM Bool := do
  for fold in ← siteFolds.get do
    if ← fold.trial goal site only then return true
  return false

def siteFoldRefusal? (hole : MVarId) : MetaM (Option MessageData) := do
  for fold in ← siteFolds.get do
    if let some refusal ← fold.refusal hole then return some refusal
  return none

def siteFoldExplanation? (refusals : Array (MVarId × MessageData)) (hole : MVarId) :
    TacticM (Option MessageData) := do
  for fold in ← siteFolds.get do
    if let some explanation ← fold.explain refusals hole then return some explanation
  return none

end RePPL.Inference.Core.Tactic.SiteFold
