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

/-- Goal-directed inference search tactic that constructs `Answer` exhibits and
discharges registered semantic, density, measurability, and safety obligations
across λCh programs by applying registered inference rules in rank order.

Leaves unresolved mathematical premises (such as analytic bounds or positive
finite mass) as open Lean goals, and refuses with a diagnostic if a required
`Answer` subgoal cannot be constructed (search failure does not imply no answer
exists).

Surface syntax inside `request ... := by`: `derive`, `derive using [r₁, r₂]`
(pin preferred rules), or `derive only using [r₁, r₂]` (restrict library search
to the listed rules while keeping structural steps and local hypotheses). -/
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
