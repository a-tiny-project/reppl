import RePPL.Ag.Continuous.MomentReport
import Lean.Elab.Tactic
import Lean.Meta.Check
import Lean.Util.CollectAxioms

/-! A bounded observation phase for moment reports.

The caller supplies snapshots of candidates already tried and a certificate
driver. Collection runs after proof selection. Each certificate is checked
in its candidate's context, and only frozen strings leave that context.
The primary tactic state is restored even on failure or interruption.
-/

set_option autoImplicit false

namespace RePPL.Ag.Derive.MomentReport

open Lean Meta Elab Tactic
open RePPL.Ag.Continuous.MomentReport

def candidateLimit : Nat := 16
def readingLimit : Nat := 8
def quantityLimit : Nat := 4
def reportHeartbeats : Nat := 2000000

inductive Quantity where
  | mean | raw | variance | mse (draws : PositiveDraws)

def Quantity.label : Quantity → String
  | .mean => "mean"
  | .raw => "raw second moment"
  | .variance => "variance of the reading f·w"
  | .mse draws => s!"MSE of the {draws.count}-draw mean of the reading f·w"

/-- `type` is a fully indexed `Evidence` goal, or a known reason it is absent. -/
structure Task where
  quantity : Quantity
  type : Except UnknownReason Expr

structure Reading where
  label : String := "reading f = 1 (evidence weight)"
  tasks : Array Task

structure Observation where
  candidate : Name
  goal : MVarId
  state : Tactic.SavedState
  complete : Bool

/-- Keep the capture bounded before any auxiliary work starts. -/
structure Captures where
  kept : Array Observation := #[]
  skipped : Nat := 0
  deriving Inhabited

def Captures.push (captures : Captures) (observation : Observation) : Captures :=
  assert! captures.kept.size ≤ candidateLimit
  if captures.kept.size < candidateLimit then
    { captures with kept := captures.kept.push observation }
  else { captures with skipped := captures.skipped + 1 }

/-- A report contains no expressions or metavariables from a trial state. -/
structure Report where
  candidate : Name
  scope : String
  reading : String
  quantities : Array (String × String)
  deriving Inhabited

def unknown (reason : UnknownReason) : String := s!"unknown: {reason.text}"

private def printExpr (value : Expr) : MetaM String :=
  return (← ppExpr value).pretty

/-- Read only constructors of the checked evidence type. Opaque evidence
whose fields cannot be inspected remains unknown. -/
private def describe (evidence closed : Expr) : MetaM String := do
  let evidence ← whnf evidence
  let args := evidence.getAppArgs
  let certificate ← printExpr closed
  match evidence.getAppFn.constName? with
  | some ``Evidence.exact =>
    let integral := args.back!
    let value ← mkAppM ``FiniteIntegral.value #[integral]
    return s!"exact: {← printExpr (← whnf value)}; certificate: {certificate}"
  | some ``Evidence.enclosure =>
    let bounds := args[args.size - 2]!
    return s!"enclosure: {← printExpr bounds}; certificate: {certificate}"
  | some ``Evidence.infinite => return s!"infinite; certificate: {certificate}"
  | some ``Evidence.unknown =>
    match (← whnf args.back!).getAppFn.constName? with
    | some ``UnknownReason.missingCertificate => return unknown .missingCertificate
    | some ``UnknownReason.unsupportedReading => return unknown .unsupportedReading
    | some ``UnknownReason.unsupportedStrategy => return unknown .unsupportedStrategy
    | some ``UnknownReason.residualPremise => return unknown .residualPremise
    | some ``UnknownReason.budgetExhausted => return unknown .budgetExhausted
    | some ``UnknownReason.invalidCertificate => return unknown .invalidCertificate
    | some ``UnknownReason.infiniteVarianceUnproved => return unknown .infiniteVarianceUnproved
    | _ => return s!"unknown: {← printExpr args.back!}"
  | _ => return unknown .unsupportedStrategy

/-- Kernel-check closed evidence before its candidate context is restored. -/
def check (stable : Environment) (type : Expr) (prove : MVarId → TacticM Unit) : TacticM String := do
  let type ← instantiateMVars type
  if type.hasMVar then return unknown .residualPremise
  unless ← forallTelescopeReducing type (fun _ body => pure (body.isAppOf ``Evidence)) do
    return unknown .unsupportedStrategy
  let goal ← mkFreshExprMVar type
  setGoals [goal.mvarId!]
  prove goal.mvarId!
  let evidence ← instantiateMVars goal
  if evidence.hasMVar then return unknown .residualPremise
  unless ← isDefEq (← inferType evidence) type do return unknown .invalidCertificate
  let closed ← mkLambdaFVars (← getLCtx).getFVars evidence (usedOnly := true)
  if closed.hasMVar || closed.hasFVar then return unknown .residualPremise
  for name in closed.getUsedConstants do
    let some before := stable.find? name | return unknown .unsupportedStrategy
    let some after := (← getEnv).find? name | return unknown .unsupportedStrategy
    unless before.type == after.type && before.value? (allowOpaque := true) ==
        after.value? (allowOpaque := true) &&
        before.levelParams == after.levelParams do return unknown .unsupportedStrategy
    unless (← collectAxioms name).all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      return unknown .invalidCertificate
  checkWithKernel closed
  forallTelescopeReducing type fun inputs _ => do
    let text ← describe (mkAppN evidence inputs) closed
    return if inputs.isEmpty then text else s!"uniformly: {text}"

/-- One finite budget for the entire phase, at most half the remaining outer
budget. It remains finite when the enclosing declaration is unlimited. -/
private def budget : TacticM (Nat × Nat) := do
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let remaining := context.maxHeartbeats - (start - context.initHeartbeats)
  return (start, if context.maxHeartbeats == 0 then reportHeartbeats
    else min reportHeartbeats (max 1 (remaining / 2)))

private def bounded {α : Type} (start limit : Nat) (action : TacticM α) :
    TacticM (Except UnknownReason α) :=
  tryCatchRuntimeEx
    (.ok <$> withTheReader Core.Context (fun context =>
      { context with
        initHeartbeats := start
        maxHeartbeats := limit
        options := context.options.erase `reppl.derive.timeoutRun }) action)
    fun error => return .error (if error.isRuntime then .budgetExhausted else .invalidCertificate)

/-- Auxiliary probes restore info nodes and traces as well as proof state. -/
private def restoreAuxiliary (saved : Tactic.SavedState) : TacticM Unit := do
  saved.restore (restoreInfo := true)
  setTraceState saved.term.meta.core.traceState

/-- Collect after selection, restoring every probe and the selected state.
The driver closes only the fixed evidence goal. All auxiliary messages,
goals and assignments are discarded, including those of a failed driver. -/
def collect (captures : Captures) (readings : Observation → TacticM (Array Reading))
    (prove : MVarId → TacticM Unit) : TacticM (Array Report) := do
  assert! captures.kept.size ≤ candidateLimit && reportHeartbeats > 0
  let selected ← saveState
  let stable ← getEnv
  let (start, limit) ← budget
  let mut reports : Array Report := #[]
  try
    for observation in captures.kept do
      restoreAuxiliary observation.state
      let outcome ← bounded start limit <| observation.goal.withContext do
        let scope ← printExpr (← instantiateMVars (← observation.goal.getType))
        let rows ← readings observation
        let mut result : Array Report := #[]
        for row in rows[:readingLimit] do
          let mut quantities := #[]
          for task in row.tasks[:quantityLimit] do
            let saved ← saveState
            let value ← bounded start limit do
              if !observation.complete then return unknown .residualPremise
              match task.type with
              | .error reason => return unknown reason
              | .ok type => check stable type prove
            restoreAuxiliary saved
            quantities := quantities.push (task.quantity.label,
              match value with | .ok text => text | .error reason => unknown reason)
          if row.tasks.size > quantityLimit then
            quantities := quantities.push ("remaining quantities", unknown .budgetExhausted)
          result := result.push {
            candidate := observation.candidate, scope, reading := row.label, quantities }
        if rows.size > readingLimit then
          result := result.push {
            candidate := observation.candidate, scope, reading := "remaining readings",
            quantities := #[("report", unknown .budgetExhausted)] }
        return result
      restoreAuxiliary observation.state
      match outcome with
      | .ok rows => reports := reports ++ rows
      | .error reason => reports := reports.push {
          candidate := observation.candidate, scope := "candidate context", reading := "reading unavailable",
          quantities := #[("report", unknown reason)] }
    if captures.skipped > 0 then
      reports := reports.push {
        candidate := .anonymous, scope := "unobserved candidates", reading := s!"{captures.skipped} candidates omitted",
        quantities := #[("report", unknown .budgetExhausted)] }
    return reports
  finally restoreAuxiliary selected

def render (report : Report) : String :=
  s!"moments for {report.candidate}\n  scope: {report.scope}\n  {report.reading}\n" ++
    String.intercalate "\n" (report.quantities.toList.map fun (quantity, value) =>
      s!"  {quantity}: {value}")

end RePPL.Ag.Derive.MomentReport
