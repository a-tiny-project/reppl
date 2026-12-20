module

public import RePPL.Inference.Derive.Bracket
public import RePPL.Inference.Density.Laws
public import RePPL.Inference.Derive.Match
import RePPL.Inference.Derive.Trace
public import RePPL.Ch.Exact.Representation.Quote
public import RePPL.Ch.Registry.Arguments
public import RePPL.Inference.Core.Tactic.Decision
public import RePPL.Inference.Core.Tactic.Abstraction
public import RePPL.Meta.Kernel
public import RePPL.Inference.Derive.Strategy
public import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Inference.Derive.Strategy
public meta import Lean.Meta.Transform
public meta import RePPL.Ch.Registry.Arguments
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Derive.Request

open Lean Elab Tactic Meta

def exposedHeads : Array Name :=
  #[``Ne, ``LT.lt,
    ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation, ``Ch.Meaning.Safe,
    ``Ch.Meaning.Measurable.ValueEvidence, ``Ch.Meaning.Space.ValueMeasurable,
    ``Exact.Plan.Deliverable, ``Exact.Plan.DeliverableAt, ``Exact.Tools.ChurchBound,
    ``Exact.Forms.MonteCarlo.ChurchExpectation, ``Exact.Forms.MonteCarlo.IntegrandBound,
    ``Core.Request.Realizer, ``Probability.Measure.Kernel.RadonNikodymDerivative,
    `RePPL.Inference.ADEV.Plan.Built, `RePPL.Inference.ADEV.Plan.MissingRule, `RePPL.Inference.ADEV.Rules.AlongRelated]

def exposeRequestGoals (goals : List MVarId) : TacticM (List MVarId) :=
  goals.mapM fun goal => goal.withContext do
    let expose (target : Expr) (atVariables : Bool := true) :=
      RePPL.Meta.Kernel.decidedHead (term := target) fun expression =>
        return !(exposedHeads.any expression.isAppOf ||
          (Density.Registry.adevSite? expression).isSome ||
          (atVariables && (← Density.Registry.substitutedVarSite? expression).isSome) ||
          (← Density.Registry.renamedSite? expression).isSome)
    let mut exposed ← expose (← instantiateMVars (← goal.getType))
    let mut goal ← Bracket.setTarget goal exposed
    for _ in [0:Density.Registry.substitutionImageSteps] do
      let some phrase ← Density.Registry.substitutedVarSite? exposed | break
      let some image ← Density.Registry.substitutedImage? phrase | break
      let motive ← Core.Tactic.Abstraction.abstract exposed phrase
      unless motive.hasLooseBVars do
        break
      let restated := motive.instantiate1 image
      goal ← Bracket.setTarget goal restated
      exposed ← expose restated
      goal ← Bracket.setTarget goal exposed
    if (← Density.Registry.substitutedVarSite? exposed).isSome then
      exposed ← expose exposed (atVariables := false)
      goal ← Bracket.setTarget goal exposed

    return goal

def applyRequestPlan (plan : Expr) (rule : Name := plan.getAppFn.constName) : TacticM Unit := do
  let reconstruct ← mkAppM ``Refinement.reconstruct #[plan]
  match ← timedStrategy `apply.match <| Match.applyMatchedTerm (← getMainGoal) rule reconstruct with
  | .error miss => throwError miss.line
  | .ok goals => replaceMainGoal (← timedStrategy `apply.expose <| exposeRequestGoals goals)

def reconstructedName : Name := `reconstructed

def reconstructedLocals : MetaM (Array FVarId) := do
  return (← getLCtx).foldl (init := #[]) fun bound declaration =>
    if declaration.isLet && declaration.userName == reconstructedName then
      bound.push declaration.fvarId
    else bound

def unfoldReconstructedIn (expression : Expr) : MetaM Expr := do
  let expression ← instantiateMVars expression
  let bound ← reconstructedLocals
  unless expression.hasAnyFVar bound.contains do return expression
  zetaDeltaFVars expression bound

def unfoldReconstructed (hole : MVarId) : MetaM MVarId := hole.withContext do
  let bound ← reconstructedLocals
  if bound.isEmpty then return hole
  let target ← instantiateMVars (← hole.getType)
  let unfolded ← zetaDeltaFVars target bound
  if unfolded == target then return hole
  hole.replaceTargetDefEq unfolded

partial def zetaReconstructedLets (expression : Expr) : Expr :=
  expression.replace fun subterm =>
    match subterm with
    | .letE name _ value body _ =>
        if name == reconstructedName then
          some (zetaReconstructedLets (body.instantiate1 (zetaReconstructedLets value)))
        else none
    | _ => none

def zetaReconstructed (root : MVarId) : MetaM Unit := do
  unless ← root.isAssigned do return
  let value ← instantiateMVars (.mvar root)
  let substituted := zetaReconstructedLets value
  unless substituted == value do root.reassignChecked substituted

def safetyArguments? (type : Expr) : Option (Expr × Expr) :=
  if type.isAppOfArity ``Ch.Meaning.Safe 4 then
    some (type.getArg! 2, type.getArg! 3)
  else if type.isAppOfArity ``Ch.Meaning.Space.Values.Denotation.Dom 2 then
    let denotation := type.getArg! 1
    if denotation.isAppOfArity ``Ch.Meaning.Safe.denoteOn 4 then
      some (denotation.getArg! 2, denotation.getArg! 3)
    else none
  else none

def preserveSafetyType (target value : Expr) : MetaM Expr := do
  let some (after, region) := safetyArguments? target | return value
  let some (before, actualRegion) := safetyArguments? (← inferType value) | return value
  if before == after || actualRegion != region then return value
  let same ← mkExpectedTypeHint (← mkEqRefl before) (← mkEq before after)
  let family ← withLocalDeclD `phrase (← inferType after) fun phrase => do
    let restated := if target.isAppOfArity ``Ch.Meaning.Safe 4 then
      mkAppN target.getAppFn (target.getAppArgs.set! 2 phrase)
    else
      let denotation := target.getArg! 1
      let restated := mkAppN denotation.getAppFn (denotation.getAppArgs.set! 2 phrase)
      mkAppN target.getAppFn (target.getAppArgs.set! 1 restated)
    mkLambdaFVars #[phrase] restated
  mkEqNDRec family value same

def reduceProofReconstruction (value : Expr) : MetaM Expr :=
  let mayReconstructProof : Expr → Bool
    | .const ``Refinement.reconstruct (result :: _) => !result.isNeverZero
    | _ => false
  Meta.transform value (pre := fun expression => do
    if (expression.find? mayReconstructProof).isNone then
      return .done expression
    if expression.isAppOfArity ``Refinement.reconstruct 3 && (← isProof expression) then
      return .done (← Meta.transform expression (pre := fun proof => do
        if (proof.find? (·.isConstOf ``Refinement.reconstruct)).isNone then
          return .done proof
        if proof.isAppOfArity ``Refinement.reconstruct 3 then
          let reduced ← RePPL.Meta.Kernel.decidedWhnf proof
          if reduced != proof then
            return .visit (← preserveSafetyType (proof.getArg! 0) reduced)
        return .continue))
    return .continue)

def reduceReconstruction (root : MVarId) : MetaM Unit := root.withContext do
  unless ← root.isAssigned do return
  let value ← instantiateMVars (.mvar root)
  if value.hasExprMVar then return
  let reduced ← reduceProofReconstruction value
  unless reduced == value do root.reassignChecked reduced

def bindReconstructed (family : Expr) (first second : MVarId) : MetaM MVarId :=
  second.withContext do
    let .lam name domain body info := family.consumeMData | return second
    withLocalDecl name info domain fun premise => do
      let body := body.instantiate1 premise
      let some read := body.find? fun expression =>
          expression.isAppOfArity ``Refinement.reconstruct 3 && expression.appArg! == premise
        | return second
      withLocalDeclD reconstructedName (← inferType read) fun built => do
        let reads := (body.replace fun expression =>
          if expression == read then some built else none).abstract #[built]
        let restated := (mkLet reconstructedName (← inferType read) read reads).abstract #[premise]
        second.checkNotAssigned `derive
        let goal ← second.withContext do
          mkFreshExprSyntheticOpaqueMVar (restated.instantiate1 (.mvar first)) (← second.getTag)
        second.assignChecked goal
        let (local_, goal) ← goal.mvarId!.intro1P
        goal.setFVarKind local_ .implDetail
        return goal

def deriveRequestStep (target : Expr) (automatic : Bool) : TacticM Bool := do
  let target ← instantiateMVars target
  if (← isProp target) && !(← Core.Tactic.Decision.boundedDecision target) then
    return false
  let reduced ← RePPL.Inference.Core.Decompose.Registry.headNormal target
  match reduced.getAppFnArgs with
  | (``PSigma, #[_, family]) =>
      let constructor ← mkConstWithFreshMVarLevels ``PSigma.mk
      let goals ← (← getMainGoal).apply constructor { newGoals := .all }
      let goals ← match goals with
        | [first, second] => pure [first, ← bindReconstructed family first second]
        | goals => pure goals
      replaceMainGoal (← exposeRequestGoals goals)
      return true
  | _ =>
      if automatic && (← isProp target) then
        let decide : TacticM Unit := do
          Core.Tactic.Decision.withDecisionCap (evalTactic (← `(tactic| decide +kernel)))
        if target.isAppOf ``LT.lt then
          decide
          return true
        let goal ← (← getMainGoal).change reduced
        replaceMainGoal [goal]
        decide
        return true
      return false

end RePPL.Inference.Derive.Request

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
