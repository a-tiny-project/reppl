module
public import RePPL.Api
public meta import Lean.Meta.Tactic.TryThis
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Binding.Materialize.Cache
public meta import RePPL.Ch.Syntax.Binding.Materialize.Cache

public import RePPL.Inference.Derive.Rewrite
public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Derive.Assume
public import RePPL.Inference.Derive.Density
public import RePPL.Inference.Core.Tactic.SiteFold
public import RePPL.Inference.Derive.Reexhibit
public import RePPL.Inference.Derive.Refute
public import RePPL.Inference.Derive.Cut
public import RePPL.Inference.Derive.Candidate
public import RePPL.Inference.Derive.Production
public import RePPL.Inference.Core.Tactic.Options
public import RePPL.Inference.Core.Tactic.Account
public meta import RePPL.Inference.Core.Tactic.Account
public import RePPL.Inference.Derive.Strategy
public meta import RePPL.Inference.Derive.Strategy
public import RePPL.Inference.Derive.Observer
public meta import RePPL.Inference.Derive.Observer
public import RePPL.Inference.Core.Decompose.Select
public import Probability.Measure.Additive.Counting
public import RePPL.Inference.Density.Densities.Categorical
public import RePPL.Inference.Derive.Jacobian
public import RePPL.Inference.Density.Support
public import RePPL.Inference.Exact.Encoded.Inner
public import RePPL.Ch.Meaning.Rewrite.Pass
public meta import RePPL.Inference.Derive.Rewrite
public meta import RePPL.Inference.Derive.Assume
public meta import RePPL.Inference.Core.Tactic.SiteFold
public meta import RePPL.Inference.Derive.Production
public meta import RePPL.Inference.Derive.Candidate
public meta import RePPL.Inference.Core.Tactic.Options
public meta import RePPL.Inference.Core.Rules
public meta import RePPL.Inference.Core.Decompose.Select
public meta import RePPL.Inference.Derive.Jacobian
public meta import RePPL.Inference.Derive.Reexhibit
public meta import RePPL.Inference.Derive.Refute
public meta import RePPL.Inference.Exact.Encoded.Inner
public meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.Simp
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Simp
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.FunInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.FunInfo
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.Match.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.Match
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Apply
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Apply
import all Lean.Meta.Tactic.TryThis
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.TryThis
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
import all Lean.Meta.WHNF
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.WHNF
import all Lean.Parser.Tactic.Doc
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Tactic.Doc
import all Lean.PrettyPrinter.Delaborator.Builtins
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.PrettyPrinter.Delaborator.Builtins
import all Lean.Util.SortExprs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Util.SortExprs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Derive

open Lean Elab Tactic Meta

def supportBudget : Nat := 8

def deriveCover (goal : MVarId) (cover : Expr) : TacticM Unit := do
  let #[budget, context, _, _, regions] := cover.getAppArgs
    | throwError "derive: the cover goal does not apply `supportOf` to all its arguments"
  if (← instantiateMVars budget).isMVar then
    unless ← isDefEq budget (toExpr supportBudget) do
      throwError "derive: the cover's budget does not take {supportBudget}"
  Density.openRegions regions context
  let cover ← instantiateMVars cover
  if cover.hasExprMVar then
    throwError "derive: the cover's program is open"
  let found ← try Core.Tactic.Decision.decideByKernel (← mkEq (← mkAppM ``Option.isSome #[cover]) (toExpr true))
    catch _ => throwError "derive: `supportOf` reads no cover of this program within its budget"
  let proof ← mkAppM ``Option.eq_some_of_isSome #[found]
  unless ← isDefEq (← goal.getType) (← inferType proof) do
    throwError "derive: the goal's cover is not the one `supportOf` reads"
  goal.assignChecked proof

def regionsHold (goal : MVarId) (target : Expr) : MetaM Bool := do
  let proof? ← forallTelescope target fun binders body => do
    unless body.isAppOfArity ``Density.Support.Regions.Holds 3 do return none
    let held ← mkAppM ``Density.Support.Regions.unknown_holds #[body.getArg! 0, body.getArg! 2]
    return some (← mkLambdaFVars binders held)
  let some proof := proof? | return false
  unless ← isDefEq target (← inferType proof) do
    return false
  goal.assignChecked proof
  return true

partial def finiteDiscreteExpr? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR ty).getAppFnArgs with
  | (``Ch.Syntax.Type.Ty.unit, _) =>
      return some (mkConst `RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteDiscrete.unit)
  | (``Ch.Syntax.Type.Ty.bool, _) =>
      return some (mkConst `RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteDiscrete.bool)
  | (``Ch.Syntax.Type.Ty.index, #[shape]) =>
      return some (mkApp (mkConst `RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteDiscrete.index) shape)
  | (``Ch.Syntax.Type.Ty.product, #[left, right]) =>
      let some first ← finiteDiscreteExpr? left | return none
      let some second ← finiteDiscreteExpr? right | return none
      return some (← mkAppM `RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteDiscrete.product #[first, second])
  | (``Ch.Syntax.Type.Ty.sum, #[left, right]) =>
      let some first ← finiteDiscreteExpr? left | return none
      let some second ← finiteDiscreteExpr? right | return none
      return some (← mkAppM `RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteDiscrete.sum #[first, second])
  | _ => return none

partial def finiteContextExpr? (ctx : Expr) : MetaM (Option Expr) := do
  match (← whnfR ctx).getAppFnArgs with
  | (``List.nil, _) =>
      return some (mkConst `RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteContext.nil)
  | (``List.cons, #[_, head, tail]) =>
      let some headExpr ← finiteDiscreteExpr? head | return none
      let some tailExpr ← finiteContextExpr? tail | return none
      return some (← mkAppM `RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteContext.cons #[headExpr, tailExpr])
  | _ => return none

def tryAssignKernelEq (goal : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let type ← instantiateMVars (← goal.getType)
    if type.hasExprMVar || type.hasFVar then
      saved.restore
      return false
    goal.assignChecked (← RePPL.Meta.Kernel.kernelEquation type)
    return true
  catch error =>
    saved.restore
    Core.Tactic.LoadFault.rethrowLoadFault error
    return false

def firstOptionMessage? (checkExpr : Expr) : MetaM (Option MessageData) := do
  if checkExpr.hasExprMVar || checkExpr.hasFVar then return none
  try
    let reduced ← ofExceptKernelException (Kernel.whnf (← getEnv) {} checkExpr)
    let (``Option.some, #[_, value]) := reduced.getAppFnArgs | return none
    let value ← whnfR value
    match value.getAppFnArgs with
    | (``Prod.mk, #[_, _, point, _]) => return some (← addMessageContext m!"{point}")
    | _ => return some (← addMessageContext m!"{value}")
  catch _ =>
    return none

def tryFinitePositiveCovered (goal : MVarId) : TacticM (Bool × Option MessageData) := do
  let env ← getEnv
  unless env.contains `RePPL.Inference.Weighted.Estimators.FiniteCoverage.covered_of_finite_positive do
    return (false, none)
  let saved ← saveState
  try
    let .ok goals ← Match.applyMatched goal
        `RePPL.Inference.Weighted.Estimators.FiniteCoverage.covered_of_finite_positive
      | saved.restore
        return (false, none)
    let [finiteGoal, fctxGoal, acceptedGoal] := goals
      | saved.restore
        return (false, none)
    let finiteType ← whnfR (← instantiateMVars (← finiteGoal.getType))
    let (`RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteDiscrete, #[ty]) := finiteType.getAppFnArgs
      | saved.restore; return (false, none)
    let some finiteExpr ← finiteDiscreteExpr? ty | saved.restore; return (false, none)
    finiteGoal.assignChecked finiteExpr
    let fctxType ← whnfR (← instantiateMVars (← fctxGoal.getType))
    let (`RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteContext, #[ctx]) := fctxType.getAppFnArgs
      | saved.restore; return (false, none)
    let some fctxExpr ← finiteContextExpr? ctx | saved.restore; return (false, none)
    fctxGoal.assignChecked fctxExpr
    if ← tryAssignKernelEq acceptedGoal then
      return (true, none)
    let acceptedType ← instantiateMVars (← acceptedGoal.getType)
    let note ← match acceptedType.eq? with
      | some (_, lhs, _) =>
          match lhs.consumeMData.getAppFnArgs with
          | (`RePPL.Inference.Weighted.Estimators.FiniteCoverage.allPositive,
              #[_, fctxArg, densityArg, pureArg]) =>
              let finder ← mkAppM `RePPL.Inference.Weighted.Estimators.FiniteCoverage.firstNonpositive?
                #[fctxArg, densityArg, pureArg]
              let pointMsg? ← firstOptionMessage? finder
              pure (pointMsg?.map fun p =>
                m!"the proposal density is zero or undecided at outcome {p}")
          | _ => pure none
      | none => pure none
    saved.restore
    return (false, note)
  catch error =>
    saved.restore
    Core.Tactic.LoadFault.rethrowLoadFault error
    return (false, none)

def tryFiniteSubsetCovered (goal : MVarId) : TacticM (Bool × Option MessageData) := do
  let env ← getEnv
  unless env.contains `RePPL.Inference.Weighted.Estimators.FiniteCoverage.covered_of_finite_subset &&
      env.contains `RePPL.Inference.Exact.Enumerated.enumeratedStockDensityValue do
    return (false, none)
  let saved ← saveState
  try
    let .ok goals ← Match.applyMatched goal
        `RePPL.Inference.Weighted.Estimators.FiniteCoverage.covered_of_finite_subset
      | saved.restore
        return (false, none)
    let some targetDensityGoal ← goals.findM? fun g => do
        return (← instantiateMVars (← g.getType)).isAppOf
          `RePPL.Inference.Exact.Plan.ChurchDensityAnswer
      | saved.restore; return (false, none)
    let some kernelEqGoal ← goals.findM? fun g => do
        return (← instantiateMVars (← g.getType)).isForall
      | saved.restore; return (false, none)
    let some finiteGoal ← goals.findM? fun g => do
        return (← whnfR (← instantiateMVars (← g.getType))).isAppOf
          `RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteDiscrete
      | saved.restore; return (false, none)
    let some fctxGoal ← goals.findM? fun g => do
        return (← whnfR (← instantiateMVars (← g.getType))).isAppOf
          `RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteContext
      | saved.restore; return (false, none)
    let some acceptedGoal ← goals.findM? fun g => do
        return (← instantiateMVars (← g.getType)).eq?.isSome
      | saved.restore; return (false, none)
    let targetType ← instantiateMVars (← targetDensityGoal.getType)
    let (some encodeArg, some measurableArg) :=
      if targetType.isAppOf `RePPL.Inference.Exact.Plan.ChurchDensityAnswer &&
          targetType.getAppNumArgs ≥ 5 then
        let args := targetType.getAppArgs
        (some args[args.size - 5]!, some args[args.size - 4]!)
      else (none, none)
      | saved.restore; return (false, none)
    let coveredType ← instantiateMVars (← goal.getType)
    let some kernelArg ← Ch.Registry.Arguments.argumentNamed?
        `RePPL.Inference.Weighted.Estimators.Coverage.Covered `kernel coveredType
      | saved.restore; return (false, none)
    let finiteType ← whnfR (← instantiateMVars (← finiteGoal.getType))
    let (`RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteDiscrete, #[ty]) := finiteType.getAppFnArgs
      | saved.restore; return (false, none)
    let some finiteExpr ← finiteDiscreteExpr? ty | saved.restore; return (false, none)
    finiteGoal.assignChecked finiteExpr
    let fctxType ← whnfR (← instantiateMVars (← fctxGoal.getType))
    let (`RePPL.Inference.Weighted.Estimators.FiniteCoverage.FiniteContext, #[ctx]) := fctxType.getAppFnArgs
      | saved.restore; return (false, none)
    let some fctxExpr ← finiteContextExpr? ctx | saved.restore; return (false, none)
    fctxGoal.assignChecked fctxExpr
    let reducedKernel ← whnfR kernelArg
    let kernelHead ←
      if reducedKernel.isAppOf ``Probability.Measure.Kernel.precomp then
        let inner? ← Ch.Registry.Arguments.argumentNamed?
          ``Probability.Measure.Kernel.precomp `kernel reducedKernel
        pure (inner?.getD kernelArg)
      else
        pure kernelArg
    let interp? ← Density.Registry.interpretationOf? kernelHead
    let outerGoals ← getGoals
    let savedEq ← saveState
    let interpClosed ←
      if let some interp := interp? then
        let savedInterp ← saveState
        try
          let interpType ← whnfR (← inferType interp)
          if interpType.isAppOfArity ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation 6 then
            let interpGrade := interpType.getArg! 1
            let interpProgram := interpType.getArg! 5
            let targetArgs := (← instantiateMVars (← targetDensityGoal.getType)).getAppArgs
            if targetArgs.size ≥ 3 then
              discard <| withAssignableSyntheticOpaque <|
                isDefEq targetArgs[targetArgs.size - 3]! interpGrade
              discard <| withAssignableSyntheticOpaque <|
                isDefEq targetArgs[targetArgs.size - 2]! interpProgram
          let (inputFVar, bodyGoal) ← kernelEqGoal.intro1
          bodyGoal.withContext do
            let applied ← withTransparency .all <| mkAppM ``RePPL.Inference.Exact.Plan.law_target_reading_apply
              #[.mvar targetDensityGoal, interp, .fvar inputFVar]
            let proof ← mkEqSymm applied
            if ← withTransparency .all (isDefEq (← inferType proof) (← bodyGoal.getType)) then
              bodyGoal.assignChecked proof
              pure true
            else
              savedInterp.restore
              pure false
        catch error =>
          Core.Tactic.LoadFault.rethrowLoadFault error
          savedInterp.restore
          pure false
      else
        pure false
    let eqClosed ←
      if interpClosed then
        pure true
      else
        try
          setGoals [kernelEqGoal]
          evalTactic (← `(tactic|
            intro input; refine (RePPL.Inference.Exact.Plan.law_target_reading_apply _ ?_ input).symm))
          let mut queue ← getGoals
          let mut steps := 0
          let mut ok := true
          while !queue.isEmpty do
            if steps ≥ 32 then
              ok := false
              break
            steps := steps + 1
            let current :: rest := queue | break
            if ← current.isAssigned then
              queue := rest
              continue
            setGoals [current]
            unless ← Continuous.deriveContinuousStep (← instantiateMVars (← current.getType)) true do
              ok := false
              break
            queue := (← getGoals) ++ rest
          setGoals outerGoals
          if ok then pure true
          else
            savedEq.restore
            pure false
        catch error =>
          setGoals outerGoals
          Core.Tactic.LoadFault.rethrowLoadFault error
          savedEq.restore
          pure false
    unless eqClosed do
      saved.restore
      return (false, none)
    let enumName := `RePPL.Inference.Exact.Enumerated.enumeratedStockDensityValue
    let applyEnum (named : Array (Ident × Term)) : TacticM Bool := do
      let savedTry ← saveState
      try
        let head ← mkConstWithFreshMVarLevels enumName
        let app ← Cut.applyTemplate targetDensityGoal head enumName named
        for remaining in app.opened do
          if ← remaining.isAssigned then continue
          let remType ← instantiateMVars (← remaining.getType)
          if let some (_, lhs, rhs) := remType.eq? then
            if ← withTransparency .default (isDefEq lhs rhs) then
              remaining.assignChecked (← mkEqRefl lhs)
        let allClosed ← app.opened.allM fun h => h.isAssigned
        if allClosed then
          return true
        savedTry.restore
        return false
      catch error =>
        Core.Tactic.LoadFault.rethrowLoadFault error
        savedTry.restore
        return false
    let elaborated ←
      if ← applyEnum #[] then
        pure true
      else
        let encodingExpr? ← try
            some <$> mkAppM `RePPL.Inference.Exact.Encoded.Encoding.mk #[encodeArg, measurableArg]
          catch _ => pure none
        match encodingExpr? with
        | some encodingExpr =>
            applyEnum #[(mkIdent `encoding, ← Term.exprToSyntax encodingExpr)]
        | none => pure false
    setGoals outerGoals
    unless elaborated do
      saved.restore
      return (false, none)
    if ← tryAssignKernelEq acceptedGoal then
      return (true, none)
    let acceptedType ← instantiateMVars (← acceptedGoal.getType)
    let note ← match acceptedType.eq? with
      | some (_, lhs, _) =>
          match lhs.consumeMData.getAppFnArgs with
          | (`RePPL.Inference.Weighted.Estimators.FiniteCoverage.allCovered,
              #[_, fctxArg, targetArg, proposalArg, targetPureArg, proposalPureArg]) =>
              let finder ← mkAppM `RePPL.Inference.Weighted.Estimators.FiniteCoverage.firstUncovered?
                #[fctxArg, targetArg, proposalArg, targetPureArg, proposalPureArg]
              let pointMsg? ← firstOptionMessage? finder
              pure (pointMsg?.map fun p =>
                m!"the proposal density is zero at outcome {p} while the model may put mass there")
          | _ =>
              pure none
      | none => pure none
    saved.restore
    return (false, note)
  catch error =>
    saved.restore
    Core.Tactic.LoadFault.rethrowLoadFault error
    return (false, none)

def deriveCovered (goal : MVarId) : TacticM Bool := do
  let goalType ← instantiateMVars (← goal.getType)
  if goalType.hasExprMVar then return false
  let saved ← saveState
  let positiveOk ←
    try
      if let .ok [accepted] ← Match.applyMatched goal
          `RePPL.Inference.Weighted.Estimators.Coverage.covered_of_positive then
        let target ← instantiateMVars (← accepted.getType)
        if let some (_, left, _) := target.eq? then
          Density.derivePositive accepted left
          pure true
        else
          pure false
      else
        pure false
    catch error =>
      Core.Tactic.LoadFault.rethrowLoadFault error
      pure false
  if positiveOk then return true
  saved.restore
  let (finiteOk, nonposNote?) ← tryFinitePositiveCovered goal
  if finiteOk then return true
  let (subsetOk, uncoveredNote?) ← tryFiniteSubsetCovered goal
  if subsetOk then return true
  if let some reason := uncoveredNote? <|> nonposNote? then
    Trace.recordUnresolved goal { kind := .routeFailure, text := reason }
  return false

def deriveSupportStep (target : Expr) : TacticM Bool := do
  let goal ← getMainGoal
  if target.isAppOf `RePPL.Inference.Weighted.Estimators.Coverage.Covered then
    unless ← deriveCovered goal do return false
    replaceMainGoal []
    return true
  if let some (_, left, right) := target.eq? then
    if left.isAppOfArity ``Density.Support.supportOf 5 then deriveCover goal left
    else if left.isAppOfArity ``Density.Support.positiveOn 5 && right.isConstOf ``Bool.true then
      Density.derivePositive goal left
    else if ← Density.deriveReferenceEq goal left right then
      replaceMainGoal []
      return true
    else return false
  else if !(← regionsHold goal target) then return false
  replaceMainGoal []
  return true

def answerFactTieError (goal : MVarId) (site : Expr) (tied : Array Name) :
    TacticM MessageData := do
  let subject ← goal.withContext do addMessageContext m!"{← Trace.siteSubject site}"
  let tied ← tied.toList.mapM unresolveNameGlobal
  let names := MessageData.joinSep (tied.map fun name => m!"`{name}`") ", "
  let pins := MessageData.joinSep (tied.map fun name => m!"`derive using [{name}]`") " or "
  return MessageData.tagged Core.Tactic.LoadFault.answerTieTag
    m!"derive: the goal matched multiple `@[church]` answer facts ({names}), and each closes it; \
      {pins} pins one, at{indentD subject}"

syntax (name := deriveStep) "deriveStep" (&" only")? : tactic

elab_rules : tactic
  | `(tactic| deriveStep $[only%$only]?) => do
    Production.reportOutermost <| withMainContext do
    let target ← instantiateMVars (← (← getMainGoal).getType)
    if ← timedStrategy `jacobian <| Jacobian.deriveJacobianStep target then
      return
    if let some applied ← timedStrategy `siteFold <|
        Core.Tactic.SiteFold.siteFoldStep? (← getMainGoal) target only.isSome then
      unless applied do
        throwError "derive: the fold site stays open"
      return
    if only.isNone then
      let cuts ← timedStrategy `cuts <| Continuous.registryCuts target
      let goal ← getMainGoal
      for h : index in [0:cuts.size] do
        let (declaration, cut) := cuts[index]
        let saved ← saveState
        try
          let run := if index + 1 == cuts.size then evalTactic cut
            else withoutRecover (evalTactic cut)
          if let .done () ← timedStrategy `cut <| Bracket.attemptCandidate goal declaration run then
            let env ← getEnv
            let isAnswerFact (decl : Name) : Bool :=
              (Inference.Density.Registry.summaries env).any fun entry =>
                entry.declName == decl && entry.kind == .answer
            if isAnswerFact declaration then
              let observing ← Observer.isActive
              let winner ← saveState
              let firstExhibit ← if observing then Observer.exhibitOf? goal else pure none
              let mut tiedDecls : Array Name := #[declaration]
              let mut tiedExhibits : Array (Option String) :=
                if observing then #[firstExhibit] else #[]
              for h' : j in [index + 1 : cuts.size] do
                let (otherDecl, otherCut) := cuts[j]
                if isAnswerFact otherDecl && !tiedDecls.contains otherDecl then
                  saved.restore
                  try
                    if let .done () ← Bracket.attemptCandidate goal otherDecl
                        (withoutRecover (evalTactic otherCut)) then
                      tiedDecls := tiedDecls.push otherDecl
                      if observing then
                        tiedExhibits := tiedExhibits.push (← Observer.exhibitOf? goal)
                  catch error =>
                    Core.Tactic.LoadFault.rethrowLoadFault error
              winner.restore
              if observing then
                let owner ← Term.getDeclName?
                if tiedDecls.size > 1 then
                  Observer.recordAnswerTie owner goal target tiedDecls tiedExhibits
                else
                  Observer.recordSelection "answer_fact" owner goal target declaration #[declaration]
              if tiedDecls.size > 1 then
                saved.restore
                throwError (← answerFactTieError goal target tiedDecls)
            return
        catch error =>
          Core.Tactic.LoadFault.rethrowLoadFault error
          saved.restore
      if ← timedStrategy `support <| deriveSupportStep target then
        return
    if ← timedStrategy `density <|
        Density.deriveDensityStep target only.isNone Jacobian.deriveJacobianStep then
      return
    if ← timedStrategy `continuous <| Continuous.deriveContinuousStep target only.isNone then
      return
    if only.isNone then
      if ← timedStrategy `law <| Laws.deriveLawStep target then
        return
    if ← timedStrategy `request <| Request.deriveRequestStep target only.isNone then
      return
    throwError "derive: no structural step applies"

structure Spent where
  steps : Nat := 0

  nested : Nat := 0

  refused : Array Expr := #[]

  active : Array Expr := #[]

  rewriting : Array Name := #[]

  withinRewrite : Bool := false

  searchSpentBy : Option Name := none

  cutWithin : Option Name := none

  cuts : Nat := 0

  deferrals : Nat := 0

  exhausted : Bool := false

structure DeriveRun where
  spent : Spent := {}

  mode : Trace.Mode := .soft

  searchStart : Nat := 0
  searchLimit : Nat := 0

  slice : Nat := 0

  lenient : Bool := false

  passes : Nat := 1
  trace : Array Trace.TraceEntry := #[]
  fired : Array Term := #[]

  refusals : Array (MVarId × MessageData) := #[]

  timeouts : Array Bracket.Runs.Timeout := #[]

  undecided : Array (MVarId × Expr) := #[]

  selections : Array Trace.Selection := #[]

  refutedAgreements : Array Refute.RefutedAgreement := #[]

  keep : Bool := false

  interpretations : Array (Expr × MVarId) := #[]

  reused : Array (Expr × Name) := #[]

  abortAtHole : Bool := false

  skipped : Array MVarId := #[]

  refutations : Array Trace.Evidence.Refutation := #[]

  evidenceReasons : Array (MVarId × Trace.Evidence.Reason) := #[]

  roots : Array MVarId := #[]

  activeComposition : Array (Name × Expr) := #[]

  bridgePath : Array (Core.Decompose.Registry.CellKey × Expr) := #[]

def DeriveRun.steps (run : DeriveRun) : Nat := run.spent.steps

def carry (run : IO.Ref DeriveRun) (snapshot : DeriveRun) : TacticM Unit := do
  let spent := (← run.get).spent
  run.set { snapshot with spent }

def abortingAtHole {α : Type} (run : IO.Ref DeriveRun) (abort : Bool) (body : TacticM α) :
    TacticM α := do
  let outer := (← run.get).abortAtHole
  run.modify fun state => { state with abortAtHole := outer || abort }
  try body finally run.modify fun state => { state with abortAtHole := outer }

def keptSite? (run : IO.Ref DeriveRun) (site : Expr) : TacticM (Option Expr) := do
  unless (← run.get).keep do return none
  unless (← Density.Registry.semanticHead? site).any
      (fun head => head.side == .law && !head.kernel) do
    return none
  if site.hasFVar || site.hasMVar || site.hasLevelParam then return none
  return some site

def keptInterpretation? (site : Expr) : TacticM (Option Name) := do
  let env ← getEnv
  let some name := (Reexhibit.keptInterpretations.getState env).get? site | return none
  unless env.contains name do return none
  if Core.Tactic.Options.Production.reppl.derive.production.get (← getOptions) &&
      !Production.keptUnderProduction env name then
    return none
  return some name

def inlineKept (value : Expr) : MetaM Expr :=
  Meta.transform value (pre := fun expression => do
      if let some body ← Density.Registry.keptInterpretationBody? expression then return .visit body
      return .continue)

def keptName (env : Environment) (declaration : Name) : Name := Id.run do
  for index in [1:keptNameBound] do
    let name := declaration ++ Name.mkSimple s!"interpretation_{index}"
    unless env.contains name do return name
  return declaration ++ `interpretation
where
  keptNameBound : Nat := 4096

def keepInterpretations (run : IO.Ref DeriveRun) (declaration : Name) (roots : List MVarId) :
    TacticM (Array (Expr × Name)) := do
  let mut kept : Array (Expr × Name) := #[]
  let mut named : Std.HashMap Expr Expr := {}
  for (value, name) in (← run.get).reused do
    named := named.insert value (mkConst name)
  for (site, goal) in (← run.get).interpretations.reverse do
    let value ← instantiateMVars (.mvar goal)
    unless value.isAppOf ``Refinement.reconstruct || value.isAppOf ``Ch.Meaning.Safe.build do
      continue
    if value.hasFVar || value.hasMVar || value.hasLevelParam || named.contains value then continue
    let env ← getEnv
    let body ← Request.reduceProofReconstruction (value.replace named.get?)
    let name := keptName env declaration
    withExporting (isExporting := !isPrivateName name) <|
      addDecl (.defnDecl
        (mkDefinitionValEx name [] site body (.regular (getMaxHeight env body + 1)) .safe [name]))
    modifyEnv (addNoncomputable · name)
    modifyEnv (Density.Registry.markKeptInterpretation · name)
    named := named.insert value (mkConst name)
    goal.reassignChecked (mkConst name)
    modifyEnv (Reexhibit.keptInterpretations.modifyState · (·.insertIfNew site name))
    kept := kept.push (site, name)
  if named.isEmpty then return kept
  for root in roots do
    if ← root.isAssigned then root.reassignChecked ((← instantiateMVars (.mvar root)).replace named.get?)
  return kept

def attemptTactic (tactic : TSyntax `tactic) (recover : Bool) : TacticM Bool :=
  Core.Tactic.LoadFault.keepWhen do
    if recover then evalTactic tactic
    else Term.withoutErrToSorry <| withoutRecover <| evalTactic tactic
    return true

def listedName? (rule : Term) : TacticM (Option Name) := do
  unless rule.raw.isIdent do return none
  try
    return some (← realizeGlobalConstNoOverload rule.raw)
  catch _ =>
    return none

def deriveListed (rules : Array Term) : TacticM (Option Term) := do
  if rules.isEmpty then return none
  let provided ← withMainContext do
    Candidate.allAt (← instantiateMVars (← (← getMainGoal).getType))
  for rule in rules do
    if let some name ← listedName? rule then
      let environment ← getEnv
      let template := Core.Rules.isRegistered environment name
      Ch.Registry.Reads.record `decompose.cells .anonymous fun _ =>
        Core.Decompose.Select.selectionCells environment .anonymous
      Ch.Registry.Reads.record `template.declaration name fun _ =>
        if template then #[(name, 0)] else #[]
      if template || Core.Decompose.Select.isRule environment name ||
          provided.any (·.declaration == name) then continue
    let name :=
      if rule.raw.isIdent then rule.raw.getId else .mkSimple (toString rule.raw.prettyPrint)
    let goal ← getMainGoal
    let goalType ← if ← Observer.isActive then
        goal.withContext do instantiateMVars (← goal.getType)
      else pure (mkConst `Unit)
    if let .done true ← Bracket.attemptCandidate goal name
        (attemptTactic (← `(tactic| exact $rule)) false) then
      if ← Observer.isActive then
        Observer.recordSelection "derive_using" (← Term.getDeclName?) goal goalType name #[name]
      return some rule
    let arms := mkIdent `phrase_eval
    let evaluated ← `(tactic| (
      have listed := $rule
      first
        | (simp only [$arms:ident, RePPL.Ch.Syntax.Core.Var.get] at listed
           try simp only [$arms:ident, RePPL.Ch.Syntax.Core.Var.get]
           exact listed)
        | (simp only [$arms:ident, RePPL.Ch.Syntax.Core.Var.get]
           exact listed)))
    if let .done true ← Bracket.attemptCandidate goal name
        (attemptTactic evaluated false) then
      if ← Observer.isActive then
        Observer.recordSelection "derive_using" (← Term.getDeclName?) goal goalType name #[name]
      return some rule
  return none

abbrev CandidateSet := Array Name × Array (Name × Core.Rules.Band × Nat) ×
  Array (Array (Name × Core.Rules.Band × Nat)) ×
  Array Core.Decompose.Select.BridgeAttempt × Array Candidate.Descriptor

def candidateSelections (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun) (site : Expr) :
    TacticM (CandidateSet × Array Core.Decompose.Select.RuleSelection) := do
  let env ← getEnv
  let provided ← Candidate.allAt site
  let bridges ← Core.Decompose.Select.bridges site
  let registered ← if let some key ← Core.Rules.requestKey? site then do
    let found := Core.Rules.registrationsWithBandFor env key
    Ch.Registry.Reads.record `template key fun _ => found.map fun (name, _, priority) => (name, priority)
    pure (found.filter fun (name, _, _) => !bridges.any (·.bridge.declaration == name))
  else pure #[]
  let (selected, verdicts) ← Core.Decompose.Select.selectionsChecked site
  let selections := selected.flatten
  let stages := selected.map (·.map fun chosen => (chosen.declaration, chosen.band, chosen.rank))
  unless verdicts.isEmpty do
    let shown ← Request.unfoldReconstructedIn site
    for (rule, verdict) in verdicts do
      let (admitted, reason) := match verdict with
        | .admit reason => (true, reason)
        | .refuse reason => (false, reason)
      run.modify fun state => { state with
        trace := state.trace.push
          { register := .ans, event := .precheck admitted, site := shown, declaration := none,
            note := some m!"`{rule}`: {reason}" } }
  let composition := stages.map (·.filter fun (name, _, _) =>
    !registered.any (·.1 == name))
  let listed := (← rules.filterMapM listedName?).filter fun name =>
    registered.any (·.1 == name) || composition.any (·.any (·.1 == name)) ||
      bridges.any (·.bridge.declaration == name) || provided.any (·.declaration == name)
  let provided := provided.filter fun candidate =>
    listed.contains candidate.declaration ||
      (!only && listed.isEmpty && candidate.strategy == .template)
  if only then return ((listed, #[], #[], #[], provided), selections)
  return ((listed, registered.filter fun (name, _, _) =>
      !listed.contains name && !provided.any (·.declaration == name),
    (composition.map (·.filter fun (name, _, _) => !listed.contains name)).filter (!·.isEmpty),
    bridges, provided), selections)

def candidatesAt (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun) (site : Expr) :
    TacticM CandidateSet :=
  return (← candidateSelections rules only run site).1

/-- Explain an unresolved choice between inference rules in a recorded search
selection. `selection.tied` lists rules at the same priority that close the
same amount of the goal. The diagnostic names the goal and shows how to pin
one rule with `derive using` or order the registrations by priority. This
function constructs the message, and its caller decides whether to reject the
ambiguous derivation. -/
def tieError (selection : Trace.Selection) : TacticM MessageData := do
  let subject ← selection.goal.withContext
    do addMessageContext m!"{← Trace.siteSubject selection.site}"
  let tied ← selection.tied.toList.mapM unresolveNameGlobal
  let names := MessageData.joinSep (tied.map fun name => m!"`{name}`") ", "
  let head := "derive"
  let pins := MessageData.joinSep (tied.map fun name => m!"`{head} using [{name}]`") " or "
  let cells := Core.Decompose.Registry.cellExtension.getState (← getEnv)
  let order := if selection.tied.all fun name =>
      cells.any fun cell => cell.declaration == name && cell.status == .rule then
    "`@[decompose c k (rank := r)]`" else "`@[algorithm p]`"
  return m!"derive: the goal determined {names} at one priority, and each closes as \
    much as the others; {pins} pins one, or {order} orders them, at{indentD subject}"

/-- What running one candidate within the search budget came to. -/
inductive Budgeted (α : Type) where
  /-- It ran to its end, with this value. -/
  | ran (value : α)
  /-- It ran past its share of the budget, `slice` heartbeats, and was undone.
  The budget itself had more left. `within` is the candidate that was running at
  one of its premises then, if one was. -/
  | sliced (slice : Nat) (within : Option Name)
  /-- It ran past what was left of the budget, and was undone. -/
  | overran
  /-- The budget was spent before it started. -/
  | unstarted

/-- Run `x`, one candidate, within the run's search budget (`searchLimit`)
and, with `share`, its share of it (`slice`), the derivations of its premises
included. The share is the same at every depth: a candidate takes at most
`slice`, and at most what the budget has left. Only the outermost call that sets
a limit catches running past it, so a candidate inside another's premises runs
within what the outer one has left, and running past that undoes the outer one.
While the share binds, it marks the limit (`Bracket.shareKey`), so that it bounds
the candidates' own work too. A cut at the share is counted in the run.
Running past what the budget has left records `spender` as the candidate that
spent it, and that, or finding the budget spent, marks the run's pass as out
of it (`Spent.exhausted`). -/
def withSearchBudget {α : Type} (run : IO.Ref DeriveRun) (spender : Name) (x : TacticM α)
    (share : Bool := true) : TacticM (Budgeted α) := do
  let state ← run.get
  if state.searchLimit == 0 then return .ran (← x)
  let checked := do
    let value ← x
    Core.checkMaxHeartbeats "derive"
    return value
  let context ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let shared := state.searchLimit - (now - state.searchStart)
  if shared < 1000 then
    run.modify fun state => { state with spent.exhausted := true }
    return .unstarted
  let bound := if !share || state.slice == 0 then shared else min state.slice shared
  if context.maxHeartbeats != 0 &&
      context.maxHeartbeats - (now - context.initHeartbeats) ≤ bound then
    return .ran (← tryCatchRuntimeEx checked fun error => do
      if error.isMaxHeartbeat then
        run.modify fun state => { state with spent.cutWithin := some spender }
      throw error)
  let saved ← saveState
  let cut := bound < shared
  run.modify fun state => { state with spent.cutWithin := none }
  tryCatchRuntimeEx
    (.ran <$> mapCoreM
      (fun x =>
        withReader (fun context => { context with
            initHeartbeats := now, maxHeartbeats := bound,
            options := context.options.insert Bracket.shareKey (.ofBool cut) })
          x)
      checked)
    fun error => do
      unless error.isMaxHeartbeat do throw error
      saved.restore
      let within := (← run.get).spent.cutWithin
      run.modify fun state => { state with spent.cutWithin := none }
      if cut then
        run.modify fun state => { state with spent.cuts := state.spent.cuts + 1 }
        return .sliced bound within
      run.modify fun state => { state with
        spent.searchSpentBy := state.spent.searchSpentBy <|> some spender
        spent.exhausted := true }
      return .overran

abbrev SizeCount := Core.SyntaxAnalysis.Budget

def phraseNodes (count : IO.Ref SizeCount) (phrase : Expr) : MetaM Nat := do
  Core.SyntaxAnalysis.budgetNodes (← Core.SyntaxAnalysis.currentState) count phrase

/-- The syntax nodes of the phrases among a term's arguments, and among the
arguments of those that are not phrases (`phraseNodes`). -/
partial def argumentNodes (count : IO.Ref SizeCount) (term : Expr) : MetaM Nat := do
  let mut size := 0
  for argument in term.consumeMData.getAppArgs do
    if (← whnfR (← inferType argument)).isAppOf ``Ch.Syntax.Core.Phrase then
      size := size + (← phraseNodes count argument)
    else if argument.consumeMData.isApp then
      size := size + (← argumentNodes count argument)
  return size

/-- The syntax nodes of the programs a goal's type names, past its binders. -/
def typeNodes (count : IO.Ref SizeCount) (type : Expr) : MetaM Nat :=
  forallTelescope type fun _ body => argumentNodes count body

/-- A request's size: the syntax nodes of the programs its goals name
(`phraseNodes`), each named program's body counted once across them. -/
def requestSize (goals : List MVarId) : MetaM Nat := RePPL.Meta.Invocation.withinRun do
  let count ← IO.mkRef {}
  goals.foldlM (init := 0) fun size goal => goal.withContext do
    return size + (← typeNodes count (← instantiateMVars (← goal.getType)))

/-- The size of a request whose goal has type `type` (`requestSize`). -/
def typeSize (type : Expr) : MetaM Nat := RePPL.Meta.Invocation.withinRun do
  typeNodes (← IO.mkRef {}) type

/-- The option a `request` sets on its declaration when it lifts `maxHeartbeats`
to cover its line: the request's size (`requestSize`). -/
def liftedSizeKey : Name := Core.Tactic.Account.liftedSizeKey

/-- A request's line, in heartbeats: `reppl.derive.baseHeartbeats`, and
`reppl.derive.nodeHeartbeats` for each syntax node of its programs. -/
def requestLine (options : Options) (size : Nat) : Nat :=
  (Core.Tactic.Options.reppl.derive.baseHeartbeats.get options +
    Core.Tactic.Options.reppl.derive.nodeHeartbeats.get options * size) * 1000

/-- The heartbeats a `derive` run's search may take, those of them it takes on
an account of its own, and where they come from:
`reppl.derive.searchHeartbeats` when it is set, and otherwise the line
(`requestLine`) for the programs its goals name, within what the enclosing limit
leaves. Within a `request` that raised `maxHeartbeats` by its line, a run takes
the line, keeping half of the limit it raised for the rest of the declaration.
Where a step before the run restated the request at a larger program, as
`marginalize` does, the line is that program's, and the run takes what it
exceeds the request's by on its own account (`Account.onOwnAccount`): the
declaration was raised for the program as asked. Elsewhere a run takes at most
half of what remains of `maxHeartbeats` when it starts. A run inside another
takes no budget of its own, so it shares the outer run's: 0. -/
def runSearchLimit : TacticM (Nat × Nat × MessageData) := do
  let options ← getOptions
  if (options.get? Bracket.timeoutRunKey : Option Nat).isSome then return (0, 0, m!"")
  let option := Core.Tactic.Options.reppl.derive.searchHeartbeats.get options * 1000
  if option != 0 then return (option, 0, m!"`reppl.derive.searchHeartbeats`")
  let context ← readThe Core.Context
  let remaining := context.maxHeartbeats - ((← IO.getNumHeartbeats) - context.initHeartbeats)
  let lifted? : Option Nat := options.get? liftedSizeKey
  let stated ← try requestSize (← getGoals) catch _ => pure 0
  let size := match lifted? with
    | some lifted => max lifted stated
    | none => stated
  let line := requestLine options size
  if context.maxHeartbeats == 0 then return (line, 0, m!"the line for {size} nodes")
  let (own, room) := match lifted? with
    | some lifted =>
        let raised := requestLine options lifted
        (line - raised, remaining + (line - raised) - (context.maxHeartbeats - raised) / 2)
    | none => (0, remaining / 2)
  if line ≤ room then return (line, own, m!"the line for {size} nodes")
  let within := match lifted? with
    | some _ => "what the raised `maxHeartbeats` leaves"
    | none => "half of what remains of `maxHeartbeats`"
  return (max 1 room, own, m!"{within}, below the line for {size} nodes")

def settleWithinBudget (run : IO.Ref DeriveRun) (goal : MVarId) (equivalence : Name)
    (holes : List MVarId) : TacticM (List MVarId × Option Refute.RefutedAgreement) := do
  let saved ← saveState
  let exhausted (text : MessageData) : TacticM (List MVarId × Option Refute.RefutedAgreement) := do
    if let [hole] := holes then
      Trace.recordUnresolved hole { kind := .resourceLimit, text }
    return (holes, none)
  tryCatchRuntimeEx (do
      match ← withSearchBudget run equivalence (Refute.settleAgreement goal equivalence holes)
          (share := false) with
      | .ran settled => return settled
      | _ => exhausted m!"deciding the agreement ran past the search budget") fun error => do
        if !error.isRuntime then throw error
        saved.restore
        Bracket.noteResource
        exhausted m!"deciding the agreement ran past the search budget"

def holeReason? (refusals : Array (MVarId × MessageData)) (hole : MVarId) :
    TacticM (Option MessageData) := do
  if let some explanation ← Core.Tactic.SiteFold.siteFoldExplanation? refusals hole then return explanation
  if let some explanation ← Continuous.deliveryHoleExplanation hole then return explanation
  if let some explanation ← Continuous.answerHoleExplanation hole then return explanation
  Trace.holeExplanation? hole

def closedProposition (goal : MVarId) : MetaM Bool := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  return !type.hasExprMVar && (← isProp type)

def openRequest (goal : MVarId) : MetaM Bool :=
  goal.withContext do return (← Core.Rules.requestKey? (← instantiateMVars (← goal.getType))).isSome

def mustAnswer (goal : MVarId) : MetaM Bool := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  if let some key ← Core.Rules.requestKey? type then
    return !Core.Rules.obligationAttribute.hasTag (← getEnv) key
  return (← Trace.densityExplanation? type).isSome

partial def premiseReason (run : DeriveRun) (goal : MVarId) : TacticM MessageData :=
  goal.withContext do
    if let some selection := run.selections.find? fun selection =>
        selection.goal == goal && selection.kept.isNone then
      return ← selection.reason
    let holes ← getMVarsNoDelayed (.mvar goal)
    if holes.contains goal then
      let reason := (← holeReason? run.refusals goal).getD
        m!"no registered template matches it, and no step of `derive` applies"
      return m!"{reason}{← Assume.scopeLine goal}"
    let waited ← match ← holes.findM? (mustAnswer ·) with
      | some hole => pure (some hole)
      | none => holes.findM? (openRequest ·)
    if let some hole := waited then
      if ← openRequest hole then
        let shown ← hole.withContext
          do addMessageContext (indentExpr (← instantiateMVars (← hole.getType)))
        return m!"`derive` reduced it to:{shown}\n{← premiseReason run hole}"
      if let some reason ← holeReason? run.refusals hole then
        return m!"{reason}{← Assume.scopeLine goal}"
    if let some first ← holes.findM? fun hole => return !(← closedProposition hole) then
      if let some reason ← holeReason? run.refusals first then
        return m!"{reason}{← Assume.scopeLine goal}"
      let type ← first.withContext do instantiateMVars (← first.getType)
      let subject ← first.withContext do addMessageContext (indentExpr (← Trace.siteSubject type))
      return m!"no registered template matches it, and `derive` answers it only in part: no \
      step applies to{subject}{← Assume.scopeLine goal}"
    let outer := (← goal.getDecl).lctx
    let mut residuals := m!""
    for hole in holes do
      residuals := residuals ++ (← hole.withContext do
        let introduced := (← getLCtx).foldl (init := #[]) fun introduced declaration =>
          if outer.contains declaration.fvarId || declaration.isImplementationDetail then
            introduced
          else introduced.push declaration.toExpr
        let residual ← mkForallFVars introduced (← instantiateMVars (← hole.getType))
        addMessageContext (indentExpr residual))
    return m!"`derive` reduced it to:{residuals}{← Assume.scopeLine goal}"

def firstOpen (run : IO.Ref DeriveRun) (opened : Array MVarId) :
    TacticM (Option Trace.Obstruction) := do
  for premise in opened do
    if (← run.get).skipped.contains premise then continue
    unless (← instantiateMVars (.mvar premise)).hasExprMVar do continue
    let role := match ← premise.getTag with
      | .str _ role => Name.mkSimple role
      | tag => tag
    let state := { (← run.get) with trace := #[] }
    let (type, reason) ← premise.withContext do
      return (← addMessageContext m!"{← instantiateMVars (← premise.getType)}",
        ← addMessageContext (.ofLazyM (Trace.runTacticReading (premiseReason state premise))))
    return some (.premise role type reason)
  return none

def reducesAgreement (template : Name) (opened : Array MVarId) (left : List MVarId) :
    MetaM Bool := do
  if (Core.Rules.agreementEquivalence? (← getEnv) template).isNone then return false
  let some agreement := opened.back? | return false
  let last ← forallTelescope (← getConstInfo template).type fun binders _ => do
    let some binder := binders.back? | return Name.anonymous
    return (← binder.fvarId!.getDecl).userName.eraseMacroScopes
  let role := match ← agreement.getTag with
    | .str _ role => Name.mkSimple role
    | tag => tag
  unless role == last do
    throwError "derive: `{template}` opened `{role}` last, not its agreement `{last}`"
  for premise in opened.pop do
    if (← instantiateMVars (.mvar premise)).hasExprMVar then
      return false
  let value ← instantiateMVars (.mvar agreement)
  left.allM fun hole => hole.withContext do
    unless hole == agreement || (value.findMVar? (· == hole)).isSome do
      return false
    let type ← instantiateMVars (← hole.getType)
    unless ← isProp type do
      return false
    return (← getMVars type).all left.contains

def densityTransports : Array Name :=
  #[``Exact.Plan.transportDerivative, ``Exact.Plan.transportReference,
    ``Exact.Plan.DeliverableAt.transport, ``Density.Request.derivativeOfRewrite,
    ``Density.Request.derivativeRetyped, ``Density.Request.referenceRetyped]

def readThroughTransports (goal : MVarId) : MetaM MVarId := do
  let target ← instantiateMVars (← goal.getType)
  let certificates := (Density.Registry.summaries (← getEnv)).filterMap fun entry =>
    if entry.kind == .certificate then some entry.declName else none
  let readable := NameSet.ofArray
    ((densityTransports ++ certificates).push Density.quotientCertificate |>.push Density.sameCertificate)
  let reads (expression : Expr) :=
    match expression.getAppFn with
    | .const name _ => readable.contains name
    | _ => false
  unless Bracket.hasSubtermWhere reads target do return goal
  let mut read := target
  for _ in [0:8] do
    let next ← Meta.transform read (post := fun e => do
        let .const name _ := e.getAppFn | return .continue
        let some info ← getProjectionFnInfo? name | return .continue
        let arguments := e.getAppArgs
        let some moved := arguments[info.numParams]? | return .continue
        unless reads moved do
          return .continue
        let some field ← Meta.project? moved info.i | return .continue
        return .done (mkAppN field (arguments.extract (info.numParams + 1) arguments.size)))
    if next == read then break
    read := next
  if read == target then return goal
  Bracket.setTarget goal read

def sameProgram (stated program : Expr) : MetaM Bool := do
  let saved ← saveState
  match ← Match.matchTerms `hypothesis stated program with
  | .ok none => return true
  | .ok (some restated) =>
      if restated.definitional then return true
      saved.restore
      return false
  | .error _ =>
      saved.restore
      return false

def interpretationHypothesis? (goal : MVarId) : MetaM (Option Expr) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let safety ← Density.Registry.safeGoal? target
  if safety.isNone && (target.hasMVar || !(← isProp target)) then
    let some semantic ← Density.Registry.semanticHead? target | return none
    unless semantic.side == .law && !semantic.kernel do
      return none
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let saved ← saveState
    let held ← instantiateMVars declaration.type
    if ← withReducible (isDefEq held target) then return some declaration.toExpr
    saved.restore
    let some (program, region) := safety | continue
    let everywhere ← if let some (stated, statedRegion) ← Density.Registry.safeGoal? held then
        pure (if ← Density.Registry.isUniv statedRegion then
          some (stated, declaration.toExpr) else none)
      else if let some reading ← Density.Registry.semanticHead? held then
        if reading.head == ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation && !reading.kernel then
          pure (some (reading.program, ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.safe
            #[declaration.toExpr]))
        else pure none
      else pure none
    if let some (stated, proof) := everywhere then
      if ← sameProgram stated program then
        let evidence ← Density.Registry.safeOn proof program region
        if ← withTransparency .default (isDefEq (← inferType evidence) target) then
          return some evidence
      saved.restore
  return none


def withBridgeAttempt {α : Type} (run : IO.Ref DeriveRun)
    (goal : Option (Core.Decompose.Registry.CellKey × Expr)) (action : TacticM α) : TacticM α := do
  let some goal := goal | action
  let path := (← run.get).bridgePath
  run.modify fun state => { state with bridgePath := path.push goal }
  try action
  finally run.modify fun state => { state with bridgePath := path }

def onBridgePath (run : IO.Ref DeriveRun) (goal : Core.Decompose.Registry.CellKey × Expr) :
    TacticM Bool := do
  let program ← instantiateMVars goal.2
  (← run.get).bridgePath.anyM fun (key, entered) => do
    if key != goal.1 then return false
    return (← Core.Decompose.Registry.weakeningDepth? program
      (← instantiateMVars entered)).isSome

def bridgeGoalAt? (template : Name) (site : Expr) : MetaM
    (Option (Core.Decompose.Registry.CellKey × Expr)) := do
  let some bridge := (Core.Decompose.Registry.bridgeExtension.getState (← getEnv)).find?
      (·.declaration == template) | return none
  let some (request, program) ← Core.Decompose.Descriptor.answerParts? site | return none
  let some key := (← Core.Decompose.Descriptor.describe request).key? | return none
  unless key == bridge.target do return none
  return some (key, ← instantiateMVars program)

def bridgePremisesOnPath (run : IO.Ref DeriveRun) (template : Name)
    (premises : Array MVarId) : TacticM Bool := do
  if (← run.get).bridgePath.isEmpty then return false
  unless Core.Decompose.Registry.isBridge (← getEnv) template do return false
  premises.anyM fun premise => premise.withContext do
    if ← premise.isAssigned then return false
    forallTelescopeReducing (← instantiateMVars (← premise.getType)) fun _ type => do
      let some (request, program) ← Core.Decompose.Descriptor.answerParts? type | return false
      let some key := (← Core.Decompose.Descriptor.describe request).key? | return false
      onBridgePath run (key, program)

def withCompositionAttempt {α : Type} (run : IO.Ref DeriveRun) (template : Name) (site : Expr)
    (action : TacticM α) : TacticM α := do
  unless Core.Decompose.Select.isRule (← getEnv) template do return ← action
  let active := (← run.get).activeComposition
  run.modify fun state => { state with activeComposition := active.push (template, site) }
  try action
  finally run.modify fun state => { state with activeComposition := active }

def accepted (run : IO.Ref DeriveRun) (cuts misses : Nat) (frame : Array MVarId) (goal : MVarId)
    (type : Expr) (below : List MVarId) : TacticM (List MVarId) := do
  goal.accountFor type below `RePPL.Inference.Derive.deriveGoals
  goal.keepsFrame frame `RePPL.Inference.Derive.deriveGoals
  if (← run.get).spent.cuts != cuts || (← Bracket.resourceCount) != misses then
    run.modify fun state => { state with undecided := state.undecided.push (goal, type) }
  return below

/-- Whether a strict pass defers the answer just found at a goal: a candidate
tried before it at the goal was cut at its share (`cuts` counts the cuts before
the goal's first candidate), so the answer stands below a candidate that a
larger share might let through. A deferred goal is undone to `saved` and
`before` and stays open, and the run counts it, so the pass is repeated at a
larger share. A run without shares, and a lenient pass, defer nothing. -/
def deferred (run : IO.Ref DeriveRun) (cuts : Nat) (saved : Tactic.SavedState)
    (before : DeriveRun) : TacticM Bool := do
  let state ← run.get
  if state.slice == 0 || state.lenient || state.spent.cuts == cuts then return false
  saved.restore
  carry run before
  run.modify fun state => { state with spent.deferrals := state.spent.deferrals + 1 }
  return true

structure TemplateRecipe where
  declaration : Name
  rank : Nat
  band : Core.Rules.Band := .registered
  descriptor : Option Candidate.Descriptor := none
  selected : Option Core.Decompose.Select.GoalView := none
  reading : Option Core.Decompose.Select.RuleSelection := none
  checkBridge : Bool := false
  checkComposition : Bool := true

mutual

partial def deriveGoals (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goals : List MVarId) : TacticM (List MVarId) := do
  let mut open_ : Array MVarId := #[]
  for goal in goals do
    if ← goal.isAssigned then continue
    if (← run.get).abortAtHole && !open_.isEmpty then
      run.modify fun state => { state with skipped := state.skipped.push goal }
      open_ := open_.push goal
      continue
    if (← run.get).steps ≥ Trace.deriveStepBound then
      open_ := open_.push goal
      continue
    run.modify fun state => { state with spent.steps := state.steps + 1 }
    let goal ← timedStrategy `transports <| readThroughTransports goal
    let site ← goal.withContext do instantiateMVars (← goal.getType)
    let shown ← timedStrategy `shown <| goal.withContext do Request.unfoldReconstructedIn site
    if let some (_, inner) ← timedStrategy `hypothetical <| Assume.introHypothetical? goal then
      open_ := open_ ++ (← deriveGoals rules only run [inner]).toArray
      continue
    if let some held ← timedStrategy `hypothesis <| interpretationHypothesis? goal then
      goal.assignChecked held
      run.modify fun state =>
        { state with
          trace := state.trace.push
            { register := .construct, event := .closed, site := shown, declaration := none } }
      continue
    if let some (witness, name) ← timedStrategy `finite <| Core.Rules.referenceFinite? goal then
      goal.assignChecked witness
      run.modify fun state =>
        { state with
          trace := state.trace.push
            { register := .construct, event := .closed, site := shown, declaration := some name } }
      continue
    if let some kept ← keptSite? run site then
      if let some name ← keptInterpretation? kept then
        let value ← inlineKept (mkConst name)
        goal.assignChecked value
        run.modify fun state =>
          { state with
            reused := state.reused.push (value, name)
            trace := state.trace.push { register := .construct,
                                        event := .closed,
                                        site := shown,
                                        declaration := some name } }
        continue
      run.modify fun state =>
        { state with interpretations := state.interpretations.push (kept, goal) }
    let trial ← timedStrategy `foldTrial <| goal.withContext do Core.Tactic.SiteFold.siteFoldTrial goal site only
    let saved ← saveState
    let before ← run.get
    let cuts := before.spent.cuts
    let misses ← Bracket.resourceCount
    let frame ← if Core.Tactic.Options.reppl.derive.boundary.get (← getOptions) then
        getMVarsNoDelayed site
      else pure #[]
    setGoals [goal]
    let listed ← timedStrategy `listed <| deriveListed rules
    if listed.isNone then
      if let some (assumed, opened) ← timedStrategy `assume <| Assume.assume? goal then
        run.modify fun state =>
          { state with
            trace := state.trace.push
              { register := .ans, event := .assumed assumed.userName, site := shown,
                declaration := none } }
        let opened ← opened.filterM fun hole => do
          return (← Cut.closeDefault (.mvar hole) .default) matches .none | .refused _
        open_ := open_ ++ (← deriveGoals rules only run (← accepted run cuts misses frame goal site opened)).toArray
        continue
      let discovered ← if rules.isEmpty then pure none
        else some <$> goal.withContext (candidateSelections rules only run site)
      let candidates := discovered.map (·.1)
      let selections := (discovered.map (·.2)).getD #[]
      let pinned := candidates.any (!·.1.isEmpty)
      if pinned then
        if let some below ← timedStrategy `select <| selectStrategy rules only run goal site candidates (selections := selections) then
          if ← deferred run cuts saved before then open_ := open_.push goal
          else open_ := open_ ++ (← accepted run cuts misses frame goal site below).toArray
          continue
      if let some below ← timedStrategy `candidate <| candidateStrategy rules only run goal site .exploit then
        if ← deferred run cuts saved before then open_ := open_.push goal
        else open_ := open_ ++ (← accepted run cuts misses frame goal site below).toArray
        continue
      let planned ← goal.withContext do
        let some (request, _) ← Core.Decompose.Descriptor.answerParts? site | pure false
        let request ← Continuous.planRequest request
        return (Continuous.requestPlan? (← getEnv) request.getAppFn.constName).isSome
      if let some below ← timedStrategy `rewrite <| rewriteStrategy rules only run goal site
          (fun program eligible => Core.Decompose.Select.rewritesAt program fun rewrite =>
            eligible rewrite && !(planned && rewrite.kind == .realize)) then
        if ← deferred run cuts saved before then open_ := open_.push goal
        else open_ := open_ ++ (← accepted run cuts misses frame goal site below).toArray
        continue
      if !pinned then
        if let some below ← timedStrategy `select <| selectStrategy rules only run goal site candidates (selections := selections) then
          if ← deferred run cuts saved before then open_ := open_.push goal
          else open_ := open_ ++ (← accepted run cuts misses frame goal site below).toArray
          continue
      if let some cited ← timedStrategy `cite <| citeCallee only run goal site then
        if ← deferred run cuts saved before then
          open_ := open_.push goal
          continue
        open_ := open_ ++ (← deriveGoals rules only run (← accepted run cuts misses frame goal site cited)).toArray
        continue
      setGoals [goal]
    let step ← if only then `(tactic| deriveStep only) else `(tactic| deriveStep)
    let fired ← match listed with
      | some rule => pure (some (some rule))
      | none => do pure (if ← timedStrategy `step <| attemptTactic step true then some none else none)
    match fired with
    | none =>
        if let some below ← timedStrategy `rewrite <| rewriteStrategy rules only run goal site
            (Core.Decompose.Select.rewritesAt · ·) (delivery := true) then
          if ← deferred run cuts saved before then open_ := open_.push goal
          else open_ := open_ ++ (← accepted run cuts misses frame goal site below).toArray
        else if let some below ← timedStrategy `shape <| shapeStrategy rules only run goal site then
          if ← deferred run cuts saved before then open_ := open_.push goal
          else open_ := open_ ++ (← accepted run cuts misses frame goal site below).toArray
        else open_ := open_.push goal
    | some listed =>
        if ← deferred run cuts saved before then
          open_ := open_.push goal
          continue
        let subgoals ← timedStrategy `accepted <| accepted run cuts misses frame goal site (← getGoals)
        let value ← Trace.assignedTerm goal
        let listedName ← listed.mapM listedName?
        let entries ← timedStrategy `entries <| goal.withContext do Trace.stepEntries shown value listedName
        run.modify fun state =>
          { state with
            trace := state.trace ++ entries
            fired :=
              match listed with
              | some rule =>
                  if state.fired.contains rule then state.fired else state.fired.push rule
              | none => state.fired }
        let below ← deriveGoals rules only run subgoals
        if trial && value.isAppOf ``PSum.inr then
          if let some refusal ← below.findSomeM? fun hole => Core.Tactic.SiteFold.siteFoldRefusal? hole then
            saved.restore
            carry run { before with refusals := before.refusals.push (goal, refusal) }
            open_ := open_.push goal
            continue
        open_ := open_ ++ below.toArray
  return open_.toList

partial def citeCallee (only : Bool) (run : IO.Ref DeriveRun) (goal : MVarId) (site : Expr) :
    TacticM (Option (List MVarId)) := do
  if only then return none
  let some (program, region, callee) ← goal.withContext (Continuous.calleeSite? site) | return none
  let cite (fact : Density.Registry.CalleeFact) : TacticM Bool := do
    setGoals [goal]
    unless ← goal.withContext
        (Continuous.closeRegisteredSafe program region (some #[fact.aux])) do
      return false
    let shown ← goal.withContext do Request.unfoldReconstructedIn site
    run.modify fun state => { state with
      trace := state.trace.push
        { register := .prf, event := .closed, site := shown, declaration := some fact.aux } }
    return true
  let enclosing ← Term.getDeclName?
  if let some fact := (Density.Registry.calleeFact? (← getEnv) callee).filter (some ·.aux != enclosing) then
    unless ← cite fact do
      return none
    return some (← getGoals)
  let spent := (← run.get).spent
  if spent.refused.contains callee || spent.active.contains callee ||
      spent.steps ≥ Trace.deriveStepBound then
    return none
  let saved ← saveState
  let before ← run.get
  run.modify fun state => { state with
    abortAtHole := true
    spent := { spent with
      steps := spent.steps + 1, nested := spent.nested + 1, active := spent.active.push callee } }
  let cited ← withSearchBudget run (callee.getAppFn.constName?.getD .anonymous) <| try
      let nested ← withLCtx {} {} do
        mkFreshExprSyntheticOpaqueMVar (← Density.Registry.safeEverywhere callee)
      let holes ← deriveGoals #[] only run [nested.mvarId!]
      let value ← instantiateMVars nested
      if !holes.isEmpty || value.hasExprMVar || value.hasLevelParam then
        pure false
      else
        let now ← run.get
        let record := (now.trace.extract before.trace.size now.trace.size).filterMap
          fun (entry : Trace.TraceEntry) => entry.declaration
        let exported := !((← Term.getDeclName?).any isPrivateName)
        let aux ← withExporting (isExporting := exported) <|
          mkAuxLemma [] (← instantiateMVars (← inferType nested)) value
            (kind? := `_callee) (cache := false)
        modifyEnv (Density.Registry.calleeFacts.modifyState · (·.push { callee, aux, record }))
        run.modify fun state => { state with
          abortAtHole := before.abortAtHole
          interpretations := before.interpretations, reused := before.reused }
        cite { callee, aux, record }
    catch error =>
      Core.Tactic.LoadFault.rethrowLoadFault error
      pure false
    finally run.modify fun state => { state with
      spent.active := state.spent.active.erase callee }
  if cited matches .ran true then
    return some (← getGoals)
  saved.restore
  carry run before
  run.modify fun state => { state with spent.refused := state.spent.refused.push callee }
  return none

partial def rewriteAttempt (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site program : Expr) (rewrite : Core.Decompose.Registry.LawRewrite) :
    TacticM (Except (Option MessageData) Unit) := do
  let opened : Bracket.Candidate (Except (Option MessageData) (List MVarId)) ←
      Bracket.attemptCandidate goal rewrite.declaration <| try goal.withContext do
      let (proof, rewritten) ← match ← rewriteProof? rewrite program with
        | .ok found => pure found
        | .error note => return .error note
      if let some note ← rewriteProgress? rewrite program rewritten then
        return .error (some note)
      if let some (_, reading, adapter) ← deliveryRewriteSource? site then
        let transport ← mkConstWithFreshMVarLevels adapter
        let (arguments, _, moved) ← forallMetaTelescope (← inferType transport)
        unless ← isDefEq moved (← goal.getType) do return .error none
        let #[refines, source, delivery] := arguments.extract (arguments.size - 3) arguments.size
          | return .error none
        unless ← isDefEq (← inferType refines) (← inferType proof) do return .error none
        refines.mvarId!.assignChecked proof
        if ← source.mvarId!.isAssigned then
          unless ← isDefEq source reading do return .error none
        else source.mvarId!.assignChecked reading
        let fresh ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType delivery))
        delivery.mvarId!.assignChecked fresh
        goal.assignChecked (← instantiateMVars (mkAppN transport arguments))
        return .ok [fresh.mvarId!]
      let transport ← mkConstWithFreshMVarLevels ``Core.Answer.ofLawRefines
      let (arguments, _, moved) ← forallMetaTelescope (← inferType transport)
      let #[_, _, _, _, _, target, refines, safe, answer] := arguments | return .error none
      unless ← isDefEq moved (← goal.getType) do return .error none
      unless ← isDefEq target rewritten do return .error none
      unless ← isDefEq (← inferType refines) (← inferType proof) do return .error none
      refines.mvarId!.assignChecked proof
      let opened ← [safe, answer].mapM fun hole => do
        let fresh ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType hole))
        hole.mvarId!.assignChecked fresh
        return fresh.mvarId!
      goal.assignChecked (← instantiateMVars (mkAppN transport arguments))
      return .ok opened
    catch error =>
      Core.Tactic.LoadFault.rethrowLoadFault error
      if error.isRuntime then throw error
      pure (.error none)
  let opened ← match opened with
    | .done (.ok opened) => pure opened
    | .done (.error note) => return .error note
    | .timedOut _ => return .error none
  let shown ← goal.withContext do Request.unfoldReconstructedIn site
  let abortAtHole := (← run.get).abortAtHole
  let rewriting := (← run.get).spent.rewriting
  let withinRewrite := (← run.get).spent.withinRewrite
  run.modify fun state => { state with
    abortAtHole := true
    spent.rewriting := if rewrite.construct.isNone then rewriting.push rewrite.declaration
      else rewriting
    spent.withinRewrite := true
    trace := state.trace.push
      { register := .ans, event := .cut, site := shown, declaration := some rewrite.declaration } }
  let below ← try deriveGoals rules only run opened
    finally run.modify fun state => { state with
      abortAtHole, spent.rewriting := rewriting, spent.withinRewrite := withinRewrite }
  if below.isEmpty then return .ok ()
  let some obstruction ← firstOpen run opened.toArray | return .error none
  return .error (← ({ template := rewrite.declaration, obstruction := some obstruction } :
    Trace.Attempt).clause)

partial def rewriteStrategy (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr)
    (select : Expr → (Core.Decompose.Registry.LawRewrite → Bool) →
      MetaM (Array Core.Decompose.Registry.LawRewrite)) (delivery : Bool := false) :
    TacticM (Option (List MVarId)) := do
  if only then return none
  let program ← goal.withContext do
    if delivery then
      return (← deliveryRewriteSource? site).map (·.1)
    return (← Core.Decompose.Descriptor.answerParts? site).map (·.2)
  let some program := program | return none
  let rewriting := (← run.get).spent.rewriting
  let rewrites ← goal.withContext <| select program
    fun rewrite => rewrite.construct.isSome || !rewriting.contains rewrite.declaration
  let rewrites := orderedRewrites rewrites
  let skipped (rewrite : Core.Decompose.Registry.LawRewrite) (note : MessageData) :
      TacticM Unit := do
    let shown ← goal.withContext do Request.unfoldReconstructedIn site
    run.modify fun state => { state with
      trace := state.trace.push
        { register := .ans, event := .skipped, site := shown,
          declaration := some rewrite.declaration, note := some note } }
  for rewrite in rewrites do
    let saved ← saveState
    let before ← run.get
    let ran ← withSearchBudget run rewrite.declaration <|
      rewriteAttempt rules only run goal site program rewrite
    let outcome ← match ran with
      | .ran outcome => pure outcome
      | .sliced slice within =>
          saved.restore
          carry run before
          skipped rewrite m!"it {← Trace.slicedClause slice within}"
          continue
      | .overran =>
          saved.restore
          carry run before
          skipped rewrite m!"it ran past the search budget"
          return none
      | .unstarted =>
          saved.restore
          carry run before
          return none
    if let .ok () := outcome then return some []
    saved.restore
    carry run before
    if let .error (some note) := outcome then skipped rewrite note
  return none

partial def shapeStrategy (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr) : TacticM (Option (List MVarId)) := do
  if (← run.get).spent.withinRewrite then return none
  rewriteStrategy rules only run goal site (Core.Decompose.Select.shapeRewritesAt · ·)

partial def deriveTemplate (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr) (template : Name) (matched : IO.Ref Bool)
    (selected : Option Core.Decompose.Select.GoalView) :
    TacticM (Bracket.Candidate (Candidate.Outcome (Array MVarId × List MVarId))) :=
  deriveApplication rules only run goal site template
    (fun goal selected => Candidate.templateApplication template goal selected) matched selected

partial def consumeApplication (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr) (template : Name) (application : Cut.TemplateApplication) :
    TacticM (Array MVarId × List MVarId) := do
  let shown ← timedStrategy `select.shown <| goal.withContext do Request.unfoldReconstructedIn site
  run.modify fun state =>
    let trace :=
      if let some law := application.gradeLaw? then
        state.trace.push
          { register := .ans, event := .rule, site := shown, declaration := some law }
      else state.trace
    { state with
      trace := trace.push
        { register := .ans, event := .cut, site := shown, declaration := some template } }
  let (_, empty) ← timedStrategy `select.optional <| Cut.resolveOptional application
  let opened ← application.opened.filterM fun premise =>
    return !(← premise.isAssigned) && !empty.contains premise
  if ← bridgePremisesOnPath run template opened then
    return (opened, opened.toList)
  let waiting := application.pending.filter (opened.contains ·.goal)
  let first := opened.filter fun premise => !waiting.any (·.goal == premise)
  let left ← deriveGoals rules only run first.toList
  return (opened, ← deriveAfter rules only run waiting left)

partial def deriveApplication (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr) (declaration : Name)
    (apply : MVarId → Option Core.Decompose.Select.GoalView →
      TacticM (Option Cut.TemplateApplication)) (matched : IO.Ref Bool)
    (selected : Option Core.Decompose.Select.GoalView) :
    TacticM (Bracket.Candidate (Candidate.Outcome (Array MVarId × List MVarId))) := do
  let application : Except (Option Nat) (Option Cut.TemplateApplication) ←
    try Except.ok <$> (timedStrategy `select.apply <| apply goal selected) catch error =>
      Core.Tactic.LoadFault.rethrowLoadFault error
      unless error.toMessageData.hasTag (· == Cut.candidateBudgetTag) do throw error
      let name ← Cut.templateName (mkConst declaration)
      pure (.error ((← Bracket.recordedTimeout? goal name).getD none))
  let application ← match application with
    | .ok (some application) => pure application
    | .ok none => return .done .inapplicable
    | .error limit => return .timedOut limit
  unless application.parameters.isEmpty do return .done (.parameters application.parameters)
  matched.set true
  return .done (.applied (← consumeApplication rules only run goal site declaration application))

partial def deriveCandidate (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr) (candidate : Candidate.Descriptor) (matched : IO.Ref Bool)
    (selected : Option Core.Decompose.Select.GoalView) :
    TacticM (Bracket.Candidate (Candidate.Outcome (Array MVarId × List MVarId))) :=
  deriveApplication rules only run goal site candidate.declaration candidate.apply matched selected

partial def candidateStrategy (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr) (strategy : Candidate.Strategy) :
    TacticM (Option (List MVarId)) := do
  if only then return none
  let offered ← goal.withContext do Candidate.candidatesAt strategy site
  if offered.isEmpty then return none
  selectStrategy rules only run goal site (some (#[], #[], #[], #[], #[])) offered

partial def deriveAfter (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (waiting : Array Cut.PendingDefault) (left : List MVarId) : TacticM (List MVarId) := do
  let mut waiting := waiting
  let mut left := left
  while !waiting.isEmpty do
    let ready ← waiting.filterM (·.ready)
    let next := if ready.isEmpty then waiting else ready
    waiting := waiting.filter fun pending => !next.any (·.goal == pending.goal)
    for pending in next do
      let goal := pending.goal
      if ← goal.isAssigned then continue
      if (← run.get).abortAtHole && !left.isEmpty then
        run.modify fun state => { state with skipped := state.skipped.push goal }
        left := left ++ [goal]
        continue
      if ← pending.ready then
        let site ← goal.withContext do instantiateMVars (← goal.getType)
        if ← Cut.closePending pending then
          let shown ← goal.withContext do Request.unfoldReconstructedIn site
          let register ← goal.withContext do Trace.registerOf site
          run.modify fun state =>
            { state with
              trace := state.trace.push
                { register, event := .defaulted pending.roles, site := shown, declaration := none } }
          continue
      left := left ++ (← deriveGoals rules only run [goal])
  return left

/-- Try applicable inference rules in priority tiers and retain a successful
application. `goal` identifies the Lean obligation and `site` its request
expression. `rules` lists user-supplied choices, and `only` limits discovery to
those choices. `run` stores the search budget, attempted rules, and evidence.
When `candidates` is absent, the registry supplies user-listed rules,
registered rules, staged compositions, and bridges between request forms.
`offered` adds candidate descriptions, and `selections` retains the goal views
used to select registered composition rules.

Each attempt starts from the saved state and recursively attempts its premises
within the remaining search budget. Tier order first respects discovery
category and composition stage. Within each category or stage, larger numeric
ranks are considered first. A user-listed tier takes the first completion, while ordinary tiers
record equally successful alternatives for ambiguity diagnostics. An
agreement goal may instead retain a rule that reduces it to smaller agreement
obligations. `some holes` reports a retained result with those remaining
obligations (`[]` means closed), while `none` lets the surrounding search try
another strategy. The record includes exhaustion and unresolved choices. It
does not establish completeness of the rule set. -/
partial def selectStrategy (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr)
    (candidates : Option CandidateSet)
    (offered : Array Candidate.Descriptor := #[])
    (selections : Array Core.Decompose.Select.RuleSelection := #[]) :
    TacticM (Option (List MVarId)) := do
  let (found, selections) ← match candidates with
    | some found => pure (found, selections)
    | none => timedStrategy `select.selections <| goal.withContext do candidateSelections rules only run site
  let (listed, registered, composition, bridges, pinned) := found
  let offered := offered ++ pinned
  let strict := (← run.get).mode == .strict
  let eligibility ← IO.mkRef ({} : Candidate.EligibilityCache)
  let scope ← goal.withContext Core.Decompose.Select.ViewScope.capture
  let descriptorView (descriptor : Candidate.Descriptor) : Core.Decompose.Select.GoalView :=
    { scope, original := descriptor.site, target := descriptor.view,
      correspondence := descriptor.correspondence }
  let recipe (declaration : Name) (rank : Nat) (band : Core.Rules.Band := .registered)
      (checkBridge : Bool := false) : TemplateRecipe :=
    let descriptor := offered.find? (·.declaration == declaration)
    let reading := selections.find? (·.declaration == declaration)
    { declaration, rank, band, descriptor, reading, selected := descriptor.map descriptorView, checkBridge }
  let bridgeGoal (template : Name) : TacticM
      (Option (Core.Decompose.Registry.CellKey × Expr)) :=
    match bridges.find? (·.bridge.declaration == template) with
    | some attempt => pure (some attempt.goal)
    | none => goal.withContext do bridgeGoalAt? template site
  let allowed (candidate : TemplateRecipe) : TacticM Bool := goal.withContext do
    if candidate.checkComposition then
      let instantiated ← instantiateMVars site
      for (active, target) in (← run.get).activeComposition do
        if active == candidate.declaration then
          let stated ← instantiateMVars target
          if stated == instantiated ||
              (← Core.Decompose.Select.restatesPrefix stated instantiated) then
            return false
    if candidate.checkBridge then
      if let some target ← bridgeGoal candidate.declaration then
        if ← onBridgePath run target then return false
    if let some descriptor := candidate.descriptor then
      if let some answer ← descriptor.cached eligibility then return answer
      eligibility.modify fun state => { state with checks := state.checks + 1 }
      let answer ← descriptor.check
      Core.checkMaxHeartbeats "derive"
      descriptor.remember eligibility answer
      return answer
    return true
  let byRank (recipes : Array TemplateRecipe) : Array (Array TemplateRecipe) :=
    let ranks := recipes.foldl (init := #[]) fun ranks candidate =>
      let key := (candidate.band.rankOrder, candidate.rank)
      if ranks.contains key then ranks else ranks.push key
    (ranks.qsort fun left right =>
        left.1 > right.1 || (left.1 == right.1 && left.2 > right.2)).map fun (bandOrder, rank) =>
      recipes.filter fun candidate =>
        candidate.band.rankOrder == bandOrder && candidate.rank == rank
  let provided := offered.filterMap fun descriptor =>
    if listed.contains descriptor.declaration then none
    else some ({ declaration := descriptor.declaration, rank := descriptor.rank, descriptor := some descriptor, selected := some (descriptorView descriptor), checkBridge := true, checkComposition := false } : TemplateRecipe)
  let fallback (candidate : TemplateRecipe) := candidate.descriptor.any (·.strategy == .template)
  let listedTier := listed.map fun declaration => recipe declaration 0 .registered true
  let deferred ← goal.withContext do
    selections.filterMapM fun selection => do
      unless selection.construct == ``Ch.Syntax.Core.Phrase.bind do return none
      if ← Cut.needsBindLift selection.declaration (← whnfR selection.form) then return some selection.declaration
      return none
  let stages (lifted : Bool) := composition.flatMap fun stage =>
    byRank (stage.filterMap fun (name, band, rank) =>
      if deferred.contains name == lifted then some (recipe name rank band) else none)
  let tiers := (if listedTier.isEmpty then #[] else #[listedTier]) ++
    byRank (provided.filter (!fallback ·)) ++ stages false ++
    byRank (bridges.map fun attempt => recipe attempt.bridge.declaration attempt.bridge.rank attempt.bridge.band true) ++
    byRank (registered.map (fun (name, band, rank) => recipe name rank band) ++ provided.filter fallback) ++
    stages true
  let mut attempts : Array Trace.Attempt := #[]
  let agreement ← goal.withContext do return (← whnfR site).isAppOf ``Core.Agreement.Answers
  let mut reduced : Option (Name × Tactic.SavedState × DeriveRun × List MVarId) := none
  let mut alsoReduced : Array Name := #[]
  let mut exhausted := false
  let mut index := 0
  for tier in tiers do
    let first := index == 0 && !listedTier.isEmpty
    index := index + 1
    let saved ← saveState
    let before ← run.get
    let start := attempts.size
    let mut closed : Array (Name × Tactic.SavedState × DeriveRun) := #[]
    for candidate in tier do
      if exhausted then break
      saved.restore
      carry run before
      let observing ← Observer.isActive
      if observing then
        Observer.beginAttempt candidate.declaration (← Observer.formatSite goal site)
      let matched ← IO.mkRef false
      let ran ← try
          withSearchBudget run candidate.declaration do
            unless ← timedStrategy (`select.allowed ++ candidate.declaration) <| allowed candidate do return .done .inapplicable
            let selected ← match candidate.reading with
              | some reading =>
                  if reading.original.hasMVar || reading.original.hasLevelMVar ||
                      reading.form.hasMVar || reading.form.hasLevelMVar ||
                      !(← goal.withContext reading.scope.current) then
                    pure none
                  else pure (some reading.view)
              | none => pure candidate.selected
            withCompositionAttempt run candidate.declaration site <|
              withBridgeAttempt run (← bridgeGoal candidate.declaration) <|
                abortingAtHole run (!agreement) <|
                  match candidate.descriptor with
                  | some descriptor => timedStrategy `select.candidate <| deriveCandidate rules only run goal site descriptor matched selected
                  | none => timedStrategy `select.template <| deriveTemplate rules only run goal site candidate.declaration matched selected
        catch error =>
          if observing then Observer.endAttempt false true
          throw error
      let attempt : Trace.Attempt :=
        { template := candidate.declaration, rank := candidate.rank, matched := ← matched.get }
      let result ← match ran with
        | .ran result => pure result
        | .sliced slice within =>
            if observing then Observer.endAttempt false true
            attempts := attempts.push { attempt with obstruction := some (.sliced slice within) }
            continue
        | .overran =>
            if observing then Observer.endAttempt false true
            exhausted := true
            attempts := attempts.push { attempt with obstruction := some .searchOverrun }
            continue
        | .unstarted =>
            if observing then Observer.endAttempt false true
            exhausted := true
            attempts := attempts.push { attempt with
              obstruction := some (.searchSpent (← run.get).spent.searchSpentBy) }
            continue
      let mut closedThis := false
      match result with
      | .timedOut limit =>
          attempts := attempts.push { attempt with obstruction := some (.budget limit) }
      | .done .inapplicable => pure ()
      | .done (.parameters names) =>
          attempts := attempts.push
            { attempt with matched := true, obstruction := some (.parameters names) }
      | .done (.applied (opened, below)) =>
          attempts := attempts.push
            { attempt with matched := true, obstruction := ← firstOpen run opened }
          let left ← below.filterM fun hole => do
            return !(← hole.isAssigned) || (← instantiateMVars (.mvar hole)).hasExprMVar
          if left.isEmpty then
            closedThis := true
            closed := closed.push (candidate.declaration, ← saveState, ← run.get)
          else if agreement && (← reducesAgreement candidate.declaration opened left) then
            if reduced.isNone then
              reduced := some (candidate.declaration, ← saveState, ← run.get, left)
            else
              alsoReduced := alsoReduced.push candidate.declaration
      if observing then
        Observer.endAttempt closedThis (!closedThis)
      if first && !closed.isEmpty then break
    saved.restore
    let some (template, after, state) := closed[0]? | do
      carry run before
      if exhausted || ((strict || first) && attempts.size > start) then break
      continue
    after.restore
    carry run state
    let tied := if closed.size > 1 then closed.map (·.1) else #[]
    attempts := attempts.map fun attempt =>
      if attempt.template == template then { attempt with obstruction := none }
      else if tied.contains attempt.template then { attempt with obstruction := some .tied }
      else attempt
    run.modify fun state => { state with
      selections := state.selections.push { goal, site, kept := some template, attempts } }
    if ← Observer.isActive then
      let ledger := state.trace.foldl (init := #[]) fun names entry =>
        match entry.event, entry.declaration with
        | .cut, some name => if names.contains name then names else names.push name
        | _, _ => names
      let origin := if first then "derive_using" else "derive"
      Observer.recordSelection origin (← Term.getDeclName?) goal site template ledger
    return some []
  if let (false, some (template, after, state, holes)) := (exhausted, reduced) then
    after.restore
    carry run state
    attempts := attempts.map fun attempt =>
      if attempt.template == template then { attempt with obstruction := none }
      else if alsoReduced.contains attempt.template then
        { attempt with obstruction := some .reduced }
      else attempt
    run.modify fun state =>
      { state with
        selections := state.selections.push { goal, site, kept := some template, attempts } }
    let some equivalence := Core.Rules.agreementEquivalence? (← getEnv) template
      | return some holes
    let (holes, refuted) ← settleWithinBudget run goal equivalence holes
    if let some refuted := refuted then
      run.modify fun state => { state with
        refutedAgreements := state.refutedAgreements.push refuted }
    return some holes
  unless attempts.isEmpty do
    run.modify fun state =>
      { state with selections := state.selections.push { goal, site, attempts } }
  return if strict && !attempts.isEmpty then some [goal] else none

end

/-- The first share of a run's search budget that each candidate may take:
`reppl.derive.sliceHeartbeats` when it is set, and otherwise a sixteenth of the
budget. A run without a budget of its own takes no share. -/
def firstSlice (searchLimit : Nat) : TacticM Nat := do
  if searchLimit == 0 then return 0
  let option := Core.Tactic.Options.reppl.derive.sliceHeartbeats.get (← getOptions) * 1000
  return if option != 0 then option else max 1000 (searchLimit / 16)

initialize registerTraceClass `RePPL.derive.slices

/-- Whether a pass left `hole` answered: assigned, with no metavariable left. -/
def answeredHole (hole : MVarId) : MetaM Bool := do
  return (← hole.isAssigned) && !(← instantiateMVars (.mvar hole)).hasExprMVar

/-- Run `pass`, one derivation of the roots, by iterative deepening over the
share each candidate takes (`DeriveRun.slice`), from `first`. Every pass starts
from `before`, and all share the run's search budget, which started at
`searchStart`.

A pass that answers every goal it left, deferring none, is final. So is a pass
within the budget (`Spent.exhausted` unset) that is lenient, or in which no
candidate was cut at its share. A strict pass defers an answer found below a cut
candidate (`deferred`), and one within the budget that did is a fallback, kept
with its share and cost.

While what is left covers twice the last pass's cost, a strict pass within the
budget is followed by a pass at twice the share. That pass is strict when what
is left covers four times the cost, room for it and for a lenient pass after
it, and it runs with the cost of the latest fallback that what is left covers
held back. Otherwise it is lenient: it keeps the first answer in rank order, cut
or not. Any other pass that is not final gives way to a lenient pass at the
share of the latest fallback that what is left covers, below the share of any
lenient pass before it. With none, a strict pass within the budget is followed
by a lenient pass at twice the share when what is left exceeds the share its
candidates were cut at, the least a cut candidate needs to get further.
Otherwise the last pass stands. -/
def deepening (run : IO.Ref DeriveRun) (searchStart searchLimit first : Nat)
    (before : Tactic.SavedState)
    (pass : (slice : Nat) → (lenient : Bool) → (reserve : Nat) →
      TacticM (List MVarId × Array Bracket.Runs.Timeout)) :
    TacticM (List MVarId × Array Bracket.Runs.Timeout) := do
  let timed (slice : Nat) (lenient : Bool) (reserve : Nat) :
      TacticM ((List MVarId × Array Bracket.Runs.Timeout) × Nat) := do
    let start ← IO.getNumHeartbeats
    let outcome ← pass slice lenient reserve
    let cost := (← IO.getNumHeartbeats) - start
    let spent := (← run.get).spent
    if slice != 0 then
      trace[RePPL.derive.slices] "a {if lenient then "lenient" else "strict"} pass at a share of \
        {slice / 1000} thousand heartbeats took {cost / 1000} thousand: {spent.cuts} cut, \
        {spent.deferrals} deferred{if spent.exhausted then ", out of the budget" else ""}"
    return (outcome, cost)
  let (initial, initialCost) ← timed first false 0
  let mut outcome := initial
  let mut cost := initialCost
  let mut slice := first
  let mut lenient := false
  let mut passes := 1
  let mut fallbacks : Array (Nat × Nat) := #[]
  repeat
    let spent := (← run.get).spent
    if spent.deferrals == 0 && (← outcome.1.allM fun hole => answeredHole hole) then break
    if !spent.exhausted then
      if lenient || spent.cuts == 0 then break
      if spent.deferrals > 0 then fallbacks := fallbacks.push (slice, cost)
    let left := searchLimit - ((← IO.getNumHeartbeats) - searchStart)
    let fallback? := fallbacks.reverse.find? (·.2 ≤ left)
    let doubles := !spent.exhausted && !lenient
    let next? : Option (Nat × Bool × Nat) :=
      if doubles && 4 * cost ≤ left then some (2 * slice, false, (fallback?.map (·.2)).getD 0)
      else if doubles && 2 * cost ≤ left then some (2 * slice, true, 0)
      else match fallback? with
        | some (share, _) => some (share, true, 0)
        | none => if doubles && slice < left then some (2 * slice, true, 0) else none
    let some (share, last, reserve) := next? | break
    before.restore
    passes := passes + 1
    fallbacks := fallbacks.filter (·.1 < share)
    let (deeper, deeperCost) ← timed share last reserve
    outcome := deeper
    cost := deeperCost
    slice := share
    lenient := last
  run.modify fun state => { state with passes }
  return outcome

def undecidedSubjects (undecided : Array (MVarId × Expr)) : MetaM MessageData :=
  undecided.foldlM (init := m!"") fun lines (goal, type) => do
    let subject ← goal.withContext do addMessageContext m!"{← Trace.siteSubject type}"
    return m!"{lines}\n{subject}"

def rootProgram? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  if type.isAppOfArity ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation 6 then
    return some (type.getArg! 5)
  let some (program, region) ← Density.Registry.safeGoal? type | return none
  return if ← Density.Registry.isUniv region then some program else none

/-- Record the enclosing declaration as this file's fact for each named program
a root of the run settled. Nothing is declared and no proof is changed: the
fact is read later only if the declaration then states exactly the root
(`Registry.calleeFact?`). -/
def recordRootFacts (state : DeriveRun) (roots : List MVarId) : TacticM Unit := do
  let some declaration ← Term.getDeclName? | return
  if declaration matches .str _ "_example" then return
  let record := state.trace.filterMap (·.declaration) ++
    (← state.fired.mapM listedName?).filterMap id
  for root in roots do
    if (← instantiateMVars (.mvar root)).hasExprMVar then continue
    let statement ← instantiateMVars (← root.getType)
    if statement.hasFVar || statement.hasMVar || statement.hasLevelParam then continue
    let some program ← rootProgram? statement | continue
    let program := program.consumeMData
    unless program.isConst && (← Density.Registry.namedProgram program) do continue
    if (Density.Registry.calleeFact? (← getEnv) program).isSome then continue
    modifyEnv (Density.Registry.calleeFacts.modifyState ·
      (·.push { callee := program, aux := declaration, record, statement := some statement }))

/-- Run inference search on the current Lean goals and return its evidence
record. `rules` supplies user-listed choices, while `only` restricts the
available rules to that list. Search tries rule applications and their
premises under a heartbeat budget, repeating with larger per-candidate shares
when the budget permits. The remaining tactic goals are the obligations the
run did not discharge.

`mode` controls fallback after unsuccessful attempts: strict search stops at
an attempted tier instead of proceeding to later tiers. `keep`
requests retained interpretations when elaborating a named declaration and
when the compilation mode permits them. `bridgePath` records active changes
between request forms to prevent revisiting those goals. The returned
`DeriveRun` records selections, refutations, resource limits, and open goals.
A completed run can still have open goals. Lean checks the proof term once all
required obligations have been filled. -/
def runDerive (rules : Array Term) (only : Bool) (keep : Bool := false)
    (mode : Trace.Mode := .soft)
    (bridgePath : Array (Core.Decompose.Registry.CellKey × Expr) := #[])
    (normalizeReconstruction : Bool := true) : TacticM DeriveRun :=
  Assign.withFaults <| withoutExporting <| Production.withinRun do
    for rule in rules do
      if let .rewrite ← withMainContext <| Cut.producerKind rule then
        throwErrorAt rule "derive: a program rewrite must be applied directly with \
          `apply_rule ({rule})` or `request … := derive using ({rule})`"
    let declaration ← Term.getDeclName?
    let keep := keep && !only && declaration.isSome && !(← Reexhibit.compiledHere)
    let (searchLimit, own, source) ← timedStrategy `run.limit runSearchLimit
    if searchLimit != 0 then
      trace[RePPL.derive.slices] "a search budget of {searchLimit / 1000} thousand heartbeats: \
        {source}"
    let searchStart ← IO.getNumHeartbeats
    let initial : DeriveRun := { keep, mode, searchStart, searchLimit, bridgePath }
    let run ← IO.mkRef initial
    let before ← saveState
    let roots ← getGoals
    let record (evidence : Trace.Evidence.Record) : BaseIO Unit := run.modify fun state =>
      match evidence.value with
      | .refuted certificate => { state with refutations := state.refutations.push certificate }
      | .unresolved reason =>
          { state with evidenceReasons := state.evidenceReasons.push (evidence.hole, reason) }
      | _ => state
    let pass (slice : Nat) (lenient : Bool) (reserve : Nat) :
        TacticM (List MVarId × Array Bracket.Runs.Timeout) := do
      run.set { initial with slice, lenient, searchLimit := searchLimit - reserve }
      Bracket.recordingTimeouts (Bracket.scopingOccurrences
        (Trace.recordingRefutations record (deriveGoals rules only run roots)))
    let (open_, timeouts) ← Core.Tactic.Account.onOwnAccount own <| timedStrategy `run.search <|
      deepening run searchStart searchLimit (← firstSlice searchLimit) before pass
    run.modify fun state => { state with timeouts, roots := roots.toArray }
    if Core.Tactic.Options.reppl.derive.boundary.get (← getOptions) then
      let undecided := (← run.get).undecided
      unless undecided.isEmpty do
        let subjects ← undecidedSubjects undecided
        before.restore
        throwError m!"derive: refused under `reppl.derive.boundary`: the answer is undecided for \
          lack of resources, since a preferred candidate ran out of its budget, or was cut at its \
          share, before the answer at{subjects}"
    if ← Reexhibit.compiledHere then
      for root in roots do
        root.withContext do
          unless (← whnfR (← instantiateMVars (← root.getType))).isAppOf ``Core.Answer do return
          let answer ← instantiateMVars (.mvar root)
          if answer.hasExprMVar then return
          if let some constant ← Reexhibit.continuousConstant? answer then
            before.restore
            throwError (Reexhibit.continuousRefusal constant)
    let kept ← match keep, declaration with
      | true, some declaration => timedStrategy `run.keep <| keepInterpretations run declaration roots
      | _, _ => pure #[]
    if normalizeReconstruction then
      for root in roots do
        let proposition ← root.withContext do isProp (← root.getType)
        unless proposition do
          timedStrategy `run.reduce <| Request.reduceReconstruction root
    let holes ← open_.filterM fun hole => do
      unless ← hole.isAssigned do return true
      return (← instantiateMVars (.mvar hole)).hasExprMVar
    let holes ← holes.mapM fun hole => do
      if ← hole.isAssigned then return hole
      timedStrategy `run.unfold <| Request.unfoldReconstructed hole
    if declaration.any fun name => !(name matches .str _ "_example") then
      for root in roots do
        let proposition ← root.withContext do isProp (← root.getType)
        unless proposition do timedStrategy `run.zeta <| Request.zetaReconstructed root
    setGoals holes
    for hole in holes do
      let site ← hole.withContext do instantiateMVars (← hole.getType)
      let register ← hole.withContext do Trace.registerOf site
      run.modify fun state =>
        { state with
          trace := state.trace.push { register, event := .hole, site, declaration := none } }
    let state ← run.get
    try timedStrategy `run.production <| Production.checkDerive state.trace (← state.fired.mapM listedName?)
    catch error => before.restore; throw error
    if Core.Tactic.Options.Production.reppl.derive.production.get (← getOptions) then
      for (site, name) in kept do
        modifyEnv (Density.Registry.markKeptUnderProduction · name)
        modifyEnv (Reexhibit.keptInterpretations.modifyState · (·.insert site name))
    timedStrategy `run.facts <| recordRootFacts state roots
    if ← Observer.isActive then
      Observer.flushIfConfigured
    return state

def cutDeclarations (trace : Array Trace.TraceEntry) : Array Name :=
  trace.foldl (init := #[]) fun names entry =>
    match entry.event, entry.declaration with
    | .cut, some name => if names.contains name then names else names.push name
    | _, _ => names

def logFallbacks (selections : Array Trace.Selection) : TacticM Unit := do
  for selection in selections do
    let some kept := selection.kept | continue
    let some rank := (selection.attempts.find? (·.template == kept)).map (·.rank) | continue
    let some passed := selection.attempts.find? fun attempt =>
      selection.passedOver attempt && attempt.tried
      | continue
    let some line ← passed.line (brief := true) | continue
    let subject ← selection.goal.withContext do
      addMessageContext m!"{← Trace.siteSubject selection.site}"
    logInfo m!"derive: `{← unresolveNameGlobal kept}` (rank {rank}) answered after \
      `{← unresolveNameGlobal passed.template}` (rank {passed.rank}) did not, \
      at{indentD subject}\n{line}\n`derive?` shows the report"

def recordedEvidence (run : DeriveRun) (root : MVarId) : MetaM (Option Trace.Evidence) := do
  if let some certificate := run.refutations.find? (·.request == root) then
    return some (.refuted certificate)
  let holes ← getMVarsNoDelayed (.mvar root)
  return (run.evidenceReasons.find? (holes.contains ·.1)).map (.unresolved ·.2)

def evidenceLine (recorded : Option Trace.Evidence) (reason : MessageData) : MetaM MessageData :=
  match recorded with
  | some value => Trace.Evidence.render value
  | none => pure m!"unresolved: {reason}"

def undoKeepingDeclarations (saved : Tactic.SavedState) : TacticM Unit := do
  let attempt ← getEnv
  saved.restore
  setEnv attempt

def refuseUnanswered (saved : Tactic.SavedState) (goals : List MVarId) (run : DeriveRun) :
    TacticM Unit := do
  unless goals.length == run.roots.size do
    throwError "derive: the run derived {run.roots.size} roots for {goals.length} goals"
  if (← getGoals).isEmpty then return
  for (goal, root) in goals.zip run.roots.toList do
    let type ← goal.withContext do instantiateMVars (← goal.getType)
    unless (← goal.withContext (Core.Rules.requestKey? type)).isSome do continue
    let recorded ← recordedEvidence run root
    let refuted := match recorded with
      | some (.refuted _) => true
      | _ => false
    let coveredRouteFailure := match recorded with
      | some (.unresolved { kind := .routeFailure, .. }) => true
      | _ => false
    unless refuted || coveredRouteFailure ||
        (← (← getMVarsNoDelayed (.mvar goal)).anyM (mustAnswer ·)) do continue
    let head ← goal.withContext
      do addMessageContext m!"derive: leaves the goal open:{indentExpr type}"
    let reason ← goal.withContext do addMessageContext (← premiseReason run root)
    undoKeepingDeclarations saved
    throwError m!"{head}\n{← evidenceLine recorded reason}"

def refusingFrom (saved : Tactic.SavedState) (refuse : TacticM Unit) : TacticM Unit := do
  try refuse
  catch error =>
    saved.restore
    throw error

def deniedAgreement? (goal : MVarId) : MetaM (Option Expr) := do
  let type ← whnfR (← instantiateMVars (← goal.getType))
  let .app (.const ``Not _) agreement := type | return none
  return if agreement.isAppOf ``Core.Agreement.Answers then some agreement else none

def refuteAgreement (goal : MVarId) (agreement : Expr) (rules : Array Term) (only : Bool) :
    TacticM Unit := do
  let saved ← saveState
  let others := (← getGoals).filter (· != goal)
  let inner ← goal.withContext do mkFreshExprSyntheticOpaqueMVar agreement (← goal.getTag)
  setGoals [inner.mvarId!]
  let run ← runDerive rules only
  refusingFrom saved do
    if let some refuted := run.refutedAgreements.find? (·.goal == inner.mvarId!) then
      goal.assignChecked (← refuted.conclusion)
      setGoals others
      return
    if !(← instantiateMVars inner).hasExprMVar then
      throwError "derive: proves the agreement this goal denies:{indentExpr agreement}"
    refuseUnanswered saved [inner.mvarId!] run
    throwError "derive: reached no refutation of:{indentExpr agreement}"

elab_rules : tactic
  | `(tactic| derive $[only%$only]? $[using [$rules,*]]?) => do
    let rules := match rules with
      | some rules => rules.getElems
      | none => #[]
    let goals ← getGoals
    if let some goal := goals.head? then
      if let some agreement ← goal.withContext (deniedAgreement? goal) then
        return ← refuteAgreement goal agreement rules only.isSome
    let saved ← saveState
    let run ← runDerive rules only.isSome (keep := true)
    refusingFrom saved do
      if let some selection := run.selections.find? (!·.tied.isEmpty) then
        throwError (← tieError selection)
      refuseUnanswered saved goals run
    logFallbacks run.selections

/-- Strict variant of `derive` that searches only the first matching inference
rule rank and refuses immediately if no rule at that rank closes the goal,
never falling back to lower-ranked or more approximate algorithms.

Fails on any rank tie, missing first-rank solution, or unanswered subrequest,
which is useful when a script must fail loudly rather than silently degrade to a weaker
inference strategy.

Surface syntax: `derive!`, `derive! using [r₁, r₂]`, or
`derive! only using [r₁, r₂]` inside `request ... := by` or `request ... := derive!`. -/
@[api commands]
syntax (name := deriveStrict) "derive!" (&" only")? (" using " "[" term,* "]")? :
  tactic

elab_rules : tactic
  | `(tactic| derive! $[only%$only]? $[using [$rules,*]]?) => do
    let rules := match rules with
      | some rules => rules.getElems
      | none => #[]
    let goals ← getGoals
    let saved ← saveState
    let run ← runDerive rules only.isSome (keep := true) (mode := .strict)
    refusingFrom saved do
      if let some selection := run.selections.find? (!·.tied.isEmpty) then
        throwError (← tieError selection)
      if let some selection := run.selections.find? (·.kept.isNone) then
        throwError m!"derive!: no template of the first rank the goal matched closes it\
          {← Trace.renderSelections #[selection]}"
      refuseUnanswered saved goals run

/-- Diagnostic variant of `derive` that runs rule search, retains the
constructed answer and any remaining open goals, logs the derivation trace
(rules fired, rank selections, open holes, and heartbeat budgets), and emits a
reproducible `derive` suggestion.

Discharges whatever premises `derive` can close and explains every remaining
obligation. The printed report is purely diagnostic, while Lean's kernel checks
the completed `Answer`.

Surface syntax: `derive?`, `derive? using [r₁, r₂]`, or
`derive? only using [r₁, r₂]` inside `request ... := by` or `request ... := derive?`. -/
@[api commands]
syntax (name := deriveQuery) "derive?" (&" only")? (" using " "[" term,* "]")? :
  tactic

partial def assignedTerms (term : Expr) (found : Array Expr := #[]) : MetaM (Array Expr) := do
  let term ← instantiateMVars term
  let mut found := found.push term
  for pending in (term.collectMVars {}).result do
    if let some delayed ← getDelayedMVarAssignment? pending then
      found ← assignedTerms (.mvar delayed.mvarIdPending) found
  return found

elab_rules : tactic
  | `(tactic| derive?%$token $[only%$only]? $[using [$rules,*]]?) => do
    let listed := match rules with
      | some rules => rules.getElems
      | none => #[]
    let roots ← getGoals
    let run ← runDerive listed only.isSome (normalizeReconstruction := false)
    let holes ← getGoals
    let env ← getEnv
    let mut used : NameSet := {}
    for root in roots do
      for term in ← assignedTerms (.mvar root) do
        used := Density.Registry.constantsThrough env (Density.Registry.calleeRecord? env · |>.isSome)
          term used
    let mut checked : Array Trace.TraceEntry := #[]
    for entry in run.trace do
      if let some name := entry.declaration then
        unless entry.event == .skipped || used.contains name do
          if ← isProp (← instantiateMVars entry.site) then
            continue
          throwError "derive?: the trace names `{name}`, which the derived term does not use"
      checked := checked.push entry
    let firedNames ← run.fired.filterMapM listedName?
    let listedNames ← listed.filterMapM listedName?
    let mut terms : Array Term := #[]
    for name in cutDeclarations checked do
      if firedNames.contains name then continue
      if !listedNames.contains name && (← Continuous.isUnconditionalProbSafeFact name) then continue
      terms := terms.push (mkIdent (← unresolveNameGlobal name))
    terms := terms ++ run.fired
    let suggestion ← match terms.isEmpty, only.isSome with
      | true, true => `(tactic| derive only)
      | true, false => `(tactic| derive)
      | false, true => `(tactic| derive only using [$terms,*])
      | false, false => `(tactic| derive using [$terms,*])
    Lean.Meta.Tactic.TryThis.addSuggestion token suggestion
    let trace ← Trace.renderTrace (checked.filter (·.event != .hole))
    let steps := if run.steps == 1 then "1 step" else s!"{run.steps} steps"
    let steps := if run.passes ≤ 1 then steps else
      s!"{steps}, in the last of {run.passes} passes, at a share of {run.slice / 1000} thousand \
        heartbeats{if run.lenient then ", keeping the first answer in rank order below a cut"
          else ""}"
    let mut timedOut := if run.timeouts.isEmpty then m!"" else m!"\ntimed out:"
    for timeout in run.timeouts do
      let subject ← withLCtx timeout.context #[] do
        addMessageContext m!"{← Trace.siteSubject timeout.site}"
      timedOut := m!"{timedOut}\n\
        {Bracket.timeoutLine timeout.declaration timeout.limit} at {subject}"
    let subjects ← undecidedSubjects run.undecided
    let undecided := if run.undecided.isEmpty then m!"" else
      m!"\nundecided for lack of resources: a preferred candidate ran out of its budget, \
        or was cut at its share, before the answer at{subjects}"
    let templates ← Trace.renderSelections run.selections
    let explain (hole : MVarId) : TacticM MessageData := do
      let explanation ← match ← holeReason? run.refusals hole with
        | some explanation => pure explanation
        | none => Trace.holeGeneric hole
      let explanation := m!"{explanation}{← Assume.scopeLine hole}"
      if ← hole.withContext do
          let type ← hole.getType
          return (Density.Registry.massBody? (← instantiateMVars type)).isSome ||
            (← Bracket.isNormalizability type) then
        return explanation
      return run.timeouts.foldl (init := explanation) fun lines timeout =>
        if timeout.goal == hole then m!"{lines}\n{Bracket.timeoutLine timeout.declaration timeout.limit}"
        else lines
    logInfoAt token
      m!"derive? took {steps}\ntrace:\n{trace}\n\
        {← Trace.renderHoles holes fun hole => some <$> explain hole}{timedOut}{undecided}{templates}"
    for root in roots do
      Request.reduceReconstruction root

noncomputable def countingSFinite :
    Probability.Measure.Measure.SFinite Probability.Measure.Measure.counting :=
  Probability.Measure.Measure.countingSigmaFinite.toSFinite

noncomputable def refinedVolumeSFinite :
    Probability.Measure.Measure.SFinite Ch.Carrier.Stock.Real.real.measure :=
  Ch.Carrier.Stock.Real.real.finite

attribute [reference_finite] Probability.Measure.Real.volumeSFinite countingSFinite refinedVolumeSFinite

/-- Applies an explicit inference construction rule `r` to the current request
goal, binding named role arguments `(role := value)` (applying nested rules
recursively) and dispatching unclaimed premises to `derive`. When `r` targets a
different request kind or an inner subprogram, `apply_rule` automatically
applies a registered request lift or transport route (`@[decompose ... (transport := p)]`)
to reach the unique eligible occurrence.

Any premise claimed with `case role => tactics` is reserved for the script.
Explicit data parameters (such as step sizes or particle counts) are never
silently defaulted, and ambiguous or ineligible transport routes fail with a
per-occurrence diagnostic.

Surface syntax inside `request ... := by`:
`apply_rule r (role₁ := val₁) (role₂ := nestedRule)` optionally followed by
`case premise => ...` blocks. Inside named values, `N` refers to the rule's
concluded population count when present. -/
@[api commands]
syntax (name := applyRule) "apply_rule " term:max (ppSpace Cut.applyRuleArgument)*
  (ppLine colGe Lean.Parser.Tactic.case)* : tactic

/-- Diagnostic variant of `apply_rule` with identical arguments and `case`
clauses: applies the chosen inference rule, prints every premise role alongside
how it was discharged or left open, and suggests a compact named-argument call
once the construction closes.

Produces the same open goals and obligations as `apply_rule` while surfacing
which subrequests were filled automatically versus left to the script.

Surface syntax inside `request ... := by`:
`apply_rule? r (role := val)` optionally followed by `case role => ...`. -/
@[api commands]
syntax (name := applyRuleQuery) "apply_rule? " term:max (ppSpace Cut.applyRuleArgument)*
  (ppLine colGe Lean.Parser.Tactic.case)* : tactic

structure ApplyRuleGoal where
  tag : Name

  goal : MVarId

  run : Option DeriveRun

  left : List MVarId

  skipped : Option MessageData := none

  optional : Bool := false

  scope : Option MVarId := none

  defaulted : Option (Array Name) := none

def ApplyRuleGoal.skip (tag : Name) (goal : MVarId) (reason : MessageData) : ApplyRuleGoal :=
  { tag := tag, goal, run := none, left := [goal], skipped := some reason }

def ApplyRuleGoal.role (report : ApplyRuleGoal) : Name :=
  report.tag.eraseMacroScopes.componentsRev.headD .anonymous

def armTags (arms : Array Syntax) : Array Name :=
  arms.flatMap fun arm =>
    arm[1].getSepArgs.filterMap fun argument =>
      let binder := argument[0]
      let binder := if binder.isIdent then binder else binder[0]
      if binder.isIdent then some binder.getId.eraseMacroScopes else none

def applyRuleDeriveStep : Syntax :=
  .node .none ``RePPL.Inference.Core.Tactic.SiteFold.derive
    #[mkAtom "derive", mkNullNode, mkNullNode, mkNullNode]

def applyRuleSkip? (application : Cut.TemplateApplication) (goal : MVarId) :
    TacticM (Option MessageData) := do
  let type ← instantiateMVars (← goal.getType)
  let role := (← goal.getTag).componentsRev.headD .anonymous
  if application.parameters.contains role then
    if let some (_, reason) := application.refused.find? (·.1 == role) then
      return some m!"a parameter, which only the caller supplies; its default tactic \
        failed:{indentD reason}"
    return some <| match type.getOptParamDefault? with
      | some value => m!"a parameter, which only the caller supplies; its default \
          `{value}` is not applied"
      | none => m!"a parameter, which only the caller supplies"
  if type.hasExprMVar then return some m!"its type mentions an open goal"
  unless ← goal.withContext (Cut.applyRuleDerivable type) do
    return some m!"not a request, so `derive` does not run"
  return none

def deriveApplyRuleGoal (application : Cut.TemplateApplication) (goal : MVarId) (keep : Bool)
    (bridgePath : Array (Core.Decompose.Registry.CellKey × Expr) := #[]) :
    TacticM (Option ApplyRuleGoal) := do
  if ← goal.isAssigned then return none
  let tag ← goal.getTag
  if let some reason ← applyRuleSkip? application goal then
    return some (ApplyRuleGoal.skip tag goal reason)
  let type ← instantiateMVars (← goal.getType)
  let family ← goal.withContext (Cut.interpretationFamily type)
  let target ← if family then do
    let (_, inner) ← goal.intros
    pure inner
  else pure goal
  setGoals [target]
  let run ← withTacticInfoContext applyRuleDeriveStep (runDerive #[] false keep (bridgePath := bridgePath))
  let mut left := []
  for hole in ← getGoals do
    unless ← hole.isAssigned do
      hole.setTag (Cut.holeTag tag (← hole.getTag))
      left := left ++ [hole]
  return some
    { tag := tag, goal, run := some run, left := left,
      scope := if family then some target else none }

def roleValue? (application : Cut.TemplateApplication) (name : Name) :
    MetaM (Option Expr) := do
  if let some (_, value) := application.filled.find? (·.1 == name) then return some value
  for goal in application.opened do
    if (← goal.getTag).eraseMacroScopes.componentsRev.head? == some name then
      return some (.mvar goal)
  return none

def carriedEvidence (main : MVarId) (application : Cut.TemplateApplication)
    (report : ApplyRuleGoal) (equivalence : Name) (refuted : Refute.RefutedAgreement)
    (route : Array Name) : TacticM Trace.Evidence := report.goal.withContext do
  let unresolved (text : MessageData) : TacticM Trace.Evidence :=
    return .unresolved { kind := .routeFailure, text := m!"`{equivalence}`: {text}" }
  let constant ← mkConstWithFreshMVarLevels equivalence
  let type ← inferType constant
  let (binders, _, statement) ← forallMetaTelescope type
  let names ← forallTelescope type fun variables _ => variables.mapM (·.fvarId!.getUserName)
  let statement ← whnfR statement
  unless statement.isAppOfArity ``Iff 2 do return ← unresolved m!"it is no equivalence"
  let upper := statement.getArg! 0
  let lower := statement.getArg! 1
  let premise ← instantiateMVars (← report.goal.getType)
  unless ← isDefEq lower premise do return ← unresolved m!"its lower side is not the premise"
  for (name, binder) in names.zip binders do
    if (← instantiateMVars binder).hasExprMVar then
      if let some value ← roleValue? application name then
        unless ← isDefEq binder value do
          return ← unresolved m!"the role `{name}` does not fill its binder"
  for (name, binder) in names.zip binders do
    if (← instantiateMVars binder).hasExprMVar then
      let hole ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType binder))
      setGoals [hole.mvarId!]
      let _ ← runDerive #[] false
      let proof ← instantiateMVars hole
      if proof.hasExprMVar then return ← unresolved m!"`derive` does not close its binder `{name}`"
      unless ← isDefEq binder proof do
        return ← unresolved m!"what `derive` proved does not fill its binder `{name}`"
  let target ← whnfR (← instantiateMVars (← main.getType))
  unless target.isAppOfArity ``Core.Answer 4 do
    return ← unresolved m!"the cut's goal is not an answer to a request"
  let exhibit ← mkAppM ``Core.Answer.exhibit #[← instantiateMVars (.mvar main)]
  let built := mkAppN (mkConst ``Core.Agreement.Answers target.getAppFn.constLevels!)
    (target.getAppArgs.push exhibit)
  unless ← isDefEq upper built do
    return ← unresolved m!"its upper side is not the step this cut builds"
  let request ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars upper)
  let hole ← mkFreshExprSyntheticOpaqueMVar premise
  let recorded ← IO.mkRef (none : Option Trace.Evidence)
  let iff ← instantiateMVars (mkAppN constant binders)
  let denotes ← Refute.sourceDenotes? iff (← instantiateMVars upper)
  let result ← Trace.recordingRefutations (fun record => recorded.set (some record.value)) <|
    Trace.recordRefutation { hole := hole.mvarId!,
                             request := request.mvarId!,
                             negation := ← refuted.conclusion,
                             link := { name := equivalence, iff },
                             lemmas := route,
                             denotes }
  match result, ← recorded.get with
  | .ok (), some value => return value
  | .error rejection, _ =>
      unresolved m!"the evidence boundary refused the step's negation: {repr rejection}"
  | .ok (), none => unresolved m!"the boundary recorded nothing"

def carryRefutation (main : MVarId) (application : Cut.TemplateApplication)
    (report : ApplyRuleGoal) : TacticM (Option (MVarId × Trace.Evidence)) := do
  let some declaration := application.declaration | return none
  let some equivalence := Core.Rules.necessaryPremise? (← getEnv) declaration report.role | return none
  let some run := report.run | return none
  let some root := run.roots[0]? | return none
  let some refuted := run.refutedAgreements.find? (·.goal == root) | return none
  let some certificate := run.refutations.find? (·.request == root) | return none
  let saved ← saveState
  let evidence ← tryCatchRuntimeEx
    (try
      carriedEvidence main application report equivalence refuted certificate.route
    catch error =>
      pure (.unresolved { kind := .routeFailure, text := m!"`{equivalence}`: {error.toMessageData}" }))
    fun error => do
      if !error.isRuntime then throw error
      pure (.unresolved { kind := .resourceLimit, text :=
        m!"`{equivalence}`: instantiating it ran past its limit" })
  saved.restore
  return some (report.goal, evidence)

partial def holeBinders (type : Expr) : MetaM (Array Name) := do
  match ← whnfR type with
  | .forallE name domain body info =>
      withLocalDecl name info domain
        fun point => do return #[name] ++ (← holeBinders (body.instantiate1 point))
  | _ => return #[]

structure ApplyRuleLift where
  template : Name
  premise : Name
  application : Cut.TemplateApplication

def liftAt? (goal : MVarId) (lift : Name) (head : Expr) (name : Name) (named : Array (Ident × Term))
    (reserved : Array Name := #[]) :
    TacticM (Option (Cut.TemplateApplication × ApplyRuleLift)) := do
  let saved ← saveState
  try
    let liftHead ← mkConstWithFreshMVarLevels lift
    let liftApplication ← Cut.applyTemplate goal liftHead (← Cut.templateName liftHead)
      #[] reserved (checkUnreservedParameters := true)
    let parameters := liftApplication.unreservedParameters?.getD liftApplication.parameters
    unless parameters.isEmpty do
      saved.restore
      return none
    for premise in liftApplication.opened do
      if ← premise.isAssigned then
        continue
      let request ← premise.withContext do Cut.applyRuleDerivable (← instantiateMVars (← premise.getType))
      unless request do
        continue
      let attempt ← saveState
      try
        let application ← premise.withContext
          (Cut.applyTemplate premise head name named reserved)
        let role := (← premise.getTag).componentsRev.headD .anonymous
        return some (application, { template := lift, premise := role, application := liftApplication })
      catch error =>
        Core.Tactic.LoadFault.rethrowLoadFault error
        attempt.restore
    saved.restore
    return none
  catch error =>
    Core.Tactic.LoadFault.rethrowLoadFault error
    saved.restore
    return none

def TemplateApplication.absorbLift (outer inner : Cut.TemplateApplication) :
    Cut.TemplateApplication :=
  { outer with
    filled := outer.filled ++ inner.filled
    determined := outer.determined ++ inner.determined
    opened := outer.opened ++ inner.opened
    parameters := outer.parameters ++ inner.parameters
    defaulted := outer.defaulted ++ inner.defaulted
    pending := outer.pending ++ inner.pending
    computed := outer.computed ++ inner.computed
    refused := outer.refused ++ inner.refused
    optional := outer.optional ++ inner.optional
    deferred := outer.deferred ++ inner.deferred }

/-- A position in a program: each step a construct and the index of the
argument entered. -/
abbrev ProgramPath := Array (Name × Nat)

/-- The positions of a construct in a program, read through its constructors
and derived forms, every other head left as it is and its phrase arguments
entered. A named program is a leaf. -/
partial def constructPositions (construct : Name) (program : Expr) (path : ProgramPath := #[]) :
    MetaM (Array ProgramPath) := do
  let term := (← instantiateMVars program).consumeMData
  let some written := term.getAppFn.constName? | return #[]
  if term.getAppNumArgs == 0 then return #[]
  let derived := Core.Decompose.Registry.constructs.any (·.2 == written)
  let node ← if derived then pure term else whnfR term
  let some head := node.getAppFn.constName? | return #[]
  let mut found := if head == construct then #[path] else #[]
  let arguments := node.getAppArgs
  for index in [0:arguments.size] do
    let argument := arguments[index]!
    if argument.hasLooseBVars then continue
    let type ← try whnfR (← inferType argument) catch _ => pure (mkConst ``Unit)
    unless type.isAppOf ``Ch.Syntax.Core.Phrase do continue
    found := found ++ (← constructPositions construct argument (path.push (head, index)))
  return found

def constructWord (construct : Name) : Name :=
  ((Core.Decompose.Registry.constructs.find? (·.2 == construct)).map (·.1)).getD
    (construct.componentsRev.headD construct)

def ProgramPath.show (path : ProgramPath) (construct : Name) : MetaM MessageData := do
  let mut parts : Array MessageData := #[]
  for (head, index) in path do
    let names ← forallTelescopeReducing (← getConstInfo head).type fun binders _ =>
      binders.mapM (·.fvarId!.getUserName)
    let role : Name := match names[index]?.map (·.eraseMacroScopes) with
      | some name => if name.isAnonymous || name == `a then .mkSimple s!"arg{index}" else name
      | none => .mkSimple s!"arg{index}"
    parts := parts.push m!"{constructWord head}.{role}"
  parts := parts.push m!"{constructWord construct}"
  return MessageData.joinSep parts.toList " › "

def goalCellKey? (goal : MVarId) : MetaM (Option Core.Decompose.Registry.CellKey) := goal.withContext do
  let some (request, _) ← Core.Decompose.Descriptor.answerParts? (← instantiateMVars (← goal.getType))
    | return none
  return (← Core.Decompose.Descriptor.describe request).key?

structure TransportStep where
  declaration : Name
  premise : Name
  application : Cut.TemplateApplication

/-- Carry the goal's request along a path through registered transports, and
apply the rule at its end. -/
partial def routeAlong (goal : MVarId) (path : List (Name × Nat)) (head : Expr) (name : Name)
    (named : Array (Ident × Term)) (reserved : Array Name) (through : Array TransportStep) :
    TacticM (Except MessageData (Cut.TemplateApplication × Array TransportStep)) := do
  match path with
  | [] =>
      try
        let application ← goal.withContext (Cut.applyTemplate goal head name named reserved)
        return .ok (application, through)
      catch error =>
        Core.Tactic.LoadFault.rethrowLoadFault error
        return .error m!"`{name}` does not apply there: {error.toMessageData}"
  | (construct, index) :: rest =>
      let some key ← goalCellKey? goal
        | return .error m!"the goal there is no answer to a keyed request"
      let cells := Core.Decompose.Registry.cellExtension.getState (← getEnv)
      let mut routes := #[]
      for cell in cells do
        unless cell.construct == construct && (cell.key == key || cell.key == .any) && cell.status == .rule do
          continue
        for transport in cell.transports do
          if transport.index == index then routes := routes.push (cell, transport)
      routes := routes.insertionSort fun (left, l) (right, r) =>
        if l.direct == r.direct then left.rank > right.rank else l.direct
      if routes.isEmpty then
        return .error m!"no transport carries {key} into `{constructWord construct}`'s argument {index}"
      let saved ← saveState
      let mut reasons : Array MessageData := #[]
      for (cell, transport) in routes do
        let premise := transport.premise
        let outcome : Except MessageData (Cut.TemplateApplication × Array TransportStep) ←
          try
            let transportHead ← mkConstWithFreshMVarLevels cell.declaration
            let application ← goal.withContext <| Cut.applyTemplate goal transportHead
              (← Cut.templateName transportHead) #[] reserved (checkUnreservedParameters := true)
            let parameters := application.unreservedParameters?.getD application.parameters
            if !parameters.isEmpty then
              pure (.error m!"`{cell.declaration}` leaves parameters {parameters}")
            else
              let next? ← application.opened.findM? fun opened => do
                return (← opened.getTag).componentsRev.headD .anonymous == premise
              match next? with
              | none => pure (.error m!"`{cell.declaration}` opens no `{premise}`")
              | some next =>
                  let step : TransportStep := { declaration := cell.declaration, premise, application }
                  match ← next.withContext (routeAlong next rest head name named reserved (through.push step)) with
                  | .ok routed => pure (.ok routed)
                  | .error reason => pure (.error m!"through `{cell.declaration}`: {reason}")
          catch error =>
            Core.Tactic.LoadFault.rethrowLoadFault error
            pure (.error m!"`{cell.declaration}` does not apply: {error.toMessageData}")
        match outcome with
        | .ok routed => return .ok routed
        | .error reason =>
            reasons := reasons.push reason
            saved.restore
      return .error (MessageData.joinSep reasons.toList "; ")

def spelledProgram (goal : MVarId) : MetaM (Option Expr) := goal.withContext do
  let some (_, program) ← Core.Decompose.Descriptor.answerParts? (← instantiateMVars (← goal.getType))
    | return none
  let mut program := program
  for _ in [0:Core.Decompose.Registry.unfoldBound] do
    if (← Core.Decompose.Registry.constructOf? program).isSome then return some program
    let some unfolded ← Core.Decompose.Registry.unfoldHead? program | return some program
    program := unfolded
  return some program

def statedConstruct? (head : Expr) : MetaM (Option Name) := do
  forallTelescopeReducing (← inferType head) fun _ conclusion => do
    let some (_, program) ← Core.Decompose.Descriptor.answerParts? conclusion | return none
    Core.Decompose.Registry.constructOf? program

/-- A registered template whose premise the rule answers at the goal's own
program, as an explicit change of request. -/
def explicitLift? (goal : MVarId) (head : Expr) (name : Name) (named : Array (Ident × Term))
    (reserved : Array Name) : TacticM (Option (Cut.TemplateApplication × Option ApplyRuleLift)) := do
  let some key ← goal.withContext do Core.Rules.requestKey? (← instantiateMVars (← goal.getType))
    | return none
  let mut found : Array (Name × Core.Rules.Band × Nat × Tactic.SavedState × Cut.TemplateApplication × ApplyRuleLift) := #[]
  let saved ← saveState
  let registered := Core.Rules.registrationsWithBandFor (← getEnv) key
  Ch.Registry.Reads.record `template key fun _ => registered.map fun (name, _, priority) => (name, priority)
  for (lift, band, priority) in registered do
    if let some (application, cut) ← goal.withContext (liftAt? goal lift head name named reserved) then
      found := found.push (lift, band, priority, ← saveState, application, cut)
      saved.restore
  let some best := found.foldl (init := none) fun best entry =>
      match best with
      | none => some (entry.2.1, entry.2.2.1)
      | some (bestBand, bestPriority) =>
          if Core.Rules.Band.above entry.2.1 bestBand entry.2.2.1 bestPriority then
            some (entry.2.1, entry.2.2.1)
          else best
    | return none
  let top := found.filter fun entry => entry.2.1 == best.1 && entry.2.2.1 == best.2
  if top.size > 1 then
    throwError "apply_rule: `{name}` applies beneath more than one lift of equal priority, \
      {top.toList.map (·.1)}"
  let some (_, _, _, after, application, cut) := top[0]? | return none
  after.restore
  return some (application, some cut)

def applyOrLift (goal : MVarId) (head : Expr) (name : Name) (named : Array (Ident × Term))
    (reserved : Array Name := #[]) :
    TacticM (Cut.TemplateApplication × Option ApplyRuleLift) := do
  let callGoal : MetaM MVarId := do
    let target ← whnfR (← instantiateMVars (← goal.getType))
    unless target.isAppOfArity ``Core.Answer 4 &&
        (target.getArg! 1).isAppOf ``Core.Law.churchLawSubject do return goal
    let program := target.appArg!
    if program.hasMVar then return goal
    let source ← whnfR program
    let mut current := source.consumeMData
    let mut unfoldDecls := #[]
    let mut applied := false
    for _ in [0:Core.Decompose.Registry.unfoldBound] do
      let call := Ch.Surface.Under.read? current
      let callee := (call.map (·.body)).getD current |>.consumeMData
      let some name := callee.getAppFn.constName? | break
      let some (body, _) ← Ch.Registry.Spelling.programEquation? callee | break
      applied := applied || call.isSome
      unfoldDecls := unfoldDecls.push name
      current := body.consumeMData
    unless applied do return goal
    let some construct ← statedConstruct? head | return goal
    unless (← getEnv).isConstructor construct && (← whnfR current).isAppOf construct do return goal
    let (ready, same) ← try
        Ch.Syntax.Binding.Materialize.Cache.certified source {unfoldDecls}
      catch error =>
        Core.Tactic.LoadFault.rethrowLoadFault error
        return goal
    unless ready.consumeMData.isAppOf construct do return goal
    let next ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appFn! ready) (← goal.getTag)
    goal.assignChecked (mkAppN (mkConst ``Core.Answer.retarget)
      #[target.getArg! 0, target.getArg! 1, target.getArg! 2, ready, program, ← mkEqSymm same, next])
    return next.mvarId!
  let before ← saveState
  try
    let viewed ← callGoal
    return (← Cut.applyTemplate viewed head name named reserved, none)
  catch error =>
    before.restore
    Core.Tactic.LoadFault.rethrowLoadFault error
    if let some lifted ← explicitLift? goal head name named reserved then return lifted
    let some construct ← goal.withContext (statedConstruct? head) | throw error
    let some program ← spelledProgram goal | throw error
    let paths ← goal.withContext (constructPositions construct program)
    if paths.isEmpty || paths.contains #[] then throw error
    let saved ← saveState
    let mut results : Array (ProgramPath × Except MessageData
      (Tactic.SavedState × Cut.TemplateApplication × Array TransportStep)) := #[]
    for path in paths do
      match ← routeAlong goal path.toList head name named reserved #[] with
      | .ok (application, through) => results := results.push (path, .ok (← saveState, application, through))
      | .error reason => results := results.push (path, .error reason)
      saved.restore
    let eligible := results.filterMap fun (path, result) => match result with
      | .ok routed => some (path, routed)
      | .error _ => none
    let inside (outer inner : ProgramPath) : Bool :=
      outer.size < inner.size && inner.extract 0 outer.size == outer
    if let #[(chosen, (state, application, through))] := eligible then
      let others := results.filter fun (path, _) => path != chosen && !inside chosen path
      if others.isEmpty then
        state.restore
        let some first := through[0]? | return (application, none)
        let merged := through.extract 1 through.size |>.foldl
          (fun merged step => TemplateApplication.absorbLift merged step.application) first.application
        let premise := through.foldl (fun path step => path ++ step.premise) Name.anonymous
        return (application, some { template := first.declaration, premise, application := merged })
    let mut lines : Array MessageData := #[]
    for (path, result) in results do
      let shown ← goal.withContext (path.show construct)
      lines := lines.push <| match result with
        | .ok (_, _, through) =>
            m!"{shown}: eligible, through {MessageData.joinSep (through.toList.map fun step => m!"`{step.declaration}`.{step.premise}") ", "}"
        | .error reason => m!"{shown}: {reason}"
    let verdict := if eligible.isEmpty then m!"no occurrence is eligible"
      else if eligible.size > 1 then m!"more than one occurrence is eligible"
      else m!"another occurrence is not reached through the eligible one"
    throwError "{error.toMessageData}\nBeneath the head, {verdict}; a site there is reached \
      only through registered transports, which keep the request:\
      {indentD (MessageData.joinSep lines.toList m!"\n")}"

structure ApplyRuleRun where

  introduced : Array Name := #[]
  application : Cut.TemplateApplication
  reports : Array ApplyRuleGoal

  lift : Option (ApplyRuleLift × Array ApplyRuleGoal) := none

  optional : Array (Name × Bool) := #[]

  nested : Array (Name × ApplyRuleRun) := #[]

  left : List MVarId := []

  blocks : Array (Name × MVarId) := #[]

  necessity : Array (MVarId × Trace.Evidence) := #[]

partial def ApplyRuleRun.allNecessity (cut : ApplyRuleRun) : Array (MVarId × Trace.Evidence) :=
  cut.necessity ++ cut.nested.flatMap (·.2.allNecessity)

partial def ApplyRuleRun.allReports (cut : ApplyRuleRun) : Array ApplyRuleGoal :=
  cut.reports ++ ((cut.lift.map (·.2)).getD #[]) ++ cut.nested.flatMap (·.2.allReports)

def holePath (template tag : Name) : Name :=
  let last := template.componentsRev.headD template
  let reversed := tag.eraseMacroScopes.componentsRev
  match reversed.findIdx? (· == last) with
  | some index => (reversed.take index).foldr (fun part path => path ++ part) .anonymous
  | none => tag.eraseMacroScopes

def refuseClaimedTwice (template : Name) (named : Array (Ident × Term)) (arms : Array Syntax) :
    TacticM Unit := do
  for tag in armTags arms do
    let role := holePath template tag
    if let some (parameter, _) := named.find? (·.1.getId.eraseMacroScopes == role) then
      throwErrorAt parameter "apply_rule: `{role}` is filled by name and by a `case` arm; \
        keep one"

inductive ApplyRuleItem where

  | derive (goal : MVarId)

  | call (role : Name) (goal : MVarId) (value : Term)

  | block (role : Name) (goal : MVarId) (value : Term)

  | arm (arm : Syntax) (goal : Option MVarId)

  | default (pending : Cut.PendingDefault)
  deriving Inhabited

def ApplyRuleItem.goal? : ApplyRuleItem → Option MVarId
  | .derive goal | .call _ goal _ | .block _ goal _ => some goal
  | .arm _ goal => goal
  | .default pending => some pending.goal

def ApplyRuleItem.fills : ApplyRuleItem → Bool
  | .block .. | .arm .. => true
  | _ => false

def ApplyRuleItem.ready (owned : Array MVarId) (item : ApplyRuleItem) : MetaM Bool := do
  let some goal := item.goal? | return false
  if ← goal.isAssigned then
    return true
  if let .default pending := item then
    unless ← pending.ready do return false
  let type ← instantiateMVars (← goal.getType)
  return (type.find? fun part => part.isMVar && owned.contains part.mvarId!).isNone

/-- Apply an explicitly chosen inference rule and process its premises.
`template` names the rule, `named` gives binder-name arguments, and `arms`
contains the user's case tactics. The rule conclusion is matched to the main
goal, directly or through an available bridge between request forms. Named
arguments and case arms reserve their obligations, while other ready premises
are sent to inference search. Declared defaults are filled when their
dependencies are available.

`keep` requests retained interpretations during premise search, and
`bridgePath` tracks active request-form changes to reject cycles. Premises
whose types still depend on open goals remain open until those dependencies
are filled. The returned `ApplyRuleRun` records the application, nested calls,
per-premise results, and remaining obligations. This operation may leave a
partial answer. The `apply_rule` tactic adds the final refusal checks. -/
partial def runApplyRule (template : Term) (named : Array (Ident × Term)) (arms : Array Syntax)
    (keep : Bool := false)
    (bridgePath : Array (Core.Decompose.Registry.CellKey × Expr) := #[]) :
    TacticM ApplyRuleRun := Assign.withFaults <| Production.withinRun do
  let reserved := armTags arms
  let start ← getMainGoal
  let binders ← start.withContext do holeBinders (← instantiateMVars (← start.getType))
  unless binders.isEmpty do
    let (_, inside) ← start.introN binders.size
    replaceMainGoal [inside]
  let rest := (← getGoals).tail
  let main ← getMainGoal
  let site ← main.withContext do instantiateMVars (← main.getType)
  let (application, lift) ← withMainContext do
    let (head, name) ← match ← Production.templateConstant? template with
      | some head => pure (head, ← Cut.templateName head)
      | none => Cut.templateHead template
    let goal ← getMainGoal
    let (application, lift) ← applyOrLift goal head name named reserved
    Term.synthesizeSyntheticMVarsNoPostponing
    Production.checkApplyRule goal (application :: (lift.map (·.application)).toList)
    return (application, lift)
  refuseClaimedTwice application.template named arms
  let liftApplication := (lift.map (·.application)).getD application
  let liftOpened := (lift.map (·.application.opened)).getD #[]
  let opened := liftOpened ++ application.opened
  let bridgePath ← main.withContext do
    let some declaration := application.declaration | pure bridgePath
    let some target ← bridgeGoalAt? declaration site | pure bridgePath
    let run ← IO.mkRef ({ bridgePath } : DeriveRun)
    if ← onBridgePath run target then
      throwError "apply_rule: `{declaration}` revisits an active bridge goal"
    let path := bridgePath.push target
    run.modify fun state => { state with bridgePath := path }
    if ← bridgePremisesOnPath run declaration application.opened then
      throwError "apply_rule: `{declaration}` asks for an active bridge source"
    pure path
  let owned := opened ++ application.optional.map (·.2.1)
  let mut slots : Array (List MVarId) := opened.map ([·])
  let mut reports : Array (Nat × ApplyRuleGoal) := #[]
  let mut items : Array (Nat × ApplyRuleItem) := #[]
  for slot in [0:opened.size] do
    let goal := opened[slot]!
    let owner := if slot < liftOpened.size then liftApplication else application
    if ← goal.isAssigned then
      slots := slots.set! slot []
      continue
    let tag ← goal.getTag
    if let some (role, _, value) := owner.deferred.find? (·.2.1 == goal) then
      items := items.push (slot, if Cut.tacticValue value then .block role goal value
        else .call role goal value)
      continue
    if owner.optional.any (·.2.2 == goal) then
      reports := reports.push (slot, { ApplyRuleGoal.skip tag goal m!"an optional hole" with
        optional := true })
      continue
    if owner.parameters.contains (tag.componentsRev.headD .anonymous) ||
        Cut.armNames reserved tag then
      let reason := (← applyRuleSkip? owner goal).getD m!"left to its `case`"
      reports := reports.push (slot, ApplyRuleGoal.skip tag goal reason)
      continue
    match owner.pending.find? (·.goal == goal) with
    | some pending => items := items.push (slot, .default pending)
    | none => items := items.push (slot, .derive goal)
  for position in [0:arms.size] do
    let tags := armTags #[arms[position]!]
    let mut found : Option Nat := none
    for slot in [0:opened.size] do
      if found.isNone && Cut.armNames tags (← opened[slot]!.getTag) then found := some slot
    items := items.push
      (found.getD (opened.size + position), .arm arms[position]! (found.map (opened[·]!)))
  items := items.insertionSort (·.1 < ·.1)
  let mut nested : Array (Name × ApplyRuleRun) := #[]
  let mut blocks : Array (Name × MVarId) := #[]
  for _ in [0:items.size] do
    let mut pick : Option Nat := none
    for index in [0:items.size] do
      if pick.isNone && !items[index]!.2.fills then
        if ← items[index]!.2.ready owned then pick := some index
    for index in [0:items.size] do
      if pick.isNone && items[index]!.2.fills then
        if ← items[index]!.2.ready owned then pick := some index
    for index in [0:items.size] do
      if pick.isNone && items[index]!.2.fills then pick := some index
    for index in [0:items.size] do
      if pick.isNone then
        if let .default pending := items[index]!.2 then
          if ← (ApplyRuleItem.derive pending.goal).ready owned then pick := some index
    let some chosen := pick | break
    let (slot, item) := items[chosen]!
    items := items.eraseIdx! chosen
    if let .default pending := item then
      if ← pending.ready then
        if ← Cut.closePending pending then
          slots := slots.set! slot []
          reports := reports.push (slot,
            { tag := ← pending.goal.getTag, goal := pending.goal, run := none, left := [],
              defaulted := some pending.roles })
          continue
    match item with
    | .derive goal | .default ⟨_, goal, _, _, _⟩ =>
      let owner := if slot < liftOpened.size then liftApplication else application
      let report ← goal.withContext (deriveApplyRuleGoal owner goal keep bridgePath)
      slots := slots.set! slot ((report.map (·.left)).getD [])
      if let some report := report then
        reports := reports.push (slot, report)
    | .call role goal value =>
      if ← goal.isAssigned then
        throwError "apply_rule: `({role} := …)` names a hole the goal already determined"
      let some (inner, innerNamed) ← Cut.nestedCall? value
        | throwError "apply_rule: `({role} := …)` is not a template call"
      setGoals [goal]
      let run ← try runApplyRule inner innerNamed #[] keep bridgePath
        catch error =>
          Core.Tactic.LoadFault.rethrowLoadFault error
          throwError m!"apply_rule: in `({role} := …)`:{indentD error.toMessageData}"
      nested := nested.push (role, run)
      slots := slots.set! slot (← getGoals)
    | .block role goal value =>
      if ← goal.isAssigned then
        throwError "apply_rule: `({role} := …)` names a hole the goal already determined"
      let tag ← goal.getTag
      setGoals [goal]
      try evalPremiseTactic value.raw[1]
      catch error =>
        Core.Tactic.LoadFault.rethrowLoadFault error
        throwError m!"apply_rule: in `({role} := …)`:{indentD error.toMessageData}"
      let left ← getGoals
      for hole in left do
        if (← hole.getTag).isAnonymous then hole.setTag tag
      blocks := blocks.push (role, goal)
      slots := slots.set! slot left
    | .arm arm _ =>
      let standing ← (slots.foldl (· ++ ·) []).filterM fun goal => do
        return !(← goal.isAssigned)
      setGoals (standing ++ rest)
      evalPremiseTactic arm
      let after ← getGoals
      slots := slots.map (·.filter after.contains)
  for (slot, item) in items do
    if let some goal := item.goal? then
      unless (← goal.isAssigned) || item.fills do
        reports := reports.push (slot, ApplyRuleGoal.skip (← goal.getTag) goal
          m!"its type mentions an open goal")
  reports := reports.insertionSort (·.1 < ·.1)
  let liftReports := (reports.filter (·.1 < liftOpened.size)).map (·.2)
  let ownReports := (reports.filter (·.1 ≥ liftOpened.size)).map (·.2)
  let own ← (slots.foldl (· ++ ·) []).filterM fun goal => do return !(← goal.isAssigned)
  setGoals (own ++ rest)
  let named := application.filled.map (·.1) ++ application.deferred.map (·.1)
  let (optional, ownEmpty) ← Cut.resolveOptional application named
  let liftEmpty ← match lift with
    | some through => pure (← Cut.resolveOptional through.application).2
    | none => pure #[]
  let empty := ownEmpty ++ liftEmpty
  setGoals ((← getGoals).filter (!empty.contains ·))
  let left := own.filter (!empty.contains ·)
  main.accountFor site ((← getGoals) ++ rest)
  let necessity ← ownReports.filterMapM (carryRefutation main application ·)
  if ← Observer.isActive then
    if let some declaration := application.declaration then
      Observer.recordSelection "apply_rule" (← Term.getDeclName?) main site declaration #[declaration]
  return { introduced := binders, application, reports := ownReports, optional, nested, left,
           blocks, lift := lift.map (·, liftReports), necessity }
where
  evalPremiseTactic (stx : Syntax) : TacticM Unit := do
    let start := (← Lean.Core.getMessageLog).unreported.size
    let raiseReportedError : TacticM Unit := do
      (← Lean.Core.getMessageLog).unreported.forM (start := start) fun message => do
        if message.severity == .error then throwErrorAt stx message.data
    Tactic.tryCatch (evalTactic stx) fun error => do
      if isAbortTacticException error || error.hasSyntheticSorry then raiseReportedError
      throw error
    raiseReportedError

def applyRuleArguments (named : Array (TSyntax ``Cut.applyRuleArgument)) :
    TacticM (Array (Ident × Term)) := named.mapM fun entry => do
  let `(Cut.applyRuleArgument| ($name := $value)) := entry | throwUnsupportedSyntax
  return (name, value)

def applyRuleParts (stx : Syntax) : TacticM (Term × Array (Ident × Term) × Array Syntax) := do
  let named := stx[2].getArgs.map (⟨·⟩ : Syntax → TSyntax ``Cut.applyRuleArgument)
  return (⟨stx[1]⟩, ← applyRuleArguments named, stx[3].getArgs)

def rejectTies (reports : Array ApplyRuleGoal) : TacticM Unit := do
  for report in reports do
    if let some selection := report.run.bind (·.selections.find? (!·.tied.isEmpty)) then
      throwError (← tieError selection)

structure ApplyRulePremise where
  owner : Name

  path : Name
  goal : MVarId
  report : Option ApplyRuleGoal

partial def ApplyRuleRun.premises (cut : ApplyRuleRun) : Array ApplyRulePremise :=
  let owner := cut.application.template
  let lift : Array ApplyRulePremise := match cut.lift with
    | some (lift, reports) =>
        (reports.filter (!·.optional)).map fun report =>
          { owner := lift.application.template,
            path := report.role,
            goal := report.goal,
            report := some report }
    | none => #[]
  let own : Array ApplyRulePremise := (cut.reports.filter fun report =>
      !cut.optional.contains (report.role, false)).map
    fun report => { owner, path := report.role, goal := report.goal, report := some report }
  let blocks : Array ApplyRulePremise := cut.blocks.map fun (role, goal) =>
    { owner, path := role, goal, report := none }
  let nested : Array ApplyRulePremise := cut.nested.flatMap fun (role, inner) =>
    inner.premises.map fun premise =>
      { premise with owner, path := role ++ inner.application.template ++ premise.path }
  lift ++ own ++ blocks ++ nested

partial def ApplyRuleRun.refusedGoals (cut : ApplyRuleRun) : Array MVarId :=
  let among (application : Cut.TemplateApplication) (reports : Array ApplyRuleGoal) :=
    (reports.filter fun report => application.refused.any (·.1 == report.role)).map (·.goal)
  let lift := match cut.lift with
    | some (lift, reports) => among lift.application reports
    | none => #[]
  lift ++ among cut.application cut.reports ++ cut.nested.flatMap (·.2.refusedGoals)

partial def fillCall (template : Term) (named : Array (Ident × Term)) (cut : ApplyRuleRun)
    (stuck : Array MVarId) : TacticM (Option (MessageData × Nat)) := do
  let mut arguments : Array MessageData := #[]
  let mut added := 0
  for (name, value) in named do
    let role := name.getId.eraseMacroScopes
    if cut.blocks.any fun (block, goal) => block == role && stuck.contains goal then
      arguments := arguments.push m!"({role} := …)"
      added := added + 1
      continue
    if let some (_, inner) := cut.nested.find? (·.1 == role) then
      if let some (innerTemplate, innerNamed) ← Cut.nestedCall? value then
        if let some (call, count) ← fillCall innerTemplate innerNamed inner stuck then
          arguments := arguments.push m!"({role} := {call})"
          added := added + count
          continue
    arguments := arguments.push m!"({role} := {value})"
  for report in cut.reports do
    if stuck.contains report.goal && !named.any (·.1.getId.eraseMacroScopes == report.role) then
      let type ← instantiateMVars (← report.goal.getType)
      let value ← match type.getOptParamDefault? with
        | some value =>
            report.goal.withContext (addMessageContext m!"{value}")
        | none => pure m!"…"
      arguments := arguments.push m!"({report.role} := {value})"
      added := added + 1
  if added == 0 then return none
  return some (m!"{template} {MessageData.joinSep arguments.toList " "}", added)

def necessityLine (value : Trace.Evidence) : MetaM MessageData := do
  match ← Trace.Evidence.classify value with
  | .refuted certificate =>
      withLCtx certificate.requestContext #[] do
        addMessageContext m!"so the step it builds is refuted:\
          {indentExpr certificate.requestType}\nroute: {certificate.route.toList}\n\
          {certificate.establishes}"
  | other => Trace.Evidence.render other

def refuseOpen (saved : Tactic.SavedState) (template : Term) (named : Array (Ident × Term))
    (cut : ApplyRuleRun) : TacticM Unit := do
  if cut.left.isEmpty then return
  let premises ← cut.premises.filterM
    fun premise => do return (← instantiateMVars (.mvar premise.goal)).hasExprMVar
  if premises.isEmpty then throwError m!"apply_rule: leaves open{goalsToMessageData cut.left}"
  let necessity := cut.allNecessity
  let mut entries : Array
      (MessageData × Option Trace.Evidence × MessageData × Array Trace.Evidence) := #[]
  for premise in premises do
    let (recorded, reason) ← match premise.report with
      | none => pure (none, m!"the tactic block named for it left it open")
      | some report =>
          match report.run with
          | some run =>
              let root := run.roots[0]?.getD premise.goal
              let root :=
                if (← instantiateMVars (.mvar root)).hasExprMVar then root else premise.goal
              pure (← recordedEvidence run root, ← premiseReason run root)
          | none =>
              pure
                (none, m!"`derive` did not run there: {report.skipped.getD m!"it is no request"}")
    let head ← premise.goal.withContext do
      let type ← instantiateMVars (← premise.goal.getType)
      addMessageContext m!"`{premise.owner}` leaves `{premise.path}` open:{indentExpr type}"
    let reason ← premise.goal.withContext (addMessageContext reason)
    entries := entries.push (head, recorded, reason,
      (necessity.filter (·.1 == premise.goal)).map (·.2))
  let goals := premises.map (·.goal) ++ cut.left.toArray
  let ready ← premises.filterM fun premise => do
    let type ← instantiateMVars (← premise.goal.getType)
    return (type.find? fun part => part.isMVar && goals.contains part.mvarId!).isNone
  let refused := cut.refusedGoals.filter fun goal => premises.any (·.goal == goal)
  let refusedTypes ← refused.mapM fun goal => do instantiateMVars (← goal.getType)
  let offered := refused ++ (ready.map (·.goal)).filter fun goal =>
    !refusedTypes.any fun type => (type.find? (· == .mvar goal)).isSome
  let stuck := if offered.isEmpty then premises.map (·.goal) else offered
  let fill ← match ← fillCall template named cut stuck with
    | some (call, added) =>
        pure m!"\nFill {if added == 1 then "it" else "them"}: `apply_rule {call}`"
    | none => pure m!""
  undoKeepingDeclarations saved
  let lines ← entries.mapM fun (head, recorded, reason, carried) => do
    let line ← evidenceLine recorded reason
    let carried ← carried.mapM (necessityLine ·)
    return MessageData.joinSep (head :: line :: carried.toList) "\n"
  throwError m!"apply_rule: {MessageData.joinSep lines.toList "\n"}{fill}"

/-- Elaborate `apply_rule` by applying the named inference rule, filling the
supplied arguments and case arms, and searching for the other premises.
After `runApplyRule`, reject tied rule choices and unresolved required
premises. The resulting answer is a Lean term checked against the goal's
type. This tactic supplies no additional logical axiom. -/
@[tactic applyRule] meta def evalApplyRule : Tactic := fun stx => do
  let (template, named, arms) ← applyRuleParts stx
  let saved ← saveState
  let cut ← runApplyRule template named arms (keep := true)
  refusingFrom saved do
    rejectTies cut.allReports
    refuseOpen saved template named cut

def applyRuleGoalLines (reports : Array ApplyRuleGoal) (optional : Array (Name × Bool))
    (named : Array Name := #[]) : TacticM (MessageData × List MVarId) := do
  let mut lines := m!""
  let mut holes : List MVarId := []
  for report in reports do
    let status := match report.defaulted, report.skipped, report.left with
      | some roles, _, _ =>
          m!"default, after {MessageData.joinSep (roles.toList.map fun role => m!"`{role}`") ", "}"
      | none, some reason, _ =>
          if report.optional then
            let role := report.tag.componentsRev.headD .anonymous
            match optional.find? (·.1 == role) with
            | some (_, true) =>
                if named.contains role then m!"optional, filled by name"
                else m!"optional, filled by its `case`"
            | _ => m!"optional, empty, so `none`"
          else m!"left open: {reason}"
      | none, none, [] => m!"derived"
      | none, none, left => m!"derived, {left.length} open"
    lines := m!"{lines}\n{report.tag}: {status}"
    if let some run := report.run then
      holes := holes ++ report.left
      let entries := run.trace.filter (·.event != .hole)
      unless entries.isEmpty do
        let trace ← match report.scope with
          | some scope => scope.withContext do addMessageContext (← Trace.renderTrace entries)
          | none => Trace.renderTrace entries
        lines := lines ++ .nest 2 m!"\n{trace}"
      lines := lines ++ .nest 2 (← Trace.renderSelections run.selections)
  return (lines, holes)

partial def applyRuleReport (cut : ApplyRuleRun) (header : String := "apply_rule? applied") :
    TacticM (MessageData × List MVarId) := do
  let application := cut.application
  let filled := application.filled.toList.map fun (name, value) => m!"{name} := {value}"
  let mut lines := m!"{header} `{application.template}`"
  unless cut.introduced.isEmpty do lines := m!"{lines}\nintroduced: {cut.introduced.toList}"
  if let some (lift, _) := cut.lift then
    let liftName ← unresolveNameGlobal lift.template
    lines := m!"{lines}\nlifted: through `{liftName}` at its premise `{lift.premise}`"
  if let some law := application.gradeLaw? then
    let part := if law == ``Ch.Meaning.Rewrite.lift_source_bind_lawRefines then "source" else "continuation"
    lines := m!"{lines}\nlifted the bind's {part} from Prob to Measure"
  lines := m!"{lines}\n\
    filled: {if filled.isEmpty then m!"none" else MessageData.joinSep filled ", "}\n\
    determined: {application.determined.toList}\n\
    defaults: {application.defaulted.toList}\n\
    computed: {if application.computed.isEmpty then m!"none" else MessageData.joinSep
      (application.computed.toList.map fun (role, tactic) => m!"{role} by `{tactic}`") ", "}"
  let mut holes : List MVarId := []
  if let some (_, liftReports) := cut.lift then
    let (liftLines, liftHoles) ← applyRuleGoalLines liftReports #[]
    lines := lines ++ liftLines
    holes := holes ++ liftHoles
  let named := application.filled.map (·.1) ++ application.deferred.map (·.1)
  let (goalLines, goalHoles) ← applyRuleGoalLines cut.reports cut.optional named
  lines := lines ++ goalLines
  holes := holes ++ goalHoles
  for (role, inner) in cut.nested do
    let (innerLines, innerHoles) ← applyRuleReport inner "applied"
    lines := lines ++ m!"\n{role} := {MessageData.nest 2 innerLines}"
    holes := holes ++ innerHoles
  return (lines, holes)

def namedCallTerm (call : Syntax) : Term :=
  let arguments := call[2].getArgs.map fun argument =>
    (⟨mkNode ``Lean.Parser.Term.namedArgument
        #[mkAtom "(", argument[1], mkAtom ":=", argument[3], mkAtom ")"]⟩ : Term)
  Syntax.mkApp ⟨call[1]⟩ arguments

def armArgument? (template : Name) (roles : Array Name) (arm : Syntax) :
    Option (TSyntax ``Cut.applyRuleArgument) := do
  let [tag] := (armTags #[arm]).toList | none
  let role := holePath template tag
  guard (roles.contains role)
  let renamed := arm[1].getSepArgs[0]![1].getArgs
  let rename := if renamed.isEmpty then #[]
    else #[mkNode ``Lean.Parser.Tactic.renameI #[mkAtom "rename_i", mkNullNode renamed]]
  let tactics := rename ++ arm[3][0][0].getSepArgs
  let joined := mkNode ``Lean.Parser.Tactic.tacticSeq
    #[mkNode ``Lean.Parser.Tactic.tacticSeq1Indented #[Syntax.mkSep tactics mkNullNode]]
  let byBody := mkNode ``Lean.Parser.Term.byTactic #[mkAtom "by", joined]
  let value := match tactics with
    | #[tactic] =>
        if tactic.getKind == ``applyRule && tactic[3].getArgs.isEmpty then
          (namedCallTerm tactic).raw
        else byBody
    | _ => byBody
  return ⟨mkNode ``Cut.applyRuleArgument #[mkAtom "(", mkIdent role, mkAtom ":=", value, mkAtom ")"]⟩

def namedForm (stx : Syntax) (cut : ApplyRuleRun) : TacticM (TSyntax `tactic) := do
  let template := cut.application.template
  let roles : Array Name := cut.application.optional.map (·.1) ++ cut.reports.map (·.role)
  let mut arguments := stx[2].getArgs
  let mut remaining := #[]
  for arm in stx[3].getArgs do
    match armArgument? template roles arm with
    | some argument => arguments := arguments.push argument
    | none => remaining := remaining.push arm
  let plain :=
    if cut.left.isEmpty then stx.setKind ``applyRule |>.setArg 0 (mkAtom "apply_rule") else stx
  let call := plain.setArg 2 (mkNullNode arguments) |>.setArg 3 (mkNullNode remaining)
  return ⟨call.rewriteBottomUp (·.setInfo .none)⟩

/-- Elaborate `apply_rule?` and report how the chosen rule was applied.
The report distinguishes determined and supplied arguments, defaults, nested
rule calls, derived premises, and remaining holes. It also suggests a named
`apply_rule` form that records the choices. Unlike `apply_rule`, this query
entry point retains open obligations for inspection instead of running the
final open-premise and tie refusal checks. The generated proof term still
requires all obligations to be filled before Lean accepts a completed answer. -/
@[tactic applyRuleQuery] meta def evalApplyRuleQuery : Tactic := fun stx => do
  let token := stx[0]
  let (template, named, arms) ← applyRuleParts stx
  let cut ← runApplyRule template named arms
  let (lines, holes) ← applyRuleReport cut
  logInfoAt token m!"{lines}\n{← Trace.renderHoles holes}"
  Lean.Meta.Tactic.TryThis.addSuggestion stx (← namedForm stx cut)

end RePPL.Inference.Derive

attribute [law_rewrite shape (when := RePPL.Ch.Meaning.Rewrite.Pass.reducible)]
  RePPL.Ch.Meaning.Rewrite.Pass.reduce_lawRefines

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
