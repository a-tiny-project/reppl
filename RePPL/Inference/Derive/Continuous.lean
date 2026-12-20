module
public import RePPL.Inference.Derive.Trace
public import Lean.Meta.Tactic.Simp.Main
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Inference.Derive.Rewrite
public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Derive.Request
public import RePPL.Inference.Density.Admission
public import RePPL.Inference.Density.Range
public import RePPL.Inference.Derive.Match
public import RePPL.Ch.Meaning.Safe.Build
public import RePPL.Ch.Meaning.Safe.Images
public import RePPL.Ch.Meaning.Retry.Rule
public import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Inference.Core.Tactic.Abstraction
public import RePPL.Meta.Kernel
public import RePPL.Inference.Derive.Strategy
public meta import RePPL.Inference.Derive.Strategy
public meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Tactic.Simp
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Simp
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.CollectMVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.CollectMVars
import all Lean.Meta.ForEachExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ForEachExpr
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Contradiction
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Contradiction
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
import all Lean.Util.SortExprs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Util.SortExprs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Derive.Continuous

open Lean Elab Tactic Meta

def realizedSubject (subject : Expr) : MetaM (Option Expr) := do
  let subject := subject.consumeMData
  let projection ← match subject with
    | .proj .. => pure (some subject)
    | _ =>
        match subject.getAppFn.constName? with
        | some function =>
            if (← getProjectionFnInfo? function).isSome then
              pure ((← unfoldDefinition? subject).map (·.headBeta))
            else pure none
        | none => pure none
  let some projection := projection | return some subject
  let some component ← reduceProj? projection | return some subject
  return some (← instantiateMVars component).eta

structure PlanInstance where
  plan : Name
  applied : Expr
  binders : Array (Name × Expr)

def PlanInstance.argument (planned : PlanInstance) (binder : Name) : MetaM Expr := do
  let some (_, argument) := planned.binders.find? (·.1 == binder)
    | throwError "derive: `{MessageData.ofConstName planned.plan}` has no argument named \
      `{binder}`"
  instantiateMVars argument

def PlanInstance.isOpen (planned : PlanInstance) (binder : Name) : MetaM Bool := do
  let some (_, .mvar id) := planned.binders.find? (·.1 == binder)
    | throwError "derive: `{MessageData.ofConstName planned.plan}` has no argument named \
        `{binder}`"
  return !(← id.isAssigned) && !(← id.isDelayedAssigned)

def matchDeclaration? (declaration : Name) (goal : Expr) (stated : Expr → MetaM Expr := pure) :
    MetaM (Option PlanInstance) := do
  let function ← mkConstWithFreshMVarLevels declaration
  let type ← inferType function
  let names ← forallTelescopeReducing type fun binders _ => binders.mapM (·.fvarId!.getUserName)
  let (arguments, _, conclusion) ← forallMetaTelescopeReducing type
  let stated ← stated conclusion
  let applied := mkAppN function arguments
  let applied ← match ← (try Match.matchTerms declaration stated goal
      catch _ => pure (.error { rule := declaration, stated, found := goal })) with
    | .error _ => return none
    | .ok none => pure applied
    | .ok (some restated) =>
        if restated.definitional then pure applied
        else if stated == conclusion then mkEqMPR restated.proof applied
        else return none
  Match.takeProofs stated goal
  return some { plan := declaration, applied, binders := names.zip arguments }

def applyMatchedDeclaration (goal : MVarId) (declaration : Name) : TacticM (Option (List MVarId)) :=
  goal.withContext do
    let saved ← saveState
    try
      let .done (some matched) ← Bracket.attemptCandidate goal declaration
          (matchDeclaration? declaration (← goal.getType))
        | saved.restore
          return none
      goal.assignChecked (← instantiateMVars matched.applied)
      let mut goals := []
      for (binder, argument) in matched.binders do
        if ← matched.isOpen binder then
          goals := goals ++ [argument.mvarId!]
      return some goals
    catch _ =>
      saved.restore
      return none

def instantiatePlan? (plan : Name) (goal : Expr) : MetaM (Option PlanInstance) :=
  matchDeclaration? plan goal fun conclusion => do
    let conclusion ← whnfR conclusion
    unless conclusion.isAppOfArity ``Refinement 1 do
      throwError "derive: `{MessageData.ofConstName plan}` is not a plan: it does not \
        conclude a `Refinement`"
    return conclusion.appArg!

def planMiss? (plan : Name) (goal : Expr) : MetaM (Option MessageData) := withoutModifyingState do
  let type ← inferType (← mkConstWithFreshMVarLevels plan)
  let (_, _, conclusion) ← forallMetaTelescopeReducing type
  let conclusion ← whnfR conclusion
  unless conclusion.isAppOfArity ``Refinement 1 do return none
  match ← Match.matchTerms plan conclusion.appArg! goal with
  | .error miss => return some miss.line
  | .ok _ => return none

def closeAutoParam (argument : Expr) : TacticM Unit := do
  let .mvar goal := argument | return
  if ← goal.isAssigned then
    return
  let type ← instantiateMVars (← goal.getType)
  let some (.const tactic _) := type.getAutoParamTactic? | return
  let .ok syntax_ := evalSyntaxConstant (← getEnv) (← getOptions) tactic | return
  let saved ← saveState
  let goals ← getGoals
  try
    setGoals [← goal.replaceTargetDefEq type.appFn!.appArg!]
    Term.withoutErrToSorry <| withoutRecover <| evalTactic syntax_
    unless (← getGoals).isEmpty do
      throwError "the default left goals"
    setGoals goals
  catch _ =>
    saved.restore

def applyPlan (planned : PlanInstance) : TacticM Unit := do
  for (_, argument) in planned.binders do
    closeAutoParam argument
  for (binder, _) in planned.binders do
    if ← planned.isOpen binder then
      throwError "derive: `{MessageData.ofConstName planned.plan}` was selected for this goal, \
        but its argument `{binder}` is neither determined by the goal nor read from it"
  Request.applyRequestPlan (← instantiateMVars planned.applied) planned.plan

def goalSubjects : Array (Name × Name × (Expr → MetaM (Option Expr))) := #[
  (``Exact.Plan.Deliverable, `target, Density.Registry.interpretationSource?),
  (``Exact.Plan.DeliverableAt, `target, Density.Registry.interpretationSource?),
  (``Core.Answer, `source, fun source => pure (some source)),
  (``Exact.Tools.ChurchBound, `weight, fun weight => pure (some weight.consumeMData)),
  (``Exact.Forms.MonteCarlo.IntegrandBound, `integrand,
    fun integrand => pure (some integrand.consumeMData)),
  (``Core.Request.Realizer, `w, realizedSubject)]

def goalHead? (target : Expr) : MetaM (Option Name) := do
  if let some (program, _) ← Density.Registry.lawDeliverySource? target then
    return ← Density.Registry.termHead? program
  if let some semantic ← Density.Registry.semanticHead? target then
    unless semantic.kernel do return ← Density.Registry.termHead? semantic.program
  let head := target.getAppFn.constName
  if let some (_, binder, read) := goalSubjects.find? (·.1 == head) then
    let some argument ← Ch.Registry.Arguments.argumentNamed? head binder target | return none
    let some subject ← read argument | return none
    return ← Density.Registry.termHead? subject
  if let .forallE .. := target then
    return ← forallBoundedTelescope target (some 1) fun _ body => do
      let some program ← Density.Registry.integralSource? body | return none
      Density.Registry.termHead? program
  let some (_, left, _) := target.eq? | return none
  let some program ← Density.Registry.interpretationSource? left | return none
  Density.Registry.termHead? program

def goalCall? (target : Expr) : MetaM (Option Name) := do
  let some (_, left, _) := target.eq? | return none
  let some program ← Density.Registry.interpretationSource? left | return none
  unless Density.Registry.isCall program do
    return none
  Density.Registry.callHead? program

def registryCuts (target : Expr) : TacticM (Array (Name × TSyntax ``Parser.Tactic.tacticSeq)) := do
  let direct ← goalHead? target
  let reduced ← match direct with
    | some head => pure (some head)
    | none => do goalHead? (← Core.Decompose.Registry.headNormal target)
  let calls ← match ← goalCall? target with
    | some callee =>
        pure ((← Density.Registry.consultCalls .law callee) ++ (← Density.Registry.consultCalls .rewrite callee))
    | none => pure #[]
  let cut := Density.Kind.SummaryKind.all.toArray.filter (·.cut != .step)
  let named ← match reduced with
    | some head => Density.Registry.consultAt cut head
    | none => pure #[]
  (calls ++ named).mapM fun entry =>
    (entry.declName, ·) <$>
      match entry.kind.cut with
      | .exactOrApply =>
          `(tacticSeq| first
            | exact $(mkIdent entry.declName)
            | apply $(mkIdent entry.declName))
      | .exact | .step =>
          `(tacticSeq| first
            | exact $(mkIdent entry.declName)
            | exact $(mkIdent entry.declName) ..)

def deriveRegisteredRealizer (target : Expr) : TacticM Bool := do
  unless target.isAppOf ``Core.Request.Realizer do return false
  let some density ← Ch.Registry.Arguments.argumentNamed? ``Core.Request.Realizer `w target | return false
  let some head ← Density.Registry.termHead? density.consumeMData | return false
  for entry in ← Density.Registry.consultFor .realizer head do
    if let some goals ← applyMatchedDeclaration (← getMainGoal) entry.declName then
      replaceMainGoal goals
      return true
  return false

def deriveMassEvidence (target : Expr) : TacticM Bool := do
  unless target.isAppOf ``Exact.Weighting.MassEvidence do return false
  let main ← getMainGoal
  for lemma in [``Exact.Weighting.MassEvidence.ofNormalizablePrecomp] do
    let saved ← saveState
    if let some goals ← applyMatchedDeclaration main lemma then
      try
        setGoals goals
        for goal in goals.reverse do
          unless ← goal.isAssigned do
            if ← Bracket.isNormalizability (← goal.getType) then
              Bracket.closeNormalizable goal
        let value ← instantiateMVars (.mvar main)
        let read (binder : Name) := Ch.Registry.Arguments.argumentNamed? lemma binder value
        if let (some interpretation, some reference) :=
            (← read `interpretation, ← read `reference) then
          if reference.isMVar then
            discard <| isDefEq reference interpretation
        if (← goals.allM MVarId.isAssigned) then
          return true
      catch _ =>
        pure ()
    saved.restore
  return false

def leavesWhole (plan : Expr) (head binder : Name) (subject : Expr) : MetaM Bool := do
  let premise ← RePPL.Meta.Kernel.decidedWhnf (← mkAppM ``Refinement.Premise #[plan])
  let some other ← Ch.Registry.Arguments.argumentNamed? head binder premise | return false
  return (← instantiateMVars other) == (← instantiateMVars subject)

def registeredAt (kind : Density.Kind.SummaryKind) (value : Expr) : MetaM Bool := do
  let some head ← Density.Registry.termHead? value | return false
  return !(← Density.Registry.consultFor kind head).isEmpty

def deriveClamped (target proposal likelihood : Expr) : TacticM Bool := do
  let weight ← mkAppOptM ``Ch.Syntax.Core.Val.widen
    #[none, some (toExpr Ch.Syntax.Type.Domain.nonneg), some (toExpr Ch.Syntax.Type.Domain.all),
      some (← mkEqRefl (toExpr true)), some likelihood]
  let ranged ← match ← Density.Range.readRange? weight with
    | some range => pure (decide (0 < range.high))
    | none => pure false
  unless ranged || (← Bracket.Likelihood.Reading.ceilingBounds likelihood) do return false
  let some model ← Density.Registry.interpretationOf? target | return false
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some environment ← Ch.Registry.Arguments.argumentNamed? ``Exact.Plan.Deliverable `environment type
    | return false
  let some result ← Ch.Registry.Arguments.argumentNamed? ``Exact.Plan.Deliverable `result type
    | return false
  let clamped ← mkAppM ``Ch.Syntax.Core.Phrase.promote #[← mkAppM ``Ch.Syntax.Core.Code.normalizeOk
    #[← mkAppM ``Ch.Syntax.Core.Code.condition #[proposal, ← mkAppM ``Ch.Syntax.Core.Val.clamp #[weight]]]]
  let safety ← mkFreshExprSyntheticOpaqueMVar (← Density.Registry.safeEverywhere clamped)
  let reading ← mkAppOptM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.mk
    #[none, none, none, some environment, some result, some clamped, some safety]
  let plan ← try mkAppM ``Exact.Tools.boundedPlan #[reading] catch _ => return false
  let same ← mkEqSymm (← mkAppM ``Density.Range.normalize_condition_clamped
    #[likelihood, model, reading])
  let some (_, chosenKernel, _) := (← inferType same).eq? | return false
  let some movedType ←
      Bracket.replaceArgumentNamed? ``Exact.Plan.Deliverable `target type chosenKernel
    | return false
  let moved ← mkFreshExprSyntheticOpaqueMVar movedType
  goal.assignChecked (← mkAppM ``Exact.Plan.Deliverable.transport #[moved, same])
  replaceMainGoal [moved.mvarId!]
  Request.applyRequestPlan plan
  appendGoals [safety.mvarId!]
  return true

initialize registerTraceClass `RePPL.derive.bounded
initialize registerTraceClass `RePPL.derive.retryAccepts

def deriveBounded (target program : Expr) : TacticM Bool := do
  let site ← Density.Registry.boundedSite program
  trace[RePPL.derive.bounded] "delivery site: {program}"
  if let .unclamped proposal likelihood := site then
    return ← try commitWhen (deriveClamped target proposal likelihood) catch _ => pure false
  let .bounded proposal weight := site | return false
  trace[RePPL.derive.bounded] "bound at {weight}: {← registeredAt .bound weight}"
  unless ← registeredAt .bound weight do
    let some range ← Density.Range.readRange? weight | return false
    unless 0 < range.high do
      return false
  let some model ← Density.Registry.interpretationOf? target
    | trace[RePPL.derive.bounded] "no law reading: {target}"
      return false
  let readingType ← inferType model
  let some environment ← Ch.Registry.Arguments.argumentNamed? ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation `e readingType
    | return false
  let some result ← Ch.Registry.Arguments.argumentNamed? ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation `o readingType
    | return false
  let plan ← try
      mkAppOptM ``Exact.Tools.boundedPlan
        #[none, none, some environment, some result, some proposal, some weight, some model]
    catch error =>
      trace[RePPL.derive.bounded] "plan instantiation: {error.toMessageData}"
      return false
  try
    Request.applyRequestPlan plan
    return true
  catch error =>
    trace[RePPL.derive.bounded] "plan application: {error.toMessageData}"
    return false

def deriveThroughReturn (program integrand : Expr) : TacticM Bool := do
  let some #[_, continuation] ←
      Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.bind (← whnf program)
    | return false
  let some #[tail] ← Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.ret (← whnf continuation)
    | return false
  let some tailRange ← Density.Range.readRange? tail | return false
  let some context ← Density.Range.valueContext? integrand | return false
  let context ← whnf context
  let some returnedType ← Ch.Registry.Arguments.argumentNamed? ``List.cons `head context | return false
  let some rest ← Ch.Registry.Arguments.argumentNamed? ``List.cons `tail context | return false
  let box ← mkAppOptM ``Density.Range.Interval.Box.cons #[some returnedType, some rest,
    ← mkAppM ``Option.some #[tailRange.toExpr], ← mkAppM ``Density.Range.Interval.Box.unknown #[rest]]
  let some range ← Density.Range.readRangeIn? integrand box | return false
  let tailRange ← Term.exprToSyntax tailRange.toExpr
  let range ← Term.exprToSyntax range.toExpr
  let .ok () ← Match.ruleMatches (← getMainGoal) ``Exact.Forms.MonteCarlo.ChurchExpectation.transport
    | return false
  try commitWhen do
    evalTactic (← `(tactic| refine RePPL.Inference.Exact.Forms.MonteCarlo.ChurchExpectation.transport
      (RePPL.Inference.Exact.Forms.MonteCarlo.ChurchExpectation.throughReturn ?_ ?_ _ ?_
        (firstType := ((RePPL.Ch.Syntax.FirstOrderDecision.firstOrder? _).get (by decide +kernel)).down)
        (tailPure := rfl)
        (tailRange := $tailRange) (range := $range) (by decide +kernel) (by decide +kernel))))
    return true
  catch _ => return false

def deriveExpectation (program integrand : Expr) : TacticM Bool := do
  let integrand := integrand.consumeMData
  unless (← registeredAt .integrandBound integrand) ||
      (← Density.Range.readRange? integrand).isSome do
    return ← deriveThroughReturn program integrand
  let goal ← getMainGoal
  match ← Match.applyMatched goal ``Exact.Forms.MonteCarlo.IntegrandBound.expectation with
  | .error miss => throwError miss.line
  | .ok goals => replaceMainGoal goals
  return true

def deriveRangeBound (target : Expr) : TacticM Bool := do
  match target.getAppFn.constName with
  | ``Exact.Tools.ChurchBound =>
      let some weight ← Ch.Registry.Arguments.argumentNamed? ``Exact.Tools.ChurchBound `weight target
        | return false
      let some range ← Density.Range.readRange? weight
        | return ← Bracket.Likelihood.Reading.ceilingBound weight
      unless 0 < range.high do
        return ← Bracket.Likelihood.Reading.ceilingBound weight
      let .ok () ← Match.ruleMatches (← getMainGoal) ``Exact.Tools.ChurchBound.ofRange
        | return false
      let range ← Term.exprToSyntax range.toExpr
      evalTactic (← `(tactic| refine RePPL.Inference.Exact.Tools.ChurchBound.ofRange (by rfl) ?_
        (range := $range) (by decide +kernel) (by decide +kernel)))
      return true
  | ``Exact.Forms.MonteCarlo.IntegrandBound =>
      let some integrand ← Ch.Registry.Arguments.argumentNamed? ``Exact.Forms.MonteCarlo.IntegrandBound `integrand
          target
        | return false
      let some range ← Density.Range.readRange? integrand | return false
      let .ok () ← Match.ruleMatches (← getMainGoal) ``Exact.Forms.MonteCarlo.IntegrandBound.ofRange
        | return false
      let range ← Term.exprToSyntax range.toExpr
      evalTactic (← `(tactic| refine RePPL.Inference.Exact.Forms.MonteCarlo.IntegrandBound.ofRange (by rfl)
        (range := $range) (by decide +kernel)))
      return true
  | _ => return false

def deriveMemoDelivery (program : Expr) : TacticM Bool := do
  let some allocation ← Density.Registry.memoAllocation? program | return false
  let some #[table, continuation] ← Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.bind allocation
    | return false
  let some #[_, body] ← Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.mem table
    | return false
  if (← Density.Registry.observeMemo body) == .present ||
      (← Density.Registry.observeMemo continuation) == .present then return false
  let saved ← saveState
  let goal ← getMainGoal
  let motive ← Core.Tactic.Abstraction.abstract (← goal.getType) program
  if motive.hasLooseBVars then
    replaceMainGoal [← Bracket.setTarget goal (motive.instantiate1 allocation)]
  let rule := `RePPL.Inference.Exact.Plan.Deliverable.ofMemReads
  unless (← getEnv).contains rule do saved.restore; return false
  try
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| exact $(mkIdent rule)
      (by first | assumption |
        exact ($(mkIdent `RePPL.Inference.Memo.Plan.readPlan?) _).get (by decide +kernel))
      (by first | assumption | decide +kernel) _))
    return true
  catch error =>
    Core.Tactic.LoadFault.rethrowLoadFault error
    saved.restore
    if error.isRuntime then throw error
    return false

def deriveDeliverable (target : Expr) : TacticM Bool := do
  let some program ← timedStrategy `deliverable.source <| Density.Registry.interpretationSource? target | return false
  match ← timedStrategy `deliverable.memo <| Density.Registry.observeMemo program with
  | .present => return ← deriveMemoDelivery program
  | .unknown => return false
  | .absent => pure ()
  if (← timedStrategy `deliverable.normalized <| Density.Registry.normalizedSource? program).isSome then
    return ← timedStrategy `deliverable.bounded <| deriveBounded target program
  let goal ← getMainGoal
  match ← timedStrategy `deliverable.self <| Match.applyMatched goal ``Exact.Plan.Deliverable.self with
  | .error miss => throwError miss.line
  | .ok [] => replaceMainGoal []
  | .ok _ => throwError "derive: `Deliverable.self` leaves the interpretation open"
  return true

structure PlanReader where
  binder : Name
  read : PlanInstance → MetaM (Except MessageData Expr)

def proposalReader : PlanReader where
  binder := `proposal
  read planned := do
    let scored ← whnf (← planned.argument `scored)
    if let some #[proposal, _] ← Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.bind scored then
      return .ok proposal
    let found := match scored.getAppFn.constName? with
      | some name => m!"`{name.getString!}`"
      | none => m!"{scored}"
    return .error m!"`{MessageData.ofConstName planned.plan}` needs the scored program \
      to be a bind of a proposal; found {found}"

def lineDualReader : PlanReader where
  binder := `lineDual
  read planned := do
    let type ← instantiateMVars (← inferType (← planned.argument `lineDual))
    match ← synthInstance? type with
    | some found => return .ok found
    | none =>
        return .error m!"`{MessageData.ofConstName planned.plan}` needs a line dual \
        for the encoding, and instance search finds none of{indentExpr type}"

def drawHeadNames : Array Name := #[
  `RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian,
  `RePPL.Distributions.Normal.Direct.Code.gaussianDirect,
  `RePPL.Distributions.GaussianVector.Field.gaussianField,
  `RePPL.Distributions.GaussianVector.Network.gaussianNetwork,
  `RePPL.Distributions.DiagonalNormal.Code.diagonalNormal,
  `RePPL.Distributions.Categorical.Code.code,
  `RePPL.Distributions.Prelude.Categorical.categorical,
  ``Ch.Syntax.Core.Phrase.prim,
  ``Ch.Syntax.Core.Phrase.superpose,
  ``Ch.Syntax.Core.Phrase.mem,
  ``Ch.Syntax.Core.Phrase.memRec,
  ``Ch.Syntax.Core.Phrase.fail]

def firstDrawHead? (visited : NameSet) : Nat → Expr → MetaM (Option Name)
  | 0, _ => return none
  | fuel + 1, expr => do
      let expr := (← instantiateMVars expr).consumeMData
      match expr with
      | .letE _ _ v b _ => return ← firstDrawHead? visited fuel (b.instantiate1 v)
      | _ =>
          let expr := expr.headBeta
          if let some name := expr.getAppFn.constName? then
            if drawHeadNames.contains name then
              return some name
          if let some (_, inner) ← Ch.Surface.Program.Layer.PhraseLayer.peel? expr then
            if let some found ← firstDrawHead? visited fuel inner then
              return some found
          match expr.getAppFnArgs with
          | (``Ch.Syntax.Core.Phrase.ret, _) => return none
          | (``Ch.Syntax.Core.Phrase.subst, #[_, _, fn, _, _])
          | (``Ch.Syntax.Core.Phrase.call, #[_, _, _, fn, _])
          | (``Ch.Syntax.Core.Phrase.rename, #[_, _, fn, _, _])
          | (``Ch.Syntax.Core.Phrase.weaken, #[_, _, _, fn]) =>
              firstDrawHead? visited fuel fn
          | (``Ch.Syntax.Core.Phrase.lift, #[_, _, body])
          | (``Ch.Syntax.Core.Phrase.promote, #[_, _, body])
          | (``Ch.Syntax.Core.Phrase.normalizeTotal, #[_, _, body]) =>
              firstDrawHead? visited fuel body
          | (``Ch.Syntax.Core.Phrase.bind, #[_, _, _, _, _, src, body]) => do
              if let some found ← firstDrawHead? visited fuel src then
                return some found
              firstDrawHead? visited fuel body
          | (``Ch.Syntax.Core.Phrase.score, _) => return none
          | (``Ch.Syntax.Core.Phrase.sumCases, #[_, _, _, _, _, _, l, r]) => do
              if let some found ← firstDrawHead? visited fuel l then
                return some found
              firstDrawHead? visited fuel r
          | (``Ch.Syntax.Core.Phrase.vmap, #[_, _, _, _, _, _, body]) =>
              firstDrawHead? visited fuel body
          | (``Ch.Syntax.Core.Phrase.foldM, #[_, _, _, _, _, _, body]) =>
              firstDrawHead? visited fuel body
          | (``Ch.Syntax.Core.Phrase.fix, #[_, _, _, _, body]) =>
              firstDrawHead? visited fuel body
          | _ =>
              if let some found := expr.find? fun sub =>
                  sub.constName?.any drawHeadNames.contains then
                if let some name := found.constName? then
                  return some name
              if let some name := expr.getAppFn.constName? then
                if !visited.contains name && !(``Ch.Syntax.Core.Phrase).isPrefixOf name then
                  if let some unfolded ← unfoldDefinition? expr then
                    return ← firstDrawHead? (visited.insert name) fuel unfolded
              return none

def drawFreeReader : PlanReader where
  binder := `drawFree
  read planned := do
    let program ← planned.argument `program
    if let some drawHead ← firstDrawHead? {} 64 program then
      return .error m!"`{MessageData.ofConstName planned.plan}` refuses exact reverse gradient: \
        program draws at `{MessageData.ofConstName drawHead}`"
    return .ok (mkConst ``True.intro)

def requestPlan? (environment : Environment) (key : Name) : Option Name :=
  (Core.RequestMetadata.State.requestFactsFor? environment key).bind (·.plan?)

def planRequest (request : Expr) : MetaM Expr := do
  if request.isAppOf ``Core.Request.pullback then
    if let some inner ← Ch.Registry.Arguments.argumentNamed? ``Core.Request.pullback `r request then
      return inner
  return request

def planReaders : Array PlanReader := #[proposalReader, lineDualReader, drawFreeReader]

def qualifiedPlansFor (request : Expr) :
    MetaM (Array Core.RequestMetadata.State.QualifiedPlan) := do
  let some (anchor, form) ← Core.RequestMetadata.qualifiedKey? request | return #[]
  return Core.RequestMetadata.State.qualifiedPlansAt (← getEnv) anchor form

def readQualifiedPlan? (row : Core.RequestMetadata.State.QualifiedPlan) (goal : Expr) :
    MetaM (Option (Except MessageData PlanInstance)) := do
  let some planned ← instantiatePlan? row.plan goal | return none
  for binder in row.readers do
    let some reader := planReaders.find? (·.binder == binder)
      | return some (.error m!"`{MessageData.ofConstName row.plan}` reads `{binder}`, and no \
          plan reader supplies it")
    unless ← planned.isOpen reader.binder do
      continue
    let argument ← planned.argument reader.binder
    match ← reader.read planned with
    | .ok value =>
        unless ← isDefEq argument value do
          return some (.error m!"`{MessageData.ofConstName row.plan}` reads `{reader.binder}` \
            from the goal, but{indentExpr value}\ndoes not have its type")
    | .error reason => return some (.error reason)
  return some (.ok planned)

def deriveQualifiedAnswer (target request : Expr) : TacticM Bool := do
  for row in ← qualifiedPlansFor request do
    let saved ← saveState
    let some (.ok planned) ← readQualifiedPlan? row target
      | saved.restore
        continue
    applyPlan planned
    return true
  return false

def answerHoleExplanation (hole : MVarId) : TacticM (Option MessageData) := hole.withContext do
  let target ← instantiateMVars (← hole.getType)
  let some request ← Ch.Registry.Arguments.argumentNamed? ``Core.Answer `r (← whnf target) | return none
  let request ← planRequest request
  if let some plan := requestPlan? (← getEnv) request.getAppFn.constName then
    return ← planMiss? plan target
  let mut reasons : Array MessageData := #[]
  for row in ← qualifiedPlansFor request do
    if let some (.error reason) ← withoutModifyingState (readQualifiedPlan? row target) then
      reasons := reasons.push reason
  if reasons.isEmpty then
    return none
  return some (MessageData.joinSep reasons.toList Format.line)

def deriveContinuousAnswer (target subject request : Expr) : TacticM Bool := do
  unless subject.isAppOf ``Core.Law.churchLawSubject do return false
  let request ← planRequest request
  if let some plan := requestPlan? (← getEnv) request.getAppFn.constName then
    let saved ← saveState
    let some planned ← instantiatePlan? plan target
      | saved.restore
        return false
    applyPlan planned
    return true
  deriveQualifiedAnswer target request

def evaluatePhrases (goal : MVarId) : MetaM (Option MVarId) := do
  let some arms ← getSimpExtension? `phrase_eval | return some goal
  let some arm ← Simp.getSimprocExtension? `phrase_eval | return some goal
  let context ← Simp.mkContext {} (simpTheorems := #[← arms.getTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (result, _) ← simpGoal goal context (simprocs := #[← arm.getSimprocs])
  return result.map Prod.snd

structure SteadyNames where
  steady : Name := `RePPL.Inference.ADEV.Dual.Admissibility.Steady
  steadyConstant : Name := `RePPL.Inference.ADEV.Dual.Admissibility.Steady.of_constant

def steadyNames : SteadyNames := {}

partial def closeComputed (goal : MVarId) : MetaM Bool := do
  if (← instantiateMVars (← goal.getType)).isAppOf steadyNames.steady then
    let [constant] ← goal.apply
        (← mkConstWithFreshMVarLevels steadyNames.steadyConstant)
      | return false
    return ← closeComputed constant
  let target ← whnf (← goal.getType)
  let goal ← Bracket.setTarget goal target
  if target.isConstOf ``True then
    goal.assignChecked (mkConst ``True.intro)
    return true
  if target.isAppOfArity ``And 2 then
    let conjuncts ← goal.apply (mkConst ``And.intro)
    return ← conjuncts.allM (closeComputed)
  if target.isAppOfArity ``Or 2 then
    for side in [``Or.inl, ``Or.inr] do
      let saved ← saveState
      try
        if let [chosen] ← goal.apply (← mkConstWithFreshMVarLevels side) then
          if ← closeComputed chosen then
            return true
      catch _ => pure ()
      saved.restore
    return false
  if target.isForall then
    let (_, body) ← goal.intro1
    return ← closeComputed body
  if target.isAppOfArity ``Eq 3 then
    try
      goal.refl
      return true
    catch _ =>
      pure ()
    unless (← instantiateMVars target).find? (·.isAppOf ``Ch.Syntax.Core.Phrase.eval) |>.isSome do
      return false
    let some evaluated ← evaluatePhrases goal | return true
    try
      evaluated.refl
      return true
    catch _ =>
      return false
  return false

def closeAlong (goal : MVarId) : TacticM Bool := Core.Tactic.LoadFault.keepWhen (closeComputed goal)

partial def conjuncts (evidence : Expr) (depth : Nat := 2) : MetaM (Array Expr) := do
  let mut found := #[evidence]
  if depth == 0 then return found
  let type ← whnf (← inferType evidence)
  if type.isAppOfArity ``And 2 then
    found := found ++ (← conjuncts (← mkAppM ``And.left #[evidence]) (depth - 1))
    found := found ++ (← conjuncts (← mkAppM ``And.right #[evidence]) (depth - 1))
  return found

def closeWithin (goal : MVarId) : MetaM Bool := Core.Tactic.LoadFault.keepWhen do
  let (#[_, inside], goal) ← goal.introNP 2 | return false
  goal.withContext do
    let target ← goal.getType
    if (← whnf target).isConstOf ``True then
      goal.assignChecked (mkConst ``True.intro)
      return true
    for candidate in ← conjuncts (.fvar inside) do
      if ← isDefEq (← inferType candidate) target then
        goal.assignChecked candidate
        return true
    return false

def closeCovers (goal : MVarId) : MetaM Bool := Core.Tactic.LoadFault.keepWhen do
  let (#[parameter], goal) ← goal.introNP 1 | return false
  goal.withContext do
    let target ← goal.getType
    if (← whnf target).isConstOf ``True then
      goal.assignChecked (mkConst ``True.intro)
      return true
    unless (← whnf (← inferType (.fvar parameter))).isAppOf ``Subtype do
      return false
    for candidate in ← conjuncts (← mkAppM ``Subtype.property #[.fvar parameter]) do
      if ← isDefEq (← inferType candidate) target then
        goal.assignChecked candidate
        return true
    return false

def taggedAs (goal : MVarId) (name : String) : MetaM Bool := do
  let .str _ last ← goal.getTag | return false
  return last == name

inductive CoverFill where

  | filled (goals : List MVarId)

  | uncovered (condition : Expr)

def CoverFill.goals? : CoverFill → TacticM (Option (List MVarId))
  | .filled goals => pure (some goals)
  | .uncovered _ => pure none

def coverRewrite (goal : MVarId) (declaration : Name)
    (rule : Name := ``Exact.Plan.DeliverableAt.ofRewrite) : TacticM (Option CoverFill) := do
  let .ok goals ← try Match.applyMatched goal rule
    catch _ => return none
    | return none
  let some same ← goals.findM? (taggedAs · "same") | return none
  let some within ← goals.findM? (taggedAs · "within") | return none
  let rewrite ← mkConstWithFreshMVarLevels declaration
  let form ← Density.Registry.rewriteForm? (← inferType rewrite)
  let mut equation := same
  try
    if form != some .onDomain then
      let .ok [global] ← Match.applyMatched equation ``Density.Registry.RewriteForm.pointwise_onDomain
        | return none
      equation := global
    if form == some .kernel then
      let .ok [kernel] ← Match.applyMatched equation ``Density.Registry.RewriteForm.kernel_pointwise
        | return none
      equation := kernel
    let .done (.ok premises) ← Bracket.attemptCandidate goal declaration
        (Match.applyMatched equation declaration)
      | return none
    unless ← closeCovers within do
      return some (.uncovered (← instantiateMVars (← within.getType)))
    return some (.filled (← (goals ++ premises).filterM fun goal => return !(← goal.isAssigned)))
  catch _ => return none

def coverRewriteUsing {α : Type} (goal : MVarId) (declaration rule : Name)
    (accept : CoverFill → TacticM (Option α)) : TacticM (Option α) := do
  let saved ← saveState
  if let some fill ← coverRewrite goal declaration rule then
    if let some value ← accept fill then return some value
  saved.restore
  return none

def uncoveredDeliveries (goal : MVarId) : TacticM (Array (Name × Expr)) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some kernel ← Ch.Registry.Arguments.argumentNamed? ``Exact.Plan.DeliverableAt `target target
    | return #[]
  let some program ← Density.Registry.interpretationSource? kernel | return #[]
  let some head ← Density.Registry.callHead? program | return #[]
  let mut uncovered := #[]
  for entry in ← Density.Registry.consultFor .rewrite head do
    let found ← withoutModifyingState <|
      coverRewriteUsing goal entry.declName ``Exact.Plan.DeliverableAt.ofRewrite fun
          | .uncovered condition => some <$> instantiateMVars condition
          | .filled _ => pure none
    if let some condition := found then
      uncovered := uncovered.push (entry.declName, condition)
  return uncovered

def deliveryHoleExplanation (hole : MVarId) : TacticM (Option MessageData) := hole.withContext do
  let uncovered ← uncoveredDeliveries hole
  if uncovered.isEmpty then return none
  let mut lines := m!""
  for (rewrite, condition) in uncovered do
    lines := m!"{lines}\nthe rewrite `{MessageData.ofConstName rewrite}` does not hold at \
        every point the request encodes; it leaves{indentExpr condition}"
  return some m!"{← Trace.holeExplanation hole}{lines}"

def deriveDeliverableAt (target : Expr) (automatic : Bool) : TacticM Bool := do
  let some program ← Density.Registry.interpretationSource? target | return false
  let goal ← getMainGoal
  let saved ← saveState
  try
    let .ok [global] ← timedStrategy `deliverable.restrict <| Match.applyMatched goal ``Exact.Plan.Deliverable.restrict
      | saved.restore
    replaceMainGoal [global]
    if ← deriveDeliverable target then
      return true
  catch _ => pure ()
  saved.restore
  unless automatic do
    return false
  let some head ← Density.Registry.callHead? program | return false
  for entry in ← Density.Registry.consultFor .rewrite head do
    if let some goals ← coverRewriteUsing goal entry.declName ``Exact.Plan.DeliverableAt.ofRewrite CoverFill.goals? then
      replaceMainGoal goals
      return true
  return false

initialize registerTraceClass `RePPL.derive.lawDelivery

def deriveLawDelivery (target : Expr) (automatic : Bool) : TacticM Bool := do
  let some (program, _) ← Density.Registry.deliveryLawSource? target | return false
  let saved ← saveState
  try
    let bridge := `RePPL.Inference.Exact.Sampler.Law.deliverKernelAt
    if (← getEnv).contains bridge then
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
        refine $(mkIdent bridge) _ _
          (by first | assumption | first_order) _ _ _ _ ?_))
      let goals ← getUnsolvedGoals
      if let [goal] := goals then
        let type ← instantiateMVars (← goal.getType)
        if let some kernel ← Ch.Registry.Arguments.argumentNamed?
            ``Exact.Plan.DeliverableAt `target type then
          discard <| deriveDeliverableAt kernel automatic
      return true
  catch error =>
    Core.Tactic.LoadFault.rethrowLoadFault error
    if error.isRuntime then throw error
    trace[RePPL.derive.lawDelivery] "kernel bridge: {error.toMessageData}"
    saved.restore
  match ← Density.Registry.observeMemo program with
  | .present | .unknown => return false
  | .absent => pure ()
  if (← Density.Registry.normalizedSource? program).isSome then return false
  match ← Match.applyMatched (← getMainGoal) ``Exact.Delivery.selfAt with
  | .error _ => return false
  | .ok [] => replaceMainGoal []; return true
  | .ok _ => throwError "derive: law delivery leaves its source safety open"

def directionalNeighborhoodName : Name :=
  `RePPL.Inference.ADEV.Requests.Directional.DirectionalNeighborhood

def directionalNeighborhoodLeftName : Name :=
  `RePPL.Inference.ADEV.Requests.Directional.DirectionalNeighborhood.left

def directionalNeighborhoodRightName : Name :=
  `RePPL.Inference.ADEV.Requests.Directional.DirectionalNeighborhood.right

def directionalNeighborhoodPositiveName : Name :=
  `RePPL.Inference.ADEV.Requests.Directional.DirectionalNeighborhood.positive

def directionalNeighborhoodAndName : Name :=
  `RePPL.Inference.ADEV.Requests.Directional.DirectionalNeighborhood.and

def directionalNeighborhoodOfForallName : Name :=
  `RePPL.Inference.ADEV.Requests.Directional.DirectionalNeighborhood.of_forall

def coordinateRules : Array (Name × Name) := #[
  (directionalNeighborhoodLeftName, ``Prod.fst),
  (directionalNeighborhoodRightName, ``Prod.snd)]

def coordinateTelescope (rule : Name) : MetaM (Expr × Array (Name × Expr) × Expr) := do
  let law ← mkConstWithFreshMVarLevels rule
  let type ← inferType law
  let names ← forallTelescope type fun binders _ => binders.mapM (·.fvarId!.getUserName)
  let (arguments, _, conclusion) ← forallMetaTelescope type
  return (law, names.zip arguments, conclusion)

def checkCoordinateRule (rule : Name) : MetaM Unit := withoutModifyingState do
  unless (← getEnv).contains rule do return
  let (_, named, conclusion) ← coordinateTelescope rule
  unless conclusion.isAppOf directionalNeighborhoodName do return
  for binder in [`valid, `neighborhood] do
    unless named.any (·.1 == binder) do
      throwError "derive: the neighborhood law `{MessageData.ofConstName rule}` concludes \
        a neighborhood but has no argument named `{binder}`"

def throughCoordinate (goal : MVarId) (rule projection : Name) : MetaM (Option MVarId) := do
  let target ← instantiateMVars (← goal.getType)
  let some valid ← Ch.Registry.Arguments.argumentNamed? directionalNeighborhoodName `valid target
    | return none
  let .forallE name domain _ _ ← whnf (← inferType valid) | return none
  let condition? ← withLocalDeclD name domain fun parameter => do
    let component ← mkAppM projection #[parameter]
    let body ← Core.Tactic.Abstraction.abstract (mkApp valid parameter).headBeta component
    if body.containsFVar parameter.fvarId! then
      return none
    return some (Expr.lam `coordinate (← inferType component) body .default)
  let some condition := condition? | return none
  let (law, named, conclusion) ← coordinateTelescope rule
  let some (_, coordinate) := named.find? (·.1 == `valid) | return none
  let some (_, neighborhood) := named.find? (·.1 == `neighborhood) | return none
  coordinate.mvarId!.assignChecked condition
  unless ← isDefEq conclusion target do
    return none
  unless ← isDefEq (← inferType coordinate) (← inferType condition) do
    return none
  goal.assignChecked (mkAppN law (named.map (·.2)))
  return some neighborhood.mvarId!

partial def closeNeighborhood (goal : MVarId) (evidence : Expr) (depth : Nat := 4) :
    MetaM Bool := do
  if depth == 0 then return false
  let positive ← Core.Tactic.LoadFault.keepWhen do
    let positive ← mkAppM directionalNeighborhoodPositiveName
      #[evidence]
    if ← isDefEq (← goal.getType) (← inferType positive) then
      goal.assignChecked positive
      return true
    return false
  if positive then return true
  let split ← Core.Tactic.LoadFault.keepWhen do
    match ← goal.apply (← mkConstWithFreshMVarLevels directionalNeighborhoodAndName) with
    | [first, second] =>
        pure ((← closeNeighborhood first (← mkAppM ``And.left #[evidence]) (depth - 1)) &&
          (← closeNeighborhood second (← mkAppM ``And.right #[evidence]) (depth - 1)))
    | _ => pure false
  if split then return true
  for (rule, projection) in coordinateRules do
    let closed ← Core.Tactic.LoadFault.keepWhen do
      let some inner ← throughCoordinate goal rule projection | pure false
      closeNeighborhood inner evidence (depth - 1)
    if closed then return true
  return false

def closeNeighborhoods (goal : MVarId) : MetaM Bool := do
  unless (← getEnv).contains directionalNeighborhoodName do return false
  for (rule, _) in coordinateRules do
    checkCoordinateRule rule
  let everywhere ← Core.Tactic.LoadFault.keepWhen do
    let [trivially] ← goal.apply
        (← mkConstWithFreshMVarLevels directionalNeighborhoodOfForallName)
      | return false
    let (_, trivially) ← trivially.intro1
    if (← whnf (← trivially.getType)).isConstOf ``True then
      trivially.assignChecked (mkConst ``True.intro)
      return true
    return false
  if everywhere then return true
  Core.Tactic.LoadFault.keepWhen do
    let (point, inner) ← goal.intro1
    inner.withContext do closeNeighborhood inner (← mkAppM ``Subtype.property #[.fvar point])

def reflectStep (goal : Expr) (build subject whole wholeSubject : Name) (supply : String)
    (automatic : Bool) : TacticM Bool := do
  let saved ← saveState
  let some planned ← timedStrategy `reflect.plan <| instantiatePlan? build goal
    | saved.restore
      return false
  if !automatic then
    saved.restore
    throwError "derive: continuous reflection is disabled by only; supply {supply}"
  let subject ← planned.argument subject
  if ← timedStrategy `reflect.whole <| leavesWhole (← instantiateMVars planned.applied) whole wholeSubject subject then
    saved.restore
    return false
  timedStrategy `reflect.apply <| applyPlan planned
  return true

def contextLength? (context : Expr) : Nat → MetaM (Option Nat)
  | 0 => return none
  | fuel + 1 =>
      do
        match (← whnf context).getAppFnArgs with
        | (``List.nil, _) => return some 0
        | (``List.cons, #[_, _, rest]) => return (← contextLength? rest fuel).map (· + 1)
        | _ => return none

def splitVar (goal : MVarId) (boundVar : FVarId) : Nat → MetaM (Array MVarId)
  | 0 => throwError "a variable past the context's length"
  | fuel + 1 =>
      do
        let subgoals ← goal.cases boundVar
        subgoals.foldlM (init := #[]) fun goals subgoal => do
          unless subgoal.ctorName == some ``Ch.Syntax.Core.Var.tail do
            return goals.push subgoal.mvarId
          let some (.fvar inner) := subgoal.fields.back? | throwError "no inner variable"
          return goals ++ (← splitVar subgoal.mvarId inner fuel)

def imageSubstitution? (type : Expr) : Option Expr :=
  match type.consumeMData with
  | .forallE _ _ (.forallE _ _ body _) _ =>
      if !body.isAppOf ``Ch.Meaning.Safe || body.getAppNumArgs < 2 then none
      else match body.appFn!.appArg!.consumeMData with
        | .app (.app substitution (.bvar 1)) (.bvar 0) =>
            if substitution.hasLooseBVars then none else some substitution
        | _ => none
  | _ => none

/-- A term read up to beta and eta at its head: `fun x => f x` is `f`, and
`(fun x => b) a` is `b[a/x]`, however they nest. -/
partial def etaBetaHead (term : Expr) : Expr :=
  match term.consumeMData with
  | .lam _ _ body _ =>
      match body.consumeMData.headBeta with
      | .app function (.bvar 0) =>
          if function.hasLooseBVar 0 then term else etaBetaHead (function.lowerLooseBVars 1 1)
      | _ => term
  | stripped =>
      let reduced := stripped.headBeta
      if reduced == stripped then stripped else etaBetaHead reduced

def imageRule? (substitution : Expr) : Option Name :=
  let head := etaBetaHead substitution
  match head.getAppFn.constName? with
  | some ``Ch.Syntax.Binding.Substitution.single => some ``Ch.Meaning.Safe.Images.single
  | some ``Ch.Syntax.Binding.Substitution.lift => some ``Ch.Meaning.Safe.Images.lift
  | some ``Ch.Syntax.Binding.Substitution.comp => some ``Ch.Meaning.Safe.Images.comp
  | some ``Ch.Syntax.Binding.Substitution.id => some ``Ch.Meaning.Safe.Images.id
  | some ``Ch.Syntax.Binding.Substitution.empty => some ``Ch.Meaning.Safe.Images.closed
  | some ``Ch.Syntax.Binding.Assignment.substitution =>
      match head.getAppArgs[2]?.map (fun a => (etaBetaHead a).getAppFn.constName?) with
      | some (some ``Ch.Syntax.Binding.Assignment.cons) =>
          some ``Ch.Meaning.Safe.Images.assignment_cons
      | some (some ``Ch.Syntax.Binding.Assignment.base) =>
          some ``Ch.Meaning.Safe.Images.assignment_base
      | some (some ``Ch.Syntax.Binding.Assignment.nil) =>
          some ``Ch.Meaning.Safe.Images.assignment_nil
      | some (some ``Ch.Syntax.Binding.Assignment.id) =>
          some ``Ch.Meaning.Safe.Images.assignment_id
      | _ => none
  | _ => none

def splitImageGoals (images : MVarId) : MetaM (Option (Array MVarId)) := do
  let saved ← saveState
  let split : MetaM (Option (Array MVarId)) := do
    let (#[_, boundVar], goal) ← images.introN 2 | return none
    let varType ← goal.withContext do whnf (← inferType (.fvar boundVar))
    let some source := varType.getAppArgs[0]? | return none
    let some length ← Continuous.contextLength? source 64 | return none
    return some (← Continuous.splitVar goal boundVar (length + 1))
  let goals ← try split catch _ => pure none
  if goals.isNone then saved.restore
  return goals

partial def safeImageGoals (images : MVarId) : MetaM (Option (Array MVarId)) := do
  let type ← instantiateMVars (← images.getType)
  let some rule := (imageSubstitution? type).bind imageRule? | splitImageGoals images
  let saved ← saveState
  let law ← mkConstWithFreshMVarLevels rule
  let lawType ← inferType law
  let applied ← images.withContext do
    let (arguments, _, conclusion) ←
      forallMetaBoundedTelescope lawType (lawType.getNumHeadForalls - 2)
    unless ← isDefEq conclusion type do return none
    images.assignChecked (← instantiateMVars (mkAppN law arguments))
    let mut premises := #[]
    for argument in arguments.reverse do
      let .mvar premise ← instantiateMVars argument | continue
      let stated ← instantiateMVars (← premise.getType)
      if stated.isForall then
        premises := premises.push (premise, true)
      else
        let read ← if stated.getAppNumArgs < 2 then pure stated
          else pure (mkApp2 stated.appFn!.appFn! (← whnfR stated.appFn!.appArg!) stated.appArg!)
        let leaf ← mkFreshExprSyntheticOpaqueMVar read
        premise.assignChecked leaf
        premises := premises.push (leaf.mvarId!, false)
    return some premises
  let some premises := applied
    | saved.restore
      return ← splitImageGoals images
  premises.foldlM (init := some #[]) fun goals (premise, nested) => do
    let below ← if nested then pure ((← safeImageGoals premise).getD #[premise]) else pure #[premise]
    return goals.map (· ++ below)

def lawSafeFact (declName : Name) : MetaM Bool := do
  let statement ← inferType (← mkConstWithFreshMVarLevels declName)
  forallTelescope statement fun _ conclusion => do
    let some semantic ← Density.Registry.semanticHead? conclusion | return false
    return semantic.head == ``Ch.Meaning.Safe && !semantic.kernel

partial def calledFunction (program : Expr) : MetaM Expr := do
  match ← Ch.Surface.Program.Layer.PhraseLayer.peel? program with
  | some (.subst _, function) => return function
  | some (_, inner) => calledFunction inner
  | none => return program.consumeMData

partial def safeAt? (fact stated program : Expr) : MetaM (Option (Expr × Option Expr)) := do
  if ← withTransparency .instances (isDefEq stated program) then
    return some (fact, none)
  match ← Ch.Surface.Program.Layer.PhraseLayer.peel? program with
  | some (.subst substitution, function) =>
      unless ← withTransparency .instances (isDefEq stated function) do return none
      let subst ← mkConstWithFreshMVarLevels ``Ch.Meaning.Safe.subst
      let (arguments, _, _) ← forallMetaTelescope (← inferType subst)
      let #[phrase, map, images, safe] := arguments.extract (arguments.size - 4) arguments.size
        | return none
      unless ← isDefEq phrase function <&&> isDefEq map substitution <&&> isDefEq safe fact do
        return none
      return some (← instantiateMVars (mkAppN subst arguments), some images)
  | some (layer, inner) =>
      let some contextMap := layer.renaming? | return none
      let some (proof, images) ← safeAt? fact stated inner | return none
      return some (← mkAppM ``Ch.Meaning.Safe.rename #[inner, contextMap, proof], images)
  | none => return none

def isUnconditionalProbSafeFact (declName : Name) : MetaM Bool := do
  let info ← getConstInfo declName
  unless info.levelParams.isEmpty && !info.type.isForall do return false
  let some phrase := Ch.Meaning.Safe.TacticAttr.safePhrase? info.type | return false
  unless (info.type.getArg! 3).isAppOf ``Probability.Measure.Set.univ do return false
  let phraseType ← whnfR (← inferType phrase)
  unless phraseType.isAppOfArity ``Ch.Syntax.Core.Phrase 2 do return false
  let judgment ← whnfR (phraseType.getArg! 1)
  return judgment.isAppOfArity ``Ch.Syntax.Core.Judgment.code 2 &&
    (← whnfR (judgment.getArg! 0)).isConstOf ``Ch.Syntax.Type.Grade.prob

def unconditionalProbSafeRules (head : Name) : MetaM (Array Name) := do
  if (← getEnv).isConstructor head then return #[]
  (Ch.Meaning.Safe.TacticAttr.safeRules (← getEnv) head).filterM isUnconditionalProbSafeFact

def registeredSafetyFacts (head : Name) : MetaM (Array Name) := do
  return (← Density.Registry.consultFor .interpretation head).map (·.declName) ++
    (← unconditionalProbSafeRules head)

def closeRegisteredSafe (program region : Expr) (facts : Option (Array Name) := none) :
    TacticM Bool := do
  let program := (← instantiateMVars program).consumeMData
  let some head ← Density.Registry.termHead? (← calledFunction program) | return false
  let goal ← getMainGoal
  for declName in facts.getD (← registeredSafetyFacts head) do
    unless facts.isSome || (← lawSafeFact declName) do
      continue
    let closed ← Core.Tactic.LoadFault.keepWhen do
      let fact ← mkConstWithFreshMVarLevels declName
      let (premises, _, conclusion) ← forallMetaTelescope (← inferType fact)
      let read ← whnfR conclusion
      let interpretation :=
        read.isAppOfArity ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation 6
      let registered ← if interpretation then
          mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.safe #[mkAppN fact premises]
        else pure (mkAppN fact premises)
      let some stated ← if interpretation then pure (some (read.getArg! 5))
        else (·.map (·.1)) <$> Density.Registry.safeGoal? conclusion | return false
      let some (proof, images) ← safeAt? registered stated program | return false
      let proof ← Density.Registry.safeOn proof program region
      unless ← isDefEq (← inferType proof) (← goal.getType) do
        return false
      goal.assignChecked proof
      let opened ← premises.filterMapM fun premise => do
        let .mvar hole ← instantiateMVars premise | return none
        return if ← hole.isAssigned then none else some hole
      let imaged ← match images with
        | some images =>
            if ← images.mvarId!.isAssigned then pure #[]
            else pure ((← Continuous.safeImageGoals images.mvarId!).getD #[images.mvarId!])
        | none => pure #[]
      replaceMainGoal (← Request.exposeRequestGoals ((opened ++ imaged).foldl (fun goals goal =>
        if goals.contains goal then goals else goals.push goal) #[]).toList)
      return true
    if closed then
      return true
  return false

def definedBody? (program : Expr) : MetaM (Option Expr) := do
  let .const head levels := program.getAppFn | return none
  if let some body ← Density.Registry.definitionBody? program then
    return some body
  let .defnInfo info ← getConstInfo head | return none
  if info.safety != .safe || (← getReducibilityStatus head) == .irreducible then
    return none
  if ← isRecursiveDefinition head then
    let some unfolded ← withTransparency .default <| unfoldDefinition? program | return none
    let node ← whnfR unfolded
    let .const constructor _ := node.getAppFn | return none
    let some (.ctorInfo constructorInfo) := (← getEnv).find? constructor | return none
    return if constructorInfo.induct == ``Ch.Syntax.Core.Phrase then some node else none
  return some ((info.value.instantiateLevelParams info.levelParams levels).beta
    program.getAppArgs)

partial def opensToRestatedNode (body : Expr) : MetaM Bool := do
  let node ← whnfR body
  let .const head _ := node.getAppFn | return false
  if let some (.ctorInfo info) := (← getEnv).find? head then
    return info.induct == ``Ch.Syntax.Core.Phrase && head != ``Ch.Syntax.Core.Phrase.promote &&
      head != ``Ch.Syntax.Core.Phrase.fix
  let some inner ← definedBody? node | return false
  opensToRestatedNode inner

def namedBody? (program : Expr) : MetaM (Option Expr) := do
  let .const head _ := program.getAppFn | return none
  let some body ← definedBody? program | return none
  unless (``RePPL.Ch.Syntax.Core.Phrase).isPrefixOf head || (``RePPL.Ch.Syntax.Core.Code).isPrefixOf head do
    return some body
  return if ← opensToRestatedNode body then some body else none

def openedConstants? (head : Name) : MetaM (Option (Array Name)) := do
  let info ← getConstInfo head
  forallTelescope info.type fun arguments conclusion => do
    unless (← whnfR conclusion).isAppOf ``Ch.Syntax.Core.Phrase do return none
    let program := mkAppN (.const head (info.levelParams.map .param)) arguments
    return (← namedBody? program).map (·.getUsedConstants)

partial def reachesLawFact (laws : Array Name) (record : IO.Ref Bracket.OccurrenceRecord)
    (head : Name) : MetaM Bool := do
  if laws.contains head then return true
  if let some known := (← record.get).reaches[head]? then return known
  record.modify fun known => { known with reaches := known.reaches.insert head false }
  let found ← match ← openedConstants? head with
    | some used => used.anyM (reachesLawFact laws record)
    | none => pure false
  record.modify fun known => { known with reaches := known.reaches.insert head found }
  return found

def callsLawFact (phrases : Array Expr) : MetaM Bool := do
  let key : Option Nat := (← getOptions).get? Bracket.occurrenceRunKey
  let registry := Density.Registry.summaries (← getEnv)
  let kept := (key.bind ((← Bracket.occurrenceRuns.get)[·]?)).filter fun record =>
    record.registry.size == registry.size && record.registry == registry
  let record ← IO.mkRef (kept.getD { registry })
  let laws ← match (← record.get).laws with
    | some laws => pure laws
    | none =>
        do
          let churchLaws ← (Density.Registry.summaries (← getEnv)).filterMapM fun entry => do
            return if entry.kind == .termination ||
                (entry.kind == .interpretation && (← lawSafeFact entry.declName))
              then some entry.head else none
          let safePairs := (Ch.Meaning.Safe.TacticAttr.safeRuleExtension.getState (← getEnv)).foldl
            (init := #[]) fun acc head rules => acc.push (head, rules)
          let extraLaws ← safePairs.filterMapM fun (head, rules) => do
            if (← getEnv).isConstructor head || churchLaws.contains head then return none
            return if ← rules.anyM isUnconditionalProbSafeFact then some head else none
          let laws := churchLaws ++ extraLaws
          record.modify ({ · with laws := some laws })
          pure laws
  let used := (← phrases.mapM instantiateMVars).foldl (· ++ ·.getUsedConstants) #[]
  let found ← used.anyM (reachesLawFact laws record)
  if let some key := key then Bracket.occurrenceRuns.modify (·.insert key (← record.get))
  return found

def callsNamedProgram (phrases : Array Expr) : MetaM Bool := do
  let sites ← IO.mkRef (#[] : Array Expr)
  for phrase in phrases do
    (← instantiateMVars phrase).forEach fun sub => do
      if (← Ch.Surface.Program.Layer.PhraseLayer.peel? sub).isSome then
        let callee ← calledFunction sub
        if callee.isConst && !callee.hasLevelParam && !callee.hasLevelMVar then
          sites.modify fun known => if known.contains callee then known else known.push callee
  (← sites.get).anyM
    fun callee => do return (← Density.Registry.namedProgram callee) && (← namedBody? callee).isSome

def calleeSite? (site : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let some (program, region) ← Density.Registry.safeGoal? site | return none
  let program := (← instantiateMVars program).consumeMData
  let callee ← calledFunction program
  let .const head _ := callee | return none
  if callee == program || callee.hasLevelParam || callee.hasLevelMVar ||
      !(← Density.Registry.namedProgram callee) then
    return none
  if ← (← Density.Registry.consultFor .interpretation head).anyM (lawSafeFact ·.declName) <||>
      (return !(← unconditionalProbSafeRules head).isEmpty) then
    return none
  let some _ ← namedBody? callee | return none
  return some (program, region, callee)

def unfoldToRegistered (program region : Expr) : TacticM Bool := do
  let program := (← instantiateMVars program).consumeMData
  let (named, substitution) := match ← Ch.Surface.Program.Layer.PhraseLayer.peel? program with
    | some (.subst substitution, function) => (function, some substitution)
    | _ => (program, none)
  let some body ← namedBody? named | return false
  if body == named then
    return false
  unless ← callsLawFact #[body] <||> callsNamedProgram #[body] do
    return false
  let goal ← getMainGoal
  Core.Tactic.LoadFault.keepWhen do
    let target ← goal.getType
    let (opened, proof, images) ← match substitution with
      | some substitution => do
        let opened ← mkFreshExprSyntheticOpaqueMVar (← Density.Registry.safeEverywhere body)
        let subst ← mkConstWithFreshMVarLevels ``Ch.Meaning.Safe.subst
        let (arguments, _, _) ← forallMetaTelescope (← inferType subst)
        let #[phrase, map, images, safe] := arguments.extract (arguments.size - 4) arguments.size
          | return false
        unless ← isDefEq phrase named <&&> isDefEq map substitution <&&> isDefEq safe opened do
          return false
        let proof ← Density.Registry.safeOn (← instantiateMVars (mkAppN subst arguments)) program region
        pure (opened, proof, some images)
      | none => do
        let opened ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Ch.Meaning.Safe #[body, region])
        pure (opened, opened, none)
    unless ← isDefEq (← inferType proof) target do
      return false
    goal.assignChecked (← mkAppOptM ``Trace.unfoldStep #[target, proof])
    let imaged ← match images with
      | some images =>
          if ← images.mvarId!.isAssigned then pure #[]
          else pure ((← Continuous.safeImageGoals images.mvarId!).getD #[images.mvarId!])
      | none => pure #[]
    replaceMainGoal (opened.mvarId! :: imaged.toList)
    return true

def rulePremise? (premise : MVarId) : MetaM (Option (Array MVarId)) := do
  if ← premise.isAssigned then return some #[]
  if (← Ch.Meaning.Safe.Tactic.safeTarget? premise).isSome then return some #[premise]
  let type ← instantiateMVars (← premise.getType)
  match type.consumeMData.getAppFnArgs with
  | (``Ch.Meaning.Space.Memo.MemoResult, #[_, keyEvidence, result]) =>
      let plan ← mkAppM ``Ch.Meaning.Space.Memo.MemoResult.plan #[keyEvidence, result]
      let planned ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Refinement.Premise #[plan])
      premise.assignChecked (← mkAppM ``Refinement.reconstruct #[plan, planned])
      return some #[planned.mvarId!]
  | (``Ch.Syntax.Core.Pure, _) | (``Ch.Syntax.FirstOrder, _) => return some #[premise]
  | _ => return none

def ruleSplit? (target node : Expr) : MetaM (Option (Expr × Array MVarId)) := do
  for rule in ← Ch.Meaning.Safe.Tactic.safeRuleCandidates node do
    let saved ← saveState
    let step ← mkFreshExprSyntheticOpaqueMVar target
    if let some premises ← Ch.Meaning.Safe.Tactic.applySafeRule step.mvarId! rule then
      let mut opened := #[]
      let mut taken := true
      for premise in premises do
        match ← Continuous.rulePremise? premise with
        | some goals => opened := opened ++ goals
        | none =>
            taken := false
            break
      if taken then return some (← instantiateMVars step, opened)
    saved.restore
  return none

def splitToRegistered (program _region : Expr) : TacticM Bool := do
  let node ← whnfR (← instantiateMVars program)
  let .const constructor _ := node.getAppFn | return false
  let some (.ctorInfo info) := (← getEnv).find? constructor | return false
  unless info.induct == ``Ch.Syntax.Core.Phrase do
    return false
  let children ← node.getAppArgs.filterM fun argument => do
    return (← whnfR (← inferType argument)).isAppOf ``Ch.Syntax.Core.Phrase
  if children.isEmpty || !(← callsLawFact children <||> callsNamedProgram children) then
    return false
  let goal ← getMainGoal
  Core.Tactic.LoadFault.keepWhen do
    let target ← goal.getType
    let (proof, opened) ← if constructor == ``Ch.Syntax.Core.Phrase.bind then
        let bind ← mkConstWithFreshMVarLevels ``Ch.Meaning.Safe.Meaning.bind_safe
        let (arguments, _, conclusion) ← forallMetaTelescope (← inferType bind)
        unless ← isDefEq conclusion target do
          return false
        let #[sourceSafe, bodySafe] := arguments.extract (arguments.size - 2) arguments.size
          | return false
        let sourceGoal ← mkFreshExprSyntheticOpaqueMVar
          (← instantiateMVars (← inferType sourceSafe))
        let bodyGoal ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType bodySafe))
        unless ← isDefEq sourceSafe sourceGoal <&&> isDefEq bodySafe bodyGoal do
          return false
        pure (← instantiateMVars (mkAppN bind arguments), #[sourceGoal.mvarId!, bodyGoal.mvarId!])
      else
        let some parts ← Continuous.ruleSplit? target node | return false
        pure parts
    goal.assignChecked (← mkAppOptM ``Trace.splitStep #[target, proof])
    replaceMainGoal opened.toList
    return true

def transportPromotion (program : Expr) : TacticM Bool := do
  let node ← whnfR (← instantiateMVars program)
  let (``Ch.Syntax.Core.Phrase.promote, #[_, _, body]) := node.getAppFnArgs | return false
  unless (← Bracket.massTransport? body).isSome do return false
  Core.Tactic.LoadFault.keepWhen do
    let goal ← getMainGoal
    let target ← goal.getType
    let result ← mkFreshExprSyntheticOpaqueMVar target
    let .ok (_, goals) ← Bracket.closeMassSafety result.mvarId! none true | return false
    goal.assignChecked (← mkAppOptM ``Trace.unfoldStep #[target, result])
    replaceMainGoal (← goals.filterM fun side => return !(← side.isAssigned))
    return true

def promoteToRegistered (program region : Expr) : TacticM Bool := do
  let written ← whnfR (← instantiateMVars program)
  let node ← Ch.Meaning.Safe.Tactic.ruleHead written
  let (``Ch.Syntax.Core.Phrase.promote, #[context, ty, body]) := node.getAppFnArgs | return false
  let goal ← getMainGoal
  let target ← goal.getType
  let stated ← mkAppM ``Ch.Meaning.Safe #[node, region]
  if let some (proof, opened) ← ruleSplit? stated node then
    goal.assignChecked (← mkAppOptM ``Trace.splitStep #[target, proof])
    replaceMainGoal opened.toList
    return true
  unless node == written do return false
  let some source ← Density.Registry.normalizedBodySource? body | return false
  unless ← callsLawFact #[source] do
    return false
  Core.Tactic.LoadFault.keepWhen do
    let sourceSafe ← mkFreshExprSyntheticOpaqueMVar (← Density.Registry.safeEverywhere source)
    let reading ← Bracket.readingOf (← Bracket.contextCarrierOf context)
      (← Density.Registry.carrierOf ty) source sourceSafe
    let builder ← mkConstWithFreshMVarLevels
      ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promoteNormalizeOk
    let (arguments, binders, _) ← forallMetaTelescopeReducing (← inferType builder)
    let #[sourceReading, ready] := (arguments.zip binders).filterMap fun (argument, binder) =>
        if binder.isExplicit then some argument else none
      | return false
    unless ← isDefEq sourceReading reading do
      return false
    let readyGoal ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType ready))
    ready.mvarId!.assignChecked readyGoal
    let promoted ← instantiateMVars (mkAppN builder arguments)
    let safety ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.safe #[promoted]
    let proof ← Density.Registry.safeOn safety program region
    unless ← isDefEq (← inferType proof) target do
      return false
    goal.assignChecked (← mkAppOptM ``Trace.splitStep #[target, proof])
    replaceMainGoal [sourceSafe.mvarId!, readyGoal.mvarId!]
    return true

def phraseLayer? (program : Expr) : MetaM (Option (Expr × Name)) := do
  return (← Ch.Surface.Program.Layer.PhraseLayer.peel? program).map fun
    | (.subst _, phrase) => (phrase, ``Ch.Meaning.Safe.subst)
    | (_, phrase) => (phrase, ``Ch.Meaning.Safe.rename)

partial def promotedRetry? (program : Expr) : MetaM (Option Expr) := do
  if let some (inner, _) ← phraseLayer? program then return ← promotedRetry? inner
  let written ← whnfR program
  let promoted ← if written.isAppOf ``Ch.Syntax.Core.Phrase.promote then pure (some written)
  else (← namedBody? program).mapM whnfR
  let some promoted := promoted | return none
  let (``Ch.Syntax.Core.Phrase.promote, #[_, _, retried]) := promoted.consumeMData.getAppFnArgs
    | return none
  return if retried.consumeMData.isAppOf ``Ch.Surface.Derived.Retry.retry then some promoted else none

def restateLayer (program inner : Expr) (layer : Name) (region : Expr) :
    TacticM (Option (MVarId × Array MVarId)) := do
  let goal ← getMainGoal
  let law ← mkConstWithFreshMVarLevels layer
  let (arguments, _, conclusion) ← forallMetaTelescope (← inferType law)
  unless ← isDefEq conclusion (← Density.Registry.safeEverywhere program) do return none
  let opened ← mkFreshExprSyntheticOpaqueMVar (← Density.Registry.safeEverywhere inner)
  unless ← isDefEq arguments.back! opened do return none
  let proof ← Density.Registry.safeOn (← instantiateMVars (mkAppN law arguments)) program region
  let target ← goal.getType
  unless ← isDefEq (← inferType proof) target do return none
  goal.assignChecked (← mkAppOptM ``Trace.unfoldStep #[target, proof])
  let imaged ← if layer == ``Ch.Meaning.Safe.subst then
    let images := (arguments.pop.back!).mvarId!
    if ← images.isAssigned then pure #[]
    else pure ((← Continuous.safeImageGoals images).getD #[images])
  else pure #[]
  return some (opened.mvarId!, imaged)

def layerToRegistered (program region : Expr) : TacticM Bool := do
  let program := (← instantiateMVars program).consumeMData
  let some (inner, layer) ← phraseLayer? program | return false
  unless ← callsLawFact #[inner] <||> callsNamedProgram #[inner] do
    return false
  Core.Tactic.LoadFault.keepWhen do
    let some (opened, imaged) ← restateLayer program inner layer region | return false
    replaceMainGoal (opened :: imaged.toList)
    return true

mutual

partial def closeRetryLayer (program inner : Expr) (layer : Name) (region : Expr) : TacticM Bool :=
  Core.Tactic.LoadFault.keepWhen do
    let some (opened, imaged) ← restateLayer program inner layer region | return false
    replaceMainGoal [opened]
    unless ← closeRetrySafe inner (← Density.Registry.wholeSpace inner) do
      return false
    replaceMainGoal ((← getGoals) ++ imaged.toList)
    return true

partial def closeRetrySafe (program region : Expr) : TacticM Bool := do
  let program := (← instantiateMVars program).consumeMData
  let some promoted ← promotedRetry? program | return false
  if let some (inner, layer) ← phraseLayer? program then
    return ← closeRetryLayer program inner layer region
  let (``Ch.Syntax.Core.Phrase.promote, #[_, _, retried]) := promoted.consumeMData.getAppFnArgs
    | return false
  let retried := retried.consumeMData
  let attempt := retried.appArg!.consumeMData
  let some head ← Density.Registry.termHead? attempt | return false
  let goal ← getMainGoal
  for entry in ← Density.Registry.consultFor .termination head do
    let closed ← Core.Tactic.LoadFault.keepWhen do
      let fact ← mkConstWithFreshMVarLevels entry.declName
      let (arguments, _, conclusion) ← forallMetaTelescope (← inferType fact)
      let premises := arguments.pop
      let safe ← mkFreshExprSyntheticOpaqueMVar (← Density.Registry.safeEverywhere attempt)
      let lawSide :=
        conclusion.isAppOf ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts
      let some retry ← Bracket.retrySafeFrom? fact attempt safe arguments premises lawSide
        | return false
      let proof ← Density.Registry.safeOn retry promoted region
      unless ← isDefEq (← inferType proof) (← goal.getType) do
        return false
      goal.assignChecked proof
      let opened ← (premises.push safe).filterMapM fun premise => do
        let .mvar hole ← instantiateMVars premise | return none
        return if ← hole.isAssigned then none else some hole
      replaceMainGoal (← Request.exposeRequestGoals opened.toList)
      return true
    trace[RePPL.derive.retryAccepts]
      "{entry.declName} at {head}: {if closed then "fits" else "misfits"}"
    if closed then
      return true
  return false

end

def deriveRenamedCall (target : Expr) : TacticM Bool := do
  let program? ← if let some (program, _) ← Density.Registry.safeGoal? target then pure (some program)
  else if let some semantic ← Density.Registry.semanticHead? target then
    pure (if !semantic.kernel then some semantic.program else none)
  else Density.Registry.renamedSite? target
  let some program := program? | return false
  let some (call, equation) ← Density.Registry.renamedCall? program | return false
  let motive ← Core.Tactic.Abstraction.abstract target program
  unless motive.hasLooseBVars do
    return false
  let goal ← getMainGoal
  let restated := motive.instantiate1 call
  let proof ← mkCongrArg (.lam `program (← inferType program) motive .default) equation
  replaceMainGoal [← goal.replaceTargetEq restated proof]
  return true

export Density.Admission (
  substitution_admits_empty substitution_admits_push substitution_admits_cons substitution_admits_rename
  pure_pair pure_projectFirst pure_projectSecond pure_inl pure_inr pure_unary pure_var pure_unit
  pure_literal pure_rename pure_weaken pure_lam pure_app pure_ite pure_valueSumCases pure_binary
  admitsDepth hasSubstTerm calleeAdmittedProof? reflTrueEq? proveAdmitted? admitsAssignmentProof?
  admitsProof?)

def admittedByFact (goal : MVarId) (phrase : Expr) : MetaM Bool := do
  let phrase := (← instantiateMVars phrase).consumeMData
  let (function, call?) := match ← Ch.Surface.Program.Layer.PhraseLayer.peel? phrase with
    | some (.subst substitution, function) => (function, some substitution)
    | _ => (phrase, none)
  let some fact ← Density.Admission.registeredProof? function | return false
  let proof ← match call? with
    | none => pure fact
    | some substitution =>
        let some admits ← admitsProof? admitsDepth substitution | return false
        mkAppM ``Ch.Syntax.Core.Phrase.admitted_subst #[function, admits, fact]
  unless ← isDefEq (← inferType proof) (← goal.getType) do return false
  goal.assignChecked proof
  return true

private def valReconstructibleMotive :
    (context : Ch.Syntax.Core.Ctx) →
      (judgment : Ch.Syntax.Core.Judgment) →
      Ch.Syntax.Core.Phrase context judgment → Prop
  | _, .val _, phrase =>
      phrase.admitted = true → Ch.Meaning.FirstOrder.Buildable.reconstructible phrase = true
  | _, _, _ => True

private theorem val_reconstructible_of_admitted :
    {context : Ch.Syntax.Core.Ctx} → {judgment : Ch.Syntax.Core.Judgment} →
      (phrase : Ch.Syntax.Core.Phrase context judgment) → valReconstructibleMotive context judgment phrase := by
  intro context judgment phrase
  refine Ch.Syntax.Core.Phrase.walk (motive := valReconstructibleMotive) ?_ phrase
  refine
    { var := fun _ _ => rfl
      unit := fun _ => rfl
      atomEq := fun _ _ hl hr h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨hl h1, hr h2⟩
      indexEq := fun _ _ hl hr h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨hl h1, hr h2⟩
      indexArith := fun _ _ _ hl hr h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨hl h1, hr h2⟩
      literal := fun _ _ _ => rfl
      pair := fun _ _ hl hr h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨hl h1, hr h2⟩
      projectFirst := fun _ hc h =>
        hc (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
      projectSecond := fun _ hc h =>
        hc (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
      inl := fun _ hc h =>
        hc (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
      inr := fun _ hc h =>
        hc (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
      valueSumCases := fun _ _ _ hs hl hr h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        have ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h2
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hs h1, hl h3⟩, hr h4⟩
      lam := fun _ hb h =>
        hb (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2
      app := fun _ _ hf ha h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨hf h1, ha h2⟩
      ite := fun _ _ _ hc hl hr h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        have ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h2
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hc h1, hl h3⟩, hr h4⟩
      nullary := fun _ _ => rfl
      unary := fun _ _ hc h => hc h
      binary := fun _ _ _ hl hr h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨hl h1, hr h2⟩
      reduce := fun _ _ _ hc h => hc h
      tabulate := fun _ hb h => hb h
      tensorIndex := fun _ _ ht hi h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨ht h1, hi h2⟩
      dotGeneral := fun _ _ _ _ _ hl hr h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨hl h1, hr h2⟩
      scatterAdd := fun _ _ _ _ hb hi hu h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        have ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h2
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb h1, hi h3⟩, hu h4⟩
      roll := fun _ hc h => hc (Bool.and_eq_true_iff.mp h).2
      unroll := fun _ _ hc h => hc (Bool.and_eq_true_iff.mp h).2
      fold := fun _ _ _ ha ht h => by
        dsimp only [Ch.Meaning.FirstOrder.Buildable.reconstructible, Ch.Syntax.Core.Phrase.walk,
          Ch.Meaning.FirstOrder.Buildable.reconstructibleAlgebra]
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
        exact Bool.and_eq_true_iff.mpr ⟨ha h1, ht h2⟩
      argsNil := trivial
      argsCons := fun _ _ _ _ => trivial
      ret := fun _ _ => trivial
      prim := fun _ _ _ => trivial
      lift := fun _ _ => trivial
      bind := fun _ _ _ _ => trivial
      score := fun _ _ => trivial
      sumCases := fun _ _ _ _ _ _ => trivial
      superpose := fun _ _ _ => trivial
      mem := fun _ _ _ => trivial
      memRec := fun _ _ _ _ _ _ => trivial
      vmap := fun _ _ _ _ => trivial
      thunk := fun _ _ h => nomatch h
      force := fun _ _ => trivial
      promote := fun _ _ => trivial
      fail := trivial
      fix := fun _ _ _ _ => trivial
      rankFix := fun _ _ _ _ _ _ _ => trivial
      foldM := fun _ _ _ _ _ _ => trivial
      normalizeTotal := fun _ _ => trivial }

theorem buildable_of_pure_val {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (value : Ch.Syntax.Core.Val context ty) (purePf : value.admitted = true) :
    Ch.Meaning.FirstOrder.Buildable.Buildable value :=
  Bool.and_eq_true_iff.mpr
    ⟨val_reconstructible_of_admitted value purePf, Bool.or_eq_true_iff.mpr (.inr purePf)⟩

theorem buildable_of_pure_ret {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (value : Ch.Syntax.Core.Val context ty) (purePf : value.admitted = true) :
    Ch.Meaning.FirstOrder.Buildable.Buildable (Ch.Syntax.Core.Phrase.ret value) :=
  val_reconstructible_of_admitted value purePf

def closePureValSafe (program region : Expr) : TacticM Bool := do
  let program ← instantiateMVars program
  let phType ← whnfR (← inferType program)
  unless phType.isAppOfArity ``Ch.Syntax.Core.Phrase 2 do return false
  let judgment ← whnfR (phType.getArg! 1)
  let isVal := judgment.isAppOfArity ``Ch.Syntax.Core.Judgment.val 1
  let isRet := judgment.isAppOfArity ``Ch.Syntax.Core.Judgment.code 2
  unless isVal || isRet do return false
  let goal ← getMainGoal
  Core.Tactic.LoadFault.keepWhen do
    let program := program.consumeMData
    let proof? ← try
      if isVal then
        let some purePf ← proveAdmitted? admitsDepth program | pure none
        let buildPf ← mkAppM ``buildable_of_pure_val #[program, purePf]
        let base ← mkAppM ``Ch.Meaning.Safe.build #[program, mkConst ``True.intro, buildPf]
        pure (some (← Density.Registry.safeOn base program region))
      else
        let isOtherCode := match program.getAppFn.constName? with
          | some ``Ch.Syntax.Core.Phrase.ret => false
          | some ``Ch.Syntax.Core.Phrase.bind
          | some ``Ch.Syntax.Core.Phrase.prim
          | some ``Ch.Syntax.Core.Phrase.lift
          | some ``Ch.Syntax.Core.Phrase.score
          | some ``Ch.Syntax.Core.Phrase.sumCases
          | some ``Ch.Syntax.Core.Phrase.superpose
          | some ``Ch.Syntax.Core.Phrase.mem
          | some ``Ch.Syntax.Core.Phrase.memRec
          | some ``Ch.Syntax.Core.Phrase.vmap
          | some ``Ch.Syntax.Core.Phrase.force
          | some ``Ch.Syntax.Core.Phrase.promote
          | some ``Ch.Syntax.Core.Phrase.fail
          | some ``Ch.Syntax.Core.Phrase.fix
          | some ``Ch.Syntax.Core.Phrase.rankFix
          | some ``Ch.Syntax.Core.Phrase.foldM
          | some ``Ch.Syntax.Core.Phrase.normalizeTotal => true
          | _ => false
        if isOtherCode then
          pure none
        else
          let reduced ←
            if program.isAppOfArity ``Ch.Syntax.Core.Phrase.ret 3 then pure program
            else whnfCore program
          if reduced.isAppOfArity ``Ch.Syntax.Core.Phrase.ret 3 then
            let retVal := reduced.getArg! 2
            let some purePf ← proveAdmitted? admitsDepth retVal | pure none
            if let some ev ← Density.Registry.resultEvidence? judgment then
              let buildPf ← mkAppM ``buildable_of_pure_ret #[retVal, purePf]
              let base ← mkAppM ``Ch.Meaning.Safe.build #[reduced, ev, buildPf]
              pure (some (← Density.Registry.safeOn base reduced region))
            else
              let valSafe ← mkAppM ``Ch.Meaning.Safe.of_pure #[purePf, region]
              pure (some (← mkAppM ``Ch.Meaning.Safe.ret #[valSafe]))
          else
            pure none
    catch _ => pure none
    let some proof := proof? | return false
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      return false
    goal.assignChecked proof
    replaceMainGoal []
    return true

def closeLiteralPositive : TacticM Bool := Core.Tactic.LoadFault.keepWhen do
  let goal ← getMainGoal
  let [side] ← goal.apply (mkConst ``Density.Likelihood.Threshold.meaning_literal_positive)
    | return false
  let some proof ← Bracket.Likelihood.Reading.decided? (← instantiateMVars (← side.getType))
    | return false
  side.assignChecked proof
  replaceMainGoal []
  return true

def deriveContinuousStep (target : Expr) (automatic : Bool) : TacticM Bool := do
  if automatic && target.isForall &&
      target.bindingBody!.isAppOf ``Probability.Real.Construction.Dedekind.lt &&
      !target.hasExprMVar then
    if ← timedStrategy `continuous.literalPositive closeLiteralPositive then return true
  if automatic && target.isAppOf ``Ch.Syntax.FirstOrder then
    let ty ← instantiateMVars target.appArg!
    if ty.hasExprMVar then return false
    let some evidence ← Bracket.availableCarrier? ty | return false
    (← getMainGoal).assignChecked evidence
    replaceMainGoal []
    return true
  if automatic then
    if ← timedStrategy `continuous.realizer <| deriveRegisteredRealizer target then return true
    if ← timedStrategy `continuous.massEvidence <| deriveMassEvidence target then return true
    let purity ← timedStrategy `continuous.purityWhnf <| if target.isAppOf ``Ch.Syntax.Core.Pure then whnf target else pure target
    if let some (_, left, _) := purity.eq? then
      if left.isAppOf ``Ch.Syntax.Core.Phrase.admitted then
        let success ← timedStrategy `continuous.admitted <| Core.Tactic.LoadFault.keepWhen do
          let goal ← getMainGoal
          for hypothesis in ← getLCtx do
            unless hypothesis.isImplementationDetail do
              if ← isDefEq hypothesis.type purity then
                goal.assignChecked hypothesis.toExpr
                return true
          if ← admittedByFact goal left.appArg! then return true
          unless ← RePPL.Meta.Kernel.reflByKernel? goal do goal.refl
          return true
        if success then
          replaceMainGoal []
          return true
  if automatic then
    if ← timedStrategy `continuous.along <| Density.Registry.alongRelated? target then
      unless ← closeAlong (← getMainGoal) do
        throwError "derive: this premise along related curves does not hold by computation"
      replaceMainGoal []
      return true
    if ← timedStrategy `continuous.neighborhood <| Density.Registry.neighborhoodPremise? target then
      unless ← closeNeighborhoods (← getMainGoal) do
        throwError "derive: no neighborhood rule fits the valid set"
      replaceMainGoal []
      return true
  if automatic then if ← timedStrategy `continuous.renamed <| Core.Tactic.LoadFault.keepWhen (deriveRenamedCall target) then return true
  if target.isAppOf ``Ch.Meaning.Space.ValueMeasurable then
    return ← timedStrategy `continuous.valueMeasurable <| reflectStep target ``Ch.Meaning.Space.ValueMeasurable.build? `value
      ``Ch.Meaning.Measurable.ValueEvidence `value "value measurability" automatic
  if target.isAppOf ``Ch.Syntax.Core.Pure then
    return ← timedStrategy `continuous.pureRfl <| try commitWhen do
        evalTactic (← `(tactic| rfl))
        return true
      catch _ => pure false
  if target.isAppOf ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation then
    let goals ← (← getMainGoal).apply
      (← mkConstWithFreshMVarLevels ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.mk)
    replaceMainGoal goals
    return true
  if let some (program, region) ← timedStrategy `continuous.safeGoal <| Density.Registry.safeGoal? target then
    if automatic then
      if ← timedStrategy `continuous.safeRegistered <| closeRegisteredSafe program region then return true
      if ← timedStrategy `continuous.safeRetry <| closeRetrySafe program region then return true
      if ← timedStrategy `continuous.safePromote <| promoteToRegistered program region then return true
      if ← timedStrategy `continuous.safePromoteTransport <| transportPromotion program then return true
      if ← timedStrategy `continuous.safeSplit <| splitToRegistered program region then return true
      if ← timedStrategy `continuous.safeUnfold <| unfoldToRegistered program region then return true
      if ← timedStrategy `continuous.safeLayer <| layerToRegistered program region then return true
      if ← timedStrategy `continuous.safePureVal <| closePureValSafe program region then return true
      if ← timedStrategy `continuous.safeBuildable <| Density.Registry.closeBuildableSafe program region then return true
    return ← timedStrategy `continuous.safeReflect <| reflectStep target ``Ch.Meaning.Safe.build? `phrase
      ``Ch.Meaning.Safe `phrase "law evidence" automatic
  if let some held ← timedStrategy `continuous.fixHeld <| Density.Registry.fixHeldGoal? target then
    unless held == target do replaceMainGoal [← (← getMainGoal).change held]
    return ← reflectStep held ``Ch.Meaning.Safe.buildFixHeld? `body
      ``Ch.Meaning.Safe.FixHeld `body "the fix condition" automatic
  let reduced ← timedStrategy `continuous.whnf <| Core.Decompose.Registry.headNormal target
  match reduced.getAppFnArgs with
  | (``Ch.Meaning.Measurable.ValueEvidence, _) =>
      reflectStep reduced ``Ch.Meaning.Measurable.ValueEvidence.build? `value
        ``Ch.Meaning.Measurable.ValueEvidence `value "value measurability" automatic
  | (``Exact.Plan.Deliverable, _) =>
      let some kernel ← Ch.Registry.Arguments.argumentNamed? ``Exact.Plan.Deliverable `target reduced
        | return false
      timedStrategy `continuous.deliverable <| deriveDeliverable kernel
  | (``Exact.Plan.DeliverableAt, _) =>
      let some kernel ← Ch.Registry.Arguments.argumentNamed? ``Exact.Plan.DeliverableAt `target reduced
        | return false
      timedStrategy `continuous.deliverableAt <| deriveDeliverableAt kernel automatic
  | (``Exact.Forms.MonteCarlo.ChurchExpectation, _) =>
      let some program ← Ch.Registry.Arguments.argumentNamed? ``Exact.Forms.MonteCarlo.ChurchExpectation `program
          reduced
        | return false
      let some integrand ← Ch.Registry.Arguments.argumentNamed? ``Exact.Forms.MonteCarlo.ChurchExpectation `integrand
          reduced
        | return false
      timedStrategy `continuous.expectation <| deriveExpectation program integrand
  | (``Exact.Tools.ChurchBound, _) | (``Exact.Forms.MonteCarlo.IntegrandBound, _) =>
      timedStrategy `continuous.rangeBound <| deriveRangeBound reduced
  | (``Core.Answer, _) =>
      if let some law ← Density.Registry.lawDeliveryTarget? reduced then
        return ← timedStrategy `continuous.lawDelivery <| deriveLawDelivery law automatic
      let some subject ← Ch.Registry.Arguments.argumentNamed? ``Core.Answer `S reduced | return false
      let some request ← Ch.Registry.Arguments.argumentNamed? ``Core.Answer `r reduced | return false
      timedStrategy `continuous.answer <| deriveContinuousAnswer target subject request
  | (``PProd, _) =>
      let constructor ← mkConstWithFreshMVarLevels ``PProd.mk
      let goals ← (← getMainGoal).apply constructor { newGoals := .all }
      replaceMainGoal (← timedStrategy `continuous.pair <| Request.exposeRequestGoals goals)
      return true
  | (``PUnit, _) =>
      evalTactic (← `(tactic| exact PUnit.unit))
      return true
  | (``True, _) =>
      (← getMainGoal).assignChecked (mkConst ``True.intro)
      replaceMainGoal []
      return true
  | (``RePPL.Refinement.Held, _) =>
      let goals ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels ``RePPL.Refinement.Held.mk)
      replaceMainGoal (← Request.exposeRequestGoals goals)
      return true
  | (``PLift, #[claim]) =>
      unless claim.isAppOf ``Ch.Syntax.Core.Pure || (← Density.Registry.foldPremise? claim) do return false
      let goals ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels ``PLift.up)
      replaceMainGoal (← Request.exposeRequestGoals goals)
      return true
  | _ =>
      if automatic && (Density.Registry.massBody? target).isSome then
        return ← timedStrategy `continuous.massOne <| Core.Tactic.LoadFault.keepWhen do
          discard <| Bracket.closeMassOne (← getMainGoal) (openSafety := true)
          return true
      unless automatic && (← timedStrategy `continuous.isNorm <| Bracket.isNormalizability target) do return false
      timedStrategy `continuous.normalizable <| Core.Tactic.LoadFault.keepWhen do
        Bracket.closeNormalizable (← getMainGoal) (openSafety := true)
        return true

def namedCall (head : Option Name) : MetaM Bool := do
  match head with
  | some head => return !(``Ch.Syntax.Core.Phrase).isPrefixOf head && !(← isReducible head)
  | none => return false

def unfoldAlias? (program : Expr) (registeredOnly : Bool := false) : MetaM (Option Expr) := do
  let program := (← instantiateMVars program).consumeMData
  let named := fun (head : Option Name) => do
    if registeredOnly then return head.any (Ch.Registry.Spelling.registeredProgram (← getEnv))
    namedCall head
  unless ← named program.getAppFn.constName? do return none
  let body? ← if registeredOnly then
    pure ((← Ch.Registry.Spelling.programEquation? program).map Prod.fst)
  else unfoldDefinition? program
  let some body := body? | return none
  unless ← named (← Density.Registry.callHead? body) do
    return none
  return some body

partial def substituted (value : Expr) : MetaM Expr := do
  let value := value.consumeMData
  let value ← if value.isAppOf ``Ch.Syntax.Core.Phrase.subst ||
      value.isAppOf ``Ch.Syntax.Core.Phrase.call then whnfD value else pure value
  let arguments ← value.getAppArgs.mapM
    fun argument => do
      if (← whnfR (← inferType argument)).isAppOf ``Ch.Syntax.Core.Phrase then substituted argument
      else pure argument
  return mkAppN value.getAppFn arguments

partial def assignmentChain (assign : Expr) : Bool :=
  match assign.consumeMData.getAppFnArgs with
  | (``Ch.Syntax.Binding.Assignment.cons, #[_, _, _, _, rest]) => assignmentChain rest
  | (``Ch.Syntax.Binding.Assignment.nil, #[_]) => true
  | (``Ch.Syntax.Binding.Assignment.base, #[_, _, images]) =>
      images.consumeMData.isAppOf ``Ch.Syntax.Binding.Substitution.empty
  | _ => false

partial def callChain (substitution : Expr) : Bool :=
  match substitution.consumeMData.getAppFnArgs with
  | (``Ch.Syntax.Binding.Assignment.substitution, #[_, _, assign]) => assignmentChain assign
  | (``Ch.Syntax.Binding.Substitution.comp, #[_, _, _, lifted, replacement]) =>
      match lifted.consumeMData.getAppFnArgs with
      | (``Ch.Syntax.Binding.Substitution.lift, #[_, _, _, rest]) =>
          replacement.consumeMData.isAppOf ``Ch.Syntax.Binding.Substitution.single && callChain rest
      | _ => false
  | _ => substitution.consumeMData.isAppOf ``Ch.Syntax.Binding.Substitution.empty

def composeCall? (program : Expr) (registeredOnly : Bool := false) :
    MetaM (Option (Expr × Option Expr)) := do
  let program := (← instantiateMVars program).consumeMData
  let (isCall, calleeIdx, arguments) ← match program.getAppFnArgs with
    | (``Ch.Syntax.Core.Phrase.call, arguments) => pure (true, 3, arguments)
    | (``Ch.Syntax.Core.Phrase.subst, arguments) => pure (false, 2, arguments)
    | _ => return none
  let some inner := arguments[calleeIdx]? | return none
  let inner := inner.consumeMData
  let mut start := program
  unless inner.isAppOf ``Ch.Syntax.Core.Phrase.subst ||
      inner.isAppOf ``Ch.Syntax.Core.Phrase.call do
    let named := fun (head : Option Name) => do
      if registeredOnly then
        return head.any (Ch.Registry.Spelling.registeredProgram (← getEnv))
      namedCall head
    unless ← named inner.getAppFn.constName? do
      return none
    let body? ← if registeredOnly then
      pure ((← Ch.Registry.Spelling.programEquation? inner).map Prod.fst)
    else
      unfoldDefinition? inner
    let some body := body? | return none
    let body := body.consumeMData
    unless (body.isAppOf ``Ch.Syntax.Core.Phrase.subst ||
        body.isAppOf ``Ch.Syntax.Core.Phrase.call) &&
        (← named (← Density.Registry.callHead? body)) do
      return none
    start := mkAppN program.getAppFn (arguments.set! calleeIdx body)
  let mut laws : SimpTheorems := {}
  for law in [``Ch.Syntax.Core.Phrase.call_call, ``Ch.Syntax.Core.Phrase.call_subst,
      ``Ch.Syntax.Binding.Assignment.subst_cons, ``Ch.Syntax.Binding.Assignment.subst_base,
      ``Ch.Syntax.Binding.Assignment.subst_nil,
      ``Ch.Syntax.Core.Phrase.subst_comp, ``Ch.Syntax.Binding.Substitution.call_form_comp,
      ``Ch.Syntax.Binding.Substitution.empty_comp] do
    laws ← laws.addConst law
  let context ← Simp.mkContext {} (simpTheorems := #[laws])
    (congrTheorems := ← getSimpCongrTheorems)
  let (flat, _) ← simp start context
  if flat.expr == start then
    return none
  let call ← Meta.transform flat.expr (post := fun expression => do
    if expression.isAppOf ``Ch.Syntax.Binding.Assignment.cons && expression.getAppNumArgs ≥ 5 then
      return .done (mkAppN expression.getAppFn
        (← expression.getAppArgs.modifyM 3 substituted))
    if expression.isAppOf ``Ch.Syntax.Binding.Substitution.single && expression.getAppNumArgs ≥ 3 then
      return .done (mkAppN expression.getAppFn
        (← expression.getAppArgs.modifyM 2 substituted))
    return .done expression.eta)
  let some head ← Density.Registry.callHead? call | return some (call, flat.proof?)
  let some mapArg := call.getAppArgs[4]? | return some (call, flat.proof?)
  let ok := if call.isAppOf ``Ch.Syntax.Core.Phrase.call then assignmentChain mapArg
    else callChain mapArg
  let _ := isCall
  unless ok do
    return some (call, flat.proof?)
  return some (mkMData (KVMap.empty.setName Ch.Surface.Core.callKey head) call, flat.proof?)

end RePPL.Inference.Derive.Continuous

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
