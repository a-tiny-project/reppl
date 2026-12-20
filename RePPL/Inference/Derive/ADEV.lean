module

public import RePPL.Inference.Derive.Laws
public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Derive.Reverse
public import RePPL.Inference.ADEV.Distributions.Categorical
public import RePPL.Inference.ADEV.Rules.MassAnswer
public import RePPL.Inference.ADEV.Summary
public import RePPL.Inference.ADEV.Explain
import RePPL.Inference.Core.Tactic.SiteFold
public meta import RePPL.Inference.Derive.Laws
public meta import RePPL.Inference.Core.Tactic.SiteFold
public meta import RePPL.Inference.Derive.Assign
public meta import RePPL.Inference.Derive.Reverse
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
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
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! `derive` at the ADEV fold's sites: a registered summary, a registered
rewrite that covers the site, a call through a call made one call, or the rule's
own premises, and the report on a site that stays open. -/

set_option autoImplicit false

namespace RePPL.Inference.Derive.ADEV

open Lean Elab Tactic Meta

/-! ### The ADEV fold's sites -/

/-- Run `derive` on some goals and return the goals it leaves. Of several
summaries that apply at a fold site, this is how each is tried. -/
def deriveNested (goals : List MVarId) (only : Bool) : TacticM (List MVarId) := do
  setGoals (← Request.exposeRequestGoals goals)
  evalTactic (← if only then `(tactic| derive only) else `(tactic| derive))
  getGoals

/-- A fold site's premise with the fold unfolded at the site's node. A site's
loss can embed the continuation's whole build, and unfolding `adevBuild` with
the loss applied, as `whnf` of the premise does, runs out of memory. The fold
is unfolded at the program alone, which reduces to the node's rule as a
function of the environment, the result, the side and the loss, and that
function is then applied to the site's actual arguments. A site whose fold
does not unfold to a function is `none`. -/
def unfoldSite? (site : Expr) : MetaM (Option Expr) := do
  let (premise, #[resultType, plan]) := site.consumeMData.getAppFnArgs | return none
  unless (Density.Registry.adevSite? site).isSome do
    return none
  let some arguments := Density.Registry.adevPlanArguments? plan | return none
  let rule ← whnf (mkAppN (mkConst ``ADEV.Plan.adevBuild) (arguments.extract 0 3))
  unless rule.isLambda do
    return none
  return some (mkApp2 (.const premise site.consumeMData.getAppFn.constLevels!) resultType
    (rule.beta (arguments.extract 3 arguments.size)))

/-- A fold site's premise reduced to its head, the cut's `PSum` at a node the
fold offers as a cut. The fold is unfolded by `unfoldSite?`, so the site's loss
is not reduced. -/
def sitePremise (goal : MVarId) : MetaM Expr := do
  let site ← instantiateMVars (← goal.getType)
  whnf ((← unfoldSite? site).getD site)

/-- Fill a fold site with a whole `Built` whose type matches at the site's
unreduced call. Only then is the fold reduced to read the cut: the site itself
when the node is one the fold leaves to a summary, and the cut's first
alternative otherwise. -/
def fillBuilt (goal : MVarId) (built : Expr) : MetaM Bool := do
  let site ← instantiateMVars (← goal.getType)
  let some (program, environment, result, loss) := Density.Registry.adevSite? site | return false
  let accepted ← mkFreshExprMVar
    (← mkAppM ``ADEV.Plan.Built #[environment, result, program, loss])
  let .ok matched ← Match.matchRule accepted.mvarId! ``ADEV.Plan.Built
      (← inferType built)
    | return false
  matched.assignChecked built
  let built ← instantiateMVars accepted
  let premise ← sitePremise goal
  if premise.isAppOfArity ``PSum 2 then
    goal.assignChecked (mkApp3 (.const ``PSum.inl premise.getAppFn.constLevels!)
      premise.appFn!.appArg! premise.appArg! built)
    return true
  goal.assignChecked built
  return true

/-- Take the rule's own premises at a fold site: the cut's second alternative.
A node the fold leaves to a summary has no second alternative. -/
def descendSite (goal : MVarId) : MetaM (Option MVarId) := do
  let premise ← sitePremise goal
  unless premise.isAppOfArity ``PSum 2 do return none
  let rest ← mkFreshExprSyntheticOpaqueMVar premise.appArg!
  goal.assignChecked (mkApp3 (.const ``PSum.inr premise.getAppFn.constLevels!) premise.appFn!.appArg!
    premise.appArg! rest)
  return some rest.mvarId!

/-- Fill a fold site with a `Built` that `build` makes, and return the goals it
leaves open. What `build` did is undone when it declines, when it fails, or
when the site does not take what it made. -/
def fillThrough (goal : MVarId) (builtType : Expr)
    (build : MVarId → TacticM (Option (List MVarId))) : TacticM (Option (List MVarId)) :=
  commitWhenSomeNoEx? do
    let built ← mkFreshExprMVar builtType
    let some goals ← build built.mvarId! | return none
    unless ← fillBuilt goal built do
      return none
    return some (← goals.filterM fun goal => not <$> goal.isAssigned)

/-- Apply one registered ADEV summary at a fold site. The summary's binders
that its conclusion does not fix are the goals it leaves, in binder order,
because a later premise reads the evidence an earlier binder supplies. -/
def applySummary (goal : MVarId) (builtType : Expr) (declaration : Name) :
    TacticM (Option (List MVarId)) := fillThrough goal builtType fun built => do
  let .done (.ok goals) ← Bracket.attemptCandidate goal declaration
      (Match.applyMatched built declaration)
    | return none
  return some goals

/-- Fill a fold site from the registered ADEV summaries at its head. Of those
that apply, the first whose premises all close is taken, and failing that the
first that applies. Only a choice among several needs the trial runs. -/
def summaryFill (goal : MVarId) (builtType : Expr) (head : Name) (only : Bool) :
    TacticM (Option (List MVarId)) := do
  let mut applicable : Array Name := #[]
  for entry in ← Density.Registry.consultFor .adev head do
    if (← withoutModifyingState (applySummary goal builtType entry.declName)).isSome then
      applicable := applicable.push entry.declName
  let some first := applicable[0]? | return none
  let mut chosen := first
  if applicable.size > 1 then
    for declaration in applicable do
      let closes ← withoutModifyingState do
        match ← applySummary goal builtType declaration with
        | some goals => pure (← deriveNested goals only).isEmpty
        | none => pure false
      if closes then
        chosen := declaration
        break
  applySummary goal builtType chosen

/-- What one registered rewrite does at a fold site. -/
inductive RewriteFill where
  /-- The rewrite fills the site and leaves these goals. -/
  | filled (goals : List MVarId)
  /-- The rewrite applies, but its domain does not cover the site's. The
  condition `∀ input, loss.domain input → D input` stays open, so the site is
  not cut through it. -/
  | uncovered (condition : Expr)

/-- Fill a fold site through one registered rewrite and one rewrite fill,
`fill`. The equation reaches the fill on its domain. A global rewrite holds on
every input, and a kernel equation is read at every environment first. The
site's loss's domain must lie inside the rewrite's, which closes by `exact` or a
projection. A rewrite whose domain does not cover the site's is undone, and the
condition it leaves is kept in `uncovered`. -/
def fillRewrite (goal : MVarId) (builtType : Expr) (declaration fill : Name)
    (uncovered : IO.Ref (Option Expr)) : TacticM (Option (List MVarId)) :=
  fillThrough goal builtType fun built => do
    let .ok goals ← Match.applyMatched built fill
      | return none
    let some same ← goals.findM? fun goal => return (← goal.getTag) == `same
      | throwError "derive: the rewrite fill names no equation"
    let rewrite ← mkConstWithFreshMVarLevels declaration
    let form ← Density.Registry.rewriteForm? (← inferType rewrite)
    -- A global rewrite holds on every input, and a kernel equation is read
    -- pointwise first.
    let mut equation := same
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
    -- The site's domain against the rewrite's. A rewrite that does not cover
    -- the site is undone.
    if let some within ← goals.findM? fun goal => return (← goal.getTag) == `within then
      unless ← Continuous.closeWithin within do
        uncovered.set (some (← instantiateMVars (← within.getType)))
        return none
    return some (goals ++ premises)

/-- Fill a fold site through one registered rewrite `⟦i⟧ = ⟦j⟧` from its
program: the rewrite's source is the site's interpretation, and the fold
continues at the right side, through the law-native `rewriteFill`. A rewrite whose domain does not cover the site's is
undone, so registering it never costs the fold its own rule. -/
def applyRewrite (goal : MVarId) (builtType : Expr) (declaration : Name) :
    TacticM (Option RewriteFill) := do
  let uncovered ← IO.mkRef (none : Option Expr)
  let filled ← fillRewrite goal builtType declaration ``ADEV.Summary.rewriteFill uncovered
  if let some condition ← uncovered.get then return some (.uncovered condition)
  return filled.map .filled

/-- Why the fold cannot pass a body, read from a hole the body leaves. -/
inductive FoldRefusal where
  /-- A bind's continuation compares its bound value with a value that moves,
  and the named rule is missing. -/
  | comparison (rule : String)
  /-- A node the fold leaves to a summary, named by its constructor. -/
  | construct (head : Name)
  /-- A call of a named function whose body the fold cannot pass either. -/
  | call (head : Name)

/-- The refusal, in the words `derive?` prints after "the fold cannot pass its
body". -/
def FoldRefusal.describe : FoldRefusal → MessageData
  | .comparison rule =>
      m!"it compares a value bound from a computation with a value that moves with the \
        parameters, which needs the `{rule}` rule"
  | .construct head =>
      m!"it reaches `{head.getString!}`, which the fold leaves \
      to a summary"
  | .call head =>
      m!"it calls `{MessageData.ofConstName head}`, which has no adev summary \
      and whose body the fold cannot pass either"

/-- The refusal a node's premise states, when it reduces to a `Built` of a
node the fold leaves open or to a missing rule. -/
def premiseRefusal? (target : Expr) : MetaM (Option FoldRefusal) := do
  let target ← whnf target
  match target.getAppFnArgs with
  | (``ADEV.Plan.MissingRule, #[rule]) =>
      match ← whnf rule with
      | .lit (.strVal text) => return some (.comparison text)
      | _ => return some (.comparison s!"{rule}")
  | (``ADEV.Plan.Built, _) =>
      let some program ← Ch.Registry.Arguments.argumentNamed? ``ADEV.Plan.Built `program target
        | return none
      return (← whnf program).getAppFn.constName?.map .construct
  | _ => return none

/-- The refusal a hole records: a call it could not pass, or a refused node. -/
def holeRefusal? (hole : MVarId) : MetaM (Option FoldRefusal) := hole.withContext do
  let target ← instantiateMVars (← hole.getType)
  if let some (program, _, _, _) := Density.Registry.adevSite? target then
    let head ← Density.Registry.callHead? program
    if head.any (Ch.Registry.Spelling.registeredProgram (← getEnv)) then return head.map .call
  premiseRefusal? target

/-- The registered rewrites at a fold site whose domain does not cover the
site's, each with the condition it leaves open. -/
def uncoveredRewrites (goal : MVarId) : TacticM (Array (Name × Expr)) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some (program, environment, result, loss) := Density.Registry.adevSite? target | return #[]
  let some head ← Density.Registry.callHead? program | return #[]
  let builtType ← mkAppM ``ADEV.Plan.Built #[environment, result, program, loss]
  let mut uncovered := #[]
  for entry in ← Density.Registry.consultFor .rewrite head do
    let fill ← withoutModifyingState (applyRewrite goal builtType entry.declName)
    if let some (.uncovered condition) := fill then
      uncovered := uncovered.push (entry.declName, condition)
  return uncovered

/-- Elaborate `fill` against `goal`'s type and assign it, as `refine` does,
and return the holes it leaves. `refine` then checks that its goal does not
occur in the elaborated term, by a walk that keeps no set of the subterms it
has visited. A fill's term holds the site's loss, which can hold the
continuation's whole build, so that walk grows with the term's unshared size.
The goal here is made fresh for the fill, so nothing elaborated mentions it,
and the check is left out. -/
def refineFresh (goal : MVarId) (fill : Term) : TacticM (List MVarId) :=
  goal.withContext <| Term.withoutErrToSorry do
    let (value, goals) ← elabTermWithHoles fill (← goal.getType) `refine
    goal.assignChecked value
    return goals

/-- Fill a bind of a returned value with its continuation at the value. The
bound value is then the value itself, so a comparison of it reads the value,
where the bind's own rule would refuse it, and the bind asks no integrability.
The fill leaves the value's evidence, the continuation's interpretation, and the
fold's premise at the substituted continuation. A let whose copies would pass
`letCopyBudget` is left to the bind's own rule. -/
def bindReturnSite (goal : MVarId) (builtType program : Expr) : TacticM (Option (List MVarId)) := do
  let some (value, continuation) ← Trace.letParts? program | return none
  let (size, uses) ← Trace.letCost value continuation
  unless Ch.Syntax.Let.letBudgetFits size uses do
    return none
  fillThrough goal builtType fun built => do
    try
      let goals ← refineFresh built (← `(RePPL.Inference.ADEV.Summary.bindReturnFill
        ((RePPL.Ch.Syntax.FirstOrderDecision.firstOrder? _).get (by decide +kernel)).down ?_ ?_ ?_))
      -- The premise at the continuation is read with its substitution
      -- carried out, so the trace names the program the fold continues at.
      some <$> goals.mapM fun goal => goal.withContext do
        let some (program, environment, result, loss) :=
            Density.Registry.adevSite? (← instantiateMVars (← goal.getType))
          | return goal
        let plan ← mkAppM ``ADEV.Plan.adevBuild
          #[← Continuous.substituted program, environment, result, loss]
        Bracket.setTarget goal (← mkAppM ``Refinement.Premise #[plan])
    catch _ =>
      return none

/-- The row a library call agrees with, and the row's agreement: the positive
exponential of any real and the positive π, each read as a real, agree by
`expRow_agrees` and `piRow_agrees`. -/
def callRow? (function argument : Expr) : TermElabM (Option (Expr × Term)) := do
  let argumentType ← whnfR (← inferType argument)
  let some context := argumentType.getAppArgs[0]? | return none
  let real := mkApp (mkConst ``Ch.Syntax.Type.Ty.real) (mkConst ``Ch.Syntax.Type.Domain.all)
  let valueType := mkApp2 (mkConst ``Ch.Syntax.Core.Val) context real
  let functionType := mkApp2 (mkConst ``Ch.Syntax.Core.Val) context
    (mkApp2 (mkConst ``Ch.Syntax.Type.Ty.arrow) real real)
  let typesMatch ← withoutModifyingState (withNewMCtxDepth do
    return (← isDefEq argumentType valueType) &&
      (← isDefEq (← inferType function) functionType))
  unless typesMatch do
    return none
  let exponential ← Term.elabTermEnsuringType (← `(RePPL.Ch.Syntax.Core.Phrase.lam
    (RePPL.Ch.Syntax.Core.Phrase.widen (d := .positive) (e := .all) rfl
      (RePPL.Ch.Syntax.Core.Phrase.exp (RePPL.Ch.Syntax.Core.Phrase.var .head))))) functionType
  if ← withoutModifyingState <| withNewMCtxDepth (isDefEq function exponential) then
    let row ← Term.elabTermEnsuringType (← `(RePPL.Ch.Syntax.Core.Phrase.widen
      (d := .positive) (e := .all) rfl
      (RePPL.Ch.Syntax.Core.Phrase.exp $(← Term.exprToSyntax argument)))) valueType
    return some (row, ← `(by
      change ∀ input, $(← Term.exprToSyntax exponential).eval
        RePPL.Ch.Carrier.Base.base (by rfl) input _ = _
      intro input
      simpa only [phrase_eval, RePPL.Ch.Syntax.Core.UnaryOp.eval,
        RePPL.Ch.Carrier.Base.base, RePPL.Ch.Syntax.Core.Var.get] using
        (RePPL.Inference.ADEV.Summary.expRow_agrees
          (argument := $(← Term.exprToSyntax argument)) _ _ input)))
  let constantPi ← Term.elabTermEnsuringType (← `(RePPL.Ch.Syntax.Core.Phrase.lam
    (RePPL.Ch.Syntax.Core.Phrase.widen (d := .positive) (e := .all) rfl
      RePPL.Ch.Syntax.Core.Phrase.pi))) functionType
  if ← withoutModifyingState <| withNewMCtxDepth (isDefEq function constantPi) then
    let row ← Term.elabTermEnsuringType (← `(RePPL.Ch.Syntax.Core.Phrase.widen
      (d := .positive) (e := .all) rfl RePPL.Ch.Syntax.Core.Phrase.pi)) valueType
    return some (row, ← `(by
      change ∀ input, $(← Term.exprToSyntax constantPi).eval
        RePPL.Ch.Carrier.Base.base (by rfl) input _ = _
      intro input
      simpa only [phrase_eval, RePPL.Ch.Syntax.Core.UnaryOp.eval,
        RePPL.Ch.Carrier.Base.base, RePPL.Ch.Syntax.Core.Var.get] using
        (RePPL.Inference.ADEV.Summary.piRow_agrees
          (argument := $(← Term.exprToSyntax argument)) _ _ input)))
  return none

/-- Fill a let of a library call with a let of its row, which agrees with the
call. The fold continues at a bind of a returned value, which `bindReturnSite`
then substitutes. A let whose row would pass `letCopyBudget` is left to the
bind's own rule at the call. -/
def libraryCallSite (goal : MVarId) (builtType program : Expr) :
    TacticM (Option (List MVarId)) := do
  let some #[source, continuation] ←
      Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.bind (← whnf program) | return none
  let some #[application] ←
      Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.ret (← whnf source) | return none
  let some #[function, argument] ←
      Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.app (← whnf application) | return none
  let some (row, agrees) ← callRow? function argument | return none
  let (size, uses) ← Trace.letCost row continuation
  unless Ch.Syntax.Let.letBudgetFits size uses do
    return none
  fillThrough goal builtType fun built => do
    try
      return some (← refineFresh built (← `(RePPL.Inference.ADEV.Summary.callReturnFill
        (function := $(← Term.exprToSyntax function))
        (argument := $(← Term.exprToSyntax argument))
        (row := $(← Term.exprToSyntax row)) (by rfl) ?_ ?_ $agrees ?_ ?_)))
    catch _ =>
      return none

/-- One step at a fold site, decided before reduction unfolds the site's
program: a registered summary at its head, then a registered rewrite from it,
then the rule's own premises. A call through a call is first made one call. A
let of a library call with a row continues at a let of the row, and a bind of a
returned value continues at the substituted continuation. A rewrite
that does not cover the site is passed over. At a named function with no
summary, or past such a rewrite, the step descends, and `deriveGoals` keeps the
body only if it leaves no refusal. -/
def deriveAdevSite (goal : MVarId) (program environment result loss : Expr) (only : Bool) :
    TacticM Bool := goal.withContext do
  let builtType ← mkAppM ``ADEV.Plan.Built #[environment, result, program, loss]
  let head ← Density.Registry.callHead? program
  if !only then
    if let some head := head then
      if let some goals ← summaryFill goal builtType head only then
        replaceMainGoal (← Request.exposeRequestGoals goals)
        return true
      for entry in ← Density.Registry.consultFor .rewrite head do
        if let some (.filled goals) ← applyRewrite goal builtType entry.declName then
          replaceMainGoal (← Request.exposeRequestGoals goals)
          return true
  if let some (flat, same) ← Continuous.composeCall? program (registeredOnly := true) then
    let premiseAt := fun program => do
      mkAppM ``Refinement.Premise
        #[← mkAppM ``ADEV.Plan.adevBuild #[program, environment, result, loss]]
    let target ← premiseAt flat
    match same with
    | none => replaceMainGoal [← Bracket.setTarget goal target]
    | some same =>
        let motive ← withLocalDeclD `program (← inferType flat)
          fun bound => do mkLambdaFVars #[bound] (← premiseAt bound)
        replaceMainGoal [← goal.replaceTargetEq target (← mkCongrArg motive same)]
    return true
  if let some body ← Continuous.unfoldAlias? program (registeredOnly := true) then
    let plan ← mkAppM ``ADEV.Plan.adevBuild #[body, environment, result, loss]
    replaceMainGoal [← Bracket.setTarget goal (← mkAppM ``Refinement.Premise #[plan])]
    return true
  if let some goals ← libraryCallSite goal builtType program then
    replaceMainGoal (← Request.exposeRequestGoals goals)
    return true
  if let some goals ← bindReturnSite goal builtType program then
    replaceMainGoal (← Request.exposeRequestGoals goals)
    return true
  let some rest ← descendSite goal | return false
  replaceMainGoal (← Request.exposeRequestGoals [rest])
  return true

/-- A loss's domain read through a constructed loss, as the fold's own premises
state it: `(Loss.identity context D).domain` is `D`. -/
def lossDomain (domain : Expr) : MetaM Expr := do
  let (``ADEV.Rules.LossData.domain, arguments) := domain.getAppFnArgs | return domain
  let some loss := arguments.back? | return domain
  let some info := getStructureInfo? (← getEnv) ``ADEV.Rules.LossData | return domain
  let some index := info.fieldNames.idxOf? `domain | return domain
  return (← project? loss index).getD domain

/-- Why a registered rewrite was not cut at a site: the two domains its
condition compares. -/
def domainExplanation? (rewrite : Name) (condition : Expr) : MetaM (Option MessageData) :=
  forallTelescope condition fun binders conclusion => do
    let #[input, inside] := binders | return none
    let hypothesis ← inferType inside
    unless hypothesis.isAppOf ``ADEV.Rules.LossData.domain do
      return none
    let domain := (← mkLambdaFVars #[input] conclusion).eta
    let site ← lossDomain (← mkLambdaFVars #[input] hypothesis).eta
    return some m!"the rewrite `{MessageData.ofConstName rewrite}` holds only on\
      {indentExpr domain}\nand the site's loss asks it on{indentExpr site}\n\
      so it is not cut here: the loss's domain must lie inside the rewrite's"

/-- Why a fold site is open, for the report: the missing summary and the
reason the fold cannot pass the body, which the run recorded when it undid the
body, or the refused node. Beside it, each registered rewrite whose domain does
not cover the site's names both domains. -/
def adevHoleExplanation (refusals : Array (MVarId × MessageData)) (hole : MVarId) :
    TacticM (Option MessageData) := hole.withContext do
  let target ← instantiateMVars (← hole.getType)
  let some (program, _, _, _) := Density.Registry.adevSite? target | return none
  let head ← Density.Registry.callHead? program
  let recorded := (refusals.find? (·.1 == hole)).map (·.2)
  let mut uncovered := m!""
  for (rewrite, condition) in ← uncoveredRewrites hole do
    if let some reason ← domainExplanation? rewrite condition then
      uncovered := m!"{uncovered}\n{reason}"
  let tools := m!"tools: a `@[church]` summary concluding \
    `Built environment result (f args) loss` at the function, or a `@[church]` rewrite \
    from the program to one the fold passes"
  unless head.any (Ch.Registry.Spelling.registeredProgram (← getEnv)) do
    let reason ← match recorded with
      | some refusal => pure refusal
      | none => pure <| match ← premiseRefusal? target with
        | some refusal => refusal.describe
        | none => m!"no step applies here"
    return some m!"the fold cannot pass this node: {reason}{uncovered}\n{tools}"
  let some head := head | return none
  let registered := !(Density.Registry.summariesFor (← getEnv) .adev head).isEmpty
  let missing := if registered then
      m!"no adev summary registered for `{MessageData.ofConstName head}` applies here"
    else
      m!"no adev summary is registered for `{MessageData.ofConstName head}`"
  let reason := match recorded with
    | some refusal => m!", and the fold cannot pass its body: {refusal}"
    | none => m!""
  return some m!"{missing}{reason}{uncovered}\n{tools}"

/-- Whether a fold site's body is derived on trial when the step descends it:
a named function's call site, or a site a registered rewrite does not cover,
where the rewrite's domain is reported beside a refusal. -/
def adevTrialSite (goal : MVarId) (site : Expr) (only : Bool) : TacticM Bool := do
  let some (program, _, _, _) := Density.Registry.adevSite? site | return false
  let head ← Density.Registry.callHead? program
  if ← Continuous.namedCall head then
    return true
  let some head := head | return false
  if only || (← Density.Registry.consultFor .rewrite head).isEmpty then
    return false
  return !(← uncoveredRewrites goal).isEmpty

/-- The ADEV fold, as `derive` meets its sites: `deriveAdevSite` at a site,
`adevTrialSite` for a trial, a refused node or call as the hole's refusal, and
`adevHoleExplanation` in the report. -/
def adevSiteFold : Core.Tactic.SiteFold.SiteFold where
  step goal site only := do
    let some (program, environment, result, loss) := Density.Registry.adevSite? site | return none
    return some (← deriveAdevSite goal program environment result loss only)
  trial := adevTrialSite
  refusal hole := return (← holeRefusal? hole).map (·.describe)
  explain := adevHoleExplanation

meta initialize Core.Tactic.SiteFold.registerSiteFold adevSiteFold

end RePPL.Inference.Derive.ADEV

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
