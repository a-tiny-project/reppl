import RePPL.Ag.Derive.Laws
import RePPL.Distributions.Categorical.ADEV

/-! `derive` at the ADEV fold's sites: a registered summary, a registered
rewrite that covers the site, a call through a call made one call, or the rule's
own premises, and the report on a site that stays open. -/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Elab Tactic Meta
syntax (name := derive) "derive" (&" only")? (" using " "[" term,* "]")? : tactic

/-! ### The ADEV fold's sites -/

/-- Run `derive` on some goals and return the goals it leaves. Of several
summaries that apply at a fold site, this is how each is tried. -/
def deriveNested (goals : List MVarId) (only : Bool) : TacticM (List MVarId) := do
  setGoals (← exposeRequestGoals goals)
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
  unless (Continuous.adevSite? site).isSome do
    return none
  let plan := plan.consumeMData.headBeta
  let rule ← whnf (mkAppN plan.getAppFn (plan.getAppArgs.extract 0 3))
  unless rule.isLambda do
    return none
  return some (mkApp2 (.const premise site.consumeMData.getAppFn.constLevels!) resultType
    (rule.beta (plan.getAppArgs.extract 3 plan.getAppArgs.size)))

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
  let some (program, environment, result, loss) := Continuous.adevSite? site | return false
  let accepted ← mkFreshExprMVar
    (← mkAppM ``Continuous.ADEV.Built #[environment, result, program, loss])
  let .ok matched ← Continuous.matchRule accepted.mvarId! ``Continuous.ADEV.Built
      (← inferType built)
    | return false
  matched.assign built
  let built ← instantiateMVars accepted
  let premise ← sitePremise goal
  if premise.isAppOfArity ``PSum 2 then
    goal.assign (mkApp3 (.const ``PSum.inl premise.getAppFn.constLevels!)
      premise.appFn!.appArg! premise.appArg! built)
    return true
  goal.assign built
  return true

/-- Take the rule's own premises at a fold site: the cut's second alternative.
A node the fold leaves to a summary has no second alternative. -/
def descendSite (goal : MVarId) : MetaM (Option MVarId) := do
  let premise ← sitePremise goal
  unless premise.isAppOfArity ``PSum 2 do
    return none
  let rest ← mkFreshExprSyntheticOpaqueMVar premise.appArg!
  goal.assign (mkApp3 (.const ``PSum.inr premise.getAppFn.constLevels!)
    premise.appFn!.appArg! premise.appArg! rest)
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
    TacticM (Option (List MVarId)) :=
  fillThrough goal builtType fun built => do
    let .done (.ok goals) ← Continuous.attemptCandidate goal declaration
        (Continuous.applyMatched built declaration)
      | return none
    return some goals

/-- Fill a fold site from the registered ADEV summaries at its head. Of those
that apply, the first whose premises all close is taken, and failing that the
first that applies. Only a choice among several needs the trial runs. -/
def summaryFill (goal : MVarId) (builtType : Expr) (head : Name) (only : Bool) :
    TacticM (Option (List MVarId)) := do
  let mut applicable : Array Name := #[]
  for entry in Continuous.summariesFor (← getEnv) .adev head do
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

/-- Fill a fold site through one registered rewrite `⟦i⟧ = ⟦j⟧` from its
program: the rewrite's source is the site's interpretation, and the fold
continues at the right side. The equation reaches `rewriteFill` on its domain.
A global rewrite holds on every input, and a kernel equation is read at every
environment first. The site's loss's domain must lie inside the rewrite's,
which closes by `exact` or a projection. A rewrite whose domain does not cover
the site's is undone, so registering it never costs the fold its own rule. -/
def applyRewrite (goal : MVarId) (builtType : Expr) (declaration : Name) :
    TacticM (Option RewriteFill) := do
  let uncovered ← IO.mkRef (none : Option Expr)
  let filled ← fillThrough goal builtType fun built => do
    let .ok goals ← Continuous.applyMatched built ``Continuous.ADEV.rewriteFill
      | return none
    let some same ← goals.findM? fun goal => return (← goal.getTag) == `same
      | throwError "derive: the rewrite fill names no equation"
    let rewrite ← mkConstWithFreshMVarLevels declaration
    let form ← Continuous.rewriteForm? (← inferType rewrite)
    -- A global rewrite holds on every input, and a kernel equation is read
    -- pointwise first.
    let mut equation := same
    if form != some .onDomain then
      let .ok [global] ← Continuous.applyMatched equation ``Continuous.ADEV.globally
        | return none
      equation := global
    if form == some .kernel then
      let .ok [kernel] ← Continuous.applyMatched equation ``Continuous.ADEV.pointwise
        | return none
      equation := kernel
    let .done (.ok premises) ← Continuous.attemptCandidate goal declaration
        (Continuous.applyMatched equation declaration)
      | return none
    -- The site's domain against the rewrite's. A rewrite that does not cover
    -- the site is undone.
    if let some within ← goals.findM? fun goal => return (← goal.getTag) == `within then
      unless ← closeWithin within do
        uncovered.set (some (← instantiateMVars (← within.getType)))
        return none
    return some (goals ++ premises)
  if let some condition ← uncovered.get then
    return some (.uncovered condition)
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
  | .construct head => m!"it reaches `{head.getString!}`, which the fold leaves \
      to a summary"
  | .call head => m!"it calls `{MessageData.ofConstName head}`, which has no adev summary \
      and whose body the fold cannot pass either"

/-- Whether a fold site's head is a named function rather than a constructor.
The `Code` constructor aliases are reducible abbreviations, so they count as
the constructors they abbreviate. Only a named function's call site is where a
refusal is reported. -/
def namedCall (head : Option Name) : MetaM Bool := do
  match head with
  | some head => return !(``Ch.Phrase).isPrefixOf head && !(← isReducible head)
  | none => return false

/-- The refusal a node's premise states, when it reduces to a `Built` of a
node the fold leaves open or to a missing rule. -/
def premiseRefusal? (target : Expr) : MetaM (Option FoldRefusal) := do
  let target ← whnf target
  match target.getAppFnArgs with
  | (``Continuous.ADEV.MissingRule, #[rule]) =>
      match ← whnf rule with
      | .lit (.strVal text) => return some (.comparison text)
      | _ => return some (.comparison s!"{rule}")
  | (``Continuous.ADEV.Built, _) =>
      let some program ← Ch.argumentNamed? ``Continuous.ADEV.Built `program target
        | return none
      return (← whnf program).getAppFn.constName?.map .construct
  | _ => return none

/-- The refusal a hole records: a call it could not pass, or a refused node. -/
def holeRefusal? (hole : MVarId) : MetaM (Option FoldRefusal) := hole.withContext do
  let target ← instantiateMVars (← hole.getType)
  if let some (program, _, _, _) := Continuous.adevSite? target then
    let head ← Continuous.callHead? program
    if head.any (Ch.registeredProgram (← getEnv)) then
      return head.map .call
  premiseRefusal? target

/-- The registered rewrites at a fold site whose domain does not cover the
site's, each with the condition it leaves open. -/
def uncoveredRewrites (goal : MVarId) : TacticM (Array (Name × Expr)) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some (program, environment, result, loss) := Continuous.adevSite? target | return #[]
  let some head ← Continuous.callHead? program | return #[]
  let builtType ← mkAppM ``Continuous.ADEV.Built #[environment, result, program, loss]
  let mut uncovered := #[]
  for entry in Continuous.summariesFor (← getEnv) .rewrite head do
    let fill ← withoutModifyingState (applyRewrite goal builtType entry.declName)
    if let some (.uncovered condition) := fill then
      uncovered := uncovered.push (entry.declName, condition)
  return uncovered

/-- A named program whose body is itself a call of a named function, unfolded
once: `draw := gaussian (θ, 1)` is keyed by `gaussian` only after `draw` is
unfolded. A body that starts with a constructor stays folded, so a refusal in
it is reported at the name. With `registeredOnly`, both names and the body
are read through the spelling registry. -/
def unfoldAlias? (program : Expr) (registeredOnly : Bool := false) : MetaM (Option Expr) := do
  let program := (← instantiateMVars program).consumeMData
  let named := fun (head : Option Name) => do
    if registeredOnly then
      return head.any (Ch.registeredProgram (← getEnv))
    namedCall head
  unless ← named program.getAppFn.constName? do
    return none
  let body? ← if registeredOnly then
    pure ((← Ch.programEquation? program).map Prod.fst)
  else
    unfoldDefinition? program
  let some body := body? | return none
  unless ← named (← Continuous.callHead? body) do
    return none
  return some body

/-- A value with its substitutions carried out, constructor by constructor. Only
`Phrase.subst` is reduced, so literals and names stay as written. -/
partial def substituted (value : Expr) : MetaM Expr := do
  let value := value.consumeMData
  let value ← if value.isAppOf ``Ch.Phrase.subst then whnfD value else pure value
  let arguments ← value.getAppArgs.mapM fun argument => do
    if (← whnfR (← inferType argument)).isAppOf ``Ch.Phrase then
      substituted argument
    else
      pure argument
  return mkAppN value.getAppFn arguments

/-- Whether a substitution is a call's: `comp (lift τ) (single b)` down to
`Surface.closedSubstitution`, the chain the notation elaborates a call to. -/
partial def callChain (substitution : Expr) : Bool :=
  match substitution.consumeMData.getAppFnArgs with
  | (``Ch.Substitution.comp, #[_, _, _, lifted, replacement]) =>
      match lifted.consumeMData.getAppFnArgs with
      | (``Ch.Substitution.lift, #[_, _, _, rest]) =>
          replacement.consumeMData.isAppOf ``Ch.Substitution.single && callChain rest
      | _ => false
  | _ => substitution.consumeMData.isAppOf ``Ch.Surface.closedSubstitution

/-- A call through a call made one call, with the equation that says so. The
site's program is `(g.subst σ₀).subst σ`, or `f.subst σ` for a named function
whose body is the call `g.subst σ₀`, which is unfolded first: `normal.subst σ`
meets `(gaussian.subst σ₀).subst σ`. `Phrase.subst_comp` makes it
`g.subst (σ₀.comp σ)`, and the call-form laws push the composed substitution
through `σ₀`'s parameters, so the program is a call of `g` at substituted
arguments. Those arguments are then substituted out, and a program whose
substitution is a call's is marked as a call of `g`, so it reads, and prints, as
a call written in the notation.
The equation is absent when the two programs agree by definition. With
`registeredOnly`, named calls and their bodies are read through the spelling
registry. -/
def composeCall? (program : Expr) (registeredOnly : Bool := false) :
    MetaM (Option (Expr × Option Expr)) := do
  let program := (← instantiateMVars program).consumeMData
  let (``Ch.Phrase.subst, arguments) := program.getAppFnArgs | return none
  let some inner := arguments[2]? | return none
  let inner := inner.consumeMData
  let mut start := program
  unless inner.isAppOf ``Ch.Phrase.subst do
    let named := fun (head : Option Name) => do
      if registeredOnly then
        return head.any (Ch.registeredProgram (← getEnv))
      namedCall head
    unless ← named inner.getAppFn.constName? do
      return none
    let body? ← if registeredOnly then
      pure ((← Ch.programEquation? inner).map Prod.fst)
    else
      unfoldDefinition? inner
    let some body := body? | return none
    let body := body.consumeMData
    unless body.isAppOf ``Ch.Phrase.subst && (← named (← Continuous.callHead? body)) do
      return none
    start := mkAppN program.getAppFn (arguments.set! 2 body)
  let mut laws : SimpTheorems := {}
  for law in [``Ch.Phrase.subst_comp, ``Continuous.ADEV.call_form_comp,
      ``Continuous.ADEV.closed_comp] do
    laws ← laws.addConst law
  let context ← Simp.mkContext {} (simpTheorems := #[laws])
    (congrTheorems := ← getSimpCongrTheorems)
  let (flat, _) ← simp start context
  if flat.expr == start then
    return none
  let call ← Meta.transform flat.expr (post := fun expression => do
    if expression.isAppOf ``Ch.Substitution.single && expression.getAppNumArgs ≥ 3 then
      return .done (mkAppN expression.getAppFn
        (← expression.getAppArgs.modifyM 2 substituted))
    return .done expression.eta)
  let some head ← Continuous.callHead? call | return some (call, flat.proof?)
  let some substitution := call.getAppArgs[4]? | return some (call, flat.proof?)
  unless callChain substitution do
    return some (call, flat.proof?)
  return some (mkMData (KVMap.empty.setName Ch.Surface.callKey head) call, flat.proof?)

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
    goal.assign value
    return goals

/-- Fill a bind of a returned value with its continuation at the value. The
bound value is then the value itself, so a comparison of it reads the value,
where the bind's own rule would refuse it, and the bind asks no integrability.
The fill leaves the value's evidence, the continuation's interpretation, and the
fold's premise at the substituted continuation. A let whose copies would pass
`letCopyBudget` is left to the bind's own rule. -/
def bindReturnSite (goal : MVarId) (builtType program : Expr) :
    TacticM (Option (List MVarId)) := do
  let some (value, continuation) ← letParts? program | return none
  let (size, uses) ← letCost value continuation
  unless letSubstitutes size uses do
    return none
  fillThrough goal builtType fun built => do
    try
      let goals ← refineFresh built (← `(RePPL.Ag.Continuous.ADEV.bindReturnFill
        ((RePPL.Ch.Semantics.firstOrder? _).get (by decide +kernel)).down ?_ ?_ ?_))
      -- The premise at the continuation is read with its substitution
      -- carried out, so the trace names the program the fold continues at.
      some <$> goals.mapM fun goal => goal.withContext do
        let some (program, environment, result, loss) :=
            Continuous.adevSite? (← instantiateMVars (← goal.getType))
          | return goal
        let plan ← mkAppM ``Continuous.ADEV.adevBuild
          #[← substituted program, environment, result, loss]
        Continuous.setTarget goal (← mkAppM ``Refinement.Premise #[plan])
    catch _ =>
      return none

/-- The row a library call agrees with, when the fill covers the call, and the
row's agreement: the positive exponential of any real and the positive π, each
read as a real, agree by `expPositive_val` and `positivePi_val`, and the
positive square root of a positive read as a real agrees by computation. A
square root is covered only when its argument is written as a positive read as
a real, which is where its positivity is known. The logarithm has no row. -/
def callRow? (function argument : Expr) : TermElabM (Option (Expr × Term)) := do
  let unary := fun (op : Name) (child : Expr) => mkAppM ``Ch.Phrase.unary #[mkConst op, child]
  let toReal := unary ``Ch.UnaryOp.positiveToReal
  match (← whnf function).constName? with
  | some ``Ch.RealFunction.exp =>
      return some (← toReal (← unary ``Ch.UnaryOp.expPositive argument),
        ← `(fun _ => (RePPL.Ch.Semantics.expPositive_val _).symm))
  | some ``Ch.RealFunction.pi =>
      let some context := (← whnfR (← inferType argument)).getAppArgs.toList.head?
        | return none
      let pi ← mkAppOptM ``Ch.Phrase.nullary
        #[some context, none, some (mkConst ``Ch.NullaryOp.positivePi)]
      return some (← toReal pi, ← `(fun _ => (RePPL.Ch.Semantics.positivePi_val _).symm))
  | some ``Ch.RealFunction.sqrt =>
      let some #[op, positive] ←
          Continuous.explicitArguments? ``Ch.Phrase.unary (← whnf argument) | return none
      unless (← whnf op).isConstOf ``Ch.UnaryOp.positiveToReal do
        return none
      return some (← toReal (← unary ``Ch.UnaryOp.positiveSqrt positive), ← `(fun _ => rfl))
  | _ => return none

/-- Fill a let of a library call with a let of its row, which agrees with the
call. The fold continues at a bind of a returned value, which `bindReturnSite`
then substitutes. A let whose row would pass `letCopyBudget` is left to the
bind's own rule at the call. -/
def libraryCallSite (goal : MVarId) (builtType program : Expr) :
    TacticM (Option (List MVarId)) := do
  let some #[source, continuation] ←
      Continuous.explicitArguments? ``Ch.Phrase.bind (← whnf program) | return none
  let some #[function, argument] ←
      Continuous.explicitArguments? ``Ch.Phrase.realFn (← whnf source) | return none
  let some (row, agrees) ← callRow? function argument | return none
  let (size, uses) ← letCost row continuation
  unless letSubstitutes size uses do
    return none
  fillThrough goal builtType fun built => do
    try
      return some (← refineFresh built (← `(RePPL.Ag.Continuous.ADEV.callReturnFill
        (row := $(← Term.exprToSyntax row)) ?_ ?_ $agrees ?_ ?_)))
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
  let builtType ← mkAppM ``Continuous.ADEV.Built #[environment, result, program, loss]
  let head ← Continuous.callHead? program
  if !only then
    if let some head := head then
      if let some goals ← summaryFill goal builtType head only then
        replaceMainGoal (← exposeRequestGoals goals)
        return true
      for entry in Continuous.summariesFor (← getEnv) .rewrite head do
        if let some (.filled goals) ← applyRewrite goal builtType entry.declName then
          replaceMainGoal (← exposeRequestGoals goals)
          return true
  if let some (flat, same) ← composeCall? program (registeredOnly := true) then
    let premiseAt := fun program => do
      mkAppM ``Refinement.Premise
        #[← mkAppM ``Continuous.ADEV.adevBuild #[program, environment, result, loss]]
    let target ← premiseAt flat
    match same with
    | none => replaceMainGoal [← Continuous.setTarget goal target]
    | some same =>
        let motive ← withLocalDeclD `program (← inferType flat) fun bound => do
          mkLambdaFVars #[bound] (← premiseAt bound)
        replaceMainGoal [← goal.replaceTargetEq target (← mkCongrArg motive same)]
    return true
  if let some body ← unfoldAlias? program (registeredOnly := true) then
    let plan ← mkAppM ``Continuous.ADEV.adevBuild #[body, environment, result, loss]
    replaceMainGoal [← Continuous.setTarget goal (← mkAppM ``Refinement.Premise #[plan])]
    return true
  if let some goals ← libraryCallSite goal builtType program then
    replaceMainGoal (← exposeRequestGoals goals)
    return true
  if let some goals ← bindReturnSite goal builtType program then
    replaceMainGoal (← exposeRequestGoals goals)
    return true
  let some rest ← descendSite goal | return false
  replaceMainGoal (← exposeRequestGoals [rest])
  return true

/-- A loss's domain read through a constructed loss, as the fold's own premises
state it: `(Loss.identity context D).domain` is `D`. -/
def lossDomain (domain : Expr) : MetaM Expr := do
  let (``Continuous.ADEV.LossData.domain, arguments) := domain.getAppFnArgs | return domain
  let some loss := arguments.back? | return domain
  let some info := getStructureInfo? (← getEnv) ``Continuous.ADEV.LossData | return domain
  let some index := info.fieldNames.idxOf? `domain | return domain
  return (← project? loss index).getD domain

/-- Why a registered rewrite was not cut at a site: the two domains its
condition compares. -/
def domainExplanation? (rewrite : Name) (condition : Expr) : MetaM (Option MessageData) :=
  forallTelescope condition fun binders conclusion => do
    let #[input, inside] := binders | return none
    let hypothesis ← inferType inside
    unless hypothesis.isAppOf ``Continuous.ADEV.LossData.domain do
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
def adevHoleExplanation (refusals : Array (MVarId × FoldRefusal)) (hole : MVarId) :
    TacticM (Option MessageData) := hole.withContext do
  let target ← instantiateMVars (← hole.getType)
  let some (program, _, _, _) := Continuous.adevSite? target | return none
  let head ← Continuous.callHead? program
  let recorded := (refusals.find? (·.1 == hole)).map (·.2)
  let mut uncovered := m!""
  for (rewrite, condition) in ← uncoveredRewrites hole do
    if let some reason ← domainExplanation? rewrite condition then
      uncovered := m!"{uncovered}\n{reason}"
  let tools := m!"tools: a `@[church]` summary concluding \
    `Built environment result (f args) loss` at the function, or a `@[church]` rewrite \
    from the program to one the fold passes"
  unless head.any (Ch.registeredProgram (← getEnv)) do
    let reason ← match recorded with
      | some refusal => pure refusal.describe
      | none => pure <| match ← premiseRefusal? target with
        | some refusal => refusal.describe
        | none => m!"no step applies here"
    return some m!"the fold cannot pass this node: {reason}{uncovered}\n{tools}"
  let some head := head | return none
  let registered := !(Continuous.summariesFor (← getEnv) .adev head).isEmpty
  let missing := if registered then
      m!"no adev summary registered for `{MessageData.ofConstName head}` applies here"
    else
      m!"no adev summary is registered for `{MessageData.ofConstName head}`"
  let reason := match recorded with
    | some refusal => m!", and the fold cannot pass its body: {refusal.describe}"
    | none => m!""
  return some m!"{missing}{reason}{uncovered}\n{tools}"

end RePPL.Ag
