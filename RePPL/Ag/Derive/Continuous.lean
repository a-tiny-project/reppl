import RePPL.Ag.Derive.Finite
import RePPL.Ag.Continuous.Range
import RePPL.Ag.Continuous.Match
import RePPL.Ch.HigherOrder.RecurKernel

/-! `derive`'s continuous steps: the registry's cuts, the continuous request
plans, reflection of interpretations and value evidence, delivery, and the
closers for the premises the ADEV fold states along related curves and for the
directional plan's neighborhoods. -/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Elab Tactic Meta

/-- A realizer's subject, which a plan often states as the first component of
a pair it has just built, `⟨value, law⟩.1`. That one projection is taken, and
nothing else is reduced. -/
def realizedSubject (subject : Expr) : MetaM (Option Expr) := do
  let subject := subject.consumeMData
  let projection ← match subject with
    | .proj .. => pure (some subject)
    | _ =>
      match subject.getAppFn.constName? with
      | some function =>
        if (← getProjectionFnInfo? function).isSome then
          pure ((← unfoldDefinition? subject).map (·.headBeta))
        else
          pure none
      | none => pure none
  let some projection := projection | return some subject
  let some component ← reduceProj? projection | return some subject
  return some (← instantiateMVars component).eta

/-- A declaration read at a goal: the declaration applied to one fresh
metavariable per binder, each named by its binder. A plan is one such
declaration. -/
structure PlanInstance where
  plan : Name
  applied : Expr
  binders : Array (Name × Expr)

/-- The argument a binder holds. A name the declaration does not bind means
`derive`'s dispatch no longer matches its signature. -/
def PlanInstance.argument (planned : PlanInstance) (binder : Name) : MetaM Expr := do
  let some (_, argument) := planned.binders.find? (·.1 == binder)
    | throwError "derive: `{MessageData.ofConstName planned.plan}` has no argument named \
      `{binder}`"
  instantiateMVars argument

/-- Whether a binder is still open: its own fresh metavariable has no value. A
binder the goal fills with one of the goal's own metavariables is filled, as
the goal states it. -/
def PlanInstance.isOpen (planned : PlanInstance) (binder : Name) : MetaM Bool := do
  let some (_, .mvar id) := planned.binders.find? (·.1 == binder)
    | throwError "derive: `{MessageData.ofConstName planned.plan}` has no argument named \
        `{binder}`"
  return !(← id.isAssigned) && !(← id.isDelayedAssigned)

/-- Read a declaration at a goal. Every binder becomes a fresh metavariable,
and `stated`, the part of the conclusion the goal is, is matched with the goal
by syntax (`Continuous.matchTerms`), which assigns every argument the goal
determines. Its proof arguments are side conditions, checked after the match at
default transparency. No argument is read by position. A conclusion that does
not match the goal is `none`, and the caller undoes what matching assigned. A
match through a spelling that does not hold by definition casts the applied
declaration to the goal along the spelling's equation when the goal is the
whole conclusion, and is `none` otherwise. -/
def matchDeclaration? (declaration : Name) (goal : Expr)
    (stated : Expr → MetaM Expr := pure) : MetaM (Option PlanInstance) := do
  let function ← mkConstWithFreshMVarLevels declaration
  let type ← inferType function
  let names ← forallTelescopeReducing type fun binders _ =>
    binders.mapM (·.fvarId!.getUserName)
  let (arguments, _, conclusion) ← forallMetaTelescopeReducing type
  let stated ← stated conclusion
  let applied := mkAppN function arguments
  let applied ← match ← (try Continuous.matchTerms declaration stated goal
      catch _ => pure (.error { rule := declaration, stated, found := goal })) with
    | .error _ => return none
    | .ok none => pure applied
    | .ok (some restated) =>
      if restated.definitional then
        pure applied
      else if stated == conclusion then
        mkEqMPR restated.proof applied
      else
        return none
  return some { plan := declaration, applied, binders := names.zip arguments }

/-- Apply one selected declaration by unifying its conclusion with the goal.
Every binder the goal does not determine becomes a goal, in the declaration's
order. This is the application point for derived premises; a plan goes through
`instantiatePlan?` and `applyPlan`, which share `matchDeclaration?`. -/
def applyMatchedDeclaration (goal : MVarId) (declaration : Name) :
    TacticM (Option (List MVarId)) := goal.withContext do
  let saved ← saveState
  try
    let .done (some matched) ← Continuous.attemptCandidate goal declaration
        (matchDeclaration? declaration (← goal.getType))
      | saved.restore
        return none
    goal.assign (← instantiateMVars matched.applied)
    let mut goals := []
    for (binder, argument) in matched.binders do
      if ← matched.isOpen binder then
        goals := goals ++ [argument.mvarId!]
    return some goals
  catch _ =>
    saved.restore
    return none

/-- Read a plan at a goal: `matchDeclaration?` with the plan's conclusion
`Refinement T` stated as `T`. -/
def instantiatePlan? (plan : Name) (goal : Expr) : MetaM (Option PlanInstance) :=
  matchDeclaration? plan goal fun conclusion => do
    let conclusion ← whnfR conclusion
    unless conclusion.isAppOfArity ``Refinement 1 do
      throwError "derive: `{MessageData.ofConstName plan}` is not a plan: it does not \
        conclude a `Refinement`"
    return conclusion.appArg!

/-- Why a plan does not apply at a goal: the matcher's one-line miss for the
plan's conclusion `Refinement T` stated as `T`, or `none` when it matches. -/
def planMiss? (plan : Name) (goal : Expr) : MetaM (Option MessageData) :=
  withoutModifyingState do
    let type ← inferType (← mkConstWithFreshMVarLevels plan)
    let (_, _, conclusion) ← forallMetaTelescopeReducing type
    let conclusion ← whnfR conclusion
    unless conclusion.isAppOfArity ``Refinement 1 do
      return none
    match ← Continuous.matchTerms plan conclusion.appArg! goal with
    | .error miss => return some miss.line
    | .ok _ => return none

/-- Apply an instantiated plan, exposing its premise as `applyRequestPlan`
does. Every binder must hold a value by now. One that the goal did not
determine and no reader supplied means `derive`'s dispatch no longer matches
the plan's signature, which is an error, not a hole. -/
def applyPlan (planned : PlanInstance) : TacticM Unit := do
  for (binder, _) in planned.binders do
    if ← planned.isOpen binder then
      throwError "derive: `{MessageData.ofConstName planned.plan}` was selected for this goal, \
        but its argument `{binder}` is neither determined by the goal nor read from it"
  applyRequestPlan (← instantiateMVars planned.applied) planned.plan

/-- Where each goal names its subject: the argument, by its binder's name, and
how the subject is read from it. A request names its source, an interpretation
its program, a delivery the program of its kernel, a bound its weight or its
integrand, and a realizer the value it realizes. An integral's goal is
quantified over the request's parameters, so `goalHead?` reads it under that
binder. An interpretation goal, on either side, names its program through
`Continuous.semanticHead?`. -/
def goalSubjects : Array (Name × Name × (Expr → MetaM (Option Expr))) := #[
  (``Ch.Semantics.RecognizedRecur, `body, fun body => pure (some body)),
  (``Continuous.Deliverable, `target, Continuous.interpretationSource?),
  (``Continuous.DeliverableAt, `target, Continuous.interpretationSource?),
  (``Answer, `source, fun source => pure (some source)),
  (``Continuous.ChurchBound, `weight, fun weight => pure (some weight.consumeMData)),
  (``Continuous.IntegrandBound, `integrand, fun integrand => pure (some integrand.consumeMData)),
  (``Realizer, `w, realizedSubject)]

/-- The head constant a goal is about, used to select registered summaries.
A goal in `goalSubjects` names its subject, an integral at every parameter names
the program whose kernel it integrates against, and a law goal names the
program on the left of its equation. -/
def goalHead? (target : Expr) : MetaM (Option Name) := do
  if let some semantic ← Continuous.semanticHead? target then
    unless semantic.kernel do
      return ← Continuous.termHead? semantic.program
  let head := target.getAppFn.constName
  if let some (_, binder, read) := goalSubjects.find? (·.1 == head) then
    let some argument ← Ch.argumentNamed? head binder target | return none
    let some subject ← read argument | return none
    return ← Continuous.termHead? subject
  if let .forallE .. := target then
    return ← forallBoundedTelescope target (some 1) fun _ body => do
      let some program ← Continuous.integralSource? body | return none
      Continuous.termHead? program
  let some (_, left, _) := target.eq? | return none
  let some program ← Continuous.interpretationSource? left | return none
  Continuous.termHead? program

/-- The registered summaries that could close this goal, as `exact` steps, each
with the declaration it names. A
request is usually spelled through an abbreviation, so a goal that names no
head as written is read again after one reduction. A bound may be generic, in a
condition or in another bound, so a bound that does not close the goal outright
is applied and its premises go back to the step loop. Nested bound premises
recurse through that loop, which stops after `deriveStepBound` steps. -/
def registryCuts (target : Expr) :
    TacticM (Array (Name × TSyntax ``Parser.Tactic.tacticSeq)) := do
  let direct ← goalHead? target
  let reduced ← match direct with
    | some head => pure (some head)
    | none => do goalHead? (← whnf target)
  let some head := reduced | return #[]
  let entries := (Continuous.summariesAt (← getEnv) head).filter fun entry =>
    entry.kind != .normalizable && entry.kind != .adev && entry.kind != .certificate &&
      entry.kind != .termination && entry.kind != .ceiling && entry.kind != .admission
  entries.mapM fun entry => (entry.declName, ·) <$>
    if entry.kind == .bound || entry.kind == .integrandBound then
      `(tacticSeq| first
        | exact $(mkIdent entry.declName)
        | apply $(mkIdent entry.declName))
    else
      `(tacticSeq| first
        | exact $(mkIdent entry.declName)
        | exact $(mkIdent entry.declName) ..)

/-- Apply a registered density realizer at its density head, leaving its
Church value premises for reflection. -/
def deriveRegisteredRealizer (target : Expr) : TacticM Bool := do
  unless target.isAppOf ``Realizer do
    return false
  let some density ← Ch.argumentNamed? ``Realizer `w target | return false
  let some head ← Continuous.termHead? density.consumeMData | return false
  for entry in Continuous.summariesFor (← getEnv) .realizer head do
    if let some goals ← applyMatchedDeclaration (← getMainGoal) entry.declName then
      replaceMainGoal goals
      return true
  return false

/-- Turn a mass-evidence premise for a Church kernel at encoded parameters
into the normalizability obligations already served by the registry. A fact at
a fixed interpretation fixes the lemma's reference. A fact over every
interpretation leaves it open, and the goal's own interpretation fills it. A
mass whose source has no Church interpretation remains an explicit hole. -/
def deriveMassEvidence (target : Expr) : TacticM Bool := do
  unless target.isAppOf ``Continuous.MassEvidence do
    return false
  let saved ← saveState
  let main ← getMainGoal
  if let some goals ← applyMatchedDeclaration main
      ``Continuous.MassEvidence.ofNormalizablePrecomp then
    try
      setGoals goals
      for goal in goals.reverse do
        unless ← goal.isAssigned do
          if ← Continuous.isNormalizability (← goal.getType) then
            Continuous.closeNormalizable goal
      let value ← instantiateMVars (.mvar main)
      let read (binder : Name) :=
        Ch.argumentNamed? ``Continuous.MassEvidence.ofNormalizablePrecomp binder value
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

/-- Whether a reflection plan leaves its own goal: a construct the reflector
does not descend at has the goal itself as its premise, `head` applied with
the same subject as its argument `binder`. Taking that step again would never
end, so the goal is left as one hole. A premise about a child is progress and
passes. -/
def leavesWhole (plan : Expr) (head binder : Name) (subject : Expr) : MetaM Bool := do
  let premise ← whnf (← mkAppM ``Refinement.Premise #[plan])
  let some other ← Ch.argumentNamed? head binder premise | return false
  return (← instantiateMVars other) == (← instantiateMVars subject)

/-- Whether a `@[church]` summary of this kind is registered at the value's head. -/
def registeredAt (kind : Continuous.SummaryKind) (value : Expr) : MetaM Bool := do
  let some head ← Continuous.termHead? value | return false
  return !(Continuous.summariesFor (← getEnv) kind head).isEmpty

/-- `rejection` at a likelihood spelled as a nonnegative value `L`: the site is
delivered as `normalize (condition proposal (toNNReal (nnrealToReal L)))`,
which has the same kernel, when the real weight `nnrealToReal L` has a range
that tops out above zero, or when `L` is a positive call whose registered
ceiling reads no draw (`Continuous.Reading.ceilingBounds`). It leaves the
rewritten program's interpretation as a premise, beside the plan's own. -/
def deriveClamped (target proposal likelihood : Expr) : TacticM Bool := do
  let weight ← mkAppM ``Ch.Val.nnrealToReal #[likelihood]
  let ranged ← match ← Continuous.readRange? weight with
    | some range => pure (decide (0 < range.high))
    | none => pure false
  unless ranged || (← Continuous.Reading.ceilingBounds likelihood) do
    return false
  let some model ← Continuous.interpretationOf? target | return false
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some environment ← Ch.argumentNamed? ``Continuous.Deliverable `environment type
    | return false
  let some result ← Ch.argumentNamed? ``Continuous.Deliverable `result type
    | return false
  let clamped ← mkAppM ``Ch.Phrase.normalize
    #[← mkAppM ``Ch.Code.condition #[proposal, ← mkAppM ``Ch.Val.toNNReal #[weight]]]
  let interpretation ← mkFreshExprSyntheticOpaqueMVar
    (← mkAppM ``Ch.Semantics.Interpretation #[environment, result, clamped])
  let exists_ ← mkAppM ``Nonempty.intro #[interpretation]
  let plan ← try
      mkAppOptM ``Continuous.boundedPlan
        #[none, none, none, none, some proposal, some weight, some exists_]
    catch _ => return false
  let same ← mkEqSymm (← mkAppM ``Continuous.normalize_condition_clamped
    #[likelihood, model, ← mkAppM ``Continuous.chosen #[exists_]])
  let some (_, chosenKernel, _) := (← inferType same).eq? | return false
  let some movedType ←
      Continuous.replaceArgumentNamed? ``Continuous.Deliverable `target type chosenKernel
    | return false
  let moved ← mkFreshExprSyntheticOpaqueMVar movedType
  goal.assign (← mkAppM ``Continuous.Deliverable.transport #[moved, same])
  replaceMainGoal [moved.mvarId!]
  applyRequestPlan plan
  appendGoals [interpretation.mvarId!]
  return true

/-- `rejection` from a bound, at the delivery of
`normalize (condition proposal (toNNReal w))`. It fires when a `@[church]`
bound is registered at the head of `w`, or when `w`'s range tops out above
zero, and then leaves the bound, the proposal's interpretation, and the
proposal's admission as premises. -/
def deriveBounded (target program : Expr) : TacticM Bool := do
  let site ← Continuous.boundedSite program
  if let .unclamped proposal likelihood := site then
    return ← try commitWhen (deriveClamped target proposal likelihood) catch _ => pure false
  let .bounded proposal weight := site | return false
  unless ← registeredAt .bound weight do
    let some range ← Continuous.readRange? weight | return false
    unless 0 < range.high do
      return false
  let some model ← Continuous.interpretationOf? target | return false
  -- The plan asks only that the model's interpretation exists, and delivers
  -- the chosen one's kernel.
  let chosen ← Ch.argumentNamed? ``Continuous.chosen `interpretations model
  let exists_ ← match chosen with
    | some interpretations => pure interpretations
    | none => mkAppM ``Nonempty.intro #[model]
  let plan ← try
      mkAppOptM ``Continuous.boundedPlan
        #[none, none, none, none, some proposal, some weight, some exists_]
    catch _ => return false
  -- A goal at the interpretation itself moves to the chosen one's kernel.
  if chosen.isNone then
    let same ← mkAppM ``Continuous.chosen_intro #[model]
    let some (_, chosenKernel, _) := (← inferType same).eq? | return false
    let goal ← getMainGoal
    let type ← instantiateMVars (← goal.getType)
    let some movedType ←
        Continuous.replaceArgumentNamed? ``Continuous.Deliverable `target type chosenKernel
      | return false
    let moved ← mkFreshExprSyntheticOpaqueMVar movedType
    goal.assign (← mkAppM ``Continuous.Deliverable.transport #[moved, same])
    replaceMainGoal [moved.mvarId!]
  applyRequestPlan plan
  return true

/-- The expectation of an integrand with no range of its own, under a program
that ends in `ret tail`: the integrand is bounded where the tail's range says
the return lands, and the prefix's expectation moves along the return. The
prefix's result is first-order by computation. It leaves the prefix's
interpretation and both measurabilities as premises. -/
def deriveThroughReturn (program integrand : Expr) : TacticM Bool := do
  let some #[_, continuation] ←
      Continuous.explicitArguments? ``Ch.Phrase.bind (← whnf program)
    | return false
  let some #[tail] ← Continuous.explicitArguments? ``Ch.Phrase.ret (← whnf continuation)
    | return false
  let some tailRange ← Continuous.readRange? tail | return false
  let some context ← Continuous.valueContext? integrand | return false
  let context ← whnf context
  let some returnedType ← Ch.argumentNamed? ``List.cons `head context | return false
  let some rest ← Ch.argumentNamed? ``List.cons `tail context | return false
  let box ← mkAppOptM ``Continuous.Box.cons #[some returnedType, some rest,
    ← mkAppM ``Option.some #[tailRange.toExpr], ← mkAppM ``Continuous.Box.unknown #[rest]]
  let some range ← Continuous.readRangeIn? integrand box | return false
  let tailRange ← Term.exprToSyntax tailRange.toExpr
  let range ← Term.exprToSyntax range.toExpr
  let .ok () ← Continuous.ruleMatches (← getMainGoal) ``Continuous.ChurchExpectation.transport
    | return false
  try commitWhen do
    evalTactic (← `(tactic| refine RePPL.Ag.Continuous.ChurchExpectation.transport
      (RePPL.Ag.Continuous.ChurchExpectation.throughReturn ?_ ?_ _ ?_
        (firstType := ((RePPL.Ch.Semantics.firstOrder? _).get (by decide +kernel)).down)
        (tailPure := rfl)
        (tailRange := $tailRange) (range := $range) (by decide +kernel) (by decide +kernel))))
    return true
  catch _ => return false

/-- An integrand's expectation under a sampler, from a bound on the integrand:
a registered `IntegrandBound`, or the integrand's range. It then leaves that
bound and the integrand's measurability as premises. An integrand with no range
of its own is bounded through the program's return where it can be. -/
def deriveExpectation (program integrand : Expr) : TacticM Bool := do
  let integrand := integrand.consumeMData
  unless (← registeredAt .integrandBound integrand) ||
      (← Continuous.readRange? integrand).isSome do
    return ← deriveThroughReturn program integrand
  let goal ← getMainGoal
  match ← Continuous.applyMatched goal ``Continuous.IntegrandBound.expectation with
  | .error miss => throwError miss.line
  | .ok goals => replaceMainGoal goals
  return true

/-- A bound read from a value's range, where no registered bound closed the
goal. A weight whose range tops out above zero takes the top as its
`ChurchBound`, and an integrand with a range takes the range's magnitude as its
`IntegrandBound`. The range is restated as a literal that kernel reduction
checks, and the value's measurability is left as a premise. A clamped
positive call with no range takes its registered ceiling
(`Continuous.Reading.ceilingBound`). -/
def deriveRangeBound (target : Expr) : TacticM Bool := do
  match target.getAppFn.constName with
  | ``Continuous.ChurchBound =>
      let some weight ← Ch.argumentNamed? ``Continuous.ChurchBound `weight target
        | return false
      let some range ← Continuous.readRange? weight
        | return ← Continuous.Reading.ceilingBound weight
      unless 0 < range.high do
        return ← Continuous.Reading.ceilingBound weight
      let .ok () ← Continuous.ruleMatches (← getMainGoal) ``Continuous.ChurchBound.ofRange
        | return false
      let range ← Term.exprToSyntax range.toExpr
      evalTactic (← `(tactic| refine RePPL.Ag.Continuous.ChurchBound.ofRange (by rfl) ?_
        (range := $range) (by decide +kernel) (by decide +kernel)))
      return true
  | ``Continuous.IntegrandBound =>
      let some integrand ← Ch.argumentNamed? ``Continuous.IntegrandBound `integrand
          target
        | return false
      let some range ← Continuous.readRange? integrand | return false
      let .ok () ← Continuous.ruleMatches (← getMainGoal) ``Continuous.IntegrandBound.ofRange
        | return false
      let range ← Term.exprToSyntax range.toExpr
      evalTactic (← `(tactic| refine RePPL.Ag.Continuous.IntegrandBound.ofRange (by rfl)
        (range := $range) (by decide +kernel)))
      return true
  | _ => return false

/-- The delivery of a memo program through a rewrite of its reads, which
allocates no table: `memReads?` when every key is held, else `memAdaptive` for a
chain of let-bound reads. The allocation is read from the program's syntax, and
the goal is restated at that reading, which the kernel checks by definition.
Each rewrite's premise is evaluation on the closed program. A program neither
rewrite takes is left open. The rules live in `RePPL.Ag.Memo.Deliver`, which
`derive` does not import, so that their module's registrations stay out of every
other request: a file without them leaves a memo program open. -/
def deriveMemoDelivery (program : Expr) : TacticM Bool := do
  let some allocation ← Continuous.memoAllocation? program | return false
  let saved ← saveState
  let goal ← getMainGoal
  let motive ← kabstract (← goal.getType) program
  if motive.hasLooseBVars then
    replaceMainGoal [← Continuous.setTarget goal (motive.instantiate1 allocation)]
  let env ← getEnv
  for (rule, decided) in memoDeliveryRules.filter (env.contains ·.1) do
    let attempt ← saveState
    try
      if decided == 1 then
        evalTactic (← `(tactic| exact $(mkIdent rule) rfl (by decide +kernel) _))
      else
        evalTactic (← `(tactic| exact $(mkIdent rule) rfl (by decide +kernel)
          (by decide +kernel) _))
      return true
    catch _ => attempt.restore
  saved.restore
  return false

/-- The delivery of a program that already denotes its own target. A
`normalize` source is refused here: normalization is the site a tool rewrites,
and taking the source itself would deliver a program no sampler can run. A
registered bound on its weight is the one tool that fires here unasked. A source
that allocates a memo table is refused the same way, since Choir lowers no
`mem`: it is delivered only through a rewrite of its reads. -/
def deriveDeliverable (target : Expr) : TacticM Bool := do
  let some program ← Continuous.interpretationSource? target | return false
  if ← Continuous.allocatesMemo program then
    return ← deriveMemoDelivery program
  if (← whnf program).isAppOf ``Ch.Phrase.normalize then
    return ← deriveBounded target program
  let goal ← getMainGoal
  match ← Continuous.applyMatched goal ``Continuous.Deliverable.self with
  | .error miss => throwError miss.line
  | .ok [] => replaceMainGoal []
  | .ok _ => throwError "derive: `Deliverable.self` leaves the interpretation open"
  return true

/-- A plan argument that the plan's conclusion does not state, read from one
it does. `read` gives the argument, or the shape the goal lacks. -/
structure PlanReader where
  binder : Name
  read : PlanInstance → MetaM (Except MessageData Expr)

/-- An importance plan's proposal: the first computation of the scored
program, which must be a bind. `Code.condition` unfolds to one. -/
def proposalReader : PlanReader where
  binder := `proposal
  read planned := do
    let scored ← whnf (← planned.argument `scored)
    if let some #[proposal, _] ← Continuous.explicitArguments? ``Ch.Phrase.bind scored then
      return .ok proposal
    let found := match scored.getAppFn.constName? with
      | some name => m!"`{name.getString!}`"
      | none => m!"{scored}"
    return .error m!"`{MessageData.ofConstName planned.plan}` needs the scored program \
      to be a bind of a proposal; found {found}"

/-- The directional plan's line dual for an encoding, which instance search
supplies. -/
def lineDualReader : PlanReader where
  binder := `lineDual
  read planned := do
    let type ← instantiateMVars (← inferType (← planned.argument `lineDual))
    match ← synthInstance? type with
    | some found => return .ok found
    | none => return .error m!"`{MessageData.ofConstName planned.plan}` needs a line dual \
        for the encoding, and instance search finds none of{indentExpr type}"

/-- The continuous plan for each request whose family subject and request
arguments determine every argument of the plan. -/
def requestPlans : Array (Name × Name) := #[
  (``Continuous.sampleRequest, ``Continuous.samplePlan),
  (``Continuous.densityRequest, ``Continuous.densityPlan),
  (``Continuous.integralRequest, ``Continuous.integralPlan),
  (``Continuous.realIntegralRequest, ``Continuous.realIntegralPlan)]

/-- The request a continuous plan is keyed by. A law answer asks its request
about the family view, so its plan is the one the pulled-back request names. -/
def planRequest (request : Expr) : MetaM Expr := do
  if request.isAppOf ``Request.pullback then
    if let some inner ← Ch.argumentNamed? ``Request.pullback `r request then
      return inner
  return request

/-- A qualified continuous plan, selected by the fixed request head and the
named form. A key may own several rows, tried in order: the first whose
conclusion matches the complete requested answer and whose readers succeed is
applied. `readers`
supply the arguments its conclusion does not state. A `manual` plan has
arguments no goal determines, so `derive` leaves its goal to a written
answer. -/
structure QualifiedPlan where
  request : Name
  form : Name
  plan : Name
  readers : Array PlanReader := #[]
  manual : Bool := false

def qualifiedPlans : Array QualifiedPlan := #[
  { request := ``Continuous.realIntegralRequest, form := ``Continuous.unbiased,
    plan := ``Continuous.monteCarloPlan },
  { request := ``Continuous.realIntegralRequest, form := ``Continuous.consistentInProbability,
    plan := ``Continuous.selfNormalizedImportancePlan, readers := #[proposalReader] },
  -- A failure bound does not determine the attempt or its retry count.
  { request := ``Continuous.sampleRequest, form := ``Continuous.attemptBounded,
    plan := ``Continuous.rejectionPlan, manual := true },
  { request := ``Continuous.sampleRequest, form := ``Continuous.weightedUpToConstant,
    plan := ``Continuous.importancePlan, readers := #[proposalReader] },
  -- An estimator over an encoded parameter matches only `adevPlanAt`. Under
  -- the identity encoding it also matches `adevPlan`, so the encoded row is
  -- first.
  { request := ``Continuous.directionalRequest, form := ``Continuous.estimatesJet,
    plan := ``Continuous.ADEV.adevPlanAt, readers := #[lineDualReader] },
  { request := ``Continuous.directionalRequest, form := ``Continuous.estimatesJet,
    plan := ``Continuous.ADEV.adevPlan }]

/-- The qualified plans a request selects by its fixed request and its form,
in order. -/
def qualifiedPlansFor (request : Expr) : MetaM (Array QualifiedPlan) := do
  let some anchor ← Ch.argumentNamed? ``qualify `anchor request | return #[]
  let some guarantee ← Ch.argumentNamed? ``qualify `guarantee request | return #[]
  let key := (anchor.getAppFn.constName, guarantee.getAppFn.constName)
  return qualifiedPlans.filter fun row => (row.request, row.form) == key

/-- Instantiate a qualified plan at a goal and run its readers. `.ok` is ready
to apply. `.error` names the shape the goal lacks, and leaves the goal as a
hole for that reason. `none` means the plan's conclusion does not match. -/
def readQualifiedPlan? (row : QualifiedPlan) (goal : Expr) :
    MetaM (Option (Except MessageData PlanInstance)) := do
  let some planned ← instantiatePlan? row.plan goal | return none
  for reader in row.readers do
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

/-- Offer the checked plans a qualified request names, in order. A goal whose
program lacks every plan's shape stays a hole, which `answerHoleExplanation`
reports. -/
def deriveQualifiedAnswer (target request : Expr) : TacticM Bool := do
  for row in ← qualifiedPlansFor request do
    if row.manual then
      continue
    let saved ← saveState
    let some (.ok planned) ← readQualifiedPlan? row target
      | saved.restore
        continue
    applyPlan planned
    return true
  return false

/-- Why a request's answer is open, for the report: the miss of the plan the
request names, when its conclusion does not match the goal, or for a qualified
request, each plan its form selects whose conclusion matches, and the shape
the program lacks. -/
def answerHoleExplanation (hole : MVarId) : TacticM (Option MessageData) :=
  hole.withContext do
    let target ← instantiateMVars (← hole.getType)
    let some request ← Ch.argumentNamed? ``Answer `r (← whnf target) | return none
    let request ← planRequest request
    if let some (_, plan) := requestPlans.find? (·.1 == request.getAppFn.constName) then
      return ← planMiss? plan target
    let mut reasons : Array MessageData := #[]
    for row in ← qualifiedPlansFor request do
      if row.manual then
        continue
      if let some (.error reason) ← withoutModifyingState (readQualifiedPlan? row target) then
        reasons := reasons.push reason
    if reasons.isEmpty then
      return none
    return some (MessageData.joinSep reasons.toList Format.line)

/-- Select the continuous plan a request names. Unification with the goal
fills the plan's arguments from the subject, the request, and the
source. -/
def deriveContinuousAnswer (target subject request : Expr) : TacticM Bool := do
  unless subject.isAppOf ``churchLawSubject do
    return false
  let request ← planRequest request
  if let some (_, plan) := requestPlans.find? (·.1 == request.getAppFn.constName) then
    let saved ← saveState
    let some planned ← instantiatePlan? plan target
      | saved.restore
        return false
    applyPlan planned
    return true
  deriveQualifiedAnswer target request

/-- Run `attempt`, and keep what it did only when it returns true. A failure
counts as false, and is undone as well. -/
def keepWhen {m : Type → Type} {σ ε : Type} [Monad m] [MonadBacktrack σ m] [MonadExcept ε m]
    (attempt : m Bool) : m Bool :=
  try commitWhen attempt catch _ => pure false

/-- Close a proposition by computation alone: `True`, a conjunction, either
side of a disjunction, a quantifier, an equation that holds by definition, or a
`Steady` reading that is the same at every pair of environments by definition.
Anything else fails, and the caller undoes what was assigned. -/
partial def closeComputed (goal : MVarId) : MetaM Bool := do
  if (← instantiateMVars (← goal.getType)).isAppOf ``Continuous.ADEV.Steady then
    let [constant] ← goal.apply
        (← mkConstWithFreshMVarLevels ``Continuous.ADEV.Steady.of_constant)
      | return false
    return ← closeComputed constant
  let target ← whnf (← goal.getType)
  let goal ← Continuous.setTarget goal target
  if target.isConstOf ``True then
    goal.assign (mkConst ``True.intro)
    return true
  if target.isAppOfArity ``And 2 then
    let conjuncts ← goal.apply (mkConst ``And.intro)
    return ← conjuncts.allM closeComputed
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
      return false
  return false

/-- A fold premise that must hold along every related curve, closed only when
it holds by computation: admissibility of a polynomial unfolds to `True`, a
comparison of literals is steady, and a variance closed in its argument is
fixed by `rfl`. The test is all or
nothing, so a premise that does not compute is left whole. -/
def closeAlong (goal : MVarId) : TacticM Bool :=
  keepWhen (closeComputed goal)

/-- The evidence a hypothesis carries: itself, and each side of a conjunction
it states, to two levels. -/
partial def conjuncts (evidence : Expr) (depth : Nat := 2) : MetaM (Array Expr) := do
  let mut found := #[evidence]
  if depth == 0 then
    return found
  let type ← whnf (← inferType evidence)
  if type.isAppOfArity ``And 2 then
    found := found ++ (← conjuncts (← mkAppM ``And.left #[evidence]) (depth - 1))
    found := found ++ (← conjuncts (← mkAppM ``And.right #[evidence]) (depth - 1))
  return found

/-- Close a rewrite's domain condition `∀ input, S input → D input`, where `S`
is the site's loss's domain and `D` the rewrite's: `D` holds everywhere, or it
is `S`, or one side of a conjunction `S` states. Anything else stays open, and
the caller leaves it as the hole that names both domains. -/
def closeWithin (goal : MVarId) : MetaM Bool := keepWhen do
  let (#[_, inside], goal) ← goal.introNP 2 | return false
  goal.withContext do
    let target ← goal.getType
    if (← whnf target).isConstOf ``True then
      goal.assign (mkConst ``True.intro)
      return true
    for candidate in ← conjuncts (.fvar inside) do
      if ← isDefEq (← inferType candidate) target then
        goal.assign candidate
        return true
    return false

/-- Close `∀ parameter, D (encode parameter)`: every point a request encodes
lies in a rewrite's domain. A global rewrite's domain is `True`, and a request
over a subtype carries its points' membership, which closes by `exact` or a
projection of a conjunction. -/
def closeCovers (goal : MVarId) : MetaM Bool := keepWhen do
  let (#[parameter], goal) ← goal.introNP 1 | return false
  goal.withContext do
    let target ← goal.getType
    if (← whnf target).isConstOf ``True then
      goal.assign (mkConst ``True.intro)
      return true
    unless (← whnf (← inferType (.fvar parameter))).isAppOf ``Subtype do
      return false
    for candidate in ← conjuncts (← mkAppM ``Subtype.property #[.fvar parameter]) do
      if ← isDefEq (← inferType candidate) target then
        goal.assign candidate
        return true
    return false

/-- Whether `apply` made this goal for the binder `name`. `apply` prefixes a new
goal's tag with the tag of the goal it was applied to, so the binder's name is
the tag's last component. -/
def taggedAs (goal : MVarId) (name : String) : MetaM Bool := do
  let .str _ last ← goal.getTag | return false
  return last == name

/-- What one registered rewrite does at a request's delivery. -/
inductive CoverFill where
  /-- The rewrite carries the delivery and leaves these goals. -/
  | filled (goals : List MVarId)
  /-- The rewrite applies, but its domain misses a point the request encodes.
  The condition `∀ parameter, D (encode parameter)` stays open. -/
  | uncovered (condition : Expr)

/-- The goals a rewrite that carries the delivery leaves. -/
def CoverFill.goals? : CoverFill → TacticM (Option (List MVarId))
  | .filled goals => pure (some goals)
  | .uncovered _ => pure none

/-- Carry a request's delivery through one registered rewrite `⟦i⟧ = ⟦j⟧`
from its source's program, to a delivery at the right side. A global rewrite
holds on every input, and a kernel equation is read at every environment
first. The rewrite's domain must hold every point the request encodes. `rule`
carries the goal across the rewrite, and states the equation as `same` and the
points' membership as `within`: `DeliverableAt.ofRewrite` for a delivery,
`derivativeOfRewrite` for a density certificate. The carrier, the readings and
the rewrite each apply only when their conclusion matches by syntax
(`Continuous.applyMatched`). -/
def coverRewrite (goal : MVarId) (declaration : Name)
    (rule : Name := ``Continuous.DeliverableAt.ofRewrite) : TacticM (Option CoverFill) := do
  let .ok goals ← try Continuous.applyMatched goal rule
    catch _ => return none
    | return none
  let some same ← goals.findM? (taggedAs · "same") | return none
  let some within ← goals.findM? (taggedAs · "within") | return none
  let rewrite ← mkConstWithFreshMVarLevels declaration
  let form ← Continuous.rewriteForm? (← inferType rewrite)
  let mut equation := same
  try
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
    unless ← closeCovers within do
      return some (.uncovered (← instantiateMVars (← within.getType)))
    return some (.filled (← (goals ++ premises).filterM fun goal => return !(← goal.isAssigned)))
  catch _ => return none

/-- Move a goal about one interpretation's kernel to another interpretation of
the same program, left open for a rule to fix. A registered rewrite states its
left side at one interpretation, and reflection builds another, so uniqueness
of the graph moves the goal between them. `kernel` is the goal's kernel
argument, and `transport` carries the goal across an equation of kernels while
keeping its data. -/
def throughUnique? (goal : MVarId) (kernel : Expr) (transport : Name) :
    MetaM (Option MVarId) := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let kernel ← instantiateMVars kernel
  let some original := kernel.find? (·.isAppOfArity ``Ch.Semantics.Interpretation.kernel 7)
    | return none
  let other ← mkFreshExprMVar (← inferType original.appArg!)
  let same ← mkAppM ``Ch.Semantics.Interpretation.unique #[other, original.appArg!]
  let motive := Expr.lam `kernel (← inferType original) (← Abstraction.abstract kernel original) .default
  let sameKernel ← mkCongrArg motive same
  let some (_, moved, _) := (← inferType sameKernel).eq? | return none
  let placed ← Abstraction.abstract type kernel
  unless placed.hasLooseBVars do
    return none
  let delivery ← mkFreshExprSyntheticOpaqueMVar (placed.instantiate1 moved.headBeta)
    (← goal.getTag)
  goal.assign (← mkAppM transport #[delivery, sameKernel])
  return some delivery.mvarId!

/-- Whether to try a registered rewrite at the goal's own interpretation before
the rewrite's, which `throughUnique?` reaches. A rewrite stated at one fixed
interpretation whose head is not the goal's meets the goal directly only by
unfolding both interpretations, and uniqueness reaches it by assigning a
variable. A rewrite whose interpretation reads its own arguments needs the
goal's interpretation to fix them, so it is tried directly first. -/
def directFirst (kernel : Expr) (declaration : Name) : MetaM Bool := withoutModifyingState do
  let interpretationOf := fun (e : Expr) =>
    (e.find? (·.isAppOfArity ``Ch.Semantics.Interpretation.kernel 7)).map (·.appArg!)
  let some goal := interpretationOf (← instantiateMVars kernel) | return true
  let (_, _, stated) ←
    forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels declaration))
  let some fixed := interpretationOf (← instantiateMVars stated) | return true
  if fixed.hasExprMVar then
    return true
  return goal.consumeMData.getAppFn.constName? == fixed.consumeMData.getAppFn.constName?

/-- Carry a goal through one registered rewrite on both routes that reach it:
at the goal's own interpretation, and at the rewrite's through
`throughUnique?`, in `directFirst`'s order. `accept` reads what `coverRewrite`
came to on a route, and the first route it accepts is kept. A route it refuses
is undone. `kernel` is the goal's kernel argument, `rule` carries the goal
across the rewrite, and `transport` moves it between interpretations. -/
def coverEither {α : Type} (goal : MVarId) (kernel : Expr) (declaration rule transport : Name)
    (accept : CoverFill → TacticM (Option α)) : TacticM (Option α) := do
  let direct : TacticM (Option α) := do
    let some fill ← coverRewrite goal declaration rule | return none
    accept fill
  let unique : TacticM (Option α) := do
    let some moved ← throughUnique? goal kernel transport | return none
    let some fill ← coverRewrite moved declaration rule | return none
    accept fill
  let saved ← saveState
  let routes := if ← directFirst kernel declaration then [direct, unique] else [unique, direct]
  for route in routes do
    if let some value ← route then
      return some value
    saved.restore
  return none

/-- The registered rewrites at a delivery's source whose domain misses a point
the request encodes, each with the condition it leaves open. A rewrite stated
at another interpretation of the source is reached through uniqueness, as the
delivery step reaches it. -/
def uncoveredDeliveries (goal : MVarId) : TacticM (Array (Name × Expr)) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some kernel ← Ch.argumentNamed? ``Continuous.DeliverableAt `target target
    | return #[]
  let some program ← Continuous.interpretationSource? kernel | return #[]
  let some head ← Continuous.termHead? program | return #[]
  let mut uncovered := #[]
  for entry in Continuous.summariesFor (← getEnv) .rewrite head do
    let found ← withoutModifyingState <|
      coverEither goal kernel entry.declName ``Continuous.DeliverableAt.ofRewrite
        ``Continuous.DeliverableAt.transport fun
          | .uncovered condition => some <$> instantiateMVars condition
          | .filled _ => pure none
    if let some condition := found then
      uncovered := uncovered.push (entry.declName, condition)
  return uncovered

/-- Why a request's delivery is open, for the report: the refusal as for any
delivery, and beside it each registered rewrite whose domain misses a point the
request encodes, with the condition it leaves. -/
def deliveryHoleExplanation (hole : MVarId) : TacticM (Option MessageData) :=
  hole.withContext do
    let uncovered ← uncoveredDeliveries hole
    if uncovered.isEmpty then
      return none
    let mut lines := m!""
    for (rewrite, condition) in uncovered do
      lines := m!"{lines}\nthe rewrite `{MessageData.ofConstName rewrite}` does not hold at \
        every point the request encodes; it leaves{indentExpr condition}"
    return some m!"{← holeExplanation hole}{lines}"

/-- The delivery of a sampling request at the points it encodes. A delivery
everywhere serves it and is taken first, as `deriveDeliverable` finds one.
Where none is found, a registered rewrite at the source's head carries the
delivery to its right side when the rewrite's domain holds every encoded point.
The order stands in for a cost order `derive` lacks: a head with a registered
bound and a covering rewrite keeps its rejection loop. Each rewrite is tried on
the two routes `coverEither` orders. Under `only` no registered rewrite is
read, as at a fold site. -/
def deriveDeliverableAt (target : Expr) (automatic : Bool) : TacticM Bool := do
  let some program ← Continuous.interpretationSource? target | return false
  let goal ← getMainGoal
  let saved ← saveState
  try
    let .ok [global] ← Continuous.applyMatched goal ``Continuous.Deliverable.restrict
      | saved.restore
    replaceMainGoal [global]
    if ← deriveDeliverable target then
      return true
  catch _ => pure ()
  saved.restore
  unless automatic do
    return false
  let some head ← Continuous.termHead? program | return false
  for entry in Continuous.summariesFor (← getEnv) .rewrite head do
    if let some goals ← coverEither goal target entry.declName
        ``Continuous.DeliverableAt.ofRewrite ``Continuous.DeliverableAt.transport
        CoverFill.goals? then
      replaceMainGoal goals
      return true
  return false

/-- The laws that carry a neighborhood of one coordinate to the pair, each with
the projection it reads the coordinate through. -/
def coordinateRules : Array (Name × Name) := #[
  (``Continuous.DirectionalNeighborhood.left, ``Prod.fst),
  (``Continuous.DirectionalNeighborhood.right, ``Prod.snd)]

/-- A coordinate law's arguments by binder name, and its conclusion. -/
def coordinateTelescope (rule : Name) : MetaM (Expr × Array (Name × Expr) × Expr) := do
  let law ← mkConstWithFreshMVarLevels rule
  let type ← inferType law
  let names ← forallTelescope type fun binders _ => binders.mapM (·.fvarId!.getUserName)
  let (arguments, _, conclusion) ← forallMetaTelescope type
  return (law, names.zip arguments, conclusion)

/-- A coordinate law that concludes a neighborhood must bind `valid`, the
coordinate's condition, and `neighborhood`, its premise. A law without either
is out of step with `derive`, which is an error naming the law and the binder,
not a neighborhood that fails to fit. -/
def checkCoordinateRule (rule : Name) : MetaM Unit := withoutModifyingState do
  let (_, named, conclusion) ← coordinateTelescope rule
  unless conclusion.isAppOf ``Continuous.DirectionalNeighborhood do
    return
  for binder in [`valid, `neighborhood] do
    unless named.any (·.1 == binder) do
      throwError "derive: the neighborhood law `{MessageData.ofConstName rule}` concludes \
        a neighborhood but has no argument named `{binder}`"

/-- Apply `left` or `right`, named by `rule`, to a neighborhood goal whose valid
set is `fun p => body`, reading its coordinate `projection p`. The condition
`left` or `right` asks for is `body` with every occurrence of `projection p`
abstracted, which unification alone cannot find when `body` reads the
coordinate through a further projection, as `p.2.1` does. A `body` that reads
`p` other than through `projection` is refused. -/
def throughCoordinate (goal : MVarId) (rule projection : Name) : MetaM (Option MVarId) := do
  let target ← instantiateMVars (← goal.getType)
  let some valid ← Ch.argumentNamed? ``Continuous.DirectionalNeighborhood `valid target
    | return none
  let .forallE name domain _ _ ← whnf (← inferType valid) | return none
  let condition? ← withLocalDeclD name domain fun parameter => do
    let component ← mkAppM projection #[parameter]
    let body ← Abstraction.abstract (mkApp valid parameter).headBeta component
    if body.containsFVar parameter.fvarId! then
      return none
    return some (Expr.lam `coordinate (← inferType component) body .default)
  let some condition := condition? | return none
  let (law, named, conclusion) ← coordinateTelescope rule
  let some (_, coordinate) := named.find? (·.1 == `valid) | return none
  let some (_, neighborhood) := named.find? (·.1 == `neighborhood) | return none
  coordinate.mvarId!.assign condition
  unless ← isDefEq conclusion target do
    return none
  unless ← isDefEq (← inferType coordinate) (← inferType condition) do
    return none
  goal.assign (mkAppN law (named.map (·.2)))
  return some neighborhood.mvarId!

/-- A line neighborhood of a valid point, read from the shape of the valid set:
a positive real, a conjunction of two such sets, or a condition on one
coordinate of a pair, read through any depth of projections. `evidence` proves
the point valid. -/
partial def closeNeighborhood (goal : MVarId) (evidence : Expr) (depth : Nat := 4) :
    MetaM Bool := do
  if depth == 0 then
    return false
  let positive ← keepWhen do
    let positive ← mkAppM ``Continuous.DirectionalNeighborhood.positive #[evidence]
    if ← isDefEq (← goal.getType) (← inferType positive) then
      goal.assign positive
      return true
    return false
  if positive then
    return true
  let split ← keepWhen do
    match ← goal.apply (← mkConstWithFreshMVarLevels ``Continuous.DirectionalNeighborhood.and) with
    | [first, second] =>
        pure ((← closeNeighborhood first (← mkAppM ``And.left #[evidence]) (depth - 1)) &&
          (← closeNeighborhood second (← mkAppM ``And.right #[evidence]) (depth - 1)))
    | _ => pure false
  if split then
    return true
  for (rule, projection) in coordinateRules do
    let closed ← keepWhen do
      let some inner ← throughCoordinate goal rule projection | pure false
      closeNeighborhood inner evidence (depth - 1)
    if closed then
      return true
  return false

/-- Close the directional plan's neighborhood premise: every point is valid, or
each valid point has a neighborhood by the shape of the valid set. -/
def closeNeighborhoods (goal : MVarId) : MetaM Bool := do
  for (rule, _) in coordinateRules do
    checkCoordinateRule rule
  let everywhere ← keepWhen do
    let [trivially] ← goal.apply
        (← mkConstWithFreshMVarLevels ``Continuous.ADEV.neighborhood_of_forall)
      | return false
    let (_, trivially) ← trivially.intro1
    if (← whnf (← trivially.getType)).isConstOf ``True then
      trivially.assign (mkConst ``True.intro)
      return true
    return false
  if everywhere then
    return true
  keepWhen do
    let (point, inner) ← goal.intro1
    inner.withContext do
      closeNeighborhood inner (← mkAppM ``Subtype.property #[.fvar point])

/-- A `recur` body read as calls of a guarded loop, `(… (loopBody a).subst
σ₁.lift …).subst σₙ.lift`: the attempt, the substitutions composed innermost
first as `loopPlanAt?` composes them, and the equation to the loop body. -/
partial def loopBodyCall? (body : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let (``Ch.Phrase.subst, #[_, _, inner, _, substitution]) := body.consumeMData.getAppFnArgs
    | return none
  let lifted := substitution.consumeMData.eta
  unless lifted.isAppOfArity ``Ch.Substitution.lift 4 do
    return none
  let next := lifted.appArg!.consumeMData.eta
  if let (``Ch.Code.loopBody, #[_, _, attempt]) := inner.consumeMData.getAppFnArgs then
    return some (attempt, next, ← mkAppM ``Ch.Code.subst_loopBody #[attempt, next])
  let some (attempt, composed, same) ← loopBodyCall? inner | return none
  return some (attempt, ← mkAppM ``Ch.Substitution.comp #[composed, next],
    ← mkAppM ``Ch.Code.loopBody_subst_step #[same, next])

/-- The shape of a probabilistic `recur` body: read from a guarded loop's body
as written, or from calls of one through `subst_loopBody`, and otherwise by
computation. -/
def loopShapeOf (body : Expr) : MetaM Expr := do
  if let (``Ch.Code.loopBody, #[_, _, attempt]) := body.consumeMData.getAppFnArgs then
    return ← mkAppM ``Ch.Semantics.LoopShape.loop #[attempt, ← mkEqRefl body]
  if let some (attempt, composed, same) ← loopBodyCall? body then
    return ← mkAppM ``Ch.Semantics.LoopShape.loop
      #[← mkAppM ``Ch.Phrase.subst #[attempt, composed], same]
  mkAppM ``Ch.Semantics.LoopShape.compute #[body]

/-- The body and the reading family of a probabilistic `recur`'s premise,
exposed as `(shape : LoopShape body) ×' (recurArm … shape).Premise`. -/
def recurShapeSite? (target : Expr) : Option (Expr × Expr × Expr) :=
  match target.consumeMData.getAppFnArgs with
  | (``PSigma, #[shapeType, family]) =>
      if shapeType.isAppOf ``Ch.Semantics.LoopShape then
        some (shapeType, shapeType.appArg!, family)
      else
        none
  | _ => none

/-- Fill a probabilistic `recur`'s premise with its body's shape, and leave
what the shape's reading asks. The term names no rule, so the trace records
nothing for it. -/
def fillRecurShape (goal : MVarId) (shapeType family shape : Expr) : MetaM MVarId :=
  goal.withContext do
    let rest ← mkFreshExprSyntheticOpaqueMVar (family.beta #[shape]) (← goal.getTag)
    goal.assign (← mkAppOptM ``PSigma.mk #[shapeType, family, shape, rest])
    return rest.mvarId!

/-- Reflect a goal through its checked builder, applied by unification with
the goal. `subject` names the builder's argument whose whole goal, `whole`
with that subject as its argument `wholeSubject`, the plan must not leave open,
or the step would repeat. Under `only` reflection is refused, naming what to
`supply`. -/
def reflectStep (goal : Expr) (build subject whole wholeSubject : Name) (supply : String)
    (automatic : Bool) : TacticM Bool := do
  let saved ← saveState
  let some planned ← instantiatePlan? build goal
    | saved.restore
      return false
  if !automatic then
    saved.restore
    throwError "derive: continuous reflection is disabled by only; supply {supply}"
  let subject ← planned.argument subject
  if ← leavesWhole (← instantiateMVars planned.applied) whole wholeSubject subject then
    saved.restore
    return false
  applyPlan planned
  -- A probabilistic `recur` that is not a named loop's call gets its shape in
  -- this same step, so its reading costs no step of its own.
  let goals ← (← getGoals).mapM fun goal => do
    let some (shapeType, body, family) := recurShapeSite? (← instantiateMVars (← goal.getType))
      | pure [goal]
    if (← loopBodyCall? body).isSome then
      return [goal]
    let shape ← goal.withContext (loopShapeOf body)
    exposeRequestGoals [← fillRecurShape goal shapeType family shape]
  setGoals goals.flatten
  return true

/-- Close a recursion's termination premise from a registered `@[church]`
termination fact. The premise names its attempt or body by the syntax
reflection computed, not by the name the source gave it, so every registered
fact of the premise's form is tried, and unification of the programs decides
whether it applies. A loop's acceptance moves to the reflected interpretation
through `Interpretation.unique`, so no two meanings are ever unified. -/
def closeTermination (target : Expr) : TacticM Bool := do
  let loop := target.isAppOf ``Ch.Semantics.Meaning.LoopReady
  let transport := mkIdent ``Ch.Semantics.Interpretation.loop_ready_of_accepts
  let substituted := mkIdent ``Ch.Semantics.Interpretation.loop_ready_of_accepts_subst
  for entry in (Continuous.summaries (← getEnv)).filter (·.kind == .termination) do
    let statement ← inferType (← mkConstWithFreshMVarLevels entry.declName)
    let (accepts, lawSide) ← forallTelescope statement fun _ conclusion =>
      pure (conclusion.isAppOf ``Ch.Semantics.Interpretation.LoopAccepts,
        conclusion.isAppOf ``Ch.HigherOrder.FirstOrderInterpretation.LoopAccepts)
    unless accepts == loop && !lawSide do
      continue
    let fact := mkIdent entry.declName
    let closed ← keepWhen do
      if loop then
        evalTactic (← `(tactic| exact $transport _ _ $fact _))
      else
        evalTactic (← `(tactic| exact $fact))
      return (← getGoals).isEmpty
    if closed then
      return true
    -- At a named loop's call site the attempt is substituted, and the
    -- substitution's measurability is left for reflection.
    if loop then
      let moved ← keepWhen do
        evalTactic (← `(tactic| refine $substituted _ _ $fact _ ?_ _))
        replaceMainGoal (← exposeRequestGoals (← getGoals))
        return true
      if moved then
        return true
  return false

/-- Close `Interpretable p` at a guarded loop `p`, `Code.loop a` as written or
a registered named program whose body is one (`definitionBody?`), from a
registered law-side acceptance of `a`, through `Interpretable.loop`. The
attempt's first-order interpretation goes back to the step loop. With no
acceptance registered for `a` this answers nothing, and the fold leaves the
loop's position and readiness. -/
def closeLoopLaw (program : Expr) : TacticM Bool := do
  let program := (← instantiateMVars program).consumeMData
  let loop ← if program.isAppOf ``Ch.Code.loop then pure (some program)
    else Continuous.definitionBody? program
  let some loop := loop | return false
  let (``Ch.Code.loop, #[_, _, attempt]) := loop.consumeMData.getAppFnArgs | return false
  let some head ← Continuous.termHead? attempt | return false
  for entry in Continuous.summariesFor (← getEnv) .termination head do
    let statement ← inferType (← mkConstWithFreshMVarLevels entry.declName)
    let lawSide ← forallTelescope statement fun _ conclusion =>
      pure (conclusion.isAppOf ``Ch.HigherOrder.FirstOrderInterpretation.LoopAccepts)
    unless lawSide do
      continue
    let fact := mkIdent entry.declName
    let closed ← keepWhen do
      evalTactic (← `(tactic| refine Ch.HigherOrder.Interpretable.loop ?attempt ($fact ?attempt)))
      return true
    if closed then
      return true
  return false

initialize registerTraceClass `RePPL.derive.loopReady
initialize registerTraceClass `RePPL.derive.loopReady.heartbeats

/-- A probability recursion's readiness as the law-side fold leaves it, `∀ point,
(Recur.least ((Recur.bodyReading body).get reading) holds point).val.IsProbability`,
the reading unfolded or not: its body, reading and holder. -/
def Continuous.readySite? (target : Expr) : Option (Expr × Expr × Expr) := do
  let .forallE _ _ statement _ := target.consumeMData | none
  guard (statement.isAppOf ``Problib.Measure.Measure.IsProbability)
  let least ← statement.find? (·.isAppOfArity ``Ch.HigherOrder.Recur.least 5)
  let (denotation, reading) ← match (least.getArg! 3).getAppFnArgs with
    | (``Ch.HigherOrder.Denotation.get, #[_, denotation, reading]) => some (denotation, reading)
    | _ => match least.getArg! 3 with
      | .app (.proj ``Ch.HigherOrder.Denotation 1 denotation) reading => some (denotation, reading)
      | _ => none
  let body ← match denotation.getAppFnArgs with
    | (``Ch.HigherOrder.Recur.bodyReading, arguments) => arguments.back?
    | (``Ch.HigherOrder.Recur.child, arguments) => arguments[arguments.size - 3]?
    | _ => none
  return (body, reading, least.getArg! 4)

/-- The length of a context spelled as a list, up to `fuel` entries. -/
def Continuous.contextLength? (context : Expr) : Nat → MetaM (Option Nat)
  | 0 => return none
  | fuel + 1 => do
    match (← whnf context).getAppFnArgs with
    | (``List.nil, _) => return some 0
    | (``List.cons, #[_, _, rest]) => return (← contextLength? rest fuel).map (· + 1)
    | _ => return none

/-- Split a variable over a context of at most `fuel - 1` entries, one goal
per position. -/
def Continuous.splitVar (goal : MVarId) (boundVar : FVarId) : Nat → MetaM (Array MVarId)
  | 0 => throwError "a variable past the context's length"
  | fuel + 1 => do
    let subgoals ← goal.cases boundVar
    subgoals.foldlM (init := #[]) fun goals subgoal => do
      unless subgoal.ctorName == some ``Ch.Var.tail do
        return goals.push subgoal.mvarId
      let some (.fvar inner) := subgoal.fields.back? | throwError "no inner variable"
      return goals ++ (← splitVar subgoal.mvarId inner fuel)

/-- A substitution's images one variable at a time: the variable is split over
the source context, which must be spelled as a list, and each image is left as
its own `Interpretable` goal. Anything else answers nothing, in a state left as
it was. -/
def Continuous.imageGoals (images : MVarId) : MetaM (Option (Array MVarId)) := do
  let saved ← saveState
  try
    let some source := (← images.getType).getAppArgs[0]? | return none
    let some length ← Continuous.contextLength? source 64 | return none
    let goal ← images.replaceTargetDefEq (← deltaExpand (← images.getType)
      (· == ``Ch.HigherOrder.SubstitutionInterpretable))
    let (#[_, boundVar], goal) ← goal.introN 2 | return none
    return some (← Continuous.splitVar goal boundVar (length + 1))
  catch _ =>
    saved.restore
    return none

/-! ### Registered facts at a call

A library block registers its domain once, as a law-side `Interpretable` fact.
At a call `f.subst σ`, its head read through `chCall` mdata, or at `f` as
written, the fact answers the domain by `Interpretable.subst` at the call's own
`σ`, so the block's code is not reflected again at every client. A renamed or
weakened call is answered the same way through `Interpretable.rename`. A fact's
conclusion is read before the abbreviation reduces; an old interpretation, a
kernel or a first-order interpretation is never a candidate, so none is bridged
implicitly. The fact's program is matched as written, so a misfit under the
same head fails without unfolding both programs. Each fact runs in its own
saved state, and the first that applies closes the goal; its open premises and
the substitution's images go back to the step loop.

Where the block is called inside a larger program, the goal is opened down to
the call, one node or one named program at a time, when a part names such a
function, as written or behind the named programs it names, each read as it
would be opened. That is an occurrence test, not an applicability test:
every fact at the head may misfit the call, and the parts then go on to
reflection. A node restates its domain at each child as written; `mem` keeps
its `MemoResult` obligation, and `normalize` and `recur` are not opened, since
their domains depend on their body's own. A named program restates its domain
at its body, which keeps the call's substitution, so `Phrase.subst` is never
computed into the body. A readable program opens by its own reading
(`definitionBody?`), which the following class does not cover. Any other is
opened only if it is a safe definition, neither irreducible nor recursive
(`isRecursiveDefinition`), and then at its logical body, never at an
`implemented_by` replacement. One of the syntax's own operations opens only as
a derived one, such as `Code.condition`, whose body is a node the split
restates. Each opening takes a step of the run. The occurrence test follows
only the heads it would open, none of them recursive, and a run reads each
declaration once. Anything else is reflected as before.

A named program with no registered fact gets one of its own. The call is a
constant `f`, a closed named program whose body reaches a registered fact, under
renamings and weakenings and at most one substitution beneath them. The bare
constant, as the request's own program is, is opened as above. The step loop
proves `Interpretable f` in a nested run, keeps the proof as an auxiliary
theorem of the request, and cites it as it cites a registered fact
(`calleeSite?`, and `citeCallee` in `RePPL/Ag/Derive.lean`). A callee is proved
once in the environment that keeps its fact: later calls of `f` cite the same
theorem, so the work follows the callees' written texts and not the call paths.
A request leaves its facts to the requests after it where the file elaborates
in order. Under the default a `theorem`'s body elaborates apart: it reads the
facts the file held when it began and leaves none of its own. While `f`'s run is
under way a call of `f` is opened as above.

One bound covers a request, nested runs included: every goal of a nested run
takes a step of the request's `deriveStepBound`, and starting one takes one
more. A nested run that leaves a hole, or whose fact does not apply at the
call, is undone whole, and the call is reflected as before; its steps stay
spent, and the request does not try that callee again. A fact lasts as long as
the environment that holds it: one added on a branch that is later undone is
gone, and its callee may be tried again within the bound. A chain that reaches
no registered fact is not answered this way. -/

/-- Whether a registered declaration states a law-side `Interpretable p`. -/
def lawInterpretableFact (declName : Name) : MetaM Bool := do
  let statement ← inferType (← mkConstWithFreshMVarLevels declName)
  forallTelescope statement fun _ conclusion => do
    let some semantic ← Continuous.semanticHead? conclusion | return false
    return semantic.head == ``Ch.HigherOrder.Interpretable && semantic.side == .law &&
      !semantic.kernel

/-- A substitution's images as goals, one variable at a time where it can. -/
def substitutionImages (images : Expr) : MetaM (Array MVarId) := do
  if ← images.mvarId!.isAssigned then
    return #[]
  return (← Continuous.imageGoals images.mvarId!).getD #[images.mvarId!]

/-- A substitution's images, read over the constructs a call's substitution is
built from (`Surface.callSubstitution`). One out of the empty context has none;
`lift`, `comp` and `single` leave their factors' images, and a single image's
`Interpretable`, to the step loop. The substitution is read as written, or
after one opening at instances transparency where a name wraps it, and never
by `whnf` at default transparency. Any other answers nothing. -/
def closeSubstitutionImages (target : Expr) : TacticM Bool := do
  let target := target.consumeMData
  unless target.isAppOfArity ``Ch.HigherOrder.SubstitutionInterpretable 3 do
    return false
  let #[source, image, substitution] := target.getAppArgs | return false
  let rule (substitution : Expr) : Option Name :=
    match substitution.consumeMData.eta.getAppFn.constName? with
    | some ``Ch.Substitution.lift => some ``Ch.HigherOrder.SubstitutionInterpretable.lift
    | some ``Ch.Substitution.comp => some ``Ch.HigherOrder.SubstitutionInterpretable.comp
    | some ``Ch.Substitution.single => some ``Ch.HigherOrder.SubstitutionInterpretable.single
    | _ => none
  let (lemma, substitution) ← if (← withReducible (whnf source)).isAppOf ``List.nil then
      pure (``Ch.HigherOrder.SubstitutionInterpretable.closed, substitution)
    else if let some lemma := rule substitution then
      pure (lemma, substitution)
    else
      let some opened ← withTransparency .instances (unfoldDefinition? substitution.eta)
        | return false
      let some lemma := rule opened | return false
      pure (lemma, opened)
  keepWhen do
    let goal ← (← getMainGoal).replaceTargetDefEq
      (mkAppN target.getAppFn #[source, image, substitution])
    replaceMainGoal (← withTransparency .instances
      (goal.apply (← mkConstWithFreshMVarLevels lemma)))
    return true

/-- The function a call names: the program beneath its renamings and its
substitution. -/
partial def calledFunction (program : Expr) : Expr :=
  match program.consumeMData.getAppFnArgs with
  | (``Ch.Phrase.rename, #[_, _, inner, _, _]) | (``Ch.Phrase.weaken, #[_, _, _, inner]) =>
    calledFunction inner
  | (``Ch.Phrase.subst, #[_, _, function, _, _]) => function.consumeMData
  | _ => program.consumeMData

/-- `Interpretable program` from `fact`, a proof of `Interpretable stated`,
where `program` is `stated`, its substitution, or a renaming of either, with
the substitution's images, which the step loop derives. -/
partial def interpretableAt? (fact stated program : Expr) :
    MetaM (Option (Expr × Option Expr)) := do
  let whole := withTransparency .instances (isDefEq stated program)
  if program.consumeMData.isAppOfArity ``Ch.Phrase.weaken 4 then
    if let some renamed ← unfoldDefinition? program.consumeMData then
      return ← interpretableAt? fact stated renamed
  match program.consumeMData.getAppFnArgs with
  | (``Ch.Phrase.subst, #[_, _, function, _, substitution]) =>
    unless ← withTransparency .instances (isDefEq stated function) do
      return none
    let images ← mkFreshExprMVar
      (← mkAppM ``Ch.HigherOrder.SubstitutionInterpretable #[substitution])
    return some (← mkAppM ``Ch.HigherOrder.Interpretable.subst #[fact, substitution, images],
      some images)
  | (``Ch.Phrase.rename, #[_, _, inner, _, contextMap]) =>
    if ← whole then
      return some (fact, none)
    let some (proof, images) ← interpretableAt? fact stated inner | return none
    return some (← mkAppM ``Ch.HigherOrder.Interpretable.rename #[proof, contextMap], images)
  | _ => return if ← whole then some (fact, none) else none

/-- Close `Interpretable p` at a call from a fact of its callee: a registered
one, or one of `facts` when the caller names them. -/
def closeRegisteredInterpretable (program : Expr) (facts : Option (Array Name) := none) :
    TacticM Bool := do
  let program := (← instantiateMVars program).consumeMData
  let some head ← Continuous.termHead? (calledFunction program) | return false
  let goal ← getMainGoal
  for declName in facts.getD
      ((Continuous.summariesFor (← getEnv) .interpretation head).map (·.declName)) do
    unless ← lawInterpretableFact declName do
      continue
    let closed ← keepWhen do
      let fact ← mkConstWithFreshMVarLevels declName
      let (premises, _, conclusion) ← forallMetaTelescope (← inferType fact)
      let registered := mkAppN fact premises
      let some stated ← Continuous.semanticHead? conclusion | return false
      let some (proof, images) ← interpretableAt? registered stated.program program
        | return false
      unless ← isDefEq (← inferType proof) (← goal.getType) do
        return false
      goal.assign proof
      let opened ← premises.filterMapM fun premise => do
        let .mvar hole ← instantiateMVars premise | return none
        return if ← hole.isAssigned then none else some hole
      let imaged ← match images with
        | some images => substitutionImages images
        | none => pure #[]
      replaceMainGoal (← exposeRequestGoals ((opened ++ imaged).foldl (fun goals goal =>
        if goals.contains goal then goals else goals.push goal) #[]).toList)
      return true
    if closed then
      return true
  return false

/-- A named program's body at its arguments, when it may be opened. One of the
syntax's own operations opens only as a derived one, whose body is a node the
split restates: neither `normalize` nor `recur`. -/
def namedBody? (program : Expr) : MetaM (Option Expr) := do
  if let some body ← Continuous.definitionBody? program then
    return some body
  let .const head levels := program.getAppFn | return none
  let .defnInfo info ← getConstInfo head | return none
  if info.safety != .safe || (← getReducibilityStatus head) == .irreducible ||
      (← isRecursiveDefinition head) then
    return none
  let body := (info.value.instantiateLevelParams info.levelParams levels).beta program.getAppArgs
  if (`RePPL.Ch.Phrase).isPrefixOf head || (`RePPL.Ch.Code).isPrefixOf head then
    let .const node _ := (← whnfR body).getAppFn | return none
    let some (.ctorInfo info) := (← getEnv).find? node | return none
    unless info.induct == ``Ch.Phrase && node != ``Ch.Phrase.normalize &&
        node != ``Ch.Phrase.recur do
      return none
  return some body

/-- The constants a program head's body names, opened at fresh arguments as
`namedBody?` opens it, or none when it does not open. -/
def openedConstants? (head : Name) : MetaM (Option (Array Name)) := do
  let info ← getConstInfo head
  forallTelescope info.type fun arguments conclusion => do
    unless (← whnfR conclusion).isAppOf ``Ch.Phrase do
      return none
    let program := mkAppN (.const head (info.levelParams.map .param)) arguments
    return (← namedBody? program).map (·.getUsedConstants)

/-- Whether `head` has a registered law-side fact, or opens to a body naming a
head that reaches one. -/
partial def reachesLawFact (laws : Array Name) (record : IO.Ref Continuous.OccurrenceRecord)
    (head : Name) : MetaM Bool := do
  if laws.contains head then
    return true
  if let some known := (← record.get).reaches[head]? then
    return known
  -- No opened head is recursive, so none is reached again while it is read.
  record.modify fun known => { known with reaches := known.reaches.insert head false }
  let found ← match ← openedConstants? head with
    | some used => used.anyM (reachesLawFact laws record)
    | none => pure false
  record.modify fun known => { known with reaches := known.reaches.insert head found }
  return found

/-- Whether one of `phrases` names a function with a registered law-side fact,
as written or behind the program heads it names, each read as `namedBody?`
opens it. Only those heads are followed. A run reads each declaration once and
keeps its answer, with the heads that have such a fact (`occurrenceRuns`).
Within a run no declaration or reducibility changes, and a head is read once
per unchanged registry: a record read under another is read afresh, and one
under the same, after a rollback, is kept. A head opens at fresh arguments, so
one that opens only at a concrete argument is a conservative miss: the call is
reflected. -/
def callsLawFact (phrases : Array Expr) : MetaM Bool := do
  let key : Option Nat := (← getOptions).get? Continuous.occurrenceRunKey
  let registry := Continuous.summaries (← getEnv)
  let kept := (key.bind ((← Continuous.occurrenceRuns.get)[·]?)).filter fun record =>
    record.registry.size == registry.size && record.registry == registry
  let record ← IO.mkRef (kept.getD { registry })
  let laws ← match (← record.get).laws with
    | some laws => pure laws
    | none => do
      let laws ← (Continuous.summaries (← getEnv)).filterMapM fun entry => do
        return if entry.kind == .interpretation && (← lawInterpretableFact entry.declName)
          then some entry.head else none
      record.modify ({ · with laws := some laws })
      pure laws
  let used := (← phrases.mapM instantiateMVars).foldl (· ++ ·.getUsedConstants) #[]
  let found ← used.anyM (reachesLawFact laws record)
  if let some key := key then
    Continuous.occurrenceRuns.modify (·.insert key (← record.get))
  return found

/-- A call site where `derive` proves the callee's own fact (`citeCallee`,
`RePPL/Ag/Derive.lean`), as the call and the callee: a law-side `Interpretable`
goal at a substituted or renamed call of a closed named program that has no
registered fact and whose body reaches one (`callsLawFact`). -/
def calleeSite? (site : Expr) : MetaM (Option (Expr × Expr)) := do
  let some semantic ← Continuous.semanticHead? site | return none
  unless semantic.head == ``Ch.HigherOrder.Interpretable && semantic.side == .law &&
      !semantic.kernel do
    return none
  let program := (← instantiateMVars semantic.program).consumeMData
  let callee := calledFunction program
  let .const head _ := callee | return none
  if callee == program || callee.hasLevelParam || callee.hasLevelMVar ||
      !(← Continuous.namedProgram callee) then
    return none
  if ← (Continuous.summariesFor (← getEnv) .interpretation head).anyM
      (lawInterpretableFact ·.declName) then
    return none
  let some body ← namedBody? callee | return none
  return if ← callsLawFact #[body] then some (program, callee) else none

/-- Restate `Interpretable p` at a named program's body toward a registered fact. -/
def unfoldToRegistered (program : Expr) : TacticM Bool := do
  let program := (← instantiateMVars program).consumeMData
  let (named, substitution) := match program.getAppFnArgs with
    | (``Ch.Phrase.subst, #[_, _, function, _, substitution]) =>
      (function.consumeMData, some substitution)
    | _ => (program, none)
  let some body ← namedBody? named | return false
  if body == named then
    return false
  unless ← callsLawFact #[body] do
    return false
  let goal ← getMainGoal
  keepWhen do
    let target ← goal.getType
    let opened ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``Ch.HigherOrder.Interpretable #[body])
    let (proof, images) ← match substitution with
      | some substitution => do
        let images ← mkFreshExprMVar
          (← mkAppM ``Ch.HigherOrder.SubstitutionInterpretable #[substitution])
        pure (← mkAppM ``Ch.HigherOrder.Interpretable.subst #[opened, substitution, images],
          some images)
      | none => pure (opened, none)
    unless ← isDefEq (← inferType proof) target do
      return false
    goal.assign (← mkAppOptM ``unfoldStep #[target, proof])
    let imaged ← match images with
      | some images => substitutionImages images
      | none => pure #[]
    replaceMainGoal (opened.mvarId! :: imaged.toList)
    return true

/-- Restate `Interpretable node` at its children's domains toward a registered fact. -/
def splitToRegistered (program : Expr) : TacticM Bool := do
  let node ← whnfR (← instantiateMVars program)
  let .const constructor _ := node.getAppFn | return false
  let some (.ctorInfo info) := (← getEnv).find? constructor | return false
  unless info.induct == ``Ch.Phrase do
    return false
  if constructor == ``Ch.Phrase.normalize || constructor == ``Ch.Phrase.recur then
    return false
  let children ← node.getAppArgs.filterM fun argument => do
    return (← whnfR (← inferType argument)).isAppOf ``Ch.Phrase
  if children.isEmpty || !(← callsLawFact children) then
    return false
  let goal ← getMainGoal
  keepWhen do
    let target ← goal.getType
    let opened ← children.mapM fun child => do
      mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Ch.HigherOrder.Interpretable #[child])
    let arguments := node.getAppArgs
    let memo ← if constructor == ``Ch.Phrase.mem then
        pure (some (← mkAppM ``Ch.HigherOrder.Interpretable.memoPlan #[arguments[3]!, arguments[2]!]))
      else pure none
    let premise ← memo.mapM fun plan => do
      mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Refinement.Premise #[plan])
    let proof ← match memo, premise, opened with
      | some plan, some premise, #[body] => do
        mkAppM ``And.intro #[body, ← mkAppM ``Refinement.reconstruct #[plan, premise]]
      | none, _, #[only] => pure only
      | none, _, #[first, second] => mkAppM ``And.intro #[first, second]
      | none, _, #[first, second, third] => do
        mkAppM ``And.intro #[first, ← mkAppM ``And.intro #[second, third]]
      | _, _, _ => failure
    unless ← isDefEq (← inferType proof) target do
      return false
    goal.assign (← mkAppOptM ``splitStep #[target, proof])
    replaceMainGoal (opened.toList.map (·.mvarId!) ++ (premise.map (·.mvarId!)).toList)
    return true

/-- `Interpretable (.recur body)` where `body` is a guarded loop's,
`Code.loopBody attempt`, beneath any number of `subst σ.lift` and `rename ρ.lift`
that carried the loop to its site. At the attempt, each registered law-side
acceptance runs in its own saved state, which a misfit restores, and the trace
keeps every try; the first that fits gives `Interpretable.loop`. The transports
carry it out by the site's own `σ` and `ρ`. The goals it opens, the attempt's
interpretation and each substitution's images, are returned. -/
partial def Continuous.loopRecur? (body : Expr) : TacticM (Option (Expr × Array MVarId)) := do
  let body := (← instantiateMVars body).consumeMData
  let lifted (lift : Name) (transport : Expr) : Option Expr :=
    match transport.eta.getAppFnArgs with
    | (name, #[_, _, _, inner]) => if name == lift then some inner else none
    | _ => none
  match body.getAppFnArgs with
  | (``Ch.Code.loopBody, #[_, _, attempt]) =>
      let some head ← Continuous.termHead? attempt | return none
      let expected ← mkAppM ``Ch.HigherOrder.Interpretable #[← mkAppM ``Ch.Phrase.recur #[body]]
      for entry in Continuous.summariesFor (← getEnv) .termination head do
        let fact ← mkConstWithFreshMVarLevels entry.declName
        let (premises, _, conclusion) ← forallMetaTelescope (← inferType fact)
        unless conclusion.isAppOf ``Ch.HigherOrder.FirstOrderInterpretation.LoopAccepts do
          continue
        let saved ← saveState
        let start ← IO.getNumHeartbeats
        let proof ← try
            -- The attempts are matched as written first, so a misfit under the
            -- same head fails there instead of unfolding both domains.
            let stated := (← instantiateMVars (← inferType premises.back!)).appArg!
            unless ← withReducible (isDefEq stated attempt) do
              failure
            let proof ← mkAppM ``Ch.HigherOrder.Interpretable.loop
              #[premises.back!, mkAppN fact premises]
            pure (if ← isDefEq (← inferType proof) expected then some proof else none)
          catch _ => pure none
        let spent := (← IO.getNumHeartbeats) - start
        let verdict := if proof.isSome then "fits" else "misfits"
        trace[RePPL.derive.loopReady] "{entry.declName} at {head}: {verdict}"
        trace[RePPL.derive.loopReady.heartbeats] "{entry.declName}: {spent} heartbeats"
        if let some proof := proof then
          return some (proof, premises.filterMap fun premise =>
            if premise.isMVar then some premise.mvarId! else none)
        saved.restore
      return none
  | (``Ch.Phrase.subst, #[_, _, inner, _, transport]) =>
      let some substitution := lifted ``Ch.Substitution.lift transport | return none
      let some (proof, opened) ← loopRecur? inner | return none
      let images ← mkFreshExprMVar
        (← mkAppM ``Ch.HigherOrder.SubstitutionInterpretable #[substitution])
      let goals := (← Continuous.imageGoals images.mvarId!).getD #[images.mvarId!]
      return some (← mkAppM ``Ch.HigherOrder.Interpretable.subst #[proof, substitution, images],
        opened ++ goals)
  | (``Ch.Phrase.rename, #[_, _, inner, _, transport]) =>
      let some contextMap := lifted ``Ch.Renaming.lift transport | return none
      let some (proof, opened) ← loopRecur? inner | return none
      return some (← mkAppM ``Ch.HigherOrder.Interpretable.rename #[proof, contextMap], opened)
  | _ => return none

/-- Close a probability recursion's readiness where the fold left it beneath a
guarded loop's transports, at a call, under `mem` or in a fold's step, from a
registered law-side acceptance of the loop's attempt. The loop's
`Interpretable` (`Continuous.loopRecur?`) gives the readiness by `recur_ready`,
and the holder the readiness names, when the fold left it open, by
`recur_holds`. Anything else answers nothing, and the leaves stay. The step
restores its own state on a misfit, so the shared `keepWhen` is untouched. -/
def closeLoopReady (target : Expr) : TacticM Bool := do
  let some (body, reading, holds) := Continuous.readySite? (← instantiateMVars target)
    | return false
  let goal ← getMainGoal
  let saved ← saveState
  let closed ← try
      let some (proof, opened) ← Continuous.loopRecur? body | pure false
      -- The holder is the fold's own `Holds` leaf, read through its premise.
      -- `Holds` names no body, so the loop's proof closes it.
      let held ← mkAppM ``Ch.HigherOrder.Interpretable.recur_holds #[proof]
      for holder in ((← instantiateMVars holds).collectMVars {}).result do
        if !(← holder.isAssigned) && (← isDefEq (← holder.getType) (← inferType held)) then
          holder.assign held
      let ready ← mkAppOptM ``Ch.HigherOrder.Interpretable.recur_ready
        #[none, none, none, body, proof, reading, holds]
      unless ← isDefEq (← inferType ready) (← goal.getType) do
        failure
      goal.assign ready
      replaceMainGoal (← exposeRequestGoals (← opened.toList.filterM fun open_ =>
        return !(← open_.isAssigned)))
      pure true
    catch _ => pure false
  unless closed do
    saved.restore
  return closed

/-- The result of a probability recursion's position, `Recur.Holds .prob ty
context` or its unfolding `Nonempty (space ty).Carrier ∨ ((environment
context).Carrier → False)`. -/
def Continuous.holdsResult? (target : Expr) : Option Expr := do
  let target := target.consumeMData
  if let (``Ch.HigherOrder.Recur.Holds, #[grade, ty, _]) := target.getAppFnArgs then
    guard (grade.isConstOf ``Ch.Grade.prob)
    return ty
  let (``Or, #[inhabited, empty]) := target.getAppFnArgs | none
  let .forallE _ _ (.const ``False _) _ := empty.consumeMData | none
  let (``Nonempty, #[carrier]) := inhabited.consumeMData.getAppFnArgs | none
  let space ← carrier.find? (·.isAppOfArity ``Ch.HigherOrder.space 1)
  return space.appArg!

/-- Close a probability recursion's position where its result has a literal:
`Or.inl` at the literal's value. An empty result, or one no literal writes,
answers nothing, and the position stays for a loop's readiness to close. -/
def closeHolds (target : Expr) : TacticM Bool := do
  let some ty := Continuous.holdsResult? (← instantiateMVars target) | return false
  let literal ← match (← whnfR ty).constName? with
    | some ``Ch.Ty.unit => `(Ch.Phrase.unit)
    | some ``Ch.Ty.bool => `(Ch.Phrase.bool true)
    | some ``Ch.Ty.nat => `(Ch.Phrase.nat 0)
    | some ``Ch.Ty.real => `(Ch.Phrase.real 0)
    | some ``Ch.Ty.nnreal => `(Ch.Phrase.nnrat 0)
    | some ``Ch.Ty.positive => `(Ch.Phrase.positive ⟨1, by decide⟩)
    | _ => return false
  let saved ← saveState
  try
    Term.withoutErrToSorry <| evalTactic (← `(tactic| exact Or.inl
      ⟨(Ch.HigherOrder.interpret ($literal : Ch.Phrase [] (.val _)) (by trivial)).toFun ()⟩))
    return true
  catch _ =>
    saved.restore
    return false

/-- A registered interpretation of a named program, read at a call of it: the
interpretation carried through the call's substitution. The substitution's
measurability is asked one parameter at a time, as
`MeasurableSubstitution.build?` states it, so `derive` answers it as value
evidence. -/
noncomputable def Continuous.interpretationAtCall {source target : Ch.Ctx} {ty : Ch.Ty}
    {grade : Ch.Grade} {sourceEnvironment : Ch.Semantics.FirstOrderContext source}
    {result : Ch.Semantics.FirstOrder ty} {code : Ch.Code source grade ty}
    (registered : Ch.Semantics.Interpretation sourceEnvironment result code)
    {targetEnvironment : Ch.Semantics.FirstOrderContext target}
    (substitution : Ch.Substitution source target)
    (evidence : (Ch.Semantics.MeasurableSubstitution.build? sourceEnvironment
      targetEnvironment substitution).Premise) :
    Ch.Semantics.Interpretation targetEnvironment result (code.subst substitution) :=
  registered.subst targetEnvironment substitution
    ((Ch.Semantics.MeasurableSubstitution.build? sourceEnvironment targetEnvironment
      substitution).reconstruct evidence)

/-- Close an interpretation goal at a call `f.subst σ` from a registered
`@[church]` interpretation of `f`, through `interpretationAtCall`. The
substitution's value evidence goes back to the step loop. This is the one
place a library program's proved interpretation meets a call site: without it,
reflection unfolds `f` and derives its body again at every call. A goal at `f`
itself is a registry cut, keyed by its head as written.

The application is built here rather than elaborated, so the interpretation
states the call's substitution exactly as the goal spells it. Elaborating `_`
at `Substitution`, a function with an implicit binder, would wrap it in
`fun {ty} => …`, and every later comparison of this program with another call
would then unfold the program to tell them apart. -/
def deriveRegisteredInterpretation (target : Expr) : TacticM Bool := do
  let some program ← Ch.argumentNamed? ``Ch.Semantics.Interpretation `source target
    | return false
  let program := (← instantiateMVars program).consumeMData
  let (``Ch.Phrase.subst, #[_, _, _, _, substitution]) := program.getAppFnArgs
    | return false
  let some head ← Continuous.callHead? program | return false
  let goal ← getMainGoal
  for entry in Continuous.summariesFor (← getEnv) .interpretation head do
    let closed ← keepWhen do
      let atCall ← mkConstWithFreshMVarLevels ``Continuous.interpretationAtCall
      let (arguments, _, conclusion) ← forallMetaTelescopeReducing (← inferType atCall)
      let fact ← mkConstWithFreshMVarLevels entry.declName
      let (factArguments, _, _) ← forallMetaTelescopeReducing (← inferType fact)
      let registered := mkAppN fact factArguments
      let some registeredArgument := arguments[7]? | return false
      let some substitutionArgument := arguments[9]? | return false
      let some evidence := arguments[10]? | return false
      unless ← isDefEq substitutionArgument substitution do
        return false
      unless ← isDefEq registeredArgument registered do
        return false
      unless ← isDefEq conclusion (← goal.getType) do
        return false
      goal.assign (mkAppN atCall arguments)
      let opened ← (factArguments.push evidence).filterMapM fun argument => do
        let argument ← instantiateMVars argument
        return if argument.isMVar && !(← argument.mvarId!.isAssigned) then
          some argument.mvarId! else none
      replaceMainGoal (← exposeRequestGoals opened.toList)
      return true
    if closed then
      return true
  return false

/-- Restate an interpretation goal, or a fold site's premise, whose program is
a renamed call as one at the call `Continuous.renamedCall?` gives. The registered
interpretation, the acceptance fact and the substitution's evidence then reach
it as they reach any call. -/
def deriveRenamedCall (target : Expr) : TacticM Bool := do
  let program? ← if target.consumeMData.isAppOf ``Ch.Semantics.Interpretation then
      Ch.argumentNamed? ``Ch.Semantics.Interpretation `source target
    else
      Continuous.renamedSite? target
  let some program := program? | return false
  let some (call, equation) ← Continuous.renamedCall? program | return false
  let motive ← kabstract target program
  unless motive.hasLooseBVars do
    return false
  let goal ← getMainGoal
  let restated := motive.instantiate1 call
  let proof ← mkCongrArg (.lam `program (← inferType program) motive .default) equation
  replaceMainGoal [← goal.replaceTargetEq restated proof]
  return true

/-- The loop plan at a named guarded loop's attempt, under the call's
substitutions composed into one. The attempt keeps its name, so a registered
acceptance fact reaches it. -/
def loopPlanAt? (program environment result : Expr) : MetaM (Option Expr) := do
  let some (attempt, substitutions) ← Continuous.loopCall? program | return none
  let substituted ← match substitutions.toList with
    | [] => pure attempt
    | first :: rest => do
        let composed ← rest.foldlM (fun composed next =>
          mkAppM ``Ch.Substitution.comp #[composed, next]) first
        mkAppM ``Ch.Phrase.subst #[attempt, composed]
  mkAppM ``Ch.Semantics.Interpretation.loopPlan #[environment, result, substituted]

/-- Decide a call of a named guarded loop inside the interpretation fold. The
premise's shape is read from the call, and what remains is the loop plan's
premise, which asks for the attempt by name. -/
def deriveLoopSite (program environment result : Expr) : TacticM Bool := do
  let some plan ← loopPlanAt? program environment result | return false
  let premise ← mkAppM ``Refinement.Premise #[plan]
  let goal ← getMainGoal
  let some (shapeType, body, family) := recurShapeSite? (← whnf (← goal.getType))
    | return false
  let shape ← loopShapeOf body
  unless ← isDefEq (family.beta #[shape]) premise do
    return false
  let rest ← fillRecurShape goal shapeType family shape
  replaceMainGoal (← exposeRequestGoals [← Continuous.setTarget rest premise])
  return true

/-- Reflect an interpretation of a named guarded loop through the loop plan,
which asks for the attempt by name, rather than through the fold, which
computes the attempt's syntax. The goal is restated at the loop
`Continuous.loopForm?` reads from the call's syntax, so the plan's conclusion
matches it without unfolding the call, and the kernel checks the restatement by
definition; a call the reading cannot follow is matched by `isDefEq`. -/
def deriveLoopInterpretation (target : Expr) : TacticM Bool := do
  let read (binder : Name) := Ch.argumentNamed? ``Ch.Semantics.Interpretation binder target
  let (some environment, some result, some program) ←
      pure (← read `environment, ← read `result, ← read `source)
    | return false
  let some plan ← loopPlanAt? program environment result | return false
  let goal ← getMainGoal
  let conclusion ← inferType (← mkAppM ``Refinement.reconstruct #[plan])
  let .forallE _ _ built _ := conclusion | return false
  let motive ← kabstract target program
  if let (true, some loop) := (motive.hasLooseBVars, ← Continuous.loopForm? program) then
    unless ← isDefEq (motive.instantiate1 loop) built do
      return false
    setGoals [← Continuous.setTarget goal built]
  else
    unless ← isDefEq (← goal.getType) built do
      return false
    setGoals [← Continuous.setTarget goal built]
  applyRequestPlan plan
  return true

/-- The most layers `admitsProof?` reads in a call's substitution. -/
def admitsDepth : Nat := 64

/-- Evidence that a call's substitution admits, built over the tower
`Surface.callSubstitution` makes: `closedSubstitution`, `lift`, `single` and
`comp`. Only each `single`'s argument is decided, by `rfl` on that one value. -/
def admitsProof? : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, substitution => do
    match (Continuous.substitutionCore substitution).getAppFnArgs with
    | (``Ch.Surface.closedSubstitution, #[target]) =>
      return some (← mkAppOptM ``Ch.Surface.closedSubstitution_admits #[target])
    | (``Ch.Substitution.lift, #[source, target, bound, inner]) =>
      let some admits ← admitsProof? fuel inner | return none
      return some (← mkAppOptM ``Ch.Substitution.Admits.lift
        #[source, target, bound, inner, admits])
    | (``Ch.Substitution.comp, #[_, _, _, first, second]) =>
      let (some firstAdmits, some secondAdmits) ←
          pure (← admitsProof? fuel first, ← admitsProof? fuel second)
        | return none
      return some (← mkAppM ``Ch.Substitution.Admits.comp #[firstAdmits, secondAdmits])
    | (``Ch.Substitution.single, #[context, bound, replacement]) =>
      let admitted ← mkEq (← mkAppM ``Ch.Phrase.admitted #[replacement]) (mkConst ``Bool.true)
      unless ← isDefEq admitted (← mkEq (mkConst ``Bool.true) (mkConst ``Bool.true)) do
        return none
      let total ← mkEq (mkApp (mkConst ``Ch.Ty.total) bound) (mkConst ``Bool.true)
      let decided ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) admitted
      return some (← mkAppOptM ``Ch.Substitution.Admits.single
        #[context, bound, replacement, Expr.lam `total total decided .default])
    | _ => return none

/-- Close `p.admitted = true` from a registered admission of `p`, or of `f` at
a call `p = f.subst σ` whose substitution admits (`Phrase.admitted_subst`).
Neither reduces `f`'s syntax, which the fact decided where it was proved. -/
def admittedByFact (goal : MVarId) (phrase : Expr) : MetaM Bool := do
  let phrase := (← instantiateMVars phrase).consumeMData
  let (function, call?) := match phrase.getAppFnArgs with
    | (``Ch.Phrase.subst, #[_, _, function, _, substitution]) =>
      (function.consumeMData, some substitution)
    | _ => (phrase, none)
  let some head ← Continuous.termHead? function | return false
  let entries := Continuous.summariesFor (← getEnv) .admission head
  if entries.isEmpty then
    return false
  let admits? ← match call? with
    | none => pure none
    | some substitution => admitsProof? admitsDepth substitution
  if call?.isSome && admits?.isNone then
    return false
  for entry in entries do
    let fact ← mkConstWithFreshMVarLevels entry.declName
    let (arguments, _, conclusion) ← forallMetaTelescope (← inferType fact)
    let some (_, left, _) := conclusion.eq? | continue
    unless ← isDefEq left.appArg! function do
      continue
    let fact ← instantiateMVars (mkAppN fact arguments)
    let proof ← match admits? with
      | none => pure fact
      | some admits => mkAppM ``Ch.Phrase.admitted_subst #[function, admits, fact]
    if proof.hasExprMVar then
      continue
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      continue
    goal.assign proof
    return true
  return false

/-- Dispatch the continuous goals: requests, reflection, delivery, and the
normalizability a `normalize` node needs. -/
def deriveContinuousStep (target : Expr) (automatic : Bool) : TacticM Bool := do
  if automatic then
    if ← deriveRegisteredRealizer target then
      return true
    if ← deriveMassEvidence target then
      return true
    let purity ← if target.isAppOf ``Ch.Pure then whnf target else pure target
    if let some (_, left, _) := purity.eq? then
      if left.isAppOf ``Ch.Phrase.admitted then
        let success ← keepWhen do
          let goal ← getMainGoal
          if ← admittedByFact goal left.appArg! then
            return true
          goal.refl
          return true
        if success then
          replaceMainGoal []
          return true
  if automatic then
    if ← alongRelated? target then
      unless ← closeAlong (← getMainGoal) do
        throwError "derive: this premise along related curves does not hold by computation"
      replaceMainGoal []
      return true
    if ← neighborhoodPremise? target then
      unless ← closeNeighborhoods (← getMainGoal) do
        throwError "derive: no neighborhood rule fits the valid set"
      replaceMainGoal []
      return true
  if ← closeSubstitutionImages target then
    return true
  if target.isAppOf ``Ch.Semantics.LoopShape then
    (← getMainGoal).assign (← loopShapeOf target.appArg!)
    replaceMainGoal []
    return true
  if automatic then
    if ← keepWhen (deriveRenamedCall target) then
      return true
    if let some (program, environment, result) ← Continuous.loopSite? target then
      if ← keepWhen (deriveLoopSite program environment result) then
        return true
  if target.isAppOf ``Ch.Semantics.Meaning.LoopReady ||
      target.isAppOf ``Ch.Semantics.AlmostSureRecur then
    return automatic && (← closeTermination target)
  if target.isAppOf ``Ch.Semantics.ValueMeasurable then
    return ← reflectStep target ``Ch.Semantics.ValueMeasurable.build? `value
      ``Ch.Semantics.ValueEvidence `value "value measurability" automatic
  if target.isAppOf ``Ch.Pure then
    -- A bound applied with its premises leaves a closed phrase's admission,
    -- which is a computation.
    return ← try commitWhen do
        evalTactic (← `(tactic| rfl))
        return true
      catch _ => pure false
  -- The law side: a phrase's domain through its own fold, before `whnf`
  -- unfolds the domain into conjuncts.
  if let some semantic ← Continuous.semanticHead? target then
    if semantic.side == .law && !semantic.kernel then
      if semantic.head == ``Ch.HigherOrder.Interpretable then
        if automatic then
          -- A registered fact goes before any descent, and descent only where
          -- none applies.
          if ← closeRegisteredInterpretable semantic.program then
            return true
          if ← splitToRegistered semantic.program then
            return true
          if ← unfoldToRegistered semantic.program then
            return true
          if ← closeLoopLaw semantic.program then
            return true
        return ← reflectStep target ``Ch.HigherOrder.Interpretable.build? `phrase
          ``Ch.HigherOrder.Interpretable `phrase "law evidence" automatic
      let goals ← (← getMainGoal).apply
        (← mkConstWithFreshMVarLevels ``Ch.HigherOrder.FirstOrderInterpretation.mk)
      replaceMainGoal goals
      return true
  if automatic then
    if ← closeLoopReady target then
      return true
    if ← closeHolds target then
      return true
  let reduced ← whnf target
  match reduced.getAppFnArgs with
  | (``Ch.Semantics.Interpretation, _) =>
      if automatic then
        if ← deriveRegisteredInterpretation reduced then
          return true
        if ← keepWhen (deriveLoopInterpretation target) then
          return true
      reflectStep reduced ``Ch.Semantics.Interpretation.build? `program
        ``Ch.Semantics.Interpretation `source "an interpretation" automatic
  | (``Ch.Semantics.RecognizedRecur, _) =>
      reflectStep reduced ``Ch.Semantics.RecognizedRecur.build? `body
        ``Ch.Semantics.RecognizedRecur `body "a positive recursion reading" automatic
  | (``Ch.Semantics.ValueEvidence, _) =>
      reflectStep reduced ``Ch.Semantics.ValueEvidence.build? `value
        ``Ch.Semantics.ValueEvidence `value "value measurability" automatic
  | (``Continuous.Deliverable, _) =>
      let some kernel ← Ch.argumentNamed? ``Continuous.Deliverable `target reduced
        | return false
      deriveDeliverable kernel
  | (``Continuous.DeliverableAt, _) =>
      let some kernel ← Ch.argumentNamed? ``Continuous.DeliverableAt `target reduced
        | return false
      deriveDeliverableAt kernel automatic
  | (``Continuous.ChurchExpectation, _) =>
      let some program ← Ch.argumentNamed? ``Continuous.ChurchExpectation `program
          reduced
        | return false
      let some integrand ← Ch.argumentNamed? ``Continuous.ChurchExpectation `integrand
          reduced
        | return false
      deriveExpectation program integrand
  | (``Continuous.ChurchBound, _) | (``Continuous.IntegrandBound, _) =>
      deriveRangeBound reduced
  | (``Answer, _) =>
      let some subject ← Ch.argumentNamed? ``Answer `S reduced | return false
      let some request ← Ch.argumentNamed? ``Answer `r reduced | return false
      deriveContinuousAnswer target subject request
  | (``PProd, _) =>
      let constructor ← mkConstWithFreshMVarLevels ``PProd.mk
      let goals ← (← getMainGoal).apply constructor { newGoals := .all }
      replaceMainGoal (← exposeRequestGoals goals)
      return true
  | (``PUnit, _) =>
      evalTactic (← `(tactic| exact PUnit.unit))
      return true
  | (``True, _) =>
      -- A side condition that reduces to `True`: a region's measurability on a
      -- discrete carrier, which `churchSimp` meets at `withDensity_apply`
      -- and discharges through `churchEvidence`.
      (← getMainGoal).assign (mkConst ``True.intro)
      replaceMainGoal []
      return true
  | (``Ch.HigherOrder.Interpretable.Held, _) =>
      -- A condition the law-side fold leaves: shown as the proposition it holds.
      let goals ← (← getMainGoal).apply
        (← mkConstWithFreshMVarLevels ``Ch.HigherOrder.Interpretable.Held.mk)
      replaceMainGoal (← exposeRequestGoals goals)
      return true
  | (``PLift, #[claim]) =>
      -- Only the fold's own premises: other plans state a `PLift` a tool fills.
      unless ← foldPremise? claim do
        return false
      let goals ← (← getMainGoal).apply (← mkConstWithFreshMVarLevels ``PLift.up)
      replaceMainGoal (← exposeRequestGoals goals)
      return true
  | _ =>
      -- A `normalize` node's premise at every input, or a law's side
      -- condition at one input, closed from the registered normalizability
      -- lemmas at its program's head.
      unless automatic && (← Continuous.isNormalizability target) do
        return false
      keepWhen do
        Continuous.closeNormalizable (← getMainGoal)
        return true

end RePPL.Ag
