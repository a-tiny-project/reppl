import RePPL.Ag.Derive.Density
import RePPL.Ag.Derive.Reexhibit
import RePPL.Ag.Derive.Template
import RePPL.Ag.Derive.Production
import Problib.Measure.Additive.Counting
import RePPL.Ag.Continuous.Categorical
import RePPL.Ag.Derive.Jacobian
import RePPL.Ag.Continuous.Support
import RePPL.Ag.Continuous.Inner

/-! Deriving complete finite answers and structural producer premises.

Ordinary Lean definitions can ask for `MassAnswer`, `IntegralAnswer`,
`DensityAnswer`, `SamplerAnswer`, `Sample`, or `FiniteDensityRatio`. The tactic
selects the corresponding checked library plan and exposes its dependent
premises. Boolean density construction leaves absolute continuity; sampling
leaves data quoting, source evaluation, positive mass, and decoder success.

`FiniteTable source` uses the canonical finite evaluator, including pure
functions and applications. Reflection retains a compact expression for the
original source, and every assigned certificate is kernel checked. Closed
decidable obligations use `decide +kernel`, never native proof evaluation.

Continuous sources take the same commands. A continuous request goal selects
the matching plan in `RePPL/Ag/Continuous/Plan.lean`, an `Interpretation` goal
is reflected by `Interpretation.build?`, and a `Deliverable` goal takes the
source program itself unless that program is a `normalize`, which is the site a
tool has to rewrite. Before any of that, the registered summaries whose head
matches the goal's head are tried as cuts, which is what makes `derive` search
the registry by default. `only` disables reflection, decidable discharge, and
the registry search, leaving supplied terms and the structural steps. A
continuous answer belongs in a `noncomputable` declaration, and in one that
will be compiled `derive` refuses it (`RePPL/Ag/Derive/Reexhibit.lean`).

A directional request applies `adevPlanAt` or `adevPlan`, and each site of the ADEV fold is
decided before reduction unfolds its program, because reduction replaces the
name a summary is keyed by with the constructor its body starts with. A
registered summary at the function the site calls fills it whole, a registered
rewrite from its program whose domain covers the site's moves it through
`rewriteFill`, and otherwise the node's own rule applies. A named function with
no summary, or a site past a rewrite that does not cover it, is descended once,
in the same run: if its body leaves a hole that refuses a node or a call, the
run undoes the body and leaves the site open, so the refusal is reported at the
name, beside the domain of each rewrite that did not cover it. Otherwise the body's derivation is kept, so a call costs one derivation of
its body however deeply calls nest.

A Jacobian request takes the rules of `RePPL/Ag/Derive/Jacobian.lean`, and a
map no rule covers is refused by name.

A density certificate's goal takes a registered certificate at the function its
source calls, else a registered rewrite that holds at every encoded point, else
the source or the reference made one call, as a fold site's is
(`RePPL/Ag/Derive/Density.lean`).

The coverage adapters of `RePPL/Ag/Templates/Coverage.lean` leave three
propositions about syntax, and `derive` decides each by kernel reduction
(`deriveSupportStep`). A cover `supportOf b p rs = some r` is read with the
union budget `supportBudget` and regions that say nothing when the goal leaves
them open, and `r` becomes the cover read. `positiveOn v r rs = true` is
decided over that cover, and regions that say nothing hold of every input. A
program the analysis leaves, such as an opaque call, and a density it does not
accept are refused, and the goal stays open on every run.

`derive using [r₁, …]` first tries each supplied term as an exact certificate,
then as an integral from a `FiniteRepresentation` or a structural `finiteCut`.
`derive only` disables finite reflection,
decidable discharge, and the structural library's Uniform threshold producer.
Checked request decomposition and structural steps remain available.
`deriveStep` performs one step and reports a refusal. `derive` takes every
available step down every goal, as `repeat'` would, and leaves unresolved
obligations as ordinary Lean goals. As each step fires it records a trace entry
from the term the step assigned (`RePPL/Ag/Trace.lean`). `derive?` runs the
same loop, checks that every declaration the trace names is a constant of the
finished term, and prints the trace, a `derive using [...]` listing every cut
it made, and a report on each goal it leaves.

The older `Need` interface still follows the goal's phrase constructor. Its
producer is gated by the constructor its conclusion names, avoiding repeated
folds over unrelated candidate rules. Cuts fire before structural descent.

Built-in request plans have an acyclic, fixed premise shape. Data quotation
descends through the result type, and `Need` steps descend through the source
syntax. Finite reflection can enumerate exponentially many rows, with rational
arithmetic cost depending on operand size. Lean's heartbeat and recursion
limits bound elaboration and reduction. Anonymous holes avoid name collisions
inside the step loop, which stops after `deriveStepBound` steps. No tactic here
registers a mathematical claim.

This module imports `Lean`. `RePPL.lean` imports this module, so `import RePPL`
loads the compiler modules an elaborator needs.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Elab Tactic Meta

/-! ### Coverage -/

/-- The union budget a cover is read with when its goal leaves the budget open.
A cover of more pieces is widened to its enclosing interval. -/
def supportBudget : Nat := 8

/-- A proof of a closed decidable proposition by kernel reduction. -/
def decideByKernel (proposition : Expr) : TacticM Expr := do
  let proof ← mkFreshExprSyntheticOpaqueMVar proposition
  let left ← Lean.Elab.Tactic.run proof.mvarId! (evalTactic (← `(tactic| decide +kernel)))
  unless left.isEmpty do
    throwError "derive: kernel reduction leaves{indentExpr proposition}"
  instantiateMVars proof

/-- Fill open regions with the regions of `context` that say nothing. Regions
the goal fixed are kept. -/
def openRegions (regions context : Expr) : MetaM Unit := do
  unless (← instantiateMVars regions).isMVar do
    return
  unless ← isDefEq regions (← mkAppM ``Continuous.Regions.unknown #[context]) do
    throwError "derive: the open regions do not take the unknown regions of their context"

/-- A cover goal `supportOf b p rs = some r`. An open budget takes
`supportBudget`, open regions say nothing, and `r` becomes the cover kernel
reduction reads. -/
def deriveCover (goal : MVarId) (cover : Expr) : TacticM Unit := do
  let #[budget, context, _, _, regions] := cover.getAppArgs
    | throwError "derive: the cover goal does not apply `supportOf` to all its arguments"
  if (← instantiateMVars budget).isMVar then
    unless ← isDefEq budget (toExpr supportBudget) do
      throwError "derive: the cover's budget does not take {supportBudget}"
  openRegions regions context
  let cover ← instantiateMVars cover
  if cover.hasExprMVar then
    throwError "derive: the cover's program is open"
  let found ← try decideByKernel (← mkEq (← mkAppM ``Option.isSome #[cover]) (toExpr true))
    catch _ => throwError "derive: `supportOf` reads no cover of this program within its budget"
  let proof ← mkAppM ``Option.eq_some_of_isSome #[found]
  unless ← isDefEq (← goal.getType) (← inferType proof) do
    throwError "derive: the goal's cover is not the one `supportOf` reads"
  goal.assign proof

/-- A positivity goal `positiveOn v r rs = true`, decided by kernel reduction
once open regions say nothing. -/
def derivePositive (goal : MVarId) (accepted : Expr) : TacticM Unit := do
  let #[context, _, _, _, regions] := accepted.getAppArgs
    | throwError "derive: the positivity goal does not apply `positiveOn` to all its arguments"
  openRegions regions context
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then
    throwError "derive: the density or its region is open"
  let proof ← try decideByKernel target
    catch _ => throwError "derive: `positiveOn` does not accept the density over the region"
  goal.assign proof

/-- A goal `∀ xs, rs.Holds e` whose regions say nothing, or are open and take
regions that say nothing: every input lies in them. -/
def regionsHold (goal : MVarId) (target : Expr) : MetaM Bool := do
  let proof? ← forallTelescope target fun binders body => do
    unless body.isAppOfArity ``Continuous.Regions.Holds 3 do
      return none
    let held ← mkAppM ``Continuous.Regions.unknown_holds #[body.getArg! 0, body.getArg! 2]
    return some (← mkLambdaFVars binders held)
  let some proof := proof? | return false
  unless ← isDefEq target (← inferType proof) do
    return false
  goal.assign proof
  return true

/-- The coverage propositions the adapters of `RePPL/Ag/Templates/Coverage.lean`
leave: a cover, a positivity check, and regions that hold. `false` at any other
goal. An analysis that refuses its goal is an error saying so. -/
def deriveSupportStep (target : Expr) : TacticM Bool := do
  let goal ← getMainGoal
  if let some (_, left, right) := target.eq? then
    if left.isAppOfArity ``Continuous.supportOf 5 then
      deriveCover goal left
    else if left.isAppOfArity ``Continuous.positiveOn 5 && right.isConstOf ``Bool.true then
      derivePositive goal left
    else
      return false
  else if !(← regionsHold goal target) then
    return false
  replaceMainGoal []
  return true

syntax (name := deriveStep) "deriveStep" (&" only")? : tactic

/-- The library's pattern producer and the structural step, in that order, for
the head constructor the goal names. `only` drops the pattern producer. -/
elab_rules : tactic
  | `(tactic| deriveStep $[only%$only]?) => withMainContext do
    let target ← instantiateMVars (← (← getMainGoal).getType)
    if let some source ← Ch.argumentNamed? ``FiniteTable `source target then
      if only.isSome then
        throwError "derive: finite reflection is disabled by only; supply a finite table summary"
      deriveFiniteTable source
      return
    if ← deriveJacobianStep target then
      return
    if let some (program, environment, result, loss) := Continuous.adevSite? target then
      unless ← deriveAdevSite (← getMainGoal) program environment result loss only.isSome do
        throwError "derive: the fold site stays open"
      return
    if !target.isAppOf ``Need then
      if only.isNone then
        -- One cut at a time, as `first` runs them: all but the last without
        -- recovery. Each is a candidate, under its own budget.
        let cuts ← registryCuts target
        let goal ← getMainGoal
        for h : index in [0:cuts.size] do
          let (declaration, cut) := cuts[index]
          let saved ← saveState
          try
            let run := if index + 1 == cuts.size then evalTactic cut
              else withoutRecover (evalTactic cut)
            if let .done () ← Continuous.attemptCandidate goal declaration run then
              return
          catch _ =>
            saved.restore
        if ← deriveSupportStep target then
          return
      if ← deriveDensityStep target only.isNone then
        return
      if ← deriveContinuousStep target only.isNone then
        return
      if only.isNone then
        if ← deriveLawStep target then
          return
      if ← deriveRequestStep target only.isNone then
        return
    let some phrase ← needPhrase? target
      | throwError "derive: the goal asks for no phrase"
    let phrase ← whnf phrase
    let some head ← stepHead? phrase
      | throwError "derive: the goal's phrase reduces to no constructor"
    let mut alternatives : Array (TSyntax ``Parser.Tactic.tacticSeq) := #[]
    if only.isNone then
      let admits ← producerHead? ``Need.uniformThreshold
      if admits.all (· == head) then
        alternatives := alternatives.push
          (← `(tacticSeq| exact RePPL.Ag.Need.uniformThreshold _ _ _))
    if let some step ← stepFor? head phrase.getAppArgs then
      alternatives := alternatives.push step
    if alternatives.isEmpty then
      throwError "derive: no step closes {head}"
    evalTactic (← `(tactic| first $[| $alternatives]*))

register_option reppl.derive.searchHeartbeats : Nat := {
  defValue := 0
  descr := "the heartbeats, in thousands, that one `derive` run's template candidates \
    may take between them. Each candidate keeps its own budget as well \
    (`reppl.derive.candidateHeartbeats`). 0 leaves only the enclosing limit."
}

/-- What a `derive` run has spent. A restore undoes a branch's trace and
environment and never this (`carry`). -/
structure Spent where
  steps : Nat := 0
  /-- The nested runs started for a callee's fact (`citeCallee`). -/
  nested : Nat := 0
  /-- Each callee whose nested run gave no fact, which the run does not try again. -/
  refused : Array Expr := #[]
  /-- Each callee whose nested run is under way. -/
  active : Array Expr := #[]

/-- The state of one `derive` run: what it has spent, the trace, and the
listed terms that fired, in the order they fired. -/
structure DeriveRun where
  spent : Spent := {}
  /-- How strictly the run selects templates, at every goal it reaches. -/
  mode : Mode := .soft
  /-- The heartbeat count the run started at, from which its search budget is
  spent. -/
  searchStart : Nat := 0
  trace : Array TraceEntry := #[]
  fired : Array Term := #[]
  /-- Each call site whose body the run undid, with the refusal it found. -/
  refusals : Array (MVarId × FoldRefusal) := #[]
  /-- Each candidate that ran past its budget, once per goal and declaration. -/
  timeouts : Array Continuous.Timeout := #[]
  /-- The template search at each goal that matched a registered template. -/
  selections : Array Selection := #[]
  /-- Whether the run keeps the interpretations it derives at names. -/
  keep : Bool := false
  /-- Each closed interpretation goal the run derives, with its type, in the
  order the run reached them. -/
  interpretations : Array (Expr × MVarId) := #[]
  /-- Each interpretation the run took from an earlier request's name, as the
  value it assigned, with that name. -/
  reused : Array (Expr × Name) := #[]
  /-- Whether a goal left open ends the derivation of its siblings, because
  the fold it belongs to is undone at any hole. -/
  abortAtHole : Bool := false

/-- The steps a run has taken, nested runs included. -/
def DeriveRun.steps (run : DeriveRun) : Nat := run.spent.steps

/-- Put a run back at `snapshot`, keeping what it has spent since. -/
def carry (run : IO.Ref DeriveRun) (snapshot : DeriveRun) : TacticM Unit := do
  let spent := (← run.get).spent
  run.set { snapshot with spent }

/-- The interpretations `derive` keeps at names in this file, each under the
goal type it closed. The state is the environment's, so a re-elaboration or an
editor snapshot reads what the commands before it added, and it is not
exported, so it never crosses an import. A name kept inside a proof elaborated
on its own branch stays on that branch: a later declaration does not see it,
and derives the interpretation again. -/
initialize keptInterpretations : EnvExtension (Std.HashMap Expr Name) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- The type of an interpretation goal the run keeps at a name: one with no
free variable, metavariable or universe parameter, in a run that keeps them. -/
def keptSite? (run : IO.Ref DeriveRun) (site : Expr) : TacticM (Option Expr) := do
  unless (← run.get).keep && site.isAppOf ``Ch.Semantics.Interpretation do
    return none
  if site.hasFVar || site.hasMVar || site.hasLevelParam then
    return none
  return some site

/-- The name an earlier request in this file keeps an interpretation of this
type at. The map's key equality compares the types themselves. -/
def keptInterpretation? (site : Expr) : TacticM (Option Name) := do
  let env ← getEnv
  let some name := (keptInterpretations.getState env).get? site | return none
  return if env.contains name then some name else none

/-- `value` with every kept interpretation in it replaced by its body, inner
ones too: the term the request that kept them derived. -/
def inlineKept (value : Expr) : MetaM Expr :=
  Meta.transform value (pre := fun expression => do
    if let some body ← Continuous.keptInterpretationBody? expression then
      return .visit body
    return .continue)

/-- The first `declaration.interpretation_<k>` the environment does not hold. -/
def keptName (env : Environment) (declaration : Name) : Name := Id.run do
  for index in [1:keptNameBound] do
    let name := declaration ++ Name.mkSimple s!"interpretation_{index}"
    unless env.contains name do
      return name
  return declaration ++ `interpretation
where
  keptNameBound : Nat := 4096

/-- Keep each closed interpretation the run derived by its plan at a name, the
declaration's `interpretation_<k>`, and restate the run's terms with every kept
interpretation replaced by its name: each interpretation goal, and each root,
whose term may already hold the interpretation's value. An interpretation the
run took from an earlier request is replaced by that request's name. A name is a
definition whose value is the term it replaces, so each restatement is equal to
the term by one delta step. The run reached outer interpretations before the
ones inside them, so the inner ones are kept first and an outer definition names
them. Each lifted proof then types the name by lookup, where it re-typed the
interpretation. -/
def keepInterpretations (run : IO.Ref DeriveRun) (declaration : Name)
    (roots : List MVarId) : TacticM Unit := do
  let mut named : Std.HashMap Expr Expr := {}
  for (value, name) in (← run.get).reused do
    named := named.insert value (mkConst name)
  for (site, goal) in (← run.get).interpretations.reverse do
    let value ← instantiateMVars (.mvar goal)
    unless value.isAppOf ``Refinement.reconstruct do
      continue
    if value.hasFVar || value.hasMVar || value.hasLevelParam || named.contains value then
      continue
    let env ← getEnv
    let body := value.replace named.get?
    let name := keptName env declaration
    addDecl (.defnDecl (mkDefinitionValEx name [] site body
      (.regular (getMaxHeight env body + 1)) .safe [name]))
    modifyEnv (addNoncomputable · name)
    modifyEnv (Continuous.markKeptInterpretation · name)
    named := named.insert value (mkConst name)
    goal.assign (mkConst name)
    unless (keptInterpretations.getState (← getEnv)).contains site do
      modifyEnv (keptInterpretations.modifyState · (·.insert site name))
  if named.isEmpty then
    return
  for root in roots do
    if ← root.isAssigned then
      root.assign ((← instantiateMVars (.mvar root)).replace named.get?)

/-- Run one tactic on the main goal, and undo everything it did if it fails.
Without `recover`, an elaboration error fails the tactic rather than closing
the goal with `sorry`, which is how `first` runs every alternative but its
last. -/
def attemptTactic (tactic : TSyntax `tactic) (recover : Bool) : TacticM Bool := keepWhen do
  if recover then
    evalTactic tactic
  else
    Term.withoutErrToSorry <| withoutRecover <| evalTactic tactic
  return true

/-- A listed term as a cut: an exact certificate, the integral or mass of a
finite representation, or a structural finite cut. A representation's source is
buildable by `rfl`, by a hypothesis, or, for an elimination chain of any length,
by `Elimination.source_buildable` over a replicated kernel. -/
def listedCut (rule : Term) : TacticM (TSyntax `tactic) := do
  let buildable ← `(tacticSeq| first
    | rfl
    | assumption
    | exact RePPL.Ag.Elimination.source_buildable _ _ rfl rfl fun _ member => by
        have same := List.eq_of_mem_replicate member
        subst same
        rfl)
  `(tactic| first
    | exact $rule
    | exact RePPL.Ag.FiniteRepresentation.integrate $rule _ (by first_order) (by $buildable)
    | exact RePPL.Ag.MassAnswer.ofIntegral
        (RePPL.Ag.FiniteRepresentation.integrate $rule _ (by first_order) (by $buildable))
    | exact RePPL.Ag.finiteCut _ _ _ $rule)

/-- The constant a listed term names, when it is an identifier. -/
def listedName? (rule : Term) : TacticM (Option Name) := do
  unless rule.raw.isIdent do
    return none
  try
    return some (← realizeGlobalConstNoOverload rule.raw)
  catch _ =>
    return none

/-- The first listed term that closes the main goal. A listed template is
applied as a template instead. -/
def deriveListed (rules : Array Term) : TacticM (Option Term) := do
  for rule in rules do
    if let some name ← listedName? rule then
      let template := isTemplate (← getEnv) name
      Ch.Reads.record `template.declaration name fun _ => if template then #[(name, 0)] else #[]
      if template then
        continue
    let name := if rule.raw.isIdent then rule.raw.getId
      else .mkSimple (toString rule.raw.prettyPrint)
    if let .done true ← Continuous.attemptCandidate (← getMainGoal) name
        (attemptTactic (← listedCut rule) false) then
      return some rule
  return none

/-- The templates `derive` tries at a goal: the listed ones registered under
its request, in the order listed, and the others registered there, with their
priorities. With `only`, just the listed ones. -/
def templateCandidates (rules : Array Term) (only : Bool) (site : Expr) :
    TacticM (Array Name × Array (Name × Nat)) := do
  let some key ← requestKey? site | return (#[], #[])
  let registered := templatesFor (← getEnv) key
  Ch.Reads.record `template key fun _ => registered
  if registered.isEmpty then
    return (#[], #[])
  let listed := (← rules.filterMapM listedName?).filter fun name =>
    registered.any (·.1 == name)
  if only then
    return (listed, #[])
  return (listed, registered.filter fun (name, _) => !listed.contains name)

/-- The error a plain `derive` raises when the goal determined several
registered templates of one priority and the policy left more than one. -/
def tieError (selection : Selection) : TacticM MessageData := do
  let subject ← selection.goal.withContext do
    addMessageContext m!"{← siteSubject selection.site}"
  let tied ← selection.tied.toList.mapM unresolveNameGlobal
  let names := MessageData.joinSep (tied.map fun name => m!"`{name}`") ", "
  let pins := MessageData.joinSep (tied.map fun name => m!"`derive using [{name}]`") " or "
  return m!"derive: the goal determined {names} at one priority, and each closes as \
    much as the others; {pins} pins one, or `@[template p]` orders them, at{indentD subject}"

/-- Run one template candidate under what remains of the run's search budget,
when that is less than what remains of the enclosing limit, and say whether it
was. `none` when the search budget has less than a thousand heartbeats left,
the least a candidate's budget counts. -/
def withSearchBudget {α : Type} (run : IO.Ref DeriveRun) (x : TacticM α) :
    TacticM (Option (α × Bool)) := do
  let limit := reppl.derive.searchHeartbeats.get (← getOptions) * 1000
  if limit == 0 then
    return some (← x, false)
  let context ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let shared := limit - (now - (← run.get).searchStart)
  if shared < 1000 then
    return none
  if context.maxHeartbeats != 0 &&
      context.maxHeartbeats - (now - context.initHeartbeats) ≤ shared then
    return some (← x, false)
  let value ← mapCoreM (fun x => withReader (fun context =>
    { context with initHeartbeats := now, maxHeartbeats := shared }) x) x
  return some (value, true)

/-- The first premise a template opened that its derivation left incomplete,
by its role, the last part of its tag, and its type as it reads before the
attempt is undone. `none` when every premise is complete. -/
def firstOpen (opened : Array MVarId) : MetaM (Option Obstruction) := do
  for premise in opened do
    unless (← instantiateMVars (.mvar premise)).hasExprMVar do
      continue
    let role := match ← premise.getTag with
      | .str _ role => Name.mkSimple role
      | tag => tag
    let type ← premise.withContext do
      addMessageContext m!"{← instantiateMVars (← premise.getType)}"
    return some (.premise role type)
  return none

/-- Whether a goal is a fold site whose body is derived on trial when the step
descends it: a named function's call site, or a site a registered rewrite does
not cover, where the rewrite's domain is reported beside a refusal. -/
def trialSite (goal : MVarId) (site : Expr) (only : Bool) : TacticM Bool := do
  let some (program, _, _, _) := Continuous.adevSite? site | return false
  let head ← Continuous.callHead? program
  if ← namedCall head then
    return true
  let some head := head | return false
  if only || (Continuous.summariesFor (← getEnv) .rewrite head).isEmpty then
    return false
  return !(← uncoveredRewrites goal).isEmpty

/-- The data premises a plan states at its chosen interpretation, each with the
transport that moves it from an equal index while keeping its data. The
transport's own type names the index it moves. -/
def chosenTransports : Array (Name × Name) := #[
  (``Problib.Measure.Kernel.RadonNikodymDerivative, ``Continuous.transportDerivative),
  (``Problib.Measure.Kernel.RadonNikodymDerivative, ``Continuous.transportReference),
  (``Continuous.DeliverableAt, ``Continuous.DeliverableAt.transport)]

/-- Move a data premise `goal`, headed `head`, through `transport` at the index
`equation` rewrites. A transport takes the premise at one index and an equation
`same : index = other`, and states it at `other`. Unifying its conclusion with
the goal names `other`, so no argument of the goal is read by position. The
result is the premise the transport starts from, or `none` when the
transport's index does not contain the rewritten term. A transport without
exactly one premise headed `head` and one equation is an error naming it. -/
def transportThrough? (goal : MVarId) (head transport : Name) (equation : Expr) :
    MetaM (Option MVarId) := do
  let function ← mkConstWithFreshMVarLevels transport
  let (arguments, _, conclusion) ← forallMetaTelescopeReducing (← inferType function)
  let premises ← arguments.filterM fun argument => return (← inferType argument).isAppOf head
  let equations ← arguments.filterM fun argument => return (← inferType argument).isEq
  let (#[premise], #[same]) := (premises, equations)
    | throwError "derive: the transport `{MessageData.ofConstName transport}` does not take \
        one premise at `{MessageData.ofConstName head}` and one equation"
  let saved ← saveState
  try
    let .done true ← Continuous.attemptCandidate goal transport
        (isDefEq conclusion (← instantiateMVars (← goal.getType)))
      | saved.restore
        return none
    let some (_, index, other) := (← instantiateMVars (← inferType same)).eq?
      | saved.restore
        return none
    let rewritten ← Abstraction.rewrite goal other equation
    unless ← isDefEq index rewritten.eNew do
      saved.restore
      return none
    let replacement ←
      mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← inferType premise))
    premise.mvarId!.assign replacement
    same.mvarId!.assign (← mkEqSymm rewritten.eqProof)
    goal.assign (← instantiateMVars (mkAppN function arguments))
    return some replacement.mvarId!
  catch _ =>
    saved.restore
    return none

/-- The certificates that keep the density of the certificate they move: the
transports above, a rewrite's, and a program read at an equal one. -/
def densityTransports : Array Name :=
  chosenTransports.map (·.2) ++ #[``Continuous.derivativeOfRewrite,
    ``Continuous.derivativeRetyped, ``Continuous.referenceRetyped]

/-- A later premise reads a field of an earlier one. Where the earlier premise
was moved by a transport, read the field through it: the transport keeps every
data field, so the premise states, matches, and is reported at the moved
premise's own field. A registered density certificate is read the same way, so
a density names the function its certificate states, which is the head its
realizer is registered at. Transports nest, so the reading repeats until it
reaches a premise that is neither. -/
def readThroughTransports (goal : MVarId) : MetaM MVarId := do
  let target ← instantiateMVars (← goal.getType)
  let certificates := (Continuous.summaries (← getEnv)).filterMap fun entry =>
    if entry.kind == .certificate then some entry.declName else none
  let readable := densityTransports ++ certificates
  unless Continuous.hasSubtermWhere (fun e => readable.any e.isAppOf) target do
    return goal
  let mut read := target
  for _ in [0:8] do
    let next ← Meta.transform read (post := fun e => do
      let .const name _ := e.getAppFn | return .continue
      let some info ← getProjectionFnInfo? name | return .continue
      let arguments := e.getAppArgs
      let some moved := arguments[info.numParams]? | return .continue
      unless readable.any moved.isAppOf do
        return .continue
      let some field ← Meta.project? moved info.i | return .continue
      return .done (mkAppN field (arguments.extract (info.numParams + 1) arguments.size)))
    if next == read then
      break
    read := next
  if read == target then
    return goal
  Continuous.setTarget goal read

/-- Whether `exposeAlong` can move a premise: a proposition, or data with a
registered transport. -/
def movable (goal : MVarId) : MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  return (← isProp target) || chosenTransports.any fun (head, _) => target.isAppOf head

/-- Move a premise from each occurrence of an index to an equal one, the
equation for each built by `equation`. A proposition is rewritten in place. A
data premise moves only through its registered transport, which keeps its
data: a cast would leave that data behind an equation later premises cannot
read through. `none` when the premise is neither, so no equation is built. -/
def exposeAlong (goal : MVarId) (occurrences : Array Expr) (equation : Expr → MetaM Expr) :
    MetaM (Option MVarId) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let transports := chosenTransports.filter fun (head, _) => target.isAppOf head
  let proposition ← isProp target
  if occurrences.isEmpty || !(← movable goal) then
    return none
  let mut current := goal
  for occurrence in occurrences do
    let equation ← equation occurrence
    if proposition then
      try
        let type ← instantiateMVars (← current.getType)
        let rewritten ← Abstraction.rewrite current type equation
        current ← current.replaceTargetEq rewritten.eNew rewritten.eqProof
      catch _ => pure ()
    else
      -- Each transport moves one index; an index without the occurrence
      -- is skipped.
      for (head, name) in transports do
        if let some moved ← transportThrough? current head name equation then
          current := moved
  return some current

/-- A plan states its later premises at the interpretation its `Nonempty` head
chose. Once that head holds an interpretation, rewrite the chosen kernel to
that interpretation's, so the premise reads, matches cuts, and is reported as
it would be at the interpretation itself. -/
def exposeChosen (goal : MVarId) : TacticM MVarId := goal.withContext do
  let goal ← readThroughTransports goal
  let target ← instantiateMVars (← goal.getType)
  -- The chosen interpretation's argument is a proof, which unification never
  -- reads, so each rewrite names its interpretation explicitly. For the same
  -- reason the proof's interpretation is read at its binder's index, not by
  -- unification: a proof matches any proof of its type.
  let arity (constant : Name) : MetaM Nat := do
    return (Ch.binderNames (← getConstInfo constant).type #[]).size
  let chosenArity ← arity ``Continuous.chosen
  let introArity ← arity ``Nonempty.intro
  let proof ← Continuous.argumentIndex ``Continuous.chosen `interpretations
  let witness ← Continuous.argumentIndex ``Nonempty.intro `val
  let occurrences := Continuous.subtermsWhere (fun e =>
      e.isAppOfArity ``Continuous.chosen chosenArity &&
        (e.getArg! proof).isAppOfArity ``Nonempty.intro introArity) false target
  let moved ← exposeAlong goal occurrences fun occurrence =>
    mkAppM ``Continuous.chosen_intro #[(occurrence.getArg! proof).getArg! witness]
  return moved.getD goal

/-- Whether a goal states a readiness, read at its head once its binders are
open: a guarded loop's (`Recur.Ready`, `Recur.Holds`, or a recursion's
`IsProbability`), or a `normalize`'s (`Continuous.isNormalizability`). -/
def statesReadiness (type : Expr) : MetaM Bool := do
  let type ← instantiateMVars type
  if ← Continuous.isNormalizability type then
    return true
  forallTelescope type fun _ body => do
    let body := body.consumeMData
    if body.isAppOf ``Ch.HigherOrder.Recur.Ready || body.isAppOf ``Ch.HigherOrder.Recur.Holds ||
        body.isAppOf ``Problib.Measure.Measure.IsProbability &&
          (body.find? (·.isAppOf ``Ch.HigherOrder.Recur.least)).isSome then
      return true
    return false

/-- The first-order kernels a premise reads, `FirstOrderInterpretation.kernel
⟨proof⟩`, where the plan's first premise has filled the proof: an open one is
that premise's hole, and is reported there. None when `exposeAlong` cannot move
the premise, or when it states a readiness, which the law side answers or
refuses and counts: moved, it would close uncounted. -/
def lawOccurrences (goal : MVarId) : MetaM (Array Expr) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  if !(← movable goal) || (← statesReadiness target) then
    return #[]
  let kernel := ``Ch.HigherOrder.FirstOrderInterpretation.kernel
  let arity := (Ch.binderNames (← getConstInfo kernel).type #[]).size
  let read := ``Ch.HigherOrder.FirstOrderInterpretation.mk
  let readArity := (Ch.binderNames (← getConstInfo read).type #[]).size
  return Continuous.subtermsWhere (fun e =>
      e.isAppOfArity kernel arity && e.appArg!.isAppOfArity read readArity &&
        !e.appArg!.appArg!.getAppFn.isMVar) false target

/-- Move a premise from each first-order kernel it reads to the kernel of the
solved interpretation given for it, equal by `kernel_ofInterpretation` and
proof irrelevance, so the kernel-side rules read it. This retires with the last
data rule stated at a kernel interpretation. -/
def exposeLaw (goal : MVarId) (interpretations : Array (Expr × Expr)) :
    MetaM (Option MVarId) := goal.withContext do
  let moved ← exposeAlong goal (interpretations.map (·.1)) fun occurrence => do
    let arguments := occurrence.getAppArgs
    let some (_, interpretation) := interpretations.find? (·.1 == occurrence)
      | throwError "derive: no interpretation is given for{indentExpr occurrence}"
    let equation ← mkAppM ``Ch.HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation
      #[interpretation]
    -- A derived interpretation may be typed at the program its rule restated,
    -- such as a named loop's body. Where a rewrite would not match the two,
    -- the premise reads the plan's program as written, so that its readers
    -- unfold the program's name in turn. Elsewhere it reads the derived type,
    -- whose spelling fixes indices that certificates and realizers unify with;
    -- stated at the plan's program there, a realizer leaves them open.
    let type ← mkAppM ``Ch.Semantics.Interpretation #[arguments[3]!, arguments[4]!, arguments[5]!]
    let read ← if ← withTransparency .instances (isDefEq (← inferType interpretation) type) then
        pure interpretation
      else
        mkExpectedTypeHint interpretation type
    mkExpectedTypeHint equation
      (← mkEq occurrence (← mkAppM ``Ch.Semantics.Interpretation.kernel #[read]))
  let some moved := moved | return none
  if moved == goal then
    return none
  return some moved

/-- An interpretation the context already holds for an interpretation goal: a
hypothesis of the goal's type, or the chosen interpretation of a `Nonempty`
one. A premise about a program that is a variable, such as an earlier target
in a chain, has no structure to reflect, and the caller's hypothesis is the
only interpretation there is. Matching is reducible, so the check is a
syntactic comparison per hypothesis. -/
def interpretationHypothesis? (goal : MVarId) : MetaM (Option Expr) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  -- A law-side goal is met by a hypothesis of its own type alone.
  let semantic ← Continuous.semanticHead? target
  if semantic.any fun head => head.side == .law && !head.kernel then
    for declaration in ← getLCtx do
      if !declaration.isImplementationDetail &&
          (← withReducible (isDefEq (← instantiateMVars declaration.type) target)) then
        return some declaration.toExpr
    return none
  -- Interpretation premises are headed by `Interpretation` or `Nonempty`.
  -- Avoid reducing a request's potentially large program index to reject it.
  unless target.isAppOf ``Ch.Semantics.Interpretation || target.isAppOf ``Nonempty do
    return none
  let wrapped := target.app1? ``Nonempty
  let inner := wrapped.getD target
  unless (← Continuous.semanticHead? (← whnfR inner)).any
      (fun head => head.side == .kernel && !head.kernel) do
    return none
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then
      continue
    let type ← instantiateMVars declaration.type
    if ← withReducible (isDefEq type target) then
      return some declaration.toExpr
    if wrapped.isNone then
      if let some held := (← whnfR type).app1? ``Nonempty then
        if ← withReducible (isDefEq held inner) then
          return some (← mkAppM ``Continuous.chosen #[declaration.toExpr])
  return none

mutual

/-- Take steps down every goal, as `repeat'` does, recording each step that
fires. A goal no step closes is left open. The run stops stepping after
`deriveStepBound` steps and leaves the goals it has not reached.

A step that descends a named function's call site, or a site past a rewrite
that does not cover it, derives the body here, in this run. If the body leaves a hole that refuses a node or a call, the run
undoes the body and its trace, keeps the call site as the hole, and records the
refusal. The steps the body took still count, so the count is the work done.

At each goal an interpretation the context holds goes first
(`interpretationHypothesis?`), then a registered s-finiteness witness for a
reference (`referenceFinite?`), then the listed terms, then the registered
templates the goal determines (`selectStrategy`), then `deriveStep`. Where
those answer nothing at a premise stated at its first-order kernel, the goal
moves to a derived kernel interpretation (`exposeLaw`), until the law side
closes data premises itself. -/
partial def deriveGoals (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goals : List MVarId) : TacticM (List MVarId) := do
  let mut open_ : Array MVarId := #[]
  for goal in goals do
    if ← goal.isAssigned then
      continue
    if (← run.get).abortAtHole && !open_.isEmpty then
      open_ := open_.push goal
      continue
    if (← run.get).steps ≥ deriveStepBound then
      open_ := open_.push goal
      continue
    run.modify fun state => { state with spent.steps := state.steps + 1 }
    let goal ← exposeChosen goal
    let site ← goal.withContext do instantiateMVars (← goal.getType)
    if let some held ← interpretationHypothesis? goal then
      goal.assign held
      run.modify fun state => { state with
        trace := state.trace.push
          { register := .construct, event := .closed, site, declaration := none } }
      continue
    if let some (witness, name) ← referenceFinite? goal then
      goal.assign witness
      run.modify fun state => { state with
        trace := state.trace.push
          { register := .construct, event := .closed, site, declaration := some name } }
      continue
    if let some kept ← keptSite? run site then
      if let some name ← keptInterpretation? kept then
        let value ← inlineKept (mkConst name)
        goal.assign value
        run.modify fun state => { state with
          reused := state.reused.push (value, name)
          trace := state.trace.push
            { register := .construct, event := .closed, site, declaration := some name } }
        continue
      run.modify fun state => { state with
        interpretations := state.interpretations.push (kept, goal) }
    let trial ← goal.withContext do trialSite goal site only
    let saved ← saveState
    let before ← run.get
    -- A premise at its first-order kernel that the law-side fold leaves open
    -- moves to a derived kernel interpretation. Everything the fold did is
    -- undone first, and the firing is traced.
    let fallback : TacticM (Option (List MVarId)) := do
      let now ← run.get
      let after ← saveState
      saved.restore
      carry run before
      let occurrences ← lawOccurrences goal
      unless occurrences.isEmpty do
        let register ← goal.withContext do registerOf site
        run.modify fun state => { state with
          trace := state.trace.push
            { register, event := .fallback .data, site,
              declaration := some ``Ch.HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation } }
        -- Each interpretation is derived and solved before the premise moves,
        -- so the move reads the solved term's type. One the fold leaves open
        -- refuses the move, and everything after the fold is undone, the
        -- steps aside.
        let mut interpretations := #[]
        let mut solved := true
        for occurrence in occurrences do
          let arguments := occurrence.getAppArgs
          let interpretation ← mkFreshExprSyntheticOpaqueMVar
            (← mkAppM ``Ch.Semantics.Interpretation #[arguments[3]!, arguments[4]!, arguments[5]!])
          let outer := (← run.get).abortAtHole
          run.modify fun state => { state with abortAtHole := true }
          let _ ← deriveGoals rules only run [interpretation.mvarId!]
          run.modify fun state => { state with abortAtHole := outer }
          let interpretation ← instantiateMVars interpretation
          if interpretation.hasExprMVar then
            solved := false
            break
          interpretations := interpretations.push (occurrence, interpretation)
        if solved then
          if let some moved ← exposeLaw goal interpretations then
            return some (← deriveGoals rules only run [moved])
        after.restore
        carry run now
        return none
      after.restore
      carry run now
      return none
    setGoals [goal]
    let listed ← deriveListed rules
    if listed.isNone then
      if let some below ← selectStrategy rules only run goal site then
        open_ := open_ ++ below.toArray
        continue
      if let some below ← citeCallee rules only run goal site then
        open_ := open_ ++ below.toArray
        continue
      setGoals [goal]
    let step ← if only then `(tactic| deriveStep only) else `(tactic| deriveStep)
    let fired ← match listed with
      | some rule => pure (some (some rule))
      | none => do pure (if ← attemptTactic step true then some none else none)
    match fired with
    | none =>
      if let some below ← fallback then
        open_ := open_ ++ below.toArray
      else
        open_ := open_.push goal
    | some listed =>
        let subgoals ← getGoals
        let value ← instantiateMVars (.mvar goal)
        let listedName ← listed.mapM listedName?
        let entries ← goal.withContext do stepEntries site value listedName
        run.modify fun state => { state with
          trace := state.trace ++ entries
          fired := match listed with
            | some rule => if state.fired.contains rule then state.fired else state.fired.push rule
            | none => state.fired }
        let below ← deriveGoals rules only run subgoals
        unless below.isEmpty do
          if let some rest ← fallback then
            open_ := open_ ++ rest.toArray
            continue
        if trial && value.isAppOf ``PSum.inr then
          if let some refusal ← below.findSomeM? fun hole => holeRefusal? hole then
            saved.restore
            carry run { before with refusals := before.refusals.push (goal, refusal) }
            open_ := open_.push goal
            continue
        open_ := open_ ++ below.toArray
  return open_.toList

/-- Answer a call of a named program that has no registered fact from a fact
of its own (`calleeSite?`): the one this file already derived, or one a nested
run proves here, kept as an auxiliary theorem with the declarations its
derivation named (`Continuous.calleeFacts`). The premises the citation opens go
on in this run. A nested run is one transaction: if it leaves a hole, fails,
or its fact does not apply at the call, the saved state comes back, with every
theorem, fact and trace entry the attempt added, and the callee is refused for
the rest of the run. What the attempt spent stays spent. -/
partial def citeCallee (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr) : TacticM (Option (List MVarId)) := do
  if only then
    return none
  let some (program, callee) ← goal.withContext (calleeSite? site) | return none
  let cite (fact : Continuous.CalleeFact) : TacticM Bool := do
    setGoals [goal]
    unless ← goal.withContext
        (closeRegisteredInterpretable program (some #[fact.aux])) do
      return false
    run.modify fun state => { state with
      trace := state.trace.push
        { register := .prf, event := .closed, site, declaration := some fact.aux } }
    return true
  if let some fact := Continuous.calleeFact? (← getEnv) callee then
    unless ← cite fact do
      return none
    return some (← deriveGoals rules only run (← getGoals))
  let spent := (← run.get).spent
  if spent.refused.contains callee || spent.active.contains callee ||
      spent.steps ≥ deriveStepBound then
    return none
  let saved ← saveState
  let before ← run.get
  run.modify fun state => { state with
    abortAtHole := true
    spent := { spent with
      steps := spent.steps + 1, nested := spent.nested + 1, active := spent.active.push callee } }
  let cited ← try
      let nested ← withLCtx {} {} do
        mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Ch.HigherOrder.Interpretable #[callee])
      let holes ← deriveGoals #[] only run [nested.mvarId!]
      let value ← instantiateMVars nested
      if !holes.isEmpty || value.hasExprMVar || value.hasLevelParam then
        pure false
      else
        let now ← run.get
        let record := (now.trace.extract before.trace.size now.trace.size).filterMap
          fun (entry : TraceEntry) => entry.declaration
        let aux ← mkAuxLemma [] (← instantiateMVars (← inferType nested)) value
          (kind? := `_callee) (cache := false)
        modifyEnv (Continuous.calleeFacts.modifyState · (·.push { callee, aux, record }))
        run.modify fun state => { state with
          abortAtHole := before.abortAtHole
          interpretations := before.interpretations, reused := before.reused }
        cite { callee, aux, record }
    catch _ => pure false
    finally run.modify fun state => { state with
      spent.active := state.spent.active.erase callee }
  if cited then
    return some (← deriveGoals rules only run (← getGoals))
  saved.restore
  carry run before
  run.modify fun state => { state with spent.refused := state.spent.refused.push callee }
  return none

/-- Apply a template at a goal and derive the premises it opens, returning
those premises and the goals left open. The run's trace records the
application. -/
partial def deriveTemplate (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr) (template : Name) :
    TacticM (Array MVarId × List MVarId) := do
  let head ← mkConstWithFreshMVarLevels template
  -- The probe applied it, so only a budget can fail the application now, and
  -- `try` passes a budget on. Anything else is a defect, and is reported.
  let application ← try applyTemplate goal head (← templateName head)
    catch error => throwError "derive: `{template}` failed to apply after its probe \
      applied it: {error.toMessageData}"
  run.modify fun state => { state with
    trace := state.trace.push
      { register := .ans, event := .cut, site, declaration := some template } }
  -- `derive` fills no optional hole: a caller names what it wants there.
  let (_, empty) ← resolveOptional application
  let opened ← application.opened.filterM fun premise =>
    return !(← premise.isAssigned) && !empty.contains premise
  return (opened, ← deriveGoals rules only run opened.toList)

/-- Select a registered template at a goal and derive the premises it opens.

The candidates are probed first. One for another source shape is no attempt,
and one whose parameters only a caller supplies is recorded and not derived.
Only a candidate whose premises leave no open goal counts: one that leaves
even a proposition is undone and its first open premise recorded, and
`cut_with` takes it with its premises open. When a listed candidate matches,
the listed ones are tried, in the order listed, the first that closes is kept,
and no registered one is tried at the goal: the list pins it. Otherwise the
registered ones are grouped by rank and the groups tried highest first. Within a group every determined candidate is derived and undone, under
its own budget and the run's search budget. When more than one closes the
first is kept and the tie recorded, which a plain `derive` rejects. The steps
a candidate took still count.

In `strict` mode only the first group the goal matched is tried. When no
candidate there closes, the goal is left as it is, without a structural step:
that would be another strategy too. When the search budget runs out, every
candidate not yet tried is recorded as stopped by it, and the search ends. -/
partial def selectStrategy (rules : Array Term) (only : Bool) (run : IO.Ref DeriveRun)
    (goal : MVarId) (site : Expr) : TacticM (Option (List MVarId)) := do
  let (listed, registered) ← goal.withContext do templateCandidates rules only site
  let strict := (← run.get).mode == .strict
  let probe (template : Name) (rank : Nat) : TacticM (Option Attempt) := do
    let some parameters ← probeTemplate goal template | return none
    if parameters.isEmpty then
      return some { template, rank }
    return some { template, rank, obstruction := some (.parameters parameters) }
  let listed ← listed.filterMapM (probe · 0)
  -- A listed template that matches pins the goal: no registered one is tried.
  let registered ← if !listed.isEmpty then pure #[] else
    registered.filterMapM fun (template, rank) => probe template rank
  let ranks := registered.foldl (init := #[]) fun ranks attempt =>
    if ranks.contains attempt.rank then ranks else ranks.push attempt.rank
  let tiers := (if listed.isEmpty then #[] else #[listed]) ++
    (ranks.qsort (· > ·)).map fun rank => registered.filter (·.rank == rank)
  let mut attempts := listed ++ registered
  -- An attempt's obstruction, once it has one, replaces its probe's.
  let obstruct (attempts : Array Attempt) (template : Name) (obstruction : Option Obstruction) :=
    attempts.map fun attempt =>
      if attempt.template == template then { attempt with obstruction } else attempt
  let mut exhausted := false
  let mut index := 0
  for tier in if strict then tiers.extract 0 1 else tiers do
    let first := index == 0 && !listed.isEmpty
    index := index + 1
    let saved ← saveState
    let before ← run.get
    let mut closed : Array (Name × Tactic.SavedState × DeriveRun) := #[]
    for candidate in tier do
      if candidate.obstruction.isSome then
        continue
      if exhausted then
        attempts := obstruct attempts candidate.template (some (.budget none true))
        continue
      carry run before
      -- Two bounds: the whole derivation takes at most half of what remains of
      -- the enclosing limit, with the option at 0, and the option's cap binds
      -- each unification inside it, as before. The cap over the whole left the
      -- density holes of Tests/TemplatePCleanAlphabet and
      -- Tests/Defects/PCleanPitmanYorScore open.
      let cap := Continuous.reppl.derive.candidateHeartbeats.get (← getOptions)
      let some (result, shared) ← withSearchBudget run <|
          withOptions (Continuous.reppl.derive.candidateHeartbeats.set · 0) <|
            Continuous.attemptCandidate goal candidate.template <|
              withOptions (Continuous.reppl.derive.candidateHeartbeats.set · cap) <|
                deriveTemplate rules only run goal site candidate.template
        | exhausted := true
          attempts := obstruct attempts candidate.template (some (.budget none true))
          continue
      match result with
      | .timedOut limit =>
          attempts := obstruct attempts candidate.template (some (.budget limit shared))
      | .done (opened, below) =>
          attempts := obstruct attempts candidate.template (← firstOpen opened)
          -- A goal a later sibling's step assigned is no longer open.
          let left ← below.filterM fun hole => do
            return !(← hole.isAssigned) || (← instantiateMVars (.mvar hole)).hasExprMVar
          if left.isEmpty then
            closed := closed.push (candidate.template, ← saveState, ← run.get)
      saved.restore
      if first && !closed.isEmpty then
        break
    let some (template, after, state) := closed[0]? | do
      carry run before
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
    return some []
  unless attempts.isEmpty do
    run.modify fun state => { state with
      selections := state.selections.push { goal, site, attempts } }
  return if strict && !tiers.isEmpty then some [goal] else none

end

/-- Run `derive` on every goal. The goals left open replace the goals, and each
adds a hole entry to the trace. In a declaration that will be compiled, an
answer goal whose derived answer is complete and continuous is refused
(`RePPL/Ag/Derive/Reexhibit.lean`), and the refusal leaves the goals as they
were.

With `keep`, an automatic run outside a compiled declaration keeps the
interpretations it derives at names (`keepInterpretations`), and closes an
interpretation goal an earlier request kept by its name. -/
def runDerive (rules : Array Term) (only : Bool) (keep : Bool := false)
    (mode : Mode := .soft) : TacticM DeriveRun := do
  let declaration ← Term.getDeclName?
  let keep := keep && !only && declaration.isSome && !(← compiledHere)
  let run ← IO.mkRef ({ keep, mode, searchStart := ← IO.getNumHeartbeats } : DeriveRun)
  let before ← saveState
  -- An answer about a source that consumed premises through its inner values
  -- carries them: each such root is closed through a fresh goal of its type.
  setGoals (← (← getGoals).mapM fun goal => Continuous.withInnerLedgerGoal goal)
  let roots ← getGoals
  -- A goal left open can be assigned by a later sibling's step, as a value is
  -- when the law that names it closes. It stays a hole unless that assignment
  -- is closed.
  let (open_, timeouts) ← Continuous.recordingTimeouts
    (Continuous.scopingOccurrences (deriveGoals rules only run roots))
  run.modify fun state => { state with timeouts }
  if ← compiledHere then
    for root in roots do
      root.withContext do
        unless (← whnfR (← instantiateMVars (← root.getType))).isAppOf ``Answer do
          return
        let answer ← instantiateMVars (.mvar root)
        if answer.hasExprMVar then
          return
        if let some constant ← continuousConstant? answer then
          before.restore
          throwError (continuousRefusal constant)
  if let (true, some declaration) := (keep, declaration) then
    keepInterpretations run declaration roots
  let holes ← open_.filterM fun hole => do
    unless ← hole.isAssigned do
      return true
    return (← instantiateMVars (.mvar hole)).hasExprMVar
  setGoals holes
  for hole in holes do
    let site ← hole.withContext do instantiateMVars (← hole.getType)
    let register ← hole.withContext do registerOf site
    run.modify fun state => { state with
      trace := state.trace.push { register, event := .hole, site, declaration := none } }
  let state ← run.get
  try Production.checkDerive state.trace (← state.fired.mapM listedName?)
  catch error => before.restore; throw error
  return state

/-- The registered cut declarations of a trace, in order and without repeats. -/
def cutDeclarations (trace : Array TraceEntry) : Array Name :=
  trace.foldl (init := #[]) fun names entry =>
    match entry.event, entry.declaration with
    | .cut, some name => if names.contains name then names else names.push name
    | _, _ => names

/-- Why a density certificate left open inside an answer has no rule, in one
line: no certificate is registered at the head of the program it
differentiates, or none registered there applies to it against its reference.
A closed program by name with no certificate of its own was read through, so
the line names the head of its body. Any other hole has no refusal. -/
def densityRefusal? (hole : MVarId) : MetaM (Option MessageData) := hole.withContext do
  let site ← instantiateMVars (← hole.getType)
  unless site.isAppOf ``Problib.Measure.Kernel.RadonNikodymDerivative do
    return none
  let subject ← spelledSubject site
  if subject == site then
    return none
  let some head ← Continuous.callHead? subject | return none
  let certificates := Continuous.summariesFor (← getEnv) .certificate head
  let name := MessageData.ofConstName head
  if certificates.isEmpty then
    return some m!"derive: no density rule is registered for `{name}`"
  let shown := certificates.toList.map fun entry => m!"`{MessageData.ofConstName entry.declName}`"
  let reference := (← Ch.argumentNamed? ``Problib.Measure.Kernel.RadonNikodymDerivative
    `reference site).getD site
  return some m!"derive: no density rule registered for `{name}` \
    ({MessageData.joinSep shown ", "}) applies to this program against{indentExpr reference}"

/-- One line for each goal whose kept template ranks below a template the run
tried there first, naming the first of those and why it did not answer. -/
def logFallbacks (selections : Array Selection) : TacticM Unit := do
  for selection in selections do
    let some kept := selection.kept | continue
    let some rank := (selection.attempts.find? (·.template == kept)).map (·.rank) | continue
    let some passed := selection.attempts.find? fun attempt =>
      selection.passedOver attempt && attempt.tried
      | continue
    let some line ← passed.line | continue
    let subject ← selection.goal.withContext do
      addMessageContext m!"{← siteSubject selection.site}"
    logInfo m!"derive: `{← unresolveNameGlobal kept}` (rank {rank}) answered after {line} \
      (rank {passed.rank}); `derive?` shows the report, at{indentD subject}"

/-- Take every available step and leave what no step closes as goals. On an
answer goal, a density certificate no rule closes is refused in one line
instead: the answer's other holes wait on it and say nothing more. A goal
answered by a template ranked below one tried there first is logged. -/
elab_rules : tactic
  | `(tactic| derive $[only%$only]? $[using [$rules,*]]?) => do
    let rules := match rules with
      | some rules => rules.getElems
      | none => #[]
    let answers ← (← getGoals).anyM fun root => root.withContext do
      return (← whnfR (← instantiateMVars (← root.getType))).isAppOf ``Answer
    let run ← runDerive rules only.isSome (keep := true)
    if let some selection := run.selections.find? (!·.tied.isEmpty) then
      throwError (← tieError selection)
    logFallbacks run.selections
    if answers then
      for hole in ← getGoals do
        if let some refusal ← densityRefusal? hole then
          throwError refusal

/-- `derive!` runs `derive` strictly: at every goal of the run, its
subordinate requests included, only the first rank of templates the goal
matched is tried, and only a template that closes counts. It fails when such a
goal kept none. A goal no template matched is stepped as by `derive`. -/
syntax (name := deriveStrict) "derive!" (&" only")? (" using " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| derive! $[only%$only]? $[using [$rules,*]]?) => do
    let rules := match rules with
      | some rules => rules.getElems
      | none => #[]
    let run ← runDerive rules only.isSome (keep := true) (mode := .strict)
    if let some selection := run.selections.find? (!·.tied.isEmpty) then
      throwError (← tieError selection)
    if let some selection := run.selections.find? (·.kept.isNone) then
      throwError m!"derive!: no template of the first rank the goal matched closes it\
        {← renderSelections #[selection]}"

/-- `derive?` runs `derive`, checks its trace against the term it built, and
prints the trace, a `derive using [...]` that reproduces the run, and a report
on each hole it leaves. -/
syntax (name := deriveQuery) "derive?" (&" only")? (" using " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| derive?%$token $[only%$only]? $[using [$rules,*]]?) => do
    let listed := match rules with
      | some rules => rules.getElems
      | none => #[]
    let roots ← getGoals
    let run ← runDerive listed only.isSome
    let holes ← getGoals
    -- The trace names only constants of the term, which the kernel checks. A
    -- callee fact the term cites carries its own proof's constants.
    let env ← getEnv
    let mut used : NameSet := {}
    for root in roots do
      used := Continuous.constantsThrough env (Continuous.calleeRecord? env · |>.isSome)
        (← instantiateMVars (.mvar root)) used
    for entry in run.trace do
      if let some name := entry.declaration then
        unless used.contains name do
          throwError "derive?: the trace names `{name}`, which the derived term does not use"
    -- The registered cuts, then the listed terms that fired, as `using` terms.
    let listedNames ← run.fired.filterMapM listedName?
    let mut terms : Array Term := #[]
    for name in cutDeclarations run.trace do
      unless listedNames.contains name do
        terms := terms.push (mkIdent (← unresolveNameGlobal name))
    terms := terms ++ run.fired
    let suggestion ← if terms.isEmpty then
        if only.isSome then `(tactic| derive only) else `(tactic| derive)
      else if only.isSome then `(tactic| derive only using [$terms,*])
      else `(tactic| derive using [$terms,*])
    Lean.Meta.Tactic.TryThis.addSuggestion token suggestion
    let trace ← renderTrace (run.trace.filter (·.event != .hole))
    let steps := if run.steps == 1 then "1 step" else s!"{run.steps} steps"
    -- Every candidate that timed out, and at a hole, those tried there. A
    -- normalizability hole's own explanation already lists its lemmas'.
    let mut timedOut := if run.timeouts.isEmpty then m!"" else m!"\ntimed out:"
    for timeout in run.timeouts do
      let subject ← withLCtx timeout.context #[] do
        addMessageContext m!"{← siteSubject timeout.site}"
      timedOut := m!"{timedOut}\n\
        {Continuous.timeoutLine timeout.declaration timeout.limit} at {subject}"
    -- The registered templates the run did not apply for want of a parameter,
    -- and the goals where the registration order chose among several.
    let templates ← renderSelections run.selections
    let explain (hole : MVarId) : TacticM MessageData := do
      let explanation ← match ← adevHoleExplanation run.refusals hole with
        | some explanation => pure explanation
        | none =>
        match ← deliveryHoleExplanation hole with
        | some explanation => pure explanation
        | none =>
        match ← answerHoleExplanation hole with
        | some explanation => pure explanation
        | none => holeExplanation hole
      if ← hole.withContext do Continuous.isNormalizability (← hole.getType) then
        return explanation
      return run.timeouts.foldl (init := explanation) fun lines timeout =>
        if timeout.goal == hole then m!"{lines}\n{Continuous.timeoutLine timeout.declaration timeout.limit}"
        else lines
    logInfoAt token
      m!"derive? took {steps}\ntrace:\n{trace}\n\
        {← renderHoles holes fun hole => some <$> explain hole}{timedOut}{templates}"

/-- Counting measure on the naturals is s-finite. -/
noncomputable def countingSFinite : Problib.Measure.Measure.SFinite Problib.Measure.Measure.counting :=
  Problib.Measure.Measure.countingSigmaFinite.toSFinite

attribute [reference_finite] Problib.Measure.Real.volumeSFinite countingSFinite

/-! ### Applying a template

`cut_with t (name := value)*` applies a template through `applyTemplate`
(`RePPL/Ag/Derive/Template.lean`) and then runs `derive` on each goal it opened
that is a request or an interpretation and whose type mentions no open goal. A
premise may ask another request of another program than the goal; `derive`
answers it as it would at the root. The holes `derive` leaves in a premise are
tagged under the premise. `cut_with?` does the same and prints what it did.

Four more steps make a template read as a user writes it.

- **Hole binders.** A goal that is a family, such as a hole stated at every
  input and every earlier target, has its binders introduced first. A
  hypothesis among them, such as the earlier target's interpretation, is there
  for `derive` to use.
- **Lifts.** When the template does not match the goal, a registered template
  that the goal determines may: `keepBlockWeighted` at a keep-block step. If
  the named template then matches one of that template's premises, it applies
  there. Two lifts that both work are an error that names them.
- **Arms.** The `case` arms written directly after `cut_with`, at its column,
  belong to it. A goal an arm names is left to the arm rather than derived.
  An arm runs once `derive` has nothing ready, and a goal its arm fills is
  then derived where it waited on it. A hole both named and claimed by an arm
  is refused.
- **Optional holes.** A binder of type `OptionalHole T` opens a goal for its
  value. When no named value or arm fills it, the binder is `none`.
- **Named calls.** A template call named for a request hole,
  `(next := exactBlock)`, runs as a nested `cut_with` at that hole's goal. A
  tactic block named for a request or optional hole, `(next := by …)`, runs at
  its goal after `derive`, where an arm would.
- **Refusal.** A hole still open after the named values, the defaults, `derive`
  and the arms fails a plain `cut_with`, with each hole's type and why `derive`
  did not answer it. `cut_with?` leaves such holes as goals. -/

/-- `cut_with t (name := value)*` applies the template `t` to the main goal,
fills the named binders, opens every other open binder as a goal named
`<template>.<binder>`, and runs `derive` on the request goals. A template call
named for a request hole runs as a nested `cut_with` there, and a tactic block
named for one runs there after `derive`. The `case` arms
that follow it at its column are its own: `derive` leaves their goals to them,
and an optional hole nothing fills is `none`. A hole left open is refused. -/
syntax (name := cutWith) "cut_with " term:max (ppSpace cutArgument)*
  (ppLine colGe Lean.Parser.Tactic.case)* : tactic

/-- `cut_with?` runs `cut_with` and prints the template, the parameters it
filled and the goal determined, and each goal it opened with what `derive` did
there. It leaves open holes as goals instead of refusing them, and suggests the
call in named form, with each arm that fills a hole as a named argument: the
plain call when no hole stays open, and `cut_with?` otherwise. -/
syntax (name := cutWithQuery) "cut_with? " term:max (ppSpace cutArgument)*
  (ppLine colGe Lean.Parser.Tactic.case)* : tactic

/-- One goal `cut_with` opened and what became of it. -/
structure CutGoal where
  tag : Name
  /-- The run `derive` took there, when it ran. -/
  run : Option DeriveRun
  /-- What the goal left open: itself when `derive` did not run. -/
  left : List MVarId
  /-- Why `derive` did not run. -/
  skipped : Option MessageData := none
  /-- Whether the goal is an optional hole's value. -/
  optional : Bool := false
  /-- The goal whose context the trace is read in, when `derive` ran under the
  binders of a family. -/
  scope : Option MVarId := none

/-- A goal `cut_with` left for the caller, and why. -/
def CutGoal.skip (tag : Name) (goal : MVarId) (reason : MessageData) : CutGoal :=
  { tag := tag, run := none, left := [goal], skipped := some reason }

/-- The tags the `case` arms of a `cut_with` name. -/
def armTags (arms : Array Syntax) : Array Name :=
  arms.flatMap fun arm => arm[1].getSepArgs.filterMap fun argument =>
    let binder := argument[0]
    let binder := if binder.isIdent then binder else binder[0]
    if binder.isIdent then some binder.getId.eraseMacroScopes else none

/-- Whether an arm names a goal's tag, as `case` finds it: the whole tag or a
suffix of it. -/
def armNames (tags : Array Name) (tag : Name) : Bool :=
  let tag := tag.eraseMacroScopes
  tags.any fun arm => arm == tag || arm.isSuffixOf tag

/-- The `derive` that `cut_with` runs at a goal it opened, as syntax with no
position. `cut_with` records each run as a tactic step of its own, so a tool
that replays a proof sees which goals `derive` answered and what it left. The
editor's goal view reads only steps with positions, so it does not change. -/
def cutDeriveStep : Syntax :=
  .node .none ``RePPL.Ag.derive #[mkAtom "derive", mkNullNode, mkNullNode]

/-- Why `derive` does not run at a goal `cut_with` opened, if it does not: the
goal is a parameter, its type mentions an open goal, or it is not a request. -/
def cutSkip? (application : TemplateApplication) (goal : MVarId) :
    TacticM (Option MessageData) := do
  let type ← instantiateMVars (← goal.getType)
  let role := (← goal.getTag).componentsRev.headD .anonymous
  if application.parameters.contains role then
    return some <| match type.getOptParamDefault? with
      | some value => m!"a parameter, which only the caller supplies; its default \
          `{value}` is not applied"
      | none => m!"a parameter, which only the caller supplies"
  if type.hasExprMVar then
    return some m!"its type mentions an open goal"
  unless ← goal.withContext (cutDerivable type) do
    return some m!"not a request, so `derive` does not run"
  return none

/-- Run `derive` at one goal `cut_with` opened, or report why it does not run.
`none` when the goal is already closed. -/
def deriveCutGoal (application : TemplateApplication) (goal : MVarId) (keep : Bool) :
    TacticM (Option CutGoal) := do
  if ← goal.isAssigned then
    return none
  let tag ← goal.getTag
  if let some reason ← cutSkip? application goal then
    return some (CutGoal.skip tag goal reason)
  let type ← instantiateMVars (← goal.getType)
  -- A family of interpretations is derived at a generic value of its index.
  let family ← goal.withContext (interpretationFamily type)
  let target ← if family then do
      let (_, inner) ← goal.intros
      exposeNonempty inner
    else
      pure goal
  setGoals [target]
  let run ← withTacticInfoContext cutDeriveStep (runDerive #[] false keep)
  let mut left := []
  for hole in ← getGoals do
    unless ← hole.isAssigned do
      hole.setTag (holeTag tag (← hole.getTag))
      left := left ++ [hole]
  return some
    { tag := tag, run := some run, left := left, scope := if family then some target else none }

/-- The binder names of a goal that is a family, read through reducible
definitions. -/
partial def holeBinders (type : Expr) : MetaM (Array Name) := do
  match ← whnfR type with
  | .forallE name domain body info =>
      withLocalDecl name info domain fun point => do
        return #[name] ++ (← holeBinders (body.instantiate1 point))
  | _ => return #[]

/-- A lift the named template applied beneath: the registered template that
matched the goal, the premise the named one answered, and the lift's own
application. -/
structure CutLift where
  template : Name
  premise : Name
  application : TemplateApplication

/-- Apply the lift `lift` at `goal` and the named template at one of its
request premises. `none`, with the state restored, when the goal does not
determine the lift or no premise takes the named template. -/
def liftAt? (goal : MVarId) (lift : Name) (head : Expr) (name : Name)
    (named : Array (Ident × Term)) : TacticM (Option (TemplateApplication × CutLift)) := do
  let saved ← saveState
  let some parameters ← probeTemplate goal lift | return none
  unless parameters.isEmpty do
    return none
  try
    let liftHead ← mkConstWithFreshMVarLevels lift
    let liftApplication ← applyTemplate goal liftHead (← templateName liftHead)
    for premise in liftApplication.opened do
      if ← premise.isAssigned then
        continue
      let request ← premise.withContext do cutDerivable (← instantiateMVars (← premise.getType))
      unless request do
        continue
      let attempt ← saveState
      try
        let application ← premise.withContext (applyTemplate premise head name named)
        let role := (← premise.getTag).componentsRev.headD .anonymous
        return some (application, { template := lift, premise := role, application := liftApplication })
      catch _ =>
        attempt.restore
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Apply the named template at the goal, or beneath the one lift that the goal
determines and whose premise the named template matches. When neither applies,
the named template's own failure is the error. -/
def applyOrLift (goal : MVarId) (head : Expr) (name : Name) (named : Array (Ident × Term)) :
    TacticM (TemplateApplication × Option CutLift) := do
  try
    return (← applyTemplate goal head name named, none)
  catch error =>
    let some key ← goal.withContext do requestKey? (← instantiateMVars (← goal.getType))
      | throw error
    let mut found : Array (Name × Nat × Tactic.SavedState × TemplateApplication × CutLift) := #[]
    let saved ← saveState
    let registered := templatesFor (← getEnv) key
    Ch.Reads.record `template key fun _ => registered
    for (lift, priority) in registered do
      if let some (application, cut) ← goal.withContext (liftAt? goal lift head name named) then
        found := found.push (lift, priority, ← saveState, application, cut)
        saved.restore
    let some best := found.map (·.2.1) |>.max? | throw error
    let top := found.filter (·.2.1 == best)
    if top.size > 1 then
      throwError "cut_with: `{name}` applies beneath more than one lift of equal priority, \
        {top.toList.map (·.1)}"
    let some (_, _, after, application, cut) := top[0]? | throw error
    after.restore
    return (application, some cut)

/-- What one `cut_with` did. -/
structure CutRun where
  /-- The hole binders it introduced. -/
  introduced : Array Name := #[]
  application : TemplateApplication
  reports : Array CutGoal
  /-- The lift the template applied beneath, with the lift's goals. -/
  lift : Option (CutLift × Array CutGoal) := none
  /-- Each optional hole's role, and whether it was filled. -/
  optional : Array (Name × Bool) := #[]
  /-- The cuts run at the holes a template call filled, by role. -/
  nested : Array (Name × CutRun) := #[]
  /-- The goals it opened that no arm, default or `derive` closed. -/
  left : List MVarId := []
  /-- The goals a tactic block named for a hole left. -/
  blockLeft : List MVarId := []

/-- Every goal report of a cut and of the cuts nested in it. -/
partial def CutRun.allReports (cut : CutRun) : Array CutGoal :=
  cut.reports ++ ((cut.lift.map (·.2)).getD #[]) ++ cut.nested.flatMap (·.2.allReports)

/-- The path of a hole under the template that opened it: its tag past the
template's name, as `next` or `next.exactBlock.mass`. -/
def holePath (template tag : Name) : Name :=
  let last := template.componentsRev.headD template
  let reversed := tag.eraseMacroScopes.componentsRev
  match reversed.findIdx? (· == last) with
  | some index => (reversed.take index).foldr (fun part path => path ++ part) .anonymous
  | none => tag.eraseMacroScopes

/-- Refuse a hole that is named and also claimed by an attached `case` arm:
whichever runs second would find its goal taken. -/
def refuseClaimedTwice (template : Name) (named : Array (Ident × Term)) (arms : Array Syntax) :
    TacticM Unit := do
  for tag in armTags arms do
    let role := holePath template tag
    if let some (parameter, _) := named.find? (·.1.getId.eraseMacroScopes == role) then
      throwErrorAt parameter "cut_with: `{role}` is filled by name and by a `case` arm; \
        keep one"

/-- One step of a `cut_with` run at the goals it opened. -/
inductive CutItem where
  /-- `derive` at an opened goal. -/
  | derive (goal : MVarId)
  /-- The template call named for a hole, run as a nested `cut_with` there. -/
  | call (role : Name) (goal : MVarId) (value : Term)
  /-- The tactic block named for a hole, run at its goal where an arm would. -/
  | block (role : Name) (goal : MVarId) (value : Term)
  /-- An attached `case` arm, with the goal its tag names when it names one. -/
  | arm (arm : Syntax) (goal : Option MVarId)
  deriving Inhabited

/-- The goal an item runs at, when it has one. -/
def CutItem.goal? : CutItem → Option MVarId
  | .derive goal | .call _ goal _ | .block _ goal _ => some goal
  | .arm _ goal => goal

/-- Whether an item fills a hole as the caller wrote it, and so runs where an
arm ran: once nothing else is ready. -/
def CutItem.fills : CutItem → Bool
  | .block .. | .arm .. => true
  | _ => false

/-- Whether an item is ready: its goal is closed, or its type mentions none of
the cut's own open goals, `owned`. An arm that names no goal is never ready. -/
def CutItem.ready (owned : Array MVarId) (item : CutItem) : MetaM Bool := do
  let some goal := item.goal? | return false
  if ← goal.isAssigned then
    return true
  let type ← instantiateMVars (← goal.getType)
  return (type.find? fun part => part.isMVar && owned.contains part.mvarId!).isNone

/-- Apply a template at the main goal and settle the goals it opened, each
once, dependencies first. A goal is ready once its type mentions none of the
cut's open goals. Each step takes the first ready `derive` or named call in
the goals' order; failing that, the first ready named block or arm, in the
order of the goals they fill; failing that, the first block or arm left, ready
or not, as an arm always ran at its goal. An item runs once and leaves the list, so the run ends after at
most one step per goal and arm, when no item is left or none can run. A goal
still waiting is reported, and the optional holes are then settled. The goals
left replace the main goal. A failure in a named call names its hole. -/
partial def runCutWith (template : Term) (named : Array (Ident × Term)) (arms : Array Syntax)
    (keep : Bool := false) : TacticM CutRun := do
  let reserved := armTags arms
  let start ← getMainGoal
  let binders ← start.withContext do holeBinders (← instantiateMVars (← start.getType))
  unless binders.isEmpty do
    let (_, inside) ← start.introN binders.size
    replaceMainGoal [inside]
  let rest := (← getGoals).tail
  let (application, lift) ← withMainContext do
    let (head, name) ← match ← Production.templateConstant? template with
      | some head => pure (head, ← templateName head)
      | none => templateHead template
    let goal ← getMainGoal
    let (application, lift) ← applyOrLift goal head name named
    Production.checkCut goal (application :: (lift.map (·.application)).toList)
    return (application, lift)
  refuseClaimedTwice application.template named arms
  let liftApplication := (lift.map (·.application)).getD application
  let liftOpened := (lift.map (·.application.opened)).getD #[]
  let opened := liftOpened ++ application.opened
  let owned := opened ++ application.optional.map (·.2.1)
  -- Each opened goal's slot holds the goals that stand for it now.
  let mut slots : Array (List MVarId) := opened.map ([·])
  let mut reports : Array (Nat × CutGoal) := #[]
  let mut items : Array (Nat × CutItem) := #[]
  for slot in [0:opened.size] do
    let goal := opened[slot]!
    let owner := if slot < liftOpened.size then liftApplication else application
    if ← goal.isAssigned then
      slots := slots.set! slot []
      continue
    let tag ← goal.getTag
    if let some (role, _, value) := owner.deferred.find? (·.2.1 == goal) then
      items := items.push (slot, if tacticValue value then .block role goal value
        else .call role goal value)
      continue
    if owner.optional.any (·.2.2 == goal) then
      reports := reports.push (slot, { CutGoal.skip tag goal m!"an optional hole" with
        optional := true })
      continue
    if owner.parameters.contains (tag.componentsRev.headD .anonymous) ||
        armNames reserved tag then
      let reason := (← cutSkip? owner goal).getD m!"left to its `case`"
      reports := reports.push (slot, CutGoal.skip tag goal reason)
      continue
    items := items.push (slot, .derive goal)
  for position in [0:arms.size] do
    let tags := armTags #[arms[position]!]
    let mut found : Option Nat := none
    for slot in [0:opened.size] do
      if found.isNone && armNames tags (← opened[slot]!.getTag) then
        found := some slot
    items := items.push
      (found.getD (opened.size + position), .arm arms[position]! (found.map (opened[·]!)))
  items := items.insertionSort (·.1 < ·.1)
  let mut nested : Array (Name × CutRun) := #[]
  let mut blockLeft : List MVarId := []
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
    let some chosen := pick | break
    let (slot, item) := items[chosen]!
    items := items.eraseIdx! chosen
    match item with
    | .derive goal =>
      let owner := if slot < liftOpened.size then liftApplication else application
      let report ← goal.withContext (deriveCutGoal owner goal keep)
      slots := slots.set! slot ((report.map (·.left)).getD [])
      if let some report := report then
        reports := reports.push (slot, report)
    | .call role goal value =>
      if ← goal.isAssigned then
        throwError "cut_with: `({role} := …)` names a hole the goal already determined"
      let some (inner, innerNamed) ← nestedCall? value
        | throwError "cut_with: `({role} := …)` is not a template call"
      setGoals [goal]
      let run ← try runCutWith inner innerNamed #[] keep
        catch error => throwError m!"cut_with: in `({role} := …)`:{indentD error.toMessageData}"
      nested := nested.push (role, run)
      slots := slots.set! slot (← getGoals)
    | .block role goal value =>
      if ← goal.isAssigned then
        throwError "cut_with: `({role} := …)` names a hole the goal already determined"
      let tag ← goal.getTag
      setGoals [goal]
      try evalTactic value.raw[1]
      catch error => throwError m!"cut_with: in `({role} := …)`:{indentD error.toMessageData}"
      let left ← getGoals
      for hole in left do
        if (← hole.getTag).isAnonymous then hole.setTag tag
      blockLeft := blockLeft ++ left
      slots := slots.set! slot left
    | .arm arm _ =>
      let standing ← (slots.foldl (· ++ ·) []).filterM fun goal => do
        return !(← goal.isAssigned)
      setGoals (standing ++ rest)
      evalTactic arm
      let after ← getGoals
      slots := slots.map (·.filter after.contains)
  -- A goal still waiting is reported where `derive` would have run.
  for (slot, item) in items do
    if let some goal := item.goal? then
      unless (← goal.isAssigned) || item.fills do
        reports := reports.push (slot, CutGoal.skip (← goal.getTag) goal
          m!"its type mentions an open goal")
  reports := reports.insertionSort (·.1 < ·.1)
  let liftReports := (reports.filter (·.1 < liftOpened.size)).map (·.2)
  let ownReports := (reports.filter (·.1 ≥ liftOpened.size)).map (·.2)
  let own ← (slots.foldl (· ++ ·) []).filterM fun goal => do return !(← goal.isAssigned)
  setGoals (own ++ rest)
  let named := application.filled.map (·.1) ++ application.deferred.map (·.1)
  let (optional, empty) ← resolveOptional application named
  setGoals ((← getGoals).filter (!empty.contains ·))
  let left := own.filter (!empty.contains ·)
  return { introduced := binders, application, reports := ownReports, optional, nested, left,
           blockLeft, lift := lift.map (·, liftReports) }

/-- The named parameters of a `cut_with` call. -/
def cutArguments (named : Array (TSyntax ``cutArgument)) : TacticM (Array (Ident × Term)) :=
  named.mapM fun entry => do
    let `(cutArgument| ($name := $value)) := entry | throwUnsupportedSyntax
    return (name, value)

/-- A `cut_with` call's template, named parameters, and arms. -/
def cutParts (stx : Syntax) : TacticM (Term × Array (Ident × Term) × Array Syntax) := do
  let named := stx[2].getArgs.map (⟨·⟩ : Syntax → TSyntax ``cutArgument)
  return (⟨stx[1]⟩, ← cutArguments named, stx[3].getArgs)

/-- Stop a plain `cut_with` whose `derive` runs left a tie. -/
def rejectTies (reports : Array CutGoal) : TacticM Unit := do
  for report in reports do
    if let some selection := report.run.bind (·.selections.find? (!·.tied.isEmpty)) then
      throwError (← tieError selection)

/-- Refuse the holes a plain `cut_with` left open: each with its type and why
`derive`, or the tactic block named for it, did not close it, then the call
that fills them. The call names only
the holes whose type mentions no other open hole: filling those lets `derive`
answer the rest. -/
def refuseOpen (cut : CutRun) : TacticM Unit := do
  if cut.left.isEmpty then
    return
  let template := cut.application.template
  let reports := cut.allReports
  let mut entries : Array MessageData := #[]
  let mut roles : Array Name := #[]
  let mut every : Array Name := #[]
  for hole in cut.left do
    let path := holePath template (← hole.getTag)
    let role := path.components.headD path
    let type ← instantiateMVars (← hole.getType)
    unless every.contains role do
      every := every.push role
    let waits := (type.find? fun part => part.isMVar && cut.left.contains part.mvarId!).isSome
    unless roles.contains role || waits do
      roles := roles.push role
    let skipped := reports.findSome? fun report =>
      if report.run.isNone && report.left == [hole] then report.skipped else none
    let reason ← match skipped with
      | some reason => pure m!"`derive` did not answer it: {reason}"
      | none =>
        if cut.blockLeft.contains hole then pure m!"the tactic block named for it left it open"
        else pure m!"`derive` did not answer it: {← holeExplanation hole}"
    let entry ← hole.withContext do
      addMessageContext m!"`{template}` leaves `{path}` open:{indentExpr type}\n\
        {reason}"
    entries := entries.push entry
  if roles.isEmpty then
    roles := every
  let call := MessageData.joinSep (roles.toList.map fun role => m!"({role} := …)") " "
  let pronoun := if roles.size == 1 then "it" else "them"
  throwError m!"cut_with: {MessageData.joinSep entries.toList "\n"}\n\
    Fill {pronoun}: `cut_with {template} {call}`"

@[tactic cutWith] def evalCutWith : Tactic := fun stx => do
  let (template, named, arms) ← cutParts stx
  let cut ← runCutWith template named arms (keep := true)
  rejectTies cut.allReports
  refuseOpen cut

/-- The report lines for the goals of one application. -/
def cutGoalLines (reports : Array CutGoal) (optional : Array (Name × Bool))
    (named : Array Name := #[]) : TacticM (MessageData × List MVarId) := do
  let mut lines := m!""
  let mut holes : List MVarId := []
  for report in reports do
    let status := match report.skipped, report.left with
      | some reason, _ =>
          if report.optional then
            let role := report.tag.componentsRev.headD .anonymous
            match optional.find? (·.1 == role) with
            | some (_, true) =>
                if named.contains role then m!"optional, filled by name"
                else m!"optional, filled by its `case`"
            | _ => m!"optional, empty, so `none`"
          else m!"left open: {reason}"
      | none, [] => m!"derived"
      | none, left => m!"derived, {left.length} open"
    lines := m!"{lines}\n{report.tag}: {status}"
    if let some run := report.run then
      holes := holes ++ report.left
      let entries := run.trace.filter (·.event != .hole)
      unless entries.isEmpty do
        let trace ← match report.scope with
          | some scope => scope.withContext do addMessageContext (← renderTrace entries)
          | none => renderTrace entries
        lines := lines ++ .nest 2 m!"\n{trace}"
      lines := lines ++ .nest 2 (← renderSelections run.selections)
  return (lines, holes)

/-- The report of one cut: what it applied, filled and derived, then each cut
nested at a hole it filled by name, indented under that hole. -/
partial def cutReport (cut : CutRun) (header : String := "cut_with? applied") :
    TacticM (MessageData × List MVarId) := do
  let application := cut.application
  let filled := application.filled.toList.map fun (name, value) => m!"{name} := {value}"
  let mut lines := m!"{header} `{application.template}`"
  unless cut.introduced.isEmpty do
    lines := m!"{lines}\nintroduced: {cut.introduced.toList}"
  if let some (lift, _) := cut.lift then
    let liftName ← unresolveNameGlobal lift.template
    lines := m!"{lines}\nlifted: through `{liftName}` at its premise `{lift.premise}`"
  lines := m!"{lines}\n\
    filled: {if filled.isEmpty then m!"none" else MessageData.joinSep filled ", "}\n\
    determined: {application.determined.toList}\n\
    defaults: {application.defaulted.toList}\n\
    computed: {if application.computed.isEmpty then m!"none" else MessageData.joinSep
      (application.computed.toList.map fun (role, tactic) => m!"{role} by `{tactic}`") ", "}"
  let mut holes : List MVarId := []
  if let some (_, liftReports) := cut.lift then
    let (liftLines, liftHoles) ← cutGoalLines liftReports #[]
    lines := lines ++ liftLines
    holes := holes ++ liftHoles
  let named := application.filled.map (·.1) ++ application.deferred.map (·.1)
  let (goalLines, goalHoles) ← cutGoalLines cut.reports cut.optional named
  lines := lines ++ goalLines
  holes := holes ++ goalHoles
  for (role, inner) in cut.nested do
    let (innerLines, innerHoles) ← cutReport inner "applied"
    lines := lines ++ m!"\n{role} := {MessageData.nest 2 innerLines}"
    holes := holes ++ innerHoles
  return (lines, holes)

/-- A nested call as a term: the template applied to its named arguments. -/
def namedCallTerm (call : Syntax) : Term :=
  let arguments := call[2].getArgs.map fun argument =>
    (⟨mkNode ``Lean.Parser.Term.namedArgument
      #[mkAtom "(", argument[1], mkAtom ":=", argument[3], mkAtom ")"]⟩ : Term)
  Syntax.mkApp ⟨call[1]⟩ arguments

/-- A `case` arm as a named argument, when its tag names one of the template's
own holes: a single nested `cut_with` without arms becomes the call, and any
other body `by` its tactics. Names the arm gives the goal's inaccessible
hypotheses, `case tag x y`, become `rename_i x y`, which renames them as
`case` does. The tactics are joined by line breaks, never `;`: a block the
formatter wraps after a `;` puts the next tactic left of the first, which does
not parse. -/
def armArgument? (template : Name) (roles : Array Name) (arm : Syntax) :
    Option (TSyntax ``cutArgument) := do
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
        if tactic.getKind == ``cutWith && tactic[3].getArgs.isEmpty then
          (namedCallTerm tactic).raw
        else byBody
    | _ => byBody
  return ⟨mkNode ``cutArgument #[mkAtom "(", mkIdent role, mkAtom ":=", value, mkAtom ")"]⟩

/-- The call a `cut_with?` run spells: its named arguments as written, each arm
that fills one of the template's own holes as a named argument, and the
remaining arms, laid out afresh without the source's comments. It is the plain
`cut_with` only when the run left no hole open, and stays `cut_with?`
otherwise, since the plain call would refuse it. The holes `derive` answered
are left out. The roles come from the reports, which kept each goal's tag:
`case` clears the tag of the goal it takes. -/
def namedForm (stx : Syntax) (cut : CutRun) : TacticM (TSyntax `tactic) := do
  let template := cut.application.template
  let roles : Array Name := cut.application.optional.map (·.1) ++
    cut.reports.map (holePath template ·.tag)
  let mut arguments := stx[2].getArgs
  let mut remaining := #[]
  for arm in stx[3].getArgs do
    match armArgument? template roles arm with
    | some argument => arguments := arguments.push argument
    | none => remaining := remaining.push arm
  let plain := if cut.left.isEmpty then stx.setKind ``cutWith |>.setArg 0 (mkAtom "cut_with")
    else stx
  let call := plain.setArg 2 (mkNullNode arguments) |>.setArg 3 (mkNullNode remaining)
  -- Without positions the call is laid out afresh, and the comments of the
  -- source it was cut from stay there.
  return ⟨call.rewriteBottomUp (·.setInfo .none)⟩

@[tactic cutWithQuery] def evalCutWithQuery : Tactic := fun stx => do
  let token := stx[0]
  let (template, named, arms) ← cutParts stx
  let cut ← runCutWith template named arms
  let (lines, holes) ← cutReport cut
  logInfoAt token m!"{lines}\n{← renderHoles holes}"
  Lean.Meta.Tactic.TryThis.addSuggestion stx (← namedForm stx cut)

end RePPL.Ag
