import Lean
import RePPL.Ag.Continuous.Registry
import RePPL.Ag.Continuous.Likelihood.Reading
import RePPL.Ag.Continuous.Likelihood.Sequential
import RePPL.Ag.Continuous.Laws
import RePPL.Ag.Abstraction

/-! The program-level bracket and the replay of the fold.

`⟦p⟧` on a continuous Church program is the kernel the fold builds for it:
`⟦Interpretation.built environment result p premise⟧`, with both carriers read
off `firstOrder?` and the premise closed by `church_premise`. On an
interpretation the bracket is the kernel projection, as before. `⟦p ∣ h⟧` takes
the premise explicitly. A law is therefore stated on the program, and a rule
author never builds an interpretation by hand to state one.

Every premise the fold leaves is a unit, a proposition, or a pair of them,
except where the fold refuses a constructor and leaves the interpretation
itself. Two premises of the same program are then equal by definition, so a
law stated with the premise `church_premise` found matches a built kernel
whatever premise it carries.

A built kernel does not rewrite under `simp`. The fold's equations
`build?_bind` and its siblings are propositional, and they would rewrite the
plan inside `Refinement.reconstruct plan premise`, where the premise's type
depends on the plan. `church_reflect` replays the fold definitionally instead.
It unfolds a built interpretation until one of the semantic combinators heads
it, recurses into that combinator's interpretation arguments, and changes the
goal to the combinator tree. The change is checked by the kernel's own
definitional equality, so it proves nothing new. Two cases stop the replay:

- A `Code.condition` source, or its expansion as the surface writes it, is
  folded back into `Interpretation.condition`, so conditioning meets its own
  law and not the grade join of the bind it unfolds to.
- A subprogram whose written head has a registered law stays a built kernel.
  This is the telescope's cut. `churchSimp` generalizes the kept kernel to a
  variable, restates each of its laws about that variable, and rewrites with
  them. The variable keeps `simp` out of the fold's premise and the program's
  carrier types, where its own carrier equations would otherwise rewrite the
  law's left side out of reach.

A premise the registry cannot close is reported at its site. At a `normalize`
node the report names the normalized program and the missing normalizability
lemma. It prints in the surface syntax wherever `RePPL.Ch.Surface.Print` is
imported, because a message formats in the environment of the file that reads
it.

This module imports `Lean`. It is loaded by `RePPL.Ag.Derive`.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Lean Meta Elab Tactic
open RePPL.Ch (binderNames argumentNamed? argumentsNamed?)

/-- The semantic combinators the replay stops at. Each is the rule the fold
applies at one constructor, and each has its equations in `church_semantics`. -/
def combinators : List Name :=
  [``Ch.Semantics.Interpretation.ret, ``Ch.Semantics.Interpretation.realFn,
    ``Ch.Semantics.Interpretation.uniform, ``Ch.Semantics.Interpretation.lift,
    ``Ch.Semantics.Interpretation.bind, ``Ch.Semantics.Interpretation.score,
    ``Ch.Semantics.Interpretation.normalize,
    ``Ch.Semantics.Interpretation.sumCases,
    ``Ch.Semantics.Interpretation.superpose, ``Ch.Semantics.Interpretation.mem,
    ``Ch.Semantics.Interpretation.condition]

/-- Unfold everything but the combinators, to the head the fold applies. -/
def reduceToCombinator (expression : Expr) : MetaM Expr :=
  withCanUnfoldPred (fun _ info => return !combinators.contains info.name) (whnf expression)

/-! ### Arguments by name

The readers below take an argument by its binder's name in the constant's
signature, or, where a constructor's fields have no names, by their order
among the explicit arguments. An implicit argument added to a constant moves
none of them. -/

/-- The place of `binder` among `constant`'s binders. A binder the signature
does not have means the caller is out of step with it, which is an error. -/
def argumentIndex (constant binder : Name) : MetaM Nat := do
  let some index := (binderNames (← getConstInfo constant).type #[]).idxOf? binder
    | throwError "`{MessageData.ofConstName constant}` has no argument named `{binder}`"
  return index

/-- Whether `term` applies `constant` to every binder of its signature. -/
def appliesFully (constant : Name) (term : Expr) : MetaM Bool := do
  let term := term.consumeMData
  unless term.getAppFn.isConstOf constant do
    return false
  return term.getAppNumArgs == (binderNames (← getConstInfo constant).type #[]).size

/-- `term`, an application of `constant`, with its argument `binder` replaced
by `value`. A term with another head is `none`. -/
def replaceArgumentNamed? (constant binder : Name) (term value : Expr) :
    MetaM (Option Expr) := do
  let term := term.consumeMData
  unless term.getAppFn.isConstOf constant do
    return none
  let index ← argumentIndex constant binder
  let arguments := term.getAppArgs
  unless index < arguments.size do
    return none
  return some (mkAppN term.getAppFn (arguments.set! index value))

/-- The argument `binder` among `constant`'s arguments read by name. A binder
the list does not hold means the caller is out of step with the signature. -/
def namedIn (constant binder : Name) (arguments : Array (Name × Expr)) : MetaM Expr := do
  let some (_, argument) := arguments.find? (·.1 == binder)
    | throwError "`{MessageData.ofConstName constant}` has no argument named `{binder}`"
  return argument

/-- `constant` applied to arguments placed at their binders by name. Every
binder of the signature is supplied, and every name supplied is a binder: a
mismatch means the caller is out of step with the signature, which is an
error. -/
def mkAppNamed (constant : Name) (named : Array (Name × Expr)) : MetaM Expr := do
  let names := binderNames (← getConstInfo constant).type #[]
  for (name, _) in named do
    unless names.contains name do
      throwError "`{MessageData.ofConstName constant}` has no argument named `{name}`"
  let arguments ← names.mapM fun name => do
    let some (_, argument) := named.find? (·.1 == name)
      | throwError "`{MessageData.ofConstName constant}` needs its argument `{name}`"
    return argument
  return mkAppN (mkConst constant) arguments

/-- The explicit arguments of `constructor` in `term`, in order. `term` is
unified with the constructor applied to fresh metavariables, so an implicit
argument added to the constructor moves no read. A term with another head is
`none`, and nothing outside the fresh metavariables is assigned. -/
def explicitArguments? (constructor : Name) (term : Expr) : MetaM (Option (Array Expr)) := do
  unless term.consumeMData.getAppFn.isConstOf constructor do
    return none
  withNewMCtxDepth do
    let function ← mkConstWithFreshMVarLevels constructor
    let (arguments, binderInfos, _) ← forallMetaTelescope (← inferType function)
    unless ← isDefEq (mkAppN function arguments) term do
      return none
    let explicit := (arguments.zip binderInfos).filterMap fun (argument, info) =>
      if info.isExplicit then some argument else none
    return some (← explicit.mapM instantiateMVars)

/-- The subterms of `term` that `wanted` holds of, each once, in the order a
walk from the root first meets them, a function before its argument. A subterm
found is walked into like any other. With `first` the walk stops at the first
one.

A goal can embed a continuation's whole build several times over, so its
unshared size doubles with each nested bind while its distinct subterms grow
linearly. `Expr.forEachWhere` remembers the nodes it has visited in a table of
fixed size that a later node may overwrite, and past that size it walks shared
nodes again. `Expr.forEach'` remembers every subterm it has visited, compared
by structure, so this walk's cost is the number of distinct subterms and it
meets each once. -/
def subtermsWhere (wanted : Expr → Bool) (first : Bool) (term : Expr) : Array Expr :=
  runST fun world => do
    let found : ST.Ref world (Array Expr) ← ST.mkRef #[]
    term.forEach' (m := ST world) fun node => do
      if first && !(← found.get).isEmpty then
        return false
      if wanted node then
        found.modify (·.push node)
      return true
    found.get

/-- Whether some subterm of `term` satisfies `wanted`, found by `subtermsWhere`. -/
def hasSubtermWhere (wanted : Expr → Bool) (term : Expr) : Bool :=
  !(subtermsWhere wanted true term).isEmpty

/-- An interpretation's type, when the expression is an interpretation. -/
def interpretationType? (interpretation : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← inferType interpretation)
  unless ← appliesFully ``Ch.Semantics.Interpretation type do
    return none
  return some type

/-- The program an interpretation interprets. -/
def interpretationProgram? (interpretation : Expr) : MetaM (Option Expr) := do
  let some type ← interpretationType? interpretation | return none
  argumentNamed? ``Ch.Semantics.Interpretation `source type

/-- The built interpretation of the program an interpretation interprets, at
the fold's `premise`: the kernel the bracket `⟦p ∣ premise⟧` names. -/
def builtAt? (interpretation premise : Expr) : MetaM (Option Expr) := do
  let some type ← interpretationType? interpretation | return none
  let some indices ← argumentsNamed? ``Ch.Semantics.Interpretation type | return none
  let index (binder : Name) := namedIn ``Ch.Semantics.Interpretation binder indices
  return some (← mkAppNamed ``Ch.Semantics.Interpretation.built
    #[(`context, ← index `context), (`grade, ← index `grade), (`ty, ← index `ty),
      (`environment, ← index `environment), (`result, ← index `result),
      (`program, ← index `source), (`premise, premise)])

/-- A program unfolded to its written constructor, stopping at
`Code.condition`, which conditioning is read as. -/
def programHead (program : Expr) : MetaM Expr :=
  withCanUnfoldPred (fun _ info => return info.name != ``Ch.Code.condition) (whnf program)

/-- `Code.condition source likelihood` when a program is that conditioning's
bind-score-return expansion, which is how the surface writes it. The program
matches the expansion up to metadata and the `Code` abbreviations: no named
subprogram is unfolded, and the draw must be the value returned. -/
def conditionView? (program : Expr) : MetaM (Option Expr) := do
  let program ← instantiateMVars program
  unless [``Ch.Code.bind, ``Ch.Phrase.bind].any program.consumeMData.isAppOf do
    return none
  let type ← whnf (← inferType program)
  let (``Ch.Phrase, #[context, judgment]) := type.getAppFnArgs | return none
  let (``Ch.Judgment.code, #[_, result]) := (← whnf judgment).getAppFnArgs | return none
  withNewMCtxDepth do
    let source ← mkFreshExprMVar (← mkAppM ``Ch.Code #[context, mkConst ``Ch.Grade.prob, result])
    let likelihood ← mkFreshExprMVar
      (← mkAppM ``Ch.Val #[← mkAppM ``List.cons #[result, context], mkConst ``Ch.Ty.nnreal])
    let condition ← mkAppM ``Ch.Code.condition #[source, likelihood]
    let some expansion ← unfoldDefinition? condition | return none
    unless ← withReducible (isDefEq program expansion) do
      return none
    return some (← instantiateMVars condition)

/-- The laws registered for a program's head as written. -/
def lawsFor (program : Expr) : MetaM (Array Name) := do
  let some head ← termHead? program | return #[]
  return (summariesFor (← getEnv) .law head).map (·.declName)

/-- The index a projection out of a `PProd` takes, and what it projects. -/
def pprodSide? (expression : Expr) : MetaM (Option (Nat × Expr)) := do
  if let .proj ``PProd index pair := expression then
    return some (index, pair)
  for (projection, index) in [(``PProd.fst, 0), (``PProd.snd, 1)] do
    if let some pair ← argumentNamed? projection `self expression then
      return some (index, pair)
  return none

/-- `(plan, premise)` when an expression is a plan's reconstruction. A side of
a paired plan's reconstruction is that side's plan at that side of the premise,
which is how the fold spells the subterms of a bind or a case split. -/
partial def reconstruction? (expression : Expr) : MetaM (Option (Expr × Expr)) := do
  let core ← whnfCore expression
  let core ← match ← keptInterpretationBody? core with
    | some body => whnfCore body
    | none => pure core
  if let some #[plan, premise] ← explicitArguments? ``Refinement.reconstruct core then
    return some (← whnfCore plan, premise)
  let some (index, pair) ← pprodSide? core | return none
  let some (plan, premise) ← reconstruction? pair | return none
  let some side ← argumentNamed? ``Refinement.pair (if index == 0 then `first else `second) plan
    | return none
  return some (← whnfCore side, .proj ``PProd index premise)

/-- `(program, premise)` when an interpretation is the fold's reconstruction
of a program, as the fold spells its subterms. -/
def foldCall? (interpretation : Expr) : MetaM (Option (Expr × Expr)) := do
  let core ← whnfCore interpretation
  let core ← match ← keptInterpretationBody? core with
    | some body => whnfCore body
    | none => pure core
  if ← appliesFully ``Ch.Semantics.Interpretation.built core then
    let some program ← argumentNamed? ``Ch.Semantics.Interpretation.built `program core
      | return none
    let some premise ← argumentNamed? ``Ch.Semantics.Interpretation.built `premise core
      | return none
    return some (program, premise)
  let some (plan, premise) ← reconstruction? core | return none
  if let some program ← argumentNamed? ``Ch.Semantics.buildPlan `phrase plan then
    return some (program, premise)
  if let some program ← argumentNamed? ``Ch.Semantics.Interpretation.build? `program plan then
    return some (program, premise)
  return none

/-- The source's interpretation, and the score's arguments by name, of a bind
into a score and a return, which is what `Code.condition` unfolds to. -/
def conditionParts? (reduced : Expr) : MetaM (Option (Expr × Array (Name × Expr))) := do
  let bind := ``Ch.Semantics.Interpretation.bind
  let some source ← argumentNamed? bind `sourceInterpretation reduced | return none
  let some weighted ← argumentNamed? bind `continuationInterpretation reduced | return none
  let some scoring ← argumentNamed? bind `sourceInterpretation (← reduceToCombinator weighted)
    | return none
  let some score ← argumentsNamed? ``Ch.Semantics.Interpretation.score
      (← reduceToCombinator scoring)
    | return none
  return some (source, score)

/-- Replay one interpretation into its combinator tree, recording every
subprogram kept as a built kernel with the laws registered for it. The result
is definitionally the input. -/
partial def replay (interpretation : Expr) :
    StateRefT (Array (Expr × Array Name)) MetaM Expr := do
  let some type ← interpretationType? interpretation | return interpretation
  let some indices ← argumentsNamed? ``Ch.Semantics.Interpretation type | return interpretation
  let index (binder : Name) := namedIn ``Ch.Semantics.Interpretation binder indices
  let source ← index `source
  if let some (program, premise) ← foldCall? interpretation then
    let laws ← lawsFor program
    unless laws.isEmpty do
      let some built ← builtAt? interpretation premise | return interpretation
      unless (← get).any (·.1 == built) do
        modify (·.push (built, laws))
      return built
  let reduced ← reduceToCombinator interpretation
  let .const head _ := reduced.getAppFn | return interpretation
  unless combinators.contains head do
    return interpretation
  let written ← programHead source
  if written.isAppOf ``Ch.Code.condition || (← conditionView? written).isSome then
    if let some (sourceInterpretation, score) ← conditionParts? reduced then
      let some sourceProgram ← interpretationProgram? sourceInterpretation | return interpretation
      let scored (binder : Name) := namedIn ``Ch.Semantics.Interpretation.score binder score
      return ← mkAppNamed ``Ch.Semantics.Interpretation.condition
        #[(`context, ← index `context), (`ty, ← index `ty),
          (`environment, ← index `environment), (`result, ← index `result),
          (`source, sourceProgram), (`interpretation, ← replay sourceInterpretation),
          (`likelihood, ← scored `weight), (`pure, ← scored `pure),
          (`measurable, ← scored `measurable)]
  let arguments ← reduced.getAppArgs.mapM fun argument => do
    if (← interpretationType? argument).isSome then replay argument else pure argument
  let replayed := mkAppN reduced.getAppFn arguments
  let normalize := ``Ch.Semantics.Interpretation.normalize
  if head == normalize then
    if ← appliesFully normalize reduced then
      -- The premise names the interpretation it was stated for. Restate it
      -- against the replayed one, so the node stays well typed below the
      -- default transparency `simp` works at.
      let some original ← argumentsNamed? normalize reduced | return replayed
      let some target ← argumentNamed? normalize `interpretation replayed | return replayed
      let named (binder : Name) := namedIn normalize binder original
      let restated ← mkAppNamed ``Ch.Semantics.ready_transport
        #[(`context, ← named `context), (`ty, ← named `ty),
          (`environment, ← named `environment), (`result, ← named `result),
          (`source, ← named `source), (`known, ← named `interpretation), (`target, target),
          (`ready, ← named `ready)]
      let some restatedNode ← replaceArgumentNamed? normalize `ready replayed restated
        | return replayed
      return restatedNode
  return replayed

/-- Give `goal` the type `target`, in place. The caller vouches that `target`
is definitionally equal to the goal's type, as for `replaceTargetDefEq`. With
`checked`, it is tested first, as `change` tests it.

`replaceTargetDefEq` and `change` would also close the goal with `id` at its
old type. A reflected goal's type can restate proofs, such as those in a
plan's remaining tail, so each such proof would reach the kernel again through
the hint's type. -/
def setTarget (goal : MVarId) (target : Expr) (checked : Bool := false) :
    MetaM MVarId := do
  if checked then
    unless ← isDefEq (← goal.getType) target do
      throwTacticEx `change goal
        m!"the new type is not definitionally equal to the goal's{indentExpr target}"
  goal.setType target
  return goal

/-- Replay every kernel in a goal. Returns the replayed goal and each kept
subprogram's built interpretation with its registered laws. -/
def reflectGoal (goal : MVarId) : MetaM (MVarId × Array (Expr × Array Name)) :=
  goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let (replayed, kept) ← (Meta.transform target (pre := fun expression =>
    show StateRefT (Array (Expr × Array Name)) MetaM TransformStep from do
    for (projection, binder) in [(``Ch.Semantics.Interpretation.kernel, `interpretation),
        (``Ch.Semantics.Interpretation.meaning, `self)] do
      unless ← appliesFully projection expression do
        continue
      let some interpretation ← argumentNamed? projection binder expression | continue
      let some replayed ←
          replaceArgumentNamed? projection binder expression (← replay interpretation)
        | continue
      return .done replayed
    return TransformStep.continue)).run #[]
  if replayed == target then
    return (goal, kept)
  return (← setTarget goal replayed (checked := true), kept)

/-! ### Candidate budgets

A registered declaration is a candidate at every goal its key matches, and
unifying it with one of them can run past any heartbeat limit. Lean's `try`
passes that overflow on, so one runaway candidate would end the declaration.
Each candidate's unification therefore runs under its own budget, and running
past it is that candidate's refusal. -/

register_option reppl.derive.candidateHeartbeats : Nat := {
  defValue := 20000
  descr := "the heartbeats, in thousands, that unifying one registered candidate may \
    take in `derive` before it counts as timed out. A candidate also takes at most \
    half of what remains of the enclosing limit. 0 leaves only that half."
}

/-- What trying one candidate came to: its value, or the budget it ran past, in
thousands of heartbeats, with `none` for the recursion limit. -/
inductive Candidate (α : Type) where
  | done (value : α)
  | timedOut (limit : Option Nat)

/-- A candidate that ran past its budget at a goal. The goal's type and context
are kept as they read then, because a branch that is later undone takes the
goal with it. -/
structure Timeout where
  goal : MVarId
  declaration : Name
  limit : Option Nat
  site : Expr
  context : LocalContext

/-- A timed-out candidate as one refusal line. -/
def timeoutLine (declaration : Name) (limit : Option Nat) : MessageData :=
  match limit with
  | some limit => m!"`{MessageData.ofConstName declaration}` timed out after {limit} \
      thousand heartbeats"
  | none => m!"`{MessageData.ofConstName declaration}` reached the maximum recursion depth"

/-- The timeouts of each `derive` run in progress. A run's number is carried in
its options, and its records in a reference, and neither is part of what
`saveState` saves, so a timeout inside a branch the run abandons is still
reported. -/
initialize timeoutRuns : IO.Ref (Std.HashMap Nat (IO.Ref (Array Timeout))) ← IO.mkRef {}
initialize timeoutRunCount : IO.Ref Nat ← IO.mkRef 0

/-- The option that numbers the `derive` run in progress. -/
def timeoutRunKey : Name := `reppl.derive.timeoutRun

/-- One `derive` run's normalize-readiness counts at the law, by counter, with
the declaration it ran in and the goals each route closed. -/
structure ReadinessRecord where
  declaration : Option Name := none
  counts : Std.HashMap Name Nat := {}
  closed : Array (MVarId × Name) := #[]
  deriving Inhabited

/-- The normalize-readiness record of each `derive` run in progress, under the
run's number, and the records of the runs that ended, in the order they ended.
Neither is part of what `saveState` saves, so a candidate that is undone, here
or by an enclosing branch, is still counted, and two runs never share a
record. -/
initialize readinessRuns : IO.Ref (Std.HashMap Nat ReadinessRecord) ← IO.mkRef {}
initialize readinessEnded : IO.Ref (Array ReadinessRecord) ← IO.mkRef #[]

/-- Change the record of the `derive` run in progress, if there is one. -/
def modifyReadiness (change : ReadinessRecord → ReadinessRecord) : TacticM Unit := do
  let some key := ((← getOptions).get? timeoutRunKey : Option Nat) | return
  let declaration ← Term.getDeclName?
  (readinessRuns.modify fun runs =>
    runs.insert key (change ((runs[key]?).getD { declaration })) : BaseIO Unit)

/-- Count one event of the run in progress. -/
def countReadiness (counter : Name) : TacticM Unit :=
  modifyReadiness fun record =>
    { record with counts := record.counts.insert counter ((record.counts[counter]?).getD 0 + 1) }

/-- At a run's successful end, count each closing whose goal is still
assigned as committed: a closing an enclosing branch undid is not. -/
def commitReadiness (key : Nat) : MetaM Unit := do
  let some record := (← readinessRuns.get)[key]? | return
  let mut counts := record.counts
  for (goal, route) in record.closed do
    if ← goal.isAssigned then
      let counter := `committed ++ route
      counts := counts.insert counter ((counts[counter]?).getD 0 + 1)
  readinessRuns.modify (·.insert key { record with counts })

/-- Move an ended run's record to the ended runs. -/
def endReadiness (key : Nat) : BaseIO Unit := do
  let record ← readinessRuns.modifyGet fun runs => (runs[key]?, runs.erase key)
  if let some record := record then
    readinessEnded.modify (·.push { record with closed := #[] })

/-- The records of the ended `derive` runs, for a receipt. -/
def readinessSnapshot : BaseIO (Array ReadinessRecord) :=
  readinessEnded.get

/-- Show the normalize-readiness counts of each ended `derive` run in a
declaration, one line per run, counters in name order. -/
elab "#normalize_readiness " declaration:ident : command => do
  let name := declaration.getId
  for record in (← readinessSnapshot) do
    unless record.declaration == some name do
      continue
    let counts := record.counts.toArray.qsort fun left right => left.1.toString < right.1.toString
    logInfo m!"{MessageData.joinSep (counts.toList.map fun (counter, count) =>
      m!"{counter} {count}") ", "}"

/-- What a `derive` run has read toward registered calls under a registry: the
heads with a law-side `Interpretable` fact, and whether each program head read
so far opens to one. Kept outside `saveState`, a run reads each declaration
once per unchanged registry, whatever it undoes. -/
structure OccurrenceRecord where
  registry : Array Summary := #[]
  laws : Option (Array Name) := none
  reaches : Std.HashMap Name Bool := {}
  deriving Inhabited

initialize occurrenceRuns : IO.Ref (Std.HashMap Nat OccurrenceRecord) ← IO.mkRef {}

/-- The option that numbers the occurrence record of the run in progress. -/
def occurrenceRunKey : Name := `reppl.derive.occurrenceRun

/-- Run `x` with an occurrence record of its own, erased when it ends, also
inside another run, so that neither reads the other's answers. -/
def scopingOccurrences {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadControlT CoreM m] [MonadFinally m] (x : m α) : m α := do
  let key ← (timeoutRunCount.modifyGet fun count => (count, count + 1) : BaseIO _)
  try
    mapCoreM (fun x => withReader (fun context =>
      { context with options := context.options.insert occurrenceRunKey (.ofNat key) }) x) x
  finally
    (occurrenceRuns.modify (·.erase key) : BaseIO _)

/-- Run `x` as one `derive` run, and return the timeouts its candidates
recorded, once each per goal and declaration, in the order they timed out. A
run inside another records into the outer one. -/
def recordingTimeouts {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadLiftT MetaM m] [MonadControlT CoreM m] [MonadOptions m] [MonadFinally m] (x : m α) :
    m (α × Array Timeout) := do
  if ((← getOptions).get? timeoutRunKey : Option Nat).isSome then
    return (← x, #[])
  let records ← (IO.mkRef #[] : BaseIO _)
  let key ← (timeoutRunCount.modifyGet fun count => (count, count + 1) : BaseIO _)
  (timeoutRuns.modify (·.insert key records) : BaseIO _)
  try
    let value ← mapCoreM (fun x => withReader (fun context =>
      { context with options := context.options.insert timeoutRunKey (.ofNat key) }) x) x
    (commitReadiness key : MetaM _)
    return (value, ← (records.get : BaseIO _))
  finally
    (timeoutRuns.modify (·.erase key) : BaseIO _)
    (endReadiness key : BaseIO _)

/-- Record a timeout in the `derive` run in progress, if there is one. -/
def recordTimeout (goal : MVarId) (declaration : Name) (limit : Option Nat) : MetaM Unit := do
  let some key := ((← getOptions).get? timeoutRunKey : Option Nat) | return
  let some records := (← timeoutRuns.get)[key]? | return
  if (← records.get).any fun timeout =>
      timeout.goal == goal && timeout.declaration == declaration then
    return
  let (site, context) ← goal.withContext do
    return (← instantiateMVars (← goal.getType), ← getLCtx)
  records.modify (·.push { goal, declaration, limit, site, context })

/-- The heartbeat budget of a candidate starting now: the option, and at most
half of what remains of the enclosing limit. The result is the start and the
budget, both in heartbeats, where a budget of 0 is unlimited. -/
def candidateBudget : CoreM (Nat × Nat) := do
  let context ← read
  let now ← IO.getNumHeartbeats
  let cap := reppl.derive.candidateHeartbeats.get context.options * 1000
  if context.maxHeartbeats == 0 then
    return (now, cap)
  let half := max 1 ((context.maxHeartbeats - (now - context.initHeartbeats)) / 2)
  return (now, if cap == 0 then half else min cap half)

/-- Try one candidate, `declaration` at `goal`, under its own heartbeat budget
(`candidateBudget`), so a candidate that times out leaves at least half of what
remained. Running past the budget or the recursion limit undoes the candidate,
records it in the `derive` run, and is returned. Any other exception passes
through to the caller's `catch`, and an interrupt passes through before any
handler sees it. -/
def attemptCandidate {m : Type → Type} {σ α : Type} [Monad m] [MonadBacktrack σ m]
    [MonadRuntimeException m] [MonadExceptOf Exception m] [MonadControlT CoreM m]
    [MonadLiftT MetaM m] (goal : MVarId) (declaration : Name) (action : m α) :
    m (Candidate α) := do
  let saved ← saveState
  let (start, budget) ← (candidateBudget : MetaM _)
  tryCatchRuntimeEx
    (.done <$> mapCoreM (fun x => withReader (fun context =>
      { context with initHeartbeats := start, maxHeartbeats := budget }) x) action)
    fun error => do
      unless error.isRuntime do
        throw error
      restoreState saved
      let limit := if error.isMaxHeartbeat then some (budget / 1000) else none
      (recordTimeout goal declaration limit : MetaM _)
      return .timedOut limit

/-- A law restated at one kept interpretation, as a type and its proof. The
law's own built kernel is matched against the kept one at the default
transparency, where two premises of one program agree, and every argument the
match leaves open is quantified again. -/
def lawAt? (goal : MVarId) (law : Name) (kept : Expr) : MetaM (Option (Expr × Expr)) := do
  let lawConstant ← mkConstWithFreshMVarLevels law
  let (arguments, _, conclusion) ← forallMetaTelescopeReducing (← inferType lawConstant)
  let built := ``Ch.Semantics.Interpretation.built
  let arity := (binderNames (← getConstInfo built).type #[]).size
  let some built := conclusion.find? (·.isAppOfArity built arity) | return none
  let .done true ← attemptCandidate goal law (withTransparency .default (isDefEq built kept))
    | return none
  let conclusion ← instantiateMVars conclusion
  let stated := (← Abstraction.abstract conclusion (← instantiateMVars built)).instantiate1 kept
  let proof ← instantiateMVars (mkAppN lawConstant arguments)
  let closed ← abstractMVars (← mkExpectedTypeHint proof stated) (levels := false)
  return some (← inferType closed.expr, closed.expr)

/-- The telescope's cut. Each kept interpretation becomes a local variable,
and each of its laws a hypothesis about that variable. The fold's premise and
the program's carriers are then out of reach of `simp`, which rewrites the
carrier types it can see. A cut whose generalization does not type check is
skipped, and the kept kernel is left for the equations.

The registered normalizability lemmas at a kept program become hypotheses about
its variable too, so a `normalize` law's side condition at one input can still
be closed once the source is a variable. They are returned apart from the laws:
they are evidence for the discharger, not equations for `simp`. -/
def cutKept (goal : MVarId) (kept : Array (Expr × Array Name)) :
    MetaM (MVarId × Array Name × Array Name × Array Name) := do
  let mut goal := goal
  let mut names : Array Name := #[]
  let mut evidence : Array Name := #[]
  let mut variables : Array Name := #[]
  for (interpretation, laws) in kept do
    let facts ← goal.withContext do laws.filterMapM fun law => lawAt? goal law interpretation
    if facts.isEmpty then
      continue
    let lemmas ← goal.withContext do
      let some program ← interpretationProgram? interpretation | return #[]
      let some head ← termHead? program | return #[]
      (summariesFor (← getEnv) .normalizable head).filterMapM fun entry =>
        lawAt? goal entry.declName interpretation
    let saved ← saveState
    try
      let mut next := goal
      let mut asserted := names
      for (type, proof) in facts do
        let name := Name.mkSimple s!"churchLaw{asserted.size + 1}"
        next ← next.assert name type proof
        asserted := asserted.push name
      let mut supplied := evidence
      for (type, proof) in lemmas do
        let name := Name.mkSimple s!"churchNormalizable{supplied.size + 1}"
        next ← next.assert name type proof
        supplied := supplied.push name
      -- The laws become hypotheses about the new variable.
      let bound ← mkFreshUserName `interpretation
      let (_, generalized) ← Abstraction.generalize next interpretation bound
      let (_, introduced) ←
        generalized.introN (lemmas.size + facts.size)
          ((supplied.extract evidence.size supplied.size).reverse ++
            (asserted.extract names.size asserted.size)).toList
      goal := introduced
      names := asserted
      evidence := supplied
      variables := variables.push bound
    catch _ =>
      saved.restore
  return (goal, names, evidence, variables)

/-- Remove a cut's hypotheses, then its variables, from a goal that no longer
mentions them. -/
def clearCut (goal : MVarId) (names variables : Array Name) : MetaM MVarId := goal.withContext do
  let find := fun (names : Array Name) => do
    let context ← getLCtx
    return names.filterMap fun name => (context.findFromUserName? name).map (·.fvarId)
  let goal ← goal.tryClearMany (← find names)
  goal.withContext do goal.tryClearMany (← find variables)

/-- Replay the fold in the goal: every built kernel becomes the combinator tree
it reduces to, except a subprogram whose head has a registered law. -/
syntax (name := churchReflect) "church_reflect" : tactic

elab_rules : tactic
  | `(tactic| church_reflect) => do
    let (goal, _) ← reflectGoal (← getMainGoal)
    replaceMainGoal [goal]

/-! ### Carriers and premises -/

/-- The measurable carrier of a type, read off `firstOrder?`. -/
def carrierOf (ty : Expr) : MetaM Expr := do
  let decided ← whnfD (mkApp (mkConst ``Ch.Semantics.firstOrder?) ty)
  let some lifted ← argumentNamed? ``Option.some `val decided
    | throwError "⟦⟧: the type{indentExpr ty}\nhas no measurable carrier"
  mkAppM ``PLift.down #[lifted]

/-- The carrier of every type a context binds. -/
partial def contextCarrierOf (context : Expr) : MetaM Expr := do
  let context ← whnfD context
  if context.isAppOf ``List.nil then
    return mkConst ``Ch.Semantics.FirstOrderContext.nil
  let some head ← argumentNamed? ``List.cons `head context
    | throwError "⟦⟧: the context{indentExpr context}\nis not a list of types"
  let some tail ← argumentNamed? ``List.cons `tail context
    | throwError "⟦⟧: the context{indentExpr context}\nis not a list of types"
  -- The context's head type is the carrier's type, and its tail the rest.
  mkAppNamed ``Ch.Semantics.FirstOrderContext.cons
    #[(`context, tail), (`ty, head), (`head, ← carrierOf head),
      (`tail, ← contextCarrierOf tail)]

/-- The interpretation a normalizability goal is about. The fold states it
through the meaning's kernel and a law through `⟦⟧`, so both are read. -/
def normalizedInterpretation? (measure : Expr) : MetaM (Option Expr) := do
  let some kernel ← argumentNamed? ``Problib.Measure.Kernel.toFun `self measure
    | return none
  if let some interpretation ←
      argumentNamed? ``Ch.Semantics.Interpretation.kernel `interpretation kernel then
    return some interpretation
  let some meaning ← argumentNamed? ``Ch.Semantics.Meaning.kernel `self kernel | return none
  argumentNamed? ``Ch.Semantics.Interpretation.meaning `self meaning

/-- Whether a goal is a normalizability obligation: a source's
`Meaning.NormalizeReady`, `Measure.IsNormalizable` at one input, or a `∀` whose
body is `IsNormalizable`. The fold, `derive` and the trace all dispatch on this,
so they agree on which goals a registered lemma can close. -/
def isNormalizability (type : Expr) : MetaM Bool := do
  let type ← instantiateMVars type
  if type.isAppOf ``Ch.Semantics.Meaning.NormalizeReady then
    return true
  withReducible <| forallTelescopeReducing type fun _ body =>
    return body.isAppOf ``Problib.Measure.Measure.IsNormalizable

/-! ### Normalize readiness at the law -/

/-- The program and evidence of a law-side readiness obligation, read off its
measure `(interpret p d point).val`. -/
def lawReadiness? (measure : Expr) : MetaM (Option (Expr × Expr)) := do
  let measure := (← instantiateMVars measure).consumeMData
  let (``Subtype.val, #[_, _, law]) := measure.getAppFnArgs | return none
  let (``Problib.QuasiBorel.Hom.toFun, #[_, _, _, _, morphism, _]) :=
      law.consumeMData.getAppFnArgs
    | return none
  let (``Ch.HigherOrder.interpret, #[_, _, program, evidence]) :=
      morphism.consumeMData.getAppFnArgs
    | return none
  return some (program, evidence)

/-- Close a candidate's side goals as the registered lemmas' are closed. -/
def closeSides (goals : List MVarId) : TacticM Bool := do
  setGoals goals
  evalTactic (← `(tactic| all_goals (try first | assumption | decide)))
  return (← getGoals).isEmpty

/-- A candidate's refusal when `closeSides` leaves goals open, naming them. -/
def sidesLine (label : MessageData) : TacticM MessageData := do
  let sides ← (← getGoals).mapM fun side => do instantiateMVars (← side.getType)
  return m!"{label} leaves {MessageData.joinSep (sides.map MessageData.ofExpr) ", "}"

/-- What a law-side candidate gives: the route that closed and the goals it
sends back to the step loop, or its refusal lines. -/
abbrev LawCandidate := Except (Array MessageData) (Name × List MVarId)

/-- Try one law-side candidate under its own saved state and heartbeat budget.
It is counted when it starts, when it is undone, and when it closes, by its
route. -/
def lawCandidate (goal : MVarId) (declaration : Name) (action : TacticM LawCandidate) :
    TacticM (Except (Array MessageData) (List MVarId)) := do
  countReadiness `attempt
  let saved ← saveState
  let outcome ← try attemptCandidate goal declaration action
    catch error =>
      pure (.done (.error #[m!"`{declaration}` does not apply: {error.toMessageData}"]))
  match outcome with
  | .done (.ok (route, goals)) =>
      countReadiness (`candidateClosed ++ route)
      modifyReadiness fun record => { record with closed := record.closed.push (goal, route) }
      return .ok goals
  | .done (.error lines) =>
      saved.restore
      countReadiness `rolledBack
      return .error lines
  | .timedOut limit =>
      countReadiness `rolledBack
      return .error #[timeoutLine declaration limit]

/-- The kernel obligation under a law-side leaf, through `ready_of_kernel` at
the first-order interpretation `⟨d⟩`, whose carriers are read off the types:
`IsNormalizable (FirstOrderInterpretation.kernel ⟨d⟩ ρ)`. Returned with the
indices of `⟨d⟩`, its context, grade, type, carriers, program and evidence, and
`ρ`. Goals the leaf already had, as a transport's evidence, stay where they
are. -/
def kernelGoal (goal : MVarId) (program evidence : Expr) :
    TacticM (MVarId × Array Expr × Expr) := do
  let (``Ch.Phrase, #[context, judgment]) := (← whnfR (← inferType program)).getAppFnArgs
    | throwError "church_premise: expected a program{indentExpr program}"
  let (``Ch.Judgment.code, #[grade, ty]) := (← whnfR judgment).getAppFnArgs
    | throwError "church_premise: expected a computation{indentExpr program}"
  let indices :=
    #[context, grade, ty, ← contextCarrierOf context, ← carrierOf ty, program, evidence]
  let model ← mkAppOptM ``Ch.HigherOrder.FirstOrderInterpretation.mk (indices.map some)
  let ready ← mkAppOptM ``Ch.HigherOrder.FirstOrderInterpretation.ready_of_kernel
    #[none, none, none, none, none, some model]
  let before ← getMVars (← instantiateMVars (← goal.getType))
  let goals ← goal.apply ready
  let [kernel] := goals.filter (!before.contains ·)
    | throwError "church_premise: `ready_of_kernel` leaves more than its kernel"
  let (point, kernel) ← kernel.intro1
  return (kernel, indices, .fvar point)

/-- An old-stated fact read at the law kernel through
`kernel_normalizable_of_interpretation`. The interpretation is the one the fact
fixes, or one in hand: a hypothesis, or a registered interpretation whose
application closes. A fact that asks any other interpretation, or a build
premise, is refused: this arm never opens an old interpretation. -/
def bridgeFact (goal : MVarId) (program evidence : Expr) (fact : Expr) (label : MessageData) :
    TacticM LawCandidate := do
  let (kernel, indices, point) ← kernelGoal goal program evidence
  kernel.withContext do
    -- Every index is given, so no proof among them is left unassigned.
    let bridge ← mkAppOptM
      ``Ch.HigherOrder.FirstOrderInterpretation.kernel_normalizable_of_interpretation
      ((indices.extract 0 6).map some)
    let interpretation ← mkFreshExprMVar (← whnf (← inferType bridge)).bindingDomain!
    let bridge := mkApp2 bridge interpretation indices[6]!
    let factGoal ← mkFreshExprMVar (← whnf (← inferType bridge)).bindingDomain!
    let closing := mkApp2 bridge factGoal point
    unless ← isDefEq (← inferType closing) (← kernel.getType) do
      return .error #[m!"{label} does not apply"]
    kernel.assign closing
    -- A fact stated at another program fails here; its type is not the reason.
    let some premises ← try some <$> factGoal.mvarId!.apply fact catch _ => pure none
      | return .error #[m!"{label} is stated at another program"]
    let open_ ← premises.filterM fun premise => do
      let type ← whnfR (← instantiateMVars (← premise.getType))
      return type.isAppOf ``Ch.Semantics.Interpretation || type.isAppOf ``Refinement.Premise
    if open_.isEmpty && !(← instantiateMVars interpretation).hasExprMVar then
      if ← closeSides premises then
        return .ok (`bridgeFixed, [])
      return .error #[← sidesLine label]
    let missing : TacticM LawCandidate := do
      countReadiness `heldMissing
      return .error
        #[m!"{label} needs an interpretation of{indentExpr program}\nand none is in hand"]
    let [held] := open_ | missing
    unless (← whnfR (← held.getType)).isAppOf ``Ch.Semantics.Interpretation do
      return ← missing
    let rest := premises.filter (· != held)
    -- A hypothesis in hand.
    for hypothesis in ← getLCtx do
      if hypothesis.isImplementationDetail then
        continue
      let saved ← saveState
      if ← isDefEq (.mvar held) hypothesis.toExpr then
        if ← closeSides rest then
          return .ok (`bridgeHeld, [])
      saved.restore
    -- A registered interpretation whose application leaves nothing open.
    if let some head ← termHead? program then
      for entry in summariesFor (← getEnv) .interpretation head do
        let saved ← saveState
        try
          let sides ← held.apply (← mkConstWithFreshMVarLevels entry.declName)
          if ← closeSides (sides ++ rest) then
            return .ok (`bridgeHeld, [])
        catch _ => pure ()
        saved.restore
    missing

/-- Close a law-side readiness leaf, `IsNormalizable (interpret p d point).val`:
from a hypothesis, a law-stated fact, an old-stated fact through the bridge,
the conditioning rule, or, at `p.weaken`, `p.rename` and `p.subst`, from
readiness at `p` itself. Each candidate runs under its own saved state. The
goals left are those a transport sends back to the step loop; a refusal is the
lines of every candidate tried. -/
partial def closeReadinessLaw (goal : MVarId) (program evidence : Expr) :
    TacticM (Except (Array MessageData) (List MVarId)) := goal.withContext do
  let program := (← instantiateMVars program).consumeMData
  let mut lines : Array MessageData := #[]
  for hypothesis in ← getLCtx do
    if hypothesis.isImplementationDetail then
      continue
    let type ← instantiateMVars hypothesis.type
    unless type.getForallBody.isAppOf ``Problib.Measure.Measure.IsNormalizable do
      continue
    let held ← forallTelescope type fun _ body => do
      return body.isApp && (← normalizedInterpretation? body.appArg!).isSome
    let outcome ← lawCandidate goal hypothesis.userName do
      if held then
        bridgeFact goal program evidence hypothesis.toExpr m!"`{hypothesis.userName}`"
      else
        return if ← closeSides (← goal.apply hypothesis.toExpr) then .ok (`hypothesis, [])
          else .error #[]
    if let .ok goals := outcome then
      return .ok goals
  let head ← termHead? program
  let environment ← getEnv
  let entries := match head with
    | some head => summariesFor environment .normalizable head
    | none => #[]
  if entries.isEmpty then
    let named := match head with
      | some head => m!"`{MessageData.ofConstName head}`"
      | none => m!"its head"
    lines := lines.push m!"no `@[church]` normalizability lemma is registered for {named}"
  for entry in entries do
    let fact ← mkConstWithFreshMVarLevels entry.declName
    let label := m!"`{MessageData.ofConstName entry.declName}`"
    let old ← forallTelescope (← inferType fact) fun _ body => do
      return body.isApp && (← normalizedInterpretation? body.appArg!).isSome
    let outcome ← lawCandidate goal entry.declName do
      if old then
        bridgeFact goal program evidence fact label
      else
        if ← closeSides (← goal.apply fact) then
          return .ok (`lawFact, [])
        return .error #[← sidesLine label]
    match outcome with
    | .ok goals => return .ok goals
    | .error found => lines := lines ++ found
  let outcome ← lawCandidate goal ``Reading.closeConditionLaw do
    match ← Reading.closeConditionLaw (← kernelGoal goal program evidence).1 program with
    | .closed rule =>
        return .ok (if rule == ``condition_lawNormalizable_of_eq then `conditionPositive
          else `conditionCharged, [])
    | .refused found => return .error found
    | .absent => return .error #[]
  match outcome with
  | .ok goals => return .ok goals
  | .error found => lines := lines ++ found
  let transport? : Option (Name × Name) := match program.getAppFn.constName? with
    | some ``Ch.Phrase.weaken => some (``Ch.HigherOrder.normalize_ready_weaken, `weaken)
    | some ``Ch.Phrase.rename => some (``Ch.HigherOrder.normalize_ready_rename, `rename)
    | some ``Ch.Phrase.subst => some (``Ch.HigherOrder.normalize_ready_subst, `subst)
    | _ => none
  let some (lemma, route) := transport? | return .error lines
  let outcome ← lawCandidate goal lemma do
    let goals ← goal.apply (← mkConstWithFreshMVarLevels lemma)
    let some ready ← goals.findM? fun side => do
        let type ← instantiateMVars (← side.getType)
        return type.isForall && (← isNormalizability type)
      | return .error #[m!"`{MessageData.ofConstName lemma}` leaves no readiness"]
    let (_, leaf) ← ready.intro1
    let target ← instantiateMVars (← leaf.getType)
    let some (underlying, underlyingEvidence) ← lawReadiness? target.appArg!
      | return .error #[m!"`{MessageData.ofConstName lemma}` leaves no law-side readiness"]
    match ← closeReadinessLaw leaf underlying underlyingEvidence with
    | .ok rest => return .ok (route, rest ++ goals.filter (· != ready))
    | .error found =>
        return .error (#[m!"`{MessageData.ofConstName lemma}` moves the obligation \
          to{indentExpr underlying}"] ++ found)
  match outcome with
  | .ok goals => return .ok goals
  | .error found => return .error (lines ++ found)

/-- Close one normalizability obligation from the registry, or report the
`normalize` site it came from. The obligation is a source's `NormalizeReady`,
which is at every input, or the one input a law reads. After the hypotheses
and the registered lemmas, a conditioning closes from its likelihood's bound
and positivity (`Reading.closeCondition`). Any other bind chain of
probabilities and positive scores closes from the scores' ceilings
(`Reading.closeSequential`). A conditioning or chain the rules cannot close
adds one line to the report. -/
def closeNormalizable (goal : MVarId) : TacticM Unit := goal.withContext do
  let (everywhere, goal) ← if (← whnfD (← goal.getType)).isForall then
      let (input, goal) ← goal.intro1
      pure (some input, goal)
    else pure (none, goal)
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    if target.isApp then
      if let some (program, evidence) ← lawReadiness? target.appArg! then
        Reading.checkConditionRules
        match ← closeReadinessLaw goal program evidence with
        | .ok goals =>
            setGoals (← goals.filterM fun side => return !(← side.isAssigned))
            return
        | .error lines =>
            countReadiness `refused
            let site ← try mkAppM ``Ch.Code.normalize #[program] catch _ => pure program
            let obligation ← mkForallFVars (everywhere.toArray.map .fvar) target
            throwError "church_premise: a `normalize` needs the evidence of its source to be \
              positive and finite.\nsite:{indentExpr site}\nopen:{indentExpr obligation}\n\
              {MessageData.joinSep lines.toList "\n"}"
    let some interpretation ← if target.isApp then normalizedInterpretation? target.appArg!
        else pure none
      | throwError "church_premise: expected a normalizability obligation{indentExpr target}"
    let some program ← interpretationProgram? interpretation
      | throwError "church_premise: expected a normalizability obligation{indentExpr target}"
    let head ← termHead? program
    let environment ← getEnv
    let lemmas := match head with
      | some head => summariesFor environment .normalizable head
      | none => #[]
    -- A cut restates the registered lemmas at its variable as hypotheses.
    for hypothesis in ← getLCtx do
      if hypothesis.isImplementationDetail then
        continue
      unless (← instantiateMVars hypothesis.type).getForallBody.isAppOf
          ``Problib.Measure.Measure.IsNormalizable do
        continue
      let saved ← saveState
      try
        let .done goals ← attemptCandidate goal hypothesis.userName (goal.apply hypothesis.toExpr)
          | continue
        setGoals goals
        evalTactic (← `(tactic| all_goals (first | assumption | decide)))
        if (← getGoals).isEmpty then
          return
        saved.restore
      catch _ =>
        saved.restore
    let mut refusals : Array MessageData := #[]
    for entry in lemmas do
      let saved ← saveState
      try
        setGoals [goal]
        let apply ← `(tactic| apply $(mkIdent entry.declName))
        if let .timedOut limit ← attemptCandidate goal entry.declName (evalTactic apply) then
          refusals := refusals.push (timeoutLine entry.declName limit)
          continue
        evalTactic (← `(tactic| all_goals (try first | assumption | decide)))
        let open_ ← getGoals
        if open_.isEmpty then
          return
        let sides ← open_.mapM fun side => do instantiateMVars (← side.getType)
        saved.restore
        refusals := refusals.push m!"`{MessageData.ofConstName entry.declName}` leaves \
          {MessageData.joinSep (sides.map MessageData.ofExpr) ", "}"
      catch _ =>
        saved.restore
        refusals := refusals.push m!"`{MessageData.ofConstName entry.declName}` does not apply"
    let condition ← match ← Reading.closeCondition goal program with
      | .closed => return
      | .refused line => pure #[line]
      | .absent =>
          match ← Reading.closeSequential goal program with
          | .closed => return
          | .refused line => pure #[line]
          | .absent => pure #[]
    let site ← try mkAppM ``Ch.Code.normalize #[program] catch _ => pure program
    -- Shown as the bracket over the source, which is what the author wrote.
    let shown ← match ← foldCall? interpretation with
      | some (_, premise) => pure ((← builtAt? interpretation premise).getD interpretation)
      | none => pure interpretation
    let input := match everywhere with
      | some input => .fvar input
      | none => target.appArg!.appArg!
    let obligation ← mkForallFVars (everywhere.toArray.map .fvar)
      (← mkAppM ``Problib.Measure.Measure.IsNormalizable
        #[← mkAppM ``Problib.Measure.Kernel.toFun
          #[← mkAppM ``Ch.Semantics.Interpretation.kernel #[shown], input]])
    let reason := if lemmas.isEmpty then
        let named := match head with
          | some head => m!"`{MessageData.ofConstName head}`"
          | none => m!"its head"
        MessageData.joinSep
          (#[m!"no `@[church]` normalizability lemma is registered for {named}"] ++ condition).toList
          "\n"
      else
        MessageData.joinSep (refusals ++ condition).toList "\n"
    throwError "church_premise: a `normalize` needs the evidence of its source to be \
      positive and finite.\nsite:{indentExpr site}\nopen:{indentExpr obligation}\n{reason}"

/-- Close the premise the fold leaves: units and pairs structurally, and each
normalizability proposition from the registry. -/
partial def closePremise (goal : MVarId) : TacticM Unit := goal.withContext do
  let type ← whnfD (← instantiateMVars (← goal.getType))
  match type.getAppFnArgs with
  | (``PUnit, _) => goal.assign (mkConst ``PUnit.unit (type.getAppFn.constLevels!))
  | (``True, _) => goal.assign (mkConst ``True.intro)
  | (``PProd, _) | (``PSigma, _) | (``And, _) =>
      -- In source order, so a dependent tail sees the head it depends on.
      let goals ← goal.constructor { newGoals := .all }
      for goal in goals do
        unless ← goal.isAssigned do
          closePremise goal
  | _ =>
      if ← isNormalizability type then
        closeNormalizable goal
      else if let some program ← argumentNamed? ``Ch.Semantics.Interpretation `source type then
        throwError "church_premise: the fold has no rule at{indentExpr program}\n\
          and leaves its interpretation as the premise"
      else
        throwError "church_premise: open obligation{indentExpr type}"

/-- Close a fold premise, or name the site that leaves it open. -/
syntax (name := churchPremise) "church_premise" : tactic

elab_rules : tactic
  | `(tactic| church_premise) => do
    let goal ← getMainGoal
    let others := (← getGoals).drop 1
    closePremise goal
    setGoals others

/-! ### The bracket -/

/-- Elaborate `⟦x⟧` or `⟦x ∣ premise⟧`. An interpretation is taken as it is.
A program is reflected, with its carriers read off its type and its premise
either given or closed by `church_premise`. -/
syntax (name := churchBracket) "church_bracket% " term (" with " term)? : term

/-- The kernel the fold builds for a program, at the premise given or found. -/
def elabProgramKernel (program : Expr) (premise? : Option Syntax) : TermElabM Expr := do
  let type ← whnfR (← inferType program)
  let (``Ch.Phrase, #[context, judgment]) := type.getAppFnArgs
    | throwError "⟦⟧: expected a continuous Church program or an interpretation, \
        got{indentExpr type}"
  let (``Ch.Judgment.code, #[grade, ty]) := (← whnfR judgment).getAppFnArgs
    | throwError "⟦⟧: expected a computation, got{indentExpr type}"
  let indices := #[context, grade, ty, ← contextCarrierOf context, ← carrierOf ty, program]
  let plan := mkAppN (mkConst ``Ch.Semantics.Interpretation.build?) indices
  let premiseType ← mkAppM ``Refinement.Premise #[plan]
  let premiseSyntax ← match premise? with
    | some premise => pure ⟨premise⟩
    | none => `(by church_premise)
  let premise ← Term.elabTermEnsuringType premiseSyntax premiseType
  Term.synthesizeSyntheticMVarsNoPostponing
  let built := mkAppN (mkConst ``Ch.Semantics.Interpretation.built) (indices.push premise)
  mkAppM ``Ch.Semantics.Interpretation.kernel #[built]

elab_rules : term
  | `(church_bracket% $x $[with $premise?]?) => do
    let saved ← saveState
    let elaborated ← try
        let value ← Term.withoutErrToSorry (Term.elabTerm x none)
        Term.synthesizeSyntheticMVarsNoPostponing
        pure (some (← instantiateMVars value))
      catch _ =>
        saved.restore
        pure none
    match elaborated with
    | some value =>
        if (← interpretationType? value).isSome && premise?.isNone then
          mkAppM ``Ch.Semantics.Interpretation.kernel #[value]
        else if (← whnfR (← inferType value)).isAppOf ``Ch.Phrase then
          elabProgramKernel value premise?
        else
          saved.restore
          Term.elabTerm (← `(Ch.Semantics.Interpretation.kernel $x)) none
    | none => Term.elabTerm (← `(Ch.Semantics.Interpretation.kernel $x)) none

macro_rules
  | `(⟦$program ∣ $premise⟧) => `(church_bracket% $program with $premise)
  | `(⟦$x⟧) => `(church_bracket% $x)

open PrettyPrinter.Delaborator SubExpr in
/-- A built kernel prints as the bracket it was written with. The premise is
determined by the program, so nothing is lost. -/
@[delab app.RePPL.Ch.Semantics.Interpretation.kernel]
def delabProgramKernel : Delab := whenPPOption getPPNotation do
  let expression ← getExpr
  let kernel := ``Ch.Semantics.Interpretation.kernel
  let built := ``Ch.Semantics.Interpretation.built
  guard (← appliesFully kernel expression)
  let interpretation ← argumentIndex kernel `interpretation
  guard (← appliesFully built expression.getAppArgs[interpretation]!)
  let program ← argumentIndex built `program
  let program ← withNaryArg interpretation (withNaryArg program delab)
  `(⟦$program⟧)

end RePPL.Ag.Continuous
