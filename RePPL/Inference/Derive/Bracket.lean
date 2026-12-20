module
meta import Trust.Claim

public import Lean.Meta.Tactic.Assert
public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Derive.Bracket.Generator
public import RePPL.Inference.Density.Registry
public import RePPL.Inference.Derive.Bracket.Likelihood
public import RePPL.Inference.Derive.Bracket.Sequential
public import RePPL.Inference.Density.Laws
public import RePPL.Inference.Core.Tactic.Reading
public import RePPL.Inference.Core.Tactic.Abstraction
public import RePPL.Inference.Derive.Bracket.Runs
public import RePPL.Inference.Core.Tactic.Options
public import RePPL.Meta.Kernel
public meta import RePPL.Ch.Registry.Arguments
public meta import RePPL.Inference.Derive.Bracket.Likelihood
public meta import RePPL.Inference.Derive.Bracket.Sequential
public meta import RePPL.Inference.Derive.Bracket.Runs
public meta import RePPL.Inference.Core.Tactic.Options
public meta import RePPL.Inference.Density.Registry
public meta import RePPL.Inference.Core.Tactic.Reading
public meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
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
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Apply
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Apply
import all Lean.PrettyPrinter.Delaborator.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.PrettyPrinter.Delaborator.Basic
import all Lean.Util.SortExprs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Util.SortExprs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! The bracket reads a program's canonical law on its first-order carriers.
Its premise is the domain of the higher-order interpretation. Registered law
cuts operate on these same readings; no kernel interpretation is rebuilt. -/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Bracket

open Lean Meta Elab Tactic
open Ch.Registry.Arguments (binderNames argumentNamed? argumentsNamed?)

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

/-- `term`, an application of `constant`, with its argument `binder` replaced
by `value`. A term with another head is `none`. -/
def replaceArgumentNamed? (constant binder : Name) (term value : Expr) : MetaM (Option Expr) := do
  let term := term.consumeMData
  unless term.getAppFn.isConstOf constant do return none
  let index ← argumentIndex constant binder
  let arguments := term.getAppArgs
  unless index < arguments.size do return none
  return some (mkAppN term.getAppFn (arguments.set! index value))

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

/-- The explicit arguments of `constructor` in `term`, in order: the arguments
at the places its signature binds explicitly, so an implicit argument added to
the constructor moves no read. The read is syntactic and assigns nothing. A
term with another head, or one that applies the constructor to more or fewer
arguments than it binds, is `none`. -/
def explicitArguments? (constructor : Name) (term : Expr) : MetaM (Option (Array Expr)) := do
  let term := (← instantiateMVars term).consumeMData
  unless term.getAppFn.isConstOf constructor do return none
  let infos := Ch.Registry.Arguments.binderInfos (← getConstInfo constructor).type #[]
  let applied := term.getAppArgs
  unless applied.size == infos.size do return none
  return some ((infos.zip applied).filterMap fun (info, argument) =>
    if info.isExplicit then some argument else none)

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
      if first && !(← found.get).isEmpty then return false
      if wanted node then found.modify (·.push node)
      return true
    found.get

/-- Whether some subterm of `term` satisfies `wanted`, found by `subtermsWhere`. -/
def hasSubtermWhere (wanted : Expr → Bool) (term : Expr) : Bool :=
  !(subtermsWhere wanted true term).isEmpty

/-- The type of a canonical first-order reading. -/
def interpretationType? (interpretation : Expr) : MetaM (Option Expr) := do
  let type ← inferType interpretation
  return if type.isAppOf ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation then some type else none

/-- The program named by a canonical first-order reading. -/
def interpretationProgram? (interpretation : Expr) : MetaM (Option Expr) := do
  let some type ← interpretationType? interpretation | return none
  return (← Density.Registry.semanticHead? type).map (·.program)

/-- A program unfolded to its written constructor, stopping at
`Code.condition`, which conditioning is read as. -/
def programHead (program : Expr) : MetaM Expr :=
  withCanUnfoldPred (fun _ info => return info.name != ``Ch.Syntax.Core.Code.condition)
    (whnf program)

/-- The laws registered for a program's head as written, or, for a call
`f.subst σ`, the laws stated at calls of `f`. -/
def lawsFor (program : Expr) : MetaM (Array Name) := do
  if Density.Registry.isCall program then
    let some head ← Density.Registry.callHead? program | return #[]
    return (← Density.Registry.consultCalls .law head).map (·.declName)
  let some head ← Density.Registry.termHead? program | return #[]
  return (← Density.Registry.consultFor .law head).map (·.declName)

/-- Give `goal` the type `target`, in place. The caller vouches that `target`
is definitionally equal to the goal's type, as for `replaceTargetDefEq`.

`replaceTargetDefEq` and `change` would also close the goal with `id` at its
old type. A reflected goal's type can restate proofs, such as those in a
plan's remaining tail, so each such proof would reach the kernel again through
the hint's type. -/
def setTarget (goal : MVarId) (target : Expr) : MetaM MVarId := do
  goal.setType target
  return goal

/-! ### Candidate budgets

A registered declaration is a candidate at every goal its key matches, and
unifying it with one of them can run past any heartbeat limit. Lean's `try`
passes that overflow on, so one runaway candidate would end the declaration.
Each candidate's unification therefore runs under its own budget, and running
past it is that candidate's refusal. The budget's option,
`reppl.derive.candidateHeartbeats`, is declared in `RePPL.Inference.Core.Tactic.Options`.

The budget covers a candidate's own work, not the derivation of its premises.
Those count against the candidate's share of the run's search budget, which is
the same at every depth. Within a share, the share bounds a candidate's own work
as well, so running past it cuts the candidate whose share it is. -/

/-- What trying one candidate came to: its value, or the budget it ran past, in
thousands of heartbeats, with `none` for the recursion limit. -/
inductive Candidate (α : Type) where
  | done (value : α)
  | timedOut (limit : Option Nat)

/-- A timed-out candidate as one refusal line. -/
def timeoutLine (declaration : Name) (limit : Option Nat) : MessageData :=
  match limit with
  | some limit =>
      m!"`{MessageData.ofConstName declaration}` timed out after {limit} \
      thousand heartbeats"
  | none => m!"`{MessageData.ofConstName declaration}` reached the maximum recursion depth"

/-- The option that numbers the `derive` run in progress. -/
def timeoutRunKey : Name := `reppl.derive.timeoutRun

/-- Change the record of the `derive` run in progress, if there is one. -/
def modifyReadiness (change : Runs.ReadinessRecord → Runs.ReadinessRecord) : TacticM Unit := do
  let some key := ((← getOptions).get? timeoutRunKey : Option Nat) | return
  let declaration ← Term.getDeclName?
  (Runs.readinessRuns.modify fun runs =>
    runs.insert key (change ((runs[key]?).getD { declaration })) : BaseIO Unit)

/-- Count one event of the run in progress. -/
def countReadiness (counter : Name) : TacticM Unit :=
  modifyReadiness fun record =>
    { record with counts := record.counts.insert counter ((record.counts[counter]?).getD 0 + 1) }

/-- At a run's successful end, count each closing whose goal is still
assigned as committed: a closing an enclosing branch undid is not. -/
def commitReadiness (key : Nat) : MetaM Unit := do
  let some record := (← Runs.readinessRuns.get)[key]? | return
  let mut counts := record.counts
  for (goal, route) in record.closed do
    if ← goal.isAssigned then
      let counter := `committed ++ route
      counts := counts.insert counter ((counts[counter]?).getD 0 + 1)
  Runs.readinessRuns.modify (·.insert key { record with counts })

/-- Move an ended run's record to the ended runs. -/
def endReadiness (key : Nat) : BaseIO Unit := do
  let record ← Runs.readinessRuns.modifyGet fun runs => (runs[key]?, runs.erase key)
  if let some record := record then
    Runs.readinessEnded.modify (·.push { record with closed := #[] })

/-- The records of the ended `derive` runs, for a receipt. -/
def readinessSnapshot : BaseIO (Array Runs.ReadinessRecord) := Runs.readinessEnded.get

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
heads with a law-side `Safe` fact, and whether each program head read
so far opens to one. Kept outside `saveState`, a run reads each declaration
once per unchanged registry, whatever it undoes. -/
structure OccurrenceRecord where
  registry : Array Density.Registry.Summary := #[]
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
  let key ← (Runs.timeoutRunCount.modifyGet fun count => (count, count + 1) : BaseIO _)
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
    m (α × Array Runs.Timeout) := do
  if ((← getOptions).get? timeoutRunKey : Option Nat).isSome then return (← x, #[])
  let records ← (IO.mkRef #[] : BaseIO _)
  let key ← (Runs.timeoutRunCount.modifyGet fun count => (count, count + 1) : BaseIO _)
  (Runs.timeoutRuns.modify (·.insert key records) : BaseIO _)
  try
    let value ← mapCoreM (fun x => withReader (fun context =>
      { context with options := context.options.insert timeoutRunKey (.ofNat key) }) x) x
    (commitReadiness key : MetaM _)
    return (value, ← (records.get : BaseIO _))
  finally
    (Runs.timeoutRuns.modify (·.erase key) : BaseIO _)
    (Runs.resourceTally.modify (·.erase key) : BaseIO _)
    (endReadiness key : BaseIO _)

/-- Record a timeout in the `derive` run in progress, if there is one. -/
def recordTimeout (goal : MVarId) (declaration : Name) (limit : Option Nat) : MetaM Unit := do
  let some key := ((← getOptions).get? timeoutRunKey : Option Nat) | return
  let some records := (← Runs.timeoutRuns.get)[key]? | return
  if (← records.get).any fun timeout =>
      timeout.goal == goal && timeout.declaration == declaration then
    return
  let (site, context) ← goal.withContext do
    return (← instantiateMVars (← goal.getType), ← getLCtx)
  records.modify (·.push { goal, declaration, limit, site, context })

def noteResource : CoreM Unit := do
  let some key := ((← getOptions).get? timeoutRunKey : Option Nat) | return
  (Runs.resourceTally.modify fun tally => tally.insert key (tally.getD key 0 + 1) : BaseIO Unit)

def resourceCount : CoreM Nat := do
  let some key := ((← getOptions).get? timeoutRunKey : Option Nat) | return 0
  return (← (Runs.resourceTally.get : BaseIO _)).getD key 0

/-- The limit that a timeout of `declaration` at `goal` recorded in the `derive`
run in progress, in thousands of heartbeats, with `none` for the recursion
limit. The result is `none` when the run records no such timeout. -/
def recordedTimeout? (goal : MVarId) (declaration : Name) : MetaM (Option (Option Nat)) := do
  let some key := ((← getOptions).get? timeoutRunKey : Option Nat) | return none
  let some records := (← Runs.timeoutRuns.get)[key]? | return none
  return ((← records.get).find? fun timeout =>
    timeout.goal == goal && timeout.declaration == declaration).map (·.limit)

/-- The option that marks a limit as a `derive` candidate's share of its run's
search budget, set by the run while that share is what binds. -/
def shareKey : Name := `reppl.derive.share

/-- The heartbeat budget of a candidate starting now. Within a candidate's
share of a `derive` run's search budget (`shareKey`), it is the option, and the
budget is `none` when the share has no more than that left: the share then
bounds the candidate, and running past it cuts the candidate whose share it
is. Elsewhere it is the option, and at most half of what remains of the
enclosing limit. The result is the start and the budget, both in heartbeats,
where a budget of 0 is unlimited. -/
def candidateBudget : CoreM (Nat × Option Nat) := do
  let context ← read
  let now ← IO.getNumHeartbeats
  let cap := Core.Tactic.Options.reppl.derive.candidateHeartbeats.get context.options * 1000
  if context.maxHeartbeats == 0 then return (now, some cap)
  let remaining := context.maxHeartbeats - (now - context.initHeartbeats)
  if context.options.getBool shareKey then
    return (now, if cap != 0 && cap < remaining then some cap else none)
  let half := max 1 (remaining / 2)
  return (now, some (if cap == 0 then half else min cap half))

/-- Try one candidate, `declaration` at `goal`, under its own heartbeat budget
(`candidateBudget`), so a candidate that times out leaves at least half of what
remained, or, within a share, under the share. Running past the budget or the
recursion limit undoes the candidate, records it in the `derive` run, and is
returned; running past the share passes on, to the share's candidate. Any other
exception passes through to the caller's `catch`, and an interrupt passes
through before any handler sees it. -/
def attemptCandidate {m : Type → Type} {σ α : Type} [Monad m] [MonadBacktrack σ m]
    [MonadRuntimeException m] [MonadExceptOf Exception m] [MonadControlT CoreM m]
    [MonadLiftT MetaM m] (goal : MVarId) (declaration : Name) (action : m α) : m (Candidate α) := do
  let saved ← saveState
  let (start, budget?) ← (candidateBudget : MetaM _)
  let budget := budget?.getD 0
  let bounded : m α := if budget?.isNone then action
    else
      mapCoreM
        (fun x =>
          withReader
            (fun context => { context with initHeartbeats := start, maxHeartbeats := budget }) x)
        action
  tryCatchRuntimeEx (.done <$> bounded)
    fun error => do
      unless error.isRuntime do throw error
      if budget?.isNone && error.isMaxHeartbeat then throw error
      restoreState saved
      let limit := if error.isMaxHeartbeat then some (budget / 1000) else none
      (recordTimeout goal declaration limit : MetaM _)
      (noteResource : MetaM Unit)
      return .timedOut limit

/-- A law restated at one kept interpretation, as a type and its proof. The
law's own built kernel is matched against the kept one at the default
transparency. Kernel congruence transports the law along the programs' equality;
the property abstracts only structurally equal kernel occurrences. Every
argument the match leaves open is quantified again. -/
def lawAt? (goal : MVarId) (law : Name) (kept : Expr) : MetaM (Option (Expr × Expr)) := do
  let lawConstant ← mkConstWithFreshMVarLevels law
  let (arguments, _, conclusion) ← forallMetaTelescopeReducing (← inferType lawConstant)
  let projections := subtermsWhere
    (·.isAppOf ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel) false conclusion
  let some built ← projections.findSomeM? fun e => do return (← Density.Registry.kernelProjection? e).map (·.2)
    | return none
  let .done true ← attemptCandidate goal law (withTransparency .default (isDefEq built kept))
    | return none
  let proof ← Core.Tactic.Reading.transportKernelProof
    (mkAppN lawConstant arguments) built kept
  let closed ← abstractMVars proof (levels := false)
  return some (← inferType closed.expr, closed.expr)

/-- The telescope's cut. Each kept interpretation becomes a local variable,
and each of its laws a hypothesis about that variable. The fold's premise and
the program's carriers are then out of reach of `simp`, which rewrites the
carrier types it can see. A cut whose generalization does not type check is
skipped, and the kept kernel is left for the equations.

The registered normalizability lemmas at a kept program become hypotheses about
its variable too, so a normalized law's side condition at one input can still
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
    if facts.isEmpty then continue
    let lemmas ← goal.withContext do
      let some program ← interpretationProgram? interpretation | return #[]
      let some head ← Density.Registry.termHead? program | return #[]
      (← Density.Registry.consultFor .normalizable head).filterMapM fun entry =>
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
      let (_, generalized) ← Core.Tactic.Abstraction.generalize next interpretation bound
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

/-! ### Carriers and premises -/

/-- The first-order witness already carried by a local premise, or the
canonical decision at a concrete type. This never infers an internal carrier
from the result carrier of a whole bind. -/
def availableCarrier? (ty : Expr) : MetaM (Option Expr) := do
  let wanted ← mkAppM ``Ch.Syntax.FirstOrder #[ty]
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail do
      if ← withReducible (isDefEq declaration.type wanted) then return some declaration.toExpr
  try
    return some (← Density.Registry.carrierOf ty)
  catch _ => return none

/-- The reading at the carriers `environment` and `result` that a proof of its
program's safety everywhere gives. -/
def readingOf (environment result program safe : Expr) : MetaM Expr := do
  let wanted ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
    #[environment, result, program]
  mkExpectedTypeHint
    (← mkAppOptM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.mk
      #[none, none, none, some environment, some result, some program,
        some (← mkExpectedTypeHint safe (← Density.Registry.safeEverywhere program))])
    wanted

/-- The builder's reading of a program it reconstructs with nothing left to
supply. Each side condition is an equation the builder decides, closed by
`rfl` where it reduces. -/
def builtReading? (environment result program : Expr) : MetaM (Option Expr) := do
  let saved ← saveState
  try
    let function ← mkConstWithFreshMVarLevels
      ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.ofBuildable
    let (arguments, _, conclusion) ← forallMetaTelescopeReducing (← inferType function)
    let wanted ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
      #[environment, result, program]
    unless ← isDefEq conclusion wanted do
      saved.restore
      return none
    for argument in arguments do
      if ← argument.mvarId!.isAssigned then
        continue
      -- The side condition is an `autoParam` around an abbreviated equation.
      let type ← whnfR (← instantiateMVars (← inferType argument))
      let some (_, left, right) := type.eq?
        | saved.restore
          return none
      unless ← isDefEq left right do
        saved.restore
        return none
      argument.mvarId!.assignChecked (← mkEqRefl left)
    return some (← instantiateMVars (mkAppN function arguments))
  catch _ =>
    saved.restore
    return none

/-- A reading of `program` at the carriers given, from what is in reach without
a search: a local reading or safety of the program, or the builder's
reconstruction. A bind's safety holds its body only where its source reaches,
so a body's reading comes from here and not from the bind. -/
def readingFor? (environment result program : Expr) : MetaM (Option Expr) := do
  let wanted ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
    #[environment, result, program]
  let safety ← Density.Registry.safeEverywhere program
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail do
      if ← withReducible (isDefEq declaration.type wanted) then return some declaration.toExpr
      if ← withReducible (isDefEq declaration.type safety) then
        return some (← readingOf environment result program declaration.toExpr)
  builtReading? environment result program

/-- The first premise of a safety that asks for one before the rest: a bind's
source, a promotion's body. -/
def safetyWitness (safe : Expr) : MetaM Expr := do
  try mkAppM ``Ch.Meaning.Safe.bind_source #[safe]
  catch _ => mkAppM ``Ch.Meaning.Safe.promote_body #[safe]

/-- A normalized projection's source safety, read off the projection's: the
total normalizer the projection binds holds its body. -/
def normalizedSourceSafety (safe : Expr) : MetaM Expr := do
  mkAppM ``Ch.Meaning.Safe.normalizeTotal_body #[← safetyWitness safe]

/-- Actual first-order subreadings, each bind's with its intermediate carrier
and its body's reading where both are in reach. A source's reading is read off
the bind's safety, and a body's comes from `readingFor?`. The walk follows the
program; a named law cuts its body before any descent. -/
partial def lawReadingTree (reading : Expr) : MetaM (Array (Expr × Option (Expr × Expr))) := do
  let (``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation, #[_, _, _, environment, result, program]) :=
      (← inferType reading).getAppFnArgs | return #[]
  unless (← lawsFor program).isEmpty do
    return #[(reading, none)]
  let head ← whnf program
  let safe ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.safe #[reading]
  match head.getAppFnArgs with
  | (``Ch.Syntax.Core.Phrase.bind, #[_, first, _, _, _, source, body]) =>
      let some firstType ← availableCarrier? first | return #[(reading, none)]
      let sourceReading ← readingOf environment firstType source (← safetyWitness safe)
      let beneath ← mkAppM ``Ch.Carrier.Space.FirstOrderContext.cons #[firstType, environment]
      let some bodyReading ← readingFor? beneath result body
        | return #[(reading, none)] ++ (← lawReadingTree sourceReading)
      return #[(reading, some (firstType, bodyReading))] ++ (← lawReadingTree sourceReading) ++
        (← lawReadingTree bodyReading)
  | (``Ch.Syntax.Core.Phrase.lift, #[_, _, source]) =>
      let sourceReading ← readingOf environment result source safe
      return #[(reading, none)] ++ (← lawReadingTree sourceReading)
  | (``Ch.Syntax.Core.Phrase.promote, #[_, _, body]) =>
      -- A promoted projection reads its source's law; any other promotion its body's.
      let bodySafe ← safetyWitness safe
      if let some source ← Density.Registry.normalizedBodySource? body then
        let sourceReading ← readingOf environment result source (← normalizedSourceSafety bodySafe)
        return #[(reading, none)] ++ (← lawReadingTree sourceReading)
      let bodyReading ← readingOf environment result body bodySafe
      return #[(reading, none)] ++ (← lawReadingTree bodyReading)
  | _ => return #[(reading, none)]

/-- Purity already supplied locally, or decided by the value's syntax.
Interpretability alone does not imply it. -/
def valuePure (value : Expr) : MetaM Expr := do
  let wanted ← mkAppM ``Ch.Syntax.Core.Pure #[value]
  for declaration in ← getLCtx do
    unless declaration.isImplementationDetail do
      if ← withReducible (isDefEq declaration.type wanted) then return declaration.toExpr
  let proof ← mkEqRefl (mkConst ``Bool.true)
  unless ← isDefEq (← inferType proof) wanted do
    throwError "churchSimp: the returned value has no purity evidence"
  return ← mkExpectedTypeHint proof wanted

initialize registerTraceClass `RePPL.churchSimp

/-- Use the existing composite equation before the general bind equation.
The latter leaves a whole continuation kernel beneath `bind`, where a
pointwise return equation cannot rewrite it. -/
def bindEquation (carrier reading bodyReading input : Expr) : MetaM Expr := do
  let (``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation,
      #[_context, _, _, environment, result, program]) := (← inferType reading).getAppFnArgs
    | throwError "churchSimp: expected a first-order reading"
  let (``Ch.Syntax.Core.Phrase.bind, #[_, _first, _, _left, _, source, body]) :=
      (← whnf program).getAppFnArgs
    | throwError "churchSimp: expected a bind"
  let saved ← saveState
  try
    if let (``Ch.Syntax.Core.Phrase.ret, #[_, _, value]) := (← programHead source).getAppFnArgs then
      return ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind
        #[carrier, ← valuePure value, reading, bodyReading, input]
    if let (``Ch.Syntax.Core.Phrase.ret, #[_, _, value]) := (← programHead body).getAppFnArgs then
      let pure ← valuePure value
      let beneath ← mkAppM ``Ch.Carrier.Space.FirstOrderContext.cons #[carrier, environment]
      let measurable ← mkAppM ``Ch.Meaning.Measurable.Evidence.valueMeasurable
        #[beneath, result, value, pure]
      let firstSpace ← mkAppM ``Ch.Syntax.FirstOrder.space #[carrier]
      let environmentSpace ← mkAppM ``Ch.Carrier.Space.FirstOrderContext.space #[environment]
      let paired ← mkAppM ``Probability.Measure.Space.pair_measurable
        #[← mkAppM ``Probability.Measure.MeasurableMap.identity #[firstSpace],
          ← mkAppM ``Probability.Measure.MeasurableMap.constant
            #[firstSpace, environmentSpace, input]]
      let atInput ← mkAppM ``Probability.Measure.MeasurableMap.comp #[measurable, paired]
      return ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret
        #[carrier, pure, reading, bodyReading, input, atInput]
    if let (``Ch.Syntax.Core.Phrase.bind, #[_, _, _, _, _, score, _]) :=
        (← programHead body).getAppFnArgs then
      if let (``Ch.Syntax.Core.Phrase.score, #[_, weight]) := (← programHead score).getAppFnArgs then
        let safe ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.safe #[reading]
        let sourceReading ← readingOf environment carrier source (← safetyWitness safe)
        return ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_score_ret_apply
          #[reading, sourceReading, bodyReading, ← valuePure weight, input]
  catch error =>
    trace[RePPL.churchSimp] "composite bind equation: {error.toMessageData}"
    saved.restore
  mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply
    #[carrier, reading, bodyReading, input]

/-- The return equation of a named program that is a bare return, and none for
any other reading. A return written in place is `kernel_ret_apply`'s, but simp
does not unfold a name to find one. A name with a registered law is cut at that
law instead. -/
def returnEquation? (reading : Expr) : MetaM (Option (Expr → MetaM Expr)) := do
  let (``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation, #[_, _, _, _, _, program]) :=
      (← inferType reading).getAppFnArgs | return none
  let program ← instantiateMVars program
  if [``Ch.Syntax.Core.Code.ret, ``Ch.Syntax.Core.Phrase.ret].any program.consumeMData.isAppOf then
    return none
  unless (← lawsFor program).isEmpty do
    return none
  let (``Ch.Syntax.Core.Phrase.ret, #[_, _, value]) := (← programHead program).getAppFnArgs | return none
  let pure ← try valuePure value catch _ => return none
  return some fun input =>
    mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval #[pure, reading, input]

/-- Specialize the existing bind equations at each actual internal carrier, since
simp cannot infer that carrier from the whole bind's result alone, and state each
named return's equation at its own reading. Transport the kernel property before
restating the function application in the form the simplifier indexes. -/
def exposeLawBinds (goal : MVarId) : MetaM (MVarId × Array Name) := goal.withContext do
  let mut goal := goal
  let mut names := #[]
  let mut seen := #[]
  for expression in subtermsWhere (·.isAppOf ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel)
      false (← instantiateMVars (← goal.getType)) do
    let some (_, root) ← Density.Registry.kernelProjection? expression | continue
    for (reading, split) in ← lawReadingTree root do
      if seen.contains reading then continue
      let equation? ← match split with
        | some (carrier, bodyReading) =>
            pure (some fun input => bindEquation carrier reading bodyReading input)
        | none => returnEquation? reading
      let some equation := equation? | continue
      seen := seen.push reading
      let type ← inferType reading
      let some context := type.getAppArgs[0]? | continue
      let proof ← withLocalDeclD `input (← mkAppM ``Ch.Syntax.Core.Env #[mkConst ``Ch.Carrier.Base.base, context])
        fun input => do
          let proof ← equation input
          let some (_, left, _) := (← inferType proof).eq?
            | throwError "churchSimp: expected a kernel equation"
          let some kernel := left.find? (·.isAppOfArity
              ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel 7)
            | throwError "churchSimp: expected a first-order kernel"
          let proof ← Core.Tactic.Reading.transportKernelProof proof kernel.appArg! reading
          let some (_, _, right) := (← inferType proof).headBeta.eq?
            | throwError "churchSimp: expected a transported kernel equation"
          let kernel ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel #[reading]
          let observed ← mkAppM ``Probability.Measure.Kernel.toFun #[kernel, input]
          let stated ← mkEq observed right
          mkLambdaFVars #[input] (← mkExpectedTypeHint proof stated)
      let name := Name.mkSimple s!"churchBind{names.size + 1}"
      goal ← goal.assert name (← inferType proof) proof
      let (_, introduced) ← goal.introN 1 [name]
      goal := introduced
      names := names.push name
  return (goal, names)

/-- The actual named subreadings in a goal, paired with their registered laws.
The kernel stays sealed; the canonical constructor domains supply children. -/
def lawCuts (goal : MVarId) : MetaM (Array (Expr × Array Name)) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let mut cuts := #[]
  for expression in subtermsWhere (·.isAppOf ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel)
      false target do
    let some (_, root) ← Density.Registry.kernelProjection? expression | continue
    for (reading, _) in ← lawReadingTree root do
      let some program ← interpretationProgram? reading | continue
      let laws ← lawsFor program
      unless laws.isEmpty || cuts.any (·.1 == reading) do
        cuts := cuts.push (reading, laws)
  return cuts

/-- The carrier of every type a context binds. -/
partial def contextCarrierOf (context : Expr) : MetaM Expr := do
  let context ← whnfD context
  if context.isAppOf ``List.nil then return mkConst ``Ch.Carrier.Space.FirstOrderContext.nil
  let some head ← argumentNamed? ``List.cons `head context
    | throwError "⟦⟧: the context{indentExpr context}\nis not a list of types"
  let some tail ← argumentNamed? ``List.cons `tail context
    | throwError "⟦⟧: the context{indentExpr context}\nis not a list of types"
  -- The context's head type is the carrier's type, and its tail the rest.
  mkAppNamed ``Ch.Carrier.Space.FirstOrderContext.cons
    #[(`context, tail), (`ty, head), (`head, ← Density.Registry.carrierOf head),
      (`tail, ← contextCarrierOf tail)]

/-- The program a law reading's normalizability goal is about: its measure is
`r.kernel input` at a first-order reading `r`, which names its program. -/
def normalizedLawProgram? (measure : Expr) : MetaM (Option Expr) := do
  let some head ← Density.Registry.semanticHead? measure | return none
  return if head.side == .law && head.kernel then some head.program else none

/-- Whether a goal is a normalizability obligation: a source's
`Measure.IsNormalizable` at one input, or a `∀` whose
body is `IsNormalizable`. The fold, `derive` and the trace all dispatch on this,
so they agree on which goals a registered lemma can close. -/
def isNormalizability (type : Expr) : MetaM Bool := do
  let type ← instantiateMVars type
  withReducible <| forallTelescopeReducing type fun _ body =>
    return body.isAppOf ``Probability.Measure.Measure.IsNormalizable

/-! ### Normalize readiness at the law -/

/-- Close a candidate's side goals as the registered lemmas' are closed. -/
def closeSides (goals : List MVarId) : TacticM Bool := do
  setGoals goals
  evalTactic (← `(tactic| all_goals (try first | assumption | decide)))
  return (← getGoals).isEmpty

/-- A candidate's refusal when `closeSides` leaves goals open, naming them. -/
def sidesLine (label : MessageData) : TacticM MessageData := do
  let sides ← (← getGoals).mapM fun side => do instantiateMVars (← side.getType)
  return m!"{label} leaves {MessageData.joinSep (sides.map MessageData.ofExpr) ", "}"

/-- What a readiness candidate gives: the route that closed and the goals it
sends back to the step loop, or its refusal lines. -/
abbrev LawCandidate := Except (Array MessageData) (Name × List MVarId)

/-- Try one readiness candidate under its own saved state and heartbeat budget.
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

/-- The reading and the environment of a kernel readiness obligation,
`IsNormalizable (r.kernel ρ)`. -/
def kernelReadiness? (target : Expr) : MetaM (Option (Expr × Expr)) := do
  let some measure ← argumentNamed? ``Probability.Measure.Measure.IsNormalizable `measure target
    | return none
  let measure := measure.consumeMData
  let some kernel ← argumentNamed? ``Probability.Measure.Kernel.toFun `self measure
    | return none
  let place ← argumentIndex ``Probability.Measure.Kernel.toFun `self
  let some input := measure.getAppArgs[place + 1]? | return none
  let some (_, reading) ← Density.Registry.kernelProjection? kernel | return none
  return some (reading, input)

/-- How a readiness fact answers: it closes the goal, leaves side conditions,
or its conclusion observes another program. -/
inductive ReadinessFactResult where
  | closed
  | openSides
  | otherProgram

/-- Whether a fact's normalizability conclusion observes another program.
This diagnostic runs only after application failed, and keeps no assignments. -/
def readinessFactOtherProgram (fact program : Expr) : MetaM Bool := withoutModifyingState do
  let (_, _, conclusion) ← forallMetaTelescopeReducing (← inferType fact)
  unless conclusion.isAppOf ``Probability.Measure.Measure.IsNormalizable do return false
  let some stated ← normalizedLawProgram? conclusion.appArg! | return false
  return !(← withTransparency .default (isDefEq stated program))

/-- Apply a normalizability fact at a reading's kernel. A failed application
is a program misfit only when its conclusion names another source; unrelated
exceptions retain their original diagnostics. -/
def applyReadinessFact (goal : MVarId) (fact program : Expr) : TacticM ReadinessFactResult := do
  let applied : Except Exception (List MVarId) ← try
      pure (.ok (← goal.apply fact))
    catch error => pure (.error error)
  match applied with
  | .ok goals => return if ← closeSides goals then .closed else .openSides
  | .error error =>
      if error.isRuntime then throw error
      if ← readinessFactOtherProgram fact program then return .otherProgram
      throw error

/-- Close a substitution's purity side: each image is pure, variable by
variable. The variable is split before any image is read, so no image is
unfolded at an unknown variable. The split is on the variable the side binds,
by its own hypothesis, so it never depends on finding it by its type. -/
partial def closeImageSides (goal : MVarId) : TacticM Bool := do
  let (#[_, boundVar], goal) ← goal.introN 2 | return false
  imagesAt goal boundVar
where
  imagesAt (goal : MVarId) (boundVar : FVarId) : MetaM Bool := do
    let some cases ← observing? (goal.cases boundVar) | return false
    for case in cases do
      let closed ← case.mvarId.withContext do
        let rest ← case.fields.filterM fun field =>
          return (← whnfR (← inferType field)).isAppOf ``Ch.Syntax.Core.Var
        match rest with
        | #[rest] => imagesAt case.mvarId rest.fvarId!
        | _ => return (← observing? case.mvarId.refl).isSome
      unless closed do return false
    return true

/-- A substitution's images' safety everywhere, `∀ boundVar, Safe (σ boundVar)
univ`, or a call's arguments' (`AssignmentSafe`), from their purity
(`Safe.of_pure`). -/
def imagesOfPure (images pure : Expr) : MetaM Expr := forallTelescopeReducing images fun bound safety => do
  let proof ← mkAppOptM ``Ch.Meaning.Safe.of_pure
    #[none, none, none, none, some (mkAppN pure bound), some safety.appArg!]
  mkLambdaFVars bound proof

/-- Move a kernel obligation at `p.weaken`, `p.rename`, `p.subst` or
`p.call arguments` to `p` itself, at the environment the renaming,
substitution or arguments read back. A call written as one moves by its
arguments (`kernel_call_apply`), so their purity is read value by value; any
other substituted phrase moves by its substitution (`kernel_subst_apply`). The
reading of `p` comes from `readingFor?`, or, under `openSafety`, from `p`'s
safety everywhere as a new goal. The new obligation is returned with the
route's name and the safety goals opened. -/
def transportReadiness (goal : MVarId) (reading input program : Expr) (openSafety : Bool) :
    TacticM (Option (Name × Name × MVarId × List MVarId)) := goal.withContext do
  let route? : Option (Name × Name) :=
    match Ch.Surface.Call.read? program with
    | some { same := none, .. } =>
        some (``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_call_apply, `call)
    | some _ => some (``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply, `subst)
    | none => match program.getAppFn.constName? with
      | some ``Ch.Syntax.Core.Phrase.weaken =>
          some (``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply, `weaken)
      | some ``Ch.Syntax.Core.Phrase.rename =>
          some (``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply, `rename)
      | _ => none
  let some (lemma, route) := route? | return none
  let function ← mkConstWithFreshMVarLevels lemma
  let (arguments, _, equation) ← forallMetaTelescopeReducing (← inferType function)
  let names := binderNames (← getConstInfo lemma).type #[]
  let named (binder : Name) : MetaM Expr := do
    let some index := names.idxOf? binder
      | throwError "`{MessageData.ofConstName lemma}` has no argument named `{binder}`"
    return arguments[index]!
  unless ← isDefEq (← named `i) reading do return none
  unless ← isDefEq (← named `ρ) input do return none
  let source ← named `source
  let (``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation, #[context, _, _, _, result, original]) :=
      (← instantiateMVars (← inferType source)).getAppFnArgs | return none
  let environment ← contextCarrierOf (← instantiateMVars context)
  let result ← instantiateMVars result
  let original ← instantiateMVars original
  -- A source with no reading in reach is read at its own safety, which is
  -- left to the step loop beside the moved obligation.
  let (sourceReading, opened) ← match ← readingFor? environment result original with
    | some sourceReading => pure (sourceReading, [])
    | none =>
      unless openSafety do return none
      let safe ← mkFreshExprSyntheticOpaqueMVar (← Density.Registry.safeEverywhere original)
      pure (← readingOf environment result original safe, [safe.mvarId!])
  unless ← isDefEq source sourceReading do return none
  if route == `subst || route == `call then
    let pure ← named `pure
    unless ← pure.mvarId!.isAssigned do
      unless ← closeImageSides pure.mvarId! do return none
    let images := (← named `images).mvarId!
    unless ← images.isAssigned do
      images.assignChecked (← imagesOfPure (← images.getType) (← instantiateMVars pure))
  let equation ← instantiateMVars equation
  let some (_, _, moved) := equation.eq? | return none
  let target ← instantiateMVars (← goal.getType)
  let newTarget := mkApp target.appFn! moved
  let next ← mkFreshExprSyntheticOpaqueMVar newTarget
  let proof ← instantiateMVars (mkAppN function arguments)
  goal.assignChecked (← mkAppM ``Eq.mpr #[← mkCongrArg target.appFn! proof, next])
  return some (lemma, route, next.mvarId!, opened)

/-- Close a kernel readiness obligation, `IsNormalizable (r.kernel ρ)`: from a
hypothesis, a registered law fact, the conditioning rule, the sequential rule,
or, at `p.weaken`, `p.rename` and `p.subst`, from readiness at `p` itself.
Each candidate runs under its own saved state. The goals left are those a fact
sends back to the step loop, and, under `openSafety`, the safety of a moved
obligation's program with no reading in reach; a refusal is the lines of every
candidate tried. -/
partial def closeReadiness (goal : MVarId) (openSafety : Bool := false) :
    TacticM (Except (Array MessageData) (List MVarId)) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some (reading, input) ← kernelReadiness? target
    | return .error #[m!"not a kernel normalizability obligation{indentExpr target}"]
  let some program ← interpretationProgram? reading
    | return .error #[m!"no program is read at{indentExpr reading}"]
  let program := (← instantiateMVars program).consumeMData
  let mut lines : Array MessageData := #[]
  for hypothesis in ← getLCtx do
    if hypothesis.isImplementationDetail then
      continue
    let type ← instantiateMVars hypothesis.type
    unless type.getForallBody.isAppOf ``Probability.Measure.Measure.IsNormalizable do
      continue
    let outcome ← lawCandidate goal hypothesis.userName do
      match ← applyReadinessFact goal hypothesis.toExpr program with
      | .closed => return .ok (`hypothesis, [])
      | .openSides => return .error #[]
      | .otherProgram => return .error #[m!"`{hypothesis.userName}` is stated at another program"]
    if let .ok goals := outcome then
      return .ok goals
  let head ← Density.Registry.termHead? program
  let mut entries ← match head with
    | some head => Density.Registry.consultFor .normalizable head
    | none => pure #[]
  -- A named surface conditioning has the same law as its checked
  -- bind-score-return view. Discover its constructor's summaries as well,
  -- but apply every fact to the original program below.
  if head != some ``Ch.Syntax.Core.Code.condition && (← Likelihood.Reading.conditionSite? program).isSome then
    entries := entries ++ (← Density.Registry.consultFor .normalizable ``Ch.Syntax.Core.Code.condition)
  if entries.isEmpty then
    let named := match head with
      | some head => m!"`{MessageData.ofConstName head}`"
      | none => m!"its head"
    lines := lines.push m!"no `@[church]` normalizability lemma is registered for {named}"
  for entry in entries do
    let fact ← mkConstWithFreshMVarLevels entry.declName
    let label := m!"`{MessageData.ofConstName entry.declName}`"
    let outcome ← lawCandidate goal entry.declName do
      match ← applyReadinessFact goal fact program with
      | .closed => return .ok (`lawFact, [])
      | .openSides => return .error #[← sidesLine label]
      | .otherProgram => return .error #[m!"{label} is stated at another program"]
    match outcome with
    | .ok goals => return .ok goals
    | .error found => lines := lines ++ found
  let outcome ← lawCandidate goal ``Likelihood.Reading.closeConditionLaw do
    match ← Likelihood.Reading.closeConditionLaw goal program with
    | .closed rule =>
        return .ok (if rule == ``Density.Likelihood.condition_lawNormalizable_of_eq then `conditionPositive
          else `conditionCharged, [])
    | .refused found => return .error found
    | .absent => return .error #[]
  match outcome with
  | .ok goals => return .ok goals
  | .error found => lines := lines ++ found
  let outcome ← lawCandidate goal ``Sequential.MassCeiling.normalizable_of_eq do
    match ← Sequential.Reading.closeSequential goal program with
    | .closed obligations => return .ok (`sequential, obligations)
    | .refused line => return .error #[line]
    | .absent => return .error #[]
  match outcome with
  | .ok goals => return .ok goals
  | .error found => lines := lines ++ found
  unless (Ch.Surface.Under.read? program).isSome ||
      [``Ch.Syntax.Core.Phrase.weaken, ``Ch.Syntax.Core.Phrase.rename].any program.isAppOf do
    return .error lines
  let outcome ← lawCandidate goal ``transportReadiness do
    let some (lemma, route, next, opened) ← transportReadiness goal reading input program
        openSafety
      | return .error #[m!"`{program.getAppFn}` has no reading of its own program in reach"]
    match ← closeReadiness next openSafety with
    | .ok rest => return .ok (route, opened ++ rest)
    | .error found =>
        return .error (#[m!"`{MessageData.ofConstName lemma}` moves the obligation \
          to{indentExpr (← instantiateMVars (← next.getType))}"] ++ found)
  match outcome with
  | .ok goals => return .ok goals
  | .error found => return .error (lines ++ found)

/-- Close one normalizability obligation, at every input or at one: a source's
kernel at a raw environment. After the hypotheses and the registered lemmas, a
conditioning closes from its likelihood's bound and positivity
(`Reading.closeConditionLaw`), and any other bind chain of probabilities and
positive scores closes from the scores' ceilings (`Reading.closeSequential`).
A conditioning or chain the rules cannot close adds one line to the report.
Under `openSafety` the goals left include a moved obligation's program's
safety, for a caller whose step loop closes it. A refusal is one line, naming
the source and the open obligation. -/
def normalizableOutcome (goal : MVarId) (openSafety : Bool) :
    TacticM (Except (Array MessageData) (List MVarId)) := goal.withContext do
  let (everywhere, goal) ← if (← whnfD (← goal.getType)).isForall then
    let (input, goal) ← goal.intro1
    pure (some input, goal)
  else pure (none, goal)
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (reading, _) ← kernelReadiness? target
      | return .error
          #[m!"church_premise: expected a normalizability obligation{indentExpr target}"]
    match ← closeReadiness goal openSafety with
    | .ok goals => return .ok goals
    | .error lines =>
        let source ← (do return (← interpretationProgram? reading).getD reading)
        let obligation ← mkForallFVars (everywhere.toArray.map .fvar) target
        return .error #[m!"church_premise: a normalized projection needs its source's mass to \
          be positive and finite.\nsource:{indentExpr source}\nopen:{indentExpr obligation}\n\
          {MessageData.joinSep lines.toList "\n"}"]

/-- `normalizableOutcome`, leaving its goals or throwing its refusal. -/
def closeNormalizable (goal : MVarId) (openSafety : Bool := false) : TacticM Unit := do
  Likelihood.Reading.checkConditionRules
  match ← normalizableOutcome goal openSafety with
  | .ok goals => setGoals (← goals.filterM fun side => return !(← side.isAssigned))
  | .error lines =>
      countReadiness `refused
      throwError MessageData.joinSep lines.toList "\n"

/-- A promotion's safety holds its mass-one leaf at the body's safety it carries,
read at the body's denotation as reflection leaves it. -/
@[trust_claim] theorem promotedMass {context : Ch.Syntax.Core.Ctx} {result : Ch.Syntax.Type.Ty}
    {body : Ch.Syntax.Core.Code context .sfin result} {region : Ch.Meaning.Safe.Region context}
    (safe : Ch.Meaning.Safe (Ch.Syntax.Core.Code.promote body) region) :
    ∀ point : region.space.Carrier,
      Probability.Measure.Measure.IsProbability
        (((Ch.Meaning.Safe.denoteOn body region).get (Ch.Meaning.Safe.promote_body safe))
          point).val := fun point => by
  rw [← Ch.Meaning.Safe.meaningOn_eq_get]
  exact Ch.Meaning.Safe.promote_probability safe point

@[trust_claim] theorem promotedMassFor {context : Ch.Syntax.Core.Ctx} {result : Ch.Syntax.Type.Ty}
    {body : Ch.Syntax.Core.Code context .sfin result} {region : Ch.Meaning.Safe.Region context}
    (safe : Ch.Meaning.Safe (Ch.Syntax.Core.Code.promote body) region)
    (bodySafe : Ch.Meaning.Safe body region) :
    ∀ point : region.space.Carrier,
      Probability.Measure.Measure.IsProbability
        (((Ch.Meaning.Safe.denoteOn body region).get bodySafe).toFun point).val :=
  promotedMass safe

/-- A promotion safe everywhere stays safe everywhere under a substitution whose
images are pure. -/
@[trust_claim] theorem promote_subst {source target : Ch.Syntax.Core.Ctx}
    {result : Ch.Syntax.Type.Ty} {callee : Ch.Syntax.Core.Code source .sfin result}
    (substitution : Ch.Syntax.Binding.Substitution source target)
    (pure : ∀ {ty : Ch.Syntax.Type.Ty} (boundVar : Ch.Syntax.Core.Var source ty),
      Ch.Syntax.Core.Pure (substitution boundVar))
    (safe : Ch.Meaning.Safe (Ch.Syntax.Core.Code.promote callee) Probability.Measure.Set.univ) :
    Ch.Meaning.Safe (Ch.Syntax.Core.Code.promote (callee.subst substitution))
      Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.subst _ substitution (fun boundVar => Ch.Meaning.Safe.of_pure (pure boundVar) _)
    safe

/-- A promotion safe everywhere stays safe everywhere under a renaming. -/
@[trust_claim] theorem promote_rename {source target : Ch.Syntax.Core.Ctx}
    {result : Ch.Syntax.Type.Ty} {callee : Ch.Syntax.Core.Code source .sfin result}
    (contextMap : Ch.Syntax.Binding.Renaming source target)
    (safe : Ch.Meaning.Safe (Ch.Syntax.Core.Code.promote callee) Probability.Measure.Set.univ) :
    Ch.Meaning.Safe (Ch.Syntax.Core.Code.promote (callee.rename contextMap))
      Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.rename _ contextMap safe

/-- A promotion safe everywhere stays safe everywhere under a weakening. -/
@[trust_claim] theorem promote_weaken {context : Ch.Syntax.Core.Ctx} {result : Ch.Syntax.Type.Ty}
    {callee : Ch.Syntax.Core.Code context .sfin result} (bound : Ch.Syntax.Type.Ty)
    (safe : Ch.Meaning.Safe (Ch.Syntax.Core.Code.promote callee) Probability.Measure.Set.univ) :
    Ch.Meaning.Safe (Ch.Syntax.Core.Code.promote (callee.weaken bound))
      Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.rename _ _ safe

/-- The rule and route that move a promotion's safety to its callee, at a body
whose head is a substitution, renaming or weakening. -/
def massTransport? (body : Expr) : MetaM (Option (Name × Name)) := do
  return (← Ch.Surface.Program.Layer.PhraseLayer.peel? body).map fun
    | (.subst _, _) => (``promote_subst, `massSubst)
    | (.rename _, _) => (``promote_rename, `massRename)
    | (.weaken .., _) => (``promote_weaken, `massWeaken)

/-- The name a refusal reads for a generator: its callee's, beneath any stack of
substitutions, renamings and weakenings (`Ch.PhraseLayer`). -/
partial def generatorName (body : Expr) : MetaM Name := do
  if let some (_, inner) ← Ch.Surface.Program.Layer.PhraseLayer.peel? body then
    return ← generatorName inner
  return body.consumeMData.getAppFn.constName?.getD `generator

/-- A callee's safety everywhere from the readings in reach, or, under
`openSafety`, as a new goal. Answers the safety and the goals opened. -/
def calleeSafety? (callee : Expr) (openSafety : Bool) : TacticM (Option (Expr × List MVarId)) := do
  let (``Ch.Syntax.Core.Phrase, #[context, judgment]) := (← whnfR (← inferType callee)).getAppFnArgs
    | return none
  let ty := judgment.appArg!
  if let some reading ← readingFor? (← contextCarrierOf context) (← Density.Registry.carrierOf ty) callee then
    return some (← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.safe #[reading], [])
  unless openSafety do return none
  let safe ← mkFreshExprSyntheticOpaqueMVar (← Density.Registry.safeEverywhere callee)
  return some (safe, [safe.mvarId!])

/-- `promote (retry attempt)` safe from a registered retry acceptance `fact` of
`attempt` at the attempt's safety `safe` (`promote_retry_safe`), or, for an
acceptance stated of a reading, through that reading (`promote_retry`). -/
def retrySafeFrom? (fact attempt safe : Expr) (arguments premises : Array Expr) (lawSide : Bool) :
    MetaM (Option Expr) := do
  if lawSide then
    let reading := arguments.back!
    let readingType ← whnfR (← instantiateMVars (← inferType reading))
    unless readingType.isAppOfArity ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation 6 do
      return none
    unless ← isDefEq (readingType.getArg! 5) attempt do return none
    let built := mkAppN
      (mkConst ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.mk
        readingType.getAppFn.constLevels!)
      (readingType.getAppArgs.push safe)
    unless ← isDefEq reading built do return none
    let accepts := mkAppN fact arguments
    try
      let reading ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promote_retry
        #[built, accepts]
      return some (← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.safe #[reading])
    catch _ => return none
  else
    try
      return some (← mkAppM ``Ch.Meaning.Retry.Rule.promote_retry_safe
        #[attempt, safe, mkAppN fact premises])
    catch _ => return none

/-- The program beneath a phrase's renamings, weakenings and substitutions. -/
partial def layerBase (phrase : Expr) : MetaM Expr := do
  let some (_, inner) ← Ch.Surface.Program.Layer.PhraseLayer.peel? phrase | return phrase
  layerBase inner

/-- The program beneath `phrase`'s renamings, weakenings and substitutions, one
substitution standing for all of them, and a proof that the program under it is
`phrase`. A renaming or weakening `ρ` enters as `σ.rename ρ`
(`Phrase.rename_subst`), a substitution `τ` as `σ.comp τ` (`Phrase.subst_comp`),
starting from `Substitution.id` (`Phrase.subst_id`). -/
partial def layerSubstitution (phrase : Expr) : MetaM (Expr × Expr × Expr) := do
  let some (layer, inner) ← Ch.Surface.Program.Layer.PhraseLayer.peel? phrase | do
    let (``Ch.Syntax.Core.Phrase, #[context, _]) := (← whnfR (← inferType phrase)).getAppFnArgs
      | throwError "not a phrase{indentExpr phrase}"
    return (phrase, mkApp (mkConst ``Ch.Syntax.Binding.Substitution.id) context,
      ← mkAppM ``Ch.Syntax.Core.Phrase.subst_id #[phrase])
  let (base, substitution, moves) ← layerSubstitution inner
  let innerType ← inferType inner
  if let some contextMap := layer.renaming? then
    let outer ← withLocalDeclD `phrase innerType fun bound => do
      mkLambdaFVars #[bound] (← mkAppM ``Ch.Syntax.Core.Phrase.rename #[bound, contextMap])
    let pushed ← mkAppM ``Ch.Syntax.Core.Phrase.rename_subst #[base, substitution, contextMap]
    return (base, ← mkAppM ``Ch.Syntax.Binding.Substitution.rename #[substitution, contextMap],
      ← mkEqTrans (← mkEqSymm pushed) (← mkCongrArg outer moves))
  let .subst applied := layer | throwError "unreachable layer"
  let outer ← withLocalDeclD `phrase innerType fun bound => do
    mkLambdaFVars #[bound] (← mkAppM ``Ch.Syntax.Core.Phrase.subst #[bound, applied])
  let composed ← mkAppM ``Ch.Syntax.Core.Phrase.subst_comp #[base, substitution, applied]
  return (base, ← mkAppM ``Ch.Syntax.Binding.Substitution.comp #[substitution, applied],
    ← mkEqTrans (← mkEqSymm composed) (← mkCongrArg outer moves))

/-- A registered acceptance stated of a reading of the program beneath
`attempt`'s layers gives `promote (retry attempt)` safety everywhere, through the
one substitution that stands for the layers (`layerSubstitution`) and one purity
check of its images (`RetryAccepts.promote_subst`). Answers the safety and the
goals opened. -/
def layeredRetrySafe? (fact : Expr) (arguments : Array Expr) (attempt : Expr)
    (openSafety : Bool) : TacticM (Option (Expr × List MVarId)) := do
  let (base, substitution, moves) ← layerSubstitution attempt
  let reading := arguments.back!
  let readingType ← whnfR (← instantiateMVars (← inferType reading))
  unless readingType.isAppOfArity ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation 6 do
    return none
  unless ← isDefEq (readingType.getArg! 5) base do return none
  let some (safe, opened) ← calleeSafety? base openSafety | return none
  let built := mkAppN
    (mkConst ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.mk
      readingType.getAppFn.constLevels!)
    (readingType.getAppArgs.push safe)
  unless ← isDefEq reading built do return none
  let (``Ch.Syntax.Core.Phrase, #[context, _]) := (← whnfR (← inferType attempt)).getAppFnArgs
    | return none
  let rule := ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts.promote_subst
  let lemma ← mkConstWithFreshMVarLevels rule
  let (parameters, _, _) ← forallMetaTelescopeReducing (← inferType lemma)
  let names := binderNames (← getConstInfo rule).type #[]
  let parameter (binder : Name) : Expr := parameters[names.idxOf binder]!
  unless ← isDefEq (parameter `a) built <&&> isDefEq (parameter `accepts) (mkAppN fact arguments) <&&>
      isDefEq (parameter `target) (← contextCarrierOf context) <&&>
      isDefEq (parameter `substitution) substitution <&&> isDefEq (parameter `moves) moves do
    return none
  unless ← closeImageSides (parameter `pure).mvarId! do return none
  (parameter `images).mvarId!.assign
    (← imagesOfPure (← inferType (parameter `images)) (parameter `pure))
  return some (← instantiateMVars (mkAppN lemma parameters), opened)

/-- `promote (retry attempt)`'s safety on `region` from a registered retry
acceptance of the program beneath `attempt`'s layers: one stated of a reading
is carried out through the layers (`layeredRetrySafe?`); one stated of the
attempt itself takes its safety everywhere from the readings in reach or, under
`openSafety`, as a new goal. -/
def massRetry (goal : MVarId) (projected attempt region : Expr) (openSafety : Bool) :
    TacticM LawCandidate := do
  let some head ← Density.Registry.termHead? (← layerBase attempt)
    | return .error #[m!"church_premise: the retried attempt names no program{indentExpr attempt}"]
  for entry in ← Density.Registry.consultFor .termination head do
    let saved ← saveState
    let fact ← mkConstWithFreshMVarLevels entry.declName
    let (arguments, _, conclusion) ← forallMetaTelescope (← inferType fact)
    let premises := arguments.pop
    let found? ← if conclusion.isAppOf
        ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.RetryAccepts then
      try layeredRetrySafe? fact arguments attempt openSafety catch _ => pure none
    else
      match ← calleeSafety? attempt openSafety with
      | some (safe, opened) =>
          pure ((← retrySafeFrom? fact attempt safe arguments premises false).map (·, opened))
      | none => pure none
    if let some (retry, opened) := found? then
      let proof ← Density.Registry.safeOn retry projected region
      if ← isDefEq (← inferType proof) (← goal.getType) then
        goal.assignChecked proof
        let left ← premises.filterMapM fun premise => do
          let .mvar hole ← instantiateMVars premise | return none
          return if ← hole.isAssigned then none else some hole
        return .ok (`massRetry, opened ++ left.toList)
    saved.restore
  return .error #[m!"church_premise: no registered retry acceptance of{indentExpr attempt}\n\
    reads the promotion of its retry"]

/-- `promote body`'s safety at `body = normalizeOk source`, from the source's
readiness, read on `region`. -/
def massNormalizeOk (goal : MVarId) (projected source region : Expr) (safe? : Option Expr)
    (openSafety : Bool) : TacticM LawCandidate := do
  let environment ← contextCarrierOf (projected.getArg! 0)
  let result ← Density.Registry.carrierOf (projected.getArg! 1)
  let reading? ← match safe? with
    | some safe =>
        if ← Density.Registry.isUniv region then
          pure (some (← readingOf environment result source (← normalizedSourceSafety safe)))
        else readingFor? environment result source
    | none => readingFor? environment result source
  let some sourceReading := reading?
    | return .error #[m!"church_premise: the normalized source{indentExpr source}\n\
        has no safe reading in reach"]
  let builder ← mkConstWithFreshMVarLevels
    ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.promoteNormalizeOk
  let (arguments, binders, _) ← forallMetaTelescopeReducing (← inferType builder)
  let #[reading, ready] := (arguments.zip binders).filterMap fun (argument, binder) =>
      if binder.isExplicit then some argument else none
    | return .error #[m!"church_premise: `promoteNormalizeOk` takes a source reading and \
        its readiness"]
  unless ← isDefEq reading sourceReading do
    return .error
      #[m!"church_premise: the normalized source's reading does not fit{indentExpr sourceReading}"]
  match ← normalizableOutcome ready.mvarId! openSafety with
  | .error lines => return .error lines
  | .ok goals =>
      let promoted ← instantiateMVars (mkAppN builder arguments)
      let safety ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.safe #[promoted]
      let some (program, _) ← Density.Registry.safeGoal? (← inferType safety)
        | return .error #[m!"church_premise: the promoted projection has no safety"]
      goal.assignChecked (← Density.Registry.safeOn safety program region)
      return .ok (`massNormalizeOk, goals)

/-- Close `Safe (promote body) region` by the first route that applies: a
normalized projection's readiness, a generator's rows, or, at a substitution,
renaming or weakening, the same at the callee everywhere and then the generator's
rows at the body as substituted, since the callee may lack the mass at an
environment the substitution never reaches. `safe?` is the body's own safety on
`region`, when the goal holds one. Answers the routes taken, outermost first, and
the goals left, or the lines of every route that applied and refused. A body no
route applies to answers no lines. -/
partial def closeMassSafety (goal : MVarId) (safe? : Option Expr) (openSafety : Bool)
    (safetyGoals : List MVarId := []) :
    TacticM (Except (Array MessageData) (List Name × List MVarId)) := goal.withContext do
  let some (program, region) ← Density.Registry.safeGoal? (← instantiateMVars (← goal.getType))
    | return .error #[m!"church_premise: not a promotion's safety"]
  let projected ← whnfR program
  let (``Ch.Syntax.Core.Phrase.promote, #[_, _, body]) := projected.getAppFnArgs
    | return .error #[m!"church_premise: not a promotion's safety"]
  let routes ← IO.mkRef ([] : List Name)
  let mut lines : Array MessageData := #[]
  if let some source ← Density.Registry.normalizedBodySource? body then
    let outcome ← lawCandidate goal ``massNormalizeOk do
      routes.set [`massNormalizeOk]
      massNormalizeOk goal projected source region safe? openSafety
    match outcome with
    | .ok goals => return .ok (← routes.get, safetyGoals ++ goals)
    | .error found => lines := lines ++ found
  if body.consumeMData.isAppOf ``Ch.Surface.Derived.Retry.retry then
    let attempt := body.consumeMData.appArg!.consumeMData
    let outcome ← lawCandidate goal ``Ch.Meaning.Retry.Rule.promote_retry_safe do
      routes.set [`massRetry]
      massRetry goal projected attempt region openSafety
    match outcome with
    | .ok goals => return .ok (← routes.get, goals)
    | .error found => lines := lines ++ found
  let transport? ← massTransport? body
  let readGenerator (safe : Expr) : TacticM (Except (Array MessageData) (List MVarId)) :=
    lawCandidate goal ``Generator.closeGenerator do
      routes.set [`generatorMass]
      match ← Generator.closeGenerator (← generatorName body) body safe region with
      | .closed proof =>
          goal.assignChecked proof
          return .ok (`generatorMass, safetyGoals)
      | .refused found => return .error (found.map (m!"church_premise: {·}"))
      | .absent => return .error #[]
  if let (none, some safe) := (transport?, safe?) then
    if ← Generator.isGenerator body then
      match ← readGenerator safe with
      | .ok goals => return .ok (← routes.get, goals)
      | .error found => lines := lines ++ found
  let some (rule, route) := transport? | return .error lines
  let outcome ← lawCandidate goal rule do
    let function ← mkConstWithFreshMVarLevels rule
    let (arguments, _, conclusion) ← forallMetaTelescopeReducing (← inferType function)
    unless ← isDefEq conclusion (← Density.Registry.safeEverywhere projected) do
      return .error #[m!"church_premise: `{route}` does not fit{indentExpr projected}"]
    let names := binderNames (← getConstInfo rule).type #[]
    let argument (binder : Name) : Expr := arguments[names.idxOf binder]!
    if rule == ``promote_subst then
      unless ← closeImageSides (argument `pure).mvarId! do
        return .error #[m!"church_premise: a substitution moves a promotion's mass to its \
          callee only when every image is shown pure, and these are not:\
          {indentExpr (← instantiateMVars (argument `substitution))}"]
    let callee ← instantiateMVars (argument `callee)
    let some (calleeSafe, opened) ← calleeSafety? callee openSafety
      | return .error #[m!"church_premise: only a callee safe at every environment moves its \
          mass, and none is in reach for{indentExpr callee}"]
    let next := argument `safe
    match ← closeMassSafety next.mvarId! (some calleeSafe) openSafety opened with
    | .ok (inner, rest) =>
        let moved ← instantiateMVars (mkAppN function arguments)
        goal.assignChecked (← Density.Registry.safeOn moved projected region)
        routes.set (route :: inner)
        return .ok (route, rest)
    | .error found =>
        let moved := m!"church_premise: `{route}` moves the mass to the callee{indentExpr callee}"
        return .error (if found.isEmpty then #[m!"{moved}\nand no rule reads it"]
          else #[moved] ++ found)
  match outcome with
  | .ok goals => return .ok (← routes.get, goals)
  | .error found => lines := lines ++ found
  if let some safe := safe? then
    if ← Generator.isGenerator body then
      match ← readGenerator safe with
      | .ok goals => return .ok (← routes.get, goals)
      | .error found => lines := lines ++ found
  return .error lines

/-- Close a promotion's mass-one leaf, `∀ point, IsProbability ((denoteOn body
region).get safe point).val`, which reflection leaves at a `promote`: from the
safety of `promote body` on the leaf's region (`closeMassSafety`), which holds
the leaf as its mass. Answers the routes taken. A refusal throws once, with
every line. Under `openSafety` the goals left include a callee's safety, for a
caller whose step loop closes it. -/
def closeMassOne (goal : MVarId) (openSafety : Bool := false) : TacticM (List Name) :=
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (denotation, safe) := Density.Registry.massReading? target
      | throwError "church_premise: expected a promotion's mass{indentExpr target}"
    let body := denotation.getArg! 2
    let region := denotation.getArg! 3
    let projected ← mkAppM ``Ch.Syntax.Core.Phrase.promote #[body]
    let safety ← mkFreshExprSyntheticOpaqueMVar
      (← mkAppM ``Ch.Meaning.Safe #[projected, region])
    Likelihood.Reading.checkConditionRules
    match ← closeMassSafety safety.mvarId! (some safe) openSafety with
    | .ok (routes, goals) =>
        let proof ← mkAppM ``promotedMassFor #[safety, safe]
        unless ← isDefEq (← inferType proof).headBeta target do
          throwError "church_premise: the promoted projection's mass is not the leaf{indentExpr target}"
        goal.assignChecked proof
        setGoals (← goals.filterM fun side => return !(← side.isAssigned))
        return routes
    | .error lines =>
        countReadiness `refused
        if lines.isEmpty then
          throwError "church_premise: a `promote` needs its body's mass to be one at every \
          environment, and has a rule at a normalized projection `normalizeOk`, at \
          `promote (fix …)` with subcritical rows, at `promote (retry attempt)` with a \
          registered acceptance of its attempt, and at a substitution, renaming or \
          weakening of a callee safe everywhere.\nbody:{indentExpr body}"
        throwError MessageData.joinSep lines.toList "\n"

/-- Close the premise the fold leaves: units and pairs structurally, and each
normalizability proposition from the registry. -/
partial def closePremise (goal : MVarId) : TacticM Unit := goal.withContext do
  let type ← whnfD (← instantiateMVars (← goal.getType))
  match type.getAppFnArgs with
  | (``PUnit, _) => goal.assignChecked (mkConst ``PUnit.unit (type.getAppFn.constLevels!))
  | (``True, _) => goal.assignChecked (mkConst ``True.intro)
  | (``Ch.Syntax.FirstOrder, #[ty]) =>
      let some carrier ← availableCarrier? ty
        | throwError "church_premise: no first-order carrier{indentExpr ty}"
      goal.assignChecked carrier
  | (``PProd, _) | (``PSigma, _) | (``And, _)
  | (``RePPL.Refinement.Held, _) =>
      -- In source order, so a dependent tail sees the head it depends on.
      let goals ← goal.constructor { newGoals := .all }
      for goal in goals do
        unless ← goal.isAssigned do closePremise goal
  | _ =>
      if (Density.Registry.massBody? type).isSome then discard <| closeMassOne goal
      else if ← isNormalizability type then closeNormalizable goal
      else if ← RePPL.Meta.Kernel.reflByKernel? goal then pure ()
      else throwError "church_premise: open obligation{indentExpr type}"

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
syntax:max (name := churchBracketNotation) "⟦" term (" ∣ " term)? "⟧" : term

syntax (name := churchBracket) "church_bracket% " term (" with " term)? : term

/-- The kernel the fold builds for a program, at the premise given or found. -/
def elabProgramKernel (program : Expr) (premise? : Option Syntax) : TermElabM Expr := do
  let type ← whnfR (← inferType program)
  let (``Ch.Syntax.Core.Phrase, #[context, judgment]) := type.getAppFnArgs
    | throwError "⟦⟧: expected a continuous Church program or an interpretation, \
        got{indentExpr type}"
  let (``Ch.Syntax.Core.Judgment.code, #[grade, ty]) := (← whnfR judgment).getAppFnArgs
    | throwError "⟦⟧: expected a computation, got{indentExpr type}"
  let plan ← mkAppM ``Ch.Meaning.Safe.build? #[program, ← Density.Registry.wholeSpace program]
  let premiseType ← mkAppM ``Refinement.Premise #[plan]
  let premiseSyntax ← match premise? with
    | some premise => pure ⟨premise⟩
    | none => `(by church_premise)
  let premise ← Term.elabTermEnsuringType premiseSyntax premiseType
  Term.synthesizeSyntheticMVarsNoPostponing
  let evidence ← mkAppM ``Refinement.reconstruct #[plan, premise]
  let reading ← mkAppOptM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.mk
    #[some context, some grade, some ty, some (← contextCarrierOf context),
      some (← Density.Registry.carrierOf ty), some program, some evidence]
  mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel #[reading]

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
          mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel #[value]
        else if (← whnfR (← inferType value)).isAppOf ``Ch.Syntax.Core.Phrase then
          elabProgramKernel value premise?
        else
          saved.restore
          Term.elabTerm (← `(Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel $x)) none
    | none => Term.elabTerm (← `(Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel $x)) none

macro_rules
  | `(⟦$program ∣ $premise⟧) => `(church_bracket% $program with $premise)
  | `(⟦$x⟧) => `(church_bracket% $x)

open PrettyPrinter.Delaborator SubExpr in
/-- A constructed first-order reading prints at the program it reads. -/
@[delab app.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel]
meta def delabProgramKernel : Delab := whenPPOption getPPNotation do
  let expression ← getExpr
  let some (_, reading) ← Density.Registry.kernelProjection? expression | failure
  guard (reading.isAppOf ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.mk)
  let program ← withNaryArg 5 delab
  `(⟦$program⟧)

end RePPL.Inference.Derive.Bracket

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
