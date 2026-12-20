module

public import Lean.Data.Json
public import Lean.Elab.Tactic.Basic
public import RePPL.Inference.Core.Answer
public import RePPL.Inference.Density.Registry
public meta import RePPL.Inference.Density.Registry
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Setup
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Setup
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

/-! # Runtime `derive` observer

Opt-in runtime instrumentation for `derive` and `apply_rule` (Direction 35, U6):
per-node candidate attempt counters keeping failed and restored attempts with
separate inclusive and exclusive heartbeat counts, selection records by
declaration, exhibit, and ledger, and a complete-answer (`SummaryKind.answer`)
tie counter for the Q4 audit.

The observer is off by default and gated by one constant `IO.Ref` check
(`isActive`), enabled either at runtime via `REPPL_DERIVE_OBSERVE` (with
optional JSONL output to `REPPL_DERIVE_OBSERVE_OUT`) or in-process via
`withRecording` for deterministic tests. Because its state lives in an `IO.Ref`
outside Lean's `SavedState`, backtracking restores never discard recorded
attempts. -/

namespace RePPL.Inference.Derive.Observer

open Lean Meta Elab Tactic

/-- One active candidate attempt on the runtime observation stack. -/
structure AttemptFrame where
  declaration : Name
  site : String
  startHeartbeats : Nat
  childInclusiveHeartbeats : Nat := 0
  deriving Inhabited, Repr

/-- Completed record of one candidate attempt, including failed and restored
attempts, with inclusive and exclusive heartbeat counts separated. -/
structure AttemptRecord where
  declaration : Name
  site : String
  succeeded : Bool
  restored : Bool
  inclusiveHeartbeats : Nat
  exclusiveHeartbeats : Nat
  deriving Inhabited, Repr

/-- Recorded rule or algorithm selection made by `derive`, `derive using`,
`apply_rule`, or an `answer` fact. -/
structure SelectionRecord where
  origin : String
  owner : String
  site : String
  declaration : Name
  exhibit : Option String := none
  ledger : Array Name := #[]
  deriving Inhabited, Repr

/-- Recorded goal where two or more registered `@[church]` `answer` facts each
close the goal (Q4 tie count). -/
structure AnswerTieRecord where
  owner : String
  site : String
  declarations : Array Name
  exhibits : Array (Option String)
  deriving Inhabited, Repr

/-- Accumulated runtime observer state. -/
structure State where
  stack : Array AttemptFrame := #[]
  attempts : Array AttemptRecord := #[]
  selections : Array SelectionRecord := #[]
  answerTies : Array AnswerTieRecord := #[]
  deriving Inhabited, Repr

/-- Whether `REPPL_DERIVE_OBSERVE` enabled observation at process startup. -/
initialize envEnabled : Bool ← do
  match ← IO.getEnv "REPPL_DERIVE_OBSERVE" with
  | some value =>
      let trimmed := value.trimAscii.toString
      return !trimmed.isEmpty && trimmed != "0" && trimmed != "false"
  | none => return false

/-- Optional JSONL file path from `REPPL_DERIVE_OBSERVE_OUT`. -/
initialize envOutPath : Option String ← do
  match ← IO.getEnv "REPPL_DERIVE_OBSERVE_OUT" with
  | some value =>
      let trimmed := value.trimAscii.toString
      return if trimmed.isEmpty then none else some trimmed
  | none => return none

/-- Active observer state (`none` when off). -/
initialize activeState : IO.Ref (Option State) ←
  IO.mkRef (if envEnabled then some {} else none)

/-- Constant-time check for whether observation is active. -/
@[inline] def isActive : BaseIO Bool :=
  return (← activeState.get).isSome

/-- Run `action` with a fresh observer state and return the recorded telemetry,
restoring whatever observer state was active beforehand. -/
def withRecording {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadFinally m] (action : m α) : m (α × State) := do
  let previous ← (activeState.get : BaseIO (Option State))
  (activeState.set (some {}) : BaseIO Unit)
  try
    let value ← action
    let recorded := (← (activeState.get : BaseIO (Option State))).getD {}
    return (value, recorded)
  finally
    (activeState.set previous : BaseIO Unit)

/-- Pretty-print a goal's site expression without failing observation. -/
def formatSite (goal : MVarId) (site : Expr) : MetaM String :=
  try
    goal.withContext do
      return (← Meta.ppExpr (← instantiateMVars site)).pretty
  catch _ =>
    return toString site

/-- Extract and pretty-print the exhibit of an assigned `Core.Answer` goal, if
the goal produces an `Answer`. -/
def exhibitOf? (goal : MVarId) : MetaM (Option String) :=
  try
    goal.withContext do
      unless ← goal.isAssigned do return none
      let target ← whnfR (← instantiateMVars (← goal.getType))
      unless target.isAppOfArity ``Core.Answer 4 do return none
      let term ← instantiateMVars (.mvar goal)
      let exhibit ← mkProjection term `exhibit
      let reduced ← whnfR exhibit
      return some (← Meta.ppExpr reduced).pretty
  catch _ =>
    return none

/-- Push an attempt frame onto the observer stack at candidate entry. -/
def beginAttempt (declaration : Name) (site : String) : BaseIO Unit := do
  let startHeartbeats ← IO.getNumHeartbeats
  activeState.modify fun
    | some state =>
        some { state with
          stack := state.stack.push { declaration, site, startHeartbeats } }
    | none => none

/-- Pop the active attempt frame at candidate exit, recording inclusive and
exclusive heartbeats and accounting inclusive work against any enclosing parent
attempt. -/
def endAttempt (succeeded restored : Bool) : BaseIO Unit := do
  let finishHeartbeats ← IO.getNumHeartbeats
  activeState.modify fun
    | some state =>
        match state.stack.back? with
        | none => some state
        | some frame =>
            let stack := state.stack.pop
            let inclusive := finishHeartbeats - frame.startHeartbeats
            let exclusive := inclusive - frame.childInclusiveHeartbeats
            let stack :=
              if h : stack.size > 0 then
                let idx := stack.size - 1
                let parent := stack[idx]
                stack.set idx
                  { parent with
                    childInclusiveHeartbeats := parent.childInclusiveHeartbeats + inclusive }
              else stack
            let record : AttemptRecord :=
              { declaration := frame.declaration, site := frame.site,
                succeeded, restored,
                inclusiveHeartbeats := inclusive, exclusiveHeartbeats := exclusive }
            some { state with stack, attempts := state.attempts.push record }
    | none => none

/-- Record one selected rule, algorithm, or fact application. -/
def recordSelection (origin : String) (owner : Option Name) (goal : MVarId) (site : Expr)
    (declaration : Name) (ledger : Array Name := #[]) : MetaM Unit := do
  unless ← isActive do return
  let siteText ← formatSite goal site
  let exhibit ← exhibitOf? goal
  let ownerText := (owner.map (·.toString)).getD ""
  activeState.modify fun
    | some state =>
        some { state with
          selections := state.selections.push
            { origin, owner := ownerText, site := siteText, declaration, exhibit, ledger } }
    | none => none

/-- Record a goal where multiple registered `@[church]` `answer` facts close
the goal. -/
def recordAnswerTie (owner : Option Name) (goal : MVarId) (site : Expr)
    (declarations : Array Name) (exhibits : Array (Option String)) : MetaM Unit := do
  unless ← isActive do return
  let siteText ← formatSite goal site
  let ownerText := (owner.map (·.toString)).getD ""
  activeState.modify fun
    | some state =>
        some { state with
          answerTies := state.answerTies.push
            { owner := ownerText, site := siteText, declarations, exhibits } }
    | none => none

/-- Serialize an attempt record to JSON. -/
def AttemptRecord.toJson (record : AttemptRecord) : Json :=
  Json.mkObj [
    ("declaration", Json.str record.declaration.toString),
    ("site", Json.str record.site),
    ("succeeded", Json.bool record.succeeded),
    ("restored", Json.bool record.restored),
    ("inclusiveHeartbeats", Json.num record.inclusiveHeartbeats),
    ("exclusiveHeartbeats", Json.num record.exclusiveHeartbeats)
  ]

/-- Serialize a selection record to JSON. -/
def SelectionRecord.toJson (record : SelectionRecord) : Json :=
  Json.mkObj [
    ("origin", Json.str record.origin),
    ("owner", Json.str record.owner),
    ("site", Json.str record.site),
    ("declaration", Json.str record.declaration.toString),
    ("exhibit", match record.exhibit with | some value => Json.str value | none => Json.null),
    ("ledger", Json.arr (record.ledger.map fun name => Json.str name.toString))
  ]

/-- Serialize a complete-answer tie record to JSON. -/
def AnswerTieRecord.toJson (record : AnswerTieRecord) : Json :=
  Json.mkObj [
    ("owner", Json.str record.owner),
    ("site", Json.str record.site),
    ("declarations", Json.arr (record.declarations.map fun name => Json.str name.toString)),
    ("exhibits", Json.arr (record.exhibits.map fun
      | some value => Json.str value
      | none => Json.null))
  ]

/-- Serialize an observer state summary to JSON. -/
def State.toJson (state : State) : Json :=
  Json.mkObj [
    ("schema", Json.str "reppl.derive-observer/v1"),
    ("attemptCount", Json.num state.attempts.size),
    ("selectionCount", Json.num state.selections.size),
    ("answerTieCount", Json.num state.answerTies.size),
    ("attempts", Json.arr (state.attempts.map AttemptRecord.toJson)),
    ("selections", Json.arr (state.selections.map SelectionRecord.toJson)),
    ("answerTies", Json.arr (state.answerTies.map AnswerTieRecord.toJson))
  ]

/-- Append the buffered observation snapshot as one JSON line to
`REPPL_DERIVE_OBSERVE_OUT` when configured, then clear the flushed records. -/
def flushIfConfigured : IO Unit := do
  let some path := envOutPath | return
  let some state ← activeState.get | return
  if state.attempts.isEmpty && state.selections.isEmpty && state.answerTies.isEmpty then
    return
  let line := state.toJson.compress ++ "\n"
  let handle ← IO.FS.Handle.mk path .append
  handle.putStr line
  handle.flush
  activeState.modify fun
    | some current =>
        some { current with attempts := #[], selections := #[], answerTies := #[] }
    | none => none

end RePPL.Inference.Derive.Observer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
