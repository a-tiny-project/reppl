module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Replace
public meta import RePPL.Ch.Surface.Marks
public meta import RePPL.Ch.Surface.Core
public meta import RePPL.Ch.Surface.Strengthen
public import RePPL.Inference.Marginal.Frame
public import RePPL.Inference.Marginal.Frame.Exchange
public import RePPL.Inference.Marginal.Frame.Reading.Drops
public import RePPL.Inference.Marginal.Frame.Settle
public meta import RePPL.Inference.Marginal.Frame.Settle
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Marginal.Frame.Step

open Lean Elab Tactic Meta

meta def scopeKey : Name := `chScope

meta def packed (names : List Name) : Name :=
  names.foldl (fun whole name => Name.mkStr whole (name.toString (escape := false))) .anonymous

meta partial def scope? : Expr → Option (List Name)
  | .mdata data inner =>
      match data.find scopeKey with
      | some (.ofName names) => some names.components
      | _ => scope? inner
  | _ => none

meta partial def dropScope (source : Expr) : Expr :=
  source.replace fun
    | .mdata data inner =>
        if (data.find scopeKey).isSome then
          let data := data.erase scopeKey
          some (if data.isEmpty then dropScope inner else .mdata data (dropScope inner))
        else none
    | _ => none

meta def withScope (names : List Name) (source : Expr) : Expr :=
  let scope := KVMap.empty.setName scopeKey (packed names)
  match source with
  | .mdata data inner =>
      if (data.find RePPL.Ch.Surface.Core.binderKey).isSome then .mdata data (mkMData scope inner)
      else mkMData scope (.mdata data inner)
  | other => mkMData scope other

meta partial def contextSize (context : Expr) : MetaM (Option Nat) := do
  let context ← whnf context
  match context.getAppFnArgs with
  | (``List.nil, _) => return some 0
  | (``List.cons, #[_, _, rest]) => return (· + 1) <$> (← contextSize rest)
  | _ => return none

meta def judgment? (goal : MVarId) : MetaM (Option (Expr × Expr)) := do
  let target ← whnfR (← instantiateMVars (← goal.getType))
  if target.isAppOfArity ``J 14 then return some (target.getArg! 10, target.getArg! 11)
  return none

meta def sourceSize? (frame : Expr) : MetaM (Option Nat) := do
  let frameType ← whnf (← inferType frame)
  if frameType.isAppOfArity ``Frame 2 then contextSize (frameType.getArg! 1) else return none

meta partial def marks : Expr → List Name
  | .mdata data inner =>
      match data.find RePPL.Ch.Surface.Core.binderKey with
      | some (.ofName mark) => mark.getRoot :: marks inner
      | _ => marks inner
  | _ => []

meta def extend (outer : Array Name) (size : Nat) (source : Expr) : Array Name := Id.run do
  let mut names := outer.extract 0 size
  for level in [names.size:size] do
    names := names.push (Name.mkSimple s!"x{level}")
  let mut level := size
  for mark in (marks source).take (size - outer.size) do
    level := level - 1
    unless mark.isAnonymous do names := names.set! level mark
  return names

meta def names (frame source : Expr) : MetaM (Array Name) := do
  let some size ← sourceSize? frame | return #[]
  if let some scope := scope? source then
    if scope.length == size then return scope.toArray
  if let some declared ← RePPL.Ch.Surface.Core.parameterNames? (dropScope source) then
    if declared.length == size then return declared.toArray
  return extend #[] size source

meta def loopNames (outer : Array Name) (mark : Name) : Array Name :=
  match RePPL.Ch.Surface.Marks.readFoldMark mark with
  | some (_, _, element, state) =>
      let stateName := match state with
        | [name] => name
        | _ => Name.mkSimple s!"x{outer.size}"
      (outer.push stateName).push element
  | none => outer

meta partial def annotate (outer : Array Name) (size : Nat) (source : Expr) : MetaM Expr := do
  let names := extend outer size source
  let rec inside (loop : Array Name) (phrase : Expr) : MetaM Expr := do
    match phrase with
    | .mdata data inner =>
        let loop := match data.find RePPL.Ch.Surface.Core.foldKey with
          | some (.ofName mark) => loopNames names mark
          | _ => loop
        return .mdata data (← inside loop inner)
    | _ =>
        if (RePPL.Ch.Surface.Marks.phraseApp? phrase).isNone then return phrase
        let mut arguments := phrase.getAppArgs
        for position in [:arguments.size] do
          let argument := arguments[position]!
          if argument.isLambda || argument.hasLooseBVars then continue
          let some (context, .code ..) ← RePPL.Ch.Surface.Core.viewType (← inferType argument)
            | continue
          let some inner ← contextSize context | continue
          if size ≤ inner then
            arguments := arguments.set! position
              (← annotate (if inner == size + 2 then loop else names) inner argument)
        return mkAppN phrase.getAppFn arguments
  return withScope names.toList (← inside names source)

meta partial def opened : Expr → MetaM Expr
  | .mdata data inner => return .mdata data (← opened inner)
  | source => do
      if (RePPL.Ch.Surface.Marks.phraseApp? source).isSome then return source
      match ← unfoldDefinition? source with
      | some body => opened body.headBeta
      | none => return source

meta def rescope (outer : Array Name) (goal : MVarId) : MetaM MVarId := do
  let goal ← Settle.settle goal
  goal.withContext do
  if ← goal.isAssigned then return goal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``J 14 do return goal
  let source := target.getArg! 11
  let some size ← sourceSize? (target.getArg! 10) | return goal
  if let some scope := scope? source then
    if scope.length == size then return goal
  let marked ← annotate outer size (← opened (dropScope source))
  goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 11 marked))

meta def withNames (step : TacticM Unit) : TacticM Unit := do
  let goal ← getMainGoal
  let outer ← goal.withContext do
    match ← judgment? goal with
    | some (frame, source) => return some (← names frame source)
    | none => return none
  step
  let some outer := outer | return
  let mut goals := #[]
  for goal in ← getGoals do
    goals := goals.push (← rescope outer goal)
  setGoals goals.toList

syntax (name := withNamesStep) "with_names " tacticSeq : tactic

@[tactic withNamesStep] meta def evalWithNames : Tactic := fun stx =>
  withNames (evalTactic stx[1])

/-- `unrecovered tactics` runs the tactics with error recovery off, so the
first error in a term they elaborate stops the step: with recovery on, Lean
logs it, goes on, and reports the goals the term would have closed. -/
syntax (name := unrecoveredStep) "unrecovered " tacticSeq : tactic

@[tactic unrecoveredStep] meta def evalUnrecovered : Tactic := fun stx =>
  withoutRecover (evalTactic stx[1])

scoped syntax (name := readCode) "read_code" : tactic

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Binding in
@[tactic readCode] meta def evalReadCode : Tactic := fun _ =>
  liftMetaTactic fun goal => do
    let some (_, left, _) := (← instantiateMVars (← goal.getType)).eq? | failure
    let (``Frame.translate, #[_, _, frame, judgment, phrase]) := left.getAppFnArgs | failure
    unless (← whnfR judgment).isAppOf ``Judgment.code do failure
    let (``Frame.mk, #[residual, _, latents, _, reads]) := (← whnf frame).getAppFnArgs | failure
    let image ← mkAppM ``Reads.subst #[reads]
    let called ← mkAppM ``Phrase.subst #[phrase, image]
    let (ready, same) ← Materialize.Cache.certified called { applied := true }
    let thin ← mkAppOptM ``Reading.frontThin #[some residual, some latents]
    let some (_, drops) ← RePPL.Ch.Surface.Strengthen.dropsCertificate? thin ready | failure
    goal.apply (← mkAppM ``Reading.renameOption_of_drops #[same, drops])

macro "seq_step" : tactic => `(tactic| with_names first
  | apply J.seq
  | apply RePPL.Inference.Marginal.Frame.Exchange.J.tail)

end RePPL.Inference.Marginal.Frame.Step

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
