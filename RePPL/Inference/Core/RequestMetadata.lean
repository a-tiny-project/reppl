module

public meta import Lean.Elab.Command
public meta import Std.Do.Triple.SpecLemmas
public import RePPL.Ch.Registry.Arguments
import RePPL.Ch.Registry.Provenance
public import RePPL.Inference.Core.RequestMetadata.State
public meta import RePPL.Ch.Registry.Arguments
public meta import RePPL.Inference.Core.RequestMetadata.State
public meta import RePPL.Ch.Registry.Provenance
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.ReduceEval
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ReduceEval
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
import all Lean.ParserCompiler
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.ParserCompiler
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Inference.Core.RequestMetadata

open Lean Meta Elab Command

syntax (name := requestMetadataCommand) "request_metadata " term : command

syntax (name := requestFactsCommand) "request_facts " term : command

syntax (name := requestReadingCommand) "request_reading " term : command

meta def reduceFailure {α : Type} (e : Expr) : MetaM α :=
  throwError "request_metadata: the row does not reduce to a literal value{indentExpr e}"

meta def reduceEnum {α : Type} (e : Expr) (cases : List (Name × α)) : MetaM α := do
  let e ← whnf e
  let some constructor := e.constName? | reduceFailure e
  let some value := cases.lookup constructor | reduceFailure e
  return value

meta def reduceOption {α : Type} (e : Expr) (inner : Expr → MetaM α) : MetaM (Option α) := do
  let e ← whnf e
  if e.isAppOfArity ``Option.none 1 then return none
  if e.isAppOfArity ``Option.some 2 then return some (← inner e.appArg!)
  reduceFailure e

meta def reduceNames (e : Expr) : MetaM (Array Name) := do
  let list ← reduceEval (α := List Name)
    (mkApp2 (mkConst ``Array.toList [Level.zero]) (mkConst ``Name) e)
  return list.toArray

meta def reduceCategory (e : Expr) : MetaM State.Category :=
  reduceEnum e
    [(``State.Category.exactSampler, .exactSampler), (``State.Category.weightedDraw, .weightedDraw),
      (``State.Category.invariant, .invariant), (``State.Category.exact, .exact),
      (``State.Category.qualified, .qualified), (``State.Category.obligation, .obligation)]

meta def reduceSchema (e : Expr) : MetaM State.Decompose.Schema :=
  reduceEnum e
    [(``State.Decompose.Schema.weighted, .weighted), (``State.Decompose.Schema.density, .density),
      (``State.Decompose.Schema.integral, .integral)]

meta def reduceConstruction (e : Expr) : MetaM State.RequestConstruction :=
  reduceEnum e
    [(``State.RequestConstruction.law, .law),
      (``State.RequestConstruction.sampler, .sampler),
      (``State.RequestConstruction.population, .population),
      (``State.RequestConstruction.move, .move),
      (``State.RequestConstruction.interpreted, .interpreted),
      (``State.RequestConstruction.density, .density),
      (``State.RequestConstruction.observableIntegral, .observableIntegral)]

meta def reduceField (type : Name) (row : Expr) (field : Name) : MetaM Expr :=
  mkAppM (type ++ field) #[row]

meta def reduceForm (e : Expr) : MetaM State.Algorithms.Command.RequestForm := do
  let field := reduceField ``State.Algorithms.Command.RequestForm e
  return {
    answer := ← reduceEval (← field `answer)
    programs := ← reduceNames (← field `programs)
    observable? := ← reduceOption (← field `observable?) reduceEval
    reference? := ← reduceOption (← field `reference?) reduceEval
    count? := ← reduceOption (← field `count?) reduceEval
    everywhere? := ← reduceOption (← field `everywhere?) reduceEval }

meta def reduceReading (e : Expr) : MetaM State.Reading := do
  let field := reduceField ``State.Reading e
  return {
    noun := ← reduceEval (← field `noun)
    run := ← reduceEval (← field `run)
    returns := ← reduceEval (← field `returns)
    gloss := ← reduceEval (← field `gloss)
    characterization? := ← reduceOption (← field `characterization?) reduceEval }

meta def reduceRequestMetadata (e : Expr) : MetaM State.RequestMetadata :=
  withAtLeastTransparency .default do
    let field := reduceField ``State.RequestMetadata e
    return {
      key := ← reduceEval (← field `key)
      constant := ← reduceEval (← field `constant)
      form := ← reduceForm (← field `form)
      construction := ← reduceConstruction (← field `construction)
      lawAnswer? := ← reduceOption (← field `lawAnswer?) reduceEval
      referenceOptional := ← reduceEval (← field `referenceOptional)
      printHeads := ← reduceNames (← field `printHeads)
      explanation := ← reduceEval (← field `explanation)
      reading := ← reduceReading (← field `reading) }

meta def reduceRequestFacts (e : Expr) : MetaM State.RequestFacts :=
  withAtLeastTransparency .default do
    let field := reduceField ``State.RequestFacts e
    return {
      key := ← reduceEval (← field `key)
      category := ← reduceOption (← field `category) reduceCategory
      schema? := ← reduceOption (← field `schema?) reduceSchema
      plan? := ← reduceOption (← field `plan?) reduceEval }

meta def reduceRequestReading (e : Expr) : MetaM State.RequestReading :=
  withAtLeastTransparency .default do
    let field := reduceField ``State.RequestReading e
    return {
      key := ← reduceEval (← field `key)
      answer := ← reduceEval (← field `answer)
      constant := ← reduceEval (← field `constant)
      guarantee? := ← reduceOption (← field `guarantee?) reduceEval
      programs := ← reduceNames (← field `programs)
      explanation := ← reduceEval (← field `explanation)
      reading := ← reduceReading (← field `reading) }

/-- Why a row's form does not give its construction what it reads, if it does not. -/
meta def formMismatch? (row : State.RequestMetadata) : Option MessageData :=
  let construction := row.construction
  let form := row.form
  if form.programs.size != construction.programs then
    some m!"its construction reads {construction.programs} program(s), and its form names \
      {form.programs.size}"
  else if form.observable?.isSome != construction.observed then
    some (if construction.observed then
      m!"its construction reads an observable, and its form \
      names none"
    else m!"its form names an observable, which its construction does not read")
  else if form.count?.isSome != construction.counted then
    some (if construction.counted then
      m!"its construction reads a lane count, and its form \
      names none"
    else m!"its form names a lane count, which its construction does not read")
  else if form.reference?.isSome && !construction.referenced then
    some m!"its form names a reference, which its construction does not read"
  else none

@[command_elab requestMetadataCommand] meta def elabRequestMetadata : CommandElab := fun stx => do
  let row ← liftTermElabM do
    let value ← Term.elabTermEnsuringType stx[1] (mkConst ``State.RequestMetadata)
    Term.synthesizeSyntheticMVarsNoPostponing
    reduceRequestMetadata (← instantiateMVars value)
  let environment ← getEnv
  unless environment.contains row.key do throwError "request_metadata: `{row.key}` is not declared"
  if let some mismatch := formMismatch? row then
    throwError "request_metadata: `{row.key}`: {mismatch}"
  if (State.requestMetadata environment).any (·.conflicts row) then
    throwError "request_metadata: `{row.key}` or its surface form is already registered"
  State.requestMetadataExtension.add row .global
  liftCoreM <| Ch.Registry.Provenance.record `request_metadata row.key .global

@[command_elab requestFactsCommand] meta def elabRequestFacts : CommandElab := fun stx => do
  let row ← liftTermElabM do
    let value ← Term.elabTermEnsuringType stx[1] (mkConst ``State.RequestFacts)
    Term.synthesizeSyntheticMVarsNoPostponing
    reduceRequestFacts (← instantiateMVars value)
  let environment ← getEnv
  unless environment.contains row.key do throwError "request_facts: `{row.key}` is not declared"
  if (State.requestFactsFor? environment row.key).isSome then
    throwError "request_facts: `{row.key}` is already registered"
  State.requestFactsExtension.add row .global
  liftCoreM <| Ch.Registry.Provenance.record `request_facts row.key .global

@[command_elab requestReadingCommand] meta def elabRequestReading : CommandElab := fun stx => do
  let row ← liftTermElabM do
    let value ← Term.elabTermEnsuringType stx[1] (mkConst ``State.RequestReading)
    Term.synthesizeSyntheticMVarsNoPostponing
    reduceRequestReading (← instantiateMVars value)
  let environment ← getEnv
  unless environment.contains row.key do throwError "request_reading: `{row.key}` is not declared"
  State.requestReadingExtension.add row .global
  liftCoreM <| Ch.Registry.Provenance.record `request_reading row.key .global

/-- The request and guarantee heads of a qualified request. -/
def qualifiedKey? (request : Expr) : MetaM (Option (Name × Name)) := do
  let some anchor ← Ch.Registry.Arguments.argumentNamed? `RePPL.Inference.Core.Guarantee.qualify `anchor request | return none
  let some guarantee ← Ch.Registry.Arguments.argumentNamed? `RePPL.Inference.Core.Guarantee.qualify `guarantee request | return none
  return some (anchor.getAppFn.constName, guarantee.getAppFn.constName)

/-- The qualified request a plan's conclusion answers, read through the plan and
a pullback around the request. -/
def planQualifiedKey? (type : Expr) : MetaM (Option (Name × Name)) :=
  forallTelescopeReducing type fun _ conclusion => do
    let mut answer ← whnfR conclusion
    if answer.isAppOfArity `RePPL.Refinement 1 then answer ← whnfR answer.appArg!
    let some request ← Ch.Registry.Arguments.argumentNamed? `RePPL.Inference.Core.Answer `r answer | return none
    let request := (← Ch.Registry.Arguments.argumentNamed? `RePPL.Inference.Core.Request.pullback `r request).getD request
    qualifiedKey? request

initialize registerBuiltinAttribute {
  name := `qualified_plan
  descr := "register a plan that `derive` offers at the qualified request its conclusion \
    answers; an argument names the plan binder a plan reader supplies"
  applicationTime := .afterTypeChecking
  add := fun declName stx attributeKind => do
    let readers ← match stx[1].getOptional? with
      | some argument =>
          unless argument.isIdent do
            throwError "{declName}: `@[qualified_plan]` takes the name of a binder a plan \
              reader supplies"
          pure #[argument.getId]
      | none => pure #[]
    let type := (← getConstInfo declName).type
    for binder in readers do
      unless (Ch.Registry.Arguments.binderNames type #[]).contains binder do
        throwError "{declName}: `@[qualified_plan {binder}]` names no argument of the plan"
    let some (request, form) ← MetaM.run' (planQualifiedKey? type)
      | throwError "{declName}: `@[qualified_plan]` needs a conclusion that is a plan of an \
          answer to a qualified request"
    State.qualifiedPlanExtension.add { request, form, plan := declName, readers } attributeKind
    Ch.Registry.Provenance.record `qualified_plan declName attributeKind
}

end RePPL.Inference.Core.RequestMetadata

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
