module

public import RePPL.Api
public import RePPL.Inference.Derive
public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Derive.Cut
public import RePPL.Inference.Density.Template
public import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Meta.ShowOption
public import RePPL.Inference.Exact.Reading
public import RePPL.Inference.Derive.Reading
public meta import RePPL.Meta.ShowOption
public meta import RePPL.Inference.Core.Reading
public meta import RePPL.Inference.Exact.Reading
public meta import RePPL.Inference.Derive.Reading
public meta import RePPL.Inference.Derive
public meta import RePPL.Inference.Derive.Cut
public meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.NotationExtra
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.NotationExtra
import all Lean.Data.Lsp.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.Lsp.Basic
import all Lean.Data.Lsp.Communication
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.Lsp.Communication
import all Lean.Elab.BuiltinNotation
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.BuiltinNotation
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.PatternVar
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.PatternVar
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Tactic.Omega.Core
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Omega.Core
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
import all Lean.Setup
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Setup
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Derive.Command

open Lean Meta Elab Tactic Command Parser.Command

syntax requestMode := "derive" <|> "derive!" <|> "derive?"

syntax requestClause := requestMode (&" only")? (" using " term)?

syntax (name := requestProducer) "request_producer " requestClause : tactic

meta def requestKeyword : Lean.Parser.Parser :=
  Lean.Parser.nonReservedSymbol "request " (includeIdent := true)

/-- Declares a named inference `Answer` constructed by automated rule search
and prints its requested specification, delivered executable exhibit type, and
mathematical guarantee. The declaration may be marked `noncomputable` because
its type refers to semantic laws, while `#deliver` extracts the executable
exhibit.

Refuses the declaration with an elaboration error if no registered rule closes
the request or if any subrequest or proof obligation remains open.

Surface syntax: `request name (params) : RequestType := derive`, with optional
`derive!` (strict first-rank search), `derive?` (verbose derivation trace),
`using rule (role := val)` (direct rule invocation), `using step` (a program
rewrite, an answer-producing function or an answer), `using [r₁, r₂]` (pinned candidates),
and `only` (restrict search to listed rules). -/
@[api commands]
syntax (name := requestCommand) declModifiers requestKeyword declId (ppSpace bracketedBinder)*
  " : " term " := " requestClause : command

/-- Declares a named inference `Answer` built by an interactive tactic script,
allowing explicit composition of `apply_rule`, `marginalize`, `derive`, and
standard Lean proof tactics.

Every subrequest and mathematical proof obligation produced by the script must
be discharged before the declaration succeeds. On completion, it prints the same
request, exhibit, and guarantee summary as the `derive` form of `request`.

Surface syntax: `request name (params) : RequestType := by ...`, followed by
`#deliver name` to lower and inspect or execute the delivered exhibit. -/
@[api commands]
syntax (name := requestTacticCommand) declModifiers requestKeyword declId
  (ppSpace bracketedBinder)* " : " term " := " Parser.Term.byTactic : command

def unwrapProducer (producer : Term) : Term :=
  if producer.raw.getKind == ``Lean.Parser.Term.paren then ⟨producer.raw[1]⟩ else producer

def listedProducers? (producer : Syntax) : Option (Array Syntax) :=
  if producer.getKind == `«term[_]» then some producer[1].getSepArgs else none

def deriveCall (kind : Name) (atom : String) (only : Syntax) (listed : Array Syntax) : Syntax :=
  let pins :=
    if listed.isEmpty then mkNullNode
    else
      mkNullNode #[mkAtom " using ", mkAtom "[",
        mkNullNode (listed.toList.intersperse (mkAtom ",")).toArray, mkAtom "]"]
  .node .none kind #[mkAtom atom, only, pins]

def ruleCall (kind : Name) (atom : String) (head : Term) (named : Array (Ident × Term)) :
    TacticM Syntax := do
  let mut arguments : Array Syntax := #[]
  for (role, value) in named do
    arguments := arguments.push (← `(Cut.applyRuleArgument| ($role := $value)))
  return .node .none kind #[mkAtom atom, head, mkNullNode arguments, mkNullNode]

def requireProducerName (producer : Syntax) : TacticM Unit := do
  let stx := Ch.Surface.Core.unparen producer
  let head := if stx.isOfKind ``Lean.Parser.Term.app then stx[0] else stx
  if head.isIdent && ((← getLCtx).findFromUserName? head.getId).isNone &&
      (← resolveGlobalName head.getId).isEmpty then
    throwErrorAt head "`{head.getId}` names no producer"

def isAnswerValue (producer : Syntax) : TacticM Bool := withoutModifyingState do
  let term ← Term.withoutErrToSorry <| withoutRecover <| Term.elabTerm producer (← getMainTarget)
  return (← Cut.answerParts? (← instantiateMVars (← inferType term))).isSome

def requireProducer (producer : Syntax) : TacticM Unit := do
  requireProducerName producer
  let stx := Ch.Surface.Core.unparen producer
  if stx.isIdent || (← Cut.expressionProducer? ⟨stx⟩).isSome then return
  discard <| isAnswerValue stx

def producerTactic (clause : Syntax) : TacticM Syntax := do
  let mode := clause[0][0][0].getAtomVal
  let only := clause[1]
  let (kind, atom) := match mode with
    | "derive!" => (``RePPL.Inference.Derive.deriveStrict, "derive!")
    | "derive?" => (``RePPL.Inference.Derive.deriveQuery, "derive?")
    | _ => (``RePPL.Inference.Core.Tactic.SiteFold.derive, "derive")
  if clause[2].isNone then return deriveCall kind atom only #[]
  let producer := clause[2][1]
  if let some listed := listedProducers? producer then
    listed.forM requireProducer
    return deriveCall kind atom only listed
  let producer := unwrapProducer ⟨producer⟩
  if only.isNone && mode != "derive!" then
    if let some (head, named) ← Cut.nestedCall? producer then
      if mode == "derive?" then
        return ← ruleCall ``RePPL.Inference.Derive.applyRuleQuery "apply_rule?" head named
      return ← ruleCall ``RePPL.Inference.Derive.applyRule "apply_rule" head named
    requireProducerName producer
    if ← isAnswerValue producer then return ← `(tactic| exact $producer)
  else requireProducer producer
  return deriveCall kind atom only #[producer]

/-- A refused request's value, unchanged. It is noncomputable, so the
definition that holds it is marked noncomputable rather than compiled. -/
noncomputable def refused.{u} {α : Sort u} (value : α) : α := value

meta def produce (stx : Syntax) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let type ← goal.getType
    unless (← Cut.answerParts? type).isSome do
      throwError "request: expected an Answer type, got{indentExpr type}"
  let tactic ← withMainContext <| producerTactic stx[1]
  if tactic.getKind == ``RePPL.Inference.Derive.applyRuleQuery then
    let (producer, named, arms) ← applyRuleParts tactic
    let run ← runApplyRule producer named arms
    let (lines, holes) ← applyRuleReport run
    logInfoAt stx[1] m!"constructed by: derive using {stx[1][2][1]}\n\
      {lines}\n{← Trace.renderHoles holes}"
  else if let `(tactic| exact $answer) := tactic then
    withRef answer <| evalTactic tactic
    if stx[1][0][0][0].getAtomVal == "derive?" then
      logInfoAt stx[1] m!"constructed by: derive using {answer}"
  else
    let token := tactic[0].setInfo stx[1][0][0][0].getHeadInfo
    evalTactic (tactic.setArg 0 token)

meta def producerSyntax (term : Syntax) : Syntax :=
  term.rewriteBottomUp fun s =>
    if s.isIdent then mkIdent s.getId.eraseMacroScopes else s.setInfo .none

private meta def remember (clause : Syntax) (attempt : Expr) : Expr :=
  if clause[2].isNone then attempt
  else mkMData (KVMap.empty.setSyntax `reppl.producer (producerSyntax clause[2][1])) attempt

meta def writtenProducer? : Expr → Option Term
  | .mdata data inner =>
    if let some (.ofSyntax term) := data.find `reppl.producer then some ⟨term⟩
    else writtenProducer? inner
  | _ => none

/-- Run the request's producer on a goal of its own. When it refuses, or returns
with goals left, log the refusal or the goals and close the request by `refused`,
keeping what the attempt added to the environment. A partial answer is dropped,
so neither the kernel nor the compiler reads it. -/
@[tactic requestProducer] meta def evalRequestProducer : Tactic := fun stx => do
  let goal ← getMainGoal
  let attempt ← goal.withContext do
    mkFreshExprSyntheticOpaqueMVar (← goal.getType) (← goal.getTag)
  setGoals [attempt.mvarId!]
  let run : TacticM (Except Exception (List MVarId)) := fun context state => do
    try
      produce stx context state
      return .ok (← getUnsolvedGoals context state)
    catch error => return .error error
  match ← run with
  | .ok [] =>
      goal.assign (remember stx[1] attempt)
      setGoals []
      return
  | .ok left => Term.reportUnsolvedGoals left
  | .error error =>
      if let .internal _ _ := error then throw error
      if error.isRuntime then throw error
      logException error
  goal.withContext do
    let type ← goal.getType
    goal.assignChecked (mkApp2 (mkConst ``refused [← getLevel type]) type (← mkSorry type true))
  setGoals []

/-- A Church type as its author writes it, without the `ty%` that marks it
inside a Lean term. -/
def typeText (type : Expr) : MetaM String := do
  let shown ← PrettyPrinter.delab type
  let inner :=
    if shown.raw.isOfKind ``RePPL.Ch.Syntax.Type.Glyph.tyTerm then shown.raw[1] else shown.raw
  return (← PrettyPrinter.ppTerm ⟨inner⟩).pretty 100

/-- A program a request names: how it is written, the type of its values, and
its parameters with their types and semantic spans in the order declared. A
parameter the program does not name has no name here. -/
def programShown (role : Name) (program : Expr) : MetaM Json := do
  let env ← getEnv
  let mut fields : List (String × Json) :=
    [("role", toJson role.toString), ("written", toJson ((← ppExpr program).pretty 100))]
  if let some (context, view) ← Ch.Surface.Core.viewType (← inferType program) then
    let value? := match view with
      | .code _ type | .val type => some type
      | _ => none
    if let some value := value? then
      let valueStr ← typeText value
      fields := fields ++ [
        ("value", toJson valueStr),
        ("valueSpans", Json.arr (Core.Reading.annotateChurchSpans env valueStr))]
    let mut entries : Array Expr := #[]
    let mut rest ← whnfR context
    repeat
      match rest.getAppFnArgs with
      | (``List.cons, #[_, entry, tail]) =>
          entries := entries.push entry
          rest ← whnfR tail
      | _ => break
    let names := ((← Ch.Surface.Core.parameterNames? program).getD []).toArray
    let mut parameters : Array Json := #[]
    for entry in entries.reverse, index in [0:entries.size] do
      let name? := if names.size == entries.size then names[index]? else none
      let entryStr ← typeText entry
      parameters := parameters.push <| Json.mkObj [
        ("name", toJson (name?.map (·.toString))),
        ("type", toJson entryStr),
        ("typeSpans", Json.arr (Core.Reading.annotateChurchSpans env entryStr))]
    fields := fields ++ [("parameters", Json.arr parameters)]
  return Json.mkObj fields

/-- The axioms an answer rests on beyond the three of Lean's classical logic.
`sorryAx` among them marks a proof left open. -/
def assumed (name : Name) : CoreM (Array Name) := do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  return (← collectAxioms name).filter (!standard.contains ·) |>.qsort Name.lt

/-- The request kinds registered at a request type's key. -/
def kindsAt (type : Expr) : MetaM (List Core.RequestMetadata.State.RequestMetadata) := do
  let environment ← getEnv
  return match ← Core.Rules.requestKey? type with
    | some key => (Core.RequestMetadata.State.requestMetadataAt environment key).toList
    | none => []

/-- The direct or qualified `RequestReading` matching a request type, when no
surface `request_metadata` row claims it. -/
def readingRowAt? (type : Expr) : MetaM (Option Core.RequestMetadata.State.RequestReading) := do
  let environment ← getEnv
  if let some head := type.getAppFn.constName? then
    if let some found := Core.RequestMetadata.State.requestReadingByAnswer? environment head then
      return some found
  let some key ← Core.Rules.requestKey? type | return none
  let guarantee? ← do
    let unfolded ← whnfR type
    if unfolded.isAppOfArity ``Core.Answer 4 then
      let mut req ← instantiateMVars (unfolded.getArg! 2)
      if let some inner ← Ch.Registry.Arguments.argumentNamed? ``Core.Request.pullback `r req then
        req := inner
      match ← Core.RequestMetadata.qualifiedKey? req with
      | some (_, guarantee) => pure (some guarantee)
      | none => pure none
    else pure none
  let exact := Core.RequestMetadata.State.requestReadingsAt environment key guarantee?
  if let some first := exact[0]? then return some first
  let fallback := Core.RequestMetadata.State.requestReadingsAt environment key none
  return fallback[0]?

/-- The `Reading` record owning a request type, checking surface metadata first
and direct/qualified request readings second. -/
def readingFor? (type : Expr) : MetaM (Option Core.RequestMetadata.State.Reading) := do
  let forms ← kindsAt type
  let head? := type.getAppFn.constName?
  let claimed? := forms.find? (some ·.form.answer == head?)
  if let some metadata := claimed? <|> (if forms.length == 1 then forms.head? else none) then
    return some metadata.reading
  return (← readingRowAt? type).map (·.reading)

/-- What a request type asks, as fields for a page: the type as written, its
semantic spans, the kind that claims it, the programs it names, and that kind's
texts with their holes filled. `written` is the answer's name as its author wrote it. -/
def askedFields (type : Expr) (written : Name) : MetaM (List (String × Json)) := do
  let forms ← kindsAt type
  let head? := type.getAppFn.constName?
  let claimed? := forms.find? (some ·.form.answer == head?)
  let metadata? := claimed? <|> (if forms.length == 1 then forms.head? else none)
  let readingRow? ← if metadata?.isSome then pure none else readingRowAt? type
  let mut programs : Array Json := #[]
  let mut holes : Array (String × String) := #[("answer", written.toString)]
  let mut localAtoms : Array (Expr × String) := #[]
  if let (some metadata, some head) := (metadata?, head?) then
    let binders ← forallTelescope (← getConstInfo head).type fun binders _ =>
      binders.mapM fun binder => binder.fvarId!.getUserName
    let form := metadata.form
    for role in form.programs do
      let some index := binders.idxOf? role | continue
      let some program := type.getAppArgs[index]? | continue
      let progStr := (← ppExpr program).pretty 100
      localAtoms := localAtoms.push (program, progStr)
      programs := programs.push (← programShown role program)
    let named := form.programs ++ form.observable?.toArray ++ form.reference?.toArray ++
      form.count?.toArray
    for role in named do
      let some index := binders.idxOf? role | continue
      let some argument := type.getAppArgs[index]? | continue
      holes := holes.push (role.toString, (← ppExpr argument).pretty 100)
  else if let (some row, some head) := (readingRow?, head?) then
    let binders ← forallTelescope (← getConstInfo head).type fun binders _ =>
      binders.mapM fun binder => binder.fvarId!.getUserName
    for role in row.programs do
      let some index := binders.idxOf? role | continue
      let some program := type.getAppArgs[index]? | continue
      let progStr := (← ppExpr program).pretty 100
      localAtoms := localAtoms.push (program, progStr)
      holes := holes.push (role.toString, progStr)
      programs := programs.push (← programShown role program)
    if programs.isEmpty then
      let unfolded ← whnfR type
      if unfolded.isAppOfArity ``Core.Answer 4 then
        let src := unfolded.getArg! 3
        if (← Ch.Surface.Core.viewType (← inferType src)).isSome then
          let progStr := (← ppExpr src).pretty 100
          localAtoms := localAtoms.push (src, progStr)
          programs := programs.push (← programShown `program src)
  let hole (key : String) : String :=
    (programs[0]?.bind (·.getObjValAs? String key |>.toOption)).getD ""
  holes := #[("program", hole "written"), ("value", hole "value")] ++ holes
  let filled (text : String) : Json :=
    toJson (holes.foldl (fun text (key, value) => text.replace ("{" ++ key ++ "}") value) text)
  let reading :=
    (claimed?.map (·.reading))
      <|> (metadata?.map (·.reading))
      <|> (readingRow?.map (·.reading))
      |>.getD {}
  let requestName? :=
    (metadata?.map (·.constant.getString!)) <|> (readingRow?.map (·.constant.getString!))
  let explanation? :=
    (metadata?.map (·.explanation)) <|> (readingRow?.map (·.explanation))
  let (askedText, askedSpans) ← Core.Reading.exprSpans type localAtoms 100
  return [
    ("kind", "answer"),
    ("answer", toJson written.toString),
    ("request", toJson requestName?),
    ("asked", toJson askedText),
    ("askedSpans", Json.arr askedSpans),
    ("programs", Json.arr programs),
    ("noun", filled reading.noun),
    ("run", filled reading.run),
    ("returns", filled reading.returns),
    ("gloss", filled reading.gloss),
    ("explanation", toJson explanation?)]

/-- The right side of a characterization `stated ↔ P`, when the theorem's left
side is the proposition stated. -/
def characterized? (characterization : Name) (stated : Expr) : MetaM (Option Expr) := do
  try
    let (_, _, body) ← forallMetaTelescope
      (← inferType (← mkConstWithFreshMVarLevels characterization))
    let some (left, right) := body.iff? | return none
    unless ← isDefEq left stated do return none
    let right ← instantiateMVars right
    return if right.hasExprMVar then none else some right
  catch _ => return none

/-- What a request delivered, as text for an editor and as fields for a page.
Both are read from the same values: what was asked, the exhibit and its type,
the proposition the answer proves, and the axioms the answer rests on. The
fields also hold that proposition as a reader writes it (`formula`), where
every part of it has a reading. A kind that names a characterization has its
right side read in place of the proposition, and the fields name the theorem.
Without `page` the fields are left out, and
with them the work only a page reads. -/
def answered (name written : Name) (expanded : Bool) (page : Bool := true) :
    TermElabM (MessageData × Json) := do
  let declaration ← getConstInfo name
  forallTelescope declaration.type fun parameters type => do
    let some _ ← Cut.answerParts? type
      | throwError "request: expected an Answer type, got{indentExpr type}"
    let answer := mkAppN (mkConst name (declaration.levelParams.map Level.param)) parameters
    let exhibit ← mkAppM ``Core.Answer.exhibit #[answer]
    let rawArtifact ← Cut.codeShown (← inferType exhibit)
    let artifact ←
      if rawArtifact.isAppOf ``Core.Request.RequestExh then
        let reduced ← whnf rawArtifact
        if reduced.isAppOf ``Core.Request.RequestExh then pure rawArtifact else pure reduced
      else pure rawArtifact
    let satisfaction ← mkAppM ``Core.Answer.satisfaction #[answer]
    let guarantee ← withTransparency .all <| whnf (← inferType satisfaction)
    let forms ← kindsAt type
    let mut summary := m!"asked: {declaration.type}\ndelivered: {exhibit} : {artifact}\n\
      guarantees: {guarantee}"
    if expanded then
      match forms with
      | [metadata] => summary := m!"{summary}\nrequest: {metadata.explanation}"
      | forms =>
        for metadata in forms do
          summary := m!"{summary}\nrequest ({metadata.constant}): {metadata.explanation}"
      let denotation ← mkAppM ``Core.Answer.denotation #[answer]
      let realization ← mkAppM ``Core.Answer.realization #[answer]
      summary := m!"{summary}\nevidence: {denotation}, {satisfaction}, {realization}"
    let text ← addMessageContext summary
    unless page do return (text, Json.null)
    let asked ← askedFields type written
    let programNames : Array String :=
      match asked.lookup "programs" with
      | some (.arr items) => items.filterMap (·.getObjValAs? String "written" |>.toOption)
      | _ => #[]
    let targetExpr ← mkAppM ``Core.Answer.target #[answer]
    let targetAtoms ←
      if programNames.size == 2 then
        pure #[
          (← mkAppM ``Prod.fst #[targetExpr], programNames[0]!),
          (← mkAppM ``Prod.snd #[targetExpr], programNames[1]!)]
      else if let some first := programNames[0]? then
        pure #[(targetExpr, first)]
      else
        pure #[]
    let atoms := #[(← mkAppM ``Core.Answer.witness #[answer], written.toString)] ++ targetAtoms
    let reading? ← readingFor? type
    let characterized ← match reading?.bind (·.characterization?) with
      | some characterization =>
          pure <| (← characterized? characterization (← inferType satisfaction)).map
            (characterization, ·)
      | none => pure none
    let proposition := (characterized.map (·.2)).getD guarantee
    let formulaPair? ← Core.Reading.readingWithSpans? proposition atoms
    let (deliveredText, deliveredSpans) ← Core.Reading.exprSpans artifact atoms 100
    let (statementText, statementSpans) ← Core.Reading.exprSpans guarantee atoms 100
    let fields := Json.mkObj <| asked ++ [
      ("delivered", Json.str deliveredText),
      ("deliveredSpans", Json.arr deliveredSpans),
      ("formula", toJson (formulaPair?.map (·.1))),
      ("formulaSpans", match formulaPair? with | some (_, spans) => Json.arr spans | none => Json.null),
      ("characterization", toJson (characterized.map (·.1.toString))),
      ("statement", Json.str statementText),
      ("statementSpans", Json.arr statementSpans),
      ("assumes", toJson ((← assumed name).map (·.toString)))]
    return (text, fields)

/-- What a request delivered, as text. -/
def report (name : Name) (expanded : Bool) : TermElabM MessageData :=
  return (← answered name name expanded (page := false)).1

/-- A place in the file as a page reads it: the lines from `line` down to it,
and its column. -/
def placeShown (map : FileMap) (line : Nat) (at_ : String.Pos.Raw) : Json :=
  let place := map.toPosition at_
  Json.mkObj [("below", toJson (place.line - line)), ("column", toJson place.column)]

/-- The steps of a request's script as written, each with the places where it
starts and ends, counted from `line`. A page asks for the goals at a step's
end to show what the step left, and at its start to show what it was given.
`stopped` marks the first step that holds one of `errors`. `remains` says that
no step does and the script itself holds one, as it does when it ends with
goals open. -/
def scriptSteps (script : Syntax) (line : Nat) (errors : List Position := []) :
    CommandElabM (List (String × Json)) := do
  let map ← getFileMap
  let within (first last : String.Pos.Raw) (error : Position) : Bool :=
    let (from_, to) := (map.toPosition first, map.toPosition last)
    (from_.line < error.line || (from_.line == error.line && from_.column ≤ error.column)) &&
      (error.line < to.line || (error.line == to.line && error.column ≤ to.column))
  let tactics :=
    if script.isOfKind ``Parser.Term.byTactic then script[1][0][0].getSepArgs else #[script]
  let mut steps := #[]
  let mut stopped := false
  for tactic in tactics do
    let (some text, some first, some last) :=
      (tactic.getSubstring? (withLeading := false) (withTrailing := false), tactic.getPos?,
        tactic.getTailPos?)
      | continue
    let stops := !stopped && errors.any (within first last)
    stopped := stopped || stops
    steps := steps.push <| Json.mkObj <|
      [("text", toJson text.toString), ("first", placeShown map line first),
        ("last", placeShown map line last)] ++ (if stops then [("stopped", toJson true)] else [])
  let remains := !stopped && match script.getPos?, script.getTailPos? with
    | some first, some last => errors.any (within first last)
    | _, _ => false
  return [("steps", Json.arr steps)] ++ (if remains then [("remains", toJson true)] else [])

/-- A request that was not answered, as fields for a page: what was asked as
its author wrote it, the kind that claims it when its type elaborates
(`stated`), and whether a declaration of that name stands all the same. -/
def refusalFields (written : Name) (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (type : Term) : CommandElabM Json := do
  let source := (type.raw.getSubstring? (withLeading := false) (withTrailing := false)).map
    (·.toString) |>.getD ""
  let blank : List (String × Json) := [("kind", "answer"), ("answer", toJson written.toString),
    ("programs", Json.arr #[]), ("noun", ""), ("run", ""), ("returns", ""), ("gloss", "")]
  let (stated, asked) ← try
      runTermElabM fun _ => Term.withoutErrToSorry <| Term.elabBinders binders fun _ => do
        let type ← instantiateMVars (← Term.elabType type)
        return (true, ← askedFields type written)
    catch _ => pure (false, blank)
  let declared := (← getEnv).contains ((← getCurrNamespace) ++ written)
  return (Json.mkObj <| asked ++ [("refused", toJson true), ("stated", toJson stated),
    ("declared", toJson declared)]).setObjVal! "asked" (toJson source)

/-- The `maxHeartbeats` a request's declaration elaborates within, and the
request's size, when it is lifted: `maxHeartbeats`, and the request's line on top
(`Derive.requestLine`), so that its search can take the line while the rest of the
declaration keeps Lean's limit. A request is not lifted where `maxHeartbeats` or
`reppl.derive.searchHeartbeats` is set, or where its type does not elaborate on
its own. -/
meta def liftedLimit? (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder))
    (type : Term) : CommandElabM (Option (Nat × Nat)) := do
  let options ← getOptions
  if options.contains `maxHeartbeats ||
      Core.Tactic.Options.reppl.derive.searchHeartbeats.get options != 0 then
    return none
  let saved ← get
  let size? ← try
      runTermElabM fun _ => Term.elabBinders binders fun _ => do
        let elaborated ← Term.elabType type
        Term.synthesizeSyntheticMVarsNoPostponing
        return some (← Derive.typeSize (← instantiateMVars elaborated))
    catch _ => pure none
  set saved
  return size?.map fun size =>
    (maxHeartbeats.get options + Derive.requestLine options size / 1000, size)

/-- Write an answer's fields beside the file, for a page to draw at the
request's line. -/
def writeAnswer (written : Name) (line : Nat) (view : Json) : IO Unit :=
  let file := s!"{written}.answer"
  IO.FS.writeFile s!"{file}.view.json" <|
    (Json.mkObj [("name", toJson file), ("line", toJson line), ("view", view)]).compress ++ "\n"

private meta def finishRequestError (modifiers : TSyntax ``declModifiers) (name : TSyntax ``declId)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (type : Term)
    (declaration : TSyntax `command) (stx7 : Syntax) (written : Name) (line : Nat) (writes : Bool)
    (start : Command.State) (lift : Scope → Scope) : CommandElabM Unit := do
  let compiled ← liftTermElabM do
    try
      let name ← realizeGlobalConstNoOverload (mkIdent name.raw[0].getId)
      return !Lean.isNoncomputable (← getEnv) name
    catch _ => return false
  if modifiers.raw[4].isNone && compiled then
    set start
    let marked := modifiers.raw.setArg 4 <|
      mkNullNode #[mkNode ``Lean.Parser.Command.«noncomputable» #[mkAtom "noncomputable"]]
    withScope lift <| elabCommand (declaration.raw.setArg 0 marked)
  let errors := (← get).messages.toList.filter (·.severity == .error) |>.map (·.pos)
  if writes && !errors.isEmpty then
    let fields ← refusalFields written binders type
    let stated := fields.getObjValAs? Bool "stated" |>.toOption |>.getD false
    writeAnswer written line <|
      fields.mergeObj (Json.mkObj (← scriptSteps stx7 line (if stated then errors else [])))

private meta def finishRequestSuccess (name : TSyntax ``declId) (nameStx : Syntax) (stx7 : Syntax)
    (written : Name) (line : Nat) (isQuery : Bool) (writes : Bool) (before after : MessageLog) :
    CommandElabM Unit := do
  let name ← liftTermElabM <| realizeGlobalConstNoOverload (mkIdent name.raw[0].getId)
  let (summary, fields) ← liftTermElabM <| answered name written isQuery writes
  modify fun state => { state with messages := before }
  logInfoAt nameStx summary
  if writes then
    writeAnswer written line <| fields.mergeObj (Json.mkObj (← scriptSteps stx7 line))
  let current := (← get).messages
  let messages := { current with reported := after.reported, loggedKinds := after.loggedKinds }
  let messages :=
    (after.toList.drop before.toList.length).foldl (fun log message => log.add message) messages
  modify fun state => { state with messages }

private meta def buildRequestDecl (modifiers : TSyntax ``declModifiers) (name : TSyntax ``declId)
    (binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (type : Term) (scripted : Bool)
    (clause : TSyntax ``requestClause) (bodyRaw : Syntax) : CommandElabM (TSyntax `command) := do
  let body : Term ← if scripted then pure ⟨bodyRaw⟩ else `(by request_producer $clause)
  `(command| $modifiers:declModifiers def $name $binders* : $type := $body)

@[command_elab requestCommand, command_elab requestTacticCommand] meta def elabRequestCommand : CommandElab := fun stx => do
  let modifiers : TSyntax ``declModifiers := ⟨stx.getArg 0⟩
  let nameStx := stx.getArg 2
  let name : TSyntax ``declId := ⟨nameStx⟩
  let binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := (stx.getArg 3).getArgs.map (⟨·⟩)
  let type : Term := ⟨stx.getArg 5⟩
  let scripted := stx.getKind == ``requestTacticCommand
  let bodyStx := stx.getArg 7
  let clause : TSyntax ``requestClause := ⟨bodyStx⟩
  let declaration ← buildRequestDecl modifiers name binders type scripted clause bodyStx
  let lifted? ← liftedLimit? binders type
  let lift (scope : Scope) : Scope :=
    match lifted? with
    | some (limit, size) =>
        { scope with
          opts := (maxHeartbeats.set scope.opts limit).insert Derive.liftedSizeKey (.ofNat size) }
    | none => scope
  let written := (nameStx.getArg 0).getId.eraseMacroScopes
  let line := ((← getFileMap).toPosition (nameStx.getPos?.getD 0)).line
  let writes := RePPL.Graphics.reppl.show.write.get (← getOptions)
  let start ← get
  let before := start.messages
  withScope (fun scope => lift { scope with isNoncomputable := true }) <| elabCommand declaration
  let after := (← get).messages
  if after.hasErrors then
    finishRequestError modifiers name binders type declaration bodyStx written line writes start lift
  else
    let isQuery := !scripted && (((clause.raw.getArg 0).getArg 0).getArg 0).getAtomVal == "derive?"
    finishRequestSuccess name nameStx bodyStx written line isQuery writes before after

end RePPL.Inference.Derive.Command

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
