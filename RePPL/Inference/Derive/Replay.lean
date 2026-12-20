module

public import RePPL.Inference.Derive.Command
public meta import RePPL.Inference.Derive.Command
public meta import RePPL.Inference.Core.Answer.Producer
public meta import RePPL.Inference.Core.Answer.Program
public meta import RePPL.Inference.Core.Decompose.Select
public meta import RePPL.Ch.Registry.Arguments
public meta import RePPL.Ch.Surface.Sites
public meta import Lean.Parser
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.BuiltinNotation
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.BuiltinNotation
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.RecursorInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.RecursorInfo
import all Lean.Parser.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Derive.Replay

open Lean Elab Meta Command
open RePPL.Inference.Core.Answer
open RePPL.Ch.Surface.Sites (withProgramParameters)

private meta def render (producer : Term) : TermElabM (String × Except String Syntax) := do
  let plain := RePPL.Inference.Derive.Command.producerSyntax producer.raw
  let fmt ← PrettyPrinter.ppTerm ⟨plain⟩
  let env ← getEnv
  let layout := fun width =>
    let script := "derive using " ++ fmt.pretty width
    (script, Parser.runParserCategory env `tactic s!"request_producer {script}")
  let result := layout 100
  if result.2.isOk then return result
  return layout result.1.utf8ByteSize

meta def check (type program : Expr) (tactic : Syntax) : TermElabM Bool := do
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  let openGoals ← Tactic.run goal.mvarId! <| Tactic.withoutRecover <|
    RePPL.Inference.Derive.Command.produce tactic
  unless openGoals.isEmpty do throwError "left {openGoals.length} obligations open"
  Term.synthesizeSyntheticMVarsNoPostponing
  if let some message := (← Lean.Core.getMessageLog).toList.find? (·.severity == .error) then
    throwError message.data
  let answer ← instantiateMVars goal
  if answer.hasMVar || answer.hasSorry then throwError "incomplete answer"
  let actual ← ofExceptKernelException (Kernel.check (← getEnv) (← getLCtx) answer)
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) actual type) do
    throwError "the replay answered a different request"
  let some result ← Core.Answer.program? answer | throwError "expected one program"
  ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) result program)

meta def compare (type program : Expr) (parsed : Except String Syntax) : TermElabM (Except String Bool) :=
  withoutModifyingState <| Term.withoutErrToSorry do
    Lean.Core.resetMessageLog
    try
      match parsed with
      | .ok tactic => return .ok (← check type program tactic)
      | .error reason => return .error s!"cannot parse the printed strategy\n{reason}"
    catch error =>
      if error.isInterrupt then throw error
      return .error (← error.toMessageData.toString)

private meta partial def spellStep? (step : Expr) : TermElabM (Option Term) := do
  let some name := step.getAppFn.constName? | return none
  let some source := Core.ProgramRewrite.source? (← whnfR (← inferType step)) | return none
  let mut type ← inferType step.getAppFn
  let mut args : Array Term := #[]
  for arg in step.getAppArgs do
    unless type.isForall do type ← whnf type
    let .forallE _ domain body info := type | return none
    if info.isExplicit then
      if domain.isAppOf ``autoParam || domain.isAppOf ``optParam then break
      if arg == source then
        args := args.push (← `(_))
      else if (Core.ProgramRewrite.source? (← whnfR domain)).isSome then
        let some inner ← spellStep? arg | return none
        args := args.push inner
      else
        if ← isProof arg then return none
        args := args.push (← PrettyPrinter.delab arg)
    type := body.instantiate1 arg
  if name == ``Core.ProgramRewrite.andThen then
    let #[first, next] := args | return none
    return some (← `($(first).andThen $next))
  let head ← Producer.spelling name
  if args.isEmpty then return some head
  return some (← `($head:ident $args*))

meta def namedRewrite? (body : Expr) : TermElabM (Option Term) := do
  let some use := body.find? fun e =>
      e.isAppOf ``Core.ProgramRewrite.answer || e.isAppOf ``Core.ProgramRewrite.exactSampler
    | return none
  let rule := use.getAppFn.constName!
  let some step ← Ch.Registry.Arguments.argumentNamed? rule `step use | return none
  if step.hasLooseBVars then return none
  let some name ← spellStep? step | return none
  if rule == ``Core.ProgramRewrite.exactSampler then return some (← `($(name).exactSampler))
  return some name

private meta def ruleTerms (body : Expr) (rule : Name) : TermElabM (Array Term) := do
  let head ← Producer.spelling rule
  let some use := body.find? (·.isAppOf rule) | return #[head]
  let some args ← Ch.Registry.Arguments.argumentsNamed? rule use | return #[head]
  let infos := Ch.Registry.Arguments.binderInfos (← getConstInfo rule).type #[]
  let mut saved := #[]
  for (binder, arg) in args, info in infos do
    if !info.isExplicit || arg.hasLooseBVars || !arg.getAppFn.isConst then continue
    unless arg.getAppArgs.all (fun x => x.isFVar || x.isLit || x.isAppOf ``OfNat.ofNat) do continue
    if (← Cut.answerParts? (← inferType arg)).isNone then continue
    let label := mkIdent binder
    let nested ← PrettyPrinter.delab arg
    saved := saved.push (← `(($head:ident ($label:ident := $nested))))
  return saved.push head

private meta def suggestions (body : Option Expr) (type : Expr) : TermElabM Producer.Suggestions := do
  let used := (body.map Expr.getUsedConstantsAsSet).getD {}
  let some (_, _, _, source, _) ← Cut.answerParts? type | return {}
  let step ← match body with
    | some body => namedRewrite? body
    | none => pure none
  let key ← Core.Rules.requestKey? type
  let hints ← match key with
    | some key => Producer.candidates key ⟨source, used, step, body⟩
    | none => pure {}
  let mut terms := hints.preferred ++ step.toArray
  if let some body := body then
    let mut rules := (← Core.Decompose.Select.candidates type).flatten.map (·.1)
    if let some key := key then
      rules := rules ++ (Core.Rules.registrationsFor (← getEnv) key).map (·.1)
    for rule in rules do
      if used.contains rule then terms := terms ++ (← ruleTerms body rule)
  let written := body.bind RePPL.Inference.Derive.Command.writtenProducer?
  return { hints with preferred := written.toArray ++ terms }

private meta def original? (answer type : Expr) : MetaM (Option Expr) := do
  let some form ← RePPL.Meta.Kernel.kernelWhnf? answer | return none
  let (``Core.Answer.mk, #[_, _, _, _, exhibit, _]) := form.getAppFnArgs | return none
  let some view := exhibit.find? fun e =>
      e.isAppOfArity ``Core.Answer.exhibit 5 && !e.appArg!.hasLooseBVars && e.appArg!.getAppFn.isConst
    | return none
  let inner := view.appArg!
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType inner) type) do
    return none
  return some inner

meta def candidates (answer type : Expr) : TermElabM (Array Term) := do
  let body ← unfoldDefinition? answer
  let hints ← suggestions body type
  if hints.preferred.isEmpty then
    let bare := body.map Expr.consumeMData
    let underlying ← if bare.any Expr.isConst then pure bare else original? answer type
    if let some inner := underlying then
      let saved ← suggestions (← unfoldDefinition? inner) type
      return saved.preferred ++ saved.fallback ++ hints.fallback
  return hints.preferred ++ hints.fallback

meta def report (name : Ident) (listed : Option (Array Term)) : TermElabM MessageData :=
  withProgramParameters name fun constant answer type => do
    unless (← whnfR type).isAppOf ``Core.Answer do
      throwErrorAt name "expected the name of an inference answer"
    let some program ← Core.Answer.program? answer
      | throwErrorAt name "this answer does not deliver a single λCh program"
    let terms ← match listed with
      | some terms => pure terms
      | none => candidates answer type
    let mut lines := #[]
    let mut seen := #[]
    for producer in terms do
      let (script, parsed) ← render producer
      if listed.isNone && seen.contains script then continue
      seen := seen.push script
      match ← compare type program parsed with
      | .ok true =>
          if listed.isNone then return m!"{script}"
          lines := lines.push m!"same program       {script}"
      | .ok false => lines := lines.push m!"different program  {script}"
      | .error why => lines := lines.push m!"could not replay   {script}\n{why}"
    if listed.isSome then return MessageData.joinSep lines.toList "\n"
    let written := privateToUserName constant
    return m!"No checked spelling found for `{written}`. Try `#program {name}` or \
      `#strategy? {name} using [producer, …]`."

/-- `#strategy? answer` suggests a `derive using` clause that reproduces the
single λCh program of a saved answer. An explicit producer in a request
supplies the first candidate. The command replays the printed clause
at the original type, under its parameters, and checks definitional equality
of the programs with the kernel. A matching clause can use a different proof.

`#strategy? answer using [a, b]` compares each producer you supply. A different
program can still meet the same inference guarantee. -/
@[api commands]
syntax (name := strategyCommand) "#strategy? " ident (" using " "[" term,+ "]")? : command

@[command_elab strategyCommand] meta def elabStrategy : CommandElab := fun stx => do
  let `(#strategy? $name:ident $[using [$terms,*]]?) := stx | throwUnsupportedSyntax
  logInfoAt name (← liftTermElabM <| report name (terms.map (·.getElems)))

end RePPL.Inference.Derive.Replay

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
