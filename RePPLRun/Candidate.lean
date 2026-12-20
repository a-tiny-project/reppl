module

public import Lean.Elab.Command
public import Lean.Data.Json.Parser
public import Lean.Util.Path
public import RePPL.Choir.Deliver
public import RePPL.Choir.Run.Packed
public import RePPL.Choir.Run.Manifest
public import RePPL.Choir.Run.Syntax
public import RePPL.Choir.Run.Source
public import RePPL.Inference.Core.Answer
public import RePPL.Inference.Core.Law
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.Exact.Law
public meta import Lean.Elab.Command
public meta import Lean.Data.Json.Parser
public meta import Lean.Util.Path
public meta import RePPL.Choir.Run.Packed
public import Lean.Compiler.MetaAttr
public import RePPL.Choir.Lower.Fusion.Default
public import RePPL.Inference.Weighted.Request

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! A run declaration's source record and its candidate artifact.

A run declaration gives a program and the slots of its context that controls
move. Before anything checks it, Lean can elaborate the program, expose it,
evaluate it, pack it, lower it and write it. That is the *candidate*: a source
record (`Source`) and the artifact it produced (`Manifest`), exact bytes
included. A candidate is evidence of nothing. Whether its source's certificate
holds and whether its bytes come from that source is a verdict, which only a
clean checker or ordinary terminal elaboration computes
(`RePPLRun.Verdict`). This module does not import that one, so a lane
that builds candidates cannot compute a verdict.

The candidate is prepared in four steps, none of which waits for a kernel
check.

1. *Elaboration.* The term is elaborated as a `Delivered` program. If it
   selects the exhibit of an answer that certifies its Church code a weighted
   sampler for its target at every input of the target's context, the claim
   records the request and the target, and the source records the answer,
   read before exposure erases them (`claimOf`). Any other term claims only
   its checked code.
2. *Exposure.* The answer around the exhibit is taken away, as `#deliver` takes
   it away (`RePPL.Choir.Deliver`), and every constant from the current file is
   unfolded, because its compiled code exists only after the checks before it.
3. *Evaluation.* The exposed program's context and packed form are compiled and
   evaluated in the environment as it stood just after the imports, where
   nothing waits. Proofs from the current file that remain are declared there
   as unchecked axioms: the compiler reads only their types, to erase them.
   That environment is discarded afterwards, and nothing from it reaches the
   file.
4. *Lowering and writing.* The parameters are checked against the evaluated
   context (`RePPL.Choir.Run.Schema.check`). The packed program is lowered with its
   guarded loops capped at the attempt budget, checked against the limits the
   caller names, and written once (`RePPL.Choir.Writer.Written`). A program whose
   result is a function is refused before it is lowered, because a call cannot
   answer a function.

A process states its lane once (`Lane`). Ordinary elaboration and a clean
checker are the `clean` lane. A notebook's reactive lane enters `reactive`
before it elaborates anything, and may then only build candidates: `#run` and
every function that computes a verdict refuse in it.

An artifact names its *producer*: the Lean code that elaborated, exposed,
evaluated, lowered and wrote it. That code is this module's import closure,
Lean itself included, and the producer is the Lake build identity of this
module (`buildIdentity`): the hash its build trace records, into which Lake
mixes the module's source, options and arguments, the toolchain, and the
traces of every module it imports. A change to any of that code changes it,
declarations, attributes and compiled code alike, even where the bytes
written are equal. Two processes that load the same build state the same
producer whatever else they import. -/

set_option autoImplicit false

open Lean Elab Command Meta

namespace RePPLRun.Candidate

register_option church.run.timing : Bool := {
  defValue := false
  descr := "Report the wall-clock time of each phase of a `#run`."
}

register_option church.run.budget : Nat := {
  defValue := 688
  descr := "The attempts a guarded loop may take in a program `#run` lowers."
}

register_option church.run.dataWords : Nat := {
  defValue := 0
  descr := "The data arena capacity of a `#run`, in words; zero declares no arena."
}

register_option church.run.dataInputWords : Nat := {
  defValue := 0
  descr := "The data input bound of a `#run`, in words; zero declares no input bound."
}

end RePPLRun.Candidate

namespace RePPLRun.Candidate

open RePPL.Ch RePPL.Ch.Syntax.Core

/-- The process's lane: `clean` for ordinary elaboration and a clean checker,
whose every constant passed the kernel, and `reactive` for a notebook lane that
may hold constants added unchecked and only builds candidates. A process enters
`reactive` once and never leaves it. -/
inductive Lane where
  | clean
  | reactive
  deriving DecidableEq, Repr, Inhabited

/- The reference is private: the module exports only the read and the one-way
entry, so no caller returns a process to `clean`. -/
private initialize laneRef : IO.Ref Lane ← IO.mkRef .clean

/-- Enter the reactive lane, for good. -/
@[no_expose] def enterReactive : BaseIO Unit := laneRef.set .reactive

/-- This process's lane. -/
@[no_expose] def lane : BaseIO Lane := laneRef.get

/-- The value of `digits` in `base`, or none when a character is not a digit
of it. -/
def digitsValue? (base : Nat) (digits : String) : Option Nat :=
  if digits.isEmpty then none
  else digits.foldl (init := some 0) fun value character => do
    let digit ← if character.isDigit then some (character.toNat - '0'.toNat)
    else if 'a' ≤ character && character ≤ 'f' then some (character.toNat - 'a'.toNat + 10)
    else none
    if digit < base then some ((← value) * base + digit) else none

/-- The Lake build identity of `module`: the hash its build trace records
beside its `.olean` as `depHash`, in hexadecimal since Lake versioned its trace
schema, in decimal before. -/
def buildIdentity (module : Name) : IO UInt64 := do
  let olean ← findOLean module
  let trace := olean.withExtension "trace"
  unless ← trace.pathExists do throw <| IO.userError s!"{module} has no Lake build trace at {trace}"
  let unreadable := IO.userError s!"{trace} records no depHash"
  let json ← match Json.parse (← IO.FS.readFile trace) with
    | .ok json => pure json
    | .error _ => throw unreadable
  let base := if (json.getObjVal? "schemaVersion").isOk then 16 else 10
  let value ← match json.getObjVal? "depHash" with
    | .ok (.str digits) => pure (digitsValue? base digits)
    | .ok (.num number) =>
        pure
          (if number.exponent == 0 && 0 ≤ number.mantissa then some number.mantissa.toNat else none)
    | _ => throw unreadable
  let some value := value | throw unreadable
  unless value < UInt64.size do throw unreadable
  return value.toUInt64

initialize producerRef : IO.Ref (Option UInt64) ← IO.mkRef none

/-- This process's producer, the build identity of this module, read once. -/
def producer : IO UInt64 := do
  if let some known ← producerRef.get then return known
  let identity ← try buildIdentity `RePPLRun.Candidate catch error =>
    throw <| IO.userError s!"the producer is unknown, so the run names none: {error}"
  producerRef.set (some identity)
  return identity

/-- The wall-clock instants at which each step finished, in nanoseconds. -/
structure Phases where
  start : Nat
  elaborated : Nat
  exposed : Nat
  evaluated : Nat
  written : Nat

/-- A run declaration's candidate: its source, the packed program lowered from
it, the module, the written bytes and their manifest. -/
structure _root_.RePPLRun.Candidate where
  source : RePPL.Choir.Run.Source
  packed : RePPL.Choir.Run.Packed
  module : RePPL.Choir.Dialect.Module
  written : RePPL.Choir.Writer.Written module.signature
  manifest : RePPL.Choir.Run.Manifest
  phases : Phases

/-- The value of `term` as a `Delivered`, elaborated. -/
def elabDelivered (term : Term) : TermElabM Expr := do
  let value ← Term.elabTermEnsuringType (← `((⟨_, _, $term⟩ : RePPL.Choir.Run.Packed.Delivered)))
    (mkConst ``RePPL.Choir.Run.Packed.Delivered)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/-- The request whose answers are weighted samplers. -/
def weightedRequest : Name := ``RePPL.Inference.Exact.Law.weightedSamplerAt

/-- Every constant a claim is recognized by, with the module that declares it.
A claim reads meaning from these names, so this module imports each owner:
any environment that prepares a candidate holds the library's declarations
under them, and a source can neither declare another under one of these names
nor import another module of the owner's name. -/
def recognized : Array (Name × Name) := #[
  (``RePPL.Inference.Core.Answer.exhibit, `RePPL.Inference.Core.Answer),
  (``RePPL.Inference.Core.Law.churchLawSubject, `RePPL.Inference.Core.Law),
  (``RePPL.Inference.Exact.Law.weightedSamplerAt, `RePPL.Inference.Weighted.Request),
  (``RePPL.Inference.Exact.Encoded.lawEncoding, `RePPL.Inference.Exact.Encoded.Law),
  (``RePPL.Inference.Exact.Encoded.Encoding, `RePPL.Inference.Exact.Encoded),
  (``RePPL.Inference.Exact.Encoded.Encoding.encode, `RePPL.Inference.Exact.Encoded),
  (``RePPL.Inference.Exact.Encoded.Encoding.closed, `RePPL.Inference.Exact.Encoded),
  (``RePPL.Inference.Exact.Encoded.Encoding.extend, `RePPL.Inference.Exact.Encoded)]

/-- The arguments of `expression` at the binders named `binders`, when it
applies `constant` to at most the arguments its type binds, and to every one
of `binders`. A constant whose value is a function, such as a view, binds the
function's argument too, which its applications leave unapplied. -/
def arguments? (expression : Expr) (constant : Name) (binders : Array Name) :
    MetaM (Option (Array Expr)) := do
  let expression := expression.consumeMData
  unless expression.isAppOf constant do return none
  let some info := (← getEnv).find? constant | return none
  let names ← forallTelescope info.type fun parameters _ =>
    parameters.mapM (·.fvarId!.getUserName)
  unless expression.getAppNumArgs ≤ names.size do return none
  let arguments := expression.getAppArgs
  return binders.mapM fun binder => (names.findIdx? (· == binder)).bind (arguments[·]?)

/-- Whether `encoding`, an `Encoding` the library builds, reaches every
environment: it is `closed`, the identity, or `extend` of one that does, which
pairs each further value with the inner encoding's environment. -/
partial def reachesAll (encoding : Expr) : MetaM Bool := do
  let encoding := encoding.consumeMData
  if encoding.isAppOf ``RePPL.Inference.Exact.Encoded.Encoding.closed then return true
  let some #[inner] ← arguments? encoding ``RePPL.Inference.Exact.Encoded.Encoding.extend #[`inner]
    | return false
  reachesAll inner

def covers (encode : Expr) : MetaM Bool := do
  let encode := encode.consumeMData
  let encoding? ← match encode with
    | .proj ``RePPL.Inference.Exact.Encoded.Encoding 0 encoding => pure (some #[encoding])
    | encode => arguments? encode ``RePPL.Inference.Exact.Encoded.Encoding.encode #[`self]
  if let some #[encoding] := encoding? then if ← reachesAll encoding then return true
  match ← whnf encode with
  | .lam _ _ (.bvar 0) _ => return true
  | _ => return false

/-- What `delivered`'s code claims, with the request and the answer of a
weighted-sampler claim.

The claim is a weighted sampler only where the answer certifies the code it
exhibits. The code is `Answer.exhibit` of a constant `answer` about a constant
`target`, at the Church law subject (`churchLawSubject Γ g τ`). The request is
`weightedSamplerAt` at the context `Γ` and the result type `τ`, which states
the weighted law of the exhibited code against the target's own law and reads
no interface or view a source could supply. Its environments are those an
encoding of parameters reaches (`lawEncoding`), and the encoding reaches every
environment of `Γ` (`covers`), so the certificate holds at every input a
control can give. That is asked of an empty `Γ` too. Each of these is the
library's own constant, whose owner this module imports (`recognized`), so no
source can supply a weaker one under its name. An encoding is recognized
by how the library builds it, so an encoding that reaches every environment by
another construction leaves the claim raw. Any other term, including an answer
to another request, at environments read another way, or through an encoding
that reaches only part of the environments, claims its checked code.
-/
def claimOf (delivered : Expr) :
    MetaM (RePPL.Choir.Run.Manifest.Claim × Option Expr × Option Name) := do
  let raw := (RePPL.Choir.Run.Manifest.Claim.checkedCode, none, none)
  let code := delivered.getAppArgs.back?.getD delivered |>.consumeMData
  let some #[subject, request, target, answer] ←
      arguments? code ``RePPL.Inference.Core.Answer.exhibit #[`S, `r, `source, `self] | return raw
  let some target := target.consumeMData.constName? | return raw
  let some answer := answer.getAppFn.constName? | return raw
  let some #[context, result] ←
      arguments? subject ``RePPL.Inference.Core.Law.churchLawSubject #[`Γ, `τ] | return raw
  let some #[requestContext, reached, requestResult] ←
      arguments? request weightedRequest #[`context, `encode, `result] | return raw
  let some #[encodingContext, encode] ←
      arguments? reached ``RePPL.Inference.Exact.Encoded.lawEncoding #[`Γ, `encode] | return raw
  let agree := #[(requestContext, context), (encodingContext, context), (requestResult, result)]
  for (left, right) in agree do
    unless ← withNewMCtxDepth (isDefEq left right) do return raw
  unless ← covers encode do return raw
  return (.weightedSampler target weightedRequest, some request, some answer)

/-- Declare `constants` from the current file, and those their types name, in
`target` as unchecked axioms, types first. -/
partial def declareCurrent (source : Environment) (constants : Array Name) (target : Environment) :
    Except Kernel.Exception Environment := do
  let mut target := target
  for constant in constants do
    if target.contains constant then continue
    let some info := source.find? constant | continue
    let dependencies := info.type.getUsedConstants.filter fun dependency =>
      (source.getModuleIdxFor? dependency).isNone
    target ← declareCurrent source dependencies target
    let axiomVal : AxiomVal :=
      { name := constant, levelParams := info.levelParams, type := info.type, isUnsafe := false }
    target ← target.addDeclCore 0 0 (.axiomDecl axiomVal) none (doCheck := false)
  return target

/-- The name the evaluated program is declared under, in the discarded
environment only. It is private to `env`'s file, as the declaration `#eval`
evaluates is. Lean's meta check holds a public `meta` declaration to modules the
file imports publicly, and a file that imports `RePPLRun` privately runs too. -/
def evaluatedName (env : Environment) : Name := mkPrivateName env `_church_run_packed

/-- Compile and evaluate `delivered`, an exposed `Delivered`, as its context
and packed program, in the imported environment, without waiting on the
current file's checks. A compiler error names the kernel terms `delivered`
retains (`compileRefusal`). The file's environment is restored before this
returns, whatever happens. -/
def evaluate (delivered : Expr) : MetaM RePPL.Choir.Run.Packed.Evaluated := do
  let value := mkApp (mkConst ``RePPL.Choir.Run.Packed.Delivered.evaluated) delivered
  let saved ← getEnv
  let some imported := saved.importEnv? | throwError "`#run` needs the imported environment"
  let current := value.getUsedConstants.filter fun constant =>
    (saved.getModuleIdxFor? constant).isNone
  let name := evaluatedName saved
  let declaration := Declaration.defnDecl
    (mkDefinitionValEx name [] (mkConst ``RePPL.Choir.Run.Packed.Evaluated) value .abbrev .safe [])
  try
    let imported ← ofExceptKernelException (declareCurrent saved current imported)
    setEnv (markMeta (← ofExceptKernelException
      (imported.addDeclCore 0 0 declaration none (doCheck := false))) name)
    RePPL.Choir.Deliver.compileRefusal delivered do (← compileDeclsRef.get) #[name] {}
    unsafe evalConst RePPL.Choir.Run.Packed.Evaluated name
  finally
    setEnv saved

/-- Conservative source features without certificates in the artifact format. -/
def contractOf (packed : RePPL.Choir.Run.Packed) (module : RePPL.Choir.Dialect.Module) :
    RePPL.Choir.Run.Manifest.Contract where
  attemptBounded := module.signature.answer != module.parts.2
  normalizationPresent := (toExpr packed.code).getUsedConstants.contains ``Phrase.normalizeTotal

/-- The step of preparation at which a failure stops it. -/
inductive Preparation.Phase where
  /-- Reading the run's parameter clauses. -/
  | clauses
  /-- Elaborating the term. -/
  | elaboration
  /-- Checking the parameters against the evaluated context. -/
  | schema
  /-- Lowering the packed program. -/
  | lowering
  /-- Admitting and writing the module. -/
  | writing
  /-- Naming the build that produced it. -/
  | producer
  deriving DecidableEq, Repr

/-- Why a run's source cannot be prepared. Each case is a fact of the source
and the stated limits, so a clean checker that meets one can say so. An
interrupt, or an exception raised while exposing or evaluating the program,
is not a failure of this kind and stays an exception. -/
inductive Preparation.Failure where
  /-- A parameter clause does not parse. -/
  | clauses (message : String)
  /-- The term does not elaborate: elaborating it logged `errors`, aborted, or
  left a synthetic `sorry` or an unassigned metavariable in it. `limited` says that
  an error is a resource limit, `maxHeartbeats` or `maxRecDepth`, so a larger
  limit may elaborate the same source. -/
  | unelaborated (errors : Array MessageData) (limited : Bool)
  /-- The parameters do not fit the program's context. -/
  | parameters (message : String)
  /-- The program is closed and its result is a function. -/
  | functionResult
  /-- The program uses constructors the lowering refuses. -/
  | outsideFragment (refused : List Name)
  /-- The module is past a limit the caller stated. -/
  | refused (refusal : RePPL.Choir.Writer.Written.Refusal)
  /-- No producer was passed, and this process's build names none. -/
  | producerUnknown (reason : MessageData)

namespace Preparation.Failure

/-- The step at which `failure` stops preparation. -/
def phase : Preparation.Failure → Preparation.Phase
  | .clauses .. => .clauses
  | .unelaborated .. => .elaboration
  | .parameters .. => .schema
  | .functionResult | .outsideFragment .. => .lowering
  | .refused .. => .writing
  | .producerUnknown .. => .producer

/-- What `failure` says of the run, after its label. -/
def describe : Preparation.Failure → MessageData
  | .clauses message | .parameters message => message
  | .unelaborated _ true => "the term's elaboration stopped at a resource limit"
  | .unelaborated .. => "the term does not elaborate"
  | .functionResult => "a function result cannot be run"
  | .outsideFragment constructors =>
      m!"the program is outside the fragment Choir lowers; it uses {constructors}"
  | .refused refusal => refusal.describe
  | .producerUnknown reason => reason

end Preparation.Failure

/-- Whether `message` is a resource limit's, as Lean's own predicates read
one (`Exception.isRuntime`). -/
def isResourceLimit (message : MessageData) : Bool :=
  let kind := message.stripNestedTags.kind
  kind == `runtime.maxHeartbeats || kind == `runtime.maxRecDepth

/-- Elaborate `term` as a `Delivered`, or say why it does not elaborate. The
errors it logs stay in the log, and an error it raises is logged too. An abort
(`abortTerm`, `abortCommand`, `abortTactic`) stops it as an error would, its
own errors already logged; any other internal exception, an interrupt
included, is rethrown. -/
def elabSource (term : Term) : TermElabM (Except Preparation.Failure Expr) := do
  let saved ← Core.getMessageLog
  Core.resetMessageLog
  let (delivered?, log) ← try
      let delivered? ← tryCatchRuntimeEx (some <$> elabDelivered term) fun error => do
        match error with
        | .error .. => logException error
        | .internal id _ => unless isAbortExceptionId id do throw error
        pure none
      pure (delivered?, ← Core.getMessageLog)
    finally
      Core.setMessageLog (saved ++ (← Core.getMessageLog))
  let errors := (log.toArray.filter (·.severity matches .error)).map (·.data)
  let unelaborated (errors : Array MessageData) :=
    Except.error (.unelaborated errors (errors.any isResourceLimit))
  let some delivered := delivered?
    | let aborted := m!"the term's elaboration was aborted"
      return unelaborated (if errors.isEmpty then #[aborted] else errors)
  unless errors.isEmpty do return unelaborated errors
  if delivered.hasSyntheticSorry || delivered.hasMVar then
    return unelaborated #[m!"the term holds a `sorry` or a metavariable"]
  return .ok delivered

/-- Prepare the candidate of a run named `label` of `term`, whose parameters
are `clauses`, lowering its loops within `budget` attempts and checking it
against `limits`, or say why the source cannot be prepared
(`Preparation.Failure`). -/
def prepare? (label : Name) (range : Option Syntax.Range) (term : Term)
    (clauses : Array RePPL.Choir.Run.Schema.Clause) (budget : Nat)
    (limits : RePPL.Choir.Dialect.Limits := .executing) (producer? : Option UInt64 := none)
    (data : Option RePPL.Choir.Dialect.Limits.DataPolicy := none) :
    TermElabM (Except Preparation.Failure Candidate) := do
  let start ← IO.monoNanosNow
  let delivered ← match ← elabSource term with
    | .ok delivered => pure delivered
    | .error failure => return .error failure
  let environment ← getEnv
  let roots := delivered.getUsedConstants
  let current := roots.filter fun constant => (environment.getModuleIdxFor? constant).isNone
  let (claim, request, answer) ← claimOf delivered
  let elaborated ← IO.monoNanosNow
  let exposed ← RePPL.Choir.Deliver.expose delivered
  let exposure ← IO.monoNanosNow
  let ⟨context, packed⟩ ← evaluate exposed
  let evaluated ← IO.monoNanosNow
  let parameters ← match RePPL.Choir.Run.Schema.check context clauses with
    | .ok parameters => pure parameters
    | .error message => return .error (.parameters message)
  if packed.argument.isNone then
    if let .arrow _ _ := packed.result then return .error .functionResult
  let some module := packed.lower budget
    | let refused := [``Phrase.lift, ``Phrase.score, ``Phrase.normalizeTotal, ``Phrase.superpose,
        ``Phrase.mem, ``Phrase.thunk, ``Phrase.force, ``Phrase.fix]
      let used := (toExpr packed.code).getUsedConstants
      return .error (.outsideFragment (refused.filter used.contains))
  let written ← match RePPL.Choir.Writer.Written.admit limits module.signature module data with
    | .ok written => pure written
    | .error refusal => return .error (.refused refusal)
  let finished ← IO.monoNanosNow
  let producer ← match producer? with
    | some producer => pure producer
    | none => try producer catch error => return .error (.producerUnknown error.toMessageData)
  let manifest : RePPL.Choir.Run.Manifest :=
    { argument := packed.argument, atoms := written.atoms, claim
      contract := contractOf packed module, data := written.data, loweringBudget := budget
      parameters, producer, signature := module.signature, written := written.bytes }
  let source : RePPL.Choir.Run.Source :=
    { label, range, term := delivered, claim, request, answer, roots, current, parameters }
  return .ok { source, packed, module, written, manifest,
               phases := ⟨start, elaborated, exposure, evaluated, finished⟩ }

/-- `prepare?`, throwing a failure as a message that names the run. -/
def prepare (label : Name) (range : Option Syntax.Range) (term : Term)
    (clauses : Array RePPL.Choir.Run.Schema.Clause) (budget : Nat)
    (limits : RePPL.Choir.Dialect.Limits := .executing) (producer? : Option UInt64 := none)
    (data : Option RePPL.Choir.Dialect.Limits.DataPolicy := none) : TermElabM Candidate := do
  match ← prepare? label range term clauses budget limits producer? data with
  | .ok candidate => return candidate
  | .error failure => throwError "{label}: {failure.describe}"

/-- Prepare the candidate of a `#run` command, under the options in scope, or
say why its source cannot be prepared. -/
def ofSyntax? (stx : Syntax) : CommandElabM (Except Preparation.Failure Candidate) := do
  let label := stx[1].getId.eraseMacroScopes
  let term : Term := ⟨stx[3]⟩
  let clauses ← match stx[4].getArgs with
    | #[] => pure #[]
    | parts =>
        match parts.back!.getSepArgs.mapM RePPL.Choir.Run.Syntax.readClause with
        | .ok clauses => pure clauses
        | .error message => return .error (.clauses message)
  let options ← getOptions
  let budget := church.run.budget.get options
  let words := church.run.dataWords.get options
  let inputWords := church.run.dataInputWords.get options
  let data :=
    if words == 0 then none
    else some { words, inputWords := if inputWords == 0 then none else some inputWords }
  liftTermElabM (prepare? label stx.getRange? term clauses budget (data := data))

/-- `ofSyntax?`, throwing a failure as a message that names the run, at the
clauses when they are at fault. -/
def ofSyntax (stx : Syntax) : CommandElabM Candidate := do
  let label := stx[1].getId.eraseMacroScopes
  match ← ofSyntax? stx with
  | .ok candidate => return candidate
  | .error (.clauses message) => throwErrorAt stx[4] "{label}: {message}"
  | .error failure => throwError "{label}: {failure.describe}"

end RePPLRun.Candidate
