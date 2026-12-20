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

/-! # Preparing a program before its proof has checked

When we change an inference script in a notebook, we would like to try the
resulting program as soon as Lean elaborates it. The program we can run at
this point is a *candidate*. We keep the original term, the program we
prepared for the compiler, and its encoding so that a separate process can
check which program we ran.

`prepare?` constructs a candidate in four steps.

1. Elaborate the term as a `Delivered` program. Before extracting the code,
   record the definitions it depends on. For a weighted sampler, `claimOf` can
   also recover the request, the target distribution and the answer that
   contains the proof.
2. Extract the program using the same procedure as `#deliver`. Unfold
   definitions from this file so we can compile the program before Lean has
   finished checking them.
3. Evaluate the program's context and packed representation in a temporary
   copy of the environment just after the imports. The compiler needs the
   types of any remaining local proofs so it can erase them. We supply these
   types as unchecked axioms in the temporary environment and discard that
   environment after evaluation.
4. Check the parameter declarations against the context. Reject a closed
   program that returns a function. Lower the packed program to a Choir
   module, bounding each guarded loop by the attempt budget. Check the module
   against the caller's limits and write its bytes once.

The manifest records the parameters, limits on execution, bytes and identity
of the code that produced them. We identify the *producer* by the Lake build
trace of `RePPLRun.Candidate`, which depends on the source, options, toolchain
and imported modules. Two processes using the same build agree on the producer
even if they import different additional modules. A change to the producer can
leave the bytes unchanged.

A notebook can prepare candidates using unchecked declarations. It calls
`enterReactive` before elaboration. Only a process with a checked environment
can confirm a candidate, using the separate module `RePPLRun.Verdict`. -/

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

/-- A `clean` process can issue a verdict after kernel checking. A `reactive`
notebook process may contain unchecked declarations, so it can only prepare
candidates. The transition to `reactive` is permanent for the process. -/
inductive Lane where
  | clean
  | reactive
  deriving DecidableEq, Repr, Inhabited

private initialize laneRef : IO.Ref Lane ← IO.mkRef .clean

/-- Allow unchecked notebook declarations and disable verdicts for the rest of
this process. -/
@[no_expose] def enterReactive : BaseIO Unit := laneRef.set .reactive

/-- The current process's checking mode. -/
@[no_expose] def lane : BaseIO Lane := laneRef.get

/-- Parse a nonempty string of digits in `base`. Recognize `0` through `9` and
lowercase `a` through `f`. Return `none` for an invalid digit. -/
def digitsValue? (base : Nat) (digits : String) : Option Nat :=
  if digits.isEmpty then none
  else digits.foldl (init := some 0) fun value character => do
    let digit ← if character.isDigit then some (character.toNat - '0'.toNat)
    else if 'a' ≤ character && character ≤ 'f' then some (character.toNat - 'a'.toNat + 10)
    else none
    if digit < base then some ((← value) * base + digit) else none

/-- Read `depHash` from the Lake trace next to the module's `.olean` file.
Versioned traces store strings in hexadecimal and older traces use decimal.
Both formats can also store the hash as a nonnegative integer. -/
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

/-- Read the build identity of `RePPLRun.Candidate` once per process. -/
def producer : IO UInt64 := do
  if let some known ← producerRef.get then return known
  let identity ← try buildIdentity `RePPLRun.Candidate catch error =>
    throw <| IO.userError s!"the producer is unknown, so the run names none: {error}"
  producerRef.set (some identity)
  return identity

/-- Starting time and completion time of each phase, in nanoseconds. -/
structure Phases where
  start : Nat
  elaborated : Nat
  exposed : Nat
  evaluated : Nat
  written : Nat

/-- The source of a run, the packed program passed to the compiler, the
resulting module and bytes, their manifest, and the time taken to prepare
them. -/
structure _root_.RePPLRun.Candidate where
  source : RePPL.Choir.Run.Source
  packed : RePPL.Choir.Run.Packed
  module : RePPL.Choir.Dialect.Module
  written : RePPL.Choir.Writer.Written module.signature
  manifest : RePPL.Choir.Run.Manifest
  phases : Phases

/-- Elaborate `term` as a `Delivered` program, inferring its context and
result type. -/
def elabDelivered (term : Term) : TermElabM Expr := do
  let value ← Term.elabTermEnsuringType (← `((⟨_, _, $term⟩ : RePPL.Choir.Run.Packed.Delivered)))
    (mkConst ``RePPL.Choir.Run.Packed.Delivered)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

/-- The request whose answers are weighted samplers. -/
def weightedRequest : Name := ``RePPL.Inference.Exact.Law.weightedSamplerAt

/-- Constants that identify a weighted sampler and the modules that define
them. Importing these modules fixes the meanings of the names that `claimOf`
matches. A file supplying the sampler cannot redefine the request under the
same name. -/
def recognized : Array (Name × Name) := #[
  (``RePPL.Inference.Core.Answer.exhibit, `RePPL.Inference.Core.Answer),
  (``RePPL.Inference.Core.Law.churchLawSubject, `RePPL.Inference.Core.Law),
  (``RePPL.Inference.Exact.Law.weightedSamplerAt, `RePPL.Inference.Weighted.Request),
  (``RePPL.Inference.Exact.Encoded.lawEncoding, `RePPL.Inference.Exact.Encoded.Law),
  (``RePPL.Inference.Exact.Encoded.Encoding, `RePPL.Inference.Exact.Encoded),
  (``RePPL.Inference.Exact.Encoded.Encoding.encode, `RePPL.Inference.Exact.Encoded),
  (``RePPL.Inference.Exact.Encoded.Encoding.closed, `RePPL.Inference.Exact.Encoded),
  (``RePPL.Inference.Exact.Encoded.Encoding.extend, `RePPL.Inference.Exact.Encoded)]

/-- Extract the arguments supplied for the named binders of `constant`. A
partial application suffices if it supplies every requested binder. Reject
extra arguments beyond the binders in the constant's type. -/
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

/-- Recognize encodings built by starting with `Encoding.closed` and
repeatedly pairing a new parameter with the environment (`Encoding.extend`).
Each such encoding can represent every environment of its context. -/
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

/-- Recover the mathematical claim that accompanies a program.

For example, when we run `answer.exhibit`, the answer may certify that the
program is a weighted sampler for a particular model. To record this claim we
check that the answer and target have named definitions, the subject is
`churchLawSubject Γ g τ`, and the request is `weightedSamplerAt` with the same
context `Γ` and result type `τ`.

A notebook control can supply any input in `Γ`. The proof must therefore cover
every environment, including the single environment of an empty context. We
check that the request uses `lawEncoding` and that `covers` recognizes its
parameter map. The constants in `recognized` fix the interpretation of the
request.

Return the request and answer name with a recognized sampler. For any other
term, including a sampler whose encoding we cannot recognize, record only
`checkedCode`. -/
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

/-- Add the types of the current file's constants to the temporary environment
as unchecked axioms. Add the constants mentioned in those types first. -/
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

/-- A private name for the program in the temporary environment. Like `#eval`,
we use a private declaration so the file can import `RePPLRun` privately. Lean
restricts public meta declarations to publicly imported dependencies. -/
def evaluatedName (env : Environment) : Name := mkPrivateName env `_church_run_packed

/-- Compile and evaluate an exposed program in the environment just after the
imports. Return its context and packed representation. If compilation fails,
`compileRefusal` identifies any remaining kernel terms. Restore the file's
environment even if evaluation raises an exception. -/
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

/-- The phase in which preparation stopped. -/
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

/-- Failures that a checker can attribute to the source and the specified
limits. Interrupts and exceptions during exposure or evaluation propagate to
the caller. -/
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

/-- Identify the phase that reported `failure`. -/
def phase : Preparation.Failure → Preparation.Phase
  | .clauses .. => .clauses
  | .unelaborated .. => .elaboration
  | .parameters .. => .schema
  | .functionResult | .outsideFragment .. => .lowering
  | .refused .. => .writing
  | .producerUnknown .. => .producer

/-- Explain a failed run after its label. -/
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

/-- Recognize a resource limit using the same predicates as
`Exception.isRuntime`. -/
def isResourceLimit (message : MessageData) : Bool :=
  let kind := message.stripNestedTags.kind
  kind == `runtime.maxHeartbeats || kind == `runtime.maxRecDepth

/-- Elaborate `term` as a `Delivered` program and retain its diagnostics. Log
any user error that elaboration raises. Lean has already logged the errors
associated with `abortTerm`, `abortCommand` and `abortTactic`. Propagate all
other internal exceptions, including interrupts. -/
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

/-- Prepare the run named `label`. Check `clauses` against the program's
inputs, allow up to `budget` attempts per guarded loop and check the resulting
module against `limits`. Return the candidate or the reason preparation
failed. -/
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

/-- Prepare the candidate and report a failure as an error naming the run. -/
def prepare (label : Name) (range : Option Syntax.Range) (term : Term)
    (clauses : Array RePPL.Choir.Run.Schema.Clause) (budget : Nat)
    (limits : RePPL.Choir.Dialect.Limits := .executing) (producer? : Option UInt64 := none)
    (data : Option RePPL.Choir.Dialect.Limits.DataPolicy := none) : TermElabM Candidate := do
  match ← prepare? label range term clauses budget limits producer? data with
  | .ok candidate => return candidate
  | .error failure => throwError "{label}: {failure.describe}"

/-- Prepare a `#run` command using the options in scope. Return the candidate
or a description of the failure. -/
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

/-- Prepare a `#run` command and report any error at the run it concerns.
Highlight the parameter clauses when they caused the error. -/
def ofSyntax (stx : Syntax) : CommandElabM Candidate := do
  let label := stx[1].getId.eraseMacroScopes
  match ← ofSyntax? stx with
  | .ok candidate => return candidate
  | .error (.clauses message) => throwErrorAt stx[4] "{label}: {message}"
  | .error failure => throwError "{label}: {failure.describe}"

end RePPLRun.Candidate
