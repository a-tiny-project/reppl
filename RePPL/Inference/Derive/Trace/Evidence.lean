module
import Lean.Meta.Tactic.Util

public import RePPL.Inference.Core.Agreement
public import RePPL.Meta.RuntimeOnly
public meta import RePPL.Meta.RuntimeOnly
public import Lean.Util.Heartbeats
public import Lean.Meta.AppBuilder
public import Lean.Util.CollectAxioms
public import Lean.Util.CollectLevelParams
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Inference.Derive.Trace

open Lean Meta

namespace Refutation

/-- One necessity step, oriented from the upper request to its residual.
The proof is inspected and checked, not trusted from this record's shape. -/
structure _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.Link where
  name : Name
  iff : Expr

/-- A producer's proposal, read before its speculative state is restored. -/
structure _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.Candidate where
  hole : MVarId
  request : MVarId
  negation : Expr
  link : Evidence.Refutation.Link
  lemmas : Array Name
  /-- A proof that the request's source denotes, where the producer has one. -/
  denotes : Option Expr := none

/-- Why a proposal did not become checked negative evidence. -/
inductive _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.Rejection where
  | assignedResidual
  | openMetavariable
  | extraHypothesis
  | notAgreement
  | notEquivalence
  | wrongResidual
  | wrongRequest
  | unnamedLink
  | unusedLemma
  | invalidDenotes
  | denied (constant : Name)
  | invalidProof
  | noRun
  deriving BEq, Repr

/-- Follow constant values with one visited set per check. This does not reduce
the expression. Missing constants throw, so a rollback cannot make an unknown
constant look like approved provenance. -/
def _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.checkProvenance (term : Expr) :
    MetaM (Option Name) := do
  let env ← getEnv
  let mut pending := term.getUsedConstants
  let mut seen : NameHashSet := {}
  while let some name := pending.back? do
    Core.checkSystem "evidence provenance"
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    match RePPL.Meta.RuntimeOnly.State.runtimeOnlyDependency env name with
    | some (.runtime denied) => return some denied
    | some (.unavailable missing) =>
      throwError "negative evidence has no imported provenance for `{missing}`"
    | none => pure ()
    let some declaration := env.find? name
      | throwError "negative evidence names missing constant `{name}`"
    if (env.getModuleIdxFor? name).isSome then continue
    pending := pending ++ declaration.type.getUsedConstants
    if let some value := declaration.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
  return none

/-- Check a proof at an exact proposition, including the kernel's type check
of that proposition. The explicit `id` argument makes the expected type part
of the checked term. No metavariable may be assigned to repair the evidence. -/
def _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.checkProof (proposition proof : Expr)
    (kernelHeartbeats : Option Nat := none) : MetaM Bool := do
  if proposition.hasMVar || proof.hasMVar then return false
  let checked := mkApp2 (mkConst ``id [.zero]) proposition proof
  if (← Evidence.Refutation.checkProvenance checked).isSome then return false
  unless ← isProp proposition do return false
  for name in proof.getUsedConstants do
    unless (← collectAxioms name).all
        (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      return false
  if let some cap := kernelHeartbeats then
    let closed ← mkLambdaFVars (← getLCtx).getFVars checked (usedOnly := true)
    let declaration := Declaration.thmDecl
      { name := ← mkAuxDeclName `_evidence
        levelParams := (collectLevelParams {} closed).params.toList
        type := ← inferType closed
        value := closed }
    let available : MetaM Nat := do
      if (← getMaxHeartbeats) == 0 then return cap
      return min cap (← getRemainingHeartbeats)
    let budget ← available
    if budget == 0 then return false
    let env := (← getEnv).toKernelEnv
    let depth := (maxRecDepth.get (← getOptions)).toUSize
    match env.addDeclCore budget.toUSize depth declaration none with
    | .ok _ => return true
    | .error .deterministicTimeout => pure ()
    | .error .interrupted => throwInterruptException
    | .error _ => return false
    let budget ← available
    if budget == 0 then return false
    let task ← BaseIO.asTask do
      let start ← IO.getNumHeartbeats
      let ok := (env.addDeclCore budget.toUSize depth declaration none).isOk
      let finish ← IO.getNumHeartbeats
      return (ok, finish - start)
    let (ok, used) := task.get
    IO.addHeartbeats used
    return ok
  else checkWithKernel checked
  return true

/-- The endpoints of a checked, named iff. -/
def _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.endpoints (link : Evidence.Refutation.Link) :
    MetaM (Expr × Expr) := do
  if (← Evidence.Refutation.checkProvenance link.iff).isSome then
    throwError "denied negative evidence link"
  if link.iff.hasMVar then throwError "negative evidence has an open iff"
  unless link.iff.getUsedConstants.contains link.name do
    throwError "negative evidence's link does not cite `{link.name}`"
  let type ← inferType link.iff
  unless ← Evidence.Refutation.checkProof type link.iff do
    throwError "invalid negative evidence link"
  let type ← whnfR type
  unless type.isAppOfArity ``Iff 2 do throwError "negative evidence link is not an iff"
  return (type.getArg! 0, type.getArg! 1)

/-- Transport a negation from the residual outward. Each link is `Upper ↔ Lower`
and must have this negation's proposition as its lower endpoint. Both the
input and every transported result are checked in the current environment. -/
def _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.transport (negation : Expr)
    (links : Array Evidence.Refutation.Link) : MetaM Expr := do
  if (← Evidence.Refutation.checkProvenance negation).isSome then
    throwError "denied negative evidence proof"
  if links.isEmpty then
    if negation.hasMVar then throwError "negative evidence has an open proof"
    let type ← whnfR (← inferType negation)
    -- Reducible normalization can leave `Not P` folded for a local assumption.
    let proposition ← if type.isAppOfArity ``Not 1 then pure (type.getArg! 0)
    else if type.isForall then pure type.bindingDomain!
    else throwError "negative evidence input is not a negation"
    unless ← isProp proposition do throwError "negative evidence input is not a negation"
    unless ← Evidence.Refutation.checkProof (← mkAppM ``Not #[proposition]) negation do
      throwError "negative evidence input failed kernel checking"
  let mut proof := negation
  for link in links do
    let (upper, lower) ← Evidence.Refutation.endpoints link
    unless ← Evidence.Refutation.checkProof (← mkAppM ``Not #[lower]) proof do
      throwError "negative evidence's link has the wrong lower endpoint"
    proof ← withLocalDeclD `answers upper fun answers => do
      let lowerProof ← mkAppM ``Iff.mp #[link.iff, answers]
      mkLambdaFVars #[answers] (mkApp proof lowerProof)
    unless ← Evidence.Refutation.checkProof (← mkAppM ``Not #[upper]) proof do
      throwError "negative evidence transport failed kernel checking"
  return proof

end Refutation

/-- A checked snapshot. Goal IDs are identity keys only: after rollback the
goals may no longer exist. Closed propositions and proofs retain the captured
request's hypotheses, and classification rechecks them in the live environment. -/
structure Evidence.Refutation where
  private mk ::
  hole : MVarId
  request : MVarId
  context : LocalContext
  requestContext : LocalContext
  residual : MessageData
  residualType : Expr
  requestType : Expr
  closedResidual : Expr
  closedRequest : Expr
  negation : Expr
  proof : Expr
  route : Array Name
  /-- The closed statement that the source denotes and its proof, where one was
  supplied. Without it the negation also holds of a source that denotes nothing. -/
  denotes : Option (Expr × Expr)
  /-- The request's hypotheses, shown beside the result, which holds only under
  them. Nothing here shows they can hold together. -/
  hypotheses : Array MessageData

namespace Evidence

/-- A reason for unresolved evidence, separate from a proved negation. -/
inductive ReasonKind where
  | routeFailure
  | noRoute
  | unsupportedFragment
  | resourceLimit
  deriving BEq, Repr

structure Reason where
  kind : ReasonKind
  text : MessageData

end Evidence

/-- The evidence class shared by reports. Only the boundary constructs a
Refutation; an unresolved route or a runtime discrepancy carries no such proof. -/
inductive Evidence where
  | certified (proposition proof : Expr)
  | refuted (certificate : Evidence.Refutation)
  | unresolved (reason : Evidence.Reason)
  | runtimeMismatch (run : String) (description : MessageData)

/-- One run's evidence channel, keyed by goal identity rather than a live goal
lookup. Both negative evidence and unresolved explanations use this channel. -/
structure Evidence.Record where
  hole : MVarId
  value : Evidence

namespace Refutation

/-- Whether every free variable is visible at the request. Looking at all
parts, including their types, prevents a hole-local hypothesis from leaking
into the request-level refutation. -/
def _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.visibleAt (context : LocalContext)
    (parts : Array Expr) : Bool :=
  parts.all fun part =>
    (part.find? fun node => node.isFVar && !context.contains node.fvarId!).isNone

/-- Validate a producer before recording anything. Later consumers never look
up the captured IDs or trust a saved metavariable assignment. -/
@[no_expose] def _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.capture
    (candidate : Evidence.Refutation.Candidate) :
    MetaM (Except Evidence.Refutation.Rejection Evidence.Refutation) := do
  try
    if ← candidate.hole.isAssigned then return .error .assignedResidual
    let requestContext := (← candidate.request.getDecl).lctx
    candidate.hole.withContext do
      let residualType ← instantiateMVars (← candidate.hole.getType)
      let requestType ← instantiateMVars (← candidate.request.getType)
      let negation ← instantiateMVars candidate.negation
      let iff ← instantiateMVars candidate.link.iff
      if [residualType, requestType, negation, iff].any (·.hasMVar) then
        return .error .openMetavariable
      unless Evidence.Refutation.visibleAt requestContext #[residualType, requestType, negation, iff] do
        return .error .extraHypothesis
      for part in #[residualType, requestType, negation, iff] do
        if let some denied ← Evidence.Refutation.checkProvenance part then return .error (.denied denied)
      unless (← whnfR requestType).isAppOfArity ``Core.Agreement.Answers 5 do
        return .error .notAgreement
      unless iff.getUsedConstants.contains candidate.link.name do
        return .error .unnamedLink
      let link := { candidate.link with iff }
      let type ← inferType iff
      unless (← whnfR type).isAppOfArity ``Iff 2 do return .error .notEquivalence
      let (upper, lower) ← Evidence.Refutation.endpoints link
      unless ← withReducible (isDefEq upper requestType) do return .error .wrongRequest
      unless ← withReducible (isDefEq lower residualType) do return .error .wrongResidual
      unless candidate.lemmas.all (negation.getUsedConstants.contains ·) do
        return .error .unusedLemma
      let source := (← whnfR requestType).getArg! 3
      let subject := (← whnfR requestType).getArg! 1
      let denotes? ← candidate.denotes.mapM instantiateMVars
      let denotesType ← mkAppM ``Core.Agreement.Denotes #[subject, source]
      if let some proof := denotes? then
        unless Evidence.Refutation.visibleAt requestContext #[proof] do return .error .invalidDenotes
        if proof.hasMVar || (← Evidence.Refutation.checkProvenance proof).isSome then return .error .invalidDenotes
        unless ← isDefEq (← inferType proof) denotesType do return .error .invalidDenotes
      let context ← getLCtx
      let residual ← addMessageContext m!"{residualType}"
      withLCtx requestContext #[] do
        let proof ← Evidence.Refutation.transport negation #[link]
        let variables := requestContext.getFVars
        let closedResidual ← mkForallFVars variables (← mkAppM ``Not #[residualType])
        let closedRequest ← mkForallFVars variables (← mkAppM ``Not #[requestType])
        let negation ← mkLambdaFVars variables negation
        let proof ← mkLambdaFVars variables proof
        if [closedResidual, closedRequest, negation, proof].any
            (fun value => value.hasMVar || value.hasFVar) then return .error .extraHypothesis
        unless (← Evidence.Refutation.checkProof closedResidual negation) && (← Evidence.Refutation.checkProof closedRequest proof) do
          return .error .invalidProof
        let denotes ← denotes?.mapM fun denotes =>
          return (← mkForallFVars variables denotesType, ← mkLambdaFVars variables denotes)
        if let some (statement, denotes) := denotes then
          unless ← Evidence.Refutation.checkProof statement denotes do return .error .invalidDenotes
        let hypotheses ← variables.filterMapM fun binder => do
          if (← binder.fvarId!.getDecl).isImplementationDetail then return none
          let type ← inferType binder
          unless ← isProp type do return none
          return some (← addMessageContext m!"{binder} : {type}")
        return .ok ⟨candidate.hole, candidate.request, context, requestContext, residual, residualType,
          requestType, closedResidual, closedRequest, negation, proof,
          #[link.name] ++ candidate.lemmas, denotes, hypotheses⟩
  catch error =>
    if error.isRuntime then throw error
    return .error .invalidProof

/-- A record remains refuted only while its checked proof still checks in the
current environment. A rollback-local auxiliary disappearing is unresolved. -/
def _root_.RePPL.Inference.Derive.Trace.Evidence.Refutation.classify (certificate : Evidence.Refutation) :
    MetaM Evidence :=
  tryCatchRuntimeEx (do
      let denotes ← match certificate.denotes with
        | some (statement, proof) => Evidence.Refutation.checkProof statement proof
        | none => pure true
      if (← Evidence.Refutation.checkProof certificate.closedResidual certificate.negation) &&
          (← Evidence.Refutation.checkProof certificate.closedRequest certificate.proof) &&
          denotes then
        return .refuted certificate
      return .unresolved {
        kind := .unsupportedFragment
        text := m!"the captured negative evidence is unavailable in this environment" })
    fun error =>
      pure (.unresolved
        { kind := if error.isRuntime then .resourceLimit else .unsupportedFragment
          text := m!"the captured negative evidence could not be checked" })

end Refutation

/-- What a checked refutation establishes, as every report says it: whether the
source was shown to denote, and the hypotheses it holds under. -/
def Evidence.Refutation.establishes (certificate : Refutation) : MessageData :=
  let reading :=
    if certificate.denotes.isSome then
      m!"the source denotes, so this exhibit does not answer the request"
    else m!"no denotation of the source was shown, so this also holds of a source with none"
  certificate.hypotheses.foldl (init := m!"establishes: {reading}") fun lines line =>
    m!"{lines}\nunder: {line}"

namespace Evidence

/-- Recheck proof-bearing classes in the current environment before reporting.
Runtime discrepancies keep their run identity and never become a theorem. -/
def classify : Evidence → MetaM Evidence
  | .refuted certificate => Refutation.classify certificate
  | .certified proposition proof =>
      tryCatchRuntimeEx (do
          unless ← Refutation.checkProof proposition proof do
            return .unresolved { kind := .unsupportedFragment, text := m!"invalid agreement proof" }
          if !(← whnfR proposition).isAppOfArity ``Core.Agreement.Answers 5 then
            return .unresolved {
              kind := .unsupportedFragment
              text := m!"the proof is not agreement for an exact exhibit" }
          return .certified proposition proof) fun error => do
            return .unresolved {
              kind := if error.isRuntime then .resourceLimit else .unsupportedFragment
              text := m!"the agreement proof could not be checked" }
  | .runtimeMismatch "" _ =>
      pure (.unresolved
        { kind := .unsupportedFragment
          text := m!"the runtime discrepancy has no recorded run" })
  | value => pure value

/-- Checked classification text for the diagnostic renderers. -/
def render (value : Evidence) : MetaM MessageData := do
  match ← classify value with
  | .certified proposition _ => return m!"certified:{indentExpr proposition}"
  | .refuted certificate =>
      return m!"refuted: {certificate.residual}\nroute: {certificate.route.toList}\n\
        {certificate.establishes}"
  | .unresolved reason =>
      let kind := match reason.kind with
        | .routeFailure => "route failure"
        | .noRoute => "no route"
        | .unsupportedFragment => "unsupported fragment"
        | .resourceLimit => "resource limit"
      return m!"unresolved ({kind}): {reason.text}"
  | .runtimeMismatch run description => return m!"runtime mismatch ({run}): {description}"

end Evidence

end RePPL.Inference.Derive.Trace

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
