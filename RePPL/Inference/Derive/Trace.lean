module
public import RePPL.Inference.Core.RequestMetadata.State

public import RePPL.Inference.Core.Register
import RePPL.Inference.Core.Decompose.Select
public import RePPL.Ch.Meaning.Safe.Build
public import RePPL.Ch.Syntax.Let
public import RePPL.Inference.Core.SyntaxAnalysis
public import RePPL.Inference.Density.Registry
public import RePPL.Inference.Derive.Bracket
public import RePPL.Inference.Exact.Forms.MonteCarlo
public import RePPL.Inference.Density.Range
public import RePPL.Ch.Surface.Print
public import RePPL.Inference.Derive.Trace.Runs
public import RePPL.Inference.Core.Explain
public meta import RePPL.Inference.Derive.Trace.Runs
public meta import RePPL.Inference.Core.Explain
meta import RePPL.Inference.Core.Register
meta import RePPL.Ch.Syntax.Let
public meta import RePPL.Inference.Core.SyntaxAnalysis
meta import RePPL.Inference.Derive.Bracket
meta import RePPL.Ch.Surface.Print
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.Simp
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Simp
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.Match.MatchEqsExt
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatchEqsExt
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
import all Lean.Meta.WHNF
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.WHNF
import all Lean.Parser.Tactic.Doc
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Tactic.Doc
import all Lean.PrettyPrinter.Delaborator.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.PrettyPrinter.Delaborator.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Derive.Trace

open Lean Meta Elab Tactic

inductive FallbackGap where
  | data
  deriving DecidableEq, Repr, Inhabited

def FallbackGap.label : FallbackGap → String
  | .data => "data"

inductive TraceEvent : Type where

  | rule

  | cut

  | closed

  | fold

  | hole

  | split

  | unfold

  | fallback (gap : FallbackGap)

  | assumed (name : Name)

  | defaulted (after : Array Name)

  | skipped

  | precheck (admitted : Bool)
  deriving DecidableEq, Repr, Inhabited

theorem splitStep {Goal : Prop} (proof : Goal) : Goal := proof

theorem unfoldStep {Goal : Prop} (proof : Goal) : Goal := proof

structure TraceEntry where
  register : Core.Register
  event : TraceEvent

  site : Expr

  declaration : Option Name

  note : Option MessageData := none
  deriving Inhabited

inductive Mode where

  | soft

  | strict
  deriving BEq, Inhabited

inductive Obstruction where

  | premise (role : Name) (type : MessageData) (reason : MessageData)

  | parameters (names : Array Name)

  | budget (limit : Option Nat)

  | searchSpent (spender : Option Name)

  | searchOverrun

  | sliced (slice : Nat) (within : Option Name)

  | tied

  | reduced

structure Attempt where
  template : Name
  rank : Nat := 0

  obstruction : Option Obstruction := none
  matched : Bool := true

structure Selection where
  goal : MVarId
  site : Expr
  kept : Option Name := none
  attempts : Array Attempt

def Selection.determined (selection : Selection) : Array Name :=
  selection.attempts.filterMap fun attempt =>
    if !attempt.matched then none
    else if attempt.obstruction matches some (.parameters _) then none else some attempt.template

def Selection.tied (selection : Selection) : Array Name :=
  let others := selection.attempts.filterMap fun attempt =>
    if attempt.obstruction matches some .tied then some attempt.template else none
  match selection.kept with
  | some kept => if others.isEmpty then #[] else #[kept] ++ others
  | none => #[]

def Attempt.tried (attempt : Attempt) : Bool :=
  match attempt.obstruction with
  | some (.premise ..) | some (.budget ..) | some (.searchSpent ..) | some .searchOverrun
  | some (.sliced ..) => true
  | _ => false

def Selection.passedOver (selection : Selection) (attempt : Attempt) : Bool :=
  match selection.kept.bind fun kept => selection.attempts.find? (·.template == kept) with
  | some kept => attempt.rank > kept.rank
  | none => true

def refutationRunKey : Name := `reppl.derive.refutationRun

def recordingRefutations {α : Type} (record : Evidence.Record → BaseIO Unit) (x : TacticM α) :
    TacticM α := do
  let key ← (Runs.refutationRunCount.modifyGet fun count => (count, count + 1) : BaseIO _)
  (Runs.evidenceRecorders.modify (·.push (key, record)) : BaseIO _)
  try
    withOptions (·.insert refutationRunKey (.ofNat key)) x
  finally
    (Runs.evidenceRecorders.modify (·.filter (·.1 != key)) : BaseIO _)

def recordRefutation (candidate : Evidence.Refutation.Candidate) :
    MetaM (Except Evidence.Refutation.Rejection Unit) := do
  let some key := ((← getOptions).get? refutationRunKey : Option Nat)
    | return .error .noRun
  let some (_, record) := (← Runs.evidenceRecorders.get).find? (·.1 == key)
    | return .error .noRun
  match ← Evidence.Refutation.capture candidate with
  | .error rejection => return .error rejection
  | .ok certificate =>
    record { hole := candidate.hole, value := .refuted certificate }
    return .ok ()

def recordUnresolved (hole : MVarId) (reason : Evidence.Reason) : MetaM Unit := do
  let some key := ((← getOptions).get? refutationRunKey : Option Nat) | return
  let some (_, record) := (← Runs.evidenceRecorders.get).find? (·.1 == key) | return
  let text ← hole.withContext do addMessageContext reason.text
  record { hole, value := .unresolved { reason with text } }

def deriveStepBound : Nat := 100000

def _root_.RePPL.Inference.Core.Register.label : Core.Register → String
  | .construct => "construct"
  | .rep => "rep"
  | .prf => "prf"
  | .ans => "ans"

def TraceEvent.label : TraceEvent → String
  | .rule => "rule"
  | .cut => "cut"
  | .closed => "closed"
  | .fold => "fold"
  | .hole => "hole"
  | .split => "split"
  | .unfold => "unfold"
  | .fallback gap => s!"fallback {gap.label}"
  | .assumed name => s!"assumed `{name.eraseMacroScopes}`"
  | .defaulted after =>
      s!"default after {", ".intercalate (after.toList.map fun role => s!"`{role.eraseMacroScopes}`")}"
  | .skipped => "skipped"
  | .precheck true => "precheck admitted"
  | .precheck false => "precheck refused"

def summaryRegister : Density.Kind.SummaryKind → Core.Register
  | .law | .rewrite | .normalizable | .termination | .integral | .ceiling |
      .admission | .inversion => .prf
  | .bound | .integrandBound => .rep
  | .answer => .ans
  | .adev | .interpretation | .certificate | .realizer => .construct

def registerOf (target : Expr) : MetaM Core.Register := do
  let target ← instantiateMVars target
  let head := (← whnfR target).getAppFn.constName?.getD .anonymous
  if head == ``Core.Answer then return .ans
  if [``Exact.Tools.ChurchBound, ``Exact.Forms.MonteCarlo.IntegrandBound].contains head then
    return .rep
  if ← isProp target then return .prf
  return .construct

def ruleNames : List Name :=
  [``Exact.Tools.boundedPlan, ``Exact.Forms.MonteCarlo.IntegrandBound.expectation,
    ``Exact.Tools.ChurchBound.ofRange, ``Exact.Tools.ChurchBound.ofCeiling,
    ``Density.Likelihood.condition_lawNormalizable_of_eq,
    ``Density.Likelihood.condition_lawNormalizable_charged_of_eq,
    ``Bracket.Sequential.MassCeiling.normalizable_of_eq,
    ``Exact.Forms.MonteCarlo.IntegrandBound.ofRange,
    ``Exact.Forms.MonteCarlo.ChurchExpectation.throughReturn, ``Ch.Meaning.Safe.build?,
    ``Ch.Meaning.Safe.build, ``Ch.Meaning.Measurable.ValueEvidence.build?,
    ``Ch.Meaning.Space.ValueMeasurable.build?, ``Exact.Plan.Deliverable.self,
    ``Exact.Delivery.selfAt,
    ``Ch.Syntax.Core.Phrase.subst_comp,
    ``Ch.Syntax.Core.Phrase.call_call,
    ``Ch.Syntax.Core.Phrase.call_subst]

def memoDeliveryRules : List (Name × Nat) :=
  [(`RePPL.Inference.Exact.Plan.Deliverable.ofMemReads, 1),
    (`RePPL.Inference.Exact.Plan.Deliverable.ofMemCompiled, 3)]

def isRule (environment : Environment) (name : Name) : Bool :=
  (Core.RequestMetadata.State.requestFacts environment).any (·.plan? == some name) ||
    (Core.RequestMetadata.State.qualifiedPlans environment).any (·.plan == name) ||
    ruleNames.contains name ||
    memoDeliveryRules.any (·.1 == name)

run_meta do
  unless memoDeliveryRules.all (isRule (← getEnv) ·.1) do
    throwError "memo delivery rules are not traced"

def ruleRegister (name : Name) : Core.Register :=
  if name == ``Bracket.Sequential.MassCeiling.normalizable_of_eq then .prf
  else if name == ``Density.Likelihood.condition_lawNormalizable_of_eq then .prf
  else if name == ``Density.Likelihood.condition_lawNormalizable_charged_of_eq then .prf
  else .construct

def assignedTerm (goal : MVarId) : MetaM Expr := do
  Meta.transform (← instantiateMVars (.mvar goal)) (pre := fun term => do
      unless term.hasExprMVar do return .done term
      if let .mvar pending := term.getAppFn then
        if let some delayed ← getDelayedMVarAssignment? pending then
          return .visit (← instantiateMVars (.mvar delayed.mvarIdPending))
      return .continue)

def stepEntries (site value : Expr) (listed : Option (Option Name)) : MetaM (Array TraceEntry) := do
  let summaries := Density.Registry.summaries (← getEnv)
  let present := site.getUsedConstants
  let mut entries : Array TraceEntry := #[]
  for constant in value.getUsedConstants do
    if present.contains constant then continue
    if listed == some (some constant) then continue
    if constant == ``splitStep || constant == ``unfoldStep then
      let event := if constant == ``splitStep then TraceEvent.split else .unfold
      entries := entries.push { register := .prf, event, site, declaration := none }
      continue
    if constant == ``Core.Decompose.Select.viewed then
      entries := entries.push
        { register := ← registerOf site, event := .unfold, site, declaration := none }
      continue
    if let some summary := summaries.find? (·.declName == constant) then
      if summary.kind.firing == .unrecorded then continue
      let event := if summary.kind.firing == .closed then TraceEvent.closed else .cut
      entries := entries.push
        { register := summaryRegister summary.kind, event, site, declaration := some constant }
    else if isRule (← getEnv) constant then
      entries := entries.push
        { register := ruleRegister constant, event := .rule, site, declaration := some constant }
  if let some name := listed then
    entries := entries.push
      { register := ← registerOf site, event := .cut, site, declaration := name }
  if (Density.Registry.adevSite? site).isSome && value.isAppOf ``PSum.inr then
    entries := entries.push { register := .construct, event := .fold, site, declaration := none }
  if entries.isEmpty && !site.isConstOf ``True && (← isProp site) then
    entries := entries.push { register := .prf, event := .closed, site, declaration := none }
  return entries

def normalizableSubject? (site : Expr) : MetaM (Option Expr) :=
  forallTelescopeReducing site fun _ body => do
    unless body.isAppOf ``Probability.Measure.Measure.IsNormalizable && body.isApp do return none
    if let some program ← Bracket.normalizedLawProgram? body.appArg! then
      return if program.hasLooseBVars then none else some program
    return none

def elided {source target : Ch.Syntax.Core.Ctx}
    (substitution : Ch.Syntax.Binding.Substitution source target) :
    Ch.Syntax.Binding.Substitution source target :=
  substitution

open PrettyPrinter.Delaborator in

@[delab app.RePPL.Inference.Derive.Trace.elided]
meta def delabElided : Delab := do
  guard ((← SubExpr.getExpr).getAppNumArgs == 3)
  omission (.string "A substitution the derivation trace leaves unspelled.")

partial def elideSubstitutions (term : Expr) : Expr :=
  term.replace fun node =>
    if (Ch.Surface.Print.callMark? node).isSome then some node
    else (Ch.Surface.Under.read? node).map fun under =>
      mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.subst) under.source under.judgment
        (elideSubstitutions under.body) under.target
        (mkApp3 (.const ``elided []) under.source under.target under.environment)

def compactSafeProgram? (program : Expr) : MetaM (Option Expr) := do
  if (Ch.Surface.Print.callMark? program).isSome then return none
  let bare := program.consumeMData
  if let .const head _ := bare.getAppFn then
    if (``RePPL.Ch.Syntax.Binding.Substitution).isPrefixOf head then
      return some (← Ch.Surface.Print.inlineCall bare.headBeta Ch.Surface.Core.depthLimit)
  let some call := Ch.Surface.Call.read? bare | return none
  let some callee := call.callee.consumeMData.getAppFn.constName? | return none
  let env ← getEnv
  if env.isConstructor callee || hasMatchPatternAttribute env callee then
    return none
  if call.declared?.isNone then return none
  return some (.mdata (KVMap.empty.insert Ch.Surface.Core.callKey (.ofName callee)) bare)

def spelledSubject (site : Expr) : MetaM Expr := do
  let site ← instantiateMVars site
  if let some (program, _) ← Density.Registry.lawDeliverySource? site then return program
  if let some (program, region) ← Density.Registry.safeGoal? site then
    if let some compact ← compactSafeProgram? program then
      if region.isAppOf ``Probability.Measure.Set.univ then return compact
      let goal := site.consumeMData
      return mkAppN goal.getAppFn (goal.getAppArgs.set! 2 compact)
  if let some body := Density.Registry.massBody? site then return body
  if site.isAppOfArity ``Ch.Meaning.Measurable.ValueEvidence 5 then
    let value := site.appArg!
    let image := value.getAppFn.constName?.any fun head =>
      (``RePPL.Ch.Syntax.Binding.Substitution).isPrefixOf head ||
        (``RePPL.Ch.Syntax.Binding.Assignment).isPrefixOf head
    if value.getAppFn.isLambda || image then
      return site.updateApp! site.appFn!
        (← Ch.Surface.Print.inlineCall value.headBeta Ch.Surface.Core.depthLimit)
  if ← Bracket.isNormalizability site then
    if let some program ← normalizableSubject? site then return program
  if let some (program, _, _, _) := Density.Registry.adevSite? site then return program
  if let some semantic ← Density.Registry.semanticHead? site then
    unless semantic.kernel do return semantic.program
  let subjects : Array (Name × Name × Bool) := #[
    (`RePPL.Inference.ADEV.Plan.Built, `program, false),
    (``Exact.Plan.Deliverable, `target, true),
    (``Exact.Plan.DeliverableAt, `target, true),
    (``Exact.Forms.MonteCarlo.ChurchExpectation, `integrand, false),
    (``Exact.Forms.MonteCarlo.IntegrandBound, `integrand, false),
    (``Probability.Measure.Kernel.RadonNikodymDerivative, `kernel, true)]
  let head := site.getAppFn.constName
  match subjects.find? (·.1 == head) with
  | some (_, binder, kernel) =>
      let some argument ← Ch.Registry.Arguments.argumentNamed? head binder site | return site
      unless kernel do
        return argument
      let program ← if head == ``Probability.Measure.Kernel.RadonNikodymDerivative then
          Density.Registry.kernelSource? argument
        else Density.Registry.interpretationSource? argument
      return program.getD site
  | none =>
      if let some (_, left, _) := site.eq? then
        if let some program ← Density.Registry.interpretationSource? left then return program
      return site

def siteSubject (site : Expr) : MetaM Expr := return elideSubstitutions (← spelledSubject site)

def editDistance (left right : String) : Nat := Id.run do
  let right := right.toList
  let mut previous := (List.range (right.length + 1)).toArray
  for (character, row) in left.toList.zip (List.range left.length) do
    let mut current := #[row + 1]
    for (other, column) in right.zip (List.range right.length) do
      let substitution := previous[column]! + if character == other then 0 else 1
      current := current.push
        (min substitution (min (previous[column + 1]! + 1) (current[column]! + 1)))
    previous := current
  return previous[right.length]!

def closestHeads (head : Name) : MetaM (Array Name) := do
  let key := head.getString!
  let heads := Density.Registry.registeredHeads (← getEnv)
  let ranked := heads.qsort fun first second =>
    let nearer := editDistance key first.getString!
    let farther := editDistance key second.getString!
    nearer < farther || (nearer == farther && first.toString < second.toString)
  return ranked.extract 0 3

def summaryReport (site : Expr) : MetaM MessageData := do
  let subject ← spelledSubject site
  if subject == site then return m!"summaries: none apply to a goal that names no program"
  let subject := (← Density.Registry.normalizedBodySource? subject).getD subject
  let call := (Density.Registry.adevSite? site).isSome ||
    site.isAppOf ``Probability.Measure.Kernel.RadonNikodymDerivative
  let head ← if call then Density.Registry.callHead? subject else Density.Registry.termHead? subject
  let some head := head
    | return m!"summaries: the program names no head a summary could key on"
  let entries := Density.Registry.summariesAt (← getEnv) head
  if entries.isEmpty then
    let closest ← closestHeads head
    let shown := closest.toList.map fun name => m!"`{MessageData.ofConstName name}`"
    return m!"summaries: none is registered for `{MessageData.ofConstName head}`; the \
      closest registered heads are {MessageData.joinSep shown ", "}"
  let shown := entries.toList.map fun entry =>
    m!"`{MessageData.ofConstName entry.declName}` \
      ({Density.Registry.Summary.SummaryKind.label entry.kind})"
  return m!"summaries at `{MessageData.ofConstName head}`: {MessageData.joinSep shown ", "}"

def rangeChildren (phrase : Expr) : MetaM (Array Expr) := do
  let mut children := #[]
  for argument in phrase.getAppArgs do
    let type ← whnf (← inferType argument)
    unless type.isAppOf ``Ch.Syntax.Core.Phrase && type.isApp do continue
    let judgment := type.appArg!
    let some ty ← Ch.Registry.Arguments.argumentNamed? ``Ch.Syntax.Core.Judgment.val `ty (← whnf judgment) | continue
    let ty ← whnf ty
    unless ty.isAppOf ``Ch.Syntax.Type.Ty.bool || ty.isAppOf ``Ch.Syntax.Type.Ty.index do
      children := children.push argument
  return children

partial def rangeStop (value : Expr) : MetaM Expr := do
  let value ← whnf value
  for child in ← rangeChildren value do
    if (← Density.Range.readRange? child).isNone then return ← rangeStop child
  return value

def rangeNote (value : Expr) (positive : Bool) : MetaM (Option MessageData) := do
  let value ← instantiateMVars value
  if value.hasFVar || value.hasMVar then return none
  if let some range ← Density.Range.readRange? value then
    if positive && range.high ≤ 0 then
      return some m!"its range [{range.low}, {range.high}] tops out at or below zero, so no \
        positive bound covers it"
    return none
  let stop ← rangeStop value
  if let some (operation, _) ← Ch.Surface.Print.operationApp? stop then
    return some m!"its range stops at `{operation}`"
  let some name := stop.getAppFn.constName? | return none
  if name == ``Ch.Syntax.Core.Phrase.var then
    return some m!"its range stops at a variable nothing bounds"
  return some m!"its range stops at `{name.getString!}`"

def boundMiss (site : Expr) : MetaM (Option MessageData) := do
  let lawSource ← Density.Registry.lawDeliverySource? site
  let kernel? ← match site.getAppFn.constName with
    | ``Exact.Plan.Deliverable =>
        Ch.Registry.Arguments.argumentNamed? ``Exact.Plan.Deliverable `target site
    | ``Exact.Plan.DeliverableAt =>
        Ch.Registry.Arguments.argumentNamed? ``Exact.Plan.DeliverableAt `target site
    | _ => pure none
  let source ← match lawSource, kernel? with
    | some (program, _), _ => pure (some program)
    | none, some kernel => Density.Registry.interpretationSource? kernel
    | none, none => pure none
  let some program := source | return none
  match ← Density.Registry.boundedSite program with
  | .bounded _ weight =>
      let note := match ← rangeNote weight true with
        | some note => m!", and {note}"
        | none => m!""
      let some head ← Density.Registry.termHead? weight
        | return some m!"rejection: the weight names no head a `@[church]` bound could key \
            on{note}"
      return some m!"rejection: no `@[church]` bound is registered for \
        `{MessageData.ofConstName head}`{note}"
  | .unclamped _ _ =>
      return some m!"rejection: the scored likelihood is a `.nnreal` value, not a clamped \
        real weight `toNNReal w`, so no `@[church]` bound covers it"
  | .computed computation =>
      return some m!"rejection: the weight is computed by{indentExpr computation}\nbefore it is \
        scored, so no `@[church]` bound on a value covers it"
  | .other => return none

def densityExplanation? (site : Expr) : MetaM (Option MessageData) := do
  unless site.isAppOf ``Probability.Measure.Kernel.RadonNikodymDerivative do return none
  let subject ← spelledSubject site
  if subject == site then return none
  let some head ← Density.Registry.callHead? subject | return none
  let certificates := Density.Registry.summariesFor (← getEnv) .certificate head
  let name := MessageData.ofConstName head
  if certificates.isEmpty then
    return some m!"no density rule is registered for `{name}`"
  let shown := certificates.toList.map fun entry => m!"`{MessageData.ofConstName entry.declName}`"
  let reference := (← Ch.Registry.Arguments.argumentNamed? ``Probability.Measure.Kernel.RadonNikodymDerivative
    `reference site).getD site
  return some m!"no density rule registered for `{name}` \
    ({MessageData.joinSep shown ", "}) applies to this program against{indentExpr reference}"

def holeExplanation? (goal : MVarId) : TacticM (Option MessageData) := goal.withContext do
  let site ← instantiateMVars (← goal.getType)
  let reduced ← whnfR site
  if let some explanation ← Core.Explain.registeredExplanation? goal site reduced then
    return explanation
  if let some explanation ← densityExplanation? site then return explanation
  if let some body := Density.Registry.massBody? site then
    let saved ← saveState
    try
      let routes ← Bracket.closeMassOne goal (openSafety := true)
      saved.restore
      if routes == [`massNormalizeOk] then
        return m!"the normalized source's registered normalizability closes it"
      let named := routes.map fun route => m!"`{route}`"
      return m!"{MessageData.joinSep named ", then "} closes it"
    catch error =>
      saved.restore
      return m!"mass one at every environment for the promotion of{indentExpr body}\na \
        registered `@[church]` safety fact of the promoted program, a retry acceptance \
        of its attempt, a normalized projection's source normalizability, a generator's \
        subcritical rows, or a substitution, renaming or weakening of one of those closes \
        it, and `derive` never assumes it\n{error.toMessageData}"
  if ← Bracket.isNormalizability site then
    let saved ← saveState
    try
      Bracket.closeNormalizable goal
      saved.restore
      return m!"a registered normalizability lemma closes it"
    catch error =>
      saved.restore
      return error.toMessageData
  let lawSource ← Density.Registry.lawDeliverySource? reduced
  if lawSource.isSome || reduced.isAppOf ``Exact.Plan.Deliverable ||
      reduced.isAppOf ``Exact.Plan.DeliverableAt then
    let kernel ← Ch.Registry.Arguments.argumentNamed? reduced.getAppFn.constName! `target reduced
    let source ← match lawSource, kernel with
      | some (program, _), _ => pure (some program)
      | none, some kernel => Density.Registry.interpretationSource? kernel
      | none, none => pure none
    if let some source := source then
      match ← Density.Registry.observeMemo source with
      | .present =>
          return m!"a memo table (`mem`) runs no sampler Choir can lower, so its reads must \
            be rewritten before it is delivered: read the table only at keys the program \
            holds, or allocate the table first so the store-passing compiler \
            (`memo_compile`) takes it; the compiler answers a recursion \
            only when it is a state loop (`Code.stateFix`)"
      | .unknown =>
          return m!"memo observation could not establish that this source is free of `mem`: \
            it reaches a part it cannot read (a variable or metavariable whose type can hold a \
            program, or an irreducible, opaque or axiomatic definition); supply a delivery \
            explicitly or expose an inspectable source"
      | .absent => pure ()
    let miss := match ← boundMiss reduced with
      | some miss => m!"\n{miss}"
      | none => m!""
    return m!"a normalized program runs no sampler, so a tool must rewrite it before it is \
      delivered{miss}\n\
      tools: a `@[church]` bound on the real weight `w` of `toNNReal w`, `loopPlan` or \
      `rejectionPlan` from an attempt and its evidence, `importancePlan` from a proposal \
      and its density, `quotientPlan` for an expectation, or a registered \
      `@[church]` answer for the program"
  if let some semantic ← Density.Registry.semanticHead? site then
    if semantic.side == .law && !semantic.kernel then
      return m!"the law-side fold gives this program no plan\n\
        tools: a held hypothesis of this type, or a `@[church]` `Safe` fact for \
        the program"
  if let some head := [``Exact.Forms.MonteCarlo.ChurchExpectation, ``Exact.Forms.MonteCarlo.ChurchExpectation].find?
      reduced.isAppOf then
    let some integrand ← Ch.Registry.Arguments.argumentNamed? head `integrand reduced
      | return none
    let named := match ← Density.Registry.termHead? integrand with
      | some head => m!"`{MessageData.ofConstName head}`"
      | none => m!"this integrand"
    let note := match ← rangeNote integrand false with
      | some note => m!", and {note}"
      | none => m!""
    return m!"the integrand's expectation is open: no `@[church]` bound on an \
      `IntegrandBound` is registered for {named}{note}\n\
      tools: a registered `IntegrandBound` for the integrand, whose bound makes the \
      expectation finite, or the expectation and its integral supplied by hand"
  if reduced.isAppOf ``Exact.Forms.MonteCarlo.MeanSquareConsistent then
    return m!"mean-square consistency is not proved here: a plain mean closes by \
      `monte_carlo_meanSquareConsistent` from a finite second moment, but a ratio of means \
      need not be mean-square consistent\n\
      tools: `self_normalized_consistent` proves a ratio of means consistent in probability \
      where the weight's expectation is nonzero"
  if site.isEq then
    return m!"no registered law cuts it and the equations of `church_law` do not \
      close it"
  return none

def holeGeneric (goal : MVarId) : MetaM MessageData := goal.withContext do
  let register ← registerOf (← instantiateMVars (← goal.getType))
  return m!"no step applies to this {register.label} premise"

def holeExplanation (goal : MVarId) : TacticM MessageData := do
  match ← holeExplanation? goal with
  | some explanation => return explanation
  | none => holeGeneric goal

def phraseNode (phrase : Expr) : MetaM Expr := do
  let phrase ← whnfR phrase.consumeMData
  if ← isConstructorApp phrase then return phrase
  whnf phrase

partial def fallbackPhraseSize (phrase : Expr) : MetaM Nat := do
  let mut size := 1
  for argument in (← phraseNode phrase).getAppArgs do
    if (← whnfR (← inferType argument)).isAppOf ``Ch.Syntax.Core.Phrase then
      size := size + (← fallbackPhraseSize argument)
  return size

partial def varIndex? (boundVar : Expr) : MetaM (Option Nat) := do
  match (← whnfR boundVar.consumeMData).getAppFnArgs with
  | (``Ch.Syntax.Core.Var.head, _) => return some 0
  | (``Ch.Syntax.Core.Var.tail, arguments) =>
      let some rest := arguments.back? | return none
      return (← varIndex? rest).map (· + 1)
  | _ => return none

partial def consDepth (context : Expr) : MetaM Nat := do
  match (← whnfR context).getAppFnArgs with
  | (``List.cons, #[_, _, tail]) => return (← consDepth tail) + 1
  | _ => return 0

partial def fallbackBoundUses (phrase : Expr) (index : Nat) : MetaM Nat := do
  let phrase ← phraseNode phrase
  let type ← whnfR (← inferType phrase)
  let some context := type.getAppArgs[0]? | return 0
  if phrase.isAppOf ``Ch.Syntax.Core.Phrase.var then
    return if (← varIndex? phrase.appArg!) == some index then 1 else 0
  let outer ← consDepth context
  let mut uses := 0
  for argument in phrase.getAppArgs do
    let argumentType ← whnfR (← inferType argument)
    if argumentType.isAppOf ``Ch.Syntax.Core.Phrase then
      let some inner := argumentType.getAppArgs[0]? | continue
      uses := uses + (← fallbackBoundUses argument (index + (← consDepth inner) - outer))
  return uses

def phraseSize (phrase : Expr) : MetaM Nat := do
  match ← Core.SyntaxAnalysis.size (← Core.SyntaxAnalysis.currentState) phrase with
  | .ok size => return size
  | .error _ => fallbackPhraseSize phrase

def boundUses (phrase : Expr) (index : Nat) : MetaM Nat := do
  match ← Core.SyntaxAnalysis.uses (← Core.SyntaxAnalysis.currentState) index phrase with
  | .ok uses => return uses
  | .error _ => fallbackBoundUses phrase index

def letParts? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let some #[source, continuation] ←
      Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.bind (← whnf program) | return none
  let some #[value] ← Bracket.explicitArguments? ``Ch.Syntax.Core.Phrase.ret (← whnf source)
    | return none
  return some (value, continuation)

def letCost (value continuation : Expr) : MetaM (Nat × Nat) :=
  return (← phraseSize value, ← boundUses continuation 0)

def letNote? (site : Expr) : MetaM (Option MessageData) := do
  let some (program, _, _, _) := Density.Registry.adevSite? site | return none
  let some (value, continuation) ← letParts? program | return none
  let (size, uses) ← letCost value continuation
  if Ch.Syntax.Let.letBudgetFits size uses then
    return none
  return some m!"the let is not substituted: its value has {size} nodes and its variable \
    {uses} uses, so the copies pass the budget of {Ch.Syntax.Let.letCopyBudget} nodes"

def renderTrace (entries : Array TraceEntry) : MetaM MessageData := RePPL.Meta.Invocation.withinRun do
  let lines ← entries.mapM fun entry => do
    let declaration := match entry.declaration with
      | some name => m!" `{MessageData.ofConstName name}`"
      | none => m!""
    let line :=
      m!"{entry.register.label} {entry.event.label}{declaration} at \
      {← siteSubject entry.site}"
    if entry.event == .fold then
      if let some note ← letNote? entry.site then return m!"{line}\n{note}"
    if let some note := entry.note then return m!"{line}{indentD note}"
    return line
  return MessageData.joinSep lines.toList "\n"

def conjunction (parts : List MessageData) : MessageData :=
  match parts.reverse with
  | [] => m!""
  | [last] => last
  | last :: rest => m!"{MessageData.joinSep rest.reverse ", "} and {last}"

/-- Why a candidate was cut at its share of the search budget, `slice`
heartbeats: and, when another candidate was running at one of its premises then,
`within`, that one. -/
def slicedClause (slice : Nat) (within : Option Name) : MetaM MessageData := do
  let trying ← match within with
    | some name => pure m!", while trying `{← unresolveNameGlobal name}` for a premise"
    | none => pure m!""
  return m!"ran past its share of the search budget, {slice / 1000} thousand heartbeats{trying}"

def Attempt.clause (attempt : Attempt) (brief := false) : MetaM (Option MessageData) := do
  match attempt.obstruction with
  | some (.premise role type reason) =>
      if brief then
        if ((← type.toString).splitOn "\n").length > 4 then
          return some m!"leaves its premise `{role}` open\n{reason}"
      return some m!"leaves its premise `{role}` open:{indentD type}\n{reason}"
  | some (.parameters parameters) =>
      let template ← unresolveNameGlobal attempt.template
      let names := parameters.toList.map fun parameter => m!"`{parameter.eraseMacroScopes}`"
      let named := parameters.toList.map fun parameter => m!"({parameter.eraseMacroScopes} := …)"
      return some m!"needs {conjunction names}: `apply_rule {template} \
        {MessageData.joinSep named " "}` supplies {if parameters.size == 1 then "it" else "them"}"
  | some (.searchSpent none) => return some m!"was not tried: the search budget ran out"
  | some (.searchSpent (some spender)) =>
      return some m!"was not tried: `{← unresolveNameGlobal spender}` spent the search budget"
  | some .searchOverrun => return some m!"ran past the search budget"
  | some (.sliced slice within) => return some (← slicedClause slice within)
  | some (.budget (some limit)) =>
      return some m!"was not established within {limit} thousand heartbeats"
  | some (.budget none) => return some m!"reached the maximum recursion depth"
  | some .reduced =>
      return some m!"also reduces the goal to its premise; the first route that did was kept"
  | some .tied | none => return none

def Attempt.line (attempt : Attempt) (brief := false) : MetaM (Option MessageData) := do
  let some clause ← attempt.clause brief | return none
  return some m!"`{← unresolveNameGlobal attempt.template}` {clause}"

def Selection.reason (selection : Selection) : MetaM MessageData := do
  let ordered := selection.attempts.insertionSort (·.rank > ·.rank)
  let unmatched ← (ordered.filter (!·.matched)).toList.mapM fun attempt => do
    let clause ← attempt.clause
    return m!"`{← unresolveNameGlobal attempt.template}` {clause.getD m!"has not been tried"}"
  let attempts := ordered.filter (·.matched)
  let renderMatched : Unit → MetaM MessageData := fun _ => do
    let names ← attempts.toList.mapM
      fun attempt => do return m!"`{← unresolveNameGlobal attempt.template}`"
    let some first := attempts[0]? |
      return if unmatched.isEmpty then m!"no registered template matches it"
        else m!"no registered template has matched it"
    let some clause ← first.clause | return m!"{conjunction names} match it"
    if attempts.size == 1 then
      return m!"{conjunction names} matches it, and {clause}"
    return m!"{conjunction names} match it, and none answers it.\n\
      `{← unresolveNameGlobal first.template}` {clause}"
  let matched ← renderMatched ()
  if unmatched.isEmpty then return matched
  return m!"{matched}\noffered candidates not yet matched:\n{MessageData.joinSep unmatched "\n"}"

def renderSelections (selections : Array Selection) : MetaM MessageData := do
  let mut lines := m!""
  let mut shown := false
  let mut seen : Array (Name × Expr) := #[]
  for selection in selections do
    let mut body : Array MessageData := #[]
    for attempt in selection.attempts do
      if attempt.tried && !selection.passedOver attempt then continue
      let some line ← attempt.line | continue
      if seen.contains (attempt.template, selection.site) then
        continue
      seen := seen.push (attempt.template, selection.site)
      body := body.push line
    let determined := selection.determined
    if let some kept := selection.kept then
      if determined.size > 1 then
        let named (names : Array Name) : MetaM (List MessageData) :=
          names.toList.mapM fun name => do return m!"`{← unresolveNameGlobal name}`"
        let others ← named (determined.filter (· != kept))
        let tied ← named (selection.tied.filter (· != kept))
        let tie :=
          if tied.isEmpty then m!""
          else m!", {conjunction tied} tied with it, which `derive` rejects"
        body := body.push m!"`{← unresolveNameGlobal kept}` applied{tie}, and the goal also \
          determined {conjunction others}: `derive using [t]` pins one"
    if body.isEmpty then continue
    shown := true
    let subject ← selection.goal.withContext do addMessageContext m!"{← siteSubject selection.site}"
    lines := m!"{lines}\nat{indentD subject}\n{MessageData.joinSep body.toList "\n"}"
  return if shown then m!"\ntemplates:{lines}" else m!""

def runTacticReading {α : Type} (x : TacticM α) : MetaM α :=
  (x.run { elaborator := .anonymous } |>.run' { goals := [] }).run'

def renderHoles (holes : List MVarId)
    (explain : MVarId → TacticM (Option MessageData) := fun _ => pure none) :
    TacticM MessageData := do
  if holes.isEmpty then return m!"holes: none"
  let reports ← holes.mapM fun hole => hole.withContext do
    let site ← instantiateMVars (← hole.getType)
    let explanation ← match ← explain hole with
      | some explanation => pure explanation
      | none => holeExplanation hole
    addMessageContext m!"{(← registerOf site).label} hole at {← siteSubject site}\n\
      {explanation}\n{← summaryReport site}"
  return m!"holes:\n{MessageData.joinSep reports "\n\n"}"

end RePPL.Inference.Derive.Trace

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
