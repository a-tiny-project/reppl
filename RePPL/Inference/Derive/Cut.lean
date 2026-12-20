module

public import RePPL.Inference.Derive.Density
public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Core.ProgramRewrite.Inspect
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.Derive.Assume
public import RePPL.Inference.Derive.Match
public import RePPL.Inference.Core.Decompose.Select
public import RePPL.Inference.Core.Tactic.Abstraction
public import RePPL.Inference.Derive.Trace.Evidence
public meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.NotationExtra
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.NotationExtra
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Binders
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Binders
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
import all Lean.Meta.CollectMVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.CollectMVars
import all Lean.Meta.Match.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.Match
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Derive.Cut

open Lean Elab Tactic Meta

def templateName (head : Expr) : MetaM Name := do
  let name ← match head.getAppFn with
    | .const (.str _ last) _ => pure (Name.mkSimple last)
    | .fvar local_ => local_.getUserName
    | _ => pure `template
  return name.eraseMacroScopes

syntax applyRuleArgument := "(" ident " := " term ")"

def binderRole (binder : Name) (index : Nat) : Name :=
  let binder := binder.eraseMacroScopes
  if binder.isAnonymous || binder.hasMacroScopes || binder.isInternal then .mkSimple s!"arg{index}"
  else binder

partial def planPremise (plan : Expr) (tag : Name) : MetaM (Expr × Array MVarId) := do
  let plan := (← instantiateMVars plan).headBeta
  if plan.isAppOfArity ``Refinement.dependent 3 then
    let head := plan.getArg! 1
    let tail := plan.getArg! 2
    let role := match tail with
      | .lam binder .. => binderRole binder 0
      | _ => `premise
    let goal ← mkFreshExprSyntheticOpaqueMVar head (tag ++ role)
    let (rest, goals) ← planPremise (mkApp tail goal) tag
    let family ← withLocalDeclD `head head
      fun point => do
        mkLambdaFVars #[point] (← mkAppM ``Refinement.Premise #[(mkApp tail point).headBeta])
    let term ← mkAppOptM ``PSigma.mk #[head, family, goal, rest]
    return (term, #[goal.mvarId!] ++ goals)
  if plan.isAppOfArity ``Refinement.solved 2 then return (mkConst ``Unit.unit, #[])
  if let .letE _ _ value body _ := plan then return ← planPremise (body.instantiate1 value) tag
  if let some unfolded ← unfoldDefinition? plan then return ← planPremise unfolded tag
  let premise ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Refinement.Premise #[plan])
    (tag ++ `premise)
  return (premise, #[premise.mvarId!])

def interpretationFamily (type : Expr) : MetaM Bool := do
  forallTelescope type fun binders body => do
    return !binders.isEmpty &&
      (← Density.Registry.semanticHead? body).any fun head => !head.kernel

def derivableHead (type : Expr) : MetaM Bool := do
  return type.isAppOf ``Ch.Meaning.Measurable.ValueEvidence ||
    type.isAppOf ``Core.Answer || type.isAppOf ``Core.Agreement.Answers ||
    (← Core.Rules.requestKey? type).isSome ||
    (← Density.Registry.semanticHead? type).any (!·.kernel)

def applyRuleDerivable (type : Expr) : MetaM Bool := do
  let type := type.cleanupAnnotations
  if (← Density.Registry.semanticHead? type).any (!·.kernel) || (← Density.Registry.safeGoal? type).isSome then
    return true
  let type ← whnfR type
  if ← derivableHead type then return true
  if ← interpretationFamily type then return true
  if (← Assume.hypotheticalBinders? type).isSome then return true
  forallTelescopeReducing type
    fun _ body => do return (← whnfR body).isAppOf ``Probability.Measure.Measure.SFinite

def holeTag (premise hole : Name) : Name :=
  if hole.isAnonymous then premise
  else if premise.isPrefixOf hole then hole
  else premise ++ hole

partial def etaThroughMData (expression : Expr) : Expr :=
  match expression.consumeMData with
  | .lam name domain body info =>
      match (etaThroughMData body).consumeMData with
      | .app function argument =>
          if argument.consumeMData == .bvar 0 && !function.hasLooseBVar 0 then
            etaThroughMData (function.lowerLooseBVars 1 1)
          else .lam name domain body info
      | _ => .lam name domain body info
  | other => other

partial def readGoalProofs (binders : Array Expr) (outside : Array MVarId) (pattern target : Expr)
    (depth : Nat := 32) : MetaM Unit := do
  if depth == 0 then return
  let pattern := etaThroughMData (← instantiateMVars (etaThroughMData (← instantiateMVars pattern)))
  let target := etaThroughMData target
  if let .mvar id := pattern then
    let ours := binders.contains pattern || ((← id.getKind).isNatural && !outside.contains id)
    if ours && (← isProp (← inferType pattern)) &&
        !(← instantiateMVars target).consumeMData.isMVar then
      if ← isDefEq (← inferType pattern) (← inferType target) then
        discard <| id.tryAssign target
    return
  unless pattern.hasMVar do return
  let (pattern, target) ← if pattern.getAppFn == target.getAppFn then pure (pattern, target)
  else pure (etaThroughMData (← whnfR pattern), etaThroughMData (← whnfR target))
  let (patternHead, patternArguments) := (pattern.getAppFn, pattern.getAppArgs)
  let (targetHead, targetArguments) := (target.getAppFn, target.getAppArgs)
  unless patternHead.isConst && patternHead == targetHead &&
      patternArguments.size == targetArguments.size do
    return
  for (inner, outer) in patternArguments.zip targetArguments do
    readGoalProofs binders outside inner outer (depth - 1)

def requestResult (type : Expr) : Bool :=
  type.isAppOf ``Core.Answer || type.isAppOf ``Refinement

def requestPremise (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type.consumeTypeAnnotations fun _ body => do
    return requestResult (← whnfR body)

def optionalHole? (type : Expr) : Option Expr :=
  let type := type.consumeTypeAnnotations
  if type.isAppOfArity ``Core.Rules.OptionalHole 1 then some type.appArg! else none

def holeKind (type : Expr) (info : BinderInfo) : MetaM MessageData := do
  if optionalHole? type |>.isSome then return m!"optional"
  if ← requestPremise type then return m!"request"
  if info.isInstImplicit then return m!"obligation"
  if ← forallTelescopeReducing type.consumeTypeAnnotations fun _ body => isProp body then
    return m!"obligation"
  return m!"parameter"

def holeListing (binders : Array (Name × Expr)) (infos : Array BinderInfo) :
    TacticM MessageData := do
  let mut lines := m!""
  for ((role, argument), info) in binders.zip infos do
    if (← argument.mvarId!.isAssigned) || (← argument.mvarId!.isDelayedAssigned) then continue
    let type ← instantiateMVars (← inferType argument)
    let shown := (optionalHole? type).getD type.consumeTypeAnnotations
    lines := m!"{lines}\n  {role} ({← holeKind type info}): {MessageData.nest 4 m!"{shown}"}"
  return lines

def templateShaped (constant : Name) : MetaM Bool := do
  forallTelescopeReducing (← getConstInfo constant).type fun binders body => do
    unless ← requestPremise body do return false
    binders.anyM fun binder => do
      return (← binder.fvarId!.getBinderInfo).isExplicit &&
        (← requestPremise (← inferType binder))

def tacticValue (value : Term) : Bool := value.raw.isOfKind ``Lean.Parser.Term.byTactic

def answerParts? (type : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Level)) := do
  let type ← whnfR type
  unless type.isAppOfArity ``Core.Answer 4 do return none
  let .const _ [level] := type.getAppFn | return none
  return some (type.getArg! 0, type.getArg! 1, type.getArg! 2, type.getArg! 3, level)

def rewriteHint? : TacticM (Option Expr) := do
  let goal :: _ ← getGoals | return none
  goal.withContext do
    let some (_, subject, _, source, _) ← answerParts? (← instantiateMVars (← goal.getType)) | return none
    unless subject.isAppOfArity ``Core.Law.churchLawSubject 3 do return none
    return some (mkAppN (mkConst ``Core.ProgramRewrite) (subject.getAppArgs.push source))

inductive Producer where
  | template (constant : Option Name)
  | rewrite
  | value

def producerType? (constant : Option Name) (type : Expr) : MetaM (Option Producer) := do
  let type ← whnfR type.consumeTypeAnnotations
  if type.isAppOf ``Core.Answer then return some .value
  forallTelescopeReducing type fun _ body => do
    let result ← whnfR body
    if (Core.ProgramRewrite.source? result).isSome then return some .rewrite
    if requestResult result then return some (.template constant)
    if result.getAppFn.isConst then return some .value
    return none

def expressionProducer? (value : Term) : TacticM (Option Producer) := withoutModifyingState do
  try
    let term ← Term.withoutErrToSorry <| withoutRecover <| Term.elabTerm value (← rewriteHint?)
    if term.isMVar then return none
    producerType? term.getAppFn.constName? (← instantiateMVars (← inferType term))
  catch error =>
    Core.Tactic.LoadFault.rethrowLoadFault error
    return none

def producerKind (value : Term) (expressions := true) : TacticM Producer := do
  let stx := Ch.Surface.Core.unparen value.raw
  let head := if stx.isOfKind ``Parser.Term.app then stx[0] else stx
  if head.isIdent then
    if let some decl := (← getLCtx).findFromUserName? head.getId then
      if let some kind ← producerType? none decl.type then return kind
    else if let some name ← observing? (realizeGlobalConstNoOverload head) then
      if let some kind ← producerType? (some name) (← getConstInfo name).type then return kind
  unless expressions && !tacticValue value do return .value
  if head != stx then
    if let some kind ← expressionProducer? ⟨head⟩ then return kind
  return (← expressionProducer? value).getD .value

def nestedCall? (value : Term) (expressions := true) : TacticM (Option (Term × Array (Ident × Term))) := do
  let kind ← producerKind value expressions
  if let .value := kind then return none
  let stx := Ch.Surface.Core.unparen value.raw
  if stx.isIdent then return some (⟨stx⟩, #[])
  unless stx.isOfKind ``Parser.Term.app && stx[0].isIdent do return some (value, #[])
  let mut named : Array (Ident × Term) := #[]
  for argument in stx[1].getArgs do
    if argument.isOfKind ``Parser.Term.namedArgument then
      named := named.push (⟨argument[1]⟩, ⟨argument[3]⟩)
    else
      let .template (some constant) := kind | return some (value, #[])
      if ← templateShaped constant then
        throwErrorAt argument "apply_rule: name the parameter: \
          `{constant.getString!} (<hole> := …)`"
      return none
  return some (⟨stx[0]⟩, named)

def templateHead (template : Term) : TacticM (Expr × Name) := withoutRecover do
  let mut head ←
    if !template.raw.isIdent && (← producerKind template) matches .rewrite then
      elabTerm template (← rewriteHint?) (mayPostpone := true)
    else
      elabTermForApply template
  head ← instantiateMVars head
  if head.isMVar then
    Term.synthesizeSyntheticMVarsNoPostponing
    head ← instantiateMVars head
  return (head, ← templateName head)

def codeShown (type : Expr) : MetaM Expr := do
  let reduced ← whnf type
  unless reduced.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do return type
  let judgment ← whnf reduced.appArg!
  unless judgment.isAppOfArity ``RePPL.Ch.Syntax.Core.Judgment.code 2 do return type
  return mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Code) reduced.appFn!.appArg! judgment.appFn!.appArg!
    judgment.appArg!

/-- Elaborate a named value with `N` bound to the count the rule's conclusion
states at the goal, when its `count` is determined there. -/
def withCount (binders : Array (Name × Expr)) (elaborate : TermElabM Expr) : TermElabM Expr := do
  let some (_, count) := binders.find? (·.1 == `count) | elaborate
  let count ← instantiateMVars count
  if count.hasExprMVar then return ← elaborate
  unless ← isDefEq (← inferType count) (mkConst ``Nat) do return ← elaborate
  withLetDecl `N (mkConst ``Nat) count fun local_ => do
    let elaborated ← instantiateMVars (← elaborate)
    return (elaborated.abstract #[local_]).instantiate1 count

def fillNamedOrWait (template : Name) (binders : Array (Name × Expr)) (infos : Array BinderInfo)
    (name : Ident) (value : Term) : TacticM (Except Exception (Option MVarId)) := do
  let wanted := name.getId.eraseMacroScopes
  let some (_, argument) := binders.find? (·.1 == wanted)
    | throwErrorAt name "apply_rule: `{template}` has no hole `{wanted}`. Its holes are:\
        {← holeListing binders infos}"
  let type := (← instantiateMVars (← inferType argument)).cleanupAnnotations
  let assign (elaborated : Expr) (agreement : Option MVarId) :
      TacticM (Except Exception (Option MVarId)) := do
    unless ← isDefEq argument elaborated do
      throwErrorAt value "apply_rule: the goal determines `{wanted}` as{indentExpr
        (← instantiateMVars argument)}\nwhich is not{indentExpr elaborated}"
    return .ok agreement
  Term.withoutErrToSorry do
    let check : TacticM Expr := do
      let elaborated ← Term.elabTermEnsuringType value type
      Term.synthesizeSyntheticMVarsNoPostponing
      pure elaborated
    let some (carrier, subject, request, source, level) ← answerParts? type
      | return ← assign (← check) none
    let saved ← saveState
    let checked ← try check
    catch answerError =>
      Core.Tactic.LoadFault.rethrowLoadFault answerError
      saved.restore
      let elaborated ←
        try Term.elabTerm value none
        catch valueError =>
          Core.Tactic.LoadFault.rethrowLoadFault valueError
          throw answerError
      let valueType ← instantiateMVars (← inferType elaborated)
      if valueType.getAppFn.isMVar then
        throw answerError
      let exhibitType := mkApp2 (mkConst ``Core.Request.RequestExh [level]) carrier request
      if ← isDefEq valueType exhibitType then
        Term.synthesizeSyntheticMVarsNoPostponing
        let exhibit ← instantiateMVars elaborated
        let agreement ← mkFreshExprSyntheticOpaqueMVar
          (mkAppN (mkConst ``Core.Agreement.Answers [level]) #[carrier, subject, request, source, exhibit])
        return ← assign (mkAppN (mkConst ``Core.Answer.ofAgreement [level])
          #[carrier, subject, request, source, exhibit, agreement]) (some agreement.mvarId!)
      if (← answerParts? valueType).isSome then
        saved.restore
        let missing ← getMVars type
        for (_, other) in binders do
          if missing.contains other.mvarId! && !(← isProof other) then
            return .error answerError
        throw answerError
      throwErrorAt value "apply_rule: `{wanted}` takes an answer{indentExpr type}\nor its \
        exhibit{indentExpr (← codeShown (← instantiateMVars exhibitType))}\n\
        but{indentExpr elaborated}\nhas type{indentExpr (← codeShown valueType)}"
    assign checked none

def fillNamed (template : Name) (binders : Array (Name × Expr)) (infos : Array BinderInfo)
    (name : Ident) (value : Term) : TacticM (Option MVarId) := do
  match ← fillNamedOrWait template binders infos name value with
  | .ok agreement => return agreement
  | .error error => throw error

def isPremise (type : Expr) (info : BinderInfo) : MetaM Bool := do
  if info.isInstImplicit || (← isProp type.consumeTypeAnnotations) then return true
  forallTelescopeReducing type.consumeTypeAnnotations fun _ body => do
    if ← isProp body then return true
    let reduced ← whnfR body
    return reduced.isAppOf ``Refinement || (← derivableHead reduced) ||
      reduced.isAppOf ``Probability.Measure.Measure.SFinite

/-- A premise that is a Boolean equation its default would close, decided by
the kernel: an `Eq` at `Bool`, with a default, and with no metavariable left.
It gives whether the sides reduce to the same constructor, and the left side,
or nothing where either side reduces to no constructor. The reduction is the
candidate's own work and counts against its heartbeats, not the cap on a
default's proof. -/
def booleanDecision? (type : Expr) (info : BinderInfo) : MetaM (Option (Bool × Expr × Expr)) := do
  unless type.getOptParamDefault?.isSome || type.getAutoParamTactic?.isSome do return none
  unless ← isPremise type info do return none
  let proposition ← instantiateMVars type.appFn!.appArg!
  if proposition.hasExprMVar then return none
  let some (sort, left, right) := (← whnfR proposition).eq? | return none
  unless (← whnfR sort).isConstOf ``Bool do return none
  let constructor (term : Expr) : MetaM (Option Name) := do
    let some value ← RePPL.Meta.Kernel.kernelWhnf? term | return none
    return value.constName?.filter fun head => head == ``Bool.true || head == ``Bool.false
  let some leftHead ← constructor left | return none
  let some rightHead ← constructor right | return none
  return some (leftHead == rightHead, proposition, left)

/-- What a binder's default did: nothing, since it has none or it did not
match; `refused`, a default tactic that ran and failed, with its error; closed
a premise; or computed a parameter. -/
inductive DefaultClosure where
  | none
  | refused (reason : MessageData)
  | premise
  | computed (tactic : Syntax)

def armNames (tags : Array Name) (tag : Name) : Bool :=
  let tag := tag.eraseMacroScopes
  tags.any fun arm => arm == tag || arm.isSuffixOf tag

def defaultProvenance (expression : Expr) : MetaM Bool := do
  let closed ← mkLambdaFVars (← getLCtx).getFVars expression (usedOnly := true)
  return (← Trace.Evidence.Refutation.checkProvenance closed).isNone

def checkDefaultProof (proposition proof : Expr) : MetaM Bool := do
  let proposition ← instantiateMVars proposition
  let proof ← instantiateMVars proof
  if proposition.hasMVar || proof.hasMVar then return false
  let checked := mkApp2 (mkConst ``id [.zero]) proposition proof
  let closed ← mkLambdaFVars (← getLCtx).getFVars checked (usedOnly := true)
  Trace.Evidence.Refutation.checkProof (← inferType closed) closed
    (some (Core.Tactic.Decision.decisionHeartbeats * 1000))

def reflexiveDefaultProof? (proposition : Expr) : MetaM (Option Expr) := do
  let target ← whnfR proposition
  unless target.isAppOfArity ``Eq 3 do return none
  let .const _ levels := target.getAppFn | return none
  return some (mkApp2 (mkConst ``Eq.refl levels) (target.getArg! 0) (target.getArg! 1))

def reflexiveDefaultSyntax (syntax_ : Syntax) : Bool :=
  let tactics : Array Syntax := match syntax_ with
    | `(tacticSeq| { $tactics;* }) => tactics.getElems.map (·.raw)
    | `(tacticSeq| $tactics;*) => tactics.getElems.map (·.raw)
    | _ => #[syntax_]
  match tactics with
  | #[tactic] =>
      match tactic with
      | `(tactic| rfl) => true
      | _ => false
  | _ => false

/-- The carrier a binder asks for, read from its type once the type is known
(`Bracket.availableCarrier?`). A rule whose conclusion is a law request names
no carrier, so the goal does not hand this binder its value. -/
def carrierEvidence? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← instantiateMVars type).cleanupAnnotations
  unless type.isAppOfArity ``RePPL.Ch.Syntax.FirstOrder 1 do return none
  if type.hasExprMVar then return none
  Bracket.availableCarrier? type.appArg!

def closeDefaultAt (argument type : Expr) (info : BinderInfo) : TacticM DefaultClosure := do
  let goal := argument.mvarId!
  if ← goal.isAssigned then return .none
  let type ← instantiateMVars type
  let premise ← isPremise type info
  if premise then
    if let some value := type.getOptParamDefault? then
      let proposition := type.appFn!.appArg!
      if ← isProp proposition then
        let saved ← saveState
        return ← tryCatchRuntimeEx (do
          Core.Tactic.Decision.withProofConstructionCap do
            unless (← defaultProvenance proposition) && (← defaultProvenance value) do
              throwError "the default depends on runtime evaluation"
            unless ← isDefEq argument value do
              throwError "the default does not match"
          unless ← checkDefaultProof proposition (← instantiateMVars argument) do
            throwError "the default proof failed evidence checking"
          return .premise)
          fun error => do
            saved.restore
            Core.Tactic.LoadFault.rethrowLoadFault error
            if error.isRuntime then Bracket.noteResource
            return .none
      return if ← isDefEq argument value then .premise else .none
  if let some (.const tactic _) := type.getAutoParamTactic? then
    let .ok syntax_ := evalSyntaxConstant (← getEnv) (← getOptions) tactic | return .none
    let saved ← saveState
    let goals ← getGoals
    return ← tryCatchRuntimeEx (do
      let proposition := type.appFn!.appArg!
      let proofDefault ← isProp proposition
      let construct := do
        if proofDefault then
          unless ← defaultProvenance proposition do
            throwError "the default proposition depends on runtime evaluation"
          if !proposition.hasMVar && reflexiveDefaultSyntax syntax_ then
            if let some proof ← reflexiveDefaultProof? proposition then
              return some proof
        if proofDefault then
          let bare ← goal.replaceTargetDefEq proposition
          setGoals [bare]
          Term.withoutErrToSorry <| withoutRecover <| evalTactic syntax_
          unless (← getGoals).isEmpty do
            throwError "the default left goals"
        else
          let bare ← goal.withContext do
            mkFreshExprSyntheticOpaqueMVar proposition (← goal.getTag)
          setGoals [bare.mvarId!]
          Term.withoutErrToSorry <| withoutRecover <| evalTactic syntax_
          unless (← getGoals).isEmpty do
            throwError "the default left goals"
          goal.assign (← instantiateMVars bare)
        return none
      let reflexive ← if proofDefault then Core.Tactic.Decision.withProofConstructionCap construct else construct
      if proofDefault then
        let proof ← match reflexive with
          | some proof => pure proof
          | none => instantiateMVars argument
        unless ← checkDefaultProof proposition proof do
          throwError "the default proof failed evidence checking"
        if reflexive.isSome then goal.assignChecked proof
      setGoals goals
      return if premise then .premise else .computed syntax_)
      fun error => do
        saved.restore
        Core.Tactic.LoadFault.rethrowLoadFault error
        if error.isRuntime then Bracket.noteResource
        return .refused error.toMessageData
  if let some proof ← carrierEvidence? type then
    return if ← isDefEq argument proof then .premise else .none
  if premise && info.isInstImplicit then
    if let some instance_ ← synthInstance? type then
      return if ← isDefEq argument instance_ then .premise else .none
  return .none

def closeDefault (argument : Expr) (info : BinderInfo) : TacticM DefaultClosure := do
  closeDefaultAt argument (← argument.mvarId!.getType) info

/-- A premise whose default reads other binders of the same application, closed
by its default only once derive has solved them. `type` is the binder's type
with its default, as the rule states it. -/
structure PendingDefault where
  role : Name
  goal : MVarId
  type : Expr
  info : BinderInfo
  after : Array (Name × MVarId)

def PendingDefault.ready (pending : PendingDefault) : MetaM Bool :=
  pending.after.allM fun (_, hole) => return (← hole.isAssigned) || (← hole.isDelayedAssigned)

def PendingDefault.roles (pending : PendingDefault) : Array Name :=
  pending.after.map (·.1)

def defaultAfter (binders : Array ((Name × Expr) × BinderInfo)) (argument : Expr)
    (info : BinderInfo) : MetaM (Array (Name × MVarId)) := do
  let type ← instantiateMVars (← inferType argument)
  if type.getOptParamDefault?.isNone && type.getAutoParamTactic?.isNone then return #[]
  unless ← isPremise type info do return #[]
  let mentioned ← getMVars type
  binders.filterMapM fun ((role, other), otherInfo) => do
    let .mvar hole := other | return none
    if other == argument || !mentioned.contains hole then return none
    if (← hole.isAssigned) || (← hole.isDelayedAssigned) then return none
    unless ← isPremise (← instantiateMVars (← hole.getType)) otherInfo do return none
    return some (role, hole)

def closePending (pending : PendingDefault) : TacticM Bool := do
  let goal := pending.goal
  if ← goal.isAssigned then return false
  let stated ← instantiateMVars (← goal.getType)
  let type := mkApp2 pending.type.appFn!.appFn! stated pending.type.appArg!
  let kind ← goal.getKind
  goal.setKind .natural
  let closed ← closeDefaultAt (.mvar goal) type pending.info
  goal.setKind kind
  return closed matches .premise

def closeDefaults (binders : Array ((Name × Expr) × BinderInfo)) (tag : Name)
    (deferred reserved : Array Name) :
    TacticM (Array Name × Array PendingDefault × Array (Name × Syntax) ×
      Array (Name × MessageData)) := do
  let mut defaulted : Array Name := #[]
  let mut pending : Array PendingDefault := #[]
  let mut computed : Array (Name × Syntax) := #[]
  let mut refused : Array (Name × MessageData) := #[]
  for ((role, argument), info) in binders do
    if optionalHole? (← instantiateMVars (← inferType argument)) |>.isSome then continue
    if deferred.contains role || armNames reserved (tag ++ role) then continue
    let closure ← closeDefault argument info
    if let .refused reason := closure then refused := refused.push (role, reason)
    match closure with
    | .none | .refused _ =>
        let after ← defaultAfter binders argument info
        unless after.isEmpty do
          pending := pending.push
            { role, goal := argument.mvarId!, type := ← inferType argument, info, after }
    | .premise => defaulted := defaulted.push role
    | .computed tactic => computed := computed.push (role, tactic)
  return (defaulted, pending, computed, refused)

def unfilledParameters (binders : Array ((Name × Expr) × BinderInfo)) : MetaM (Array Name) :=
  binders.filterMapM fun ((role, argument), info) => do
    if (← argument.mvarId!.isAssigned) || (← argument.mvarId!.isDelayedAssigned) then return none
    let type ← instantiateMVars (← inferType argument)
    if (optionalHole? type).isSome || (← isPremise type info) then return none
    return some role

def unreservedParameterReceipt (enabled : Bool) (binders : Array ((Name × Expr) × BinderInfo))
    (tag : Name) (deferred reserved : Array Name) : TacticM (Option (Array Name)) := do
  if !enabled || reserved.isEmpty then return none
  let saved ← saveState
  try
    if (← unfilledParameters binders).isEmpty then return none
    saved.restore
    discard <| closeDefaults binders tag deferred #[]
    return some (← unfilledParameters binders)
  finally saved.restore

structure TemplateApplication where

  template : Name

  declaration : Option Name

  gradeLaw? : Option Name := none

  filled : Array (Name × Expr)

  determined : Array Name

  opened : Array MVarId

  parameters : Array Name

  unreservedParameters? : Option (Array Name) := none

  defaulted : Array Name := #[]

  pending : Array PendingDefault := #[]

  computed : Array (Name × Syntax) := #[]

  refused : Array (Name × MessageData) := #[]

  optional : Array (Name × MVarId × MVarId) := #[]

  deferred : Array (Name × MVarId × Term) := #[]

def candidateBudgetTag : Name := `reppl.derive.candidateBudget

/-- `goal` changed to the view its rule is applied at (`Select.viewFor`), by
one definitional step marked `Select.viewed`, or `goal` itself when the rule
reads the goal as it stands. -/
def viewedGoal (goal : MVarId) (head : Expr)
    (selected : Option Core.Decompose.Select.GoalView := none) : MetaM MVarId := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let chosen ← match selected with
    | some view => if ← view.reusableAt target then pure (some view) else pure none
    | none => pure none
  let (view, correspondence) ← match chosen with
    | some view => pure (view.target, view.correspondence)
    | none =>
        let some rule := head.getAppFn.constName? | return goal
        let some view ← Core.Decompose.Select.viewFor rule target | return goal
        pure (view, none)
  if let some proof := correspondence then
    unless ← isDefEq (← inferType proof) (← mkEq target view) do
      throwError "the selected goal view has an equality for different endpoints"
    return ← goal.replaceTargetEq view proof
  if view == target then return goal
  unless ← isDefEq target view do
    throwError "the selected goal view is not definitionally equal to its original goal"
  let next ← mkFreshExprSyntheticOpaqueMVar view (← goal.getTag)
  goal.assignChecked (mkApp2 (mkConst ``Core.Decompose.Select.viewed [← getLevel target]) target next)
  return next.mvarId!

def bindLift? (program : Expr) : Option (Nat × Name) := do
  guard (program.isAppOfArity ``Ch.Syntax.Core.Phrase.bind 7)
  let grade (index : Nat) := Match.gradeValue? Match.matchDepthLimit (program.getArg! index)
  match grade 3, grade 4 with
  | some .prob, some .sfin => some (3, ``Ch.Meaning.Rewrite.lift_source_bind_lawRefines)
  | some .sfin, some .prob => some (4, ``Ch.Meaning.Rewrite.lift_body_bind_lawRefines)
  | _, _ => none

def asksMeasure (stated : Expr) (index : Nat) : MetaM Bool := do
  let some (_, pattern) ← Core.Decompose.Descriptor.answerParts? stated | return false
  let pattern ← whnfR pattern
  return pattern.isAppOfArity ``Ch.Syntax.Core.Phrase.bind 7 &&
    Match.gradeValue? Match.matchDepthLimit (pattern.getArg! index) == some .sfin

def needsBindLift (declaration : Name) (program : Expr) : MetaM Bool := do
  let some (index, _) := bindLift? program | return false
  forallTelescopeReducing (← getConstInfo declaration).type fun _ stated => asksMeasure stated index

def matchBindGrade (goal : MVarId) (stated target : Expr) : MetaM (MVarId × Option Name) := do
  let target ← whnfR target
  unless target.isAppOfArity ``Core.Answer 4 &&
      (target.getArg! 1).isAppOf ``Core.Law.churchLawSubject do return (goal, none)
  let program ← whnfR (target.getArg! 3)
  let some (index, law) := bindLift? program | return (goal, none)
  unless ← asksMeasure stated index do return (goal, none)
  let refines ← mkAppM law #[program.getArg! 5, program.getArg! 6]
  let [lifted] ← goal.apply (← mkAppM ``Core.Answer.refineProgram #[refines])
    | throwError "lifting a bind left more than one premise"
  return (lifted, some law)

/-- Apply one inference rule to the current form of a Lean goal. `head` is the
elaborated rule term, `name` labels its diagnostics and subgoals, and `named`
supplies arguments by binder name. The rule's conclusion must match the goal,
possibly through an equality checked by Lean. Remaining arguments become
named obligations, with instance arguments and declared defaults attempted
where applicable.

`reserved` names obligations assigned to explicit case arms, so automatic
filling leaves them for those arms. `checkUnreservedParameters` additionally
checks whether reservations conceal unresolved parameters. A rule returning
a `Refinement` describes dependent premises and a reconstruction of the
answer, which this function applies to fresh premise goals.

The returned `TemplateApplication` records supplied and inferred arguments,
remaining goals, defaults, and deferred fillings. Failure restores the saved
tactic state. Success may leave obligations open, so it is not by itself a
completed inference answer. -/
def applyTemplateAt (goal : MVarId) (head : Expr) (name : Name) (named : Array (Ident × Term))
    (reserved : Array Name) (checkUnreservedParameters : Bool := false) : TacticM TemplateApplication := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let parent ← goal.getTag
  let saved ← saveState
  try
    let type ← instantiateMVars (← inferType head)
    let (rule, names) ← forallTelescopeReducing type fun binders result => do
      let names ← binders.mapM (·.fvarId!.getUserName)
      unless (Core.ProgramRewrite.source? (← whnfR result)).isSome do return (head, names)
      let lifted ← mkAppM ``Core.ProgramRewrite.answer #[mkAppN head binders]
      let extra ← forallTelescopeReducing (← inferType lifted) fun rest _ =>
        rest.mapM (·.fvarId!.getUserName)
      return (← mkLambdaFVars binders lifted, names ++ extra)
    let type ← if rule == head then pure type else inferType rule
    let (arguments, infos, conclusion) ← forallMetaTelescopeReducing type
    let binders := (names.mapIdx fun index name => binderRole name index).zip arguments
    let conclusion ← whnfR conclusion
    let plan := conclusion.isAppOfArity ``Refinement 1 &&
      !(← whnfR target).isAppOfArity ``Refinement 1
    let stated := if plan then conclusion.appArg! else conclusion
    let (goal, gradeLaw?) ← matchBindGrade goal stated target
    let target ← if gradeLaw?.isSome then instantiateMVars (← goal.getType) else pure target
    let .done matched ← Bracket.attemptCandidate goal name
        (try
          if rule != head then
            if ← isDefEq stated target then return .ok none
          Match.matchTerms name stated target
          catch _ => pure (.error (Match.Miss.mk name stated.getAppFn target.getAppFn none)))
      | throwError (MessageData.tagged candidateBudgetTag
          m!"apply_rule: unifying `{name}` with the goal ran past its budget")
    let (goal, read) ← match matched with
      | .error miss => throwError "apply_rule: {miss.line}"
      | .ok none => pure (goal, target)
      | .ok (some restated) =>
        if restated.definitional then
          pure (goal, restated.term)
        else
          pure (← goal.replaceTargetEq (← instantiateMVars stated) restated.proof, restated.term)
    readGoalProofs arguments (← getMVars target) stated read
    let mut determined : Array Name := #[]
    for (role, argument) in binders do
      if (← argument.mvarId!.isAssigned) || (← argument.mvarId!.isDelayedAssigned) then
        determined := determined.push role
    let mut filled : Array (Name × Expr) := #[]
    let mut later : Array (Ident × Term) := #[]
    let mut agreements : Array (Name × MVarId) := #[]
    let mut seen : Array Name := #[]
    for (parameter, value) in named do
      let wanted := parameter.getId.eraseMacroScopes
      if seen.contains wanted then
        throwErrorAt parameter "apply_rule: `{wanted}` is filled twice"
      seen := seen.push wanted
      if let some (_, argument) := binders.find? (·.1 == wanted) then
        if (Ch.Surface.Core.unparen value.raw).isOfKind ``Parser.Term.hole then continue
        let type ← instantiateMVars (← inferType argument)
        if (optionalHole? type).isSome then
          later := later.push (parameter, value)
          continue
        let request ← requestPremise type
        if request || (← isProp type) then
          if tacticValue value || (← nestedCall? value request).isSome then
            later := later.push (parameter, value)
            continue
      match ← fillNamedOrWait name binders infos parameter value with
      | .error _ =>
        later := later.push (parameter, ← `(by exact $value))
        continue
      | .ok (some agreement) => agreements := agreements.push (wanted, agreement)
      | .ok none => pure ()
      if let some (_, argument) := binders.find? (·.1 == wanted) then
        filled := filled.push (wanted, ← instantiateMVars argument)
    for (role, argument) in binders do
      unless (← argument.mvarId!.isAssigned) || (← argument.mvarId!.isDelayedAssigned) do
        if (← whnfR (← inferType argument)).isAppOf `RePPL.Inference.Exact.Encoded.Encoding then
          throwError "template: `{name}` takes an encoding its conclusion does not state; \
            name it with `({role} := …)`"
    for ((role, argument), info) in binders.zip infos do
      if (← argument.mvarId!.isAssigned) || (← argument.mvarId!.isDelayedAssigned) then continue
      match ← booleanDecision? (← instantiateMVars (← inferType argument)) info with
      | some (false, _, _) =>
          throwError "apply_rule: `{name}` does not apply: its premise `{role}` is false"
      | some (true, proposition, left) =>
          if ← defaultProvenance proposition then
            let right := (← whnfR proposition).appArg!
            let value := if right.isConstOf ``Bool.true || right.isConstOf ``Bool.false then right else left
            argument.mvarId!.assignChecked (← mkEqRefl value)
      | none => pure ()
    let deferredRoles := later.map (·.1.getId.eraseMacroScopes)
    let unreservedParameters? ← unreservedParameterReceipt checkUnreservedParameters
      (binders.zip infos) (parent ++ name) deferredRoles reserved
    if let some parameters := unreservedParameters? then
      unless parameters.isEmpty do
        throwError "template: `{name}` has unresolved parameters before reservations: {parameters}"
    let (defaulted, initialPending, computed, refused) ← closeDefaults (binders.zip infos)
      (parent ++ name) deferredRoles reserved
    let mut pending := initialPending
    let stated ← instantiateMVars stated
    let target' ← whnfR target
    if stated.isAppOfArity ``Core.Answer 4 && target'.isAppOfArity ``Core.Answer 4 then
      let (program, wanted) := (stated.getArg! 3, target'.getArg! 3)
      unless program == wanted || program.hasExprMVar do
        let bare := program.consumeMData
        let sameSyntax := bare == wanted.consumeMData
        let spelled ← if sameSyntax then pure program else whnfR program
        for argument in arguments do
          let premise := argument.mvarId!
          if (← premise.isAssigned) || (← premise.isDelayedAssigned) then
            continue
          let type ← instantiateMVars (← premise.getType)
          if sameSyntax then
            let annotated := type.replace fun term =>
              if term.consumeMData == bare then some wanted else none
            if annotated != type then premise.setType annotated
            continue
          let abstracted ← Core.Tactic.Abstraction.abstract type program
          let abstracted ← if abstracted.hasLooseBVars || spelled == program then
              pure abstracted
            else
              Core.Tactic.Abstraction.abstract type spelled
          if abstracted.hasLooseBVars then
            premise.setType (abstracted.instantiate1 wanted)
    let tag := parent ++ name
    let mut opened : Array MVarId := #[]
    let mut parameters : Array Name := #[]
    let mut optional : Array (Name × MVarId × MVarId) := #[]
    let mut deferred : Array (Name × MVarId × Term) := #[]
    for ((role, argument), info) in binders.zip infos do
      let opening := argument.mvarId!
      let named? := later.find? (·.1.getId.eraseMacroScopes == role)
      if (← opening.isAssigned) || (← opening.isDelayedAssigned) then
        if let some (parameter, value) := named? then
          if let some agreement ← fillNamed name binders infos parameter value then
            agreements := agreements.push (role, agreement)
        if let some (_, agreement) := agreements.find? (·.1 == role) then
          agreement.setTag (tag ++ role)
          opened := opened.push agreement
        continue
      let value? := named?.map (·.2)
      if let some inner := optionalHole? (← instantiateMVars (← opening.getType)) then
        opening.setKind .syntheticOpaque
        let hole ← mkFreshExprSyntheticOpaqueMVar inner (tag ++ role)
        optional := optional.push (role, opening, hole.mvarId!)
        opened := opened.push hole.mvarId!
        if let some value := value? then
          let nested := (← requestPremise inner) && (← nestedCall? value).isSome
          if tacticValue value || nested then
            deferred := deferred.push (role, hole.mvarId!, value)
          else
            let elaborated ← Term.withoutErrToSorry <| withCount binders do
              let elaborated ← Term.elabTermEnsuringType value inner
              Term.synthesizeSyntheticMVarsNoPostponing
              pure elaborated
            hole.mvarId!.assignChecked elaborated
            filled := filled.push (role, ← instantiateMVars elaborated)
        continue
      if ← isPremise (← instantiateMVars (← opening.getType)) info then
        opening.setType (← instantiateMVars (← opening.getType)).cleanupAnnotations
      else
        parameters := parameters.push role
      opening.setKind .syntheticOpaque
      opening.setTag (tag ++ role)
      opened := opened.push opening
      if let some value := value? then
        deferred := deferred.push (role, opening, value)
    let applied ← instantiateMVars (mkAppN rule arguments)
    if plan then
      let (premise, premises) ← planPremise applied tag
      goal.assignChecked (← mkAppM ``Refinement.reconstruct #[applied, premise])
      opened := opened ++ premises
    else
      goal.assignChecked applied
    let declaration := head.getAppFn.constName?
    pending := pending.filter fun waiting => opened.contains waiting.goal
    return { template := name, declaration, gradeLaw?, filled, determined, opened, parameters, defaulted
             pending, computed, refused, optional, deferred, unreservedParameters? }
  catch error =>
    saved.restore
    throw error

def resolveOptional (application : TemplateApplication) (named : Array Name := #[]) :
    MetaM (Array (Name × Bool) × Array MVarId) := do
  let mut settled : Array (Name × Bool) := #[]
  let mut empty : Array MVarId := #[]
  for (role, binder, hole) in application.optional do
    let inner ← instantiateMVars (← hole.getType)
    if (← hole.isAssigned) || named.contains role then
      binder.assignChecked (← mkAppOptM ``Option.some #[some inner, some (Expr.mvar hole)])
      settled := settled.push (role, true)
    else
      binder.assignChecked (← mkAppOptM ``Option.none #[some inner])
      settled := settled.push (role, false)
      empty := empty.push hole
  return (settled, empty)

/-- Apply a template to a goal at the view its rule is applied at
(`viewedGoal`). A template that does not apply leaves the goal as it was. -/
def applyTemplate (goal : MVarId) (head : Expr) (name : Name) (named : Array (Ident × Term) := #[])
    (reserved : Array Name := #[])
    (selected : Option Core.Decompose.Select.GoalView := none)
    (checkUnreservedParameters : Bool := false) : TacticM TemplateApplication := do
  let saved ← saveState
  try
    let viewed ← viewedGoal goal head selected
    applyTemplateAt viewed head name named reserved checkUnreservedParameters
  catch error =>
    saved.restore
    throw error

def probeTemplate (goal : MVarId) (declaration : Name) : TacticM (Option (Array Name)) := do
  let saved ← saveState
  try
    let head ← mkConstWithFreshMVarLevels declaration
    let application ← applyTemplate goal head (← templateName head)
    saved.restore
    return some application.parameters
  catch error =>
    Core.Tactic.LoadFault.rethrowLoadFault error
    saved.restore
    return none

end RePPL.Inference.Derive.Cut

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
