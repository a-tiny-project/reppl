module
public meta import Lean.Elab.Tactic.ElabTerm

public import RePPL.Ch.Meaning.Fix.Weighted
public import RePPL.Ch.Meaning.Fix.Skeleton
public import RePPL.Ch.Meaning.Fix.Tail
public import RePPL.Ch.Meaning.Fix.Drift
public import RePPL.Inference.Weighted.Fix.Marginal
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Weighted.Request
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Core.Rules
public import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Declared.Combinators
public meta import RePPL.Inference.Core.RequestMetadata
public meta import RePPL.Inference.Core.Rules
public meta import RePPL.Inference.Core.Explain
public meta import RePPL.Inference.Core.Tactic.LoadFault
public meta import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Ch.Meaning.Safe.Tactic
public meta import RePPL.Ch.Surface.Strengthen
public meta import RePPL.Inference.Weighted.Fix.Marginal
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

/-!
# The weighted rule at `fix`

A properly weighted sampler of `fix init body` is `promote (fix init body')`,
where `body'` is a weighted sampler of the body in which each call of `again`
calls the sampler's own recursion (`fixWeighted`). It has two premises:

- **B**, the body: `FixWeighted .root environment body` assuming, at every call
  `force (app again s)`, the call's own obligation (`CallAnswers`). `derive`
  introduces the assumption and reads it at each call (`Derive/Assume`).
- **T**, termination: the skeleton's recursion has mass one at every
  environment. The skeleton is the sampler with its weights dropped, a body
  of the target's shape (`Ch.Meaning.Fix.Skeleton`), so the certificates that
  read a target (Fix/Generator, Fix/StateLoop) read it, and
  `Ch.Meaning.Fix.Skeleton.skeleton_terminates` carries its mass to the
  sampler's. It is the sampler's own termination stated at the skeleton
  (`terminates_iff`). A caller may supply it, and `derive` names it when
  nothing does.

`FixWeighted` is the obligation at one child of the body: a sampler child and
the proof that it keeps the target child's weighted tests
(`Ch.Meaning.Fix.Weighted.Keeping`), beside its skeleton and the proof that the
skeleton keeps the projection tests with the sampler child
(`Ch.Meaning.Fix.Skeleton.projection`), and the proof that the skeleton reads
as a body child (`Ch.Meaning.Fix.Congr.Readable`). Its routes mirror the body's reading
(`fixRead`) case by case, and nothing else:
- `FixWeighted.own`: a child that never names `again` is answered by an
  ordinary `WeightedSampler` answer at its erased context, which is first
  order, at every environment, and its skeleton is the answer's marginal
  read from the answer's construction (`Marginal.OwnMarginal`);
- `FixWeighted.bind` and `FixWeighted.cases`: a bind or a case split that names
  `again`;
- a call is the assumption, discharged by `Keeping` at calls
  (`Ch.Meaning.Fix.Weighted.keeping_call`).

The soundness is `Ch.Meaning.Fix.Weighted.fix_lintegral`: fixpoint induction
with the weighted test pair at equal approximant points. -/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Fix.Weighted

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax
open RePPL.Ch.Carrier.Space RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Encoded
open RePPL.Ch.Meaning.Fix.Weighted (Paired Keeping weight tests)
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.Weighted.Fix.Marginal (kernel_lintegral lintegral_meaning OwnMarginal keeping_marginal)

/-! ### Strengthening

A phrase that never names `again` has a strengthening: a phrase at the erased
context that `drop` renames back to it (`Strengthens`). A rule asks the
strengthening as an implicit argument beside a computed witness, and
`fix_strengthen` computes both. The strengthening keeps the phrase's own heads,
so a named program stays named. First it builds the erased phrase beneath
`paired.thin` together with a `Drops` proof, which `renameOption_of_drops` turns
into the renaming: the kernel checks it by typing, and a named code whose source
loses nothing is not read. When a node has no `Drops` rule, each variable moves
past `again`, each context the phrase states becomes the literal list of its
types without `again`, and evaluating the renaming checks the result. A phrase
whose arguments neither reaches, such as a substitution, is strengthened by
evaluation, with its phrase and variable constructors exposed and its contexts
literal. When the phrase names `again` the tactic fails, so a template that
asks it does not apply. -/

/-- `erased` strengthens `phrase` past `again`. -/
abbrev Strengthens {state result : Ty} {context current current' : Ctx}
    (paired : Paired state result context current current') {judgment : Judgment}
    (phrase : Phrase current judgment) (erased : Phrase paired.scope.erased judgment) : Type :=
  PLift (Syntax.Binding.PartialRenaming.renameOption phrase paired.scope.drop = some erased)

section Strengthen

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

/-- A phrase or variable with each of its phrase and variable constructors
exposed by evaluation and each context it states literal; other arguments are
kept. -/
meta partial def exposed (term : Expr) : MetaM Expr := do
  let type ← whnfR (← inferType term)
  if isContextType type then
    return literalContext (← contextTypes term)
  unless type.isAppOf ``RePPL.Ch.Syntax.Core.Phrase || type.isAppOf ``RePPL.Ch.Syntax.Core.Var do
    return term
  let term ← evaluate term
  term.withApp fun head arguments => do
    unless head.isConst do return term
    return mkAppN head (← arguments.mapM exposed)

/-- The strengthening of the phrase `renamed` renames, keeping its heads, when
evaluating the renaming confirms it: `some (some e)`. `some none` when the
phrase names `again` outside every substitution image, so the renaming fails
without evaluating it, and `none` when its syntax does not decide. -/
meta def strengthenedSyntax? (renamed : Expr) : MetaM (Option (Option Expr)) := do
  unless renamed.isAppOfArity ``RePPL.Ch.Syntax.Binding.PartialRenaming.renameOption 5 do return none
  let phrase := renamed.getArg! 2
  let scope ← match (renamed.getArg! 4).consumeMData.eta with
    | .proj _ _ scope => pure scope
    | drop =>
      if drop.isAppOf ``RePPL.Ch.Meaning.Safe.FixScope.drop then pure drop.appArg!
      else return none
  let saved ← saveState
  try
    let position ← variableIndex (← mkAppM ``RePPL.Ch.Meaning.Safe.FixScope.again #[scope])
    let current ← contextTypes (renamed.getArg! 0)
    let some candidate ← strengthenSyntax current position phrase | return some none
    check candidate
    let expected ← instantiateMVars (← mkAppM ``Option.some #[candidate])
    let renamed ← instantiateMVars renamed
    if renamed.hasMVar || expected.hasMVar then
      saved.restore
      return none
    if ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) renamed expected) then
      return some (some candidate)
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- The strengthening of the phrase `renamed` renames by `paired.scope.drop`,
with the proof `Drops` certifies it by: `(erased, proof)`, or `none` when a node
has no `Drops` rule or the phrase names `again`. -/
meta def dropsStrengthening? (renamed : Expr) : MetaM (Option (Expr × Expr)) := do
  unless renamed.isAppOfArity ``RePPL.Ch.Syntax.Binding.PartialRenaming.renameOption 5 do return none
  let scope ← match (renamed.getArg! 4).consumeMData.eta with
    | .proj _ _ scope => pure scope
    | drop =>
      if drop.isAppOf ``RePPL.Ch.Meaning.Safe.FixScope.drop then pure drop.appArg!
      else return none
  unless scope.isAppOf ``RePPL.Ch.Meaning.Fix.Weighted.Paired.scope do return none
  let paired := scope.appArg!
  let thin ← mkAppM ``RePPL.Ch.Meaning.Fix.Weighted.Paired.thin #[paired]
  let some (erased, drops) ← dropsCertificate? thin (renamed.getArg! 2) | return none
  let proof ← mkAppM ``RePPL.Ch.Meaning.Fix.Weighted.Paired.renameOption_of_drops #[paired, drops]
  return some (erased, proof)

elab "fix_strengthen" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← whnfR (← instantiateMVars (← goal.getType))
    unless target.isAppOfArity ``PLift 1 do
      throwError "fix_strengthen: the goal is not a strengthening{indentExpr target}"
    let equation := target.appArg!
    let some (_, renamed, expected) := equation.eq?
      | throwError "fix_strengthen: the goal is not a strengthening{indentExpr target}"
    if let some (erased, proof) ← dropsStrengthening? (← instantiateMVars renamed) then
      if ← withAssignableSyntheticOpaque (isDefEq expected (← mkAppM ``Option.some #[erased])) then
        goal.assign (mkApp2 (mkConst ``PLift.up target.getAppFn.constLevels!) equation proof)
        replaceMainGoal []
        return
    let strengthened ← match ← strengthenedSyntax? renamed with
      | some (some erased) => mkAppM ``Option.some #[erased]
      | some none => throwError "fix_strengthen: the phrase names `again`{indentExpr renamed}"
      | none =>
        let value ← evaluate renamed
        unless value.isAppOfArity ``Option.some 2 do
          throwError "fix_strengthen: the phrase names `again`{indentExpr renamed}"
        pure (mkApp value.appFn! (← exposed value.appArg!))
    unless ← withAssignableSyntheticOpaque (isDefEq expected strengthened) do
      throwError "fix_strengthen: the strengthened phrase does not match{indentExpr expected}"
    let proof ← mkEqRefl (← instantiateMVars expected)
    goal.assign (mkApp2 (mkConst ``PLift.up target.getAppFn.constLevels!) equation proof)
    replaceMainGoal []

elab "fix_safe" : tactic => do
  let goal ← getMainGoal
  let saved ← saveState
  try
    goal.withContext do
      let some type ← Meaning.Safe.Tactic.safeGoalType? goal
        | throwError "fix_safe: the goal is not safety"
      let context ← instantiateMVars (type.getArg! 0)
      let literal := literalContext (← contextTypes context)
      if literal == context then throwError "fix_safe: the context is already literal"
      let target := type.replace fun term => if term == context then some literal else none
      let retargeted ← goal.replaceTargetDefEq target
      setGoals [retargeted]
      evalTactic (← `(tactic| safe))
      unless (← getGoals).isEmpty do throwError "fix_safe: safety left obligations"
  catch error =>
    saved.restore
    RePPL.Inference.Core.Tactic.LoadFault.rethrowLoadFault error
    evalTactic (← `(tactic| safe))

end Strengthen

/-- `unfolded` is `phrase` with its head unfolded, at a phrase that names
`again` along `paired`. -/
abbrev Unfolds {state result : Ty} {context current current' : Ctx} {judgment : Judgment}
    (paired : Paired state result context current current') (phrase unfolded : Phrase current judgment) :
    Type :=
  PLift (paired.scope.omits phrase = false ∧ phrase = unfolded)

open Lean Meta Elab Tactic in
elab "fix_unfold" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← whnfR (← instantiateMVars (← goal.getType))
    unless target.isAppOfArity ``PLift 1 && target.appArg!.isAppOfArity ``And 2 do
      throwError "fix_unfold: the goal is not an unfolding{indentExpr target}"
    let conjunction := target.appArg!
    let named := conjunction.appFn!.appArg!
    let equation := conjunction.appArg!
    let some (_, phrase, unfolded) := equation.eq?
      | throwError "fix_unfold: the goal is not an unfolding{indentExpr target}"
    let phrase ← instantiateMVars phrase
    let namedProof ← mkFreshExprMVar named
    try
      let _ ← Lean.Elab.Tactic.run namedProof.mvarId! (evalTactic (← `(tactic| decide +kernel)))
    catch _ =>
      throwError "fix_unfold: the phrase never names `again`, so `own` answers it{indentExpr phrase}"
    let isConstructor (term : Expr) : MetaM Bool := do
      let some name := term.getAppFn.constName? | return false
      return (← getEnv).find? name matches some (.ctorInfo _)
    let mut value ← whnfR phrase
    if ← isConstructor value then
      throwError "fix_unfold: the phrase reads as a constructor{indentExpr phrase}"
    for _ in [0:Core.Decompose.Registry.unfoldBound] do
      if ← isConstructor value then break
      let some next ← Core.Decompose.Registry.unfoldHead? value | break
      value ← whnfR next
    unless ← isConstructor value do
      throwError "fix_unfold: the phrase does not unfold to a constructor{indentExpr phrase}"
    unless ← withAssignableSyntheticOpaque (isDefEq unfolded value) do
      throwError "fix_unfold: the unfolded phrase does not match{indentExpr unfolded}"
    let proof ← mkAppM ``And.intro #[← instantiateMVars namedProof, ← mkEqRefl phrase]
    goal.assign (mkApp2 (mkConst ``PLift.up target.getAppFn.constLevels!) conjunction proof)
    replaceMainGoal []

/-- An ordinary weighted answer at every environment weighs its target: its
sampler weighs every measurable test as the target's law integrates it, at
every quasi-Borel environment. -/
@[trust_claim] theorem answer_weighs {context : Ctx} {environment : FirstOrderContext context}
    {grade : Grade} {ty : Ty} (resultType : FirstOrder ty) {program : Code context grade ty}
    (answer : Weighted.Answer.Encoded.WeightedSamplerAnswer environment.space environment program
      (Encoding.closed environment)) :
    ∃ (safe : Meaning.Safe program Set.univ) (safe' : Meaning.Safe answer.exhibit Set.univ),
      ∀ input t t', tests ty t t' →
        lintegral
            (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
              (Meaning.Safe.Meaning.meaning program safe input)).val t =
          lintegral
            (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.product ty weight))
              (Meaning.Safe.Meaning.meaning answer.exhibit safe' input)).val t' := by
  obtain ⟨meaning, weighted, satisfies, reading, law⟩ :=
    Weighted.Law.view resultType answer
  subst law
  refine ⟨meaning.safe, reading.safe, fun input t t' paired => ?_⟩
  have measurable' := (Meaning.Fix.Weighted.tests_measurable paired).2
  obtain ⟨measurable, rfl⟩ := paired
  rw [lintegral_meaning meaning input measurable, lintegral_meaning reading input measurable']
  exact ((properlyWeighted_iff_lintegral.mp
      (satisfies (Meaning.FirstOrder.Values.toAtomicEnvironment environment input))).2 _
    (ENNRealMeasurable.comp measurable
      (Meaning.FirstOrder.Values.ofAtomic_measurable resultType))).symm

/-! ### The obligation at a body's children -/

/-- The scopes a body's reading opens along a pairing: the target's. -/
noncomputable def pairedOpened {state result : Ty} {context : Ctx} :
    {current current' : Ctx} → (paired : Paired state result context current current') →
      Meaning.Fix.Congr.Opened paired.scope
  | _, _, .root => .root
  | _, _, .plain bound paired => (pairedOpened paired).cons bound
  | _, _, .weighted bound paired => (pairedOpened paired).cons bound

/-- A weighted sampler of one child of a `fix` body, beside the target's
binders: a sampler child that names the sampler's `again` exactly where the
target child names the target's, and keeps the target child's weighted tests.
`environment` is the first-order evidence of the child's context without
`again`. -/
@[obligation, trust_claim] structure FixWeighted {state result : Ty} {context current current' : Ctx}
    (paired : Paired state result context current current')
    (environment : FirstOrderContext paired.scope.erased) {grade : Grade} {ty : Ty}
    (phrase : Phrase current (.code grade ty)) : Type where
  sampler : Phrase current' (.code .sfin (.product ty weight))
  omits : paired.scope'.omits sampler = paired.scope.omits phrase
  keeping : Keeping paired phrase sampler
  skeleton : Phrase current (.code grade ty)
  skeletonOmits : paired.scope.omits skeleton = paired.scope.omits phrase
  skeletonKeeping : Meaning.Fix.Weighted.KeepingAt Meaning.Fix.Skeleton.projection paired skeleton
    sampler
  /-- The skeleton reads as a `fix` body child (`Ch.Meaning.Fix.Congr.Readable`).
  Each template builds it from the facts it holds: a call and a case split from
  their strengthened, safe state or scrutinee, a bind and a case split from
  `skeletonOmits` and their `named`, and an own child from its marginal's
  first-order reading, which is safe everywhere. `terminates_of_stateLoop` and
  `drift V ε` read it, to run a tail skeleton as a state loop. -/
  skeletonReadable : Meaning.Fix.Congr.Readable (pairedOpened paired) skeleton

request_facts {
  key := ``FixWeighted
  category := some .obligation }

/-- The obligations at the calls of a `fix` body, which B assumes: each call of
`again` at a state that never names it, with the state's erased form and its
safety. -/
abbrev CallAnswers (state result : Ty) (context : Ctx) : Type :=
  ∀ {current current' : Ctx} (paired : Paired state result context current current')
    (environment : FirstOrderContext paired.scope.erased) (argument : Phrase current (.val state))
    {erased : Phrase paired.scope.erased (.val state)}
    (_strengthened : Strengthens paired argument erased := by fix_strengthen)
    (_safe : Meaning.Safe erased Set.univ := by fix_safe),
    FixWeighted paired environment (.force (.app (.var paired.scope.again) argument))

namespace FixWeighted

variable {state result : Ty} {context current current' : Ctx}
  (paired : Paired state result context current current')
  {environment : FirstOrderContext paired.scope.erased}

/-- A call answers its own obligation: the sampler calls its recursion at the
same state. -/
@[trust_claim] noncomputable def call : CallAnswers state result context :=
  fun paired _ argument erased strengthened safe =>
    { sampler := .force (.app (.var paired.scope'.again)
        ((erased.subst paired.values).rename paired.insert'))
      omits := by
        rw [Meaning.Safe.FixScope.omits_call, Meaning.Safe.FixScope.omits_call]
      keeping := Meaning.Fix.Weighted.keeping_call paired argument strengthened.down safe
      skeleton := .force (.app (.var paired.scope.again) argument)
      skeletonOmits := rfl
      skeletonKeeping := Meaning.Fix.Weighted.keeping_call paired argument strengthened.down safe
      skeletonReadable := .call strengthened.down safe }

/-- A child that never names `again` is answered by an ordinary weighted answer
at its erased context, at every environment. -/
@[algorithm, trust_claim] noncomputable def own {grade : Grade} {ty : Ty}
    {phrase : Phrase current (.code grade ty)} {erased : Phrase paired.scope.erased (.code grade ty)}
    (strengthened : Strengthens paired phrase erased := by fix_strengthen)
    (resultType : FirstOrder ty := by first_order)
    (answer : Weighted.Answer.Encoded.WeightedSamplerAnswer environment.space environment erased (Encoding.closed environment))
    (marginal : OwnMarginal resultType answer) :
    FixWeighted paired environment phrase where
  sampler := (Phrase.lift (answer.exhibit.subst paired.values)).rename paired.insert'
  omits := by
    rw [paired.omits_insert', ← paired.insert_erased strengthened.down, paired.omits_insert]
  keeping := by
    obtain ⟨safe, safe', weighs⟩ := answer_weighs resultType answer
    have substituted : Meaning.Safe (answer.exhibit.subst paired.values) Set.univ :=
      Meaning.Safe.subst _ paired.values (Paired.values_safe paired) safe'
    refine Meaning.Fix.Weighted.keeping_own paired phrase strengthened.down _ safe
      (Meaning.Safe.lift substituted) fun input t t' paired_ => ?_
    rw [weighs (paired.down input) t t' paired_,
      ← paired.meaning_values answer.exhibit safe' substituted input,
      (Meaning.Safe.Meaning.meaning_apply _ _ _).trans ((Meaning.Safe.lift_apply _ _ _).trans
        (congrArg (fun law => Probability.QuasiBorel.SFinite.ofProbability law)
          (Meaning.Safe.Meaning.meaningOn_eq_meaning _ substituted _ _)))]
    rfl
  skeleton := marginal.child.rename paired.insert
  skeletonOmits := by
    rw [paired.omits_insert, ← paired.insert_erased strengthened.down, paired.omits_insert]
  skeletonKeeping := keeping_marginal paired marginal.marginal
  skeletonReadable := by
    obtain ⟨childMeaning, _⟩ := marginal.marginal
    refine .own ?_ childMeaning.safe
    rw [Syntax.Binding.PartialRenaming.renameOption_rename _ paired.insert paired.scope.drop
        (fun boundVar => some boundVar) paired.drop_insert,
      Syntax.Binding.PartialRenaming.renameOption_identity]

/-- A bind that names `again`: the source's sampler, bound into the
continuation's under a weighted binder, multiplying the weights. -/
@[algorithm, trust_claim] noncomputable def bind {left right : Grade} {first ty : Ty}
    {source : Phrase current (.code left first)} {body : Phrase (first :: current) (.code right ty)}
    (firstType : FirstOrder first := by first_order)
    (named : paired.scope.omits (.bind source body) = false := by decide +kernel)
    (sources : FixWeighted paired environment source)
    (bodies : FixWeighted (.weighted first paired) (FirstOrderContext.cons firstType environment)
      body) :
    FixWeighted paired environment (.bind source body) where
  sampler := .bind sources.sampler (Meaning.Fix.Weighted.reweigh bodies.sampler)
  omits := Meaning.Fix.Weighted.omits_bind_reweigh paired sources.omits bodies.omits
  keeping := Meaning.Fix.Weighted.keeping_bind paired named
    ((Meaning.Fix.Weighted.omits_bind_reweigh paired sources.omits bodies.omits).trans named)
    sources.keeping bodies.keeping
  skeleton := .bind sources.skeleton bodies.skeleton
  skeletonOmits :=
    Meaning.Fix.Skeleton.skeleton_omits_bind paired sources.skeletonOmits bodies.skeletonOmits
  skeletonKeeping := Meaning.Fix.Skeleton.keeping_bind_projection paired
    ((Meaning.Fix.Skeleton.skeleton_omits_bind paired sources.skeletonOmits
      bodies.skeletonOmits).trans named)
    ((Meaning.Fix.Weighted.omits_bind_reweigh paired sources.omits bodies.omits).trans named)
    sources.skeletonKeeping bodies.skeletonKeeping
  skeletonReadable := .bind
    ((Meaning.Fix.Skeleton.skeleton_omits_bind paired sources.skeletonOmits
      bodies.skeletonOmits).trans named)
    sources.skeletonReadable bodies.skeletonReadable

/-- A case split that names `again`, on a scrutinee that never does: the
sampler splits on the same scrutinee. -/
@[algorithm, trust_claim] noncomputable def cases {grade : Grade} {left right ty : Ty}
    {scrutinee : Phrase current (.val (.sum left right))}
    {first : Phrase (left :: current) (.code grade ty)}
    {second : Phrase (right :: current) (.code grade ty)}
    {erased : Phrase paired.scope.erased (.val (.sum left right))}
    (strengthened : Strengthens paired scrutinee erased := by fix_strengthen)
    (safe : Meaning.Safe erased Set.univ := by fix_safe)
    (leftType : FirstOrder left := by first_order) (rightType : FirstOrder right := by first_order)
    (named : paired.scope.omits (.sumCases scrutinee first second) = false := by decide +kernel)
    (firsts : FixWeighted (.plain left paired) (FirstOrderContext.cons leftType environment) first)
    (seconds : FixWeighted (.plain right paired) (FirstOrderContext.cons rightType environment)
      second) :
    FixWeighted paired environment (.sumCases scrutinee first second) where
  sampler := .sumCases ((erased.subst paired.values).rename paired.insert') firsts.sampler
    seconds.sampler
  omits := Meaning.Fix.Weighted.omits_cases_insert paired strengthened.down firsts.omits seconds.omits
  keeping := Meaning.Fix.Weighted.keeping_cases paired scrutinee strengthened.down safe named
    ((Meaning.Fix.Weighted.omits_cases_insert paired strengthened.down firsts.omits
      seconds.omits).trans named)
    firsts.keeping seconds.keeping
  skeleton := .sumCases scrutinee firsts.skeleton seconds.skeleton
  skeletonOmits :=
    Meaning.Fix.Skeleton.skeleton_omits_cases paired firsts.skeletonOmits seconds.skeletonOmits
  skeletonKeeping := Meaning.Fix.Weighted.keeping_cases paired scrutinee strengthened.down safe
    ((Meaning.Fix.Skeleton.skeleton_omits_cases paired firsts.skeletonOmits
      seconds.skeletonOmits).trans named)
    ((Meaning.Fix.Weighted.omits_cases_insert paired strengthened.down firsts.omits
      seconds.omits).trans named)
    firsts.skeletonKeeping seconds.skeletonKeeping
  skeletonReadable := .cases
    ((Meaning.Fix.Skeleton.skeleton_omits_cases paired firsts.skeletonOmits
      seconds.skeletonOmits).trans named)
    strengthened.down safe firsts.skeletonReadable seconds.skeletonReadable

/-- A child that names `again` beneath a derived construct, such as the
`casesCode` a `match` lowers to: the child with its head unfolded answers it. -/
@[algorithm, trust_claim] noncomputable def unfolded {grade : Grade} {ty : Ty}
    {phrase phrase' : Phrase current (.code grade ty)}
    (unfolds : Unfolds paired phrase phrase' := by fix_unfold)
    (inner : FixWeighted paired environment phrase') :
    FixWeighted paired environment phrase :=
  unfolds.down.2 ▸ inner

end FixWeighted

open Lean PrettyPrinter Delaborator SubExpr in
@[delab app.RePPL.Inference.Weighted.Fix.Weighted.FixWeighted.skeleton]
meta def delabSkeleton : Delab :=
  whenPPOption getPPNotation <| whenNotPPOption getPPExplicit do
    let projection ← getExpr
    guard (projection.getAppNumArgs == 11)
    let some rule := projection.appArg!.getAppFn.constName? | failure
    guard ((``FixWeighted).isPrefixOf rule)
    let answer ← withAppArg <| omission (.string "The weighted derivation of this recursive body.")
    `($answer.$(mkIdent `skeleton):ident)

/-! ### The rule -/

variable {α : Type} {source : Probability.Measure.Space α} {context : Ctx}
  {environment : FirstOrderContext context} {state result : Ty}
  {encoding : Encoding source environment}

/-- The rule at the law: where the sampler's body keeps the target's at their
roots and its recursion promotes, `promote (fix init body')` is a weighted
sampler of `fix init body` at every encoding
(`Ch.Meaning.Fix.Weighted.fix_commutes`). -/
@[macro_inline, trust_claim] def fixAt {X : RePPL.Inference.Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (Meaning.Space.Types.environment context)}
    {init : Phrase context (.val state)}
    {body : Phrase (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)}
    {body' : Phrase (state :: .arrow state (.thunk .sfin (.product result weight)) :: context)
      (.code .sfin (.product result weight))}
    (keeping : Keeping .root body body') (initSafe : Meaning.Safe init Set.univ)
    (terminates : Meaning.Safe (Code.promote (.fix init body')) Set.univ) :
    RePPL.Inference.Core.Answer (RePPL.Inference.Core.Law.churchLawSubject context .sfin result)
      (RePPL.Inference.Exact.Law.weightedSamplerAt encode result) (Phrase.fix init body) where
  exhibit := Code.promote (.fix init body')
  holds := by
    obtain ⟨safe, safe', square⟩ := Meaning.Fix.Weighted.fix_commutes keeping initSafe
    refine ⟨_, _, RePPL.Inference.Core.Law.lawDenotation _ safe, fun x => ?_, ⟨terminates, rfl⟩⟩
    have promoted :
        Meaning.Space.Monad.Laws.embed .prob _
            (Meaning.Safe.Meaning.meaning (Code.promote (.fix init body')) terminates (encode x)) =
          Meaning.Safe.Meaning.meaning (.fix init body') safe' (encode x) :=
      Meaning.Safe.Promote.promote_apply _ terminates safe' _
    show Probability.QuasiBorel.SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob _
          (Meaning.Safe.Meaning.meaning (Code.promote (.fix init body')) terminates (encode x)))
        (Probability.QuasiBorel.SFinite.weightedLane (Meaning.Space.Types.space result)) =
      Meaning.Safe.Meaning.meaning (.fix init body) safe (encode x)
    rw [promoted, Meaning.Safe.Meaning.meaning_apply, Meaning.Safe.Meaning.meaning_apply]
    exact (square _).symm

/-- The weighted rule at count one. B is the body's obligation assuming the calls'
(`CallAnswers`), and T is the mass of the skeleton's recursion. The exhibit is
the promoted sampler; its law is properly weighted for the target at every
parameter by `Ch.Meaning.Fix.Weighted.fix_lintegral`, and its probability is
T carried to the sampler by `Ch.Meaning.Fix.Skeleton.skeleton_terminates`. -/
@[trust_claim] noncomputable def fixWeighted {init : Phrase context (.val state)}
    {body : Phrase (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)}
    (stateType : FirstOrder state := by first_order)
    (initSafe : Meaning.Safe init Set.univ := by safe)
    (bodies : CallAnswers state result context →
      FixWeighted (.root : Paired state result context _ _)
        (FirstOrderContext.cons stateType environment) body)
    (terminates : ∀ point : (Meaning.Safe.Region.space (Set.univ : Meaning.Safe.Region context)).Carrier,
      Probability.Measure.Measure.IsProbability
        (((Meaning.Safe.denoteOn
            (.fix init (bodies (@FixWeighted.call state result context)).skeleton) Set.univ).get
          (Meaning.Fix.Skeleton.skeleton_safe
            (bodies (@FixWeighted.call state result context)).skeletonKeeping initSafe)) point).val) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer source environment (Phrase.fix init body)
      encoding :=
  fixAt (bodies (@FixWeighted.call state result context)).keeping initSafe
    (Meaning.Fix.Skeleton.skeleton_terminates
      (bodies (@FixWeighted.call state result context)).skeletonKeeping initSafe terminates)

/-- T at the skeleton is the sampler's termination: the skeleton's recursion
has mass one at every environment exactly when the sampler's promotes. A
caller holding the sampler's promotion supplies T as
`(terminates_iff initSafe bodies).mpr promoted`. -/
@[trust_claim] theorem terminates_iff {init : Phrase context (.val state)}
    {body : Phrase (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)}
    {firstOrder : FirstOrderContext (state :: context)} (initSafe : Meaning.Safe init Set.univ)
    (bodies : FixWeighted (.root : Paired state result context _ _) firstOrder body) :
    (∀ point : (Meaning.Safe.Region.space (Set.univ : Meaning.Safe.Region context)).Carrier,
      Probability.Measure.Measure.IsProbability
        (((Meaning.Safe.denoteOn (.fix init bodies.skeleton) Set.univ).get
          (Meaning.Fix.Skeleton.skeleton_safe bodies.skeletonKeeping initSafe)) point).val) ↔
      Meaning.Safe (Code.promote (.fix init bodies.sampler)) Set.univ :=
  ⟨Meaning.Fix.Skeleton.skeleton_terminates bodies.skeletonKeeping initSafe,
    Meaning.Fix.Skeleton.skeleton_mass_of_promote bodies.skeletonKeeping initSafe⟩

/-- T from a state loop: a readable tail skeleton's step, run as a promoted
state loop safe at every environment, gives the skeleton's recursion mass one there
(`Ch.Meaning.Fix.Tail.stateLoop_lawRefines`). The state-loop certificates
(`Ch.Meaning.Fix.StateLoop.stateLoop_safe_of_running`, `_of_bound`,
`_of_drift`) prove the loop's safety at the step; the answer's
`bodies.skeletonReadable` is the premise `readable`. -/
@[trust_claim] theorem terminates_of_stateLoop {init : Phrase context (.val state)}
    {body : Phrase (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)}
    {firstOrder : FirstOrderContext (state :: context)} (initSafe : Meaning.Safe init Set.univ)
    (bodies : FixWeighted (.root : Paired state result context _ _) firstOrder body)
    (readable : Meaning.Fix.Congr.Readable Meaning.Fix.Congr.Opened.root bodies.skeleton)
    {step : Code (state :: context) .sfin (.sum state result)}
    (stepped : Meaning.Fix.Tail.tailStep (Meaning.Safe.FixScope.root state result context).drop
      (.tail .head) bodies.skeleton = some step)
    (loop : Meaning.Safe (Code.stateLoop init step) Set.univ) :
    ∀ point : (Meaning.Safe.Region.space (Set.univ : Meaning.Safe.Region context)).Carrier,
      Probability.Measure.Measure.IsProbability
        (((Meaning.Safe.denoteOn (.fix init bodies.skeleton) Set.univ).get
          (Meaning.Fix.Skeleton.skeleton_safe bodies.skeletonKeeping initSafe)) point).val := by
  obtain ⟨promoted, _⟩ :=
    Meaning.Fix.Tail.stateLoop_lawRefines init readable stepped Set.univ loop
  intro point
  rw [← Meaning.Safe.meaningOn_eq_get]
  exact Meaning.Safe.promote_probability promoted point

/-- T by drift: a readable tail skeleton whose step's expected potential falls by
the rate at every state, read in ℕ by `Ch.Meaning.Fix.Drift`, terminates
(`Ch.Meaning.Fix.Drift.stateLoop_safe`, then `terminates_of_stateLoop`). -/
@[trust_claim] theorem terminates_of_drift {init : Phrase context (.val state)}
    {body : Phrase (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)}
    {firstOrder : FirstOrderContext (state :: context)} (initSafe : Meaning.Safe init Set.univ)
    (bodies : FixWeighted (.root : Paired state result context _ _) firstOrder body)
    {step : Code (state :: context) .sfin (.sum state result)}
    (stepped : Meaning.Fix.Tail.tailStep (Meaning.Safe.FixScope.root state result context).drop
      (.tail .head) bodies.skeleton = some step)
    (potential : Meaning.Fix.Drift.Potential state) {scale : Nat}
    {bound : (Meaning.Space.Types.environment (state :: context)).Carrier → Nat}
    (expects : Meaning.Fix.Drift.Expects potential step scale bound) (rate : Nat)
    (scalePositive : 0 < scale) (ratePositive : 0 < rate)
    (decrease : ∀ point, bound point + scale * rate ≤ scale * potential.value point.1) :
    ∀ point : (Meaning.Safe.Region.space (Set.univ : Meaning.Safe.Region context)).Carrier,
      Probability.Measure.Measure.IsProbability
        (((Meaning.Safe.denoteOn (.fix init bodies.skeleton) Set.univ).get
          (Meaning.Fix.Skeleton.skeleton_safe bodies.skeletonKeeping initSafe)) point).val :=
  terminates_of_stateLoop initSafe bodies bodies.skeletonReadable stepped
    (Meaning.Fix.Drift.stateLoop_safe init initSafe step potential expects rate scalePositive
      ratePositive decrease)

/-- T for a tail skeleton by a potential, a Ch value over the state in ℕ, that
falls by the rate in expectation at every step: `fixWeighted (terminates := by
drift V ε)`. -/
syntax (name := drift) "drift " term:max ppSpace term:max : tactic

macro_rules
  | `(tactic| drift $potential $rate) => `(tactic| (
      refine RePPL.Inference.Weighted.Fix.Weighted.terminates_of_drift (by safe) _ (step := ?step) ?stepped
        (RePPL.Ch.Meaning.Fix.Drift.Potential.ofVal $potential (by safe)) (scale := ?scale)
        (bound := ?bound) ?expects $rate ?scalePositive (by decide) ?decrease
      case stepped => exact rfl
      case expects => drift_spine; drift_expects
      case scalePositive => decide
      case decrease => drift_decrease))

/-! ### Naming T

A hole asking T is the mass of the skeleton's recursion, which the mass
explanation would describe as a promotion's. It is named as T, in the
sampler's terms, with the lemma that states it there and the certificates
that prove it. -/

/-- Whether `tailStep` reads the skeleton of a T goal as a state loop's step, by
evaluation. -/
meta def tailSkeleton (site : Lean.Expr) : Lean.Elab.Tactic.TacticM Bool := do
  let some fix := site.find? (·.isAppOfArity ``Syntax.Core.Phrase.fix 5) | return false
  let arguments := fix.getAppArgs
  try
    let scope ← Lean.Meta.mkAppM ``Meaning.Safe.FixScope.root
      #[arguments[1]!, arguments[2]!, arguments[0]!]
    let step ← Lean.Meta.mkAppM ``Meaning.Fix.Tail.tailStep
      #[← Lean.Meta.mkAppM ``Meaning.Safe.FixScope.drop #[scope],
        ← Lean.Meta.mkAppM ``Meaning.Safe.FixScope.again #[scope], arguments[4]!]
    let step ← Lean.instantiateMVars step
    if step.hasExprMVar then return false
    match Lean.Kernel.whnf (← Lean.getEnv) (← Lean.getLCtx) step with
    | .ok value => return value.isAppOf ``Option.some
    | .error _ => return false
  catch _ => return false

/-- The explanation of a hole asking `fixWeighted`'s T. -/
meta def terminationExplanation : Core.Explain.HoleExplanation := fun goal _ => do
  let site ← Lean.instantiateMVars (← goal.getType)
  unless (site.find? (·.isConstOf ``Meaning.Fix.Skeleton.skeleton_safe)).isSome do
    return none
  let tail := if ← tailSkeleton site then
      m!"\na tail loop: supply T as `fixWeighted (terminates := by drift V ε)`, a potential \
        `V` over the state in ℕ that the step lowers by `ε` in expectation \
        (`terminates_of_drift`)"
    else m!""
  return some <| m!"T: the sampler's recursion terminates, that is, \
    `promote (fix init sampler)` is safe at every environment, and `derive` never \
    assumes it. The rule asks it at the skeleton, the sampler with its weights \
    dropped, whose mass is the sampler's (`terminates_iff`)\ncertificates: \
    `Ch.Meaning.Fix.Generator.promote_safe` (a generator's subcritical rows), \
    `Ch.Meaning.Fix.StateLoop.stateLoop_safe_of_running`, `stateLoop_safe_of_bound` \
    and `stateLoop_safe_of_drift` (a state loop); a caller holding the sampler's \
    promotion supplies `fixWeighted (terminates := (terminates_iff initSafe bodies).mpr …)`" ++ tail

meta initialize
  Core.Explain.registerHoleExplanation ``Probability.Measure.Measure.IsProbability
    terminationExplanation

end RePPL.Inference.Weighted.Fix.Weighted

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
