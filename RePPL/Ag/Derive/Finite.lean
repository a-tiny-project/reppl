import Lean
import RePPL.Ag.Producer
import RePPL.Ag.Summary
import RePPL.Ag.Finite.Plan
import RePPL.Ag.Exact
import RePPL.Ag.Elimination
import RePPL.Ag.Continuous.Registry
import RePPL.Ag.Continuous.Bracket
import RePPL.Ag.Continuous.Laws
import RePPL.Ag.Continuous.Match
import RePPL.Ag.Continuous.ADEVSummary
import RePPL.Ag.Trace
import RePPL.Ch.Arguments

/-! `derive`'s finite steps: the `Need` producer's structural step for each
phrase constructor, finite table reflection, and the finite request plans. The
request plumbing shared with the continuous steps, `exposeRequestGoals` and
`applyRequestPlan`, is here too. `RePPL/Ag/Derive.lean` describes the whole
tactic. -/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Elab Tactic Meta

/-- The phrase the fold delivers a result for: `ProducerResult` itself, or
either of the two artifacts it reduces to. An argument tuple has none, because
the fold gives an `.args` judgment the `Unit` result. -/
def resultPhrase? (result : Expr) : Option Expr :=
  match result.getAppFnArgs with
  | (``ProducerResult, #[_, _, _, phrase]) => some phrase
  | (``TableRep, #[_, _, _, _, source]) => some source
  | (``ValRun, #[_, _, value]) => some value
  | _ => none

/-- The phrase a goal asks about.

A `Need` goal names its phrase directly. `Need.superposeFinite` instead takes
the fold's own premise record, because that record's shape is a computation on
the index, so the goal it leaves is stated through the fold rather than through
`Need`. `withCut` states that record as `PSum result …`, whose first component
names the same phrase. Reducing to it runs no fold: `PSum` is already in weak
head normal form and neither component is evaluated. -/
def needPhrase? (target : Expr) : MetaM (Option Expr) := do
  match target.getAppFnArgs with
  | (``Need, #[_, _, _, _, phrase]) => return some phrase
  | _ =>
    match (← whnf target).getAppFnArgs with
    | (``PSum, #[result, _]) => return resultPhrase? result
    | _ => return none

/-- The name the fold keys a phrase in weak head normal form by: its head
constructor, or at a scalar operation the operation, read by binder name. The
view `Phrase.nnrealAdd` reduces to `Phrase.binary .nnrealAdd`, so both
spellings key alike. -/
def stepHead? (phrase : Expr) : MetaM (Option Name) := do
  for constructor in [``Ch.Phrase.binary, ``Ch.Phrase.unary] do
    if let some op ← Ch.argumentNamed? constructor `op phrase then
      return (← whnf op).getAppFn.constName?
  return phrase.getAppFn.constName?

/-- The head a producer's own conclusion names, keyed as `stepHead?` keys it.
A producer whose conclusion reduces to no constructor has none, and is then
offered at every head, because nothing rules it out. -/
def producerHead? (producer : Name) : MetaM (Option Name) := do
  let (_, _, conclusion) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels producer))
  let some phrase ← needPhrase? conclusion | return none
  stepHead? (← whnf phrase)

/-- The fold's rule for each head `stepHead?` names, with its arguments: `_`
is read off the goal, `?` is a new goal, and `r` is `rfl`. -/
def stepRules : Array (Name × Name × String) := #[
  (``Ch.Phrase.var, ``Need.var, "___"),
  (``Ch.Phrase.unit, ``Need.unit, "___"),
  (``Ch.Phrase.bool, ``Need.bool, "____"),
  (``Ch.Phrase.atom, ``Need.atom, "____"),
  (``Ch.Phrase.nat, ``Need.nat, "____"),
  (``Ch.Phrase.nnrat, ``Need.nnrat, "____"),
  (``Ch.Phrase.positive, ``Need.positive, "____"),
  (``Ch.Phrase.real, ``Need.real, "____"),
  (``Ch.Phrase.interval, ``Need.interval, "____"),
  (``Ch.Phrase.literal, ``Need.literal, "_____"),
  (``Ch.Phrase.nullary, ``Need.nullary, "____"),
  (``Ch.Phrase.pair, ``Need.pair, "____??"),
  (``Ch.Phrase.projectFirst, ``Need.first, "___?"),
  (``Ch.Phrase.projectSecond, ``Need.second, "___?"),
  (``Ch.Phrase.inl, ``Need.inl, "___?"),
  (``Ch.Phrase.inr, ``Need.inr, "___?"),
  (``Ch.Phrase.ite, ``Need.ite, "_____???"),
  (``Ch.Phrase.tabulate, ``Need.tabulate, "___?"),
  (``Ch.Phrase.tensorIndex, ``Need.tensorIndex, "____??"),
  (``Ch.Phrase.argsNil, ``Need.argsNil, "___"),
  (``Ch.Phrase.argsCons, ``Need.argsCons, "____"),
  (``Ch.Phrase.ret, ``Need.ret, "___?r"),
  (``Ch.Phrase.score, ``Need.score, "___?r"),
  (``Ch.Phrase.lift, ``Need.lift, "___?"),
  (``Ch.Phrase.bind, ``Need.bind, "____??"),
  (``Ch.Phrase.sumCases, ``Need.cases, "_____?r??"),
  (``Ch.Phrase.vmap, ``Need.vmap, "____?r?")]

/-- The step for one head constructor: the `refine` or `exact` a person would
type at a phrase of that shape. `superpose` reads its own `Countable` argument,
because `finiteSuperpose` gives `.bool` a two-row append and every other index
a premise carrying its enumeration. A unary or binary operation keys by the
operation's name, and every operation of an arity takes the same step. A
constructor the finite fold does not support has no step, and the goal naming
it stays open. -/
def stepFor? (head : Name) (arguments : Array Expr) :
    TacticM (Option (TSyntax ``Parser.Tactic.tacticSeq)) := do
  if head == ``Ch.Phrase.superpose then
    let some countable := arguments[3]? | return none
    if (← whnf countable).isAppOf ``Ch.Countable.bool then
      return some (← `(tacticSeq| refine RePPL.Ag.Need.superposeBool _ _ _ ?_))
    return some
      (← `(tacticSeq| refine RePPL.Ag.Need.superposeFinite _ _ _ _ ⟨⟨_, ⟨rfl⟩⟩, ?_⟩))
  -- A scalar operation keys by its name, and the fold has one arm per arity.
  -- An operation or a reduction first tries the decision `unary_decides`,
  -- `decides_op` or `reduce_decides` gives, and otherwise leaves it as a premise.
  match head.getPrefix with
  | ``Ch.UnaryOp => return some (← `(tacticSeq| first
      | refine RePPL.Ag.Need.unary _ _ _ _ ?_
      | refine RePPL.Ag.Need.unary _ _ _ _ ?_ ?_))
  | ``Ch.BinaryOp => return some (← `(tacticSeq| first
      | refine RePPL.Ag.Need.binary _ _ _ _ _ ?_ ?_
      | refine RePPL.Ag.Need.binary _ _ _ _ _ ?_ ?_ ?_))
  | _ => pure ()
  if head == ``Ch.Phrase.reduce then
    return some (← `(tacticSeq| first
      | refine RePPL.Ag.Need.reduce _ _ _ _ _ ?_
      | refine RePPL.Ag.Need.reduce _ _ _ _ _ ?_ ?_))
  let some (_, rule, pattern) := stepRules.find? (·.1 == head) | return none
  let arguments ← pattern.toList.toArray.mapM fun
    | '?' => `(?_)
    | 'r' => `(rfl)
    | _ => `(_)
  let step := Syntax.mkApp (mkIdent rule) arguments
  if pattern.contains '?' then
    return some (← `(tacticSeq| refine $step))
  return some (← `(tacticSeq| exact $step))

/-- The text of a string expression built from literals by appending and
`toString`, as a refusal assembles it, or none past the fuel. -/
partial def stringValue? (expression : Expr) (fuel : Nat := 4096) : MetaM (Option String) := do
  if fuel == 0 then
    return none
  let expression ← whnfCore (← instantiateMVars expression)
  if let .lit (.strVal value) := expression then
    return some value
  match expression.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, left, right]) | (``String.append, #[left, right]) =>
      let some left ← stringValue? left (fuel - 1) | return none
      let some right ← stringValue? right (fuel - 1) | return none
      return some (left ++ right)
  | (``ToString.toString, #[type, _, value]) =>
      if (← whnf type).isConstOf ``String then
        stringValue? value (fuel - 1)
      else
        return none
  | _ =>
      let some unfolded ← withTransparency .all (unfoldDefinition? expression) | return none
      stringValue? unfolded (fuel - 1)

/-- Compile a closed reflector's success test, while an open source retains
Meta reduction for symbolic certificates. A refusal's text also comes from
Meta reduction. The source-indexed evidence always remains in the expression
checked by Lean's kernel. Finite enumeration can still produce exponentially
many rows. -/
def deriveReflectedTable (reflector : Name) (source : Expr) : TacticM Unit := do
  let source ← instantiateMVars source
  let computation ← mkAppM reflector #[source]
  let useMeta ← if source.hasFVar || source.hasMVar || source.hasLooseBVars then
    pure true
  else do
    let successTest ← mkAppM ``Except.toBool #[computation]
    let success ← try
      withoutModifyingEnv do
        if successTest.getUsedConstants.all (← getEnv).isImportedConst then
          modifyEnv fun env => env.importEnv?.getD env
        let name := mkPrivateName (← getEnv) (← mkFreshUserName `_finiteTable)
        let value ← instantiateMVars successTest
        if value.hasMVar then
          throwError "the success test contains metavariables{indentExpr value}"
        let declaration := Declaration.defnDecl {
          name, levelParams := (collectLevelParams {} value).params.toList,
          type := ← inferType value, value, hints := .opaque, safety := .safe
        }
        modifyEnv (markMeta · name)
        withOptions (Elab.async.set · false) do
        withOptions (Compiler.compiler.postponeCompile.set · false) do
        withOptions (Compiler.compiler.relaxedMetaCheck.set · true) do
          addAndCompile declaration
          reduceBoolNative name
    catch error =>
      throwError "derive: cannot evaluate finite reflection: {error.toMessageData}; specialize the source or supply a finite table summary"
    pure (!success)
  if useMeta then
    let reflected ← withTransparency .all (whnf computation)
    match reflected.getAppFnArgs with
    | (``Except.ok, #[_, _, _]) => pure ()
    | (``Except.error, #[_, _, message]) =>
        let message ← match ← stringValue? message with
          | some text => pure (toExpr text)
          | none => withTransparency .all (whnf message)
        throwError "derive: {message}; supply a source-indexed finite table summary"
    | _ =>
        throwError "derive: cannot read finite reflection by Meta reduction; specialize the source or supply a finite table summary"
  let checked ← mkAppM ``Refinement.checked #[computation]
  let certificate := mkApp (← mkAppM ``Refinement.reconstruct #[checked])
    (← mkEqRefl (toExpr true))
  let goal ← getMainGoal
  unless ← isDefEq (← inferType certificate) (← goal.getType) do
    throwError "derive: reflected table does not match the requested source"
  goal.assign certificate
  replaceMainGoal []

/-- Reflect a closed source's rational finite table. -/
def deriveFiniteTable (source : Expr) : TacticM Unit :=
  deriveReflectedTable ``reflectFinite source

/-- Reflect a closed source's exact table, whose weights are real terms. -/
def deriveExactTable (source : Expr) : TacticM Unit :=
  deriveReflectedTable ``reflectExact source

/-- The premise heads a request goal is displayed at. -/
def exposedHeads : Array Name := #[
  ``FiniteTable, ``ExactTable, ``Ch.Data, ``FiniteEquality, ``Ne, ``LT.lt, ``Need,
  ``Ch.Semantics.Interpretation, ``Ch.HigherOrder.Interpretable,
  ``Ch.HigherOrder.FirstOrderInterpretation, ``Ch.Semantics.ValueEvidence,
  ``Ch.Semantics.ValueMeasurable, ``Continuous.Deliverable, ``Continuous.DeliverableAt,
  ``Continuous.ChurchBound,
  ``Continuous.ChurchExpectation, ``Continuous.IntegrandBound, ``Realizer,
  ``Problib.Measure.Kernel.RadonNikodymDerivative, ``Continuous.ADEV.Built,
  ``Continuous.ADEV.MissingRule, ``Continuous.ADEV.AlongRelated,
  ``Ch.Semantics.Meaning.LoopReady, ``Ch.Semantics.AlmostSureRecur]

/-- Display the premise itself rather than the projection of its plan.
Keep named source certificates and nonzero and positivity obligations intact
for the reader, and decidable as written. A plan asks only that an
interpretation exists; that premise is shown as the interpretation it asks
for, so the steps and holes read as they would for the interpretation itself.
A variable read through a call's substitution is restated at the value
`Continuous.substitutedImage?` reads from syntax, and exposed from there. -/
def exposeRequestGoals (goals : List MVarId) : TacticM (List MVarId) :=
  goals.mapM fun goal => goal.withContext do
    let expose (target : Expr) (atVariables : Bool := true) :=
      whnfHeadPred target fun expression =>
        return !(exposedHeads.any expression.isAppOf || expression.isAppOf ``Nonempty ||
          (Continuous.adevSite? expression).isSome ||
          (atVariables && (Continuous.substitutedVarSite? expression).isSome) ||
          (← Continuous.loopSite? expression).isSome ||
          (← Continuous.renamedSite? expression).isSome)
    let mut exposed ← expose (← instantiateMVars (← goal.getType))
    let mut goal := goal
    -- One restatement per substituted variable the exposure reaches. A
    -- substitution the reading cannot follow is reduced, as before.
    for _ in [0:Continuous.substitutionImageSteps] do
      let some phrase := Continuous.substitutedVarSite? exposed | break
      let some image ← Continuous.substitutedImage? phrase | break
      let motive ← kabstract exposed phrase
      unless motive.hasLooseBVars do
        break
      let restated := motive.instantiate1 image
      goal ← Continuous.setTarget goal restated
      exposed ← expose restated
    if (Continuous.substitutedVarSite? exposed).isSome then
      exposed ← expose exposed (atVariables := false)
    goal ← Continuous.setTarget goal exposed (checked := true)
    if let (``Nonempty, #[inner]) := exposed.getAppFnArgs then
      if (← Continuous.semanticHead? inner).any fun head => head.side == .kernel && !head.kernel then
        let [witness] ← goal.apply (← mkConstWithFreshMVarLevels ``Nonempty.intro)
          | return goal
        return witness
    return goal

/-- Apply checked library reconstruction and expose its premise as a Lean goal.
The plan's conclusion is matched against the goal by syntax, and a miss names
`rule`, the plan's head unless the caller names it. -/
def applyRequestPlan (plan : Expr) (rule : Name := plan.getAppFn.constName) :
    TacticM Unit := do
  let reconstruct ← mkAppM ``Refinement.reconstruct #[plan]
  match ← Continuous.applyMatchedTerm (← getMainGoal) rule reconstruct with
  | .error miss => throwError miss.line
  | .ok goals => replaceMainGoal (← exposeRequestGoals goals)

/-- Recognize a finite table by its head. An unfolded `FiniteTable` is the
same subtype as an unfolded `ExactTable`, so `exactTableSource?` reads it. -/
def finiteTableSource? (target : Expr) : MetaM (Option Expr) := do
  if let (``FiniteTable, #[_, _, source]) := target.getAppFnArgs then
    return some source
  return none

/-- Recognize an exact table, also after a plan projection unfolds its alias,
which is how an unfolded finite table arrives too. The complete type must still
match, including environment and table relation. -/
def exactTableSource? (target : Expr) : MetaM (Option Expr) := do
  if let (``ExactTable, #[_, _, source]) := target.getAppFnArgs then
    return some source
  if let (``Subtype, #[_, predicate]) := target.getAppFnArgs then
    if let .lam _ _ body _ := predicate then
      if let (``Ch.Finite.Out, #[_, _, _, source, _, _]) := body.getAppFnArgs then
        if !source.hasLooseBVars && (← isDefEq target (← mkAppM ``ExactTable #[source])) then
          return some source
  return none

/-- A closed source's interpretation by `ofBuildable`, where `rfl` decides that
the source is buildable. -/
def buildableInterpretation? (source resultType : Expr) : MetaM (Option Expr) := do
  let proof ← mkEqRefl (mkConst ``Bool.true)
  unless ← isDefEq (← inferType proof) (← mkAppM ``Ch.Semantics.Buildable #[source]) do
    return none
  some <$> mkAppM ``Ch.Semantics.Interpretation.ofBuildable
    #[mkConst ``Ch.Semantics.FirstOrderContext.nil, resultType, source, proof]

/-- A source's buildability: `rfl` where it decides, otherwise a goal named
`buildable`. -/
def buildableEvidence (source : Expr) : MetaM Expr := do
  let type ← mkAppM ``Ch.Semantics.Buildable #[source]
  let proof ← mkEqRefl (mkConst ``Bool.true)
  if ← isDefEq (← inferType proof) type then
    return proof
  mkFreshExprSyntheticOpaqueMVar type `buildable

/-- A closed source's interpretation evidence, in this order: `ofBuildable`
where `rfl` decides it, a hypothesis in context, and for a closed
`normalize model` with a buildable `model`, the model's interpretation
normalized by `ExactTable.normalizeReady`. The model's exact table and the
positivity of its total are then goals. Otherwise the evidence is a goal named `interpretation`.
Applying the plan places every such goal after the plan's premises. -/
def interpretationEvidence (source resultType : Expr) : TacticM Expr := do
  let type ← mkAppM ``Nonempty #[← mkAppM ``Ch.Semantics.Interpretation
    #[mkConst ``Ch.Semantics.FirstOrderContext.nil, resultType, source]]
  if let some interpretation ← buildableInterpretation? source resultType then
    return ← mkAppM ``Nonempty.intro #[interpretation]
  if let some hypothesis ← (← getMainGoal).withContext (findLocalDeclWithType? type) then
    return .fvar hypothesis
  if let (``Ch.Phrase.normalize, #[_, _, model]) := (← whnfD source).getAppFnArgs then
    if let some interpretation ← buildableInterpretation? model resultType then
      let table ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``ExactTable #[model]) `table
      let closer ← mkAppM ``ExactTable.normalizeReady #[interpretation, table]
      let positive ← mkFreshExprSyntheticOpaqueMVar
        (← whnfR (← inferType closer)).bindingDomain! `positive
      let normalized ← mkAppM ``Ch.Semantics.Interpretation.normalize
        #[interpretation, mkApp closer positive]
      return ← mkAppM ``Nonempty.intro #[normalized]
  mkFreshExprSyntheticOpaqueMVar type `interpretation

/-- A closed source's law-side evidence: a hypothesis in context, or else a
goal `Interpretable source` named `interpretation`, which `derive` meets with
the law-side fold. A `normalize` leaves its normalizability there, and a
plan whose premise is law-side passes this where it passed
`interpretationEvidence`. -/
def lawEvidence (source : Expr) : TacticM Expr := do
  (← getMainGoal).withContext do
    let type ← mkAppM ``Ch.HigherOrder.Interpretable #[source]
    if let some hypothesis ← findLocalDeclWithType? type then
      return .fvar hypothesis
    mkFreshExprSyntheticOpaqueMVar type `interpretation

/-- A computation's refusal, or the empty string when it succeeds. -/
def refusalOf {α : Type} : Except String α → String
  | .error message => message
  | .ok _ => ""

/-- A computation's refusal as one number, its UTF-8 bytes least significant
first, so that one native reduction reads the whole text. -/
def refusalCode {α : Type} (computation : Except String α) : Nat :=
  (refusalOf computation).toUTF8.toList.foldr (fun byte rest => rest * 256 + byte.toNat) 0

/-- The text `refusalCode` encodes. -/
def decodeRefusal (code : Nat) : String := Id.run do
  let mut bytes : ByteArray := .empty
  let mut rest := code
  for _ in [0:code.log2 / 8 + 1] do
    if rest == 0 then break
    bytes := bytes.push (rest % 256).toUInt8
    rest := rest / 256
  return String.fromUTF8? bytes |>.getD "an undecodable refusal"

/-- The computation a checked premise `(computation).toOption.isSome = true`
asks to succeed. -/
def checkedComputation? (target : Expr) : Option Expr :=
  match target.getAppFnArgs with
  | (``Eq, #[_, left, right]) =>
      if !right.isConstOf ``Bool.true then none else
      match left.getAppFnArgs with
      | (``Option.isSome, #[_, inner]) =>
          match inner.getAppFnArgs with
          | (``Except.toOption, #[_, _, computation]) => some computation
          | _ => none
      | _ => none
  | _ => none

/-- Decide a closed checked premise by kernel reduction. A computation that
refuses fails the step with its own refusal, not the decision procedure's. -/
def deriveCheckedPremise (computation : Expr) : TacticM Unit := do
  let saved ← saveState
  try
    evalTactic (← `(tactic| decide +kernel))
  catch _ =>
    saved.restore
    let code ← try
      withoutModifyingEnv do
        let value ← instantiateMVars (← mkAppM ``refusalCode #[computation])
        if value.getUsedConstants.all (← getEnv).isImportedConst then
          modifyEnv fun env => env.importEnv?.getD env
        let name := mkPrivateName (← getEnv) (← mkFreshUserName `_refusal)
        let declaration := Declaration.defnDecl {
          name, levelParams := (collectLevelParams {} value).params.toList,
          type := mkConst ``Nat, value, hints := .opaque, safety := .safe
        }
        modifyEnv (markMeta · name)
        withOptions (Elab.async.set · false) do
        withOptions (Compiler.compiler.postponeCompile.set · false) do
        withOptions (Compiler.compiler.relaxedMetaCheck.set · true) do
          addAndCompile declaration
          reduceNatNative name
    catch _ => pure 0
    if code == 0 then
      throwError "derive: a checked premise does not decide by kernel reduction"
    throwError "derive: {decodeRefusal code}"

/-- The finite request a closed answer asks: the law subject at the empty
context, its request pulled back along `closedView`, and a finite request
underneath. Any other answer is not a finite request, and the caller leaves it
to the other producers. -/
def closedFiniteRequest? (subject request : Expr) : MetaM (Option Expr) := do
  unless subject.isAppOf ``churchLawSubject && request.isAppOf ``Request.pullback do
    return none
  let some context ← Ch.argumentNamed? ``churchLawSubject `Γ subject | return none
  unless (← whnfR context).isAppOf ``List.nil do
    return none
  let some view ← Ch.argumentNamed? ``Request.pullback `f request | return none
  unless view.isAppOf ``closedView do
    return none
  let some inner ← Ch.argumentNamed? ``Request.pullback `r request | return none
  if inner.isAppOf ``massRequest || inner.isAppOf ``integralRequest ||
      inner.isAppOf ``densityRequest || inner.isAppOf ``samplerRequest then
    return some inner
  return none

/-- Dispatch finite requests without searching unrelated producer rules.
Dependent pairs expose earlier certificates before their later obligations. -/
def deriveRequestStep (target : Expr) (automatic : Bool) : TacticM Bool := do
  if let some computation := checkedComputation? (← instantiateMVars target) then
    if !computation.hasFVar && !computation.hasMVar && automatic then
      deriveCheckedPremise computation
      return true
  let reduced ← whnf target
  if let some source ← finiteTableSource? reduced then
    if !automatic then
      throwError "derive: finite reflection is disabled by only; supply a finite table summary"
    deriveFiniteTable source
    return true
  if let some source ← exactTableSource? reduced then
    if !automatic then
      throwError "derive: finite reflection is disabled by only; supply an exact table summary"
    deriveExactTable source
    return true
  match reduced.getAppFnArgs with
  | (``ExactMass, #[_, _, source, resultType, places]) =>
      applyRequestPlan (← mkAppM ``exactMassPlan #[source, resultType, places])
      return true
  | (``Answer, #[_, subject, request, source]) =>
      if let some request ← closedFiniteRequest? subject request then
        match request.getAppFnArgs with
        | (``massRequest, #[_, resultType]) =>
            let interpreted ← interpretationEvidence source resultType
            applyRequestPlan (← mkAppM ``massPlan #[source, resultType, interpreted])
        | (``integralRequest, #[_, resultType, _, integrand]) =>
            let interpreted ← interpretationEvidence source resultType
            applyRequestPlan (← mkAppM ``integralPlan #[source, integrand, interpreted])
        | (``densityRequest, #[_, resultType, reference]) =>
            let interpreted ← interpretationEvidence source resultType
            applyRequestPlan (← mkAppM ``finiteDensityPlan #[source, reference, resultType, interpreted])
        | (``samplerRequest, #[_, resultType]) =>
            let (``normalizeCode, #[_, _, model]) := source.getAppFnArgs
              | throwError "derive: sampling expects a normalized source; use SamplerAnswer model or supply a realization"
            let buildable ← buildableEvidence model
            applyRequestPlan (← mkAppM ``samplerPlan #[model, resultType, buildable])
        | _ => throwError "derive: no finite construction matches request {request}"
        return true
      return false
  | (``Sample, #[_, _, source, resultType]) =>
      let buildable ← buildableEvidence source
      applyRequestPlan (← mkAppM ``samplePlan #[source, resultType, buildable])
      return true
  | (``FiniteDensityRatio, #[_, _, _, source, referenceSource, resultType]) =>
      let interpreted ← interpretationEvidence source resultType
      applyRequestPlan (← mkAppM ``finiteRatioPlan #[source, referenceSource, resultType, interpreted])
      return true
  | (``PSigma, _) =>
      let constructor ← mkConstWithFreshMVarLevels ``PSigma.mk
      -- Binder order matters: later propositions depend on the earlier evidence.
      let goals ← (← getMainGoal).apply constructor { newGoals := .all }
      replaceMainGoal (← exposeRequestGoals goals)
      return true
  | (``FiniteEquality, #[result, _]) =>
      if !automatic then
        throwError "derive: equality construction is disabled by only; supply a certified equality test"
      let constructor ← match (← whnf result).getAppFn with
        | .const ``Ch.Ty.bool _ => pure ``FiniteEquality.bool
        | .const ``Ch.Ty.real _ => pure ``FiniteEquality.real
        | .const ``Ch.Ty.atom _ => pure ``FiniteEquality.atom
        | _ => throwError "derive: supply a certified equality test for result type {result}"
      let proof ← mkConstWithFreshMVarLevels constructor
      let goals ← (← getMainGoal).apply proof
      replaceMainGoal goals
      return true
  | (``Ch.Data, _) =>
      evalTactic (← `(tactic| constructor))
      return true
  | _ =>
      if automatic && (← isProp target) then
        -- An order premise such as `0 < count` finds its decision procedure as
        -- written; its reduction, `Nat.le 1 count`, does not.
        if target.isAppOf ``LT.lt then
          evalTactic (← `(tactic| decide +kernel))
          return true
        -- `change` rather than `setTarget`: the hint restates only this
        -- proposition, and the trace reads the goal as elaborated.
        let goal ← (← getMainGoal).change reduced
        replaceMainGoal [goal]
        evalTactic (← `(tactic| decide +kernel))
        return true
      return false

end RePPL.Ag
