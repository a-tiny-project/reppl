import RePPL.Ag.Derive.ADEV

/-! `derive` at a density certificate's goal, and at the positivity a
certificate asks.

A density plan asks `Kernel.RadonNikodymDerivative (⟦i⟧.precomp encode _) R`.
One step at that goal takes the first of these that applies:

* a registered certificate at the source's head, whose reference has the goal's
  form, a program's kernel or a Lean kernel;
* conditioning written as its bind-score-return expansion read as the
  `Code.condition` it expands, where the conditioning rules are keyed;
* the reference made a call, when it is a program's kernel whose program unfolds
  or composes to one;
* a registered rewrite at the source's head whose domain holds every point the
  request encodes, through `derivativeOfRewrite`, which `only` turns off. A
  rewrite stated at another interpretation of the source is reached through
  `Interpretation.unique`, first when that interpretation is fixed and its head
  is not the goal's;
* the source made a call, as the fold makes a call through a call one call.

The last two change the program and keep the kernel, so the density the later
premises read is the certificate's own. A certificate's `Positive` premise is
closed from the request's conditions through `+`, `×` and `÷`. Every rule here
applies only when its conclusion matches the goal by syntax
(`Continuous.applyMatched`).
-/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Elab Tactic Meta

/-- A program made one call, with the equation that says so: a call through a
call composed, or a named alias unfolded. -/
def callForm? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let program ← instantiateMVars program
  if let some (flat, same) ← composeCall? program then
    let equation ← mkEq program flat
    let proof ← match same with
      | some same => pure same
      | none => mkEqRefl program
    return some (flat, ← mkExpectedTypeHint proof equation)
  if let some body ← unfoldAlias? program then
    return some (body, ← mkExpectedTypeHint (← mkEqRefl program) (← mkEq program body))
  return none

/-- Whether two programs are one closed program called at two closed
substitutions that are not definitionally equal. Unifying such a pair fails
only after unfolding the program through both substitutions, which for a
library loop such as the polar Gaussian costs seconds per try. -/
def distinctCalls (left right : Expr) : MetaM Bool := do
  let left := (← instantiateMVars left).consumeMData
  let right := (← instantiateMVars right).consumeMData
  let (``Ch.Phrase.subst, #[_, _, leftPhrase, _, leftSubstitution]) := left.getAppFnArgs
    | return false
  let (``Ch.Phrase.subst, #[_, _, rightPhrase, _, rightSubstitution]) := right.getAppFnArgs
    | return false
  if left.hasMVar || right.hasMVar || leftPhrase != rightPhrase then
    return false
  return !(← isDefEq leftSubstitution rightSubstitution)

/-- Whether a registered certificate can meet a goal without unfolding either
program: both sources are calls, or neither is, and both references are
programs' kernels, or neither is. A mismatch would send unification through the
programs' bodies. So would a certificate whose source fixes its reference at a
call of the goal's reference program at other arguments, such as the chain rule
for `Code.condition` against a proposal other than the prior. -/
def certificateShape (declaration : Name) (program reference : Expr) : MetaM Bool :=
    withoutModifyingState do
  let type ← inferType (← mkConstWithFreshMVarLevels declaration)
  let (_, _, conclusion) ← forallMetaTelescope type
  let (_, arguments) := (← instantiateMVars conclusion).getAppFnArgs
  let some kernel := arguments[4]? | return false
  let some declared := arguments[5]? | return false
  let some source ← Continuous.kernelSource? kernel | return false
  let call := fun (program : Expr) => program.consumeMData.isAppOf ``Ch.Phrase.subst
  let declaredProgram ← Continuous.kernelSource? declared
  let goalProgram ← Continuous.kernelSource? reference
  unless call source == call program && declaredProgram.isSome == goalProgram.isSome do
    return false
  let (some declaredProgram, some goalProgram) := (declaredProgram, goalProgram)
    | return true
  let .ok _ ← Continuous.matchTerms declaration source program | return false
  return !(← distinctCalls declaredProgram goalProgram)

/-- Apply one registered certificate when its conclusion matches the goal by
syntax, leaving its premises as goals. -/
def certificateFill (goal : MVarId) (declaration : Name) : TacticM (Option (List MVarId)) := do
  try
    let .ok goals ← Continuous.applyMatched goal declaration | return none
    return some goals
  catch _ =>
    return none

/-- Move a certificate goal through `transport same interpretation`, which
states it at the interpretation read at an equal program. The goal fixes the
transport's encoding and other side, and `same` fixes the program it moves to. -/
def retypeGoal (goal : MVarId) (transport : Name) (same : Expr) : TacticM (Option MVarId) := do
  try
    let .ok goals ← Continuous.applyMatched goal transport | return none
    let some equation ← goals.findM? (taggedAs · "same") | return none
    unless ← withReducible (isDefEq (.mvar equation) same) do
      return none
    let [rest] ← goals.filterM fun goal => return !(← goal.isAssigned) | return none
    return some rest
  catch _ =>
    return none

/-- A closed program by name, unfolded once: `standard := .vmap …` has no
certificate of its own, so its density is read from its body. Only the bare
constant is unfolded. A call `f.subst σ` keeps its name, and the density rules
would meet `Phrase.subst` at the head of `f`'s body. -/
def unfoldNamedProgram? (program : Expr) : MetaM (Option Expr) := do
  let program := (← instantiateMVars program).consumeMData
  unless program.isConst && (← namedCall program.constName?) do
    return none
  unfoldDefinition? program

/-- The premises of the first certificate at the source's head that fits the
goal's shape and matches it. -/
def certify (goal : MVarId) : TacticM (Option (List MVarId)) := goal.withContext do
  let (``Problib.Measure.Kernel.RadonNikodymDerivative, arguments) :=
      (← instantiateMVars (← goal.getType)).getAppFnArgs | return none
  let (some kernel, some reference) := (arguments[4]?, arguments[5]?) | return none
  let some program ← Continuous.kernelSource? kernel | return none
  let some head ← Continuous.callHead? program | return none
  for entry in Continuous.summariesFor (← getEnv) .certificate head do
    unless ← certificateShape entry.declName program reference do
      continue
    let saved ← saveState
    if let some goals ← certificateFill goal entry.declName then
      return some goals
    saved.restore
  return none

/-- One step at a density certificate's goal. -/
def deriveDerivative (goal : MVarId) (automatic : Bool) : TacticM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let (``Problib.Measure.Kernel.RadonNikodymDerivative, arguments) := target.getAppFnArgs
    | return false
  let some kernel := arguments[4]? | return false
  let some reference := arguments[5]? | return false
  let some program ← Continuous.kernelSource? kernel | return false
  let head ← Continuous.callHead? program
  if automatic then
    if let some goals ← certify goal then
      replaceMainGoal goals
      return true
  -- Conditioning written as its expansion is read as `Code.condition`, where
  -- its rules are keyed.
  if let some condition ← Continuous.conditionView? program then
    let same ← mkExpectedTypeHint (← mkEqRefl program) (← mkEq program condition)
    if let some rest ← retypeGoal goal ``Continuous.derivativeRetyped same then
      replaceMainGoal [rest]
      return true
  -- The reference is made a call only when a certificate at the source's head
  -- then meets the goal. A source that still has to be rewritten, unfolded or
  -- moved keeps the reference as written, so a certificate that names the
  -- reference through the source, as the conditioning rule names the prior,
  -- still matches it.
  let environment ← getEnv
  let certified := head.any fun head =>
    !(Continuous.summariesFor environment .certificate head).isEmpty
  if certified then
    if let some referenceProgram ← Continuous.kernelSource? reference then
      if let some (_, same) ← callForm? referenceProgram then
        let saved ← saveState
        if let some rest ← retypeGoal goal ``Continuous.referenceRetyped same then
          unless automatic do
            replaceMainGoal [rest]
            return true
          if let some goals ← certify rest then
            replaceMainGoal goals
            return true
        saved.restore
  if automatic then
    if let some head ← Continuous.termHead? program then
      for entry in Continuous.summariesFor (← getEnv) .rewrite head do
        if let some goals ← coverEither goal kernel entry.declName
            ``Continuous.derivativeOfRewrite ``Continuous.transportDerivative
            CoverFill.goals? then
          replaceMainGoal goals
          return true
  if let some (_, same) ← callForm? program then
    if let some rest ← retypeGoal goal ``Continuous.derivativeRetyped same then
      replaceMainGoal [rest]
      return true
  if automatic then
    if let some head := head then
      if (Continuous.summariesFor (← getEnv) .certificate head).isEmpty then
        if let some body ← unfoldNamedProgram? program then
          let same ← mkExpectedTypeHint (← mkEqRefl program) (← mkEq program body)
          if let some rest ← retypeGoal goal ``Continuous.derivativeRetyped same then
            replaceMainGoal [rest]
            return true
  return false

/-- Close `lt zero value` from the parameter's conditions: a conjunct of the
request's subtype, or a sum, product or quotient of positive values. Anything
else fails, and the caller undoes what was assigned. -/
partial def closePositiveAt (goal : MVarId) (parameter : Expr) (depth : Nat := 8) :
    MetaM Bool := keepWhen do
  let target ← goal.getType
  if (← whnf (← inferType parameter)).isAppOf ``Subtype then
    for candidate in ← conjuncts (← mkAppM ``Subtype.property #[parameter]) do
      if ← withReducible (isDefEq (← inferType candidate) target) then
        goal.assign candidate
        return true
  if depth == 0 then
    return false
  for rule in [``Problib.Real.Construction.Dedekind.div_positive,
      ``Problib.Real.Construction.Dedekind.mul_positive,
      ``Problib.Real.Construction.Dedekind.add_positive] do
    let closed ← keepWhen do
      let .ok premises ← Continuous.applyMatched goal rule | return false
      premises.allM fun premise => closePositiveAt premise parameter (depth - 1)
    if closed then
      return true
  return false

/-- Close `Positive value`: at every parameter, the value is positive by
`closePositiveAt`. -/
def closePositive (goal : MVarId) : MetaM Bool := keepWhen do
  let goal ← Continuous.setTarget goal (← whnfD (← goal.getType))
  let (parameter, goal) ← goal.intro1
  goal.withContext do
    let goal ← Continuous.setTarget goal (← goal.getType).headBeta
    closePositiveAt goal (.fvar parameter)

/-- The density steps: a certificate's goal, and the positivity it asks. -/
def deriveDensityStep (target : Expr) (automatic : Bool) : TacticM Bool := do
  if target.isAppOf ``Continuous.Positive then
    unless automatic do
      return false
    unless ← closePositive (← getMainGoal) do
      return false
    replaceMainGoal []
    return true
  deriveDerivative (← getMainGoal) automatic

end RePPL.Ag
