module

public import RePPL.Inference.Derive.Continuous
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Tactic.Simp
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Simp
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.Tactic.Apply
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Apply
import all Lean.Meta.Tactic.Contradiction
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Contradiction
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! `derive` at a density certificate's goal, and at the positivity a
certificate asks.

A density plan asks `Kernel.RadonNikodymDerivative (k.precomp encode _) R`, where
the kernel `k` is a first-order interpretation's or an old interpretation's
`⟦i⟧`. One step at that goal takes the first of these that applies:

* a registered certificate at the source's head, whose reference has the goal's
  form, a program's kernel or a Lean kernel. A `Retained` premise it asks is
  proved at once (`closeRetained`): the registered inversions are applied to
  what the reference returns, which assembles the phrase that reads the bound
  value back (`closeInverts`). When none applies, neither does the
  certificate;
* against the source's own program, the certificate with density one
  (`Registry.Densities.Retained.sameDerivative`);
* conditioning written as its bind-score-return expansion read as the
  `Code.condition` it expands, where the conditioning rules are keyed;
* the reference read one step further, when it is a program's kernel: a call
  made one call, or a named program viewed as the syntax it defines
  (`referenceForm?`), up to `referenceCallSteps` times;
* a registered rewrite at the source's head whose domain holds every point the
  request encodes, through `derivativeOfRewrite` at the source's law reading,
  which `only` turns off;
* the source made a call, as the fold makes a call through a call one call;
* against a program's kernel, the quotient of the two programs' densities
  against one base (`Estimation.Coverage.quotientCertificate`).

The views and the calls change the program and keep the kernel, so the density
the later premises read is the certificate's own. Each uses its law reading
through `derivativeRetyped` or `referenceRetyped`, restoring the goal's state
when a match fails. A certificate's `Positive`
premise is closed from the request's conditions through `+`, `×` and `÷`. Every rule here
applies only when its conclusion matches the goal by syntax
(`Continuous.applyMatched`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Density

open Lean Elab Tactic Meta

/-- A program made one call, with the equation that says so: a call through a
call composed, or a named alias unfolded. -/
def callForm? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let program ← instantiateMVars program
  if let some (flat, same) ← Continuous.composeCall? program then
    let equation ← mkEq program flat
    let proof ← match same with
      | some same => pure same
      | none => mkEqRefl program
    return some (flat, ← mkExpectedTypeHint proof equation)
  if let some body ← Continuous.unfoldAlias? program then
    return some (body, ← mkExpectedTypeHint (← mkEqRefl program) (← mkEq program body))
  return none

/-- Whether two programs are one closed program called at two closed
substitutions that are not definitionally equal. Unifying such a pair fails
only after unfolding the program through both substitutions, which for a
library loop such as the polar Gaussian costs seconds per try. -/
def distinctCalls (left right : Expr) : MetaM Bool := do
  let left := (← instantiateMVars left).consumeMData
  let right := (← instantiateMVars right).consumeMData
  let some (.subst leftSubstitution, leftPhrase) ← Ch.Surface.Program.Layer.PhraseLayer.peel? left | return false
  let some (.subst rightSubstitution, rightPhrase) ← Ch.Surface.Program.Layer.PhraseLayer.peel? right | return false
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
    let some source ← Density.Registry.kernelSource? kernel | return false
    let declaredProgram ← Density.Registry.kernelSource? declared
    let goalProgram ← Density.Registry.kernelSource? reference
    unless Density.Registry.isCall source == Density.Registry.isCall program &&
        declaredProgram.isSome == goalProgram.isSome do
      return false
    let (some declaredProgram, some goalProgram) := (declaredProgram, goalProgram)
      | return true
    let .ok _ ← Match.matchTerms declaration source program | return false
    return !(← distinctCalls declaredProgram goalProgram)

/-- Apply one registered certificate when its conclusion matches the goal by
syntax, leaving its premises as goals. -/
def certificateFill (goal : MVarId) (declaration : Name) : TacticM (Option (List MVarId)) := do
  try
    let .ok goals ← Match.applyMatched goal declaration | return none
    return some goals
  catch _ =>
    return none

/-- Move a certificate goal through `transport same interpretation`, which
states it at the interpretation read at an equal program. The goal fixes the
transport's encoding and other side, and `same` fixes the program it moves to. -/
def retypeGoal (goal : MVarId) (transport : Name) (same : Expr) : TacticM (Option MVarId) := do
  let saved ← saveState
  let attempt : TacticM (Option MVarId) := do
    try
      let .ok goals ← Match.applyMatched goal transport | return none
      let some equation ← goals.findM? (Continuous.taggedAs · "same") | return none
      unless ← withReducible (isDefEq (.mvar equation) same) do return none
      let [rest] ← goals.filterM fun goal => return !(← goal.isAssigned) | return none
      return some rest
    catch _ => return none
  let result ← attempt
  if result.isNone then saved.restore
  return result

/-- A variable's position in its context, counted from the head. -/
partial def varIndex? (position : Expr) : MetaM (Option Nat) := do
  let position ← whnfR (← instantiateMVars position)
  if position.isAppOf ``Ch.Syntax.Core.Var.head then return some 0
  unless position.isAppOf ``Ch.Syntax.Core.Var.tail && position.getAppNumArgs > 0 do return none
  return (← varIndex? position.appArg!).map (· + 1)

/-- A value that reads nothing its scope binds in its first `bound` places,
restated one binder above what lies beneath them: a variable beneath them moves
to its place there, and literals and operations are kept. `none` when the value
reads one of the `bound`, or holds a construct that binds. -/
partial def shiftTerm? (value : Expr) (bound : Nat) : TermElabM (Option Term) := do
  let value ← whnfR (← instantiateMVars value)
  let arguments := value.getAppArgs
  let child (index : Nat) : TermElabM (Option Term) := shiftTerm? arguments[index]! bound
  match value.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Phrase.var =>
      let some index ← varIndex? arguments.back! | return none
      if index < bound then return none
      let mut term ← `(Ch.Syntax.Core.Var.head)
      for _ in [0 : index - bound + 1] do
        term ← `(Ch.Syntax.Core.Var.tail $term)
      return some (← `(Ch.Syntax.Core.Phrase.var $term))
  | some ``Ch.Syntax.Core.Phrase.literal =>
      let form ← Term.exprToSyntax arguments[arguments.size - 2]!
      let literal ← Term.exprToSyntax arguments.back!
      return some (← `(Ch.Syntax.Core.Phrase.literal $form $literal))
  | some ``Ch.Syntax.Core.Phrase.nullary =>
      let op ← Term.exprToSyntax arguments.back!
      return some (← `(Ch.Syntax.Core.Phrase.nullary $op))
  | some ``Ch.Syntax.Core.Phrase.unary =>
      let op ← Term.exprToSyntax arguments[arguments.size - 2]!
      let some operand ← child (arguments.size - 1) | return none
      return some (← `(Ch.Syntax.Core.Phrase.unary $op $operand))
  | some ``Ch.Syntax.Core.Phrase.binary =>
      let op ← Term.exprToSyntax arguments[arguments.size - 3]!
      let some left ← child (arguments.size - 2) | return none
      let some right ← child (arguments.size - 1) | return none
      return some (← `(Ch.Syntax.Core.Phrase.binary $op $left $right))
  | some ``Ch.Syntax.Core.Phrase.pair =>
      let some left ← child (arguments.size - 2) | return none
      let some right ← child (arguments.size - 1) | return none
      return some (← `(Ch.Syntax.Core.Phrase.pair $left $right))
  | some ``Ch.Syntax.Core.Phrase.projectFirst =>
      let some operand ← child (arguments.size - 1) | return none
      return some (← `(Ch.Syntax.Core.Phrase.projectFirst $operand))
  | some ``Ch.Syntax.Core.Phrase.projectSecond =>
      let some operand ← child (arguments.size - 1) | return none
      return some (← `(Ch.Syntax.Core.Phrase.projectSecond $operand))
  | _ => return none

/-- The context a phrase is typed in. -/
def phraseContext? (phrase : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← inferType phrase)
  unless type.isAppOfArity ``Ch.Syntax.Core.Phrase 2 do return none
  return some (← instantiateMVars (type.getArg! 0))

/-- The places `scope` binds above `context`. -/
partial def boundAbove? (scope context : Expr) (count : Nat := 0) : MetaM (Option Nat) := do
  if ← withReducible (isDefEq scope context) then return some count
  let scope ← whnfR scope
  unless scope.isAppOfArity ``List.cons 3 do return none
  boundAbove? scope.appArg! context (count + 1)

/-- Give a purity premise its proof by computation, stated at the premise's
own type: a later match compares proofs by their types at reducible
transparency, where a bare `rfl` at `true = true` is not seen as that purity. -/
def assignPurity (premise : Expr) : MetaM Bool := do
  let type ← instantiateMVars (← inferType premise)
  let truth := mkConst ``Bool.true
  unless ← isDefEq type (← mkEq truth truth) do return false
  isDefEq premise (← mkExpectedTypeHint (← mkEqRefl truth) type)

/-- The tactic that closes an equation between two evaluated phrases. -/
def evaluated (goal : MVarId) (introduced : Nat) : TacticM Bool := do
  try
    let (_, body) ← goal.introNP introduced
    let left ← Tactic.run body <| Tactic.withoutRecover do
      evalTactic (← `(tactic| first | rfl | (simp only [phrase_eval, Ch.Syntax.Core.Var.get] <;> rfl)))
    return left.isEmpty
  catch _ => return false

/-- Close `Outer constant _ outer ?shifted ?pure`: restate the constant above
the parameters and check the two read alike. -/
def closeOuter (goal : MVarId) : TacticM Bool := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  let arguments := type.getAppArgs
  unless arguments.size ≥ 5 do return false
  let constant := arguments[arguments.size - 5]!
  let shifted := arguments[arguments.size - 2]!
  let shiftedPure := arguments.back!
  let some scope ← phraseContext? constant | return false
  let some above ← phraseContext? shifted | return false
  let above ← whnfR above
  unless above.isAppOfArity ``List.cons 3 do return false
  let some bound ← boundAbove? scope above.appArg! | return false
  let some term ← shiftTerm? constant bound | return false
  let value? ← try
      some <$> Term.withoutErrToSorry
        (Tactic.elabTermEnsuringType term (← inferType shifted))
    catch _ => pure none
  let some value := value? | return false
  unless ← isDefEq shifted value do return false
  unless ← assignPurity shiftedPure do return false
  let unfolded ← goal.replaceTargetDefEq
    (← unfoldDefinition (← instantiateMVars (← goal.getType)))
  evaluated unfolded 2

/-- Whether a goal's statement has the given head. -/
def goalAt (goal : MVarId) (head : Name) : MetaM Bool := do
  return (← instantiateMVars (← goal.getType)).isAppOf head

/-- Prove `Inverts value _ expected outer current _ ?recover ?pure` and assign
the recovery phrase: apply the first rule at the value's head whose premises
close. A rule's constants are restated above the parameters (`closeOuter`),
its purity proofs are computed, and the inversion it asks of an operand is
proved the same way. -/
partial def closeInverts (goal : MVarId) : TacticM Bool := goal.withContext do
  let arguments := (← instantiateMVars (← goal.getType)).getAppArgs
  unless arguments.size ≥ 8 do return false
  let written := (← instantiateMVars arguments[arguments.size - 8]!).consumeMData
  let mut heads := #[]
  for value in [written, ← whnfR written] do
    if let some head := value.getAppFn.constName? then
      unless heads.contains head do heads := heads.push head
  for head in heads do
    for entry in ← Density.Registry.consultFor .inversion head do
      let saved ← saveState
      let applied ← try
          let premises ← withReducible
            (goal.apply (← mkConstWithFreshMVarLevels entry.declName) { newGoals := .all })
          closePremises premises
        catch _ => pure false
      if applied then return true
      saved.restore
  return false
where
  closePremises (premises : List MVarId) : TacticM Bool := do
    for premise in premises do
      if ← premise.isAssigned then continue
      if ← goalAt premise ``Ch.Meaning.Inversion.Outer then
        unless ← closeOuter premise do return false
    for premise in premises do
      if ← premise.isAssigned then continue
      let type ← instantiateMVars (← premise.getType)
      if type.hasExprMVar then continue
      let type ← whnfR type
      if type.isAppOfArity ``Eq 3 && type.appArg!.isConstOf ``Bool.true then
        unless ← assignPurity (.mvar premise) do return false
    for premise in premises do
      if ← premise.isAssigned then continue
      if ← goalAt premise ``Ch.Meaning.Inversion.Inverts then
        unless ← closeInverts premise do return false
    for premise in premises do
      if ← premise.isAssigned then continue
      let type ← whnfR (← instantiateMVars (← premise.getType))
      if type.isForall then
        unless ← evaluated premise 1 do return false
      else if type.isAppOfArity ``Eq 3 then
        if type.appArg!.isConstOf ``Bool.true then
          unless ← assignPurity (.mvar premise) do return false
        else
          try premise.refl catch _ => return false
      else return false
    return true

/-- The program an interpretation reads. -/
def interpretedProgram? (interpretation : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← inferType interpretation)
  unless type.isAppOfArity ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation 6 do return none
  return some (← instantiateMVars (type.getArg! 5))

/-- Whether a goal asks `Retains`. -/
def retainsGoal (goal : MVarId) : MetaM Bool := do
  return (← instantiateMVars (← goal.getType)).isAppOf
    `RePPL.Inference.Density.Densities.Retained.Retains

/-- Prove `Retains` by the program's shape: through each bind to the return,
whose value `closeInverts` inverts. The interpretations and measurability the
bind rule asks stay goals. -/
partial def closeRetains (goal : MVarId) : TacticM (Option (List MVarId)) := goal.withContext do
  let arguments := (← instantiateMVars (← goal.getType)).getAppArgs
  let some interpretation := arguments[arguments.size - 5]? | return none
  let some program ← interpretedProgram? interpretation | return none
  if program.isAppOf ``Ch.Syntax.Core.Code.condition then
    let .ok goals ← Match.applyMatched goal
      `RePPL.Inference.Density.Densities.Retained.Retains.condition | return none
    let some retained ← goals.findM? (retainsGoal ·) | return none
    let some below ← closeRetains retained | return none
    return some (goals.filter (· != retained) ++ below)
  let program ← whnfR program
  if program.isAppOf ``Ch.Syntax.Core.Phrase.lift then
    let .ok goals ← Match.applyMatched goal
      `RePPL.Inference.Density.Densities.Retained.Retains.lift | return none
    let some retained ← goals.findM? (retainsGoal ·) | return none
    let some below ← closeRetains retained | return none
    return some (goals.filter (· != retained) ++ below)
  if program.isAppOf ``Ch.Syntax.Core.Phrase.promote then
    let .ok goals ← Match.applyMatched goal
      `RePPL.Inference.Density.Densities.Retained.Retains.promote | return none
    let some retained ← goals.findM? (retainsGoal ·) | return none
    let some below ← closeRetains retained | return none
    return some (goals.filter (· != retained) ++ below)
  if program.isAppOf ``Ch.Syntax.Core.Phrase.sumCases then
    let .ok goals ← Match.applyMatched goal
      `RePPL.Inference.Density.Densities.Retained.Retains.sumCases | return none
    let retainedGoals ← goals.filterM (retainsGoal ·)
    let mut below := []
    for retained in retainedGoals do
      let some branch ← closeRetains retained | return none
      below := below ++ branch
    return some (goals.filter (fun g => !retainedGoals.contains g) ++ below)
  if program.isAppOf ``Ch.Syntax.Core.Phrase.score then
    let .ok goals ← Match.applyMatched goal
      `RePPL.Inference.Density.Densities.Retained.Retains.score | return none
    let some inverse ← goals.findM?
      (goalAt · ``Ch.Meaning.Inversion.Inverts) | return some goals
    let saved ← saveState
    if ← closeInverts inverse then
      return some (goals.filter (· != inverse))
    saved.restore
    let .ok _ ← Match.applyMatched inverse `RePPL.Ch.Meaning.Inversion.Inverts.unit | return none
    return some (goals.filter (· != inverse))
  if program.isAppOf ``Ch.Syntax.Core.Phrase.bind then
    let .ok goals ← Match.applyMatched goal
      `RePPL.Inference.Density.Densities.Retained.Retains.bind | return none
    let some retained ← goals.findM? (retainsGoal ·) | return none
    let some below ← closeRetains retained | return none
    return some (goals.filter (· != retained) ++ below)
  unless program.isAppOf ``Ch.Syntax.Core.Phrase.ret do return none
  let .ok goals ← Match.applyMatched goal
    `RePPL.Inference.Density.Densities.Retained.Retains.ret | return none
  let some inverse ← goals.findM?
    (goalAt · ``Ch.Meaning.Inversion.Inverts) | return none
  unless ← closeInverts inverse do return none
  let mut rest := []
  for premise in goals do
    if ← premise.isAssigned then continue
    let type ← whnfR (← instantiateMVars (← premise.getType))
    if type.isAppOfArity ``Eq 3 && type.appArg!.isConstOf ``Bool.true then
      unless ← assignPurity (.mvar premise) do return none
    else rest := rest ++ [premise]
  return some rest

/-- Close a certificate's `Retained` premise: prove the reference's body
retains its bound value, which assigns the phrase that reads the value back out
of what the body returns. Fails when no rule inverts the returned value at the
bound variable. -/
def closeRetained (goal : MVarId) : TacticM (Option (List MVarId)) := goal.withContext do
  let .ok goals ← Match.applyMatched goal
    `RePPL.Inference.Density.Densities.Retained.Retains.retained | return none
  let some retains ← goals.findM? (retainsGoal ·) | return none
  let some below ← closeRetains retains | return none
  return some (goals.filter (· != retains) ++ below)

/-- Settle the `Retained` premises of a matched certificate by `closeRetained`.
`none` when one is not proved, so the certificate does not apply. -/
def openRegions (regions context : Expr) : MetaM Unit := do
  unless (← instantiateMVars regions).isMVar do return
  unless ← isDefEq regions (← mkAppM `RePPL.Inference.Density.Support.Regions.unknown #[context]) do
    throwError "derive: the open regions do not take the unknown regions of their context"

def derivePositive (goal : MVarId) (accepted : Expr) : TacticM Unit := do
  let #[context, _, _, _, regions] := accepted.getAppArgs
    | throwError "derive: the positivity goal does not apply `positiveOn` to all its arguments"
  openRegions regions context
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then
    throwError "derive: the density or its region is open"
  let saved ← saveState
  try
    let (_, closed) ← goal.revert (clearAuxDeclsInsteadOfRevert := true)
      (← goal.getDecl).lctx.getFVarIds
    closed.assign (← RePPL.Meta.Kernel.kernelEquation (← closed.getType))
  catch error =>
    saved.restore
    Core.Tactic.LoadFault.rethrowLoadFault error
    throwError "derive: `positiveOn` does not accept the density over the region"

def deriveReferenceEq (goal : MVarId) (left right : Expr) : TacticM Bool := do
  deriveReferenceEqLoop 16 goal left right
where
  deriveReferenceEqLoop : Nat → MVarId → Expr → Expr → TacticM Bool
  | 0, _, _, _ => return false
  | fuel + 1, goal, left, right => goal.withContext do
    let left ← instantiateMVars left
    let right ← instantiateMVars right
    let saved ← saveState
    if ← withTransparency .default (isDefEq left right) then
      try
        goal.assignChecked (← mkEqRefl left)
        return true
      catch error =>
        Core.Tactic.LoadFault.rethrowLoadFault error
        saved.restore
    let env ← getEnv
    for eqName in [`RePPL.Inference.Density.Densities.Pushforward.positiveLebesgue_eq_stock] do
      unless env.contains eqName do continue
      for flip in [false, true] do
        let savedTry ← saveState
        try
          let targetGoal ←
            if flip then
              let [symmGoal] ← withTransparency .default (goal.apply (← mkConstWithFreshMVarLevels ``Eq.symm))
                | savedTry.restore; continue
              pure symmGoal
            else
              pure goal
          let [] ← withTransparency .default (targetGoal.apply (← mkConstWithFreshMVarLevels eqName))
            | savedTry.restore; continue
          return true
        catch error =>
          Core.Tactic.LoadFault.rethrowLoadFault error
          savedTry.restore
    let leftR ← whnfR left
    let rightR ← whnfR right
    if leftR.isApp && rightR.isApp then
      let leftFn := leftR.appFn!
      let rightFn := rightR.appFn!
      let leftArg := leftR.appArg!
      let rightArg := rightR.appArg!
      let savedCongr ← saveState
      try
        if ← withTransparency .default (isDefEq leftFn rightFn) then
          if ← withTransparency .default (isDefEq (← inferType leftArg) (← inferType rightArg)) then
            let argEq ← mkEq leftArg rightArg
            let argMVar ← mkFreshExprSyntheticOpaqueMVar argEq
            if ← deriveReferenceEqLoop fuel argMVar.mvarId! leftArg rightArg then
              let proof ← mkCongrArg leftFn argMVar
              if ← withTransparency .default (isDefEq (← inferType proof) (← goal.getType)) then
                goal.assignChecked proof
                return true
        savedCongr.restore
      catch error =>
        Core.Tactic.LoadFault.rethrowLoadFault error
        savedCongr.restore
    return false

def closeJacobianGoal (jacobianStep : Expr → TacticM Bool) (goal : MVarId) : TacticM Bool := do
  let outerGoals ← getGoals
  try
    let mut queue := [goal]
    let mut steps := 0
    while !queue.isEmpty do
      if steps ≥ 64 then return false
      steps := steps + 1
      let current :: rest := queue | break
      if ← current.isAssigned then
        queue := rest
        continue
      let type ← instantiateMVars (← current.getType)
      if type.isAppOf `RePPL.Inference.Density.Densities.Jacobian.JacobianAnswer ||
          type.isAppOf `RePPL.Inference.Density.Densities.Jacobian.PairJacobianAnswer then
        let saved ← saveState
        setGoals [current]
        let ok ← try
            current.withContext (jacobianStep type)
          catch error =>
            Core.Tactic.LoadFault.rethrowLoadFault error
            pure false
        if ok then
          let produced ← getGoals
          queue := produced ++ rest
          continue
        saved.restore
        return false
      if type.isAppOf ``Ch.Meaning.Measurable.ValueEvidence ||
          type.isAppOf ``Ch.Syntax.FirstOrder ||
          type.isAppOf ``Ch.Syntax.Core.Pure then
        let saved ← saveState
        setGoals [current]
        let ok ← try
            current.withContext (Continuous.deriveContinuousStep type true)
          catch error =>
            Core.Tactic.LoadFault.rethrowLoadFault error
            pure false
        if ok then
          let produced ← getGoals
          queue := produced ++ rest
          continue
        saved.restore
        return false
      return false
    return true
  finally
    setGoals outerGoals

def settlePremises (jacobianStep : Expr → TacticM Bool) (goals : List MVarId) :
    TacticM (Option (List MVarId)) := do
  let mut stage1 := []
  for goal in goals do
    if ← goal.isAssigned then continue
    let rawType ← instantiateMVars (← goal.getType)
    if rawType.isAppOf `RePPL.Inference.Density.Densities.Retained.Retained then
      let some below ← closeRetained goal | return none
      stage1 := stage1 ++ below
    else if rawType.isAppOf ``Ch.Meaning.Inversion.Inverts then
      unless ← closeInverts goal do
        return none
    else if rawType.isAppOf `RePPL.Inference.Density.Densities.Jacobian.JacobianAnswer ||
        rawType.isAppOf `RePPL.Inference.Density.Densities.Jacobian.PairJacobianAnswer then
      unless ← closeJacobianGoal jacobianStep goal do
        return none
    else stage1 := stage1 ++ [goal]
  let mut keep := []
  let mut deferred := []
  for goal in stage1 do
    if ← goal.isAssigned then continue
    let rawType ← instantiateMVars (← goal.getType)
    let type ← whnfR rawType
    if let some (eqType, left, right) := type.eq? then
      if left.isAppOfArity `RePPL.Inference.Density.Support.positiveOn 5 &&
          right.isConstOf ``Bool.true then
        let saved ← saveState
        try
          derivePositive goal left
        catch error =>
          saved.restore
          Core.Tactic.LoadFault.rethrowLoadFault error
          return none
      else
        let left ← instantiateMVars left
        let right ← instantiateMVars right
        let eqType ← whnfR (← instantiateMVars eqType)
        if (eqType.isAppOf `Probability.Measure.Measure ||
            eqType.isAppOf `Probability.Measure.Kernel) &&
            !left.isMVar && !right.isMVar then
          unless ← deriveReferenceEq goal left right do
            return none
        else
          deferred := deferred ++ [goal]
    else if rawType.isAppOf ``Probability.Measure.Measure then
      deferred := deferred ++ [goal]
    else
      keep := keep ++ [goal]
  return some (keep ++ deferred)

/-- The premises of the first certificate at the source's head that fits the
goal's shape and matches it. -/
def certify (goal : MVarId)
    (jacobianStep : Expr → TacticM Bool := fun _ => return false) :
    TacticM (Option (List MVarId)) := goal.withContext do
  let (``Probability.Measure.Kernel.RadonNikodymDerivative, arguments) :=
      (← instantiateMVars (← goal.getType)).getAppFnArgs | return none
  let (some kernel, some reference) := (arguments[4]?, arguments[5]?) | return none
  let some program ← Density.Registry.kernelSource? kernel | return none
  let some head ← Density.Registry.callHead? program | return none
  for entry in ← Density.Registry.consultFor .certificate head do
    unless ← certificateShape entry.declName program reference do
      continue
    let saved ← saveState
    try
      if let some goals ← certificateFill goal entry.declName then
        if let some goals ← settlePremises jacobianStep goals then
          return some goals
    catch error =>
      Core.Tactic.LoadFault.rethrowLoadFault error
    saved.restore
  return none

/-- The steps a reference program is read through before a certificate at the
source's head is given up: a named program unfolds to a call of a library
function, which is itself a call of the family the certificate is stated at,
or to the bind it defines. -/
def referenceCallSteps : Nat := 8

/-- The certificate that divides two programs' densities against one base. It
is keyed by no head, and is taken at a reference that is a program's kernel
once nothing registered at the source applies. -/
def quotientCertificate : Name := `RePPL.Inference.Weighted.Estimators.Coverage.quotientCertificate

/-- Where a program's view stops: at conditioning, at syntax, and at a head
with a registered certificate or rewrite. -/
def viewStop (current : Expr) : MetaM Bool := do
  if current.isAppOf ``Ch.Syntax.Core.Code.condition then return true
  let some head := current.getAppFn.constName? | return true
  if (``Ch.Syntax.Core.Phrase).isPrefixOf head then return true
  return !(← Density.Registry.consultFor .certificate head).isEmpty ||
    !(← Density.Registry.consultFor .rewrite head).isEmpty

/-- A reference program read one step further, with the equation that says
so: a call made one call, or a named program viewed as the syntax it
defines. -/
def referenceForm? (program : Expr) : MetaM (Option Expr) := do
  if let some (_, same) ← callForm? program then return some same
  let view ← Ch.Surface.Program.View.ProgramView.read 32 program viewStop
    (sourceDefinitions := true)
  if view.exhausted || view.expansions.isEmpty then return none
  return some view.equation

/-- The certificate of a program against itself, with density one. It is
keyed by no head, and is taken when the reference's program is the source's
and no certificate registered at its head applies. -/
def sameCertificate : Name := `RePPL.Inference.Density.Densities.Retained.sameDerivative

/-- One step at a density certificate's goal. -/
def deriveDerivative (goal : MVarId) (automatic : Bool)
    (jacobianStep : Expr → TacticM Bool := fun _ => return false) : TacticM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let (``Probability.Measure.Kernel.RadonNikodymDerivative, arguments) := target.getAppFnArgs
    | return false
  let some kernel := arguments[4]? | return false
  let some reference := arguments[5]? | return false
  let some program ← Density.Registry.kernelSource? kernel | return false
  let head ← Density.Registry.callHead? program
  if automatic then
    if let some goals ← certify goal jacobianStep then
      replaceMainGoal goals
      return true
    if let some referenceProgram ← Density.Registry.kernelSource? reference then
      if program.consumeMData == (← instantiateMVars referenceProgram).consumeMData then
        if let some goals ← certificateFill goal sameCertificate then
          replaceMainGoal goals
          return true
  let view ← Ch.Surface.Program.View.ProgramView.condition 32 program (fun current => do
    let some head := current.getAppFn.constName? | return false
    return !(← Density.Registry.consultFor .certificate head).isEmpty) (sourceDefinitions := true)
  if view.exhausted then
    throwError "derive: source view exhausted 32 expansions at {view.source}"
  if view.program.isAppOf ``Ch.Syntax.Core.Code.condition then
    unless view.program == program do
      if let some rest ← retypeGoal goal ``Density.Request.derivativeRetyped view.equation then
        replaceMainGoal [rest]
        return true
  -- The reference is made a call only when a certificate at the source's head
  -- then meets the goal. A source that still has to be rewritten, unfolded or
  -- moved keeps the reference as written, so a certificate that names the
  -- reference through the source, as the conditioning rule names the prior,
  -- still matches it.
  let certified ← match head with
    | some head => pure !(← Density.Registry.consultFor .certificate head).isEmpty
    | none => pure false
  if certified then
    let saved ← saveState
    let mut current := goal
    for _ in [0:referenceCallSteps] do
      let some reference := (← instantiateMVars (← current.getType)).getAppArgs[5]? | break
      let some referenceProgram ← Density.Registry.kernelSource? reference | break
      let some same ← referenceForm? referenceProgram | break
      let some rest ← retypeGoal current ``Density.Request.referenceRetyped same | break
      unless automatic do
        replaceMainGoal [rest]
        return true
      if let some goals ← certify rest jacobianStep then
        replaceMainGoal goals
        return true
      current := rest
    saved.restore
  if automatic then
    if let some head := head then
      for entry in ← Density.Registry.consultFor .rewrite head do
        if let some goals ← Continuous.coverRewriteUsing goal entry.declName ``Density.Request.derivativeOfRewrite Continuous.CoverFill.goals? then
          replaceMainGoal goals
          return true
  if let some (_, same) ← callForm? program then
    if let some rest ← retypeGoal goal ``Density.Request.derivativeRetyped same then
      replaceMainGoal [rest]
      return true
  if automatic then
    let view ← Ch.Surface.Program.View.ProgramView.read 32 program viewStop
      (sourceDefinitions := true)
    if view.exhausted then
      throwError "derive: source view exhausted 32 expansions at {view.source}"
    unless view.expansions.isEmpty do
      if let some rest ← retypeGoal goal ``Density.Request.derivativeRetyped view.equation then
        replaceMainGoal [rest]
        return true
    if (← Density.Registry.kernelSource? reference).isSome then
      if let .ok goals ← Match.applyMatched goal quotientCertificate then
        replaceMainGoal goals
        return true
  return false

/-- Close `lt zero value` from the parameter's conditions: a conjunct of the
request's subtype, or a sum, product or quotient of positive values. Anything
else fails, and the caller undoes what was assigned. -/
partial def closePositiveAt (goal : MVarId) (parameter : Expr) (depth : Nat := 8) : MetaM Bool :=
  Core.Tactic.LoadFault.keepWhen do
    let target ← goal.getType
    if (← whnf (← inferType parameter)).isAppOf ``Subtype then
      for candidate in ← Continuous.conjuncts (← mkAppM ``Subtype.property #[parameter]) do
        if ← withReducible (isDefEq (← inferType candidate) target) then
          goal.assignChecked candidate
          return true
    if depth == 0 then return false
    for rule in [``Probability.Real.Construction.Dedekind.div_positive,
        ``Probability.Real.Construction.Dedekind.mul_positive,
        ``Probability.Real.Construction.Dedekind.add_positive] do
      let closed ← Core.Tactic.LoadFault.keepWhen do
        let .ok premises ← Match.applyMatched goal rule | return false
        premises.allM fun premise => closePositiveAt premise parameter (depth - 1)
      if closed then return true
    return false

/-- Close `Positive value`: at every parameter, the value is positive by
`closePositiveAt`. -/
def closePositive (goal : MVarId) : MetaM Bool := Core.Tactic.LoadFault.keepWhen do
  let goal ← Bracket.setTarget goal (← whnfD (← goal.getType))
  let (parameter, goal) ← goal.intro1
  goal.withContext do
    let goal ← Bracket.setTarget goal (← goal.getType).headBeta
    closePositiveAt goal (.fvar parameter)

/-- The density steps: a certificate's goal, and the positivity it asks. -/
def deriveDensityStep (target : Expr) (automatic : Bool)
    (jacobianStep : Expr → TacticM Bool := fun _ => return false) : TacticM Bool := do
  if target.isAppOf ``Density.Request.Positive then
    unless automatic do return false
    unless ← closePositive (← getMainGoal) do return false
    replaceMainGoal []
    return true
  deriveDerivative (← getMainGoal) automatic jacobianStep

end RePPL.Inference.Derive.Density

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
