module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

import RePPL.Inference.Derive.Laws
public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Derive.Refute.Point
public meta import RePPL.Inference.Derive.Laws
public meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Tactic.Apply
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Apply
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Deciding a supplied component's agreement.

A route leaves a density agreement open when `derive` cannot read it by rules:
at the program's one parameter, the program's law is the component's mean
weight times the reference. In the Unit/Bool law-reduction fragment the equation
is decided point by point: the parameter's type is definitionally `Unit`, the
carrier definitionally `Bool`, and each point's masses reduce by the program's
law equations to closed arithmetic, which the kernel compares. One point that
differs proves the negation, and every point equal proves the agreement. Any
other shape, and a side that reaches no closed arithmetic, decides nothing, and
the agreement stays open. Closedness is read from the arithmetic, not the goal:
a variable that reduction erases is absent from the proof, which is valid
without it.

A failing agreement stays open in a run too: `derive` proves the negation of an
`Answers` goal from it only when that is its goal (`refuteAgreement`). The run
records the negation through the checked evidence boundary, where the attempt
that decided it still stands, and a report says refuted only from that record. -/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Refute

open Lean Elab Tactic Meta
open Probability.Measure Probability.Discrete
open RePPL.Ch RePPL.Ch.Carrier.Base

/-- A proof of a closed decidable proposition, by the kernel's evaluation of its
decision. The proof names no auxiliary declaration, so it outlives an attempt
that is undone. `none` when the proposition is open, or false. -/
def kernelDecision? (proposition : Expr) : MetaM (Option Expr) := do
  let proposition ← instantiateMVars proposition
  if proposition.hasFVar || proposition.hasExprMVar then return none
  let some instance_ ← try
      pure (some (← synthInstance (mkApp (mkConst ``Decidable) proposition)))
    catch _ => pure none
    | return none
  let decision := mkApp2 (mkConst ``Decidable.decide) proposition instance_
  let value ← ofExceptKernelException (Kernel.whnf (← getEnv) {} decision)
  unless value.isConstOf ``Bool.true do
    return none
  return mkApp3 (mkConst ``of_decide_eq_true) proposition instance_
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

/-- Close a closed decidable goal by `kernelDecision?`. -/
elab "massDecide" : tactic => do
  let goal ← getMainGoal
  let some proof ← kernelDecision? (← goal.getType)
    | throwError "massDecide: the goal is not a true closed decision:{indentExpr (← instantiateMVars (← goal.getType))}"
  goal.assignChecked proof
  replaceMainGoal []

/-- A product of weights weighs the product of their extended values. -/
@[trust_claim] theorem finite_nnrealMul (left right : Probability.Real.NNReal) :
    Probability.Real.ENNReal.finite (Probability.Real.NNReal.mul left right) =
      (Probability.Real.ENNReal.finite left).mul (Probability.Real.ENNReal.finite right) :=
  (Probability.Real.ENNReal.finite_mul_finite left right).symm

/-- A product of refined weights weighs the product of their extended values. -/
@[trust_claim] theorem finite_refinedMul (left right : base.Refined .nonneg)
    (holds : base.In .nonneg (base.mul left.val right.val)) :
    Probability.Real.ENNReal.finite (⟨base.mul left.val right.val, holds⟩ : base.Refined .nonneg) =
      (Probability.Real.ENNReal.finite left).mul (Probability.Real.ENNReal.finite right) :=
  finite_nnrealMul left right

/-- A name for a closed program, which the evaluator's equations cannot read
through. -/
def isProgramName (name : Name) : MetaM Bool := do
  let .defnInfo info ← getConstInfo name | return false
  return (← whnfR info.type).isAppOf ``Syntax.Core.Phrase

/-- The most names one expansion follows, nested in one another. -/
def programNameDepth : Nat := 64

/-- Expand each name for a closed program in the goal, the programs they name
too. Each expansion is definitional. -/
elab "unfoldPrograms" : tactic => do
  let goal ← getMainGoal
  let mut type ← instantiateMVars (← goal.getType)
  for _ in [0:programNameDepth] do
    let names ← type.getUsedConstants.filterM fun name => isProgramName name
    if names.isEmpty then
      break
    type ← deltaExpand type names.contains
  replaceMainGoal [← goal.replaceTargetDefEq type]

/-- The laws an equation of masses reduces by, beside the evaluator's equations:
a reweighted measure's mass, a table's mass, a point mass's mean, a weight's
value, and the injectivity of rationals among the extended reals. -/
macro "massLaws" : tactic => `(tactic|
  simp only [Exact.Deterministic.densityEncode,
    Point.withDensity_apply_singleton _ _ (Space.discrete_measurable _),
    Point.toMeasure_apply_singleton _ (Space.discrete_measurable _),
    Point.lintegral_dirac_finite, Density.Laws.lintegral_dirac_weight, Carrier.Threshold.thresholdMeasure, Carrier.Space.nnrealLiteral_finite,
    Density.Laws.nnrealLiteral_finite_unfolded,
    phrase_eval, Syntax.Core.Var.get, Syntax.Core.BinaryOp.eval, finite_nnrealMul, finite_refinedMul,
    ← NNRat.toENNReal_mul, Point.toENNReal_eq_iff])

/-- Reduce an equation of masses to one of closed rationals, and decide it. The
masses come first, since a weight's reading sits under their binders until they
apply. A weight weakened past a binder reads at default transparency, which a
simp rule does not reach. -/
macro "massEquation" : tactic => `(tactic|
  (churchSimp <;> unfoldPrograms <;> massLaws <;>
    (repeat rw [Density.Likelihood.eval_weaken_pure _ rfl]) <;> (try massLaws) <;> massDecide))

/-- What the decision found. -/
inductive AgreementDecision where
  | holds (proof : Expr)
  | fails (negation : Expr) (point : Expr)

/-- Run a tactic on a fresh goal, keeping its proof if it closes. An attempt that
does not close is undone, its environment included. -/
def proofOf? (type : Expr) (tactic : TacticM Unit) : TacticM (Option Expr) := do
  let saved ← Tactic.saveState
  let goal ← mkFreshExprSyntheticOpaqueMVar type
  try
    setGoals [goal.mvarId!]
    withoutRecover tactic
    unless (← getUnsolvedGoals).isEmpty do
      throwError "the decision left a goal"
    let proof ← instantiateMVars goal
    if proof.hasExprMVar then
      throwError "the decision left a metavariable"
    return some proof
  catch error =>
    trace[RePPL.churchSimp] "agreement decision: {error.toMessageData}"
    saved.restore
    return none

/-- Decide a density agreement in the Unit/Bool law-reduction fragment. `none` for
any other parameter type or carrier, an open metavariable, and a side whose
arithmetic keeps a variable or does not reduce. A partial proof procedure: `none`
says nothing about the agreement. -/
def decideAgreement (hole : MVarId) : TacticM (Option AgreementDecision) := hole.withContext do
  let type ← instantiateMVars (← hole.getType)
  if type.hasExprMVar then return none
  let .forallE _ parameterType body _ := type | return none
  unless ← isDefEq parameterType (mkConst ``Unit) do
    return none
  let atParameter := body.instantiate1 (mkConst ``Unit.unit)
  let .const ``Measure.IsDensity _ := (← whnfR atParameter).getAppFn | return none
  let some carrier := (← whnfR atParameter).getAppArgs[0]? | return none
  unless ← isDefEq carrier (mkConst ``Bool) do
    return none
  for point in [``Bool.true, ``Bool.false] do
    let value := mkIdent point
    let negation ← proofOf? (mkNot type) do
      evalTactic (← `(tactic|
        (intro agreement
         have reading := Point.IsDensity.apply_singleton (agreement ()) (point := $value)
           (Space.discrete_measurable _)
         revert reading
         massEquation)))
    if let some negation := negation then
      return some (.fails negation (mkConst point))
  let proof ← proofOf? atParameter do
    evalTactic (← `(tactic|
      (refine Point.isDensity_of_atoms Bool.toNat Point.boolToNat_injective
          (fun _ => Space.discrete_measurable _) fun value => ?_
       cases value <;> massEquation)))
  let some proof := proof | return none
  return some (.holds (.lam `parameter parameterType proof .default))

/-- An `Answers` goal whose route's agreement was decided false and recorded as
checked evidence, with what a proof of the goal's negation reads: the agreement's
negation and the equivalence from the goal to it. -/
structure RefutedAgreement where
  goal : MVarId
  negation : Expr
  link : Trace.Evidence.Refutation.Link

/-- The negation of the goal the agreement was decided under. The route's
equivalence is what makes the agreement necessary, so failing it refutes the
goal. -/
def RefutedAgreement.conclusion (refuted : RefutedAgreement) : MetaM Expr :=
  refuted.goal.withContext (Trace.Evidence.Refutation.transport refuted.negation #[refuted.link])

/-- The registered equivalence `name` at `upper ↔ lower`. Unifying its statement
fills each of its binders, since each appears in one side. `none` when a binder
stays open, or the statement does not unify. -/
def equivalenceAt? (name : Name) (upper lower : Expr) : MetaM (Option Expr) := do
  let equivalence ← mkConstWithFreshMVarLevels name
  let (binders, _, statement) ← forallMetaTelescope (← inferType equivalence)
  unless ← isDefEq statement (mkApp2 (mkConst ``Iff) upper lower) do return none
  let proof ← instantiateMVars (mkAppN equivalence binders)
  return if proof.hasExprMVar then none else some proof

/-- That the request's source denotes, read off a route's equivalence: an
equivalence over a source's law takes the source's interpretation as an argument,
and an interpretation is safety everywhere. `none` when it takes none. -/
def sourceDenotes? (iff request : Expr) : MetaM (Option Expr) := do
  let request ← whnfR request
  unless request.isAppOfArity ``Core.Agreement.Answers 5 do return none
  let source := request.getArg! 3
  let meaning? ← iff.getAppArgs.findM? fun argument => do
    let type ← whnfR (← inferType argument)
    unless type.isAppOf ``Meaning.Safe.FirstOrder.FirstOrderInterpretation do return false
    isDefEq type.appArg! source
  let some meaning := meaning? | return none
  observing? do
    mkAppM ``Core.Law.denotes_of_safe #[source,
      ← mkAppM ``Meaning.Safe.FirstOrder.FirstOrderInterpretation.safe #[meaning]]

/-- Settle the hole that the route with equivalence `equivalence` left at `goal`:
assign it when the agreement holds, and record the checked refutation when it
fails, before anything can undo the attempt. A failure the boundary refuses is
recorded as unresolved, and the hole stays open. -/
def settleAgreement (goal : MVarId) (equivalence : Name) (holes : List MVarId) :
    TacticM (List MVarId × Option RefutedAgreement) := do
  let [hole] := holes | return (holes, none)
  let saved ← getGoals
  let decision ← decideAgreement hole
  setGoals saved
  match decision with
  | some (.holds proof) =>
      hole.assignChecked proof
      return ([], none)
  | some (.fails negation point) =>
      let upper ← goal.withContext do instantiateMVars (← goal.getType)
      let lower ← hole.withContext do instantiateMVars (← hole.getType)
      let some iff ← hole.withContext (equivalenceAt? equivalence upper lower)
        | Trace.recordUnresolved hole { kind := .routeFailure, text :=
            m!"the agreement failed at {point}, and `{equivalence}` does not relate the \
              goal to it" }
          return (holes, none)
      let link : Trace.Evidence.Refutation.Link := { name := equivalence, iff }
      let denotes ← goal.withContext (sourceDenotes? iff upper)
      match ← Trace.recordRefutation { hole, request := goal, negation, link, lemmas := #[], denotes } with
      | .ok () => return (holes, some { goal, negation, link })
      | .error rejection =>
          Trace.recordUnresolved hole { kind := .routeFailure, text :=
            m!"the agreement failed at {point}, and the evidence boundary refused the \
              negation: {repr rejection}" }
          return (holes, none)
  | none => return (holes, none)

/-- `answers% A e`, for an answer type `A`: that the exhibit `e` answers what `A`
requests. A theorem refuting a supplied component states its negation. -/
elab "answers% " answer:term:max exhibit:term:max : term => do
  let type ← whnfR (← Term.elabType answer)
  let .const ``Core.Answer levels := type.getAppFn
    | throwError "answers%: not an answer type:{indentExpr type}"
  let arguments := type.getAppArgs
  let request ← mkAppM ``Core.Request.RequestExh #[arguments[2]!]
  let exhibit ← Term.elabTermEnsuringType exhibit request
  return mkAppN (mkConst ``Core.Agreement.Answers levels) (arguments.push exhibit)

end RePPL.Inference.Derive.Refute

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
