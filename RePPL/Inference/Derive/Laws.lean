module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Derive.Continuous
public import RePPL.Inference.Derive.Assign
public meta import RePPL.Inference.Derive.Continuous
public meta import RePPL.Inference.Derive.Bracket
public meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! The law tactics: `churchEvidence`, which reflects the values a semantic
law's side conditions name, `churchSimp`, which proves a law with the fragment's
equations, and the step that tries `churchSimp` on a residual equation. -/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Laws

open Lean Elab Tactic Meta
/-- One structural obligation of the continuous fragment, as a tactic. A
semantic law takes the measurability of its values explicitly, and that
argument reaches a rewrite as a side condition, so the set needs a discharger
that reflects values. This is that discharger, and `repeat` runs it down the
premise tuple the reflector leaves. -/
syntax "churchEvidence" : tactic

elab_rules : tactic
  | `(tactic| churchEvidence) => withMainContext do
    -- The set runs under `simp`, which works at `instances` transparency. The
    -- reflector's plan types reduce only at the default one, so raise it here.
    Meta.withTransparency .default do
      let target ← instantiateMVars (← (← getMainGoal).getType)
      unless ← Continuous.deriveContinuousStep target true do
        throwError "derive: the goal asks for no continuous evidence"

/-- A literal's membership in its domain, as a law's side condition states it:
`d.HoldsRat q = true`. A rational read off a refined value holds by that
value's own proof, and a closed rational by the kernel's evaluation. -/
syntax "literalHolds" : tactic

elab_rules : tactic
  | `(tactic| literalHolds) => withMainContext do
    let goal ← getMainGoal
    let type ← instantiateMVars (← goal.getType)
    let some (_, holds, truth) := type.eq? | throwError "literalHolds: not a domain membership"
    unless truth.isConstOf ``Bool.true do
      throwError "literalHolds: not a domain membership"
    let_expr RePPL.Ch.Syntax.Type.Domain.HoldsRat _ value := holds | throwError "literalHolds: not a domain membership"
    let refined? := match value with
      | .proj ``Subtype 0 refined => some refined
      | _ => if value.isAppOfArity ``Subtype.val 3 then some value.appArg! else none
    if let some refined := refined? then
      let proof ← mkAppM ``Subtype.property #[refined]
      if ← isDefEq (← inferType proof) type then
        goal.assignChecked proof
        replaceMainGoal []
        return
    if holds.hasFVar || holds.hasExprMVar then
      throwError "literalHolds: the rational is open"
    let value ← ofExceptKernelException (Kernel.whnf (← getEnv) {} holds)
    unless value.isConstOf ``Bool.true do
      throwError "literalHolds: the rational lies outside the domain"
    goal.assignChecked (← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)) type)
    replaceMainGoal []

/-- Prove a semantic law with the equations of the fragment and the arm
equations of the pure evaluator, which close the returned values. A rule author
writes this once per registered summary. Each bind equation is specialized at its actual intermediate carrier, and
every subprogram with a registered law is cut
at that law, so the law is used wherever its program occurs. -/
syntax (name := churchSimp) "churchSimp" : tactic

elab_rules : tactic
  | `(tactic| churchSimp) => withMainContext do
    let (goal, binds) ← Bracket.exposeLawBinds (← getMainGoal)
    let kept ← Bracket.lawCuts goal
    let (goal, names, evidence, variables) ← Bracket.cutKept goal kept
    replaceMainGoal [goal]
    let facts := (binds ++ names).map mkIdent
    let lemmas ← facts.mapM fun fact => `(Parser.Tactic.simpLemma| $fact:ident)
    evalTactic (← `(tactic|
      simp (disch := first | assumption | literalHolds | repeat' churchEvidence)
        [church_law, phrase_eval, $lemmas,*]))
    -- A residual goal reads as mathematics, without the cut's variables.
    setGoals (← (← getGoals).mapM fun goal =>
      Bracket.clearCut goal (binds ++ names ++ evidence) variables)

/-- The last resort on a residual equation: the semantic equations themselves.
A law goal that no summary matches and no plan fills is often true by
unfolding, and `church_law` is exactly the set that unfolds it. The step
either closes the goal or changes nothing, so an equation the set cannot finish
reaches the failure report instead of a half-rewritten goal. -/
def deriveLawStep (target : Expr) : TacticM Bool := do
  let some (carrier, left, _) := target.eq? | return false
  let continuous := carrier.isAppOf ``Probability.Measure.Measure ||
    carrier.isAppOf ``Probability.Measure.Kernel ||
    (← Density.Registry.interpretationSource? left).isSome
  unless continuous do
    return false
  try
    evalTactic (← `(tactic| (churchSimp; done)))
    return true
  catch _ =>
    return false

end RePPL.Inference.Derive.Laws

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
