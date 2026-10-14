import RePPL.Ag.Derive.Continuous

/-! The law tactics: `churchEvidence`, which reflects the values a semantic
law's side conditions name, `churchSimp`, which proves a law with the fragment's
equations, and the step that tries `churchSimp` on a residual equation. -/

set_option autoImplicit false

namespace RePPL.Ag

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
      unless ← deriveContinuousStep target true do
        throwError "derive: the goal asks for no continuous evidence"

/-- Prove a semantic law with the equations of the fragment. A rule author
writes this once per registered summary. The goal's built kernels are replayed
into the combinators first, and every subprogram with a registered law is cut
at that law, so the law is used wherever its program occurs. -/
syntax (name := churchSimp) "churchSimp" : tactic

elab_rules : tactic
  | `(tactic| churchSimp) => withMainContext do
    let (goal, kept) ← Continuous.reflectGoal (← getMainGoal)
    let (goal, names, evidence, variables) ← Continuous.cutKept goal kept
    replaceMainGoal [goal]
    let facts := names.map mkIdent
    unless facts.isEmpty do
      -- The same carrier equations the goal meets, so each law's left side
      -- reads as the goal does.
      evalTactic (← `(tactic|
        try simp (disch := first | assumption | repeat' churchEvidence) [church_semantics]
          at $facts*))
    let lemmas ← facts.mapM fun fact => `(Parser.Tactic.simpLemma| $fact:ident)
    evalTactic (← `(tactic|
      simp (disch := first | assumption | repeat' churchEvidence) [church_semantics, $lemmas,*]))
    -- A residual goal reads as mathematics, without the cut's variables.
    setGoals (← (← getGoals).mapM fun goal =>
      Continuous.clearCut goal (names ++ evidence) variables)

/-- The last resort on a residual equation: the semantic equations themselves.
A law goal that no summary matches and no plan fills is often true by
unfolding, and `church_semantics` is exactly the set that unfolds it. The step
either closes the goal or changes nothing, so an equation the set cannot finish
reaches the failure report instead of a half-rewritten goal. -/
def deriveLawStep (target : Expr) : TacticM Bool := do
  let some (carrier, left, _) := target.eq? | return false
  let continuous := carrier.isAppOf ``Problib.Measure.Measure ||
    carrier.isAppOf ``Problib.Measure.Kernel ||
    (← Continuous.interpretationSource? left).isSome
  unless continuous do
    return false
  try
    evalTactic (← `(tactic| (churchSimp; done)))
    return true
  catch _ =>
    -- A first-order interpretation's kernel that the kernel interpretation's
    -- set leaves open is read by the law side's set alone.
    unless (left.find? fun e => (Continuous.kernelProjection? e).any (·.1 == .law)).isSome do
      return false
    try
      evalTactic (← `(tactic|
        (simp (disch := first | assumption | repeat' churchEvidence) only [church_law]; done)))
      return true
    catch _ =>
      return false

end RePPL.Ag
