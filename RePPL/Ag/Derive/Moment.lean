import RePPL.Ag.Derive.Template
import RePPL.Ag.Weighted.Moment

/-! Companion requests for an already fixed weighted program.

The request registry performs the ordinary goal normalization and selects
these templates. A delivered answer's exhibit uses `momentOf`; other fixed
programs use `momentAnswer` and expose their interpretation premise. Neither
template requests a weighted sampler. Integral requests on the resulting
squared-score program use the existing integral machinery. Structural laws
are supplied as fully applied certificates with `derive using [...]`.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Elab Tactic Meta
open _root_.RePPL.Ch _root_.RePPL.Ch.Semantics Continuous Weighted Problib.Measure

/-- Inspect a fixed program for an existing answer's exhibit. Alias unfolding
is bounded and stops before reducing the exhibit projection itself. -/
def deliveredSampler? (program : Expr) : MetaM (Option Expr) := do
  let mut program := (← instantiateMVars program).consumeMData
  if program.hasExprMVar then
    return none
  for _ in [:16] do
    match program with
    | .proj ``Answer 0 answer => return some answer
    | .letE _ _ value body _ => program := body.instantiate1 value
    | _ =>
      if program.isAppOf ``Answer.exhibit then
        return some program.appArg!
      let some body ← unfoldDefinition? program | return none
      program := body.headBeta.consumeMData
  return none

/-- Compute a lifted companion only from the request's existing exhibit.
All probing is isolated, including successful unification: the returned term
must be fully instantiated, and no caller metavariable selects a sampler. -/
def deliveredMoment? (target : Expr) : MetaM (Option Expr) := withoutModifyingState do
  try
    let target ← instantiateMVars target
    let lifted ← whnfR target
    let some companion := lifted.app1? ``PLift | return none
    let companion ← whnfR companion
    let some request ← Ch.argumentNamed? ``Answer `r companion | return none
    let request := (← Ch.argumentNamed? ``Request.pullback `r request).getD request
    unless request.isAppOf ``secondMomentRequest do
      return none
    let some program ← Ch.argumentNamed? ``Answer `source companion | return none
    let some answer ← deliveredSampler? program | return none
    let selected ← mkAppM ``momentOf #[answer]
    unless ← isDefEq (← inferType selected) companion do
      return none
    let selected ← instantiateMVars selected
    if selected.hasMVar then
      return none
    let result ← mkAppM ``PLift.up #[selected]
    unless ← isDefEq (← inferType result) target do
      return none
    let result ← instantiateMVars result
    return if result.hasMVar then none else some result
  catch _ =>
    return none

/-- The computed data binder's closer; it performs no request search. -/
elab "moment_from_delivered" : tactic => do
  let goal ← getMainGoal
  let some companion ← goal.withContext <| deliveredMoment? (← goal.getType)
    | throwError "moment: the fixed source is not an existing weighted answer's exhibit"
  goal.assign companion
  replaceMainGoal []

/-- A companion read from the exact delivered answer already in the goal.
The lifted binder is data, so an unsuccessful read leaves a parameter and
the ordinary selector skips this template rather than deriving an Answer. -/
@[template Rank.exactDelivered, trust_claim] def momentFromDelivered {α : Type} {source : Space α}
    {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {resultType : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (program : context ⊢ Prob (ty × ℝ≥0))
    (companion : PLift (ChurchSecondMomentAnswer source environment resultType encode measurable
      program) := by moment_from_delivered) :
    ChurchSecondMomentAnswer source environment resultType encode measurable program :=
  companion.down

attribute [template Rank.exactComputed] Weighted.momentAnswer

end RePPL.Ag
