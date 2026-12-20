module
meta import Trust.Claim

public import RePPL.Inference.Derive.Cut
public import RePPL.Inference.Weighted.Moment
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Companion requests for an already fixed weighted program.

The request registry performs the ordinary goal normalization and selects
these templates. A delivered answer's exhibit uses `momentOf`; other fixed
programs use `momentAnswer` and expose their interpretation premise. Neither
template requests a weighted sampler. Integral requests on the resulting
squared-score program use the existing integral machinery. Structural laws
are supplied as fully applied certificates with `derive using [...]`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Derive.Providers.Moment

open Lean Elab Tactic Meta
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space Derive.Bracket Derive.Bracket.Likelihood Derive.Bracket.Runs Derive.Bracket.Sequential Derive.Continuous Derive.Match Inference.Density.Registry Density.Densities.Condition Density.Kind Density.Likelihood Density.Likelihood.Threshold Density.Range Density.Range.Interval Exact.Requests Exact.Attempt Exact.Church Density.Request Exact.Deterministic Exact.Encoded Weighted.Estimate Exact.Forms.MonteCarlo Exact.Mass Exact.Plan Exact.Presentation Exact.Tools Exact.Weighting Weighted.Moment Probability.Measure

/-- Inspect a fixed program for an existing answer's exhibit. Alias unfolding
is bounded and stops before reducing the exhibit projection itself. -/
def deliveredSampler? (program : Expr) : MetaM (Option Expr) := do
  let mut program := (← instantiateMVars program).consumeMData
  if program.hasExprMVar then return none
  for _ in [:16] do
    match program with
    | .proj ``Core.Answer 0 answer => return some answer
    | .letE _ _ value body _ => program := body.instantiate1 value
    | _ =>
        if program.isAppOf ``Core.Answer.exhibit then return some program.appArg!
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
    let some request ← Ch.Registry.Arguments.argumentNamed? ``Core.Answer `r companion | return none
    let mut request := request
    for _ in [:4] do
      let some inner ← Ch.Registry.Arguments.argumentNamed? ``Core.Request.pullback `r request | break
      request := inner
    unless request.isAppOf ``secondMomentRequest do
      return none
    let some program ← Ch.Registry.Arguments.argumentNamed? ``Core.Answer `source companion | return none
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
@[conversion Core.Rules.Rank.exactDelivered, trust_claim] def momentFromDelivered {α : Type}
    {source : Space α} {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {resultType : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (program : context ⊢ Prob (ty × ℝ≥0))
    (companion : PLift (ChurchSecondMomentAnswer source environment resultType encode measurable
      program) := by moment_from_delivered) :
    ChurchSecondMomentAnswer source environment resultType encode measurable program :=
  companion.down

attribute [algorithm Core.Rules.Rank.exactComputed] momentAnswer

end RePPL.Inference.Derive.Providers.Moment

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
