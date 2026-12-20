module

public meta import RePPL.Inference.Core.Answer.Producer
public meta import RePPL.Inference.Marginal.Population
public meta import RePPL.Inference.Weighted.Combinators

@[expose] public meta section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Replay

open Lean Elab Core.Answer.Producer Frame.Collapsed

private def receiver? (context : Context) (planned direct : Name) : TermElabM (Option Term) := do
  let planned? ← context.argument? planned `plan
  let some term := planned? <|> (← context.argument? direct `collapsed) | return none
  return some (← PrettyPrinter.delab term)

initialize register ``Exact.Law.weightedSamplerAt fun context => do
  let some value ← receiver? context ``ReadbackPlan.weighted ``Frame.Collapsed.weighted
    | return {}
  let producer ← `(($(value).weighted (residual := by likelihood_weighting)))
  return { preferred := #[producer] }

initialize register ``SMC.Population.Law.weightedPopulationAt fun context => do
  let some value ← receiver? context ``ReadbackPlan.population ``Frame.Collapsed.population
    | return {}
  let some policy ← context.argument? ``SMC.Loop.foldMPopulationAt `between | return {}
  let rule ← spelling ``SMC.Loop.foldMPopulationAt
  let step ← PrettyPrinter.delab policy.getAppFn
  let producer ← `(($(value).population (residual :=
    $rule:ident (between := $step) (extend := by likelihood_weighting))))
  return { preferred := #[producer] }

end RePPL.Inference.Marginal.Replay
