module

public import RePPL.Inference.Density.Densities.Condition
public import RePPL.Ch.Meaning.Safe.NormalizeSupport
public import Probability.Measure.Integral.Density.AlmostEverywhere
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimators.RatioSupport

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Plan Probability.Measure Probability.Real
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

theorem condition_support {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {proposal : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0} (pure : Pure likelihood)
    {modelRequest proposalRequest : Core.Request (Kernel source result.space)}
    (model : Core.Law.LawAnswer
      (modelRequest.pullback (familyView source environment result encode measurable))
      (Code.condition proposal likelihood))
    (sampler : Core.Law.LawAnswer
      (proposalRequest.pullback (familyView source environment result encode measurable)) proposal)
    (parameter : α) :
    Measure.AbsolutelyContinuous
      (familyView source environment result encode measurable model.target parameter)
      (familyView source environment result encode measurable sampler.target parameter) := by
  let modelMeaning := law_meaning model
  let proposalMeaning := law_meaning sampler
  let scored : FirstOrderInterpretation (FirstOrderContext.cons result environment) .unit
      (.score likelihood) := ⟨Meaning.Safe.score (Meaning.Safe.of_pure pure _)⟩
  let body : FirstOrderInterpretation (FirstOrderContext.cons result environment) result
      (.bind (.score likelihood) (.ret (.var (.tail .head)))) :=
    scored.bind (FirstOrderInterpretation.ret result.total)
  rw [law_target_reading_apply model modelMeaning, law_target_reading_apply sampler proposalMeaning,
    FirstOrderInterpretation.kernel_condition_apply modelMeaning proposalMeaning body pure]
  apply Measure.absolutelyContinuous_withDensity

@[trust_claim] theorem normalizeOk_support {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {model : Code context .sfin ty}
    {modelRequest normalizedRequest : Core.Request (Kernel source result.space)}
    (normalized : Core.Law.LawAnswer
      (normalizedRequest.pullback (familyView source environment result encode measurable))
      (Code.normalizeOk model))
    (original : Core.Law.LawAnswer
      (modelRequest.pullback (familyView source environment result encode measurable)) model)
    (parameter : α) :
    Measure.AbsolutelyContinuous
      (familyView source environment result encode measurable normalized.target parameter)
      (familyView source environment result encode measurable original.target parameter) := by
  rw [law_target_reading_apply normalized (law_meaning normalized),
    law_target_reading_apply original (law_meaning original)]
  exact FirstOrderInterpretation.kernel_normalizeOk_absolutelyContinuous (law_meaning normalized)
    (law_meaning original) (encode parameter)

end RePPL.Inference.Weighted.Estimators.RatioSupport
