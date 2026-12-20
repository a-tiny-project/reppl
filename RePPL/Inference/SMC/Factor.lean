module

public import RePPL.Inference.Weighted.Factor
public import RePPL.Inference.SMC
public import RePPL.Inference.Core.Decompose.Registry
meta import Trust.Claim
meta import RePPL.Inference.Core.Decompose.Registry

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Factor

open Probability.Measure Probability.Real Probability.Inference
open RePPL.Ch Ch.Carrier.Base Ch.Carrier.Space
open RePPL.Inference.Exact.Plan RePPL.Inference.Weighted.Factor.Continuous

/-- The population request is the weighted sampling request qualified through
the population's picked lane. The population keeps its own delivery
interface, and the weighted request's interface does not enter. -/
@[trust_claim] theorem sat_weightedPopulation_iff_graph {α : Type} (source : Space α)
    {ty : Ch.Syntax.Type.Ty} (result : Ch.Syntax.FirstOrder ty) (count : Nat) [NeZero count]
    (delivery : Core.Request.Interface
      (Kernel source (populationSpace (Ch.Syntax.Type.Shape.Index [count]) result.space)))
    (weighted : Core.Request.Interface
      (Kernel source (Space.product result.space nonnegativeBorel)))
    (target : Kernel source result.space)
    (population : Kernel source
      (populationSpace (Ch.Syntax.Type.Shape.Index [count]) result.space)) :
    Core.Request.Sat (SMC.Templates.weightedPopulationRequest source result count delivery) target
        population ↔
      Core.Request.Sat
        (Core.Guarantee.qualify (Weighted.Request.weightedSamplerRequest weighted) delivery
          (Core.Guarantee.graph (SMC.pickedLane count result)))
        target population :=
  Iff.rfl

/-- The population request, as the qualification it is satisfied as. -/
@[trust_claim, decompose_reading]
theorem weightedPopulationRequest_eq_graph {α : Type} (source : Space α) {ty : Ch.Syntax.Type.Ty}
    (result : Ch.Syntax.FirstOrder ty) (count : Nat) [NeZero count]
    (delivery : Core.Request.Interface
      (Kernel source (populationSpace (Ch.Syntax.Type.Shape.Index [count]) result.space)))
    (weighted : Core.Request.Interface
      (Kernel source (Space.product result.space nonnegativeBorel))) :
    SMC.Templates.weightedPopulationRequest source result count delivery =
      Core.Guarantee.qualify (Weighted.Request.weightedSamplerRequest weighted) delivery
        (Core.Guarantee.graph (SMC.pickedLane count result)) :=
  rfl

@[trust_claim, decompose_reading]
theorem weightedPopulationAt_eq_graph {context : Ch.Syntax.Core.Ctx} {X : Core.Law.QSpace}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (result : Ch.Syntax.Type.Ty) (count : Nat) [NeZero count] :
    SMC.Population.Law.weightedPopulationAt encode result count =
      Core.Guarantee.qualify (Exact.Law.weightedSamplerAt encode result)
        (Exact.Law.lawInterface context (.tensor [count] (.product result (.real .nonneg))))
        (Core.Guarantee.graph (SMC.Population.Law.pickedLaneLaw count result)) :=
  rfl

end RePPL.Inference.Weighted.Factor
