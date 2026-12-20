module

public import RePPL.Inference.Core.Algebra
public import RePPL.Inference.SMC.Forms.Population
public import RePPL.Inference.SMC.Population.Law
public import RePPL.Inference.Weighted.Request
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC

open Probability.Measure Probability.Measure.Real Probability.Inference
open Exact.Plan Exact.Requests SMC.Forms.Population Exact.Encoded

namespace Continuous

variable {α β : Type} {source : Space α} {result : Space β}

@[trust_claim] theorem populationLaw_iff_picked {ι : Type} (lanes : Lanes ι)
    (target : Kernel source result) (population : Kernel source (populationSpace ι result)) :
    PopulationLaw lanes target population ↔
      WeightedSampleLaw target (population.comp (pick lanes result)) :=
  ⟨fun invariant input => empirical_invariant_iff_properlyWeighted.mp (invariant input),
    fun weighted input => empirical_invariant_iff_properlyWeighted.mpr (weighted input)⟩

end Continuous

noncomputable def pickedLane {α : Type} {source : Space α} {ty : Ch.Syntax.Type.Ty} (count : Nat)
    [NeZero count] (result : Ch.Syntax.FirstOrder ty)
    (population : Kernel source
      (populationSpace (Ch.Syntax.Type.Shape.Index [count]) result.space)) :
    Kernel source (Space.product result.space nonnegativeBorel) :=
  population.comp (pick (churchLanes count) result.space)

end RePPL.Inference.SMC

namespace RePPL.Inference.SMC.Templates

open Probability.Measure Probability.Measure.Real Probability.Inference
open Exact.Plan Exact.Requests SMC.Forms.Population Exact.Encoded SMC.Continuous
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

section Population

variable {ty : Ty}

@[implicit_reducible] noncomputable def weightedPopulationRequest (source : Space α)
    (result : FirstOrder ty) (count : Nat) [NeZero count]
    (delivery : Core.Request.Interface
      (Kernel source (populationSpace (Shape.Index [count]) result.space))) :
    Core.Request (Kernel source result.space) :=
  Core.Guarantee.qualify (Weighted.Request.weightedSamplerRequest Core.Request.Interface.unread) delivery
    (Core.Guarantee.graph (pickedLane count result))

@[trust_claim] theorem sat_weightedPopulation_iff (source : Space α) (result : FirstOrder ty)
    (count : Nat) [NeZero count]
    (delivery : Core.Request.Interface
      (Kernel source (populationSpace (Shape.Index [count]) result.space)))
    (target : Kernel source result.space)
    (population : Kernel source (populationSpace (Shape.Index [count]) result.space)) :
    Core.Request.Sat (weightedPopulationRequest source result count delivery) target population ↔
      PopulationLaw (churchLanes count) target population :=
  (Core.Algebra.sat_qualify_graph (Weighted.Request.weightedSamplerRequest Core.Request.Interface.unread)
      delivery (pickedLane count result) target population).trans
    (populationLaw_iff_picked (churchLanes count) target population).symm

theorem weightedPopulation_law {source : Space α} {result : FirstOrder ty} {count : Nat}
    [NeZero count]
    {delivery : Core.Request.Interface
      (Kernel source (populationSpace (Shape.Index [count]) result.space))}
    {target : Kernel source result.space}
    {population : Kernel source (populationSpace (Shape.Index [count]) result.space)}
    (satisfied : Core.Request.Sat (weightedPopulationRequest source result count delivery) target
      population) : PopulationLaw (churchLanes count) target population :=
  (sat_weightedPopulation_iff source result count delivery target population).mp satisfied

theorem weightedPopulation_sat {source : Space α} {result : FirstOrder ty} {count : Nat}
    [NeZero count]
    {delivery : Core.Request.Interface
      (Kernel source (populationSpace (Shape.Index [count]) result.space))}
    {target : Kernel source result.space}
    {population : Kernel source (populationSpace (Shape.Index [count]) result.space)}
    (law : PopulationLaw (churchLanes count) target population) :
    Core.Request.Sat (weightedPopulationRequest source result count delivery) target population :=
  (sat_weightedPopulation_iff source result count delivery target population).mpr law

abbrev ChurchWeightedPopulationAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (count : Nat) [NeZero count]
    {grade : Grade} (target : Code context grade ty) :=
  Core.Answer (Core.Law.churchLawSubject context grade ty)
    ((weightedPopulationRequest source result count
        (churchPopulationFamily source environment result encode measurable count)).pullback
      (familyView source environment result encode measurable))
    target

abbrev Encoded.ChurchWeightedPopulationAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (count : Nat) [NeZero count]
    {grade : Grade} (target : Code context grade ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  Templates.ChurchWeightedPopulationAnswer source environment result encoding.encode
    encoding.measurable count target

end Population

end RePPL.Inference.SMC.Templates
