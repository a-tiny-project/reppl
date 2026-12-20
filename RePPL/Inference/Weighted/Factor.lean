module

public import RePPL.Inference.Core.Algebra
public import RePPL.Inference.Weighted.Request
public import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.Weighted.ExactBridge
public import RePPL.Inference.Weighted.Estimators.Importance
meta import Trust.Claim
import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Inference.Core.Decompose.Registry

@[expose] public section

/-! # Requests factored through the weighted sampling request

Several requests ask about a view of their candidate. A population is asked
about the lane it picks, and an exact sampler about its draws at weight one.
`Guarantee.graph decode` guarantees a candidate for the exact witness it decodes
to, so qualifying a request through it asks that request about the decoded
candidate (`sat_qualify_graph`). The population request and the sampling
request are such qualifications of the weighted sampling request:

| request | decoder | equivalence |
|---|---|---|
| `weightedPopulationRequest` | a uniformly picked lane | `sat_weightedPopulation_iff_graph` |
| `sampleRequest` | `unitWeight` | `sat_sample_iff_graph` |
| `exactSamplerAt` | `unitLane` | `sat_exactSamplerAt_iff_unit` |

A guarantee may be any relation, so qualification alone presents every
request: the exact law qualified by a request's satisfaction is that request
(`qualify_exact_eq`).

`Request.sections` asks a request at every point where a guard holds and leaves
the candidate free elsewhere. The normalized sampling request is the exact law
asked at the points whose normalizer is the target's mass and whose measure is
normalizable (`sat_normalized_iff_sections`).
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Factor

universe u

open Probability.Measure Probability.Inference Probability.Real

namespace Continuous

variable {α β : Type} {source : Space α} {result : Space β}

/-- Drawing a kernel at weight one is properly weighted for a target exactly
when the kernel is the target and the target is a probability. -/
@[trust_claim] theorem weightedSampleLaw_unitWeight_iff (target sampler : Kernel source result) :
    Exact.Plan.WeightedSampleLaw target (unitWeight sampler) ↔
      sampler = target ∧ ∀ input, Measure.IsProbability (target input) := by
  have barycenterAt : ∀ (kernel : Kernel source result) (input : α),
      barycenter (unitWeight kernel input) = kernel input := fun kernel input =>
        congrArg (fun reweighted : Kernel source result => reweighted input)
          (barycenterKernel_unitWeight kernel)
  constructor
  · intro weighted
    have same : sampler = target := Kernel.ext fun input =>
      (barycenterAt sampler input).symm.trans (weighted input).change
    refine ⟨same, fun input => ?_⟩
    subst same
    exact RePPL.Ch.Meaning.Safe.Promote.probability_of_map (measurable := unit_weight_measurable result)
      (weighted input).probability
  · rintro ⟨same, probability⟩ input
    subst same
    exact ⟨unitWeight_markov probability input, barycenterAt sampler input⟩

end Continuous

open Exact.Plan Weighted.Factor.Continuous

/-- The sampling request is the weighted sampling request qualified through
drawing at weight one. The sampler keeps its own delivery interface. -/
@[trust_claim] theorem sat_sample_iff_graph {α β : Type} {source : Space α} {result : Space β}
    (delivery : Core.Request.Interface (Kernel source result))
    (weighted : Core.Request.Interface (Kernel source (Space.product result nonnegativeBorel)))
    (target sampler : Kernel source result) :
    Core.Request.Sat (sampleRequest delivery) target sampler ↔
      Core.Request.Sat
        (Core.Guarantee.qualify (Weighted.Request.weightedSamplerRequest weighted) delivery
          (Core.Guarantee.graph unitWeight))
        target sampler :=
  (weightedSampleLaw_unitWeight_iff target sampler).symm.trans (Core.Algebra.sat_qualify_graph
    (Weighted.Request.weightedSamplerRequest weighted) delivery unitWeight target sampler).symm

/-- The sampling request, as the qualification it is satisfied as. -/
@[trust_claim, decompose_reading]
theorem sampleRequest_eq_graph {α β : Type} {source : Space α} {result : Space β}
    (delivery : Core.Request.Interface (Kernel source result))
    (weighted : Core.Request.Interface (Kernel source (Space.product result nonnegativeBorel))) :
    sampleRequest delivery =
      Core.Guarantee.qualify (Weighted.Request.weightedSamplerRequest weighted) delivery
        (Core.Guarantee.graph unitWeight) :=
  Core.Request.eq_of_sat_iff (sat_sample_iff_graph delivery weighted)

/-- The exact sampling request at the law, as the qualification it is satisfied
as: the weighted sampling request at the law, asked of draws at weight one. -/
@[trust_claim, decompose_reading]
theorem exactSamplerAt_eq_unit {context : Ch.Syntax.Core.Ctx} {X : Core.Law.QSpace}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (result : Ch.Syntax.Type.Ty) :
    Exact.Sampler.Law.exactSamplerAt encode result =
      Core.Guarantee.qualify (Exact.Law.weightedSamplerAt encode result)
        (Exact.Law.lawInterface context result)
        (Core.Guarantee.graph (Exact.Sampler.Law.unitLane context result)) :=
  Core.Request.eq_of_sat_iff (Exact.Sampler.Law.sat_exactSamplerAt_iff_unit encode result)

/-- The guard of the normalized sampling request: the normalizer is the
target's mass, and the measure is normalizable. -/
def normalizerGuard {α β : Type} {parameters : Space α} {output : Space β}
    (target : Kernel (Space.product parameters (Ch.Syntax.FirstOrder.real .nonneg).space) output)
    (point : α × NNReal) : Prop :=
  target point Set.univ = ENNReal.finite point.2 ∧ Measure.IsNormalizable (target point)

/-- The normalized target at a point where the guard holds. -/
noncomputable def normalizedView {α β : Type} {parameters : Space α} {output : Space β}
    (target : Kernel (Space.product parameters (Ch.Syntax.FirstOrder.real .nonneg).space) output)
    (point : α × NNReal) (holds : normalizerGuard target point) : Measure output :=
  Measure.normalize (target point) holds.2

/-- The normalized sampling request is the exact law asked at every point whose
normalizer is the target's mass and whose measure is normalizable. The
normalized law does not depend on the proof of normalizability, and off the
guard the sampler is free. -/
@[trust_claim] theorem sat_normalized_iff_sections {α β : Type} {parameters : Space α}
    {output : Space β}
    (delivery : Core.Request.Interface
      (Kernel (Space.product parameters (Ch.Syntax.FirstOrder.real .nonneg).space) output))
    (law : Core.Request.Interface (Measure output))
    (target sampler : Kernel (Space.product parameters (Ch.Syntax.FirstOrder.real .nonneg).space)
      output) :
    Core.Request.Sat (Exact.Blocks.ExactBlock.normalizedRequest delivery) target sampler ↔
      Core.Request.Sat
        (Core.Request.sections normalizerGuard normalizedView (Core.Algebra.exactLawRequest law)
          delivery (fun sampler point => sampler point))
        target sampler :=
  ⟨fun normalized point holds => normalized point holds.1 holds.2,
    fun sectioned point mass defined => sectioned point ⟨mass, defined⟩⟩

/-- The normalized sampling request, as the sections it is satisfied as. -/
@[trust_claim, decompose_reading]
theorem normalizedRequest_eq_sections {α β : Type} {parameters : Space α} {output : Space β}
    (delivery : Core.Request.Interface
      (Kernel (Space.product parameters (Ch.Syntax.FirstOrder.real .nonneg).space) output))
    (law : Core.Request.Interface (Measure output)) :
    Exact.Blocks.ExactBlock.normalizedRequest delivery =
      Core.Request.sections normalizerGuard normalizedView (Core.Algebra.exactLawRequest law)
        delivery (fun sampler point => sampler point) :=
  Core.Request.eq_of_sat_iff (sat_normalized_iff_sections delivery law)

/-- The normalized sampling request at the law, as the sections it is. -/
@[trust_claim, decompose_reading]
theorem normalizedAt_eq_sections {context : Ch.Syntax.Core.Ctx} {X : Core.Law.QSpace}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (result : Ch.Syntax.Type.Ty) :
    Exact.Normalized.Law.normalizedAt encode result =
      Core.Request.sections (Exact.Normalized.Law.normalizerGuard encode)
        (Exact.Normalized.Law.normalizedView encode)
        (Core.Algebra.exactLawRequest (Exact.Requests.semanticValue
          (Probability.QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space result))))
        (Exact.Law.lawInterface ((.real .nonneg) :: context) result)
        (fun sampler point => sampler (point.1, encode point.2)) :=
  rfl

attribute [decompose_bridge [qualify RePPL.Inference.Exact.Sampler.Law.unitLane,
  qualify RePPL.Inference.Weighted.Estimate.unbiasedDensity] → weighted
  (rank := Core.Rules.Rank.weightedUnit) (programs := [proposal, model])] Weighted.Estimators.Importance.importance

def normalizedWeightedRank : Core.Rules.PolicyRank := { category := .weightedDraw, value := 450 }

attribute [decompose_bridge [integral, sections Exact.Normalized.Law.normalizerGuard] → weighted
  (rank := normalizedWeightedRank)] Exact.Blocks.ExactBlock.exactBlock

end RePPL.Inference.Weighted.Factor
