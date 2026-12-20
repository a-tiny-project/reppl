module

public import RePPL.Inference.Exact.Requests
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Core.Guarantee
public import Probability.Measure.Kernel.Comap
public import Probability.Measure.Normalization
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Attempt

open Probability.Measure Probability.Real

variable {α β : Type} {source : Space α} {result : Space β}

/-- A sampling attempt returns either failure or a sample. Its successful
submeasure retains the probability of acceptance. -/
noncomputable def attemptAccepted
    (attempt : Kernel source (Space.sum (Space.discrete Unit) result)) : Kernel source result :=
  attempt.comap (MeasurableEmbedding.inr (Space.discrete Unit) result)

/-- Probability mass assigned to the explicit failure result. -/
noncomputable def attemptFailure (attempt : Kernel source (Space.sum (Space.discrete Unit) result))
    (input : α) : ENNReal :=
  attempt input (Sum.elim Set.univ (fun _ => False))

/-- Successful outputs have the requested law after conditioning. Positive
success mass prevents an always-failing program from satisfying the request.
The failure bound does not by itself certify execution work or termination. -/
structure SamplingAttemptLaw (target : Kernel source result)
    (attempt : Kernel source (Space.sum (Space.discrete Unit) result))
    (bound : α → ENNReal) : Prop where
  probability : ∀ input, Measure.IsProbability (attempt input)
  success : ∀ input, Measure.IsNormalizable (attemptAccepted attempt input)
  law : ∀ input, Measure.normalize (attemptAccepted attempt input) (success input) = target input
  failure : ∀ input, ENNReal.le (attemptFailure attempt input) (bound input)

/-- A failure-bearing candidate retains the exact sampler's accepted law and
meets the caller's failure bound. -/
@[trust_claim] def attemptBounded (bound : α → ENNReal) :
    Core.Guarantee (Kernel source result)
      (Kernel source (Space.sum (Space.discrete Unit) result)) :=
  fun exact attempt => SamplingAttemptLaw exact attempt bound

/-- Assemble a complete answer without identifying its conditional sample law
with the unconditional, failure-bearing output kernel. -/
@[macro_inline, trust_claim] def samplingAttemptAnswer
    {S : Core.Answer.Subject (Kernel source result)} {program : Core.Answer.Src S}
    {target : Kernel source result} (denotation : Core.Answer.Sem S program target)
    {attempt : Kernel source (Space.sum (Space.discrete Unit) result)} {bound : α → ENNReal}
    (law : SamplingAttemptLaw target attempt bound)
    {anchorDelivery : Core.Request.Interface (Kernel source result)}
    {delivery : Core.Request.Interface (Kernel source (Space.sum (Space.discrete Unit) result))}
    (implementation : Core.Request.Realizer delivery attempt) :
    Core.Answer S
      (Core.Guarantee.qualify (Plan.sampleRequest anchorDelivery) delivery (attemptBounded bound))
      program :=
  Core.Answer.ofGuarantee (anchor := Plan.sampleRequest anchorDelivery) (interface := delivery)
    (g := attemptBounded bound) denotation (exact := target) (candidate := attempt) ⟨rfl,
      fun input =>
        (law.law input) ▸
          Measure.normalize_isProbability _ (law.success input)⟩ law implementation

/-- The requested target is a probability law even though the implementation
can return failure. -/
@[trust_claim] theorem sampling_attempt_probability {S : Core.Answer.Subject (Kernel source result)}
    {program : Core.Answer.Src S} {anchorDelivery : Core.Request.Interface (Kernel source result)}
    {delivery : Core.Request.Interface (Kernel source (Space.sum (Space.discrete Unit) result))}
    {bound : α → ENNReal}
    (answer : Core.Answer S
      (Core.Guarantee.qualify (Plan.sampleRequest anchorDelivery) delivery (attemptBounded bound))
      program)
    (input : α) : Measure.IsProbability (answer.target input) := by
  obtain ⟨_, ⟨_, probability⟩, _⟩ := answer.satisfaction
  exact probability input

end RePPL.Inference.Exact.Attempt
