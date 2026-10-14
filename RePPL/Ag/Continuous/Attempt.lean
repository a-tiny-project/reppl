import RePPL.Ag.Continuous
import RePPL.Ag.Continuous.Plan
import RePPL.Ag.Guarantee
import Problib.Measure.Kernel.Comap
import Problib.Measure.Normalization
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Real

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
    Guarantee (Kernel source result)
      (Kernel source (Space.sum (Space.discrete Unit) result)) :=
  fun exact attempt => SamplingAttemptLaw exact attempt bound

/-- Assemble a complete answer without identifying its conditional sample law
with the unconditional, failure-bearing output kernel. -/
@[macro_inline, trust_claim] def samplingAttemptAnswer {S : Subject (Kernel source result)} {program : Src S}
    {target : Kernel source result} (denotation : Sem S program target)
    {attempt : Kernel source (Space.sum (Space.discrete Unit) result)} {bound : α → ENNReal}
    (law : SamplingAttemptLaw target attempt bound)
    {anchorDelivery : Interface (Kernel source result)}
    {delivery : Interface (Kernel source (Space.sum (Space.discrete Unit) result))}
    (implementation : Realizer delivery attempt) (ledger : Ledger := .nil) :
    Answer S (qualify (sampleRequest anchorDelivery)
      delivery (attemptBounded bound)) program :=
  { Answer.ofGuarantee (anchor := sampleRequest anchorDelivery)
      (interface := delivery) (g := attemptBounded bound) denotation
      (exact := target) (candidate := attempt)
      ⟨rfl, fun input => (law.law input) ▸
        Measure.normalize_isProbability _ (law.success input)⟩
      law implementation with ledger := ledger }

/-- The requested target is a probability law even though the implementation
can return failure. -/
@[trust_claim] theorem sampling_attempt_probability {S : Subject (Kernel source result)} {program : Src S}
    {anchorDelivery : Interface (Kernel source result)}
    {delivery : Interface (Kernel source (Space.sum (Space.discrete Unit) result))}
    {bound : α → ENNReal}
    (answer : Answer S (qualify (sampleRequest anchorDelivery)
      delivery (attemptBounded bound)) program)
    (input : α) : Measure.IsProbability (answer.target input) := by
  obtain ⟨_, ⟨_, probability⟩, _⟩ := answer.satisfaction
  exact probability input

end RePPL.Ag.Continuous
