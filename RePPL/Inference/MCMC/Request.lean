module
public import RePPL.Api
import RePPL.Inference.Core.RequestMetadata

public import RePPL.Inference.Exact.Tools
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.MCMC.Invariant.Law
public import RePPL.Inference.Weighted.Answer
public import Probability.Inference.Population
meta import Trust.Claim

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Request

open Probability.Measure Probability.Inference
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded
open RePPL.Inference.Weighted.Answer (ChurchWeightedSamplerAnswer)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space

variable {α : Type} {source : Space α} {context : Ctx} {current : Ty}
  {environment : FirstOrderContext context}

section Shared

variable (source environment) (currentType : FirstOrder current) (encode : α → Env base context)
  (measurable : MeasurableMap source environment.space encode)

/-- Markov kernels on a value, delivered as a Church program over it: the
kernel at a parameter is the program's section at the encoded parameter. -/
@[implicit_reducible] def churchKernelFamily :
    Core.Request.Interface (α → Kernel currentType.space currentType.space) where
  Exhibit := (context, current) ⊢ Prob current
  realizes program kernel :=
    ∃ interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) currentType program,
      ∀ parameter, sectionAt interpretation.kernel (encode parameter) = kernel parameter

/-- An invariant kernel: at every parameter, the kernel is Markov and leaves
the target's measure invariant. The measure may be unnormalized; invariance of
a measure is invariance of each positive multiple. -/
@[implicit_reducible] def invariantRequest {β : Type} {space : Space β}
    (delivery : Core.Request.Interface (α → Kernel space space)) :
    Core.Request (Kernel source space) :=
  Core.Request.request delivery fun target kernel =>
    (∀ parameter point, Measure.IsProbability (kernel parameter point)) ∧
      ∀ parameter, KernelInvariant (target parameter) (kernel parameter)

/-- `InvariantSampler p` asks for a Markov transition that leaves the measure
denoted by `p` invariant. The program takes a current state and samples the
next state. An answer proves at every parameter that the target measure is
well defined, each transition has mass one and applying the transition to the
target recovers the target, including its scale.

We can compose these transitions with `invariantThen`, `invariantCycle` and
`sweepAt`. Invariance by itself tells us neither whether the chain converges
from an arbitrary initial state nor how quickly it mixes. -/
@[api requests]
def InvariantSampler : Core.RequestMetadata.State.Algorithms.Command.RequestName := {}

request_facts {
  key := ``invariantRequest
  category := some .invariant }

/-- A Church program that leaves a target program invariant. MCMC templates
deliver this; `rejuvenate` consumes it. -/
abbrev ChurchInvariantAnswer {grade : Grade} (target : Code context grade current) :=
  Core.Law.LawAnswer
    ((invariantRequest source (churchKernelFamily environment currentType encode)).pullback
      (familyView source environment currentType encode measurable))
    target

end Shared

namespace Encoded

variable (source environment) (currentType : FirstOrder current)

/-- `request k : InvariantSampler target := ...` asks for a Markov transition
that preserves the target measure, including its scale.

The answer gives a `Prob` program on the target's result type. It proves
safety of the target, realization of the transition kernel and invariance at
each encoded parameter. Establishing convergence to the target from an
arbitrary initial state requires a separate argument.

Rules such as `mh`, `hmc`, `involutive`, `refreshInvariant` and
`particleGibbs` construct these transitions. A rejuvenation step in sequential
Monte Carlo can use any transition with this guarantee. -/
@[api requests]
abbrev InvariantAnswer {grade : Grade} (target : Code context grade current)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    (RePPL.Inference.MCMC.Invariant.Law.invariantAt (lawEncoding encoding.measurable) current)
    target

/-- The class form of `ChurchInvariantAnswer`. -/
abbrev ChurchInvariantAnswer {grade : Grade} (target : Code context grade current)
    (encoding : Encoding source environment := by infer_encoding) :=
  MCMC.Request.ChurchInvariantAnswer source environment currentType encoding.encode encoding.measurable
    target

end Encoded

variable {currentType : FirstOrder current} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}

/-- The bridge to Probability's rejuvenation law, read off two answers for one
target program: moving the properly weighted answer's weighted draws by the
invariant answer's kernel, and keeping each weight, keeps them properly
weighted. The kernel's s-finiteness is built from its Markov conjunct. -/
theorem rejuvenate_properlyWeighted {grade : Grade} {target : Code context grade current}
    (invariant : ChurchInvariantAnswer source environment currentType encode measurable target)
    (properlyWeighted : ChurchWeightedSamplerAnswer source environment currentType encode measurable
      target)
    (parameter : α) :
    ProperlyWeighted
      (familyView source environment currentType encode measurable invariant.target parameter)
      (((show Kernel source (Space.product currentType.space nonnegativeBorel)
            from properlyWeighted.witness)
          parameter).bind
        (keepWeight (invariant.witness parameter)
          (Kernel.IsSFinite.ofMarkov
            (((Core.Request.pullback_sat _ _ _ _).mp invariant.satisfaction).1 parameter)))) := by
  have agree : properlyWeighted.target = invariant.target :=
    (Core.Law.churchLawSubject context grade current).functional properlyWeighted.denotation
      invariant.denotation
  have kept := (Core.Request.pullback_sat _ _ _ _).mp invariant.satisfaction
  have weighted := (Core.Request.pullback_sat _ _ _ _).mp properlyWeighted.satisfaction
  rw [agree] at weighted
  exact weighted_rejuvenate (kept.1 parameter) _ (kept.2 parameter) (weighted parameter)

end RePPL.Inference.MCMC.Request

namespace RePPL.Inference.Exact.Parameters

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Exact.Encoded (LawEncoding)

variable {X : Core.Law.QSpace} {context : Ctx} {ty : Ty} {grade : Grade}

abbrev InvariantAnswer (target : Code context grade ty) (encoding : LawEncoding X context) :=
  Core.Law.LawAnswer
    (MCMC.Invariant.Law.invariantAt encoding.encode ty) target

end RePPL.Inference.Exact.Parameters
