module
meta import Trust.Claim

public import RePPL.Inference.Weighted.Answer
public import Probability.Measure.Kernel.Iteration.Minorization.Composition
public import Probability.Measure.Kernel.Iteration.Ergodic
public import RePPL.Inference.MCMC.Request

@[expose] public section

/-! Minorization answers at the delivered transition.

An invariant transition need not converge. The request below additionally
requires a probability target and a positive block minorization of the same
transition the exhibit realizes. Probability supplies the total-variation rate and
convergence. The block length remains an index: composition accepts only
one-step bounds, while a fixed mixture can retain a block bound.

The request is over measure kernels at any subject and view. A Church program
asks it at the law, with no first-order premise
(`Requests.Minorization.Law.minorizationAt`).
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Minorization

open Probability.Measure Probability.Real Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space

variable {α β X : Type} {source : Space α} {space : Space β}

/-- An invariant transition with a positive global block minorization. The
interface realizes the transition itself, including after composition. -/
@[implicit_reducible, trust_claim] def minorizationRequest
    (delivery : Core.Request.Interface (α → Kernel space space)) (steps : Nat) (weight : NNReal) :
    Core.Request (Kernel source space) :=
  Core.Request.request delivery fun target transition =>
    Core.Request.Sat (MCMC.Request.invariantRequest source delivery) target transition ∧
      ∀ parameter,
        Measure.IsProbability (target parameter) ∧
          ∃ reference : Giry.Law space,
            Kernel.Minorization (transition parameter) steps weight reference

/-- A minorization at the realized transition answers the original source.
All analytic evidence is propositional. Only the supplied exhibit is
delivered. -/
@[macro_inline, trust_claim] def minorizationAnswer {S : Core.Answer.Subject X}
    {program : Core.Answer.Src S} {view : X → Kernel source space} {meaning : X}
    (denotation : Core.Answer.Sem S program meaning) {transition : α → Kernel space space}
    {steps : Nat} {weight : NNReal}
    (probability : ∀ parameter, Measure.IsProbability (view meaning parameter))
    (invariant : ∀ parameter, KernelInvariant (view meaning parameter) (transition parameter))
    (minor : ∀ parameter,
      ∃ reference : Giry.Law space,
        Kernel.Minorization (transition parameter) steps weight reference)
    {delivery : Core.Request.Interface (α → Kernel space space)}
    (implementation : Core.Request.Realizer delivery transition) :
    Core.Answer S ((minorizationRequest delivery steps weight).pullback view) program where
  exhibit := implementation.exhibit
  holds :=
    ⟨meaning, transition, denotation,
      ⟨⟨fun parameter => (Classical.choose_spec (minor parameter)).markov, invariant⟩,
        fun parameter => ⟨probability parameter, minor parameter⟩⟩,
      implementation.realization⟩

variable {S : Core.Answer.Subject X} {program : Core.Answer.Src S} {view : X → Kernel source space}
  {delivery : Core.Request.Interface (α → Kernel space space)} {steps : Nat} {weight : NNReal}

/-- The target probability named by the source-retaining answer. -/
noncomputable def minorizationTarget
    (answer : Core.Answer S ((minorizationRequest delivery steps weight).pullback view) program)
    (parameter : α) : Giry.Law space :=
  ⟨view answer.target parameter, (answer.satisfaction.2 parameter).1⟩

/-- The rate is read at the delivered transition for every initial law and
symbolic iteration count. No contraction is asserted before a full block. -/
@[trust_claim] theorem minorization_rate
    (answer : Core.Answer S ((minorizationRequest delivery steps weight).pullback view) program)
    (parameter : α) (start : Giry.Law space) (count : Nat) :
    ENNReal.le
      (Giry.Law.totalVariation
        (Kernel.iterateLaw (answer.witness parameter) (answer.satisfaction.1.1 parameter) start
          count)
        (minorizationTarget answer parameter))
      (ENNReal.mul (ENNReal.pow (ENNReal.sub ENNReal.one (ENNReal.finite weight)) (count / steps))
        (Giry.Law.totalVariation start (minorizationTarget answer parameter))) := by
  obtain ⟨reference, minor⟩ := (answer.satisfaction.2 parameter).2
  exact Kernel.minorization_contraction minor (minorizationTarget answer parameter) start
    (answer.satisfaction.1.2 parameter) count

/-- A minorization answer converges from every initial probability law. -/
@[trust_claim] theorem minorization_converges
    (answer : Core.Answer S ((minorizationRequest delivery steps weight).pullback view) program)
    (parameter : α) :
    Kernel.ConvergesFromEveryLaw (answer.witness parameter)
      (minorizationTarget answer parameter) := by
  obtain ⟨reference, minor⟩ := (answer.satisfaction.2 parameter).2
  exact Kernel.minorization_convergesFromEveryLaw minor (minorizationTarget answer parameter)
    (answer.satisfaction.1.2 parameter)

/-- A fixed mixture keeps a block minorization with weight alpha^steps times
the original weight. Both components must preserve the same source target,
and the implementation must realize this fixed mixture. -/
@[macro_inline, trust_claim] def minorizationMixture
    (first : Core.Answer S ((minorizationRequest delivery steps weight).pullback view) program)
    (second : Core.Answer S ((MCMC.Request.invariantRequest source delivery).pullback view)
      program)
    (mixing : NNReal) (positive : NNReal.lt NNReal.zero mixing)
    (bounded : NNReal.le mixing NNReal.one)
    (implementation : Core.Request.Realizer delivery (fun parameter =>
      Kernel.mixture mixing (first.witness parameter) (second.witness parameter))) :
    Core.Answer S
      ((minorizationRequest delivery steps (Kernel.mixtureBlockWeight mixing steps weight)).pullback
        view)
      program :=
  minorizationAnswer first.denotation (fun parameter => (first.satisfaction.2 parameter).1)
    (fun parameter =>
      invariant_mixture (view first.target parameter) mixing bounded
        (first.satisfaction.1.2 parameter) (by
          have same := first.target_eq second
          rw [same]
          exact second.satisfaction.2 parameter)) (fun parameter => by
            obtain ⟨reference, minor⟩ := (first.satisfaction.2 parameter).2
            exact ⟨reference,
              Kernel.minorization_mixture_block positive bounded minor
                (second.satisfaction.1 parameter)⟩) implementation

/-- A one-step bound survives a later invariant Markov transition. The
reference is pushed through that transition by Probability's composition law. -/
@[macro_inline, trust_claim] def minorizationThen
    (first : Core.Answer S ((minorizationRequest delivery 1 weight).pullback view) program)
    (second : Core.Answer S ((MCMC.Request.invariantRequest source delivery).pullback view)
      program)
    (implementation : Core.Request.Realizer delivery
      (fun parameter => (first.witness parameter).comp (second.witness parameter))) :
    Core.Answer S ((minorizationRequest delivery 1 weight).pullback view) program :=
  minorizationAnswer first.denotation (fun parameter => (first.satisfaction.2 parameter).1)
    (fun parameter => kernel_invariant_comp (first.satisfaction.1.2 parameter) (by
      have same := first.target_eq second
      rw [same]
      exact second.satisfaction.2 parameter)) (fun parameter => by
        obtain ⟨reference, minor⟩ := (first.satisfaction.2 parameter).2
        exact ⟨_, Kernel.minorization_comp_right minor (second.satisfaction.1 parameter)⟩)
    implementation

/-- A one-step bound on the second transition survives an earlier invariant
Markov transition. A multi-step block certificate does not satisfy this input. -/
@[macro_inline, trust_claim] def thenMinorization
    (first : Core.Answer S ((MCMC.Request.invariantRequest source delivery).pullback view)
      program)
    (second : Core.Answer S ((minorizationRequest delivery 1 weight).pullback view) program)
    (implementation : Core.Request.Realizer delivery
      (fun parameter => (first.witness parameter).comp (second.witness parameter))) :
    Core.Answer S ((minorizationRequest delivery 1 weight).pullback view) program :=
  minorizationAnswer second.denotation (fun parameter => (second.satisfaction.2 parameter).1)
    (fun parameter =>
      kernel_invariant_comp (by
          have same := second.target_eq first
          rw [same]
          exact first.satisfaction.2 parameter) (second.satisfaction.1.2 parameter))
    (fun parameter => by
      obtain ⟨reference, minor⟩ := (second.satisfaction.2 parameter).2
      exact ⟨reference, Kernel.minorization_comp_left minor (first.satisfaction.1 parameter)⟩)
    implementation

end RePPL.Inference.MCMC.Minorization
