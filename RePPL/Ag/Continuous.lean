import RePPL.Ag.Answer
import RePPL.Ch.Semantics.Interpretation
import Problib.Measure.Kernel.RadonNikodym.Basic
import Problib.Measure.Kernel.Randomization.Basic
import Problib.Measure.Integral.Real
import Trust.Claim

set_option autoImplicit false

/-! Requests on continuous kernels. A request fixes the mathematical relation;
its caller chooses the delivery interface. In particular, a measurable Lean
function is useful semantic delivery, but carries no executable Church or native
code certificate. -/

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real

variable {α β : Type} {source : Space α} {result : Space β}

/-- Delivery of a mathematical Lean value, with equality as realization.
This interface makes no claim of computability or machine representation. -/
@[implicit_reducible] def semanticValue (W : Type) : Interface W where
  Exhibit := W
  realizes exhibit witness := exhibit = witness

/-- A kernel density request names both its reference and its delivery contract.
The witness must be jointly measurable and reconstruct every source fiber. -/
@[implicit_reducible] def densityRequest (delivery : Interface (α → β → ENNReal))
    (reference : Kernel source result) : Request (Kernel source result) :=
  request delivery fun kernel density =>
    ENNRealMeasurable (Space.product source result) (fun pair => density pair.1 pair.2) ∧
      ∀ input, Measure.IsDensity (kernel input) (reference input) (density input)

/-- A sampling request separates a measurable Uniform decoder's law from the
interface that delivers it. Measurability is joint in parameter and seed. -/
@[implicit_reducible] def samplingRequest (delivery : Interface (α × UnitInterval → β)) :
    Request (Kernel source result) :=
  request delivery fun kernel decoder =>
    ∃ measurable : MeasurableMap (Space.product source unitBorel) result decoder,
      ∀ input, uniform01.map (fun seed => decoder (input, seed))
        (MeasurableMap.comp measurable (Space.pair_measurable
          (MeasurableMap.constant unitBorel source input)
          (MeasurableMap.identity unitBorel))) = kernel input

/-- An exact nonnegative integral request. Finite real moments and derivatives
need their own integrability and signed-value contracts. -/
@[implicit_reducible] def integralRequest (delivery : Interface (α → ENNReal)) (integrand : β → ENNReal) :
    Request (Kernel source result) :=
  request delivery fun kernel value =>
    ∀ input, lintegral (kernel input) integrand = value input

/-- A finite signed integral request. Every accepted value carries finite
nonnegative part integrals; divergent expressions cannot be silently subtracted.
The queried integrand may depend on the model parameter. -/
@[implicit_reducible] def realIntegralRequest (delivery : Interface (α → Carrier)) (integrand : α → β → Carrier) :
    Request (Kernel source result) :=
  request delivery fun kernel value =>
    ∀ input, HasRealIntegral (kernel input) (integrand input) (value input)

/-- A finite signed integral law and a separate implementation produce a
complete source-retaining answer. -/
@[macro_inline, trust_claim] def realIntegralAnswer {S : Subject (Kernel source result)} {program : Src S}
    {kernel : Kernel source result} (denotation : Sem S program kernel)
    {integrand : α → β → Carrier} {value : α → Carrier}
    (law : ∀ input, HasRealIntegral (kernel input) (integrand input) (value input))
    {delivery : Interface (α → Carrier)} (implementation : Realizer delivery value)
    (ledger : Ledger := .nil) : Answer S (realIntegralRequest delivery integrand) program where
  exhibit := implementation.exhibit
  ledger := ledger
  holds := ⟨kernel, value, denotation, law, implementation.realization⟩

/-- A nonnegative integral law and a separate implementation produce a
complete source-retaining answer. -/
@[macro_inline, trust_claim] def integralAnswer {S : Subject (Kernel source result)} {program : Src S}
    {kernel : Kernel source result} (denotation : Sem S program kernel)
    {integrand : β → ENNReal} {value : α → ENNReal}
    (law : ∀ input, lintegral (kernel input) integrand = value input)
    {delivery : Interface (α → ENNReal)} (implementation : Realizer delivery value)
    (ledger : Ledger := .nil) : Answer S (integralRequest delivery integrand) program where
  exhibit := implementation.exhibit
  ledger := ledger
  holds := ⟨kernel, value, denotation, law, implementation.realization⟩

/-- Two exact nonnegative integral answers for the same source and integrand
agree, even when their delivery interfaces differ. Both ask about the same view
of the source's meaning. -/
@[trust_claim] theorem integral_unique {X : Type} {S : Subject X} {program : Src S}
    {view : X → Kernel source result}
    {integrand : β → ENNReal} {first second : Interface (α → ENNReal)}
    (left : Answer S ((integralRequest first integrand).pullback view) program)
    (right : Answer S ((integralRequest second integrand).pullback view) program) :
    left.witness = right.witness := by
  funext input
  have rightLaw := right.satisfaction input
  rw [← left.target_eq right] at rightLaw
  exact (left.satisfaction input).symm.trans rightLaw

/-- Two exact signed integral answers for the same source and integrand agree,
even when their delivery interfaces differ. Both ask about the same view of the
source's meaning. -/
@[trust_claim] theorem real_integral_unique {X : Type} {S : Subject X} {program : Src S}
    {view : X → Kernel source result}
    {integrand : α → β → Carrier} {first second : Interface (α → Carrier)}
    (left : Answer S ((realIntegralRequest first integrand).pullback view) program)
    (right : Answer S ((realIntegralRequest second integrand).pullback view) program) :
    left.witness = right.witness := by
  funext input
  have rightLaw := right.satisfaction input
  rw [← left.target_eq right] at rightLaw
  exact (left.satisfaction input).unique rightLaw

/-- Build a complete density answer without changing its source or assuming
that a mathematical density has an executable implementation. Only the
realizer's exhibit is data here, so the derivative, which only the proof
reads, never reaches compiled code. -/
@[macro_inline, trust_claim] def densityAnswer {S : Subject (Kernel source result)} {program : Src S}
    {kernel reference : Kernel source result} (denotation : Sem S program kernel)
    (derivative : Kernel.RadonNikodymDerivative kernel reference)
    {delivery : Interface (α → β → ENNReal)}
    (implementation : Realizer delivery derivative.density) (ledger : Ledger := .nil) :
    Answer S (densityRequest delivery reference) program where
  exhibit := implementation.exhibit
  ledger := ledger
  holds := ⟨kernel,
    derivative.density,
    denotation,
    ⟨derivative.density_measurable, derivative.reconstruct⟩,
    implementation.realization⟩

/-- Build a complete sampling answer from a law certificate and a separate
realizer. An existential standard-Borel randomizer alone supplies no code. -/
@[macro_inline, trust_claim] def samplingAnswer {S : Subject (Kernel source result)} {program : Src S}
    {kernel : Kernel source result} (denotation : Sem S program kernel)
    (selection : Kernel.Randomizer kernel)
    {delivery : Interface (α × UnitInterval → β)}
    (implementation : Realizer delivery selection.function) (ledger : Ledger := .nil) :
    Answer S (samplingRequest delivery) program where
  exhibit := implementation.exhibit
  ledger := ledger
  holds := ⟨kernel,
    selection.function,
    denotation,
    ⟨selection.measurable, selection.law⟩,
    implementation.realization⟩

/-- Answer satisfaction reconstructs every measurable nonnegative integral,
including requests that reuse a previously certified density. -/
@[trust_claim] theorem density_integral {S : Subject (Kernel source result)} {program : Src S}
    {reference : Kernel source result} {delivery : Interface (α → β → ENNReal)}
    (answer : Answer S (densityRequest delivery reference) program) (input : α)
    {integrand : β → ENNReal} (measurable : ENNRealMeasurable result integrand) :
    lintegral (answer.target input) integrand = lintegral (reference input)
      (fun value => ENNReal.mul (answer.witness input value) (integrand value)) :=
  (Kernel.RadonNikodymDerivative.mk answer.witness answer.satisfaction.1
    answer.satisfaction.2).lintegral_eq input measurable

/-- Density answers entail absolute continuity at each parameter. -/
@[trust_claim] theorem density_absolutelyContinuous {S : Subject (Kernel source result)} {program : Src S}
    {reference : Kernel source result} {delivery : Interface (α → β → ENNReal)}
    (answer : Answer S (densityRequest delivery reference) program) (input : α) :
    Measure.AbsolutelyContinuous (answer.target input) (reference input) :=
  (Kernel.RadonNikodymDerivative.mk answer.witness answer.satisfaction.1
    answer.satisfaction.2).absolutelyContinuous input

/-- Every accepted Uniform decoder samples a probability law, regardless of
its delivery interface. -/
@[trust_claim] theorem sampling_probability {S : Subject (Kernel source result)} {program : Src S}
    {delivery : Interface (α × UnitInterval → β)}
    (answer : Answer S (samplingRequest delivery) program) (input : α) :
    Measure.IsProbability (answer.target input) := by
  obtain ⟨measurable, law⟩ := answer.satisfaction
  exact (Kernel.Randomizer.mk answer.witness measurable law).isProbability input

end RePPL.Ag.Continuous
