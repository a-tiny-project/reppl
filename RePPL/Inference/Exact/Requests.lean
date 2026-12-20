module
public import RePPL.Api
public import RePPL.Inference.Core.RequestMetadata.State.RequestName

import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import RePPL.Inference.Core.Answer
public import Probability.Measure.Kernel.RadonNikodym.Basic
public import Probability.Measure.Kernel.Randomization.Basic
public import Probability.Measure.Integral.Real
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! Requests on continuous kernels. A request fixes the mathematical relation;
its caller chooses the delivery interface. In particular, a measurable Lean
function is useful semantic delivery, but carries no executable Church or native
code certificate. -/

namespace RePPL.Inference.Exact.Requests

open Probability.Measure Probability.Measure.Real Probability.Real

variable {α β : Type} {source : Space α} {result : Space β}

/-- Delivery of a mathematical Lean value, with equality as realization.
This interface makes no claim of computability or machine representation. -/
@[implicit_reducible] def semanticValue (W : Type) : Core.Request.Interface W where
  Exhibit := W
  realizes exhibit witness := exhibit = witness

/-- A kernel density request names both its reference and its delivery contract.
The witness must be jointly measurable and reconstruct every source fiber. -/
@[implicit_reducible] def densityRequest (delivery : Core.Request.Interface (α → β → ENNReal))
    (reference : Kernel source result) : Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel density =>
    ENNRealMeasurable (Space.product source result) (fun pair => density pair.1 pair.2) ∧
      ∀ input, Measure.IsDensity (kernel input) (reference input) (density input)

/-- Surface request name for exact finite Radon-Nikodym density code of a λCh
program against a reference measure (defaulting to the result type's stock
reference measure when omitted). Delivers pure λCh code returning a finite
nonnegative number at every parameter and point.

An answer discharges safe denotation of the program, existence of a jointly
measurable density reconstructing the target fiberwise against the reference,
and realization by the delivered finite λCh code (including support conditions
when the reference is another program's law `law q`).

Surface syntax: `request d : Density p := derive`, `request d : Density p ν := derive`,
or `request d : Density p (law q) := derive` (elaborating to
`Encoded.ChurchDensityCodeAnswer`). -/
@[api requests]
def _root_.RePPL.Inference.Exact.Requests.Density : Core.RequestMetadata.State.Algorithms.Command.RequestName :=
  {}

request_metadata {
  key := ``densityRequest
  constant := `RePPL.Inference.Exact.Requests.Density
  form := { answer := `RePPL.Inference.Exact.Encoded.ChurchDensityCodeAnswer
            programs := #[`program], reference? := some `reference }
  construction := .density
  lawAnswer? := some `RePPL.Inference.Density.Parameters.DensityAnswer
  referenceOptional := true
  printHeads := #[`RePPL.Inference.Exact.Deterministic.ChurchDensityCodeAnswer,
    `RePPL.Inference.Exact.Encoded.ChurchDensityCodeAnswer]
  explanation := "Exact finite density against the stated reference, with the result type's stock as default."
  reading := {
    noun := "a density of `{program}`"
    run := "it computes a finite nonnegative number at each point"
    returns := "a finite number `d ≥ 0` at each point `x : {value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. `{answer}` is a density of this measure against a reference \
      measure ν on `{value}`: for any measurable `f ≥ 0`, ∫ f d⟦`{program}` θ⟧ equals ∫ f(x) \
      · d(x) dν(x). The reference ν is the one the request states, or the stock reference of \
      `{value}` when it states none." } }

request_facts {
  key := ``densityRequest
  category := some .exact
  schema? := some .density
  plan? := some `RePPL.Inference.Exact.Plan.densityPlan }

/-- A sampling request separates a measurable Uniform decoder's law from the
interface that delivers it. Measurability is joint in parameter and seed. -/
@[implicit_reducible] def samplingRequest
    (delivery : Core.Request.Interface (α × UnitInterval → β)) :
    Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel decoder =>
    ∃ measurable : MeasurableMap (Space.product source unitBorel) result decoder,
      ∀ input,
        uniform01.map (fun seed => decoder (input, seed))
            (MeasurableMap.comp measurable
              (Space.pair_measurable (MeasurableMap.constant unitBorel source input)
                (MeasurableMap.identity unitBorel))) = kernel input

/-- Request the exact nonnegative integral of `integrand` at every input of a
measure-valued kernel. A witness `value` must satisfy
`value input = ∫ integrand d(kernel input)` for every input. `ENNReal` includes
infinity, so this request itself imposes no finiteness or integrability premise.
The caller supplies `delivery`, which specifies how an exhibit represents the
witness function. A delivery interface using finite scalars therefore adds a
finiteness obligation through realization. Signed integrals require the separate
`realIntegralRequest` contract. -/
@[implicit_reducible] def integralRequest (delivery : Core.Request.Interface (α → ENNReal))
    (integrand : β → ENNReal) : Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel value =>
    ∀ input, lintegral (kernel input) integrand = value input

/-- Request specification for the exact finite signed integral of a
parameter-dependent real integrand `integrand : α → β → Carrier` against a
measure-valued kernel, parameterized by a caller-supplied delivery interface
`delivery`.

Satisfaction requires `HasRealIntegral (kernel input) (integrand input) (value input)`
at every parameter, which enforces that both positive and negative parts have
finite integrals so divergent expressions cannot be silently subtracted.

Underlying specification for `Requests.Plan.ChurchRealIntegralAnswer`. Surface
users state nonnegative integrals with `request ... : Integral p f := ...` or
build signed-integral answers via `ChurchRealIntegralAnswer`. -/
@[api requests, implicit_reducible] def realIntegralRequest (delivery : Core.Request.Interface (α → Carrier))
    (integrand : α → β → Carrier) : Core.Request (Kernel source result) :=
  Core.Request.request delivery fun kernel value =>
    ∀ input, HasRealIntegral (kernel input) (integrand input) (value input)

request_facts {
  key := ``realIntegralRequest
  schema? := some .integral
  plan? := some `RePPL.Inference.Exact.Plan.realIntegralPlan }

/-- A finite signed integral law and a separate implementation produce a
complete source-retaining answer. -/
@[macro_inline, trust_claim] def realIntegralAnswer {S : Core.Answer.Subject (Kernel source result)}
    {program : Core.Answer.Src S} {kernel : Kernel source result}
    (denotation : Core.Answer.Sem S program kernel) {integrand : α → β → Carrier}
    {value : α → Carrier}
    (law : ∀ input, HasRealIntegral (kernel input) (integrand input) (value input))
    {delivery : Core.Request.Interface (α → Carrier)}
    (implementation : Core.Request.Realizer delivery value) :
    Core.Answer S (realIntegralRequest delivery integrand) program where
  exhibit := implementation.exhibit
  holds := ⟨kernel, value, denotation, law, implementation.realization⟩

/-- A nonnegative integral law and a separate implementation produce a
complete source-retaining answer. -/
@[macro_inline, trust_claim] def integralAnswer {S : Core.Answer.Subject (Kernel source result)}
    {program : Core.Answer.Src S} {kernel : Kernel source result}
    (denotation : Core.Answer.Sem S program kernel) {integrand : β → ENNReal} {value : α → ENNReal}
    (law : ∀ input, lintegral (kernel input) integrand = value input)
    {delivery : Core.Request.Interface (α → ENNReal)}
    (implementation : Core.Request.Realizer delivery value) :
    Core.Answer S (integralRequest delivery integrand) program where
  exhibit := implementation.exhibit
  holds := ⟨kernel, value, denotation, law, implementation.realization⟩

/-- Two exact nonnegative integral answers for the same source and integrand
agree, even when their delivery interfaces differ. Both ask about the same view
of the source's meaning. -/
@[trust_claim] theorem integral_unique {X : Type} {S : Core.Answer.Subject X}
    {program : Core.Answer.Src S} {view : X → Kernel source result} {integrand : β → ENNReal}
    {first second : Core.Request.Interface (α → ENNReal)}
    (left : Core.Answer S ((integralRequest first integrand).pullback view) program)
    (right : Core.Answer S ((integralRequest second integrand).pullback view) program) :
    left.witness = right.witness := by
  funext input
  have rightLaw := right.satisfaction input
  rw [← left.target_eq right] at rightLaw
  exact (left.satisfaction input).symm.trans rightLaw

/-- Two exact signed integral answers for the same source and integrand agree,
even when their delivery interfaces differ. Both ask about the same view of the
source's meaning. -/
@[trust_claim] theorem real_integral_unique {X : Type} {S : Core.Answer.Subject X}
    {program : Core.Answer.Src S} {view : X → Kernel source result} {integrand : α → β → Carrier}
    {first second : Core.Request.Interface (α → Carrier)}
    (left : Core.Answer S ((realIntegralRequest first integrand).pullback view) program)
    (right : Core.Answer S ((realIntegralRequest second integrand).pullback view) program) :
    left.witness = right.witness := by
  funext input
  have rightLaw := right.satisfaction input
  rw [← left.target_eq right] at rightLaw
  exact (left.satisfaction input).unique rightLaw

/-- Build a complete density answer without changing its source or assuming
that a mathematical density has an executable implementation. Only the
realizer's exhibit is data here, so the derivative, which only the proof
reads, never reaches compiled code. -/
@[macro_inline, trust_claim] def densityAnswer {S : Core.Answer.Subject (Kernel source result)}
    {program : Core.Answer.Src S} {kernel reference : Kernel source result}
    (denotation : Core.Answer.Sem S program kernel)
    (derivative : Kernel.RadonNikodymDerivative kernel reference)
    {delivery : Core.Request.Interface (α → β → ENNReal)}
    (implementation : Core.Request.Realizer delivery derivative.density) :
    Core.Answer S (densityRequest delivery reference) program where
  exhibit := implementation.exhibit
  holds :=
    ⟨kernel, derivative.density, denotation,
      ⟨derivative.density_measurable, derivative.reconstruct⟩, implementation.realization⟩

/-- Build a complete sampling answer from a law certificate and a separate
realizer. An existential standard-Borel randomizer alone supplies no code. -/
@[macro_inline, trust_claim] def samplingAnswer {S : Core.Answer.Subject (Kernel source result)}
    {program : Core.Answer.Src S} {kernel : Kernel source result}
    (denotation : Core.Answer.Sem S program kernel) (selection : Kernel.Randomizer kernel)
    {delivery : Core.Request.Interface (α × UnitInterval → β)}
    (implementation : Core.Request.Realizer delivery selection.function) :
    Core.Answer S (samplingRequest delivery) program where
  exhibit := implementation.exhibit
  holds :=
    ⟨kernel, selection.function, denotation, ⟨selection.measurable, selection.law⟩,
      implementation.realization⟩

/-- Answer satisfaction reconstructs every measurable nonnegative integral,
including requests that reuse a previously certified density. -/
@[trust_claim] theorem density_integral {S : Core.Answer.Subject (Kernel source result)}
    {program : Core.Answer.Src S} {reference : Kernel source result}
    {delivery : Core.Request.Interface (α → β → ENNReal)}
    (answer : Core.Answer S (densityRequest delivery reference) program) (input : α)
    {integrand : β → ENNReal} (measurable : ENNRealMeasurable result integrand) :
    lintegral (answer.target input) integrand =
      lintegral (reference input)
        (fun value => ENNReal.mul (answer.witness input value) (integrand value)) :=
  (Kernel.RadonNikodymDerivative.mk answer.witness answer.satisfaction.1
      answer.satisfaction.2).lintegral_eq
    input measurable

/-- Density answers entail absolute continuity at each parameter. -/
@[trust_claim] theorem density_absolutelyContinuous {S : Core.Answer.Subject (Kernel source result)}
    {program : Core.Answer.Src S} {reference : Kernel source result}
    {delivery : Core.Request.Interface (α → β → ENNReal)}
    (answer : Core.Answer S (densityRequest delivery reference) program) (input : α) :
    Measure.AbsolutelyContinuous (answer.target input) (reference input) :=
  (Kernel.RadonNikodymDerivative.mk answer.witness answer.satisfaction.1
      answer.satisfaction.2).absolutelyContinuous
    input

/-- Every accepted Uniform decoder samples a probability law, regardless of
its delivery interface. -/
@[trust_claim] theorem sampling_probability {S : Core.Answer.Subject (Kernel source result)}
    {program : Core.Answer.Src S} {delivery : Core.Request.Interface (α × UnitInterval → β)}
    (answer : Core.Answer S (samplingRequest delivery) program) (input : α) :
    Measure.IsProbability (answer.target input) := by
  obtain ⟨measurable, law⟩ := answer.satisfaction
  exact (Kernel.Randomizer.mk answer.witness measurable law).isProbability input

end RePPL.Inference.Exact.Requests
