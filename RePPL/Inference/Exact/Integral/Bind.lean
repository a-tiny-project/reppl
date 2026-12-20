module

import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.Exact.Encoded.Retained
public import RePPL.Inference.Exact.Integral.Kernel
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.BindRule

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open RePPL.Inference.Exact.Encoded.Retained RePPL.Inference.Exact.Plan
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Encoded
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section Integral

variable {α : Type} {source : Space α} {context : Ctx} {first ty : Ty}
  {environment : FirstOrderContext context} {firstType : FirstOrder first} {result : FirstOrder ty}
  {left right : Grade} {program : Code context left first} {body : Code (first :: context) right ty}
  {encoding : Encoding source environment}

/-- The witness of a delivered exact integral is measurable in its free input:
its pure scalar exhibit realizes it everywhere.

`answer.witness` is the mathematical nonnegative integral as a function of
parameters in `input`. The answer supplies a pure scalar program and an
encoding from parameters to its free-variable environment, together with
equality between the scalar's value and that witness at every parameter.
`ENNRealMeasurable` means measurability into the extended nonnegative reals.
No separate measurability assumption on the original integrand is needed for
this conclusion about an already supplied answer. -/
@[trust_claim] theorem integralWitness_measurable {β : Type} {input : Space β} {ctx : Ctx}
    {env : FirstOrderContext ctx} {carrier : Ty} {grade : Grade}
    {code : Code ctx grade carrier} {encode : Encoding input env}
    {integrand : (Ch.Meaning.Space.Types.space carrier).Carrier → ENNReal}
    (answer : Exact.Encoded.IntegralAnswer input env code integrand encode) :
    ENNRealMeasurable input answer.witness := by
  have same : (fun parameter => ENNReal.finite
      ((answer.exhibit.toChurchValue env).eval (encode.encode parameter))) = answer.witness :=
    funext fun parameter =>
      (congrArg ENNReal.finite
        (Exact.Law.Continuous.Law.Scalar.toChurchValue_eval env answer.exhibit
          (encode.encode parameter))).trans (answer.realization parameter)
  rw [← same]
  exact finite_weight_measurable ((answer.exhibit.toChurchValue env).encoded_measurable)

/-- Assemble Bind-Int from the continuation's exact integral and the prefix's
exact integral of that same witness, retaining the free input.

The result computes the nonnegative integral of `integrand` against the
sequential program that first runs `program` and then runs `body` with its
result. `measurable` requires the final integrand to be measurable. `next`
computes its integral against the continuation at every pair of an original
parameter and an intermediate value. `initial` integrates that same function
against the first program while retaining the original parameter. The supplied
first-order carriers and `encoding` connect these parameters to the programs'
free variables. The returned scalar code is `initial.exhibit`'s, and both
premises already include their source-meaning and delivery proofs. The
iterated integral is taken on the result's carrier, which the proof names. -/
@[macro_inline, trust_claim] def bindIntegralAnswer
    {integrand : (Ch.Meaning.Space.Types.space ty).Carrier → ENNReal}
    (measurable : ENNRealMeasurable
      (Probability.QuasiBorel.Space.toMeasurable (Ch.Meaning.Space.Types.space ty)) integrand)
    (next : Exact.Encoded.IntegralAnswer (Space.product source firstType.space)
      (FirstOrderContext.cons firstType environment) body integrand
      (Encoding.extend firstType (inner := encoding)))
    (initial : ChurchRetainedIntegralAnswer source environment firstType program
      (fun pair => next.witness pair) encoding)
    (result : FirstOrder ty := by first | assumption | first_order) :
    Exact.Encoded.IntegralAnswer source environment (.bind program body) integrand encoding :=
  Exact.Integral.Kernel.atLaw (e := environment) (o := result) (encode := encoding.encode)
    (measurable := encoding.measurable)
    ⟨initial.exhibit, by
      let read := Exact.Integral.Kernel.toKernel result next measurable
      have witnessed : read.witness = next.witness :=
        Exact.Integral.Kernel.ofLaw_witness next measurable
      let bodyMeaning := law_meaning read
      have bodyLaw := (Core.Request.pullback_sat _ _ _ _).mp read.satisfaction
      rw [law_target_reading read bodyMeaning] at bodyLaw
      let firstMeaning := initial.meaning
      apply law_view_of (firstMeaning.bind bodyMeaning)
      refine ⟨initial.witness, ?_, initial.realization⟩
      intro parameter
      rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind firstMeaning bodyMeaning,
        Measure.lintegral_bind _ _
          (ENNRealMeasurable.comp measurable
            (Ch.Meaning.FirstOrder.Values.ofAtomic_measurable result))]
      refine (lintegral_congr _ fun value =>
        (bodyLaw (parameter, value)).trans (congrFun witnessed (parameter, value))).trans ?_
      exact initial.integral firstMeaning (integralWitness_measurable next) parameter⟩
    measurable

/-- `apply_rule intBind` asks for the continuation's exact integral and then
for the prefix integral indexed by that answer's witness. Holes are named
`next` and `initial`, so a script may fill them in the application.

This is the iterated-integral rule for the sequential composition of
`program` and `body`. The final nonnegative integrand must be measurable.
`next` gives its continuation integral at each original parameter and
intermediate value, and `initial` gives the first program's integral of that
parameter-dependent witness. `FirstOrder` supplies a measurable data carrier
for an intermediate result, and the encoding supplies the free-variable
environment. The conclusion delivers the prefix answer's scalar code with a
proof that it computes the whole composition's integral. -/
@[macro_inline, trust_claim] def intBind
    {integrand : (Ch.Meaning.Space.Types.space ty).Carrier → ENNReal}
    (firstType : FirstOrder first := by first | assumption | first_order)
    (measurable : ENNRealMeasurable
      (Probability.QuasiBorel.Space.toMeasurable (Ch.Meaning.Space.Types.space ty)) integrand)
    (next : Exact.Encoded.IntegralAnswer (Space.product source firstType.space)
      (FirstOrderContext.cons firstType environment) body integrand
      (Encoding.extend firstType (inner := encoding)))
    (initial : ChurchRetainedIntegralAnswer source environment firstType program
      (fun pair => next.witness pair) encoding)
    (result : FirstOrder ty := by first | assumption | first_order) :
    Exact.Encoded.IntegralAnswer source environment (.bind program body) integrand encoding :=
  bindIntegralAnswer measurable next initial result

end Integral

attribute [decompose bind integral] intBind

end RePPL.Inference.Weighted.Cells.BindRule
