module

public import RePPL.Inference.Exact.Encoded
public import Probability.Measure.Kernel.Product
meta import Trust.Claim

@[expose] public section

/-! Exact integration while retaining the request's free input in the result.

These are views of the existing integral request, rather than a new request
contract. The fixed integrand may read both the free input and the draw.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Encoded.Retained

open RePPL.Inference.Exact.Requests

open Probability.Measure Probability.Measure.Real Probability.Real
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- Every first-order view of a law family is an s-finite kernel, jointly in
its input. This is the same carrier comparison used by a source interpretation. -/
@[trust_claim] noncomputable def familyView_isSFinite (encoding : Encoding source environment)
    (law : Core.Law.LawFamily (Meaning.Space.Types.environment context)
      (Meaning.Space.Types.space ty)) :
    Kernel.IsSFinite
      (Plan.familyView source environment result encoding.encode encoding.measurable law) :=
  (Probability.QuasiBorel.SFinite.KernelView.isSFinite
      { standard := Meaning.FirstOrder.Values.context_standardBorel environment,
        encode := Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment,
        read := Meaning.Space.Comparison.toAtomic result,
        read_measurable := Meaning.FirstOrder.Values.toAtomic_measurable result }
      law).precomp
    encoding.encode encoding.measurable

/-- Read a program's law as a kernel that retains the input beside each
output. At parameter `a`, the original law is evaluated in `encoding.encode a`,
and each result `b` becomes `(a, b)` with the same weight. Thus an integrand on
the output pair can depend on both the parameter and the sampled value.
`environment` and `result` supply the first-order measurable interpretations,
and `encoding` carries the map and its measurability proof. The s-finiteness
needed by the kernel's `attach` operation is derived from the law family. -/
@[trust_claim] noncomputable def retainedFamilyView (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encoding : Encoding source environment) :
    Core.Law.LawFamily (Meaning.Space.Types.environment context) (Meaning.Space.Types.space ty) →
      Kernel source (Space.product source result.space) :=
  fun law =>
    (Plan.familyView source environment result encoding.encode encoding.measurable law).attach
      (familyView_isSFinite encoding law)

/-- An ordinary exact integral request pulled back through a retained-input
view. Its Church exhibit is a scalar over the free input, not over the draw. -/
noncomputable abbrev RetainedIntegralAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty) {grade : Grade}
    (program : Code context grade ty) (integrand : α × ty.denote base → ENNReal)
    (encoding : Encoding source environment) (delivery : Core.Request.Interface (α → ENNReal)) :=
  Core.Law.LawAnswer
    ((integralRequest delivery integrand).pullback
      (retainedFamilyView source environment result encoding))
    program

/-- An exact integral whose integrand can depend on both the input
parameter and the model's output, delivered as a pure λCh scalar. At input
`a`, the answer's scalar must equal the integral of `integrand (a, b)` over
outputs `b` of `program` in environment `encoding.encode a`.
`retainedFamilyView` makes `(a, b)` the output of an ordinary kernel integral
request. `environment` and `result` provide the first-order measurable
interpretations, and `encoding` carries a measurable parameter map. The scalar
is finite and nonnegative and depends only on the free input environment. -/
noncomputable abbrev ChurchRetainedIntegralAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty) {grade : Grade}
    (program : Code context grade ty) (integrand : α × ty.denote base → ENNReal)
    (encoding : Encoding source environment) :=
  RetainedIntegralAnswer source environment result program integrand encoding
    (Plan.churchScalarFamily environment encoding.encode)

/-- A retained-input request still certifies its source's interpretation. -/
@[trust_claim] theorem RetainedIntegralAnswer.meaning {grade : Grade}
    {program : Code context grade ty} {integrand : α × ty.denote base → ENNReal}
    {encoding : Encoding source environment} {delivery : Core.Request.Interface (α → ENNReal)}
    (answer : RetainedIntegralAnswer source environment result program integrand encoding
      delivery) : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program :=
  ⟨((Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation).choose⟩

/-- Reading the retained integral answer at any interpretation of its source
recovers the integral of the input-indexed slice. -/
@[trust_claim] theorem RetainedIntegralAnswer.integral {grade : Grade}
    {program : Code context grade ty} {integrand : α × ty.denote base → ENNReal}
    {encoding : Encoding source environment} {delivery : Core.Request.Interface (α → ENNReal)}
    (answer : RetainedIntegralAnswer source environment result program integrand encoding delivery)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (measurable : ENNRealMeasurable (Space.product source result.space) integrand) (input : α) :
    lintegral (meaning.kernel (encoding.encode input)) (fun value => integrand (input, value)) =
      answer.witness input := by
  have satisfied := answer.satisfaction input
  rw [answer.target_of (Core.Law.lawDenotation program meaning.safe)] at satisfied
  change lintegral ((retainedFamilyView source environment result encoding
    (Probability.QuasiBorel.Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty))
      (Meaning.Safe.Meaning.meaning program meaning.safe))) input) integrand = _ at satisfied
  rw [retainedFamilyView, Kernel.attach_apply, Plan.familyView_meaning, Kernel.precomp_apply,
    lintegral_map _ _ _ measurable] at satisfied
  exact satisfied

/-- A retained integral law and an independent executable realizer answer the
ordinary integral request at this view. The realizer remains an explicit hole. -/
@[macro_inline, trust_claim] def retainedIntegralAnswer {grade : Grade}
    {program : Code context grade ty} {integrand : α × ty.denote base → ENNReal}
    {encoding : Encoding source environment} {delivery : Core.Request.Interface (α → ENNReal)}
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (measurable : ENNRealMeasurable (Space.product source result.space) integrand)
    {value : α → ENNReal}
    (law : ∀ input,
      lintegral (meaning.kernel (encoding.encode input)) (fun point => integrand (input, point)) =
        value input)
    (implementation : Core.Request.Realizer delivery value) :
    RetainedIntegralAnswer source environment result program integrand encoding delivery where
  exhibit := implementation.exhibit
  holds := by
    refine ⟨_, value, Core.Law.lawDenotation program meaning.safe, ?_, implementation.realization⟩
    intro input
    change lintegral ((retainedFamilyView source environment result encoding
      (Probability.QuasiBorel.Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty))
        (Meaning.Safe.Meaning.meaning program meaning.safe))) input) integrand = _
    rw [retainedFamilyView, Kernel.attach_apply, Plan.familyView_meaning, Kernel.precomp_apply,
      lintegral_map _ _ _ measurable]
    exact law input

end RePPL.Inference.Exact.Encoded.Retained
