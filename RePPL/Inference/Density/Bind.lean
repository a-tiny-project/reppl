module

import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.Exact.Integral.Bind
public import RePPL.Inference.Density.SFiniteReference
public import Probability.Measure.Kernel.Density.Rules
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.BindRule

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open RePPL.Inference.Exact.Encoded.Retained RePPL.Inference.Exact.Plan
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Encoded
open RePPL.Inference.Density.SFiniteReference
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section Density

variable {α : Type} {source : Space α} {context : Ctx} {first ty : Ty}
  {environment : FirstOrderContext context} {firstType : FirstOrder first} {result : FirstOrder ty}
  {left right : Grade} {program : Code context left first} {body : Code (first :: context) right ty}
  {encoding : Encoding source environment}

/-- Query parameters select the original prefix environment without forgetting
the query in the retained result of its view. -/
@[reducible, trust_claim] def bindQueryEncoding (encoding : Encoding source environment) :
    Encoding (Space.product source result.space) environment :=
  ⟨fun pair => encoding.encode pair.1,
    MeasurableMap.comp encoding.measurable (Space.first_measurable source result.space)⟩

/-- Bind-D's prefix request is an ordinary integral on the retained law of P.
Its scalar code has the queried endpoint at the head of its Church context. -/
noncomputable abbrev BindDensityPrefix {reference : Kernel source result.space}
    (next : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source firstType.space)
      (FirstOrderContext.cons firstType environment) result right body
      (reference.precomp Prod.fst (Space.first_measurable source firstType.space))
      (Encoding.extend firstType (inner := encoding))) :=
  RetainedIntegralAnswer (Space.product source result.space) environment firstType program
    (fun pair => next.witness (pair.1.1, pair.2) pair.1.2)
    (bindQueryEncoding (encoding := encoding) (result := result))
    (Exact.Plan.churchScalarFamily (FirstOrderContext.cons result environment)
      (Encoding.extend result (inner := encoding)).encode)

/-- Assemble Bind-D by integrating the continuation's density over the prefix.
The common reference may depend on the free input, but not on the bound draw. -/
@[macro_inline, trust_claim] def bindDensityAnswer {reference : Kernel source result.space}
    (next : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source firstType.space)
      (FirstOrderContext.cons firstType environment) result right body
      (reference.precomp Prod.fst (Space.first_measurable source firstType.space))
      (Encoding.extend firstType (inner := encoding)))
    (initial : BindDensityPrefix (program := program) (encoding := encoding) next)
    [referenceFinite : Density.SFiniteReference.SFiniteKernel reference] :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result (Grade.join left right)
      (.bind program body) reference encoding where
  exhibit := initial.exhibit.toCode
  holds := by
    let bodyMeaning := law_meaning next
    have bodyLawAt := (Core.Request.pullback_sat _ _ _ _).mp next.satisfaction
    rw [law_target_reading next bodyMeaning] at bodyLawAt
    obtain ⟨densityMeasurable, reconstruct⟩ := bodyLawAt
    let firstMeaning := initial.meaning
    let firstLaw := encoding.read firstMeaning.kernel
    let firstFinite := firstMeaning.kernel_isSFinite.precomp encoding.encode encoding.measurable
    let bodyLaw := (Encoding.extend firstType (inner := encoding)).read bodyMeaning.kernel
    let marginal := Kernel.densityBind firstLaw firstFinite bodyLaw reference
      referenceFinite.sfinite next.witness densityMeasurable
      (fun parameter => Measure.ae_of_forall fun value => reconstruct (parameter, value))
    have bindLaw : ∀ parameter,
        (firstMeaning.bind bodyMeaning).kernel (encoding.encode parameter) =
          ((firstLaw.attach firstFinite).comp bodyLaw) parameter := by
      intro parameter
      apply Measure.ext
      intro set measurable
      rw [Kernel.comp_apply_measurable _ _ _ measurable, Kernel.attach_apply,
        lintegral_map _ _ _ (bodyLaw.measurable measurable),
        FirstOrderInterpretation.kernel_bind firstMeaning bodyMeaning,
        Measure.bind_apply _ _ measurable]
      rfl
    have lifted : ENNRealMeasurable
        (Space.product (Space.product source result.space) firstType.space)
        (fun pair => next.witness (pair.1.1, pair.2) pair.1.2) := by
      exact densityMeasurable.comp (Space.pair_measurable
        (Space.pair_measurable
          (MeasurableMap.comp (Space.first_measurable source result.space)
            (Space.first_measurable _ firstType.space))
          (Space.second_measurable _ firstType.space))
        (MeasurableMap.comp (Space.second_measurable source result.space)
          (Space.first_measurable _ firstType.space)))
    apply law_view_of (firstMeaning.bind bodyMeaning)
    refine ⟨marginal.density, ⟨marginal.density_measurable, fun parameter => ?_⟩, ?_⟩
    · rw [Kernel.precomp_apply, bindLaw]
      exact marginal.reconstruct parameter
    · apply (densityValueRealizer (⟨initial.exhibit, ?_⟩ : Core.Request.Realizer
        (Exact.Plan.churchDensityFamily environment result encoding.encode) marginal.density)).realization
      intro parameter point
      exact (initial.realization (parameter, point)).trans
        ((initial.integral firstMeaning lifted (parameter, point)).symm.trans
          (Kernel.densityBind_density firstLaw firstFinite bodyLaw reference referenceFinite.sfinite
            next.witness densityMeasurable _ parameter point).symm)

/-- `apply_rule densityBind` asks for a continuation density answer and its dependent
exact prefix integral. The common reference is s-finite jointly in its input,
as the marginal density law requires. Both requests are named holes. -/
@[macro_inline, trust_claim] def densityBind {reference : Kernel source result.space}
    (firstType : FirstOrder first := by first | assumption | first_order)
    (next : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source firstType.space)
      (FirstOrderContext.cons firstType environment) result right body
      (reference.precomp Prod.fst (Space.first_measurable source firstType.space))
      (Encoding.extend firstType (inner := encoding)))
    (initial : BindDensityPrefix (program := program) (encoding := encoding) next)
    [referenceFinite : Density.SFiniteReference.SFiniteKernel reference] :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result (Grade.join left right)
      (.bind program body) reference encoding :=
  bindDensityAnswer next initial

end Density

attribute [decompose bind density] densityBind

end RePPL.Inference.Weighted.Cells.BindRule
