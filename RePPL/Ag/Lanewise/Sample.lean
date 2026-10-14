import RePPL.Ag.Lanewise.Product
import RePPL.Ag.Reflection.Standard
import Trust.Claim

/-! # Sampling a `vmap` lane by lane

A `vmap` runs its body once per lane, independently, so a sampler for it maps a
sampler for the body over the lanes. The delivered program stays a `vmap`: lane
`i` runs the body's sampler at the lane's entry of `values`, and the lanes'
draws form the tensor. Two lane samplers whose kernels agree at every lane make
`vmap`s whose kernels agree, so the rule needs nothing beyond the body's
sampler. `vmap_kernel_congr` states that at any first-order interpretations of
the programs, and the rule reads its delivered kernel from it.
`vmap_precomp_congr` states it for kernel-semantics meanings.

* `vmapSample` is the rule as an answer. A sampling answer for the body, asked
  at `vmapEncode`, the body's environment at each parameter and lane, gives the
  `vmap`'s sampling answer, whose exhibit is `vmap values` of the body's
  exhibit.

The same rule as a plan of the standard sampler fold is `sampleVmap`, proved
sound by `sampleVmap_sound`, in `RePPL/Ag/Reflection/Standard.lean`, and
`sampleHandlers` answers `vmap` with it.
-/

set_option autoImplicit false

namespace RePPL.Ag.Lanewise

open Problib.Measure Problib.Measure.Real Problib.Real
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous RePPL.Ag.Reflection

/-! ### The rule as an answer -/

section Answer

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The sampling rule as an answer: a sampler for the body at every parameter
and lane gives the `vmap`'s sampler, which maps the body's sampler over the
lanes. The lane answer's ledger is the rule's. -/
@[macro_inline, trust_claim] def vmapSample {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {body : (context, argument) ⊢ Prob ty}
    (bodyInterpretation : Nonempty (Interpretation (FirstOrderContext.cons argumentType environment)
      result body))
    (lane : ChurchSampleAnswer (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons argumentType environment) result
      (vmapEncode values encode (pure := valuesPure))
      (vmapEncode_measurable argumentType valuesMeasurable measurable) body) :
    ChurchSampleAnswer source environment (.tensor shape result) encode measurable
      (.vmap values body) where
  exhibit := (.vmap values lane.exhibit : context ⊢ Prob (.tensor shape ty))
  ledger := lane.ledger
  holds := by
    obtain ⟨same, _⟩ := lane.satisfaction
    obtain ⟨exhibitInterpretation, exhibitLaw⟩ := lane.realization
    let interpretation := Interpretation.vmap argumentType valuesMeasurable
      (chosen bodyInterpretation)
    obtain ⟨law, denotes, viewed⟩ :=
      lawFamilyDenotation source environment (.tensor shape result) encode measurable interpretation
    refine ⟨law, ⟦interpretation⟧.precomp encode measurable, denotes,
      ⟨viewed.symm, fun parameter => ?_⟩,
      ⟨Interpretation.vmap argumentType valuesMeasurable exhibitInterpretation, ?_⟩⟩
    · rw [viewed, Kernel.precomp_apply]
      exact interpretation.probability (encode parameter)
    · have lanes := exhibitLaw.trans (same.trans (law_target lane (chosen bodyInterpretation)))
      refine Kernel.ext fun parameter => ?_
      have law := vmap_kernel_congr argumentType valuesPure
        (.ofInterpretation (Interpretation.vmap argumentType valuesMeasurable exhibitInterpretation))
        (.ofInterpretation interpretation) (.ofInterpretation exhibitInterpretation)
        (.ofInterpretation (chosen bodyInterpretation)) (encode parameter) fun index => by
          rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
            HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
          exact congrArg (fun kernel => Kernel.toFun kernel (parameter, index)) lanes
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
        HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
      rw [Kernel.precomp_apply, Kernel.precomp_apply]
      exact law

end Answer

end RePPL.Ag.Lanewise
