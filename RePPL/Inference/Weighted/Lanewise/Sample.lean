module

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Density.Lanewise.Product
public import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Inference.Weighted.Lanewise
public meta import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim

@[expose] public section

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
  exhibit. Both answers are at the law (`Sampler.Law.exactSamplerAt`); the
  proof reads them on kernels, where `vmap_kernel_congr` is stated.
-/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Lanewise.Sample

open Density.Lanewise

open Probability.Measure Probability.Measure.Real Probability.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Inference.Density.Densities.Vmap RePPL.Inference.Exact.Plan

/-! ### The rule as an answer -/

section Answer

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- `vmapSample` at a safe reading of the body. -/
@[macro_inline, trust_claim] def vmapSample {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {body : (context, argument) ⊢ Prob ty}
    (bodyInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) result body)
    (lane : Exact.Encoded.SampleAnswer _ _ body
      (vmapEncoding argumentType valuesMeasurable measurable)) :
    Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt (Exact.Encoded.lawEncoding measurable)
        (.tensor shape ty))
      (.vmap values body) where
  exhibit :=
    let sampler : Code (argument :: context) .prob ty := lane.exhibit
    let program : Code context .prob (.tensor shape ty) := ch% vmap values fun entry => sampler
    program
  holds := by
    refine (Exact.Sampler.Law.toLaw (e := environment) (o := FirstOrder.tensor shape result)
      (encode := encode) (measurable := measurable) ⟨_, ?_⟩).holds
    let lane := Exact.Sampler.Law.toKernel result lane
    obtain ⟨same, _⟩ := lane.satisfaction
    obtain ⟨exhibitReading, exhibitLaw⟩ := lane.realization
    have valuesSafe : Meaning.Safe values Set.univ :=
      Meaning.Safe.of_pure valuesPure (region := Set.univ)
    let interpretation :=
      Product.vmapReading (environment := environment) argumentType valuesSafe bodyInterpretation
    let delivered :=
      Product.vmapReading (environment := environment) argumentType valuesSafe exhibitReading
    have lanes := exhibitLaw.trans (same.trans (law_target_reading lane bodyInterpretation))
    have equal : delivered.kernel.precomp encode measurable =
        interpretation.kernel.precomp encode measurable := by
      refine Kernel.ext fun parameter => ?_
      rw [Kernel.precomp_apply, Kernel.precomp_apply]
      exact Product.vmap_kernel_congr argumentType valuesPure delivered interpretation
        exhibitReading bodyInterpretation (encode parameter) fun index =>
          congrArg (fun kernel => Kernel.toFun kernel (parameter, index)) lanes
    refine law_view_of interpretation
      ⟨interpretation.kernel.precomp encode measurable,
        ⟨rfl, fun parameter => interpretation.kernel_isProbability (encode parameter)⟩, ?_⟩
    rw [← equal]
    exact Exact.Church.churchFamily_of delivered

end Answer

section Law

open Probability.QuasiBorel (Hom)

variable {context : Ctx} {shape : Shape} {argument ty : Ty}

/-- Exact sampling rule at `vmap` over any QBS encoding, argument type, and
result type (zero `FirstOrder` premises). -/
@[macro_inline, trust_claim] def vmapSampleAt {X : Core.Law.QSpace}
    {encode : Hom X (Types.environment context)} {values : context ⊢ argument^shape}
    (valuesSafe : Meaning.Safe values Set.univ := by safe)
    {body : Code (argument :: context) .prob ty}
    (lane : Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt (Weighted.Lanewise.laneEncoding valuesSafe encode) ty)
      body) :
    Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt encode (.tensor shape ty))
      (.vmap values body) where
  exhibit := .vmap values lane.exhibit
  holds := by
    let sampler : Code (argument :: context) .prob ty := lane.exhibit
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, satisfied, ⟨samplerSafe, rfl⟩⟩ := lane.holds
    have targetSafe : Meaning.Safe (.vmap values body) Set.univ :=
      Meaning.Safe.vmap valuesSafe (Meaning.Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    have exhibitSafe : Meaning.Safe (.vmap values sampler) Set.univ :=
      Meaning.Safe.vmap valuesSafe
        (Meaning.Safe.safe_restrict sampler (fun _ _ => trivial) samplerSafe)
    refine ⟨_, _, Core.Law.lawDenotation _ targetSafe, fun x => ?_, ⟨exhibitSafe, rfl⟩⟩
    let input := encode x
    have lanes : ∀ index,
        Tensor.vmapFactor (grade := .prob) (result := ty)
            (Meaning.Safe.Meaning.meaning values valuesSafe)
            (Meaning.Safe.Meaning.meaning sampler samplerSafe) index input =
          Tensor.vmapFactor (grade := .prob) (result := ty)
            (Meaning.Safe.Meaning.meaning values valuesSafe)
            (Meaning.Safe.Meaning.meaning body bodySafe) index input := fun index =>
      Probability.QuasiBorel.SFinite.ofProbability_injective (satisfied (x, index))
    show Monad.Laws.embed .prob (Types.space (.tensor shape ty))
        (Meaning.Safe.Meaning.meaning (.vmap values sampler) exhibitSafe input) =
      Monad.Laws.embed .prob (Types.space (.tensor shape ty))
        (Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input)
    congr 1
    rw [Meaning.Safe.Values.vmap_apply values sampler exhibitSafe valuesSafe samplerSafe input,
      Meaning.Safe.Values.vmap_apply values body targetSafe valuesSafe bodySafe input,
      Tensor.Laws.product_congr_at .prob shape _ _ lanes]

end Law

end RePPL.Inference.Weighted.Lanewise.Sample
