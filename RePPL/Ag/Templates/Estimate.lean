import RePPL.Ag.Continuous.Estimate
import RePPL.Ag.Templates.Requests
import RePPL.Ag.Templates.Command
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ch.TypeNotation
import RePPL.Ag.Templates.Registry
import Trust.Claim

/-! Exact answers carried into the stochastic density requests.

Each embedding takes exact answers and delivers the same computation under a
weaker promise, so `derive` reaches a density estimate or a reciprocal sampler
through the exact rules wherever they apply. Both registered embeddings run at
priority 2000, above every rule that answers the new requests without an
exact density.

* `estimateOfDensity`: exact density code is an estimate of itself, with the
  same code and ledger. Its law at each point is the Dirac at the density.
* `reciprocalOfExact`: an exact sampler with exact density code is a
  reciprocal sampler. It pairs each draw with the reciprocal of its density,
  reading `1 / 0` as zero, as `Code.densityQuotientValue` reads `t / 0`.
* `pairedOfExact`: an exact sampler with exact density code, its draw
  returned with the density's value, is paired with that code read as a Dirac
  estimate (Problib's `paired_exact`). It is not registered.
* `unitReciprocal`: a probability program drawn at unit weight is a
  reciprocal sampler against its own law. It is not registered, because no
  goal fixes the reference it states.
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- The draw paired with the reciprocal of the density value read beneath it.
Church has no nonnegative division, so the reciprocal divides the real
readings and clamps once, and it reads `1 / 0` as zero. -/
def Code.reciprocalDraw {context : Ctx} {ty : Ty} :
    (context, ty, ℝ≥0) ⊢ Ty.product ty .nnreal :=
  .pair (.var (.tail .head))
    (.toNNReal (.realDiv (.nnrealToReal (.nnrat 1)) (.nnrealToReal (.var .head))))

/-- One reciprocal draw: run the sampler, read the density code at its draw,
and return the draw with the density's reciprocal. -/
def Code.reciprocalStep {context : Ctx} {ty : Ty} (sampler : context ⊢ Prob ty)
    (density : (context, ty) ⊢ Prob ℝ≥0) : context ⊢ Prob (Ty.product ty .nnreal) :=
  .bind sampler (.bind density (.ret Code.reciprocalDraw))

/-- The draw paired with the density value read beneath it. -/
def Code.pairedDraw {context : Ctx} {ty : Ty} :
    (context, ty, ℝ≥0) ⊢ Ty.product ty .nnreal :=
  .pair (.var (.tail .head)) (.var .head)

/-- One paired draw: run the sampler, read the density code at its draw, and
return the draw with the density's value. -/
def Code.pairedStep {context : Ctx} {ty : Ty} (sampler : context ⊢ Prob ty)
    (density : (context, ty) ⊢ Prob ℝ≥0) : context ⊢ Prob (Ty.product ty .nnreal) :=
  .bind sampler (.bind density (.ret Code.pairedDraw))

/-- The draw at unit weight. -/
def Code.unitDraw {context : Ctx} {ty : Ty} : (context, ty) ⊢ Ty.product ty .nnreal :=
  .pair (.var .head) (.nnrat 1)

@[trust_claim] theorem Code.reciprocalDraw_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Pure (Code.reciprocalDraw (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.reciprocalDraw, Phrase.admitted, Ty.total]

@[trust_claim] theorem Code.pairedDraw_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Pure (Code.pairedDraw (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.pairedDraw, Phrase.admitted, Ty.total]

@[trust_claim] theorem Code.unitDraw_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Pure (Code.unitDraw (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.unitDraw, Phrase.admitted]

namespace Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Inference (weightSpace)

/-- The returned pair is measurable in the density value and the draw. -/
@[trust_claim] theorem reciprocalDraw_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueMeasurable
      (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment))
      (.product result .nnreal) Code.reciprocalDraw (Code.reciprocalDraw_pure result.total) := by
  intro set
  let inner := FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment)
  exact ValueMeasurable.pair (ValueMeasurable.var inner (.tail .head))
    (ValueMeasurable.toNNReal (ValueMeasurable.realDiv
      (ValueMeasurable.nnrealToReal (ValueMeasurable.nnrat inner 1))
      (ValueMeasurable.nnrealToReal (ValueMeasurable.var inner .head))))

/-- The returned pair is measurable in the density value and the draw. -/
@[trust_claim] theorem pairedDraw_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueMeasurable
      (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment))
      (.product result .nnreal) Code.pairedDraw (Code.pairedDraw_pure result.total) := by
  intro set
  let inner := FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment)
  exact ValueMeasurable.pair (ValueMeasurable.var inner (.tail .head))
    (ValueMeasurable.var inner .head)

/-- The draw at unit weight is measurable in the draw. -/
@[trust_claim] theorem unitDraw_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons result environment)
      (.product result .nnreal) Code.unitDraw (Code.unitDraw_pure result.total) := by
  intro set
  let inner := FirstOrderContext.cons result environment
  exact ValueMeasurable.pair (ValueMeasurable.var inner .head) (ValueMeasurable.nnrat inner 1)

/-! ### The steps at a first-order interpretation -/

section FirstOrderSteps

open HigherOrder (FirstOrderInterpretation)

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty}

/-- The reciprocal step's kernel is the sampler's kernel pushed onto pairs by
the reciprocal of the value the density code reads at each draw, at any
first-order interpretations of the step, the sampler and the density code. -/
@[trust_claim] theorem reciprocalStep_kernel {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (delivered : FirstOrderInterpretation environment (.product result .nnreal)
      (Code.reciprocalStep sampler density))
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, densityMeaning.kernel (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    delivered.kernel input =
      (samplerMeaning.kernel input).map
        (fun point => (point, NNReal.div NNReal.one (weight point)))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (Problib.Inference.weight_inverse_measurable weightMeasurable)) := by
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment))
      (.product result .nnreal) (.ret Code.reciprocalDraw) :=
    ⟨show HigherOrder.Interpretable (Code.reciprocalDraw (context := context) (ty := ty)) from
      HigherOrder.Interpretable.of_pure (Code.reciprocalDraw_pure result.total)⟩
  refine (FirstOrderInterpretation.kernel_bind_apply result delivered input).trans ?_
  refine (congrArg (Measure.bind (samplerMeaning.kernel input))
    (Kernel.ext fun point => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_bind_point FirstOrder.nnreal _ densityMeaning returned
    (densityLaw point)).trans ?_
  refine (FirstOrderInterpretation.kernel_ret_eval (Code.reciprocalDraw_pure result.total)
    returned _).trans ?_
  change Measure.dirac _ (point, importanceWeightValue (base.nnrealLiteral 1) (weight point)) = _
  rw [importanceWeightValue_one]

/-- The paired step's kernel is the sampler's kernel pushed onto pairs by the
value the density code reads at each draw, at any first-order interpretations
of the step, the sampler and the density code. -/
@[trust_claim] theorem pairedStep_kernel {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (delivered : FirstOrderInterpretation environment (.product result .nnreal)
      (Code.pairedStep sampler density))
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, densityMeaning.kernel (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    delivered.kernel input =
      (samplerMeaning.kernel input).map (fun point => (point, weight point))
        (Space.pair_measurable (MeasurableMap.identity result.space) weightMeasurable) := by
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment))
      (.product result .nnreal) (.ret Code.pairedDraw) :=
    ⟨show HigherOrder.Interpretable (Code.pairedDraw (context := context) (ty := ty)) from
      HigherOrder.Interpretable.of_pure (Code.pairedDraw_pure result.total)⟩
  refine (FirstOrderInterpretation.kernel_bind_apply result delivered input).trans ?_
  refine (congrArg (Measure.bind (samplerMeaning.kernel input))
    (Kernel.ext fun point => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_bind_point FirstOrder.nnreal _ densityMeaning returned
    (densityLaw point)).trans ?_
  exact FirstOrderInterpretation.kernel_ret_eval (Code.pairedDraw_pure result.total) returned _

/-- The unit step's kernel is the sampler's kernel at weight one, at any
first-order interpretations of the step and of the sampler. -/
@[trust_claim] theorem unitStep_kernel {sampler : context ⊢ Prob ty}
    (delivered : FirstOrderInterpretation environment (.product result .nnreal)
      (.bind sampler (.ret Code.unitDraw)))
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (input : Env base context) :
    delivered.kernel input =
      (samplerMeaning.kernel input).map (fun point => (point, NNReal.one))
        (Problib.Inference.unit_weight_measurable result.space) := by
  refine (FirstOrderInterpretation.kernel_bind_apply result delivered input).trans ?_
  refine (congrArg (Measure.bind (samplerMeaning.kernel input))
    (Kernel.ext fun point => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval (Code.unitDraw_pure result.total)
    ⟨And.right delivered.interpretable⟩ _).trans ?_
  change Measure.dirac _ (point, base.nnrealLiteral 1) = _
  rw [show base.nnrealLiteral 1 = NNReal.one from NNReal.ofRat_one]

/-- The reciprocal step is first-order interpretable when its sampler and its
density code are. The returned pair is a fixed pure value. -/
@[trust_claim] theorem reciprocalStepFirstOrder {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      .nnreal density) :
    FirstOrderInterpretation environment (.product result .nnreal)
      (Code.reciprocalStep sampler density) :=
  samplerMeaning.bind (densityMeaning.bind
    ⟨show HigherOrder.Interpretable (Code.reciprocalDraw (context := context) (ty := ty)) from
      HigherOrder.Interpretable.of_pure (Code.reciprocalDraw_pure result.total)⟩)

/-- The paired step is first-order interpretable when its sampler and its
density code are. The returned pair is a fixed pure value. -/
@[trust_claim] theorem pairedStepFirstOrder {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      .nnreal density) :
    FirstOrderInterpretation environment (.product result .nnreal)
      (Code.pairedStep sampler density) :=
  samplerMeaning.bind (densityMeaning.bind
    ⟨show HigherOrder.Interpretable (Code.pairedDraw (context := context) (ty := ty)) from
      HigherOrder.Interpretable.of_pure (Code.pairedDraw_pure result.total)⟩)

/-- The unit step is first-order interpretable when its sampler is. -/
@[trust_claim] theorem unitStepFirstOrder {sampler : context ⊢ Prob ty}
    (samplerMeaning : FirstOrderInterpretation environment result sampler) :
    FirstOrderInterpretation environment (.product result .nnreal)
      (.bind sampler (.ret Code.unitDraw)) :=
  samplerMeaning.bind
    ⟨show HigherOrder.Interpretable (Code.unitDraw (context := context) (ty := ty)) from
      HigherOrder.Interpretable.of_pure (Code.unitDraw_pure result.total)⟩

/-- The reciprocal step read first-order from its sampler's and its density
code's readings has the sampler's kernel pushed onto pairs by the reciprocal of
the density value. -/
@[trust_claim] theorem reciprocalStep_delivers {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, densityMeaning.kernel (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    (reciprocalStepFirstOrder samplerMeaning densityMeaning).kernel input =
      (samplerMeaning.kernel input).map
        (fun point => (point, NNReal.div NNReal.one (weight point)))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (Problib.Inference.weight_inverse_measurable weightMeasurable)) :=
  reciprocalStep_kernel _ samplerMeaning densityMeaning densityLaw weightMeasurable

/-- The paired step read first-order from its sampler's and its density code's
readings has the sampler's kernel pushed onto pairs by the density value. -/
@[trust_claim] theorem pairedStep_delivers {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, densityMeaning.kernel (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    (pairedStepFirstOrder samplerMeaning densityMeaning).kernel input =
      (samplerMeaning.kernel input).map (fun point => (point, weight point))
        (Space.pair_measurable (MeasurableMap.identity result.space) weightMeasurable) :=
  pairedStep_kernel _ samplerMeaning densityMeaning densityLaw weightMeasurable

/-- The unit step read first-order from its sampler's reading has the
sampler's kernel at weight one. -/
@[trust_claim] theorem unitStep_delivers {sampler : context ⊢ Prob ty}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (input : Env base context) :
    (unitStepFirstOrder samplerMeaning).kernel input =
      (samplerMeaning.kernel input).map (fun point => (point, NNReal.one))
        (Problib.Inference.unit_weight_measurable result.space) :=
  unitStep_kernel _ samplerMeaning input

end FirstOrderSteps

namespace Interpretation

variable {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
  (result : FirstOrder ty)

/-- Interpret the reciprocal step from its sampler and its density code. -/
noncomputable def reciprocalStep {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Interpretation environment result sampler)
    (densityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal density) :
    Interpretation environment (.product result .nnreal) (Code.reciprocalStep sampler density) :=
  samplerInterpretation.bind
    (densityInterpretation.bind (ret _ (reciprocalDraw_measurable environment result)))

/-- Interpret the paired step from its sampler and its density code. -/
noncomputable def pairedStep {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Interpretation environment result sampler)
    (densityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal density) :
    Interpretation environment (.product result .nnreal) (Code.pairedStep sampler density) :=
  samplerInterpretation.bind
    (densityInterpretation.bind (ret _ (pairedDraw_measurable environment result)))

/-- Interpret the unit-weight draw from its sampler. -/
noncomputable def unitStep {sampler : context ⊢ Prob ty}
    (samplerInterpretation : Interpretation environment result sampler) :
    Interpretation environment (.product result .nnreal) (.bind sampler (.ret Code.unitDraw)) :=
  samplerInterpretation.bind (ret _ (unitDraw_measurable environment result))

variable {environment result}

/-- The reciprocal step's law is the sampler's law pushed onto pairs by the
reciprocal of the value the density code reads at each draw. -/
@[trust_claim] theorem reciprocalStep_law {sampler : context ⊢ Prob ty} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Interpretation environment result sampler)
    (densityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, ⟦densityInterpretation⟧ (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    ⟦reciprocalStep environment result samplerInterpretation densityInterpretation⟧ input =
      (⟦samplerInterpretation⟧ input).map
        (fun point => (point, NNReal.div NNReal.one (weight point)))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (Problib.Inference.weight_inverse_measurable weightMeasurable)) := by
  have law := reciprocalStep_kernel
    (.ofInterpretation (reciprocalStep environment result samplerInterpretation
      densityInterpretation))
    (.ofInterpretation samplerInterpretation) (.ofInterpretation densityInterpretation)
    (input := input) (weight := weight) (fun point => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact densityLaw point) weightMeasurable
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

/-- The paired step's law is the sampler's law pushed onto pairs by the value
the density code reads at each draw. -/
@[trust_claim] theorem pairedStep_law {sampler : context ⊢ Prob ty} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Interpretation environment result sampler)
    (densityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, ⟦densityInterpretation⟧ (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    ⟦pairedStep environment result samplerInterpretation densityInterpretation⟧ input =
      (⟦samplerInterpretation⟧ input).map (fun point => (point, weight point))
        (Space.pair_measurable (MeasurableMap.identity result.space) weightMeasurable) := by
  have law := pairedStep_kernel
    (.ofInterpretation (pairedStep environment result samplerInterpretation
      densityInterpretation))
    (.ofInterpretation samplerInterpretation) (.ofInterpretation densityInterpretation)
    (input := input) (weight := weight) (fun point => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact densityLaw point) weightMeasurable
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

/-- The unit step's law is the sampler's law at weight one. -/
@[trust_claim] theorem unitStep_law {sampler : context ⊢ Prob ty}
    (samplerInterpretation : Interpretation environment result sampler)
    (input : Env base context) :
    ⟦unitStep environment result samplerInterpretation⟧ input =
      (⟦samplerInterpretation⟧ input).map (fun point => (point, NNReal.one))
        (Problib.Inference.unit_weight_measurable result.space) := by
  have law := unitStep_kernel
    (.ofInterpretation (unitStep environment result samplerInterpretation))
    (.ofInterpretation samplerInterpretation) input
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

end Interpretation

end Semantics

end RePPL.Ch

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Ch Ch.Semantics
open RePPL.Ag.Continuous

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- Code whose law at every point is the Dirac at a weight that agrees with a
density is an unbiased estimate of that density. -/
@[trust_claim] theorem unbiasedDensity_of_code {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {code : (context, ty) ⊢ Prob ℝ≥0} {weight : α × ty.denote base → NNReal}
    {density : α → ty.denote base → ENNReal}
    (interpretation : Interpretation (FirstOrderContext.cons result environment) .nnreal code)
    (law : ∀ pair, ⟦interpretation⟧ (densityEncode encoding.encode pair) =
      Measure.dirac weightSpace (weight pair))
    (agreement : ∀ parameter value,
      ENNReal.finite (weight (parameter, value)) = density parameter value) :
    unbiasedDensity density (⟦interpretation⟧.precomp
      (Encoding.extend result (inner := encoding)).encode
      (Encoding.extend result (inner := encoding)).measurable) where
  probability := fun pair => interpretation.probability _
  mean_eq := fun pair => by
    rw [Kernel.precomp_apply]
    change lintegral (⟦interpretation⟧ (densityEncode encoding.encode pair)) _ = _
    rw [law pair, lintegral_dirac weightSpace _
      (finite_weight_measurable (MeasurableMap.identity weightSpace))]
    exact agreement pair.1 pair.2

/-- An exact density is an estimate of itself: the same code and ledger. Its
Dirac law has the density as its mean. -/
@[macro_inline, template Rank.qualifiedExact, trust_claim] def estimateOfDensity {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (density : Encoded.ChurchDensityCodeAnswer source environment result grade program reference
      encoding) :
    ChurchDensityEstimateAnswer source environment result grade program reference encoding where
  exhibit := density.exhibit
  ledger := density.ledger
  holds := by
    obtain ⟨weight, ⟨interpretation, law⟩, agreement⟩ := density.realization
    have satisfied := (Request.pullback_sat _ _ _ _).mp density.satisfaction
    exact ⟨density.target, _, density.denotation, ⟨density.witness, satisfied,
      unbiasedDensity_of_code (encoding := encoding) interpretation law agreement⟩,
      interpretation, rfl⟩

/-- An exact sampler with exact density code is a strict reciprocal sampler.
It pairs each draw with the reciprocal of its density and reads `1 / 0` as
zero. Its weighted draws are properly weighted for the reference restricted to
the density's support, the code's density is finite everywhere, and the drawn
point follows the program's law. -/
@[macro_inline, trust_claim] def strictReciprocalOfExact {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {program : context ⊢ Prob ty} {reference : Kernel source result.space}
    (sampler : Encoded.ChurchSampleAnswer source environment result program encoding)
    (density : Encoded.ChurchDensityCodeAnswer source environment result .prob program reference
      encoding) :
    ChurchStrictReciprocalAnswer source environment result program reference encoding where
  exhibit := Code.reciprocalStep sampler.exhibit density.exhibit
  ledger := sampler.ledger.append density.ledger
  holds := by
    obtain ⟨weight, ⟨densityInterpretation, densityLaw⟩, agreement⟩ := density.realization
    obtain ⟨samplerInterpretation, samplerKernel⟩ := sampler.realization
    obtain ⟨samplerExact, _⟩ := sampler.satisfaction
    have densitySatisfied := (Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [← Answer.target_eq sampler density] at densitySatisfied
    obtain ⟨densityMeasurable, isDensity⟩ := densitySatisfied
    let step := Interpretation.reciprocalStep environment result samplerInterpretation
      densityInterpretation
    have atParameter : ∀ parameter,
        ((reference parameter).AE (fun point => density.witness parameter point ≠ ENNReal.top) ∧
          ProperlyWeighted ((reference parameter).restrict fun point =>
              density.witness parameter point ≠ ENNReal.zero)
            ((⟦step⟧.precomp encoding.encode encoding.measurable) parameter)) ∧
        ((⟦step⟧.precomp encoding.encode encoding.measurable) parameter).map Prod.fst
          (Space.first_measurable result.space weightSpace) =
            (familyView source environment result encoding.encode encoding.measurable sampler.target) parameter := by
      intro parameter
      let weightAt := fun point => weight (parameter, point)
      have reads : density.witness parameter = fun point => ENNReal.finite (weightAt point) :=
        funext fun point => (agreement parameter point).symm
      have slice := Kernel.jointly_measurable_slice densityMeasurable parameter
      rw [reads] at slice
      have weightMeasurable : MeasurableMap result.space weightSpace weightAt :=
        nnreal_measurable slice
      have samplerAt : ⟦samplerInterpretation⟧ (encoding.encode parameter) =
          (familyView source environment result encoding.encode encoding.measurable sampler.target) parameter :=
        congrArg (fun kernel : Kernel source result.space => kernel parameter)
          (samplerKernel.trans samplerExact)
      have probability := samplerInterpretation.probability (encoding.encode parameter)
      rw [samplerAt] at probability
      have isDensityAt := isDensity parameter
      rw [reads] at isDensityAt
      rw [reads, finite_support weightAt, Kernel.precomp_apply,
        Interpretation.reciprocalStep_law samplerInterpretation densityInterpretation
          (input := encoding.encode parameter) (weight := weightAt)
          (fun point => densityLaw (parameter, point)) weightMeasurable, samplerAt]
      exact ⟨⟨finite_ae_of_code _ weightAt,
          properlyWeighted_reciprocal_of_exact probability weightMeasurable isDensityAt⟩,
        (strictReciprocal_of_exact probability weightMeasurable isDensityAt).marginal⟩
    exact ⟨sampler.target,
      ⟦step⟧.precomp encoding.encode encoding.measurable,
      sampler.denotation, ⟨⟨density.witness, ⟨densityMeasurable, isDensity⟩,
        fun parameter => (atParameter parameter).1⟩, fun parameter => (atParameter parameter).2⟩,
      ⟨step, rfl⟩⟩

/-- An exact sampler with exact density code is paired with that code. The
sampler's draw is returned with the density's value, and the code, read as a
Dirac estimate, is the estimator. At every parameter Problib's `paired_exact`
gives the joint equation. -/
@[macro_inline, trust_claim] def pairedOfExact {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {program : context ⊢ Prob ty} {reference : Kernel source result.space}
    (sampler : Encoded.ChurchSampleAnswer source environment result program encoding)
    (density : Encoded.ChurchDensityCodeAnswer source environment result .prob program reference
      encoding) :
    ChurchPairedAnswer source environment result program reference encoding where
  exhibit := (Code.pairedStep sampler.exhibit density.exhibit, density.exhibit)
  ledger := sampler.ledger.append density.ledger
  holds := by
    obtain ⟨weight, ⟨densityInterpretation, densityLaw⟩, agreement⟩ := density.realization
    obtain ⟨samplerInterpretation, samplerKernel⟩ := sampler.realization
    obtain ⟨samplerExact, _⟩ := sampler.satisfaction
    have densitySatisfied := (Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [← Answer.target_eq sampler density] at densitySatisfied
    obtain ⟨densityMeasurable, isDensity⟩ := densitySatisfied
    let step := Interpretation.pairedStep environment result samplerInterpretation
      densityInterpretation
    have finiteWeight : (fun pair => ENNReal.finite (weight pair)) =
        fun pair => density.witness pair.1 pair.2 :=
      funext fun pair => agreement pair.1 pair.2
    have weightMeasurable : MeasurableMap (Space.product source result.space) weightSpace weight :=
      nnreal_measurable (finiteWeight ▸ densityMeasurable)
    have estimator : ⟦densityInterpretation⟧.precomp
        (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable =
          Kernel.deterministic weight weightMeasurable :=
      Kernel.ext fun pair => densityLaw pair
    have joint : ∀ parameter,
        (⟦step⟧.precomp encoding.encode encoding.measurable) parameter =
          extendedTarget (reference parameter)
            ((Kernel.deterministic weight weightMeasurable).precomp
              (fun point => (parameter, point)) (Kernel.pair_left_measurable parameter))
            ((Kernel.IsSFinite.deterministic weight weightMeasurable).precomp _
              (Kernel.pair_left_measurable parameter)) Prod.snd := by
      intro parameter
      let weightAt := fun point => weight (parameter, point)
      have weightAtMeasurable : MeasurableMap result.space weightSpace weightAt :=
        weightMeasurable.comp (Kernel.pair_left_measurable parameter)
      have reads : density.witness parameter = fun point => ENNReal.finite (weightAt point) :=
        funext fun point => (agreement parameter point).symm
      have samplerAt : ⟦samplerInterpretation⟧ (encoding.encode parameter) =
          (familyView source environment result encoding.encode encoding.measurable sampler.target) parameter :=
        congrArg (fun kernel : Kernel source result.space => kernel parameter)
          (samplerKernel.trans samplerExact)
      have isDensityAt := isDensity parameter
      rw [reads] at isDensityAt
      rw [Kernel.precomp_apply,
        Interpretation.pairedStep_law samplerInterpretation densityInterpretation
          (input := encoding.encode parameter) (weight := weightAt)
          (fun point => densityLaw (parameter, point)) weightAtMeasurable, samplerAt]
      exact (paired_exact weightAtMeasurable isDensityAt).joint
    have unbiased : UnbiasedEstimate (fun pair => density.witness pair.1 pair.2)
        (Kernel.deterministic weight weightMeasurable) :=
      finiteWeight ▸ unbiased_deterministic weightMeasurable
    exact ⟨sampler.target,
      (⟦step⟧.precomp encoding.encode encoding.measurable,
        Kernel.deterministic weight weightMeasurable),
      sampler.denotation, ⟨density.witness, ⟨densityMeasurable, isDensity⟩,
        Kernel.IsSFinite.deterministic weight weightMeasurable, unbiased, joint⟩,
      ⟨step, rfl⟩, ⟨densityInterpretation, estimator⟩⟩

/-- An exact sampler with exact density code is a reciprocal sampler: the
strict one, forgetting the drawn point's law. -/
@[macro_inline, template Rank.qualifiedExact, trust_claim] def reciprocalOfExact {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {program : context ⊢ Prob ty} {reference : Kernel source result.space}
    (sampler : Encoded.ChurchSampleAnswer source environment result program encoding)
    (density : Encoded.ChurchDensityCodeAnswer source environment result .prob program reference
      encoding) :
    ChurchReciprocalAnswer source environment result .prob program reference encoding where
  exhibit := Code.reciprocalStep sampler.exhibit density.exhibit
  ledger := sampler.ledger.append density.ledger
  holds := (strictReciprocalOfExact sampler density).weak.holds

/-- A probability program drawn at unit weight is a reciprocal sampler against
its own law: its density there is one, so the restriction to the density's
support is the whole law. `importance` reads its proposal this way. -/
@[macro_inline, trust_claim] def unitReciprocal {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {program : context ⊢ Prob ty}
    (sampler : Encoded.ChurchSampleAnswer source environment result program encoding)
    (meaning : Nonempty (Interpretation environment result program)) :
    ChurchReciprocalAnswer source environment result .prob program
      (encoding.read ⟦chosen meaning⟧) encoding where
  exhibit := .bind sampler.exhibit (.ret Code.unitDraw)
  ledger := sampler.ledger
  holds := by
    obtain ⟨samplerInterpretation, samplerKernel⟩ := sampler.realization
    obtain ⟨samplerExact, _⟩ := sampler.satisfaction
    let step := Interpretation.unitStep environment result samplerInterpretation
    have lawAt : ∀ parameter,
        familyView source environment result encoding.encode encoding.measurable sampler.target
          parameter = ⟦chosen meaning⟧ (encoding.encode parameter) :=
      law_target_apply sampler (chosen meaning)
    apply law_holds_of (chosen meaning)
    refine ⟨⟦step⟧.precomp encoding.encode encoding.measurable, ⟨fun _ _ => ENNReal.one,
        ⟨ENNRealMeasurable.constant _ _, fun parameter => ?_⟩, fun parameter => ?_⟩,
      ⟨step, rfl⟩⟩
    · change ⟦chosen meaning⟧ (encoding.encode parameter) =
        Measure.withDensity (⟦chosen meaning⟧ (encoding.encode parameter)) fun _ => ENNReal.one
      rw [Measure.withDensity_one]
    · refine ⟨Measure.ae_of_forall fun _ top => (nomatch top), ?_⟩
      have whole : (fun _ : ty.denote base => ENNReal.one ≠ ENNReal.zero) = Set.univ :=
        funext fun _ => propext ⟨fun _ => True.intro,
          fun _ equal => NNReal.one_ne_zero (ENNReal.finite.inj equal)⟩
      have samplerAt : ⟦samplerInterpretation⟧ (encoding.encode parameter) =
          ⟦chosen meaning⟧ (encoding.encode parameter) :=
        (congrArg (fun kernel : Kernel source result.space => kernel parameter)
          (samplerKernel.trans samplerExact)).trans (lawAt parameter)
      change ProperlyWeighted ((⟦chosen meaning⟧ (encoding.encode parameter)).restrict _)
        (⟦step⟧ (encoding.encode parameter))
      rw [whole, Measure.restrict_univ, Interpretation.unitStep_law, samplerAt]
      exact properlyWeighted_unitWeight ((chosen meaning).probability _)

end RePPL.Ag.Templates
