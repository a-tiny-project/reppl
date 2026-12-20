module
public import RePPL.Api
public meta import RePPL.Inference.Core.Rules
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Ch.Meaning.Measurable.WeightQuotient
public import RePPL.Inference.Weighted.Estimate
public import RePPL.Inference.Weighted.Estimators.Ratio
public import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Inference.Weighted.Answer
import RePPL.Inference.Density.Template
public import RePPL.Inference.Exact.Deterministic
import RePPL.Inference.Core.Rules
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Exact answers carried into the stochastic density requests.

Each embedding takes exact answers and delivers the same computation under a
weaker promise, so `derive` reaches a density estimate or a reciprocal sampler
through the exact rules wherever they apply. Both registered embeddings run at
priority 2000, above every rule that answers the new requests without an
exact density.

* `estimateOfDensity`: exact density code is an estimate of itself, with the
  same code. Its law at each point is the Dirac at the density.
* `reciprocalOfExact`: an exact sampler with exact density code is a
  reciprocal sampler. It pairs each draw with the reciprocal of its density,
  reading `1 / 0` as zero, as `Code.densityQuotientValue` reads `t / 0`.
* `pairedOfExact`: an exact sampler with exact density code, its draw
  returned with the density's value, is paired with that code read as a Dirac
  estimate (Probability's `paired_exact`). It is not registered.
* `unitReciprocal`: a probability program drawn at unit weight is a
  reciprocal sampler against its own law. It is not registered, because no
  goal fixes the reference it states.
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- The draw paired with the reciprocal of the density value read beneath it.
The reciprocal is `1 / g`, as `Code.weightQuotient`. It returns `0` at `g = 0`, and the
template claims nothing there: `g` is the sampler's own density at its draw,
whose zero set is null under the sampler. -/
def Syntax.Core.Code.reciprocalDraw {context : Ctx} {ty : Type.Ty} :
    (context, ty, ℝ≥0) ⊢ Type.Ty.product ty (.real .nonneg) :=
  let reciprocal : (context, ty, ℝ≥0) ⊢ ℝ≥0 :=
    Code.weightQuotient (ch% 1) Binding.Renaming.id (ch% point, density ⊢ density)
  ch% point, density ⊢ (point, reciprocal)

/-- One reciprocal draw: run the sampler, read the density code at its draw,
and return the draw with the density's reciprocal. -/
def Syntax.Core.Code.reciprocalStep {context : Ctx} {ty : Type.Ty} (sampler : context ⊢ Prob ty)
    (density : (context, ty) ⊢ Prob ℝ≥0) : context ⊢ Prob (Type.Ty.product ty (.real .nonneg)) :=
  ch% do
    let point ← sampler
    let weight ← density
    return Code.reciprocalDraw

/-- The draw paired with the density value read beneath it. -/
def Syntax.Core.Code.pairedDraw {context : Ctx} {ty : Type.Ty} :
    (context, ty, ℝ≥0) ⊢ Type.Ty.product ty (.real .nonneg) :=
  ch% point, density ⊢ (point, density)

/-- One paired draw: run the sampler, read the density code at its draw, and
return the draw with the density's value. -/
def Syntax.Core.Code.pairedStep {context : Ctx} {ty : Type.Ty} (sampler : context ⊢ Prob ty)
    (density : (context, ty) ⊢ Prob ℝ≥0) : context ⊢ Prob (Type.Ty.product ty (.real .nonneg)) :=
  ch% do
    let point ← sampler
    let weight ← density
    return Code.pairedDraw

/-- The draw at unit weight. -/
def Syntax.Core.Code.unitDraw {context : Ctx} {ty : Type.Ty} :
    (context, ty) ⊢ Type.Ty.product ty (.real .nonneg) :=
  ch% point ⊢ (point, 1)

@[trust_claim] theorem Syntax.Core.Code.reciprocalDraw_pure {context : Ctx} {ty : Type.Ty}
    (total : ty.total = true) : Pure (Code.reciprocalDraw (context := context) (ty := ty)) := by
  have quotient : Pure (Code.weightQuotient (context := (.real .nonneg) :: ty :: context)
    (.rat .nonneg ⟨1, by decide⟩) Binding.Renaming.id (.var .head)) :=
    Code.weightQuotient_pure rfl rfl
  change Phrase.admitted _ = true
  simp_all [Code.reciprocalDraw, Phrase.admitted]

@[trust_claim] theorem Syntax.Core.Code.pairedDraw_pure {context : Ctx} {ty : Type.Ty}
    (total : ty.total = true) : Pure (Code.pairedDraw (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.pairedDraw, Phrase.admitted, Type.Ty.total]

@[trust_claim] theorem Syntax.Core.Code.unitDraw_pure {context : Ctx} {ty : Type.Ty}
    (total : ty.total = true) : Pure (Code.unitDraw (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.unitDraw, Phrase.admitted]

@[trust_claim] theorem Syntax.Core.Code.reciprocalDraw_safe {context : Ctx} {ty : Type.Ty} :
    Meaning.Safe (Code.reciprocalDraw (context := context) (ty := ty))
      Probability.Measure.Set.univ :=
  Meaning.Safe.pair (Meaning.Safe.var (.tail .head))
    (RePPL.Inference.Weighted.Estimators.Ratio.weightQuotient_safe
      (Meaning.Safe.literal _ _) (Meaning.Safe.var .head))

@[trust_claim] theorem Syntax.Core.Code.pairedDraw_safe {context : Ctx} {ty : Type.Ty} :
    Meaning.Safe (Code.pairedDraw (context := context) (ty := ty))
      Probability.Measure.Set.univ :=
  Meaning.Safe.pair (Meaning.Safe.var (.tail .head)) (Meaning.Safe.var .head)

@[trust_claim] theorem Syntax.Core.Code.unitDraw_safe {context : Ctx} {ty : Type.Ty} :
    Meaning.Safe (Code.unitDraw (context := context) (ty := ty))
      Probability.Measure.Set.univ :=
  Meaning.Safe.pair (Meaning.Safe.var .head) (Meaning.Safe.literal _ _)

end RePPL.Ch

namespace RePPL.Inference.Weighted.Estimators.Estimate

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
/-- The draw at unit weight is measurable in the draw. -/
@[trust_claim] theorem unitDraw_measurable {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (environment : Ch.Carrier.Space.FirstOrderContext context) (result : Ch.Syntax.FirstOrder ty) :
    Ch.Meaning.Space.ValueMeasurable (Ch.Carrier.Space.FirstOrderContext.cons result environment)
      (.product result (.real .nonneg)) Ch.Syntax.Core.Code.unitDraw
      (Ch.Syntax.Core.Code.unitDraw_pure result.total) := by
  intro set
  let inner := Ch.Carrier.Space.FirstOrderContext.cons result environment
  exact Ch.Meaning.Space.ValueMeasurable.pair (Ch.Meaning.Space.ValueMeasurable.var inner .head)
    (Ch.Meaning.Space.ValueMeasurable.literal inner (.real .nonneg) ⟨1, by decide⟩)

/-! ### The steps at a first-order interpretation -/

section FirstOrderSteps

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
  {environment : Ch.Carrier.Space.FirstOrderContext context} {result : Ch.Syntax.FirstOrder ty}

/-- The reciprocal step has a first-order reading when its sampler and its
density code do. The returned pair is a fixed pure value. -/
@[trust_claim] theorem reciprocalStepFirstOrder {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) density) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Ch.Syntax.Core.Code.reciprocalStep sampler density) :=
  samplerMeaning.bind (densityMeaning.bind
    (FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.reciprocalDraw_pure result.total)))

/-- The paired step has a first-order reading when its sampler and its
density code do. The returned pair is a fixed pure value. -/
@[trust_claim] theorem pairedStepFirstOrder {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) density) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Ch.Syntax.Core.Code.pairedStep sampler density) :=
  samplerMeaning.bind (densityMeaning.bind
    (FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.pairedDraw_pure result.total)))

/-- The unit step has a first-order reading when its sampler does. -/
@[trust_claim] theorem unitStepFirstOrder {sampler : context ⊢ Prob ty}
    (samplerMeaning : FirstOrderInterpretation environment result sampler) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (.bind sampler (.ret Ch.Syntax.Core.Code.unitDraw)) :=
  samplerMeaning.bind
    (FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.unitDraw_pure result.total))

/-- The reciprocal step read first-order from its sampler's and its density
code's readings has the sampler's kernel pushed onto pairs by the reciprocal of
the density value. -/
@[trust_claim] theorem reciprocalStep_delivers {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) density)
    {input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context}
    {weight : ty.denote Ch.Carrier.Base.base → NNReal}
    (densityLaw : ∀ point,
      densityMeaning.kernel (point, input) =
        Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) (weight point))
    (weightMeasurable : MeasurableMap result.space nonnegativeBorel weight) :
    ((reciprocalStepFirstOrder samplerMeaning densityMeaning).kernel) input =
      (samplerMeaning.kernel input).map (fun point => (point, NNReal.div NNReal.one (weight point)))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (Probability.Inference.weight_inverse_measurable weightMeasurable)) := by
  have scalarMeasurable : MeasurableMap result.space (Ch.Carrier.Space.realSpace .nonneg)
      (fun point => NNReal.div NNReal.one (weight point)) := by
    exact Probability.Inference.weight_inverse_measurable weightMeasurable
  have rawLaw : (reciprocalStepFirstOrder samplerMeaning densityMeaning).kernel input =
      (samplerMeaning.kernel input).map (fun point => (point, NNReal.div NNReal.one (weight point)))
        (Space.pair_measurable (MeasurableMap.identity result.space) scalarMeasurable) := by
    have returned : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (.real .nonneg)
          (Ch.Carrier.Space.FirstOrderContext.cons result environment))
        (.product result (.real .nonneg)) (.ret Ch.Syntax.Core.Code.reciprocalDraw) :=
      FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.reciprocalDraw_pure result.total)
    refine (FirstOrderInterpretation.kernel_bind_apply result (reciprocalStepFirstOrder
        samplerMeaning densityMeaning)
        (densityMeaning.bind returned) input).trans
      ?_
    refine (congrArg (Measure.bind (samplerMeaning.kernel input))
        (Kernel.ext fun point => ?_)).trans
      (Measure.bind_deterministic _ _ _)
    rw [Kernel.precomp_apply]
    rw [Kernel.deterministic_apply]
    refine (FirstOrderInterpretation.kernel_bind_point (Ch.Syntax.FirstOrder.real .nonneg) _
        densityMeaning returned (densityLaw point)).trans
      ?_
    refine (FirstOrderInterpretation.kernel_ret_eval
        (Ch.Syntax.Core.Code.reciprocalDraw_pure result.total) returned _).trans
      ?_
    have quotientPure : Ch.Syntax.Core.Pure (Ch.Syntax.Core.Code.weightQuotient
      (context := (.real .nonneg) :: ty :: context) (.rat .nonneg ⟨1,
          by decide⟩) Ch.Syntax.Binding.Renaming.id (.var .head)) :=
      Ch.Syntax.Core.Code.weightQuotient_pure rfl rfl
    simp only [Ch.Syntax.Core.Code.reciprocalDraw, phrase_eval, Ch.Syntax.Core.Var.get]
    change Measure.dirac _ (point, (Ch.Syntax.Core.Code.weightQuotient (.rat .nonneg ⟨1, by decide⟩) Ch.Syntax.Binding.Renaming.id (.var .head)).eval Ch.Carrier.Base.base
      quotientPure (weight point, point, input)) = _
    rw [Ch.Syntax.Core.Code.weightQuotient_eval _ _ _ _ rfl rfl, Ch.Syntax.Binding.Renaming.eval_id]
    simp only [phrase_eval, Ch.Syntax.Core.Var.get]
    change Measure.dirac _ (point, Probability.Real.NNReal.ofReal
      (Probability.Real.Construction.Dedekind.div (Probability.Real.NNReal.toReal (NNReal.ofRat 1 (by decide)))
        (Probability.Real.NNReal.toReal (weight point)))) = _
    rw [show NNReal.ofRat 1 (by decide) = NNReal.one from Probability.Real.NNReal.ofRat_one]
    exact congrArg (fun quotient => Measure.dirac _ (point, quotient))
      (Probability.Real.NNReal.ofReal_toReal (NNReal.div NNReal.one (weight point)))
  exact rawLaw

/-- The paired step read first-order from its sampler's and its density code's
readings has the sampler's kernel pushed onto pairs by the density value. -/
@[trust_claim] theorem pairedStep_delivers {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (densityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) density)
    {input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context}
    {weight : ty.denote Ch.Carrier.Base.base → NNReal}
    (densityLaw : ∀ point,
      densityMeaning.kernel (point, input) =
        Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) (weight point))
    (weightMeasurable : MeasurableMap result.space nonnegativeBorel weight) :
    ((pairedStepFirstOrder samplerMeaning densityMeaning).kernel) input =
      (samplerMeaning.kernel input).map (fun point => (point, weight point))
        (Space.pair_measurable (MeasurableMap.identity result.space) weightMeasurable) := by
  have scalarMeasurable : MeasurableMap result.space (Ch.Carrier.Space.realSpace .nonneg)
      weight := by exact weightMeasurable
  have rawLaw : (pairedStepFirstOrder samplerMeaning densityMeaning).kernel input =
      (samplerMeaning.kernel input).map (fun point => (point, weight point))
        (Space.pair_measurable (MeasurableMap.identity result.space) scalarMeasurable) := by
    have returned : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (.real .nonneg)
          (Ch.Carrier.Space.FirstOrderContext.cons result environment))
        (.product result (.real .nonneg)) (.ret Ch.Syntax.Core.Code.pairedDraw) :=
      FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.pairedDraw_pure result.total)
    refine (FirstOrderInterpretation.kernel_bind_apply result (pairedStepFirstOrder samplerMeaning
        densityMeaning)
        (densityMeaning.bind returned) input).trans
      ?_
    refine (congrArg (Measure.bind (samplerMeaning.kernel input))
        (Kernel.ext fun point => ?_)).trans
      (Measure.bind_deterministic _ _ _)
    rw [Kernel.precomp_apply]
    rw [Kernel.deterministic_apply]
    refine (FirstOrderInterpretation.kernel_bind_point (Ch.Syntax.FirstOrder.real .nonneg) _
        densityMeaning returned (densityLaw point)).trans
      ?_
    exact (FirstOrderInterpretation.kernel_ret_eval
        (Ch.Syntax.Core.Code.pairedDraw_pure result.total) returned _).trans
      (by simp only [Ch.Syntax.Core.Code.pairedDraw, phrase_eval, Ch.Syntax.Core.Var.get] <;> rfl)
  exact rawLaw

/-- The unit step read first-order from its sampler's reading has the
sampler's kernel at weight one. -/
@[trust_claim] theorem unitStep_delivers {sampler : context ⊢ Prob ty}
    (samplerMeaning : FirstOrderInterpretation environment result sampler)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context) :
    ((unitStepFirstOrder samplerMeaning).kernel) input =
      (samplerMeaning.kernel input).map (fun point => (point, NNReal.one))
        (Probability.Inference.unit_weight_measurable result.space) := by
  have rawLaw : (unitStepFirstOrder samplerMeaning).kernel input =
      (samplerMeaning.kernel input).map (fun point => (point, NNReal.one))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant result.space (Ch.Carrier.Space.realSpace .nonneg)
            NNReal.one)) := by
    refine (FirstOrderInterpretation.kernel_bind_apply result (unitStepFirstOrder samplerMeaning)
        (FirstOrderInterpretation.ret
          (e := Ch.Carrier.Space.FirstOrderContext.cons result environment)
          (o := .product result (.real .nonneg)) (Ch.Syntax.Core.Code.unitDraw_pure result.total))
        input).trans
      ?_
    refine (congrArg (Measure.bind (samplerMeaning.kernel input))
        (Kernel.ext fun point => ?_)).trans
      (Measure.bind_deterministic _ _ _)
    rw [Kernel.precomp_apply]
    rw [Kernel.deterministic_apply]
    refine (FirstOrderInterpretation.kernel_ret_eval
        (Ch.Syntax.Core.Code.unitDraw_pure result.total)
        (FirstOrderInterpretation.ret
          (e := Ch.Carrier.Space.FirstOrderContext.cons result environment)
          (o := .product result (.real .nonneg)) (Ch.Syntax.Core.Code.unitDraw_pure result.total))
        _).trans
      ?_
    simp only [Ch.Syntax.Core.Code.unitDraw, phrase_eval, Ch.Syntax.Core.Var.get]
    change Measure.dirac _ (point, NNReal.ofRat 1 (by decide)) = _
    rw [show NNReal.ofRat 1 (by decide) = NNReal.one from NNReal.ofRat_one]
  exact rawLaw

end FirstOrderSteps

end RePPL.Inference.Weighted.Estimators.Estimate

namespace RePPL.Ch

end RePPL.Ch

namespace RePPL.Inference.Weighted.Estimators.Estimate

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open RePPL.Inference.Weighted.Estimate RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Encoded

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- Code whose law at every point is the Dirac at a weight that agrees with a
density is an unbiased estimate of that density. -/
@[trust_claim] theorem unbiasedDensity_of_code {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment}
    {code : (context, ty) ⊢ Prob ℝ≥0} {weight : α × ty.denote base → NNReal}
    {density : α → ty.denote base → ENNReal}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) code)
    (law : ∀ pair,
      interpretation.kernel (densityEncode encoding.encode pair) =
        Measure.dirac (realSpace .nonneg) (weight pair))
    (agreement : ∀ parameter value,
      ENNReal.finite (weight (parameter, value)) = density parameter value) :
    unbiasedDensity density
      ((interpretation.kernel).precomp (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable) where
  probability := fun pair => (interpretation.kernel_isProbability _)
  mean_eq := fun pair => by
    rw [Kernel.precomp_apply]
    change lintegral ((interpretation.kernel (densityEncode encoding.encode pair))) _ = _
    rw [law pair]
    exact (lintegral_dirac _ _
        (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel))).trans
      (agreement pair.1 pair.2)

/-- Exact-to-unbiased lifting rule (`DensityEstimate program reference`):
treats a deterministic exact `Density program reference` exhibit as a
zero-variance unbiased density estimator without changing its λCh code.

Requires one `Density program reference` (`ChurchDensityCodeAnswer`) premise
and discharges `unbiasedDensity` automatically via the Dirac law of the exact
density code.

Surface usage: applied automatically by `derive` at highest rank whenever a
`DensityEstimate` subrequest (such as the premise of `importance` or
`estimateJoint`) admits an exact density, or invoked via
`apply_rule estimateOfDensity`. -/
@[api rules, macro_inline, conversion Core.Rules.Rank.qualifiedExact, trust_claim] def estimateOfDensity
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {grade : Grade} {program : Code context grade ty}
    {reference : Kernel source result.space}
    (density : Exact.Encoded.ChurchDensityCodeAnswer source environment result grade program reference
      encoding) :
    ChurchDensityEstimateAnswer source environment result grade program reference encoding where
  exhibit := density.exhibit
  holds := by
    obtain ⟨weight, ⟨interpretation, law⟩, agreement⟩ := density.realization
    have satisfied := (Core.Request.pullback_sat _ _ _ _).mp density.satisfaction
    exact ⟨density.target, _, density.denotation,
      ⟨density.witness, satisfied,
        unbiasedDensity_of_code (encoding := encoding) interpretation law agreement⟩,
      ⟨interpretation, rfl⟩⟩

/-- An exact sampler with exact density code is a strict reciprocal sampler.
It pairs each draw with the reciprocal of its density and reads `1 / 0` as
zero. Its weighted draws are properly weighted for the reference restricted to
the density's support, the code's density is finite everywhere, and the drawn
point follows the program's law. -/
@[macro_inline, trust_claim] def strictReciprocalOfExact {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {program : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (sampler : Exact.Encoded.SampleAnswer source environment program encoding)
    (density : Exact.Encoded.ChurchDensityCodeAnswer source environment result .prob program reference
      encoding) :
    ChurchStrictReciprocalAnswer source environment result program reference encoding where
  exhibit := Code.reciprocalStep sampler.exhibit density.exhibit
  holds := by
    let sampler := Exact.Sampler.Law.toKernel result sampler
    obtain ⟨weight, ⟨densityInterpretation, densityLaw⟩, agreement⟩ := density.realization
    obtain ⟨samplerInterpretation, samplerKernel⟩ := sampler.realization
    obtain ⟨samplerExact, _⟩ := sampler.satisfaction
    have densitySatisfied := (Core.Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [← Core.Answer.target_eq sampler density] at densitySatisfied
    obtain ⟨densityMeasurable, isDensity⟩ := densitySatisfied
    let step := reciprocalStepFirstOrder samplerInterpretation densityInterpretation
    have atParameter : ∀ parameter,
        ((reference parameter).AE (fun point => density.witness parameter point ≠ ENNReal.top) ∧
            ProperlyWeighted
              ((reference parameter).restrict fun point =>
                density.witness parameter point ≠ ENNReal.zero)
              (((step.kernel).precomp encoding.encode encoding.measurable) parameter)) ∧
          (((step.kernel).precomp encoding.encode encoding.measurable) parameter).map Prod.fst
              (Space.first_measurable result.space nonnegativeBorel) =
            (familyView source environment result encoding.encode encoding.measurable
                sampler.target)
              parameter := by
      intro parameter
      let weightAt := fun point => weight (parameter, point)
      have reads : density.witness parameter = fun point => ENNReal.finite (weightAt point) :=
        funext fun point => (agreement parameter point).symm
      have slice := Kernel.jointly_measurable_slice densityMeasurable parameter
      rw [reads] at slice
      have weightMeasurable : MeasurableMap result.space nonnegativeBorel weightAt :=
        nnreal_measurable slice
      have samplerAt : samplerInterpretation.kernel (encoding.encode parameter) =
          (familyView source environment result encoding.encode encoding.measurable sampler.target)
            parameter :=
        congrArg (fun kernel : Kernel source result.space => kernel parameter)
          (samplerKernel.trans samplerExact)
      have probability := samplerInterpretation.kernel_isProbability (encoding.encode parameter)
      rw [samplerAt] at probability
      have isDensityAt := isDensity parameter
      rw [reads] at isDensityAt
      rw [reads, finite_support weightAt, Kernel.precomp_apply,
        reciprocalStep_delivers samplerInterpretation densityInterpretation
          (input := encoding.encode parameter) (weight := weightAt)
          (fun point => densityLaw (parameter, point)) weightMeasurable,
        samplerAt]
      exact ⟨⟨finite_ae_of_code _ weightAt,
          properlyWeighted_reciprocal_of_exact probability weightMeasurable isDensityAt⟩,
        (strictReciprocal_of_exact probability weightMeasurable isDensityAt).marginal⟩
    exact ⟨sampler.target, (step.kernel).precomp encoding.encode encoding.measurable,
      sampler.denotation,
      ⟨⟨density.witness, ⟨densityMeasurable, isDensity⟩,
          fun parameter => (atParameter parameter).1⟩,
        fun parameter => (atParameter parameter).2⟩,
      ⟨step, rfl⟩⟩

/-- An exact sampler with exact density code is paired with that code. The
sampler's draw is returned with the density's value, and the code, read as a
Dirac estimate, is the estimator. At every parameter Probability's `paired_exact`
gives the joint equation. -/
@[macro_inline, trust_claim] def pairedOfExact {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {program : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (sampler : Exact.Encoded.SampleAnswer source environment program encoding)
    (density : Exact.Encoded.ChurchDensityCodeAnswer source environment result .prob program reference
      encoding) : ChurchPairedAnswer source environment result program reference encoding where
  exhibit := (Code.pairedStep sampler.exhibit density.exhibit, density.exhibit)
  holds := by
    let sampler := Exact.Sampler.Law.toKernel result sampler
    obtain ⟨weight, ⟨densityInterpretation, densityLaw⟩, agreement⟩ := density.realization
    obtain ⟨samplerInterpretation, samplerKernel⟩ := sampler.realization
    obtain ⟨samplerExact, _⟩ := sampler.satisfaction
    have densitySatisfied := (Core.Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [← Core.Answer.target_eq sampler density] at densitySatisfied
    obtain ⟨densityMeasurable, isDensity⟩ := densitySatisfied
    let step := pairedStepFirstOrder samplerInterpretation densityInterpretation
    have finiteWeight : (fun pair => ENNReal.finite (weight pair)) =
        fun pair => density.witness pair.1 pair.2 := funext fun pair => agreement pair.1 pair.2
    have weightMeasurable : MeasurableMap (Space.product source result.space) nonnegativeBorel
        weight := nnreal_measurable (finiteWeight ▸ densityMeasurable)
    have estimator : (densityInterpretation.kernel).precomp
          (Encoding.extend result (inner := encoding)).encode
          (Encoding.extend result (inner := encoding)).measurable =
        Kernel.deterministic weight weightMeasurable := Kernel.ext fun pair => by
      rw [Kernel.precomp_apply, densityLaw pair]
      rfl
    have joint : ∀ parameter,
        ((step.kernel).precomp encoding.encode encoding.measurable) parameter =
          extendedTarget (reference parameter)
            ((Kernel.deterministic weight weightMeasurable).precomp
              (fun point => (parameter, point)) (Kernel.pair_left_measurable parameter))
            ((Kernel.IsSFinite.deterministic weight weightMeasurable).precomp _
              (Kernel.pair_left_measurable parameter))
            Prod.snd := by
      intro parameter
      let weightAt := fun point => weight (parameter, point)
      have weightAtMeasurable : MeasurableMap result.space nonnegativeBorel weightAt :=
        weightMeasurable.comp (Kernel.pair_left_measurable parameter)
      have reads : density.witness parameter = fun point => ENNReal.finite (weightAt point) :=
        funext fun point => (agreement parameter point).symm
      have samplerAt : samplerInterpretation.kernel (encoding.encode parameter) =
          (familyView source environment result encoding.encode encoding.measurable sampler.target)
            parameter :=
        congrArg (fun kernel : Kernel source result.space => kernel parameter)
          (samplerKernel.trans samplerExact)
      have isDensityAt := isDensity parameter
      rw [reads] at isDensityAt
      rw [Kernel.precomp_apply,
        pairedStep_delivers samplerInterpretation densityInterpretation
          (input := encoding.encode parameter) (weight := weightAt)
          (fun point => densityLaw (parameter, point)) weightAtMeasurable,
        samplerAt]
      exact (paired_exact weightAtMeasurable isDensityAt).joint
    have unbiased : UnbiasedEstimate (fun pair => density.witness pair.1 pair.2)
        (Kernel.deterministic weight weightMeasurable) :=
      finiteWeight ▸ unbiased_deterministic weightMeasurable
    exact ⟨sampler.target,
      ((step.kernel).precomp encoding.encode encoding.measurable,
        Kernel.deterministic weight weightMeasurable),
      sampler.denotation,
      ⟨density.witness, ⟨densityMeasurable, isDensity⟩,
        Kernel.IsSFinite.deterministic weight weightMeasurable, unbiased, joint⟩,
      ⟨step, rfl⟩, ⟨densityInterpretation, estimator⟩⟩

/-- Exact reciprocal-sampler rule (`ReciprocalSampler program reference`):
draws `x` from an exact sampler of a `Prob` program, evaluates its exact
density `d(x)` against `reference`, and returns `(x, 1 / d(x))` (treating
`1 / 0` as `0`), yielding draws properly weighted for `reference` restricted to
the positive-density support.

Produces two subrequest obligations (`ExactSampler program` and
`Density program reference`), and discharges finite almost-everywhere density
and proper weighting over `{d ≠ 0}`.

Surface usage: selected automatically by `derive` on
`request r : ReciprocalSampler p ν`, or invoked via
`apply_rule reciprocalOfExact`. -/
@[api rules, macro_inline, conversion Core.Rules.Rank.qualifiedExact, trust_claim] def reciprocalOfExact
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {program : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (sampler : Exact.Encoded.SampleAnswer source environment program encoding)
    (density : Exact.Encoded.ChurchDensityCodeAnswer source environment result .prob program reference
      encoding) :
    ChurchReciprocalAnswer source environment result .prob program reference encoding where
  exhibit := Code.reciprocalStep sampler.exhibit density.exhibit
  holds := (strictReciprocalOfExact sampler density).weak.holds

/-- A probability program drawn at unit weight is a reciprocal sampler against
its own law: its density there is one, so the restriction to the density's
support is the whole law. `importance` reads its proposal this way. -/
@[macro_inline, trust_claim] def unitReciprocal {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {program : context ⊢ Prob ty}
    (sampler : Exact.Encoded.SampleAnswer source environment program encoding)
    (safe : Meaning.Safe program Set.univ) :
    ChurchReciprocalAnswer source environment result .prob program
      (encoding.read (⟨safe⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
        program).kernel)
      encoding where
  exhibit :=
    let draw : context ⊢ Prob ty := sampler.exhibit
    (ch% do
      let point ← draw
      return Code.unitDraw : context ⊢ Prob (Ty.product ty (.real .nonneg)))
  holds := by
    let sampler := Exact.Sampler.Law.toKernel result sampler
    let meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program :=
      ⟨safe⟩
    obtain ⟨samplerInterpretation, samplerKernel⟩ := sampler.realization
    obtain ⟨samplerExact, _⟩ := sampler.satisfaction
    let step := unitStepFirstOrder samplerInterpretation
    have lawAt : ∀ parameter,
        familyView source environment result encoding.encode encoding.measurable sampler.target
            parameter = meaning.kernel (encoding.encode parameter) :=
      law_target_reading_apply sampler meaning
    apply law_view_of meaning
    refine ⟨(step.kernel).precomp encoding.encode encoding.measurable,
      ⟨fun _ _ => ENNReal.one, ⟨ENNRealMeasurable.constant _ _, fun parameter => ?_⟩,
        fun parameter => ?_⟩,
      ⟨step, rfl⟩⟩
    · change meaning.kernel (encoding.encode parameter) =
        Measure.withDensity (meaning.kernel (encoding.encode parameter)) fun _ => ENNReal.one
      rw [Measure.withDensity_one]
    · refine ⟨Measure.ae_of_forall fun _ top => (nomatch top), ?_⟩
      have whole : (fun _ : ty.denote base => ENNReal.one ≠ ENNReal.zero) = Set.univ :=
        funext fun _ =>
          propext
            ⟨fun _ => True.intro, fun _ equal => NNReal.one_ne_zero (ENNReal.finite.inj equal)⟩
      have samplerAt : samplerInterpretation.kernel (encoding.encode parameter) =
          meaning.kernel (encoding.encode parameter) :=
        (congrArg (fun kernel : Kernel source result.space => kernel parameter)
            (samplerKernel.trans samplerExact)).trans
          (lawAt parameter)
      change ProperlyWeighted ((meaning.kernel (encoding.encode parameter)).restrict _)
        ((step.kernel) (encoding.encode parameter))
      rw [whole, Measure.restrict_univ, unitStep_delivers samplerInterpretation, samplerAt]
      exact properlyWeighted_unitWeight (meaning.kernel_isProbability _)

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- Exact-to-unbiased density-estimate lifting at arbitrary QBS encoding and
result type. -/
@[macro_inline, conversion Core.Rules.Rank.qualifiedExact, trust_claim] def estimateOfDensityAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade} {program : Code context grade ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (density : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) program) :
    Core.Law.LawAnswer (Weighted.Estimate.densityEstimateAt encode ty reference) program where
  exhibit := density.exhibit
  holds := by
    obtain ⟨target, densityWitness, denotes, sat, codeSafe, realized⟩ := density.holds
    let densityW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := densityWitness
    let estimator : Hom (QuasiBorel.Space.product (space ty) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning density.exhibit codeSafe)
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)
    refine ⟨target, estimator, denotes, ⟨densityW, sat, fun x value => ?_⟩, codeSafe, fun _ _ => rfl⟩
    obtain ⟨w, hLaw, hFin⟩ := realized x value
    change Measure.lintegral (meaning density.exhibit codeSafe (value, encode x)).val.val
        ENNReal.finite = densityW (value, x)
    rw [hLaw]
    change Measure.lintegral (Measure.dirac (space (.real .nonneg)).toMeasurable w) ENNReal.finite = _
    exact (Measure.lintegral_dirac _ _ (SFinite.weight_measurable finiteWeight)).trans hFin

/-- Exact sampler + exact density code yield a strict reciprocal sampler at
arbitrary QBS encoding and result type (including higher-order types). -/
@[macro_inline, trust_claim] def strictReciprocalOfExactAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {program : context ⊢ Prob ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (sampler : Core.Law.LawAnswer (Exact.Sampler.Law.exactSamplerAt encode ty) program)
    (density : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) program) :
    Core.Law.LawAnswer (Weighted.Estimate.strictReciprocalAt encode ty reference) program where
  exhibit := Code.reciprocalStep sampler.exhibit density.exhibit
  holds := by
    obtain ⟨samplerTarget, samplerWitness, samplerDen, samplerSat, samplerSafe, samplerReal⟩ :=
      sampler.holds
    let samplerW : Core.Law.LawFamily (environment context) (space ty) := samplerWitness
    obtain ⟨densityTarget, densityWitness, densityDen, densitySat, densitySafe, densityReal⟩ :=
      density.holds
    let densityW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := densityWitness
    have hSameTarget : densityTarget = samplerTarget :=
      (Core.Law.churchLawSubject context .prob ty).functional densityDen samplerDen
    rw [hSameTarget] at densitySat
    let innerStep : Code (ty :: context) .prob (.product ty (.real .nonneg)) :=
      .bind density.exhibit (.ret Code.reciprocalDraw)
    let innerStepSafe : Safe innerStep Measure.Set.univ :=
      Safe.bind densitySafe (Safe.ret Code.reciprocalDraw_safe)
    let stepSafe : Safe (Code.reciprocalStep sampler.exhibit density.exhibit) Measure.Set.univ :=
      Safe.bind samplerSafe innerStepSafe
    let oneLit : Val (.real .nonneg :: ty :: context) (.real .nonneg) :=
      Phrase.literal (LiteralForm.real .nonneg) ⟨1, by decide⟩
    let recipVal : Val (.real .nonneg :: ty :: context) (.real .nonneg) :=
      Code.weightQuotient oneLit Syntax.Binding.Renaming.id (.var .head)
    let recipValSafe : Safe recipVal Measure.Set.univ :=
      Ratio.weightQuotient_safe (Safe.literal _ _) (Safe.var .head)
    let invCode : Code (ty :: context) .prob (.real .nonneg) :=
      .bind density.exhibit (.ret recipVal)
    let invCodeSafe : Safe invCode Measure.Set.univ :=
      Safe.bind densitySafe (Safe.ret recipValSafe)
    let invEstimator : Hom (QuasiBorel.Space.product (space ty) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning invCode invCodeSafe)
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)
    let invMean : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Weighted.Estimate.estimatorMean invEstimator
    have hInvMean : ∀ x y w,
        meaning density.exhibit densitySafe (y, encode x) =
          Laws.unit .prob (space (.real .nonneg)) w →
        invMean (y, x) = ENNReal.finite (NNReal.div NNReal.one w) := by
      intro x y w hLaw
      rw [Weighted.Estimate.estimatorMean_apply]
      have hInvLaw : meaning invCode invCodeSafe (y, encode x) =
          Laws.unit .prob (space (.real .nonneg)) (NNReal.div NNReal.one w) := by
        apply Laws.embed_injective .prob (space (.real .nonneg))
        erw [bind_embed_everywhere density.exhibit (.ret recipVal) invCodeSafe densitySafe
            (Safe.ret recipValSafe) (y, encode x),
          hLaw, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        change Laws.embed .prob (space (.real .nonneg))
            (meaning (.ret recipVal) (Safe.ret recipValSafe) (w, y, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of recipVal (Safe.ret recipValSafe) recipValSafe
            (w, y, encode x),
          Ratio.weightQuotient_meaning oneLit Syntax.Binding.Renaming.id (.var .head)
            recipValSafe (Safe.literal _ _) (Safe.var .head) (w, y, encode x) (w, y, encode x)
            (fun _ => rfl),
          Safe.Rules.literal_apply,
          Safe.Values.var_apply (context := .real .nonneg :: ty :: context) .head (Safe.var .head)
            (w, y, encode x)]
        have hOne : Ch.Meaning.Space.Values.literalPoint (LiteralForm.real (place := .top) .nonneg)
            ⟨1, by decide⟩ = NNReal.one := NNReal.ofRat_one
        rw [hOne]
        rfl
      change Measure.lintegral (meaning invCode invCodeSafe (y, encode x)).val.val ENNReal.finite = _
      rw [hInvLaw]
      exact Measure.lintegral_dirac _ _ (SFinite.weight_measurable finiteWeight)
    have hStepAt : ∀ x,
        Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning (Code.reciprocalStep sampler.exhibit density.exhibit) stepSafe (encode x)) =
          SFinite.bind
            (Laws.embed .prob (space ty) (meaning sampler.exhibit samplerSafe (encode x)))
            (Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
              (Hom.comp (meaning innerStep innerStepSafe)
                (QuasiBorel.Space.pair (Hom.identity (space ty))
                  (Hom.constant (space ty) (environment context) (encode x))))) :=
      fun x => by
        erw [bind_embed_everywhere sampler.exhibit innerStep stepSafe samplerSafe innerStepSafe
          (encode x)]
    have hInnerAt : ∀ x y w,
        meaning density.exhibit densitySafe (y, encode x) =
          Laws.unit .prob (space (.real .nonneg)) w →
        Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning innerStep innerStepSafe (y, encode x)) =
          SFinite.pure (space (.product ty (.real .nonneg))) (y, NNReal.div NNReal.one w) := by
      intro x y w hLaw
      erw [bind_embed_everywhere density.exhibit (.ret Code.reciprocalDraw) innerStepSafe
          densitySafe (Safe.ret Code.reciprocalDraw_safe) (y, encode x),
        hLaw, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
      change Laws.embed .prob (space (.product ty (.real .nonneg)))
          (meaning (.ret Code.reciprocalDraw) (Safe.ret Code.reciprocalDraw_safe) (w, y, encode x)) = _
      rw [Safe.Rules.ret_everywhere_of Code.reciprocalDraw (Safe.ret Code.reciprocalDraw_safe)
          Code.reciprocalDraw_safe (w, y, encode x),
        Ch.Meaning.Space.Laws.embed_unit]
      apply congrArg (SFinite.pure (space (.product ty (.real .nonneg))))
      unfold Code.reciprocalDraw
      erw [Safe.Rules.pair_apply _ _ Code.reciprocalDraw_safe (Safe.var (.tail .head)) recipValSafe]
      refine Prod.ext ?_ ?_
      · rw [Safe.Values.var_apply (context := .real .nonneg :: ty :: context) (.tail .head)
          (Safe.var (.tail .head)) (w, y, encode x)]
        rfl
      · rw [Ratio.weightQuotient_meaning oneLit Syntax.Binding.Renaming.id (.var .head)
            recipValSafe (Safe.literal _ _) (Safe.var .head) (w, y, encode x) (w, y, encode x)
            (fun _ => rfl),
          Safe.Rules.literal_apply,
          Safe.Values.var_apply (context := .real .nonneg :: ty :: context) .head (Safe.var .head)
            (w, y, encode x)]
        have hOne : Ch.Meaning.Space.Values.literalPoint (LiteralForm.real (place := .top) .nonneg)
            ⟨1, by decide⟩ = NNReal.one := NNReal.ofRat_one
        rw [hOne]
        rfl
    have hSamplerLaw : ∀ x,
        Laws.embed .prob (space ty) (meaning sampler.exhibit samplerSafe (encode x)) =
          samplerTarget (encode x) := by
      intro x
      have hW : samplerW (encode x) = samplerTarget (encode x) := samplerSat x
      rw [← hW]
      exact (congrArg (fun f => f (encode x)) samplerReal).symm
    refine ⟨samplerTarget, Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
        (meaning (Code.reciprocalStep sampler.exhibit density.exhibit) stepSafe),
      samplerDen, ⟨⟨densityW, densitySat, fun x => ⟨?_, ?_⟩⟩, fun x => ?_⟩, ⟨stepSafe, rfl⟩⟩
    · refine Measure.ae_of_forall fun y hTop => ?_
      obtain ⟨w, _, hFin⟩ := densityReal x y
      change densityW (y, x) = ENNReal.top at hTop
      rw [← hFin] at hTop
      exact nomatch hTop
    · have hWeightedLane :
          SFinite.bind
              (Laws.embed .prob (space (.product ty (.real .nonneg)))
                (meaning (Code.reciprocalStep sampler.exhibit density.exhibit) stepSafe (encode x)))
              (SFinite.weightedLane (space ty)) =
            SFinite.weight (Density.Law.sectionWeight invMean x)
              (SFinite.weight (Density.Law.sectionWeight densityW x) (reference x)) := by
        rw [hStepAt x, SFinite.bind_assoc, ← densitySat x, ← hSamplerLaw x, SFinite.weight_apply]
        refine congrArg (SFinite.bind _) (Hom.ext fun y => ?_)
        obtain ⟨w, hLaw, _⟩ := densityReal x y
        change SFinite.bind
            (Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning innerStep innerStepSafe (y, encode x)))
            (SFinite.weightedLane (space ty)) =
          SFinite.weightedPoint (space ty) (invMean (y, x), y)
        rw [hInnerAt x y w hLaw, SFinite.pure_bind, hInvMean x y w hLaw]
        rfl
      change (SFinite.bind
          (Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning (Code.reciprocalStep sampler.exhibit density.exhibit) stepSafe (encode x)))
          (SFinite.weightedLane (space ty))).val = _
      rw [hWeightedLane, SFinite.weight_weight, SFinite.weight_val]
      let supp : (space ty).Carrier → Prop := fun y => Density.Law.sectionWeight densityW x y ≠ ENNReal.zero
      have hSuppMeas : (space ty).toMeasurable.Measurable supp :=
        (space ty).toMeasurable.complement
          ((SFinite.weight_measurable (Density.Law.sectionWeight densityW x)).eq_set
            (ENNRealMeasurable.constant _ ENNReal.zero))
      apply Measure.ext
      intro region hRegion
      rw [Measure.withDensity_apply _ _ @hRegion, Measure.restrict_apply _ _ @hRegion]
      have hIntegrand :
          (fun y => (Hom.comp SFinite.weightMul
              (QuasiBorel.Space.pair (Density.Law.sectionWeight densityW x)
                (Density.Law.sectionWeight invMean x))) y) =
            Measure.ennrealIndicator supp (fun _ => ENNReal.one) := by
        classical
        funext y
        obtain ⟨w, hLaw, hFin⟩ := densityReal x y
        change ENNReal.mul (densityW (y, x)) (invMean (y, x)) = _
        rw [← hFin, hInvMean x y w hLaw, ENNReal.finite_mul_finite]
        by_cases hZero : w = NNReal.zero
        · have hNotSupp : ¬ supp y := fun hNe =>
            hNe (by change densityW (y, x) = ENNReal.zero; rw [← hFin, hZero]; rfl)
          simp only [Measure.ennrealIndicator, Measure.ennrealPiecewise, ite_eq_right hNotSupp,
            hZero, NNReal.zero_mul]
          rfl
        · have hInSupp : supp y := fun hEq =>
            hZero (ENNReal.finite.inj (hFin.trans hEq))
          simp only [Measure.ennrealIndicator, Measure.ennrealPiecewise, ite_eq_left hInSupp]
          rw [NNReal.mul_div_cancel NNReal.one hZero]
          rfl
      change Measure.lintegral ((reference x).val.restrict region)
          (fun y => (Hom.comp SFinite.weightMul
              (QuasiBorel.Space.pair (Density.Law.sectionWeight densityW x)
                (Density.Law.sectionWeight invMean x))) y) = _
      rw [hIntegrand, Measure.lintegral_indicator _ _ @hSuppMeas, Measure.lintegral_const,
        ENNReal.one_mul, Measure.restrict_apply_univ, Measure.restrict_apply _ _ @hSuppMeas]
      have hComm : Measure.Set.inter supp region = Measure.Set.inter region supp :=
        Measure.Set.ext fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      rw [hComm]
    · change SFinite.map (QuasiBorel.Space.first (space ty) (space (.real .nonneg)))
          (Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning (Code.reciprocalStep sampler.exhibit density.exhibit) stepSafe (encode x))) = _
      rw [hStepAt x, SFinite.map_bind, ← hSamplerLaw x]
      have hId : Hom.comp (SFinite.map (QuasiBorel.Space.first (space ty) (space (.real .nonneg))))
          (Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
            (Hom.comp (meaning innerStep innerStepSafe)
              (QuasiBorel.Space.pair (Hom.identity (space ty))
                (Hom.constant (space ty) (environment context) (encode x))))) =
          SFinite.unit (space ty) := by
        apply Hom.ext
        intro y
        obtain ⟨w, hLaw, _⟩ := densityReal x y
        change SFinite.map (QuasiBorel.Space.first (space ty) (space (.real .nonneg)))
            (Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning innerStep innerStepSafe (y, encode x))) =
          SFinite.pure (space ty) y
        rw [hInnerAt x y w hLaw, SFinite.map_pure]
        rfl
      rw [hId, SFinite.bind_unit]

/-- Exact sampler + exact density code yield a reciprocal sampler at arbitrary
QBS encoding and result type. -/
@[macro_inline, conversion Core.Rules.Rank.qualifiedExact, trust_claim] def reciprocalOfExactAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {program : context ⊢ Prob ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (sampler : Core.Law.LawAnswer (Exact.Sampler.Law.exactSamplerAt encode ty) program)
    (density : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) program) :
    Core.Law.LawAnswer (Weighted.Estimate.reciprocalAt encode ty reference) program :=
  Weighted.Estimate.strictReciprocalAt_weak (strictReciprocalOfExactAt sampler density)

/-- A probability program drawn at unit weight is a reciprocal sampler against
its own QBS law at arbitrary encoding and result type. -/
@[macro_inline, trust_claim] def unitReciprocalAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {program : context ⊢ Prob ty}
    (sampler : Core.Law.LawAnswer (Exact.Sampler.Law.exactSamplerAt encode ty) program)
    (safe : Safe program Measure.Set.univ) :
    Core.Law.LawAnswer
      (Weighted.Estimate.reciprocalAt encode ty fun x =>
        Laws.embed .prob (space ty) (meaning program safe (encode x)))
      program where
  exhibit := .bind sampler.exhibit (.ret Code.unitDraw)
  holds := by
    obtain ⟨samplerTarget, samplerWitness, samplerDen, samplerSat, samplerSafe, samplerReal⟩ :=
      sampler.holds
    let samplerW : Core.Law.LawFamily (environment context) (space ty) := samplerWitness
    have hSameTarget : samplerTarget = Hom.comp (Laws.embed .prob (space ty)) (meaning program safe) :=
      (Core.Law.churchLawSubject context .prob ty).functional samplerDen
        (Core.Law.lawDenotation program safe)
    let stepSafe : Safe (.bind sampler.exhibit (.ret Code.unitDraw)) Measure.Set.univ :=
      Safe.bind samplerSafe (Safe.ret Code.unitDraw_safe)
    let oneDensity : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.constant _ SFinite.weightSpace ENNReal.one
    refine ⟨Hom.comp (Laws.embed .prob (space ty)) (meaning program safe),
      Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
        (meaning (.bind sampler.exhibit (.ret Code.unitDraw)) stepSafe),
      Core.Law.lawDenotation program safe,
      ⟨oneDensity, fun x => ?_, fun x => ⟨(Measure.ae_of_forall fun _ top => nomatch top), ?_⟩⟩,
      ⟨stepSafe, rfl⟩⟩
    · change Laws.embed .prob (space ty) (meaning program safe (encode x)) =
        SFinite.weight (Hom.constant (space ty) SFinite.weightSpace ENNReal.one)
          (Laws.embed .prob (space ty) (meaning program safe (encode x)))
      rw [SFinite.weight_const, SFinite.scale_one]
    · have hWhole : (fun y : (space ty).Carrier =>
          Density.Law.sectionWeight oneDensity x y ≠ ENNReal.zero) = Measure.Set.univ :=
        funext fun _ => propext
          ⟨fun _ => True.intro, fun _ eq => NNReal.one_ne_zero (ENNReal.finite.inj eq)⟩
      rw [hWhole, Measure.restrict_univ]
      apply congrArg Subtype.val
      change SFinite.bind
          (Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning (.bind sampler.exhibit (.ret Code.unitDraw)) stepSafe (encode x)))
          (SFinite.weightedLane (space ty)) = _
      erw [bind_embed_everywhere sampler.exhibit (.ret Code.unitDraw) stepSafe samplerSafe
          (Safe.ret Code.unitDraw_safe) (encode x),
        SFinite.bind_assoc]
      have hUnit :
          Hom.comp (SFinite.extend (SFinite.weightedLane (space ty)))
            (Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
              (Hom.comp (meaning (.ret Code.unitDraw) (Safe.ret Code.unitDraw_safe))
                (QuasiBorel.Space.pair (Hom.identity (space ty))
                  (Hom.constant (space ty) (environment context) (encode x))))) =
          SFinite.unit (space ty) := by
        apply Hom.ext
        intro y
        change SFinite.bind
            (Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning (.ret Code.unitDraw) (Safe.ret Code.unitDraw_safe) (y, encode x)))
            (SFinite.weightedLane (space ty)) =
          SFinite.pure (space ty) y
        rw [Safe.Rules.ret_everywhere_of Code.unitDraw (Safe.ret Code.unitDraw_safe)
            Code.unitDraw_safe (y, encode x),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        unfold Code.unitDraw
        erw [Safe.Rules.pair_apply _ _ Code.unitDraw_safe (Safe.var .head) (Safe.literal _ _),
          Safe.Values.var_apply (context := ty :: context) .head (Safe.var .head) (y, encode x),
          Safe.Rules.literal_apply]
        have hOne : Ch.Meaning.Space.Values.literalPoint (LiteralForm.real (place := .top) .nonneg)
            ⟨1, by decide⟩ = NNReal.one := NNReal.ofRat_one
        change SFinite.scale (space ty) (ENNReal.finite _, SFinite.pure (space ty) y) = _
        rw [hOne]
        exact SFinite.scale_one (SFinite.pure (space ty) y)
      erw [hUnit, SFinite.bind_unit]
      have hSatX : samplerW (encode x) = samplerTarget (encode x) := samplerSat x
      exact ((congrArg (fun f => f (encode x)) samplerReal).symm.trans hSatX).trans
        (congrArg (fun f => f (encode x)) hSameTarget)

/-- Exact sampler + exact density code are paired in Lew's sense at arbitrary
QBS encoding and result type. -/
@[macro_inline, trust_claim] def pairedOfExactAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {program : context ⊢ Prob ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (sampler : Core.Law.LawAnswer (Exact.Sampler.Law.exactSamplerAt encode ty) program)
    (density : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) program) :
    Core.Law.LawAnswer (Weighted.Estimate.pairedAt encode ty reference) program where
  exhibit := (Code.pairedStep sampler.exhibit density.exhibit, density.exhibit)
  holds := by
    obtain ⟨samplerTarget, samplerWitness, samplerDen, samplerSat, samplerSafe, samplerReal⟩ :=
      sampler.holds
    let samplerW : Core.Law.LawFamily (environment context) (space ty) := samplerWitness
    obtain ⟨densityTarget, densityWitness, densityDen, densitySat, densitySafe, densityReal⟩ :=
      density.holds
    let densityW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := densityWitness
    have hSameTarget : densityTarget = samplerTarget :=
      (Core.Law.churchLawSubject context .prob ty).functional densityDen samplerDen
    rw [hSameTarget] at densitySat
    let innerStep : Code (ty :: context) .prob (.product ty (.real .nonneg)) :=
      .bind density.exhibit (.ret Code.pairedDraw)
    let innerStepSafe : Safe innerStep Measure.Set.univ :=
      Safe.bind densitySafe (Safe.ret Code.pairedDraw_safe)
    let stepSafe : Safe (Code.pairedStep sampler.exhibit density.exhibit) Measure.Set.univ :=
      Safe.bind samplerSafe innerStepSafe
    let estimator : Hom (QuasiBorel.Space.product (space ty) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning density.exhibit densitySafe)
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)
    refine ⟨samplerTarget,
      (Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
          (meaning (Code.pairedStep sampler.exhibit density.exhibit) stepSafe),
        estimator),
      samplerDen, ⟨densityW, densitySat, fun x value => ?_, fun x => ?_⟩,
      ⟨stepSafe, rfl⟩, ⟨densitySafe, fun _ _ => rfl⟩⟩
    · obtain ⟨w, hLaw, hFin⟩ := densityReal x value
      change Measure.lintegral (meaning density.exhibit densitySafe (value, encode x)).val.val
          ENNReal.finite = densityW (value, x)
      rw [hLaw]
      exact (Measure.lintegral_dirac _ _ (SFinite.weight_measurable finiteWeight)).trans hFin
    · have hSamplerLaw :
          Laws.embed .prob (space ty) (meaning sampler.exhibit samplerSafe (encode x)) =
            SFinite.weight (Density.Law.sectionWeight densityW x) (reference x) := by
        have hW : samplerW (encode x) = samplerTarget (encode x) := samplerSat x
        exact ((congrArg (fun f => f (encode x)) samplerReal).symm.trans hW).trans (densitySat x)
      change Laws.embed .prob (space (.product ty (.real .nonneg)))
          (meaning (Code.pairedStep sampler.exhibit density.exhibit) stepSafe (encode x)) =
        Weighted.Estimate.pairedTargetAt reference estimator x
      erw [bind_embed_everywhere sampler.exhibit innerStep stepSafe samplerSafe innerStepSafe
        (encode x)]
      rw [hSamplerLaw, SFinite.bind_weight]
      unfold Weighted.Estimate.pairedTargetAt
      rw [SFinite.weight_bind]
      refine congrArg (SFinite.bind (reference x)) (Hom.ext fun y => ?_)
      obtain ⟨w, hLaw, hFin⟩ := densityReal x y
      have hInner :
          Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning innerStep innerStepSafe (y, encode x)) =
            SFinite.pure (space (.product ty (.real .nonneg))) (y, w) := by
        erw [bind_embed_everywhere density.exhibit (.ret Code.pairedDraw) innerStepSafe densitySafe
            (Safe.ret Code.pairedDraw_safe) (y, encode x),
          hLaw, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        change Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning (.ret Code.pairedDraw) (Safe.ret Code.pairedDraw_safe) (w, y, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of Code.pairedDraw (Safe.ret Code.pairedDraw_safe)
            Code.pairedDraw_safe (w, y, encode x),
          Ch.Meaning.Space.Laws.embed_unit]
        unfold Code.pairedDraw
        erw [Safe.Rules.pair_apply _ _ Code.pairedDraw_safe (Safe.var (.tail .head)) (Safe.var .head),
          Safe.Values.var_apply (context := .real .nonneg :: ty :: context) (.tail .head)
            (Safe.var (.tail .head)) (w, y, encode x),
          Safe.Values.var_apply (context := .real .nonneg :: ty :: context) .head
            (Safe.var .head) (w, y, encode x)]
        rfl
      have hPairKernel :
          SFinite.bind
              (SFinite.strength (space ty) (space (.real .nonneg))
                (y, SFinite.ofProbability (estimator (y, x))))
              (SFinite.unit (space (.product ty (.real .nonneg)))) =
            SFinite.pure (space (.product ty (.real .nonneg))) (y, w) := by
        have hEst : SFinite.ofProbability (estimator (y, x)) =
            SFinite.pure (space (.real .nonneg)) w := by
          change Laws.embed .prob (space (.real .nonneg))
              (meaning density.exhibit densitySafe (y, encode x)) = _
          rw [hLaw]
          exact Ch.Meaning.Space.Laws.embed_unit .prob w
        rw [hEst, SFinite.strength_pure, SFinite.pure_bind]
        rfl
      change SFinite.scale (space (.product ty (.real .nonneg)))
          (densityW (y, x),
            Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning innerStep innerStepSafe (y, encode x))) =
        SFinite.weight
          (Hom.comp finiteWeight (QuasiBorel.Space.second (space ty) (space (.real .nonneg))))
          (SFinite.bind
            (SFinite.strength (space ty) (space (.real .nonneg))
              (y, SFinite.ofProbability (estimator (y, x))))
            (SFinite.unit (space (.product ty (.real .nonneg)))))
      rw [hInner, hPairKernel, SFinite.weight_pure, ← hFin]
      rfl

end LawQBS

end RePPL.Inference.Weighted.Estimators.Estimate

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
