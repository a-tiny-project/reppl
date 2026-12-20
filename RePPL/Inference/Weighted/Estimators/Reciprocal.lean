module
public import RePPL.Inference.Weighted.Law
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core

public import RePPL.Ch.Meaning.Measurable.WeightQuotient
public import RePPL.Inference.Weighted.Estimators.Estimate
public import Probability.Inference.Ravi

@[expose] public section

/-! Reciprocal samplers from weighted draws.

A reciprocal sampler for a program `γ` against a reference `ν` supplies the
denominator `1/q(x)` at a point it drew itself. A properly weighted sampler for
`γ` supplies weighted draws whose barycenter is `γ`'s unnormalized measure, and
an exact density `g` of `γ` against `ν` divides it back to `ν`.

* `reciprocalOfWeighted` draws `(x, w)` from the properly weighted sampler,
  reads the density code at `x`, and returns `(x, w / g(x))`, reading `t / 0` as
  zero as `Code.densityQuotientValue` does. Its contract is Probability's
  `properlyWeighted_weighted_reciprocal`: weights properly weighted for
  `ν.withDensity g` and divided by `g` at the draw are properly weighted for `ν`
  restricted to `{g ≠ 0}`. The density is read from finite code, so the
  request's finiteness conjunct holds everywhere (`finite_ae_of_code`). It is
  registered at priority 1000, below `reciprocalOfExact`, so a probability
  program with an exact sampler keeps the exact embedding.
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- The draw `x` with `w / g`, as `Code.weightQuotient`. It returns `0`
at `g = 0`, and the template claims nothing there: `g` is the density of the
sampler's draw at that draw, whose zero set is null under the sampler. -/
def Syntax.Core.Code.quotientDraw {context : Ctx} {ty : Type.Ty} :
    (context, Type.Ty.product ty (.real .nonneg), ty, ℝ≥0) ⊢ Type.Ty.product ty (.real .nonneg) :=
  let numerator : (context, Type.Ty.product ty (.real .nonneg), ty, ℝ≥0) ⊢ ℝ≥0 :=
    ch% weighted, point, density ⊢ weighted.2
  let denominator : (context, Type.Ty.product ty (.real .nonneg), ty, ℝ≥0) ⊢ ℝ≥0 :=
    ch% weighted, point, density ⊢ density
  let quotient := Code.weightQuotient numerator Binding.Renaming.id denominator
  ch% weighted, point, density ⊢ (point, quotient)

/-- One reciprocal draw from a weighted sampler: run the sampler, read the
density code at its draw beneath the weighted pair, and divide the weight by
the density's value. -/
def Syntax.Core.Code.reciprocalOfWeighted {context : Ctx} {ty : Type.Ty}
    (sampler : context ⊢ Prob (Type.Ty.product ty (.real .nonneg)))
    (density : (context, ty) ⊢ Prob ℝ≥0) : context ⊢ Prob (Type.Ty.product ty (.real .nonneg)) :=
  ch% do
    let weighted ← sampler
    let point := weighted.1
    let weight ← density.rename (Binding.Renaming.lift (Binding.Renaming.weaken _))
    return Code.quotientDraw

/-- The meta density's environment beneath RAVI's forward draws: the latent
`u` and the value `x`, in the meta code's order, read beneath the density
values `m` and `k` and the two draws. -/
def Syntax.Binding.Renaming.raviForwardMeta {context : Core.Ctx} {ty latent : Type.Ty} :
    Renaming (latent :: ty :: context)
      ((.real .nonneg) :: (.real .nonneg) :: ty :: latent :: context) :=
  Renaming.extend
    (Renaming.extend (Renaming.skip _ (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _))))
      (.tail (.tail .head)))
    (.tail (.tail (.tail .head)))

/-- The component density's environment beneath RAVI's reverse draw: the value
`x` above the latent `u`, read beneath the mixing density's value `m`, the
draw `u` and the handed point `x`. -/
def Syntax.Binding.Renaming.raviReverseComponent {context : Core.Ctx} {ty latent : Type.Ty} :
    Renaming (ty :: latent :: context) ((.real .nonneg) :: latent :: ty :: context) :=
  Renaming.extend
    (Renaming.extend (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _))) (.tail .head))
    (.tail (.tail .head))

/-- RAVI's forward return: the value `x` with `r / (m k)`, as
`Code.weightQuotient` of `r` over `m k`. It returns `0` at `m k = 0`, and the template
claims nothing there: `m k` is the forward draws' joint density at those
draws, whose zero set is null under them. -/
def Syntax.Core.Code.raviForwardDraw {context : Ctx} {ty latent : Type.Ty} :
    (context, latent, ty, ℝ≥0, ℝ≥0, ℝ≥0) ⊢ Type.Ty.product ty (.real .nonneg) :=
  let numerator : (context, latent, ty, ℝ≥0, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 :=
    ch% latentValue, point, mixing, component, metaWeight ⊢ metaWeight
  let denominator : (context, latent, ty, ℝ≥0, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 :=
    ch% latentValue, point, mixing, component, metaWeight ⊢ mixing * component
  let quotient := Code.weightQuotient numerator Binding.Renaming.id denominator
  ch% latentValue, point, mixing, component, metaWeight ⊢ (point, quotient)

/-- RAVI's reverse estimate: `m k / r`, as `Code.weightQuotient`. It
returns `0` at `r = 0`, and the template claims nothing there: `r` is the meta
density at its own draw, whose zero set is null under the meta sampler. -/
def Syntax.Core.Code.raviEstimateValue {context : Ctx} : (context, ℝ≥0, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 :=
  let numerator : (context, ℝ≥0, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 :=
    ch% mixing, component, metaWeight ⊢ mixing * component
  let denominator : (context, ℝ≥0, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 := ch% mixing, component, metaWeight ⊢ metaWeight
  Code.weightQuotient numerator Binding.Renaming.id denominator

/-- RAVI's forward draw for `Q = let u ← M in K[u]`: draw `u` from `M` and `x`
from `K[u]`, read the three densities at the draws, and return `x` with
`r(u | x) / (m(u) k(x | u))`. -/
def Syntax.Core.Code.raviForward {context : Ctx} {ty latent : Type.Ty}
    (mixingSampler : context ⊢ Prob latent) (componentSampler : (context, latent) ⊢ Prob ty)
    (mixingDensity : (context, latent) ⊢ Prob ℝ≥0)
    (componentDensity : (context, latent, ty) ⊢ Prob ℝ≥0)
    (metaDensity : (context, ty, latent) ⊢ Prob ℝ≥0) :
    context ⊢ Prob (Type.Ty.product ty (.real .nonneg)) :=
  ch% do
    let latent ← mixingSampler
    let point ← componentSampler
    let mixing ← mixingDensity.rename (Binding.Renaming.weaken _)
    let component ← componentDensity.rename (Binding.Renaming.weaken _)
    let metaWeight ← metaDensity.rename Binding.Renaming.raviForwardMeta
    return Code.raviForwardDraw

/-- RAVI's reverse estimate at the handed point `x`: draw `u` from the meta
program `R[x]`, read the three densities, and return `m(u) k(x | u) / r(u | x)`. -/
def Syntax.Core.Code.raviReverse {context : Ctx} {ty latent : Type.Ty}
    (metaSampler : (context, ty) ⊢ Prob latent) (mixingDensity : (context, latent) ⊢ Prob ℝ≥0)
    (componentDensity : (context, latent, ty) ⊢ Prob ℝ≥0)
    (metaDensity : (context, ty, latent) ⊢ Prob ℝ≥0) : (context, ty) ⊢ Prob ℝ≥0 :=
  ch% do
    let latent ← metaSampler
    let mixing ← mixingDensity.rename (Binding.Renaming.lift (Binding.Renaming.weaken _))
    let component ← componentDensity.rename Binding.Renaming.raviReverseComponent
    let metaWeight ← metaDensity.rename (Binding.Renaming.skip _ (Binding.Renaming.weaken _))
    return Code.raviEstimateValue

theorem Syntax.Core.Code.raviForwardDraw_pure {context : Ctx} {ty latent : Type.Ty}
    (total : ty.total = true) :
    Pure (Code.raviForwardDraw (context := context) (ty := ty) (latent := latent)) := by
  change Phrase.admitted _ = true
  simp_all [Code.raviForwardDraw, Phrase.admitted]
  exact Code.weightQuotient_pure rfl rfl

theorem Syntax.Core.Code.raviEstimateValue_pure {context : Ctx} :
    Pure (Code.raviEstimateValue (context := context)) := by
  change Phrase.admitted _ = true
  exact Code.weightQuotient_pure rfl rfl

theorem Syntax.Core.Code.quotientDraw_pure {context : Ctx} {ty : Type.Ty}
    (total : ty.total = true) : Pure (Code.quotientDraw (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.quotientDraw, Phrase.admitted]
  exact Code.weightQuotient_pure
    (by change Phrase.admitted _ = true; simp [Phrase.admitted, Type.Ty.total, total]) rfl

@[trust_claim] theorem Syntax.Core.Code.quotientDraw_safe {context : Ctx} {ty : Type.Ty} :
    Meaning.Safe (Code.quotientDraw (context := context) (ty := ty))
      Probability.Measure.Set.univ :=
  Meaning.Safe.pair (Meaning.Safe.var (.tail .head))
    (RePPL.Inference.Weighted.Estimators.Ratio.weightQuotient_safe
      (Meaning.Safe.projectSecond (Meaning.Safe.var (.tail (.tail .head))))
      (Meaning.Safe.var .head))

end RePPL.Ch

namespace RePPL.Inference.Weighted.Estimators.Reciprocal

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
@[simp] theorem Renaming.raviForwardMeta_eval {context : Ch.Syntax.Core.Ctx}
    {ty latent : Ch.Syntax.Type.Ty} (kValue mValue : NNReal)
    (point : ty.denote Ch.Carrier.Base.base) (draw : latent.denote Ch.Carrier.Base.base)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context) :
    Ch.Syntax.Binding.Renaming.eval Ch.Carrier.Base.base
        (Ch.Syntax.Binding.Renaming.raviForwardMeta (context := context) (ty := ty)
          (latent := latent))
        ((kValue, (mValue, (point, (draw, input)))) : Ch.Syntax.Core.Env Ch.Carrier.Base.base
          ((.real .nonneg) :: (.real .nonneg) :: ty :: latent :: context)) =
      (draw, (point, input)) := by
  simp [Ch.Syntax.Binding.Renaming.raviForwardMeta, Ch.Syntax.Core.Var.get]

@[simp] theorem Renaming.raviReverseComponent_eval {context : Ch.Syntax.Core.Ctx}
    {ty latent : Ch.Syntax.Type.Ty} (mValue : NNReal) (draw : latent.denote Ch.Carrier.Base.base)
    (point : ty.denote Ch.Carrier.Base.base)
    (input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context) :
    Ch.Syntax.Binding.Renaming.eval Ch.Carrier.Base.base
        (Ch.Syntax.Binding.Renaming.raviReverseComponent (context := context) (ty := ty)
          (latent := latent))
        ((mValue, (draw, (point, input))) : Ch.Syntax.Core.Env Ch.Carrier.Base.base
          ((.real .nonneg) :: latent :: ty :: context)) = (point, (draw, input)) := by
  simp [Ch.Syntax.Binding.Renaming.raviReverseComponent, Ch.Syntax.Core.Var.get]

section FirstOrderCompositions

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
  {environment : Ch.Carrier.Space.FirstOrderContext context} {result : Ch.Syntax.FirstOrder ty}

/-- The reciprocal draw has a first-order reading when its weighted sampler
and its density code do. The projection and the returned pair are fixed pure
values. -/
@[trust_claim] theorem reciprocalOfWeightedFirstOrder
    {sampler : context ⊢ Prob (Ch.Syntax.Type.Ty.product ty (.real .nonneg))}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg))
      sampler)
    (densityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) density) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Ch.Syntax.Core.Code.reciprocalOfWeighted sampler density) := by
  obtain ⟨firstPure, -⟩ : ∃ pure, Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.product result
          (Ch.Syntax.FirstOrder.real .nonneg)) environment) result
      (Ch.Syntax.Core.Val.fst (.var .head)) pure :=
    ⟨_, Ch.Meaning.Space.ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
      (Ch.Meaning.Space.ValueMeasurable.var _ .head)⟩
  have first : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons
        (Ch.Syntax.FirstOrder.product result (Ch.Syntax.FirstOrder.real .nonneg)) environment)
      result (.ret (Ch.Syntax.Core.Val.fst (.var .head))) := FirstOrderInterpretation.ret firstPure
  have returned : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
        (Ch.Carrier.Space.FirstOrderContext.cons result
          (Ch.Carrier.Space.FirstOrderContext.cons
            (Ch.Syntax.FirstOrder.product result (Ch.Syntax.FirstOrder.real .nonneg)) environment)))
      (.product result (.real .nonneg)) (.ret Ch.Syntax.Core.Code.quotientDraw) :=
    FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.quotientDraw_pure result.total)
  exact samplerMeaning.bind (first.bind ((densityMeaning.rename _ _).bind returned))

/-- The reciprocal draw read first-order from its sampler's and its density
code's readings has the sampler's kernel with each weight multiplied by the
reciprocal of the density value at the draw. -/
@[trust_claim] theorem reciprocalOfWeighted_delivers
    {sampler : context ⊢ Prob (Ch.Syntax.Type.Ty.product ty (.real .nonneg))}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment (.product result (.real .nonneg))
      sampler)
    (densityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) (.real .nonneg) density)
    {input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context}
    {weight : ty.denote Ch.Carrier.Base.base → NNReal}
    (densityLaw : ∀ point,
      densityMeaning.kernel (point, input) =
        Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) (weight point))
    (weightMeasurable : MeasurableMap result.space nonnegativeBorel weight) :
    ((reciprocalOfWeightedFirstOrder (result := result) samplerMeaning densityMeaning).kernel)
        input =
      ((samplerMeaning.kernel) input).map
        (fun draw => (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (weight draw.1))))
        (Probability.Inference.density_weight_measurable
          (Probability.Inference.weight_inverse_measurable weightMeasurable)) := by
  have rawMeasurable : MeasurableMap
      (Space.product result.space (Ch.Carrier.Space.realSpace .nonneg))
      (Space.product result.space (Ch.Carrier.Space.realSpace .nonneg))
      (fun draw : ty.denote Ch.Carrier.Base.base × Ch.Carrier.Base.base.Refined .nonneg =>
        (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (weight draw.1)))) := by
    exact Probability.Inference.density_weight_measurable
      (Probability.Inference.weight_inverse_measurable weightMeasurable)
  have rawLaw : (reciprocalOfWeightedFirstOrder (result := result) samplerMeaning
      densityMeaning).kernel input =
      (samplerMeaning.kernel input).map
        (fun draw => (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (weight draw.1))))
        rawMeasurable := by
    obtain ⟨firstPure, -⟩ : ∃ pure, Ch.Meaning.Space.ValueMeasurable
        (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.product result (Ch.Syntax.FirstOrder.real .nonneg)) environment) result
        (Ch.Syntax.Core.Val.fst (.var .head)) pure :=
      ⟨_, Ch.Meaning.Space.ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
        (Ch.Meaning.Space.ValueMeasurable.var _ .head)⟩
    have first : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons
          (Ch.Syntax.FirstOrder.product result (Ch.Syntax.FirstOrder.real .nonneg)) environment)
        result (.ret (Ch.Syntax.Core.Val.fst (.var .head))) :=
      FirstOrderInterpretation.ret firstPure
    have densityRead : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons result
          (Ch.Carrier.Space.FirstOrderContext.cons
            (Ch.Syntax.FirstOrder.product result (Ch.Syntax.FirstOrder.real .nonneg)) environment))
        (.real .nonneg)
        (density.rename (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken _))) :=
      densityMeaning.rename _ _
    have returned : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
          (Ch.Carrier.Space.FirstOrderContext.cons result
            (Ch.Carrier.Space.FirstOrderContext.cons
              (Ch.Syntax.FirstOrder.product result (Ch.Syntax.FirstOrder.real .nonneg))
              environment)))
        (.product result (.real .nonneg)) (.ret Ch.Syntax.Core.Code.quotientDraw) :=
      FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.quotientDraw_pure result.total)
    refine (FirstOrderInterpretation.kernel_bind_apply
        (Ch.Syntax.FirstOrder.product result (Ch.Syntax.FirstOrder.real .nonneg))
            (reciprocalOfWeightedFirstOrder (result := result) samplerMeaning densityMeaning)
        (first.bind (densityRead.bind returned)) input).trans
      ?_
    refine (congrArg (Measure.bind (samplerMeaning.kernel input)) (Kernel.ext fun draw => ?_)).trans
      (Measure.bind_deterministic _ _ _)
    rw [Kernel.precomp_apply, Kernel.deterministic_apply]
    refine (FirstOrderInterpretation.kernel_bind_point result _ first (densityRead.bind returned)
        (value := draw.1)
        ((FirstOrderInterpretation.kernel_ret_eval firstPure first (draw, input)).trans
          (by simp only [phrase_eval, Ch.Syntax.Core.Var.get] <;> rfl))).trans
      ?_
    refine (FirstOrderInterpretation.kernel_bind_point (Ch.Syntax.FirstOrder.real .nonneg) _
        densityRead returned (value := weight draw.1) ?_).trans
      ?_
    · refine (FirstOrderInterpretation.kernel_rename_apply densityRead densityMeaning _).trans ?_
      rw [Ch.Syntax.Binding.Renaming.eval_lift, Ch.Syntax.Binding.Renaming.eval_weaken]
      exact densityLaw draw.1
    · refine (FirstOrderInterpretation.kernel_ret_eval
          (Ch.Syntax.Core.Code.quotientDraw_pure result.total) returned _).trans
        ?_
      simp only [Ch.Syntax.Core.Code.quotientDraw, phrase_eval, Ch.Syntax.Core.Var.get]
      rw [Ch.Syntax.Core.Code.weightQuotient_eval _ _ _ _
          (by
            change Ch.Syntax.Core.Phrase.admitted _ = true; simp [Ch.Syntax.Core.Phrase.admitted,
              Ch.Syntax.Type.Ty.total, result.total])
          rfl,
        Ch.Syntax.Binding.Renaming.eval_id]
      simp only [phrase_eval, Ch.Syntax.Core.Var.get]
      exact congrArg (fun quotient => Measure.dirac _ (draw.1, quotient))
        (Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value draw.2 (weight draw.1))
  exact rawLaw

variable {latent : Ch.Syntax.Type.Ty} {latentType : Ch.Syntax.FirstOrder latent}
  {mixingSampler : context ⊢ Prob latent} {componentSampler : (context, latent) ⊢ Prob ty}
  {metaSampler : (context, ty) ⊢ Prob latent} {mixingDensity : (context, latent) ⊢ Prob ℝ≥0}
  {componentDensity : (context, latent, ty) ⊢ Prob ℝ≥0}
  {metaDensity : (context, ty, latent) ⊢ Prob ℝ≥0}

/-- RAVI's forward draw has a first-order reading when its two samplers and
its three density codes do. The returned pair is a fixed pure value. -/
@[trust_claim] theorem raviForwardFirstOrder
    (mixingSamplerMeaning : FirstOrderInterpretation environment latentType mixingSampler)
    (componentSamplerMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType environment) result componentSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType environment) (.real .nonneg)
      mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons latentType environment))
      (.real .nonneg) componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType
        (Ch.Carrier.Space.FirstOrderContext.cons result environment))
      (.real .nonneg) metaDensity) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Ch.Syntax.Core.Code.raviForward mixingSampler componentSampler mixingDensity componentDensity
        metaDensity) :=
  mixingSamplerMeaning.bind (componentSamplerMeaning.bind
    ((mixingDensityMeaning.rename (Ch.Syntax.Binding.Renaming.weaken _)
        (Ch.Carrier.Space.FirstOrderContext.cons result
          (Ch.Carrier.Space.FirstOrderContext.cons latentType environment))).bind
      ((componentDensityMeaning.rename (Ch.Syntax.Binding.Renaming.weaken _)
          (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
            (Ch.Carrier.Space.FirstOrderContext.cons result
              (Ch.Carrier.Space.FirstOrderContext.cons latentType environment)))).bind
        ((metaDensityMeaning.rename Ch.Syntax.Binding.Renaming.raviForwardMeta
            (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
              (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
                (Ch.Carrier.Space.FirstOrderContext.cons result
                  (Ch.Carrier.Space.FirstOrderContext.cons latentType environment))))).bind
          (FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.raviForwardDraw_pure result.total))))))

/-- RAVI's forward draw read first-order from its parts' readings has the
semiproduct of the mixing and component samplers pushed to `x` with
`r(u | x) / (m(u) k(x | u))`. -/
@[trust_claim] theorem raviForward_delivers
    (mixingSamplerMeaning : FirstOrderInterpretation environment latentType mixingSampler)
    (componentSamplerMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType environment) result componentSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType environment) (.real .nonneg)
      mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons latentType environment))
      (.real .nonneg) componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType
        (Ch.Carrier.Space.FirstOrderContext.cons result environment))
      (.real .nonneg) metaDensity)
    {input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context} {mixing : Measure latentType.space}
    {component : Kernel latentType.space result.space}
    (mixingSamplerLaw : mixingSamplerMeaning.kernel input = mixing)
    (componentSamplerLaw : ∀ draw, componentSamplerMeaning.kernel (draw, input) = component draw)
    (componentFinite : Kernel.IsSFinite component)
    {mixingWeight : latent.denote Ch.Carrier.Base.base → NNReal}
    {componentWeight : latent.denote Ch.Carrier.Base.base → ty.denote Ch.Carrier.Base.base → NNReal}
    {metaWeight : ty.denote Ch.Carrier.Base.base → latent.denote Ch.Carrier.Base.base → NNReal}
    (mixingLaw : ∀ draw,
      mixingDensityMeaning.kernel (draw, input) =
        Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) (mixingWeight draw))
    (componentLaw : ∀ draw point,
      componentDensityMeaning.kernel (point, (draw, input)) =
        Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) (componentWeight draw point))
    (metaLaw : ∀ point draw,
      metaDensityMeaning.kernel (draw, (point, input)) =
        Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) (metaWeight point draw))
    (drawMeasurable : MeasurableMap (Space.product latentType.space result.space)
      (Space.product result.space nonnegativeBorel) (fun pair =>
        (pair.2,
          NNReal.mul (metaWeight pair.2 pair.1)
            (NNReal.div NNReal.one
              (NNReal.mul (mixingWeight pair.1) (componentWeight pair.1 pair.2)))))) :
    ((raviForwardFirstOrder mixingSamplerMeaning componentSamplerMeaning mixingDensityMeaning
          componentDensityMeaning metaDensityMeaning).kernel)
        input = (mixing.semiproduct component componentFinite).map _ drawMeasurable := by
  have rawMeasurable : MeasurableMap (Space.product latentType.space result.space)
      (Space.product result.space (Ch.Carrier.Space.realSpace .nonneg))
      (fun pair : latent.denote Ch.Carrier.Base.base × ty.denote Ch.Carrier.Base.base =>
        (pair.2,
          NNReal.mul (metaWeight pair.2 pair.1)
            (NNReal.div NNReal.one
              (NNReal.mul (mixingWeight pair.1) (componentWeight pair.1 pair.2))))) := by
    exact drawMeasurable
  have rawLaw : (raviForwardFirstOrder mixingSamplerMeaning componentSamplerMeaning
      mixingDensityMeaning componentDensityMeaning metaDensityMeaning).kernel input =
      (mixing.semiproduct component componentFinite).map _ rawMeasurable := by
    have mixingRead : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons result
          (Ch.Carrier.Space.FirstOrderContext.cons latentType environment))
        (.real .nonneg) (mixingDensity.rename (Ch.Syntax.Binding.Renaming.weaken _)) :=
      mixingDensityMeaning.rename _ _
    have componentRead : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
          (Ch.Carrier.Space.FirstOrderContext.cons result
            (Ch.Carrier.Space.FirstOrderContext.cons latentType environment)))
        (.real .nonneg) (componentDensity.rename (Ch.Syntax.Binding.Renaming.weaken _)) :=
      componentDensityMeaning.rename _ _
    have metaRead : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
          (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
            (Ch.Carrier.Space.FirstOrderContext.cons result
              (Ch.Carrier.Space.FirstOrderContext.cons latentType environment))))
        (.real .nonneg) (metaDensity.rename Ch.Syntax.Binding.Renaming.raviForwardMeta) :=
      metaDensityMeaning.rename _ _
    have returned : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
          (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
            (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
              (Ch.Carrier.Space.FirstOrderContext.cons result
                (Ch.Carrier.Space.FirstOrderContext.cons latentType environment)))))
        (.product result (.real .nonneg)) (.ret Ch.Syntax.Core.Code.raviForwardDraw) :=
      FirstOrderInterpretation.ret (Ch.Syntax.Core.Code.raviForwardDraw_pure result.total)
    refine (FirstOrderInterpretation.kernel_bind_apply latentType (raviForwardFirstOrder
        mixingSamplerMeaning componentSamplerMeaning mixingDensityMeaning componentDensityMeaning
        metaDensityMeaning)
        (componentSamplerMeaning.bind
          (mixingRead.bind (componentRead.bind (metaRead.bind returned))))
        input).trans
      ?_
    rw [Measure.semiproduct, Measure.map_bind]
    change Measure.bind (mixingSamplerMeaning.kernel input) _ = _
    rw [mixingSamplerLaw]
    refine congrArg (Measure.bind mixing) (Kernel.ext fun draw => ?_)
    rw [Kernel.precomp_apply, Kernel.map_apply, Kernel.attach_apply, Measure.map_comp,
      ← componentSamplerLaw draw]
    refine (FirstOrderInterpretation.kernel_bind_apply
        (e := Ch.Carrier.Space.FirstOrderContext.cons latentType environment) result _
        (mixingRead.bind (componentRead.bind (metaRead.bind returned))) (draw, input)).trans
      ?_
    refine (congrArg (Measure.bind (componentSamplerMeaning.kernel (draw, input)))
        (Kernel.ext fun point => ?_)).trans
      (Measure.bind_deterministic _ _ _)
    rw [Kernel.precomp_apply, Kernel.deterministic_apply]
    refine (FirstOrderInterpretation.kernel_bind_point (Ch.Syntax.FirstOrder.real .nonneg) _
        mixingRead (componentRead.bind (metaRead.bind returned)) (value := mixingWeight draw)
        ?_).trans
      ?_
    · refine (FirstOrderInterpretation.kernel_rename_apply mixingRead mixingDensityMeaning _).trans
        ?_
      rw [Ch.Syntax.Binding.Renaming.eval_weaken]
      exact mixingLaw draw
    refine (FirstOrderInterpretation.kernel_bind_point (Ch.Syntax.FirstOrder.real .nonneg) _
        componentRead (metaRead.bind returned) (value := componentWeight draw point) ?_).trans
      ?_
    · refine (FirstOrderInterpretation.kernel_rename_apply componentRead componentDensityMeaning
          _).trans
        ?_
      rw [Ch.Syntax.Binding.Renaming.eval_weaken]
      exact componentLaw draw point
    refine (FirstOrderInterpretation.kernel_bind_point (Ch.Syntax.FirstOrder.real .nonneg) _
        metaRead returned (value := metaWeight point draw) ?_).trans
      ?_
    · refine (FirstOrderInterpretation.kernel_rename_apply metaRead metaDensityMeaning _).trans ?_
      rw [Renaming.raviForwardMeta_eval]
      exact metaLaw point draw
    refine (FirstOrderInterpretation.kernel_ret_eval
        (Ch.Syntax.Core.Code.raviForwardDraw_pure result.total) returned _).trans
      ?_
    simp only [Ch.Syntax.Core.Code.raviForwardDraw, phrase_eval, Ch.Syntax.Core.Var.get]
    rw [Ch.Syntax.Core.Code.weightQuotient_eval _ _ _ _ rfl rfl, Ch.Syntax.Binding.Renaming.eval_id]
    simp only [phrase_eval, Ch.Syntax.Core.Var.get]
    exact congrArg (fun quotient => Measure.dirac _ (point, quotient))
      (Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value (metaWeight point draw)
        (NNReal.mul (mixingWeight draw) (componentWeight draw point)))
  exact rawLaw

/-- RAVI's reverse estimate has a first-order reading when its meta sampler
and its three density codes do. The returned estimate is a fixed pure
value. -/
@[trust_claim] theorem raviReverseFirstOrder
    (metaSamplerMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) latentType metaSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType environment) (.real .nonneg)
      mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons latentType environment))
      (.real .nonneg) componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType
        (Ch.Carrier.Space.FirstOrderContext.cons result environment))
      (.real .nonneg) metaDensity) :
    FirstOrderInterpretation (Ch.Carrier.Space.FirstOrderContext.cons result environment)
      (.real .nonneg)
      (Ch.Syntax.Core.Code.raviReverse metaSampler mixingDensity componentDensity metaDensity) :=
  metaSamplerMeaning.bind
    ((mixingDensityMeaning.rename
        (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken _))
        (Ch.Carrier.Space.FirstOrderContext.cons latentType
          (Ch.Carrier.Space.FirstOrderContext.cons result environment))).bind
      ((componentDensityMeaning.rename Ch.Syntax.Binding.Renaming.raviReverseComponent
          (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
            (Ch.Carrier.Space.FirstOrderContext.cons latentType
              (Ch.Carrier.Space.FirstOrderContext.cons result environment)))).bind
        ((metaDensityMeaning.rename
            (Ch.Syntax.Binding.Renaming.skip _ (Ch.Syntax.Binding.Renaming.weaken _))
            (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
              (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
                (Ch.Carrier.Space.FirstOrderContext.cons latentType
                  (Ch.Carrier.Space.FirstOrderContext.cons result environment))))).bind
          (FirstOrderInterpretation.ret Ch.Syntax.Core.Code.raviEstimateValue_pure))))

/-- RAVI's reverse estimate read first-order from its parts' readings has the
meta sampler's kernel at the handed point pushed to `m(u) k(x | u) / r(u | x)`. -/
@[trust_claim] theorem raviReverse_delivers
    (metaSamplerMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result environment) latentType metaSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType environment) (.real .nonneg)
      mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons latentType environment))
      (.real .nonneg) componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons latentType
        (Ch.Carrier.Space.FirstOrderContext.cons result environment))
      (.real .nonneg) metaDensity)
    {point : ty.denote Ch.Carrier.Base.base}
    {input : Ch.Syntax.Core.Env Ch.Carrier.Base.base context}
    {mixingWeight componentWeight metaWeight : latent.denote Ch.Carrier.Base.base → NNReal}
    (mixingLaw : ∀ draw,
      mixingDensityMeaning.kernel (draw, input) =
        Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) (mixingWeight draw))
    (componentLaw : ∀ draw,
      componentDensityMeaning.kernel (point, (draw, input)) =
        Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) (componentWeight draw))
    (metaLaw : ∀ draw,
      metaDensityMeaning.kernel (draw, (point, input)) =
        Measure.dirac (Ch.Carrier.Space.realSpace .nonneg) (metaWeight draw))
    (estimateMeasurable : MeasurableMap latentType.space nonnegativeBorel (fun draw =>
      NNReal.mul (NNReal.mul (mixingWeight draw) (componentWeight draw))
        (NNReal.div NNReal.one (metaWeight draw)))) :
    ((raviReverseFirstOrder (environment := environment) (result := result)
          (latentType := latentType) metaSamplerMeaning mixingDensityMeaning componentDensityMeaning
          metaDensityMeaning).kernel
        (point, input)) = (metaSamplerMeaning.kernel (point, input)).map _ estimateMeasurable := by
  have rawMeasurable : MeasurableMap latentType.space (Ch.Carrier.Space.realSpace .nonneg)
      (fun draw : latent.denote Ch.Carrier.Base.base =>
        NNReal.mul (NNReal.mul (mixingWeight draw) (componentWeight draw))
          (NNReal.div NNReal.one (metaWeight draw))) := by exact estimateMeasurable
  have rawLaw : (raviReverseFirstOrder (environment := environment) (result := result)
      (latentType := latentType) metaSamplerMeaning mixingDensityMeaning componentDensityMeaning
      metaDensityMeaning).kernel (point, input) =
      (metaSamplerMeaning.kernel (point, input)).map _ rawMeasurable := by
    have mixingRead : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons latentType
          (Ch.Carrier.Space.FirstOrderContext.cons result environment))
        (.real .nonneg)
        (mixingDensity.rename
          (Ch.Syntax.Binding.Renaming.lift (Ch.Syntax.Binding.Renaming.weaken _))) :=
      mixingDensityMeaning.rename _ _
    have componentRead : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
          (Ch.Carrier.Space.FirstOrderContext.cons latentType
            (Ch.Carrier.Space.FirstOrderContext.cons result environment)))
        (.real .nonneg) (componentDensity.rename Ch.Syntax.Binding.Renaming.raviReverseComponent) :=
      componentDensityMeaning.rename _ _
    have metaRead : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
          (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
            (Ch.Carrier.Space.FirstOrderContext.cons latentType
              (Ch.Carrier.Space.FirstOrderContext.cons result environment))))
        (.real .nonneg)
        (metaDensity.rename
          (Ch.Syntax.Binding.Renaming.skip _ (Ch.Syntax.Binding.Renaming.weaken _))) :=
      metaDensityMeaning.rename _ _
    have returned : FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
          (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
            (Ch.Carrier.Space.FirstOrderContext.cons (Ch.Syntax.FirstOrder.real .nonneg)
              (Ch.Carrier.Space.FirstOrderContext.cons latentType
                (Ch.Carrier.Space.FirstOrderContext.cons result environment)))))
        (.real .nonneg) (.ret Ch.Syntax.Core.Code.raviEstimateValue) :=
      FirstOrderInterpretation.ret Ch.Syntax.Core.Code.raviEstimateValue_pure
    refine (FirstOrderInterpretation.kernel_bind_apply latentType (raviReverseFirstOrder
        (environment := environment) (result := result) (latentType := latentType)
        metaSamplerMeaning mixingDensityMeaning componentDensityMeaning metaDensityMeaning)
        (mixingRead.bind (componentRead.bind (metaRead.bind returned))) (point, input)).trans
      ?_
    refine (congrArg (Measure.bind (metaSamplerMeaning.kernel (point, input)))
        (Kernel.ext fun draw => ?_)).trans
      (Measure.bind_deterministic _ _ _)
    rw [Kernel.precomp_apply, Kernel.deterministic_apply]
    refine (FirstOrderInterpretation.kernel_bind_point (Ch.Syntax.FirstOrder.real .nonneg) _
        mixingRead (componentRead.bind (metaRead.bind returned)) (value := mixingWeight draw)
        ?_).trans
      ?_
    · refine (FirstOrderInterpretation.kernel_rename_apply mixingRead mixingDensityMeaning _).trans
        ?_
      rw [Ch.Syntax.Binding.Renaming.eval_lift, Ch.Syntax.Binding.Renaming.eval_weaken]
      exact mixingLaw draw
    refine (FirstOrderInterpretation.kernel_bind_point (Ch.Syntax.FirstOrder.real .nonneg) _
        componentRead (metaRead.bind returned) (value := componentWeight draw) ?_).trans
      ?_
    · refine (FirstOrderInterpretation.kernel_rename_apply componentRead componentDensityMeaning
          _).trans
        ?_
      rw [Renaming.raviReverseComponent_eval]
      exact componentLaw draw
    refine (FirstOrderInterpretation.kernel_bind_point (Ch.Syntax.FirstOrder.real .nonneg) _
        metaRead returned (value := metaWeight draw) ?_).trans
      ?_
    · refine (FirstOrderInterpretation.kernel_rename_apply metaRead metaDensityMeaning _).trans ?_
      rw [Ch.Syntax.Binding.Renaming.eval_skip, Ch.Syntax.Binding.Renaming.eval_weaken]
      exact metaLaw draw
    refine (FirstOrderInterpretation.kernel_ret_eval Ch.Syntax.Core.Code.raviEstimateValue_pure
        returned _).trans
      ?_
    have quotientPure : Ch.Syntax.Core.Pure (Ch.Syntax.Core.Code.weightQuotient
      (context := (.real .nonneg) :: (.real .nonneg) :: (.real .nonneg) :: latent :: ty :: context)
      (.mul (d := .nonneg) (e := .nonneg) rfl (.var (.tail (.tail .head))) (.var (.tail .head)))
      Ch.Syntax.Binding.Renaming.id (.var .head)) := Ch.Syntax.Core.Code.weightQuotient_pure rfl rfl
    change Measure.dirac _ ((Ch.Syntax.Core.Code.weightQuotient
      (.mul (d := .nonneg) (e := .nonneg) rfl (.var (.tail (.tail .head))) (.var (.tail .head))) Ch.Syntax.Binding.Renaming.id (.var .head)).eval Ch.Carrier.Base.base
        quotientPure (metaWeight draw, componentWeight draw, mixingWeight draw, draw, point,
          input)) = _
    rw [Ch.Syntax.Core.Code.weightQuotient_eval _ _ _ _ rfl rfl, Ch.Syntax.Binding.Renaming.eval_id]
    simp only [phrase_eval, Ch.Syntax.Core.Var.get]
    exact congrArg (fun quotient => Measure.dirac _ quotient)
      (Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value
        (NNReal.mul (mixingWeight draw) (componentWeight draw)) (metaWeight draw))
  exact rawLaw

end FirstOrderCompositions

end RePPL.Inference.Weighted.Estimators.Reciprocal

namespace RePPL.Ch

end RePPL.Ch

namespace RePPL.Inference.Weighted.Estimators.Reciprocal

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open RePPL.Inference.Weighted.Estimate RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Encoded

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- Weighted reciprocal-sampler rule (`ReciprocalSampler program reference`):
draws `(x, w)` from a properly weighted sampler of `program`, evaluates an
exact finite density `g(x)` of `program` against `reference`, and returns
`(x, w / g(x))` (treating `w / 0` as `0`), yielding draws properly weighted for
`reference` restricted to `{g ≠ 0}`.

Produces two subrequest obligations (`WeightedSampler program` and
`Density program reference`), and discharges finite almost-everywhere density
and proper weighting over the positive-density support.

Surface usage: selected automatically by `derive` on
`request r : ReciprocalSampler p ν` when `p` is an unnormalized `Measure`
program, or invoked via `apply_rule reciprocalOfWeighted`. -/
@[api rules, macro_inline, conversion Core.Rules.Rank.qualifiedGeneral] def reciprocalOfWeighted
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {grade : Grade} {program : Code context grade ty}
    {reference : Kernel source result.space}
    (sampler : Weighted.Answer.Encoded.WeightedSamplerAnswer source environment
      program encoding)
    (density : Exact.Encoded.ChurchDensityCodeAnswer source environment result grade program reference
      encoding) :
    ChurchReciprocalAnswer source environment result grade program reference encoding where
  exhibit := Code.reciprocalOfWeighted sampler.exhibit density.exhibit
  holds := by
    let sampler := Weighted.Law.toKernel result sampler
    obtain ⟨weight, ⟨densityInterpretation, densityLaw⟩, agreement⟩ := density.realization
    obtain ⟨samplerInterpretation, samplerKernel⟩ := sampler.realization
    have sameTarget : density.target = sampler.target :=
      (Core.Law.churchLawSubject context grade ty).functional density.denotation sampler.denotation
    have densitySatisfied := (Core.Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [sameTarget] at densitySatisfied
    obtain ⟨densityMeasurable, isDensity⟩ := densitySatisfied
    let step :=
      reciprocalOfWeightedFirstOrder (result := result) samplerInterpretation densityInterpretation
    refine ⟨sampler.target, (step.kernel).precomp encoding.encode encoding.measurable,
      sampler.denotation, ⟨density.witness, ⟨densityMeasurable, isDensity⟩, fun parameter => ?_⟩,
      ⟨step, rfl⟩⟩
    let weightAt := fun point => weight (parameter, point)
    have reads : density.witness parameter = fun point => ENNReal.finite (weightAt point) :=
      funext fun point => (agreement parameter point).symm
    have slice := Kernel.jointly_measurable_slice densityMeasurable parameter
    rw [reads] at slice
    have weightMeasurable : MeasurableMap result.space nonnegativeBorel weightAt :=
      nnreal_measurable slice
    have samplerAt : (samplerInterpretation.kernel) (encoding.encode parameter) =
        (show Kernel source (Space.product result.space nonnegativeBorel) from sampler.witness)
          parameter :=
      congrArg
        (fun kernel : Kernel source (Space.product result.space nonnegativeBorel) =>
          kernel parameter)
        samplerKernel
    have properlyWeighted := (Core.Request.pullback_sat _ _ _ _).mp sampler.satisfaction parameter
    rw [← samplerAt] at properlyWeighted
    have atParameter := isDensity parameter
    rw [reads] at atParameter
    have support : (fun point => ENNReal.finite (weightAt point) ≠ ENNReal.zero) =
        fun point => weightAt point ≠ NNReal.zero := funext fun point =>
      propext ⟨fun nonzero equal => nonzero (congrArg ENNReal.finite equal),
        fun nonzero equal => nonzero (ENNReal.finite.inj equal)⟩
    rw [reads]
    refine ⟨finite_ae_of_code _ weightAt, ?_⟩
    rw [support, Kernel.precomp_apply,
      reciprocalOfWeighted_delivers samplerInterpretation densityInterpretation
        (input := encoding.encode parameter) (weight := weightAt)
        (fun point => by exact densityLaw (parameter, point)) weightMeasurable]
    exact properlyWeighted_weighted_reciprocal weightMeasurable atParameter properlyWeighted

/-! ### RAVI -/

section Ravi

variable {β γ : Type} {latentSpace : Space β} {valueSpace : Space γ}

/-- RAVI's forward support condition at every parameter, in measure form:
`Q ⋉ R ≪ J`, for the mixture `Q = M.bind K`, the meta kernel `R` and the
mixture's joint `J` over `(x, u)`. It replaces the pointwise condition "for
`ν`-almost every `x` with `q(x) > 0`, `R(x)` puts no mass where
`m(u) k(x | u) = 0`"; the two are not proven equivalent. It is stated for
every s-finiteness witness of the component and meta kernels. -/
def RaviForwardSupport (mixing : Kernel source latentSpace)
    (component : Kernel (Space.product source latentSpace) valueSpace)
    (metaKernel : Kernel (Space.product source valueSpace) latentSpace) : Prop :=
  ∀ parameter
    (componentFinite : Kernel.IsSFinite
      (component.precomp (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter)))
    (metaFinite : Kernel.IsSFinite (metaKernel.precomp (fun value => (parameter, value))
      (Kernel.pair_left_measurable parameter))),
    Measure.AbsolutelyContinuous
      (((mixing parameter).bind (component.precomp (fun other => (parameter, other))
          (Kernel.pair_left_measurable parameter))).semiproduct
        _ metaFinite)
      (((mixing parameter).semiproduct _ componentFinite).map (fun pair => (pair.2, pair.1))
        (Space.swap_measurable latentSpace valueSpace))

/-- RAVI's reverse support condition at every parameter, in measure form:
`J ≪ Q ⋉ R`. It replaces the pointwise condition "at every `x`, the fiber
`u ↦ m(u) k(x | u)` is absolutely continuous with respect to `R(x)`", read
here at `ν`-almost every `x`; the two are not proven equivalent. -/
def RaviReverseSupport (mixing : Kernel source latentSpace)
    (component : Kernel (Space.product source latentSpace) valueSpace)
    (metaKernel : Kernel (Space.product source valueSpace) latentSpace) : Prop :=
  ∀ parameter
    (componentFinite : Kernel.IsSFinite
      (component.precomp (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter)))
    (metaFinite : Kernel.IsSFinite (metaKernel.precomp (fun value => (parameter, value))
      (Kernel.pair_left_measurable parameter))),
    Measure.AbsolutelyContinuous
      (((mixing parameter).semiproduct _ componentFinite).map (fun pair => (pair.2, pair.1))
        (Space.swap_measurable latentSpace valueSpace))
      (((mixing parameter).bind (component.precomp (fun other => (parameter, other))
          (Kernel.pair_left_measurable parameter))).semiproduct
        _ metaFinite)

/-- A density read from code is measurable as a weight. -/
theorem codeWeight_measurable {weight : α × β → NNReal} {density : α → β → ENNReal}
    (agreement : ∀ parameter value,
      ENNReal.finite (weight (parameter, value)) = density parameter value)
    (measurable : ENNRealMeasurable (Space.product source latentSpace)
      (fun pair => density pair.1 pair.2)) :
    MeasurableMap (Space.product source latentSpace) nonnegativeBorel weight := by
  have reads : (fun pair : α × β => density pair.1 pair.2) =
      fun pair => ENNReal.finite (weight pair) := funext fun pair => (agreement pair.1 pair.2).symm
  rw [reads] at measurable
  intro region
  exact weight_measurable_of_finite measurable

/-- A law with a density read from code is its reference weighted by the code's
weight. -/
theorem codeDensity_eq {weight : α × β → NNReal} {density : α → β → ENNReal}
    (agreement : ∀ parameter value,
      ENNReal.finite (weight (parameter, value)) = density parameter value)
    {parameter : α} {law reference : Measure latentSpace}
    (isDensity : Measure.IsDensity law reference (density parameter)) :
    law = reference.withDensity fun value => ENNReal.finite (weight (parameter, value)) := by
  have reads : density parameter = fun value => ENNReal.finite (weight (parameter, value)) :=
    funext fun value => (agreement parameter value).symm
  rw [reads] at isDensity
  exact isDensity

/-- A pair below a fixed parameter, nested under it. -/
theorem pairBelow_measurable (parameter : α) :
    MeasurableMap (Space.product latentSpace valueSpace)
      (Space.product (Space.product source latentSpace) valueSpace)
      (fun pair => ((parameter, pair.1), pair.2)) :=
  Space.pair_measurable
    (MeasurableMap.comp (Kernel.pair_left_measurable parameter)
      (Space.first_measurable latentSpace valueSpace))
    (Space.second_measurable latentSpace valueSpace)

/-- The parameter and the third coordinate of a nested triple. -/
theorem outerThird_measurable :
    MeasurableMap (Space.product (Space.product source valueSpace) latentSpace)
      (Space.product source latentSpace) (fun triple => (triple.1.1, triple.2)) :=
  Space.pair_measurable
    (MeasurableMap.comp (Space.first_measurable source valueSpace)
      (Space.first_measurable _ latentSpace))
    (Space.second_measurable _ latentSpace)

/-- A nested triple with its last two coordinates exchanged. -/
theorem innerSwap_measurable :
    MeasurableMap (Space.product (Space.product source valueSpace) latentSpace)
      (Space.product (Space.product source latentSpace) valueSpace)
      (fun triple => ((triple.1.1, triple.2), triple.1.2)) :=
  Space.pair_measurable outerThird_measurable
    (MeasurableMap.comp (Space.second_measurable source valueSpace)
      (Space.first_measurable _ latentSpace))

end Ravi

/-- RAVI's forward template. For a mixture `Q = let u ← M in K[u]` and a meta
program `R` over `u` that reads `x`, it draws `u` from `M` and `x` from `K[u]`
and returns `x` with `r(u | x) / (m(u) k(x | u))`, reading `t / 0` as zero.
The weighted draws are properly weighted for the reference restricted to where
`Q`'s density `q(x) = ∫ m(u) k(x | u) ν_U(du)` is positive, under the
measure-form support condition (`ravi_forward_mixture`). `q` is a density of the
probability `Q`, so it is finite almost everywhere (`finite_ae_of_density`).
It is not registered: no goal determines the meta program. -/
@[macro_inline] def raviForward {environment : FirstOrderContext context} {result : FirstOrder ty}
    {latent : Ty} {latentType : FirstOrder latent} {encoding : Encoding source environment}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    {metaProgram : (context, ty) ⊢ Prob latent} {reference : Kernel source result.space}
    {latentReference : Kernel source latentType.space}
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (mixingSampler : Exact.Encoded.SampleAnswer source environment mixing encoding)
    (componentSampler : Exact.Encoded.SampleAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) component
      (Encoding.extend latentType (inner := encoding)))
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProgram
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment latentType mixing)
    (componentMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result component)
    (metaMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaProgram)
    (support : RaviForwardSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    ChurchReciprocalAnswer source environment result .prob (.bind mixing component) reference
      encoding where
  exhibit := Code.raviForward mixingSampler.exhibit componentSampler.exhibit mixingDensity.exhibit
    componentDensity.exhibit metaDensity.exhibit
  holds := by
    obtain ⟨mixingWeight, ⟨mixingDensityI, mixingLaw⟩, mixingAgreement⟩ :=
      mixingDensity.realization
    obtain ⟨componentWeight, ⟨componentDensityI, componentLaw⟩, componentAgreement⟩ :=
      componentDensity.realization
    obtain ⟨metaWeight, ⟨metaDensityI, metaLaw⟩, metaAgreement⟩ := metaDensity.realization
    let mixingSampler := Exact.Sampler.Law.toKernel latentType mixingSampler
    let componentSampler := Exact.Sampler.Law.toKernel result componentSampler
    obtain ⟨mixingSamplerI, mixingSamplerKernel⟩ := mixingSampler.realization
    obtain ⟨mixingExact, _⟩ := mixingSampler.satisfaction
    obtain ⟨componentSamplerI, componentSamplerKernel⟩ := componentSampler.realization
    obtain ⟨componentExact, _⟩ := componentSampler.satisfaction
    obtain ⟨mixingMeasurable, mixingIsDensity⟩ :=
      (Core.Request.pullback_sat _ _ _ _).mp mixingDensity.satisfaction
    obtain ⟨componentMeasurable, componentIsDensity⟩ :=
      (Core.Request.pullback_sat _ _ _ _).mp componentDensity.satisfaction
    obtain ⟨metaMeasurable, metaIsDensity⟩ :=
      (Core.Request.pullback_sat _ _ _ _).mp metaDensity.satisfaction
    let mixingProgramI := mixingMeaning
    let componentProgramI := componentMeaning
    let metaProgramI := metaMeaning
    have mixingWeightMeasurable : MeasurableMap (Space.product source latentType.space)
        nonnegativeBorel mixingWeight := codeWeight_measurable mixingAgreement mixingMeasurable
    have componentWeightMeasurable : MeasurableMap
        (Space.product (Space.product source latentType.space) result.space) nonnegativeBorel
        componentWeight := codeWeight_measurable componentAgreement componentMeasurable
    have metaWeightMeasurable : MeasurableMap
        (Space.product (Space.product source result.space) latentType.space) nonnegativeBorel
        metaWeight := codeWeight_measurable metaAgreement metaMeasurable
    let programI : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
        (.bind mixing component) := mixingProgramI.bind componentProgramI
    let step := raviForwardFirstOrder (environment := environment) (result := result)
      (latentType := latentType) mixingSamplerI componentSamplerI mixingDensityI componentDensityI
      metaDensityI
    let density : α → ty.denote base → ENNReal := fun parameter =>
      mixtureDensity (latentReference parameter) (fun other => mixingWeight (parameter, other))
        (fun pair => componentWeight ((parameter, pair.1), pair.2))
    have densityMeasurable : ENNRealMeasurable (Space.product source result.space)
        (fun pair => density pair.1 pair.2) :=
      Kernel.lintegral_measurable_joint
        (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
        (latentFinite.sfinite.precomp _ _)
        (function := fun pair other =>
          ENNReal.finite
            (NNReal.mul (mixingWeight (pair.1, other)) (componentWeight ((pair.1, other), pair.2))))
        (finite_weight_measurable (weight_mul_measurable
          (MeasurableMap.comp mixingWeightMeasurable outerThird_measurable)
          (MeasurableMap.comp componentWeightMeasurable innerSwap_measurable)))
    have forward : ∀ parameter,
        Measure.IsDensity (programI.kernel (encoding.encode parameter)) (reference parameter)
            (density parameter) ∧
          ProperlyWeighted
            ((reference parameter).restrict fun value => density parameter value ≠ ENNReal.zero)
            ((step.kernel) (encoding.encode parameter)) := by
      intro parameter
      have componentFinite := componentProgramI.kernel_isSFinite.precomp
        (fun other => (other, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity latentType.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter)))
      have metaFinite := metaProgramI.kernel_isSFinite.precomp
        (fun value => (value, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter)))
      have mixingAtTarget : familyView source environment latentType encoding.encode
            encoding.measurable mixingDensity.target parameter =
          mixingProgramI.kernel (encoding.encode parameter) :=
        law_target_reading_apply mixingDensity mixingProgramI parameter
      have componentAtTarget :
          (familyView (Space.product source latentType.space)
                  (FirstOrderContext.cons latentType environment) result
                  (Encoding.extend latentType (inner := encoding)).encode
                  (Encoding.extend latentType (inner := encoding)).measurable
                  componentDensity.target).precomp
                (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter) =
              componentProgramI.kernel.precomp (fun other => (other, encoding.encode parameter))
                (Space.pair_measurable (MeasurableMap.identity latentType.space)
                  (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
        Kernel.ext fun other =>
          law_target_reading_apply componentDensity componentProgramI (parameter, other)
      have metaAtTarget :
          (familyView (Space.product source result.space)
                  (FirstOrderContext.cons result environment) latentType
                  (Encoding.extend result (inner := encoding)).encode
                  (Encoding.extend result (inner := encoding)).measurable
                  metaDensity.target).precomp
                (fun value => (parameter, value)) (Kernel.pair_left_measurable parameter) =
              metaProgramI.kernel.precomp (fun value => (value, encoding.encode parameter))
                (Space.pair_measurable (MeasurableMap.identity result.space)
                  (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
        Kernel.ext fun value => law_target_reading_apply metaDensity metaProgramI (parameter, value)
      have supportAt := support parameter
      rw [mixingAtTarget, componentAtTarget, metaAtTarget] at supportAt
      have probability := programI.kernel_isProbability (encoding.encode parameter)
      rw [show programI.kernel (encoding.encode parameter) = _
          from Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind mixingProgramI
            componentProgramI (encoding.encode parameter)] at probability
      obtain ⟨isDensity, properlyWeighted⟩ := ravi_forward_mixture
        (referenceFinite.sfinite.measure parameter) (latentFinite.sfinite.measure parameter)
        (MeasurableMap.comp mixingWeightMeasurable (Kernel.pair_left_measurable parameter))
        (mixingAtTarget.symm.trans (codeDensity_eq mixingAgreement (mixingIsDensity parameter)))
        componentFinite
        (MeasurableMap.comp componentWeightMeasurable (pairBelow_measurable parameter))
        (fun other => (law_target_reading_apply componentDensity componentProgramI
          (parameter, other)).symm.trans
            (codeDensity_eq componentAgreement (componentIsDensity (parameter, other))))
        probability (fun value => metaProgramI.kernel_isProbability (value, encoding.encode parameter))
        metaFinite (MeasurableMap.comp metaWeightMeasurable (pairBelow_measurable parameter))
        (fun value => (law_target_reading_apply metaDensity metaProgramI (parameter, value)).symm.trans
          (codeDensity_eq metaAgreement (metaIsDensity (parameter, value))))
        (supportAt componentFinite metaFinite)
      refine ⟨(Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind mixingProgramI
            componentProgramI (encoding.encode parameter)).trans
          isDensity,
        ?_⟩
      rw [raviForward_delivers mixingSamplerI componentSamplerI mixingDensityI componentDensityI
          metaDensityI
          ((congrArg (fun kernel : Kernel source latentType.space => kernel parameter)
              (mixingSamplerKernel.trans mixingExact)).trans
            (law_target_reading_apply mixingSampler mixingProgramI parameter))
          (fun draw =>
            (congrArg (fun kernel : Kernel (Space.product source latentType.space)
                result.space =>
                  kernel (parameter, draw)) (componentSamplerKernel.trans componentExact)).trans
              (law_target_reading_apply componentSampler componentProgramI (parameter, draw)))
          componentFinite
          (fun draw => by exact mixingLaw (parameter, draw))
          (fun draw point => by exact componentLaw ((parameter, draw), point))
          (fun point draw => by exact metaLaw ((parameter, point), draw))]
      exact properlyWeighted
    apply law_view_of programI
    refine ⟨(step.kernel).precomp encoding.encode encoding.measurable,
      ⟨density, ⟨densityMeasurable, fun parameter => (forward parameter).1⟩,
        fun parameter => ⟨?_, (forward parameter).2⟩⟩,
      ⟨step, rfl⟩⟩
    exact Measure.finite_ae_of_density (Kernel.jointly_measurable_slice densityMeasurable parameter)
      (forward parameter).1
      (programI.kernel_isProbability (encoding.encode parameter)).to_finite.univ_finite

/-- RAVI's reverse template. At a handed point `x` it draws `u` from the meta
program `R[x]` and returns `m(u) k(x | u) / r(u | x)`, reading `t / 0` as
zero. Its mean at `x` is a density of the mixture `Q = let u ← M in K[u]`
against the reference, under the measure-form support condition
(`ravi_reverse_mixture`). It is not registered: no goal determines the meta
program. -/
@[macro_inline] def raviReverse {environment : FirstOrderContext context} {result : FirstOrder ty}
    {latent : Ty} {latentType : FirstOrder latent} {encoding : Encoding source environment}
    {mixing : context ⊢ Prob latent} {component : (context, latent) ⊢ Prob ty}
    {metaProgram : (context, ty) ⊢ Prob latent} {reference : Kernel source result.space}
    {latentReference : Kernel source latentType.space}
    [referenceFinite : Weighted.Answer.SFiniteKernel reference]
    [latentFinite : Weighted.Answer.SFiniteKernel latentReference]
    (metaSampler : Exact.Encoded.SampleAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) metaProgram
      (Encoding.extend result (inner := encoding)))
    (mixingDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Exact.Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProgram
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment latentType mixing)
    (componentMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result component)
    (metaMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaProgram)
    (support : RaviReverseSupport
      (familyView source environment latentType encoding.encode encoding.measurable
        mixingDensity.target)
      (familyView (Space.product source latentType.space)
        (FirstOrderContext.cons latentType environment) result
        (Encoding.extend latentType (inner := encoding)).encode
        (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space) (FirstOrderContext.cons result environment)
        latentType (Encoding.extend result (inner := encoding)).encode
        (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    ChurchDensityEstimateAnswer source environment result .prob (.bind mixing component) reference
      encoding where
  exhibit := Code.raviReverse metaSampler.exhibit mixingDensity.exhibit componentDensity.exhibit
    metaDensity.exhibit
  holds := by
    obtain ⟨mixingWeight, ⟨mixingDensityI, mixingLaw⟩, mixingAgreement⟩ :=
      mixingDensity.realization
    obtain ⟨componentWeight, ⟨componentDensityI, componentLaw⟩, componentAgreement⟩ :=
      componentDensity.realization
    obtain ⟨metaWeight, ⟨metaDensityI, metaLaw⟩, metaAgreement⟩ := metaDensity.realization
    let metaSampler := Exact.Sampler.Law.toKernel latentType metaSampler
    obtain ⟨metaSamplerI, metaSamplerKernel⟩ := metaSampler.realization
    obtain ⟨metaExact, _⟩ := metaSampler.satisfaction
    obtain ⟨mixingMeasurable, mixingIsDensity⟩ :=
      (Core.Request.pullback_sat _ _ _ _).mp mixingDensity.satisfaction
    obtain ⟨componentMeasurable, componentIsDensity⟩ :=
      (Core.Request.pullback_sat _ _ _ _).mp componentDensity.satisfaction
    obtain ⟨metaMeasurable, metaIsDensity⟩ :=
      (Core.Request.pullback_sat _ _ _ _).mp metaDensity.satisfaction
    let mixingProgramI := mixingMeaning
    let componentProgramI := componentMeaning
    let metaProgramI := metaMeaning
    have mixingWeightMeasurable : MeasurableMap (Space.product source latentType.space)
        nonnegativeBorel mixingWeight := codeWeight_measurable mixingAgreement mixingMeasurable
    have componentWeightMeasurable : MeasurableMap
        (Space.product (Space.product source latentType.space) result.space) nonnegativeBorel
        componentWeight := codeWeight_measurable componentAgreement componentMeasurable
    have metaWeightMeasurable : MeasurableMap
        (Space.product (Space.product source result.space) latentType.space) nonnegativeBorel
        metaWeight := codeWeight_measurable metaAgreement metaMeasurable
    let programI : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
        (.bind mixing component) := mixingProgramI.bind componentProgramI
    let step := raviReverseFirstOrder (environment := environment) (result := result)
      (latentType := latentType) metaSamplerI mixingDensityI componentDensityI metaDensityI
    let estimate : (α × ty.denote base) × latent.denote base → NNReal := fun triple =>
      NNReal.mul
        (NNReal.mul (mixingWeight (triple.1.1, triple.2))
          (componentWeight ((triple.1.1, triple.2), triple.1.2)))
        (NNReal.div NNReal.one (metaWeight triple))
    have estimateMeasurable : MeasurableMap
        (Space.product (Space.product source result.space) latentType.space) nonnegativeBorel
        estimate :=
      weight_mul_measurable
        (weight_mul_measurable (MeasurableMap.comp mixingWeightMeasurable outerThird_measurable)
          (MeasurableMap.comp componentWeightMeasurable innerSwap_measurable))
        (weight_inverse_measurable metaWeightMeasurable)
    let density : α → ty.denote base → ENNReal := fun parameter value =>
      lintegral (metaProgramI.kernel (value, encoding.encode parameter)) fun other =>
        ENNReal.finite (estimate ((parameter, value), other))
    have densityMeasurable : ENNRealMeasurable (Space.product source result.space)
        (fun pair => density pair.1 pair.2) :=
      Kernel.lintegral_measurable_joint
        (metaProgramI.kernel.precomp _ (Encoding.extend result (inner := encoding)).measurable)
        (metaProgramI.kernel_isSFinite.precomp _ _)
        (function := fun pair other => ENNReal.finite (estimate (pair, other)))
        (finite_weight_measurable estimateMeasurable)
    apply law_view_of programI
    refine ⟨(step.kernel).precomp _ (Encoding.extend result (inner := encoding)).measurable,
      ⟨density, ⟨densityMeasurable, fun parameter => ?_⟩,
        ⟨fun pair => (step.kernel_isProbability _), fun pair => ?_⟩⟩,
      ⟨step, rfl⟩⟩
    · have componentFinite := componentProgramI.kernel_isSFinite.precomp
        (fun other => (other, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity latentType.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter)))
      have metaFinite := metaProgramI.kernel_isSFinite.precomp
        (fun value => (value, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter)))
      have mixingAtTarget : familyView source environment latentType encoding.encode
            encoding.measurable mixingDensity.target parameter =
          mixingProgramI.kernel (encoding.encode parameter) :=
        law_target_reading_apply mixingDensity mixingProgramI parameter
      have componentAtTarget :
          (familyView (Space.product source latentType.space)
                  (FirstOrderContext.cons latentType environment) result
                  (Encoding.extend latentType (inner := encoding)).encode
                  (Encoding.extend latentType (inner := encoding)).measurable
                  componentDensity.target).precomp
                (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter) =
              componentProgramI.kernel.precomp (fun other => (other, encoding.encode parameter))
                (Space.pair_measurable (MeasurableMap.identity latentType.space)
                  (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
        Kernel.ext fun other =>
          law_target_reading_apply componentDensity componentProgramI (parameter, other)
      have metaAtTarget :
          (familyView (Space.product source result.space)
                  (FirstOrderContext.cons result environment) latentType
                  (Encoding.extend result (inner := encoding)).encode
                  (Encoding.extend result (inner := encoding)).measurable
                  metaDensity.target).precomp
                (fun value => (parameter, value)) (Kernel.pair_left_measurable parameter) =
              metaProgramI.kernel.precomp (fun value => (value, encoding.encode parameter))
                (Space.pair_measurable (MeasurableMap.identity result.space)
                  (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
        Kernel.ext fun value => law_target_reading_apply metaDensity metaProgramI (parameter, value)
      have supportAt := support parameter
      rw [mixingAtTarget, componentAtTarget, metaAtTarget] at supportAt
      have isDensity := ravi_reverse_mixture (referenceFinite.sfinite.measure parameter)
        (latentFinite.sfinite.measure parameter)
        (MeasurableMap.comp mixingWeightMeasurable (Kernel.pair_left_measurable parameter))
        (mixingAtTarget.symm.trans (codeDensity_eq mixingAgreement (mixingIsDensity parameter)))
        componentFinite
        (MeasurableMap.comp componentWeightMeasurable (pairBelow_measurable parameter))
        (fun other =>
          (law_target_reading_apply componentDensity componentProgramI
              (parameter, other)).symm.trans
            (codeDensity_eq componentAgreement (componentIsDensity (parameter, other))))
        metaFinite (MeasurableMap.comp metaWeightMeasurable (pairBelow_measurable parameter))
        (fun value =>
          (law_target_reading_apply metaDensity metaProgramI (parameter, value)).symm.trans
            (codeDensity_eq metaAgreement (metaIsDensity (parameter, value))))
        (supportAt componentFinite metaFinite)
      exact (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind mixingProgramI
          componentProgramI (encoding.encode parameter)).trans
        isDensity
    · change lintegral ((step.kernel (pair.2, encoding.encode pair.1))) _ = _
      rw [raviReverse_delivers (environment := environment) (result := result) metaSamplerI
          mixingDensityI componentDensityI metaDensityI
          (fun draw => by exact mixingLaw (pair.1, draw))
          (fun draw => by exact componentLaw ((pair.1, draw), pair.2))
          (fun draw => by exact metaLaw (pair, draw))
          (MeasurableMap.comp estimateMeasurable (Kernel.pair_left_measurable pair)),
        lintegral_map _ _ _ (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel))]
      have samplerAt : metaSamplerI.kernel (pair.2, encoding.encode pair.1) =
          metaProgramI.kernel (pair.2, encoding.encode pair.1) :=
        (congrArg
            (fun kernel : Kernel (Space.product source result.space) latentType.space =>
              kernel pair)
            (metaSamplerKernel.trans metaExact)).trans
          (law_target_reading_apply metaSampler metaProgramI pair)
      rw [samplerAt]

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- Weighted reciprocal-sampler rule at arbitrary QBS encoding and result type:
dividing each drawn weight of a properly weighted sampler by an exact finite
density yields draws properly weighted for the reference restricted to the
positive-density support. -/
@[macro_inline, conversion Core.Rules.Rank.qualifiedGeneral, trust_claim] def reciprocalOfWeightedAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade} {program : Code context grade ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (sampler : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty) program)
    (density : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) program) :
    Core.Law.LawAnswer (Weighted.Estimate.reciprocalAt encode ty reference) program where
  exhibit := Code.reciprocalOfWeighted sampler.exhibit density.exhibit
  holds := by
    obtain ⟨samplerTarget, samplerWitness, samplerDen, samplerSat, samplerSafe, samplerReal⟩ :=
      sampler.holds
    let samplerW : Core.Law.LawFamily (environment context) (space (.product ty (.real .nonneg))) :=
      samplerWitness
    obtain ⟨densityTarget, densityWitness, densityDen, densitySat, densitySafe, densityReal⟩ :=
      density.holds
    let densityW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := densityWitness
    have hSameTarget : densityTarget = samplerTarget :=
      (Core.Law.churchLawSubject context grade ty).functional densityDen samplerDen
    rw [hSameTarget] at densitySat
    let densLift := density.exhibit.rename
      (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (Ty.product ty (.real .nonneg))))
    let densLiftSafe : Safe densLift Measure.Set.univ :=
      Safe.rename density.exhibit _ densitySafe
    let inner3Safe : Safe (.bind densLift (.ret Code.quotientDraw)) Measure.Set.univ :=
      Safe.bind densLiftSafe (Safe.ret Code.quotientDraw_safe)
    let projSafe : Safe (.ret (.projectFirst (.var .head)) :
        Code (Ty.product ty (.real .nonneg) :: context) .prob ty) Measure.Set.univ :=
      Safe.ret (Safe.projectFirst (Safe.var .head))
    let inner2Safe : Safe (.bind (.ret (.projectFirst (.var .head)))
        (.bind densLift (.ret Code.quotientDraw))) Measure.Set.univ :=
      Safe.bind projSafe inner3Safe
    let stepSafe : Safe (Code.reciprocalOfWeighted sampler.exhibit density.exhibit) Measure.Set.univ :=
      Safe.bind samplerSafe inner2Safe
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
    refine ⟨samplerTarget, Hom.comp (Laws.embed .prob (space (.product ty (.real .nonneg))))
        (meaning (Code.reciprocalOfWeighted sampler.exhibit density.exhibit) stepSafe),
      samplerDen, ⟨densityW, densitySat, fun x => ⟨?_, ?_⟩⟩, ⟨stepSafe, rfl⟩⟩
    · refine Measure.ae_of_forall fun y hTop => ?_
      obtain ⟨w, _, hFin⟩ := densityReal x y
      change densityW (y, x) = ENNReal.top at hTop
      rw [← hFin] at hTop
      exact nomatch hTop
    · have hSamplerLane :
          SFinite.bind
              (Laws.embed .prob (space (.product ty (.real .nonneg)))
                (meaning sampler.exhibit samplerSafe (encode x)))
              (SFinite.weightedLane (space ty)) =
            SFinite.weight (Density.Law.sectionWeight densityW x) (reference x) := by
        have hS : SFinite.bind (samplerW (encode x)) (SFinite.weightedLane (space ty)) =
            samplerTarget (encode x) := samplerSat x
        exact ((congrArg (fun f => SFinite.bind (f (encode x)) (SFinite.weightedLane (space ty)))
            samplerReal).symm.trans hS).trans (densitySat x)
      have hWeightedLane :
          SFinite.bind
              (Laws.embed .prob (space (.product ty (.real .nonneg)))
                (meaning (Code.reciprocalOfWeighted sampler.exhibit density.exhibit) stepSafe
                  (encode x)))
              (SFinite.weightedLane (space ty)) =
            SFinite.weight (Density.Law.sectionWeight invMean x)
              (SFinite.weight (Density.Law.sectionWeight densityW x) (reference x)) := by
        rw [← hSamplerLane]
        unfold Code.reciprocalOfWeighted
        erw [bind_embed_everywhere sampler.exhibit _ stepSafe samplerSafe inner2Safe (encode x),
          SFinite.bind_assoc, SFinite.weight_bind]
        refine congrArg (SFinite.bind _) (Hom.ext fun lane => ?_)
        change SFinite.bind
            (Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning (.bind (.ret (.projectFirst (.var .head)))
                  (.bind densLift (.ret Code.quotientDraw))) inner2Safe (lane, encode x)))
            (SFinite.weightedLane (space ty)) =
          SFinite.weight (Density.Law.sectionWeight invMean x)
            (SFinite.weightedLane (space ty) lane)
        erw [bind_embed_everywhere (.ret (.projectFirst (.var .head))) _ inner2Safe projSafe
            inner3Safe (lane, encode x),
          Safe.Rules.ret_everywhere_of _ projSafe (Safe.projectFirst (Safe.var .head))
            (lane, encode x),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        let projVal : Val (Ty.product ty (.real .nonneg) :: context) ty := .projectFirst (.var .head)
        have hProj : meaning projVal (Safe.projectFirst (Safe.var .head)) (lane, encode x) = lane.1 := by
          rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply]
          rfl
        change SFinite.bind
            (Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning (.bind densLift (.ret Code.quotientDraw)) inner3Safe
                (meaning projVal (Safe.projectFirst (Safe.var .head)) (lane, encode x),
                  lane, encode x)))
            (SFinite.weightedLane (space ty)) = _
        rw [hProj]
        erw [bind_embed_everywhere densLift (.ret Code.quotientDraw) inner3Safe densLiftSafe
            (Safe.ret Code.quotientDraw_safe) (lane.1, lane, encode x)]
        have hDensLift : meaning densLift densLiftSafe (lane.1, lane, encode x) =
            meaning density.exhibit densitySafe (lane.1, encode x) :=
          rename_at density.exhibit densitySafe _ densLiftSafe (lane.1, lane, encode x)
            (lane.1, encode x) fun boundVar => by cases boundVar <;> rfl
        obtain ⟨w, hLaw, _⟩ := densityReal x lane.1
        rw [hDensLift, hLaw, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        change SFinite.bind
            (Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning (.ret Code.quotientDraw) (Safe.ret Code.quotientDraw_safe)
                (w, lane.1, lane, encode x)))
            (SFinite.weightedLane (space ty)) = _
        rw [Safe.Rules.ret_everywhere_of Code.quotientDraw (Safe.ret Code.quotientDraw_safe)
            Code.quotientDraw_safe (w, lane.1, lane, encode x),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        have hQuotPair : meaning Code.quotientDraw Code.quotientDraw_safe
            (w, lane.1, lane, encode x) = (lane.1, NNReal.div lane.2 w) := by
          unfold Code.quotientDraw
          erw [Safe.Rules.pair_apply _ _ Code.quotientDraw_safe (Safe.var (.tail .head))
            (Ratio.weightQuotient_safe (Safe.projectSecond (Safe.var (.tail (.tail .head))))
              (Safe.var .head))]
          refine Prod.ext ?_ ?_
          · rw [Safe.Values.var_apply
                (context := .real .nonneg :: ty :: Ty.product ty (.real .nonneg) :: context)
                (.tail .head) (Safe.var (.tail .head)) (w, lane.1, lane, encode x)]
            rfl
          · rw [Ratio.weightQuotient_meaning (.projectSecond (.var (.tail (.tail .head))))
                Syntax.Binding.Renaming.id (.var .head) _
                (Safe.projectSecond (Safe.var (.tail (.tail .head)))) (Safe.var .head)
                (w, lane.1, lane, encode x) (w, lane.1, lane, encode x) (fun _ => rfl),
              Safe.Rules.projectSecond_apply _ _ (Safe.var (.tail (.tail .head))),
              Safe.Values.var_apply
                (context := .real .nonneg :: ty :: Ty.product ty (.real .nonneg) :: context)
                (.tail (.tail .head)) (Safe.var (.tail (.tail .head)))
                (w, lane.1, lane, encode x),
              Safe.Values.var_apply
                (context := .real .nonneg :: ty :: Ty.product ty (.real .nonneg) :: context)
                .head (Safe.var .head) (w, lane.1, lane, encode x)]
            rfl
        rw [hQuotPair]
        change SFinite.scale (space ty)
            (ENNReal.finite (NNReal.div lane.2 w), SFinite.pure (space ty) lane.1) =
          SFinite.weight (Density.Law.sectionWeight invMean x)
            (SFinite.scale (space ty) (ENNReal.finite lane.2, SFinite.pure (space ty) lane.1))
        rw [← SFinite.weight_const (ENNReal.finite lane.2) (SFinite.pure (space ty) lane.1),
          SFinite.weight_weight, SFinite.weight_pure]
        change SFinite.scale (space ty)
            (ENNReal.finite (NNReal.div lane.2 w), SFinite.pure (space ty) lane.1) =
          SFinite.scale (space ty)
            (ENNReal.mul (ENNReal.finite lane.2) (invMean (lane.1, x)),
              SFinite.pure (space ty) lane.1)
        rw [hInvMean x lane.1 w hLaw, ENNReal.finite_mul_finite]
        have hDivMul : NNReal.div lane.2 w = NNReal.mul lane.2 (NNReal.div NNReal.one w) := by
          have hW := Ch.Meaning.Measurable.WeightQuotient.weightQuotient_value lane.2 w
          have hDiv : NNReal.ofReal
              (Probability.Real.Construction.Dedekind.div
                (NNReal.toReal lane.2) (NNReal.toReal w)) =
              NNReal.div lane.2 w := by
            apply NNReal.ext
            rw [NNReal.toReal_div]
            exact NNReal.toReal_ofReal
              (Probability.Real.Construction.Dedekind.div_nonnegative
                lane.2.property w.property)
          exact hDiv.symm.trans hW
        rw [hDivMul]
      change (SFinite.bind
          (Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning (Code.reciprocalOfWeighted sampler.exhibit density.exhibit) stepSafe
              (encode x)))
          (SFinite.weightedLane (space ty))).val = _
      rw [hWeightedLane, SFinite.weight_weight, SFinite.weight_val]
      let supp : (space ty).Carrier → Prop :=
        fun y => Density.Law.sectionWeight densityW x y ≠ ENNReal.zero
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

end LawQBS

end RePPL.Inference.Weighted.Estimators.Reciprocal
