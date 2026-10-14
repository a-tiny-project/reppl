import RePPL.Ag.Templates.Estimate
import Problib.Inference.Ravi

/-! Reciprocal samplers from weighted draws.

A reciprocal sampler for a program `γ` against a reference `ν` supplies the
denominator `1/q(x)` at a point it drew itself. A properly weighted sampler for
`γ` supplies weighted draws whose barycenter is `γ`'s unnormalized measure, and
an exact density `g` of `γ` against `ν` divides it back to `ν`.

* `reciprocalOfWeighted` draws `(x, w)` from the properly weighted sampler,
  reads the density code at `x`, and returns `(x, w / g(x))`, reading `t / 0` as
  zero as `Code.densityQuotientValue` does. Its contract is Problib's
  `properlyWeighted_weighted_reciprocal`: weights properly weighted for
  `ν.withDensity g` and divided by `g` at the draw are properly weighted for `ν`
  restricted to `{g ≠ 0}`. The density is read from finite code, so the
  request's finiteness conjunct holds everywhere (`finite_ae_of_code`). It is
  registered at priority 1000, below `reciprocalOfExact`, so a probability
  program with an exact sampler keeps the exact embedding.
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- The draw `x` with `w / g`. Beneath it sit the weighted draw `(x, w)`, the
draw `x` read off it, and the density value `g` read at `x`. Church has no
nonnegative division, so the quotient divides the real readings and clamps
once, and it reads `w / 0` as zero. -/
def Code.quotientDraw {context : Ctx} {ty : Ty} :
    (context, Ty.product ty .nnreal, ty, ℝ≥0) ⊢ Ty.product ty .nnreal :=
  .pair (.var (.tail .head))
    (.toNNReal (.realDiv (.nnrealToReal (Val.snd (.var (.tail (.tail .head)))))
      (.nnrealToReal (.var .head))))

/-- One reciprocal draw from a weighted sampler: run the sampler, read the
density code at its draw beneath the weighted pair, and divide the weight by
the density's value. -/
def Code.reciprocalOfWeighted {context : Ctx} {ty : Ty}
    (sampler : context ⊢ Prob (Ty.product ty .nnreal)) (density : (context, ty) ⊢ Prob ℝ≥0) :
    context ⊢ Prob (Ty.product ty .nnreal) :=
  .bind sampler (.bind (.ret (Val.fst (.var .head)))
    (.bind (density.rename (Renaming.lift (Renaming.weaken _))) (.ret Code.quotientDraw)))

/-- The meta density's environment beneath RAVI's forward draws: the latent
`u` and the value `x`, in the meta code's order, read beneath the density
values `m` and `k` and the two draws. -/
def Renaming.raviForwardMeta {context : Ctx} {ty latent : Ty} :
    Renaming (latent :: ty :: context) (.nnreal :: .nnreal :: ty :: latent :: context) :=
  Renaming.extend (Renaming.extend
    (Renaming.skip _ (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _))))
    (.tail (.tail .head))) (.tail (.tail (.tail .head)))

/-- The component density's environment beneath RAVI's reverse draw: the value
`x` above the latent `u`, read beneath the mixing density's value `m`, the
draw `u` and the handed point `x`. -/
def Renaming.raviReverseComponent {context : Ctx} {ty latent : Ty} :
    Renaming (ty :: latent :: context) (.nnreal :: latent :: ty :: context) :=
  Renaming.extend (Renaming.extend (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _)))
    (.tail .head)) (.tail (.tail .head))

/-- RAVI's forward return: the value `x` with `r / (m k)`. Beneath it sit the
meta density `r`, the component density `k`, the mixing density `m`, the value
`x` and the latent `u`. It reads `r / 0` as zero. -/
def Code.raviForwardDraw {context : Ctx} {ty latent : Ty} :
    (context, latent, ty, ℝ≥0, ℝ≥0, ℝ≥0) ⊢ Ty.product ty .nnreal :=
  .pair (.var (.tail (.tail (.tail .head))))
    (.toNNReal (.realDiv (.nnrealToReal (.var .head))
      (.nnrealToReal (.nnrealMul (.var (.tail (.tail .head))) (.var (.tail .head))))))

/-- RAVI's reverse estimate: `m k / r`, reading `t / 0` as zero. Beneath it sit
the meta density `r`, the component density `k` and the mixing density `m`. -/
def Code.raviEstimateValue {context : Ctx} : (context, ℝ≥0, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 :=
  .toNNReal (.realDiv (.nnrealToReal (.nnrealMul (.var (.tail (.tail .head))) (.var (.tail .head))))
    (.nnrealToReal (.var .head)))

/-- RAVI's forward draw for `Q = let u ← M in K[u]`: draw `u` from `M` and `x`
from `K[u]`, read the three densities at the draws, and return `x` with
`r(u | x) / (m(u) k(x | u))`. -/
def Code.raviForward {context : Ctx} {ty latent : Ty}
    (mixingSampler : context ⊢ Prob latent) (componentSampler : (context, latent) ⊢ Prob ty)
    (mixingDensity : (context, latent) ⊢ Prob ℝ≥0)
    (componentDensity : (context, latent, ty) ⊢ Prob ℝ≥0)
    (metaDensity : (context, ty, latent) ⊢ Prob ℝ≥0) :
    context ⊢ Prob (Ty.product ty .nnreal) :=
  .bind mixingSampler (.bind componentSampler
    (.bind (mixingDensity.rename (Renaming.weaken _))
      (.bind (componentDensity.rename (Renaming.weaken _))
        (.bind (metaDensity.rename Renaming.raviForwardMeta) (.ret Code.raviForwardDraw)))))

/-- RAVI's reverse estimate at the handed point `x`: draw `u` from the meta
program `R[x]`, read the three densities, and return `m(u) k(x | u) / r(u | x)`. -/
def Code.raviReverse {context : Ctx} {ty latent : Ty}
    (metaSampler : (context, ty) ⊢ Prob latent) (mixingDensity : (context, latent) ⊢ Prob ℝ≥0)
    (componentDensity : (context, latent, ty) ⊢ Prob ℝ≥0)
    (metaDensity : (context, ty, latent) ⊢ Prob ℝ≥0) :
    (context, ty) ⊢ Prob ℝ≥0 :=
  .bind metaSampler
    (.bind (mixingDensity.rename (Renaming.lift (Renaming.weaken _)))
      (.bind (componentDensity.rename Renaming.raviReverseComponent)
        (.bind (metaDensity.rename (Renaming.skip _ (Renaming.weaken _)))
          (.ret Code.raviEstimateValue))))

theorem Code.raviForwardDraw_pure {context : Ctx} {ty latent : Ty} (total : ty.total = true) :
    Pure (Code.raviForwardDraw (context := context) (ty := ty) (latent := latent)) := by
  change Phrase.admitted _ = true
  simp_all [Code.raviForwardDraw, Phrase.admitted, Ty.total]

theorem Code.raviEstimateValue_pure {context : Ctx} :
    Pure (Code.raviEstimateValue (context := context)) := by
  change Phrase.admitted _ = true
  simp [Code.raviEstimateValue, Phrase.admitted, Ty.total]

theorem Code.quotientDraw_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Pure (Code.quotientDraw (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.quotientDraw, Phrase.admitted, Ty.total]

namespace Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Inference (weightSpace)

@[simp] theorem Renaming.raviForwardMeta_eval {context : Ctx} {ty latent : Ty}
    (kValue mValue : NNReal) (point : ty.denote base) (draw : latent.denote base)
    (input : Env base context) :
    Renaming.eval base (Renaming.raviForwardMeta (context := context) (ty := ty)
        (latent := latent))
      ((kValue, (mValue, (point, (draw, input)))) :
        Env base (.nnreal :: .nnreal :: ty :: latent :: context)) =
      (draw, (point, input)) := by
  simp [Renaming.raviForwardMeta, Var.get]

@[simp] theorem Renaming.raviReverseComponent_eval {context : Ctx} {ty latent : Ty}
    (mValue : NNReal) (draw : latent.denote base) (point : ty.denote base)
    (input : Env base context) :
    Renaming.eval base (Renaming.raviReverseComponent (context := context) (ty := ty)
        (latent := latent))
      ((mValue, (draw, (point, input))) : Env base (.nnreal :: latent :: ty :: context)) =
      (point, (draw, input)) := by
  simp [Renaming.raviReverseComponent, Var.get]

/-- The quotient Church computes is the weight times the density's
reciprocal, both read as zero at a zero density. -/
theorem importanceWeightValue_eq_mul (weight value : NNReal) :
    importanceWeightValue weight value = NNReal.mul weight (NNReal.div NNReal.one value) := by
  apply NNReal.ext
  change (NNReal.ofReal (div weight.toReal value.toReal)).toReal = _
  refine (NNReal.toReal_ofReal (div_nonnegative weight.property value.property)).trans ?_
  rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one, div_eq_mul_inverse,
    div_eq_mul_inverse, Problib.Real.Construction.Dedekind.one_mul]
  rfl

/-- The returned pair is measurable in the density value, the draw and the
weighted pair. -/
theorem quotientDraw_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueMeasurable
      (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result
        (FirstOrderContext.cons (.product result .nnreal) environment)))
      (.product result .nnreal) Code.quotientDraw (Code.quotientDraw_pure result.total) := by
  intro set
  let inner := FirstOrderContext.cons .nnreal (FirstOrderContext.cons result
    (FirstOrderContext.cons (.product result .nnreal) environment))
  exact ValueMeasurable.pair (ValueMeasurable.var inner (.tail .head))
    (ValueMeasurable.toNNReal (ValueMeasurable.realDiv
      (ValueMeasurable.nnrealToReal (ValueMeasurable.snd (leftType := result)
        (rightType := .nnreal) (ValueMeasurable.var inner (.tail (.tail .head)))))
      (ValueMeasurable.nnrealToReal (ValueMeasurable.var inner .head))))

/-- RAVI's forward return is measurable in the values beneath it. -/
theorem raviForwardDraw_measurable {context : Ctx} {ty latent : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (latentType : FirstOrder latent) :
    ValueMeasurable
      (FirstOrderContext.cons .nnreal (FirstOrderContext.cons .nnreal
        (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result
          (FirstOrderContext.cons latentType environment)))))
      (.product result .nnreal) Code.raviForwardDraw (Code.raviForwardDraw_pure result.total) := by
  intro set
  let inner := FirstOrderContext.cons .nnreal (FirstOrderContext.cons .nnreal
    (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result
      (FirstOrderContext.cons latentType environment))))
  exact ValueMeasurable.pair (ValueMeasurable.var inner (.tail (.tail (.tail .head))))
    (ValueMeasurable.toNNReal (ValueMeasurable.realDiv
      (ValueMeasurable.nnrealToReal (ValueMeasurable.var inner .head))
      (ValueMeasurable.nnrealToReal (ValueMeasurable.nnrealMul
        (ValueMeasurable.var inner (.tail (.tail .head)))
        (ValueMeasurable.var inner (.tail .head))))))

/-- RAVI's reverse estimate is measurable in the values beneath it. -/
theorem raviEstimateValue_measurable {context : Ctx} (environment : FirstOrderContext context) :
    ValueMeasurable
      (FirstOrderContext.cons .nnreal (FirstOrderContext.cons .nnreal
        (FirstOrderContext.cons .nnreal environment)))
      .nnreal Code.raviEstimateValue Code.raviEstimateValue_pure := by
  intro set
  let inner := FirstOrderContext.cons .nnreal (FirstOrderContext.cons .nnreal
    (FirstOrderContext.cons .nnreal environment))
  exact ValueMeasurable.toNNReal (ValueMeasurable.realDiv
    (ValueMeasurable.nnrealToReal (ValueMeasurable.nnrealMul
      (ValueMeasurable.var inner (.tail (.tail .head)))
      (ValueMeasurable.var inner (.tail .head))))
    (ValueMeasurable.nnrealToReal (ValueMeasurable.var inner .head)))

section FirstOrderCompositions

open HigherOrder (FirstOrderInterpretation)

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty}

/-- The reciprocal draw's kernel is the weighted sampler's kernel with each
weight multiplied by the reciprocal of the value the density code reads at the
draw, at any first-order interpretations of the draw, the sampler and the
density code. -/
@[trust_claim] theorem reciprocalOfWeighted_kernel
    {sampler : context ⊢ Prob (Ty.product ty .nnreal)} {density : (context, ty) ⊢ Prob ℝ≥0}
    (delivered : FirstOrderInterpretation environment (.product result .nnreal)
      (Code.reciprocalOfWeighted sampler density))
    (samplerMeaning : FirstOrderInterpretation environment (.product result .nnreal) sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, densityMeaning.kernel (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    delivered.kernel input =
      (samplerMeaning.kernel input).map
        (fun draw => (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (weight draw.1))))
        (Problib.Inference.density_weight_measurable
          (Problib.Inference.weight_inverse_measurable weightMeasurable)) := by
  obtain ⟨firstPure, -⟩ : ∃ pure, ValueMeasurable
      (FirstOrderContext.cons (FirstOrder.product result FirstOrder.nnreal) environment) result
      (Val.fst (.var .head)) pure :=
    ⟨_, ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
      (ValueMeasurable.var _ .head)⟩
  have first : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product result FirstOrder.nnreal) environment) result
      (.ret (Val.fst (.var .head))) :=
    ⟨show HigherOrder.Interpretable (Val.fst (.var .head)) from
      HigherOrder.Interpretable.of_pure firstPure⟩
  have densityRead : FirstOrderInterpretation
      (FirstOrderContext.cons result
        (FirstOrderContext.cons (FirstOrder.product result FirstOrder.nnreal) environment))
      .nnreal (density.rename (Renaming.lift (Renaming.weaken _))) :=
    densityMeaning.rename _ _
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.nnreal (FirstOrderContext.cons result
        (FirstOrderContext.cons (FirstOrder.product result FirstOrder.nnreal) environment)))
      (.product result .nnreal) (.ret Code.quotientDraw) :=
    ⟨show HigherOrder.Interpretable (Code.quotientDraw (context := context) (ty := ty)) from
      HigherOrder.Interpretable.of_pure (Code.quotientDraw_pure result.total)⟩
  refine (FirstOrderInterpretation.kernel_bind_apply (FirstOrder.product result FirstOrder.nnreal)
    delivered input).trans ?_
  refine (congrArg (Measure.bind (samplerMeaning.kernel input))
    (Kernel.ext fun draw => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_bind_point result _ first
    (densityRead.bind returned) (value := draw.1)
    ((FirstOrderInterpretation.kernel_ret_eval firstPure first (draw, input)).trans
      (by rfl))).trans ?_
  refine (FirstOrderInterpretation.kernel_bind_point FirstOrder.nnreal _ densityRead returned
    (value := weight draw.1) ?_).trans ?_
  · refine (FirstOrderInterpretation.kernel_rename_apply densityRead densityMeaning _).trans ?_
    rw [Renaming.eval_lift, Renaming.eval_weaken]
    exact densityLaw draw.1
  · refine (FirstOrderInterpretation.kernel_ret_eval (Code.quotientDraw_pure result.total)
      returned _).trans ?_
    change Measure.dirac _ (draw.1, importanceWeightValue draw.2 (weight draw.1)) = _
    rw [importanceWeightValue_eq_mul]

/-- The reciprocal draw is first-order interpretable when its weighted sampler
and its density code are. The projection and the returned pair are fixed pure
values. -/
@[trust_claim] theorem reciprocalOfWeightedFirstOrder
    {sampler : context ⊢ Prob (Ty.product ty .nnreal)} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment (.product result .nnreal) sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      .nnreal density) :
    FirstOrderInterpretation environment (.product result .nnreal)
      (Code.reciprocalOfWeighted sampler density) := by
  obtain ⟨firstPure, -⟩ : ∃ pure, ValueMeasurable
      (FirstOrderContext.cons (FirstOrder.product result FirstOrder.nnreal) environment) result
      (Val.fst (.var .head)) pure :=
    ⟨_, ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
      (ValueMeasurable.var _ .head)⟩
  have first : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product result FirstOrder.nnreal) environment) result
      (.ret (Val.fst (.var .head))) :=
    ⟨show HigherOrder.Interpretable (Val.fst (.var .head)) from
      HigherOrder.Interpretable.of_pure firstPure⟩
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.nnreal (FirstOrderContext.cons result
        (FirstOrderContext.cons (FirstOrder.product result FirstOrder.nnreal) environment)))
      (.product result .nnreal) (.ret Code.quotientDraw) :=
    ⟨show HigherOrder.Interpretable (Code.quotientDraw (context := context) (ty := ty)) from
      HigherOrder.Interpretable.of_pure (Code.quotientDraw_pure result.total)⟩
  exact samplerMeaning.bind (first.bind ((densityMeaning.rename _ _).bind returned))

/-- The reciprocal draw read first-order from its sampler's and its density
code's readings has the sampler's kernel with each weight multiplied by the
reciprocal of the density value at the draw. -/
@[trust_claim] theorem reciprocalOfWeighted_delivers
    {sampler : context ⊢ Prob (Ty.product ty .nnreal)} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : FirstOrderInterpretation environment (.product result .nnreal) sampler)
    (densityMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, densityMeaning.kernel (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    (reciprocalOfWeightedFirstOrder (result := result) samplerMeaning densityMeaning).kernel
        input =
      (samplerMeaning.kernel input).map
        (fun draw => (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (weight draw.1))))
        (Problib.Inference.density_weight_measurable
          (Problib.Inference.weight_inverse_measurable weightMeasurable)) :=
  reciprocalOfWeighted_kernel _ samplerMeaning densityMeaning densityLaw weightMeasurable

variable {latent : Ty} {latentType : FirstOrder latent}
  {mixingSampler : context ⊢ Prob latent} {componentSampler : (context, latent) ⊢ Prob ty}
  {metaSampler : (context, ty) ⊢ Prob latent} {mixingDensity : (context, latent) ⊢ Prob ℝ≥0}
  {componentDensity : (context, latent, ty) ⊢ Prob ℝ≥0}
  {metaDensity : (context, ty, latent) ⊢ Prob ℝ≥0}

/-- RAVI's forward kernel is the semiproduct of the mixing and component
samplers, each pair `(u, x)` sent to `x` with `r(u | x) / (m(u) k(x | u))`, at
any first-order interpretations of the draw, the two samplers and the three
density codes. -/
@[trust_claim] theorem raviForward_kernel
    (delivered : FirstOrderInterpretation environment (.product result .nnreal)
      (Code.raviForward mixingSampler componentSampler mixingDensity componentDensity
        metaDensity))
    (mixingSamplerMeaning : FirstOrderInterpretation environment latentType mixingSampler)
    (componentSamplerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result componentSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) .nnreal mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)) .nnreal
      componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)) .nnreal
      metaDensity)
    {input : Env base context}
    {mixing : Measure latentType.space} {component : Kernel latentType.space result.space}
    (mixingSamplerLaw : mixingSamplerMeaning.kernel input = mixing)
    (componentSamplerLaw : ∀ draw, componentSamplerMeaning.kernel (draw, input) =
      component draw)
    (componentFinite : Kernel.IsSFinite component)
    {mixingWeight : latent.denote base → NNReal}
    {componentWeight : latent.denote base → ty.denote base → NNReal}
    {metaWeight : ty.denote base → latent.denote base → NNReal}
    (mixingLaw : ∀ draw, mixingDensityMeaning.kernel (draw, input) =
      Measure.dirac weightSpace (mixingWeight draw))
    (componentLaw : ∀ draw point, componentDensityMeaning.kernel (point, (draw, input)) =
      Measure.dirac weightSpace (componentWeight draw point))
    (metaLaw : ∀ point draw, metaDensityMeaning.kernel (draw, (point, input)) =
      Measure.dirac weightSpace (metaWeight point draw))
    (drawMeasurable : MeasurableMap (Space.product latentType.space result.space)
      (Space.product result.space weightSpace) (fun pair => (pair.2, NNReal.mul
        (metaWeight pair.2 pair.1)
        (NNReal.div NNReal.one (NNReal.mul (mixingWeight pair.1) (componentWeight pair.1 pair.2)))))) :
    delivered.kernel input =
      (mixing.semiproduct component componentFinite).map _ drawMeasurable := by
  have mixingRead : FirstOrderInterpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment))
      .nnreal (mixingDensity.rename (Renaming.weaken _)) :=
    mixingDensityMeaning.rename _ _
  have componentRead : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.nnreal
        (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)))
      .nnreal (componentDensity.rename (Renaming.weaken _)) :=
    componentDensityMeaning.rename _ _
  have metaRead : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.nnreal (FirstOrderContext.cons FirstOrder.nnreal
        (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment))))
      .nnreal (metaDensity.rename Renaming.raviForwardMeta) :=
    metaDensityMeaning.rename _ _
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.nnreal (FirstOrderContext.cons FirstOrder.nnreal
        (FirstOrderContext.cons FirstOrder.nnreal
          (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)))))
      (.product result .nnreal) (.ret Code.raviForwardDraw) :=
    ⟨show HigherOrder.Interpretable
        (Code.raviForwardDraw (context := context) (ty := ty) (latent := latent)) from
      HigherOrder.Interpretable.of_pure (Code.raviForwardDraw_pure result.total)⟩
  refine (FirstOrderInterpretation.kernel_bind_apply latentType delivered input).trans ?_
  rw [Measure.semiproduct, Measure.map_bind]
  change Measure.bind (mixingSamplerMeaning.kernel input) _ = _
  rw [mixingSamplerLaw]
  refine congrArg (Measure.bind mixing) (Kernel.ext fun draw => ?_)
  rw [Kernel.precomp_apply, Kernel.map_apply, Kernel.attach_apply, Measure.map_comp,
    ← componentSamplerLaw draw]
  refine (FirstOrderInterpretation.kernel_bind_apply
    (e := FirstOrderContext.cons latentType environment) result _ (draw, input)).trans ?_
  refine (congrArg (Measure.bind (componentSamplerMeaning.kernel (draw, input)))
    (Kernel.ext fun point => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_bind_point FirstOrder.nnreal _ mixingRead
    (componentRead.bind (metaRead.bind returned)) (value := mixingWeight draw) ?_).trans ?_
  · refine (FirstOrderInterpretation.kernel_rename_apply mixingRead mixingDensityMeaning _).trans ?_
    rw [Renaming.eval_weaken]
    exact mixingLaw draw
  refine (FirstOrderInterpretation.kernel_bind_point FirstOrder.nnreal _ componentRead
    (metaRead.bind returned) (value := componentWeight draw point) ?_).trans ?_
  · refine (FirstOrderInterpretation.kernel_rename_apply componentRead componentDensityMeaning
      _).trans ?_
    rw [Renaming.eval_weaken]
    exact componentLaw draw point
  refine (FirstOrderInterpretation.kernel_bind_point FirstOrder.nnreal _ metaRead returned
    (value := metaWeight point draw) ?_).trans ?_
  · refine (FirstOrderInterpretation.kernel_rename_apply metaRead metaDensityMeaning _).trans ?_
    rw [Renaming.raviForwardMeta_eval]
    exact metaLaw point draw
  refine (FirstOrderInterpretation.kernel_ret_eval (Code.raviForwardDraw_pure result.total)
    returned _).trans ?_
  change Measure.dirac _ (point, importanceWeightValue (metaWeight point draw)
    (NNReal.mul (mixingWeight draw) (componentWeight draw point))) = _
  rw [importanceWeightValue_eq_mul]

/-- RAVI's forward draw is first-order interpretable when its two samplers and
its three density codes are. The returned pair is a fixed pure value. -/
@[trust_claim] theorem raviForwardFirstOrder
    (mixingSamplerMeaning : FirstOrderInterpretation environment latentType mixingSampler)
    (componentSamplerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result componentSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) .nnreal mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)) .nnreal
      componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)) .nnreal
      metaDensity) :
    FirstOrderInterpretation environment (.product result .nnreal)
      (Code.raviForward mixingSampler componentSampler mixingDensity componentDensity
        metaDensity) :=
  mixingSamplerMeaning.bind (componentSamplerMeaning.bind
    ((mixingDensityMeaning.rename (Renaming.weaken _)
        (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment))).bind
      ((componentDensityMeaning.rename (Renaming.weaken _)
          (FirstOrderContext.cons FirstOrder.nnreal
            (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)))).bind
        ((metaDensityMeaning.rename Renaming.raviForwardMeta
            (FirstOrderContext.cons FirstOrder.nnreal (FirstOrderContext.cons FirstOrder.nnreal
              (FirstOrderContext.cons result
                (FirstOrderContext.cons latentType environment))))).bind
          ⟨show HigherOrder.Interpretable
              (Code.raviForwardDraw (context := context) (ty := ty) (latent := latent)) from
            HigherOrder.Interpretable.of_pure (Code.raviForwardDraw_pure result.total)⟩))))

/-- RAVI's forward draw read first-order from its parts' readings has the
semiproduct of the mixing and component samplers pushed to `x` with
`r(u | x) / (m(u) k(x | u))`. -/
@[trust_claim] theorem raviForward_delivers
    (mixingSamplerMeaning : FirstOrderInterpretation environment latentType mixingSampler)
    (componentSamplerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) result componentSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) .nnreal mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)) .nnreal
      componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)) .nnreal
      metaDensity)
    {input : Env base context}
    {mixing : Measure latentType.space} {component : Kernel latentType.space result.space}
    (mixingSamplerLaw : mixingSamplerMeaning.kernel input = mixing)
    (componentSamplerLaw : ∀ draw, componentSamplerMeaning.kernel (draw, input) =
      component draw)
    (componentFinite : Kernel.IsSFinite component)
    {mixingWeight : latent.denote base → NNReal}
    {componentWeight : latent.denote base → ty.denote base → NNReal}
    {metaWeight : ty.denote base → latent.denote base → NNReal}
    (mixingLaw : ∀ draw, mixingDensityMeaning.kernel (draw, input) =
      Measure.dirac weightSpace (mixingWeight draw))
    (componentLaw : ∀ draw point, componentDensityMeaning.kernel (point, (draw, input)) =
      Measure.dirac weightSpace (componentWeight draw point))
    (metaLaw : ∀ point draw, metaDensityMeaning.kernel (draw, (point, input)) =
      Measure.dirac weightSpace (metaWeight point draw))
    (drawMeasurable : MeasurableMap (Space.product latentType.space result.space)
      (Space.product result.space weightSpace) (fun pair => (pair.2, NNReal.mul
        (metaWeight pair.2 pair.1)
        (NNReal.div NNReal.one (NNReal.mul (mixingWeight pair.1) (componentWeight pair.1 pair.2)))))) :
    (raviForwardFirstOrder mixingSamplerMeaning componentSamplerMeaning mixingDensityMeaning
        componentDensityMeaning metaDensityMeaning).kernel input =
      (mixing.semiproduct component componentFinite).map _ drawMeasurable :=
  raviForward_kernel _ mixingSamplerMeaning componentSamplerMeaning mixingDensityMeaning
    componentDensityMeaning metaDensityMeaning mixingSamplerLaw componentSamplerLaw
    componentFinite mixingLaw componentLaw metaLaw drawMeasurable

/-- RAVI's reverse kernel at a handed point is the meta sampler's kernel there,
each draw `u` sent to `m(u) k(x | u) / r(u | x)`, at any first-order
interpretations of the estimate, the meta sampler and the three density
codes. -/
@[trust_claim] theorem raviReverse_kernel
    (delivered : FirstOrderInterpretation (FirstOrderContext.cons result environment) .nnreal
      (Code.raviReverse metaSampler mixingDensity componentDensity metaDensity))
    (metaSamplerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) .nnreal mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)) .nnreal
      componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)) .nnreal
      metaDensity)
    {point : ty.denote base} {input : Env base context}
    {mixingWeight componentWeight metaWeight : latent.denote base → NNReal}
    (mixingLaw : ∀ draw, mixingDensityMeaning.kernel (draw, input) =
      Measure.dirac weightSpace (mixingWeight draw))
    (componentLaw : ∀ draw, componentDensityMeaning.kernel (point, (draw, input)) =
      Measure.dirac weightSpace (componentWeight draw))
    (metaLaw : ∀ draw, metaDensityMeaning.kernel (draw, (point, input)) =
      Measure.dirac weightSpace (metaWeight draw))
    (estimateMeasurable : MeasurableMap latentType.space weightSpace (fun draw =>
      NNReal.mul (NNReal.mul (mixingWeight draw) (componentWeight draw))
        (NNReal.div NNReal.one (metaWeight draw)))) :
    delivered.kernel (point, input) =
      (metaSamplerMeaning.kernel (point, input)).map _ estimateMeasurable := by
  have mixingRead : FirstOrderInterpretation
      (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment))
      .nnreal (mixingDensity.rename (Renaming.lift (Renaming.weaken _))) :=
    mixingDensityMeaning.rename _ _
  have componentRead : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.nnreal
        (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)))
      .nnreal (componentDensity.rename Renaming.raviReverseComponent) :=
    componentDensityMeaning.rename _ _
  have metaRead : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.nnreal (FirstOrderContext.cons FirstOrder.nnreal
        (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment))))
      .nnreal (metaDensity.rename (Renaming.skip _ (Renaming.weaken _))) :=
    metaDensityMeaning.rename _ _
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.nnreal (FirstOrderContext.cons FirstOrder.nnreal
        (FirstOrderContext.cons FirstOrder.nnreal
          (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)))))
      .nnreal (.ret Code.raviEstimateValue) :=
    ⟨show HigherOrder.Interpretable
        (Code.raviEstimateValue (context := latent :: ty :: context)) from
      HigherOrder.Interpretable.of_pure Code.raviEstimateValue_pure⟩
  refine (FirstOrderInterpretation.kernel_bind_apply latentType delivered (point, input)).trans ?_
  refine (congrArg (Measure.bind (metaSamplerMeaning.kernel (point, input)))
    (Kernel.ext fun draw => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_bind_point FirstOrder.nnreal _ mixingRead
    (componentRead.bind (metaRead.bind returned)) (value := mixingWeight draw) ?_).trans ?_
  · refine (FirstOrderInterpretation.kernel_rename_apply mixingRead mixingDensityMeaning _).trans ?_
    rw [Renaming.eval_lift, Renaming.eval_weaken]
    exact mixingLaw draw
  refine (FirstOrderInterpretation.kernel_bind_point FirstOrder.nnreal _ componentRead
    (metaRead.bind returned) (value := componentWeight draw) ?_).trans ?_
  · refine (FirstOrderInterpretation.kernel_rename_apply componentRead componentDensityMeaning
      _).trans ?_
    rw [Renaming.raviReverseComponent_eval]
    exact componentLaw draw
  refine (FirstOrderInterpretation.kernel_bind_point FirstOrder.nnreal _ metaRead returned
    (value := metaWeight draw) ?_).trans ?_
  · refine (FirstOrderInterpretation.kernel_rename_apply metaRead metaDensityMeaning _).trans ?_
    rw [Renaming.eval_skip, Renaming.eval_weaken]
    exact metaLaw draw
  refine (FirstOrderInterpretation.kernel_ret_eval Code.raviEstimateValue_pure returned _).trans ?_
  change Measure.dirac _ (importanceWeightValue
    (NNReal.mul (mixingWeight draw) (componentWeight draw)) (metaWeight draw)) = _
  rw [importanceWeightValue_eq_mul]

/-- RAVI's reverse estimate is first-order interpretable when its meta sampler
and its three density codes are. The returned estimate is a fixed pure
value. -/
@[trust_claim] theorem raviReverseFirstOrder
    (metaSamplerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) .nnreal mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)) .nnreal
      componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)) .nnreal
      metaDensity) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) .nnreal
      (Code.raviReverse metaSampler mixingDensity componentDensity metaDensity) :=
  metaSamplerMeaning.bind
    ((mixingDensityMeaning.rename (Renaming.lift (Renaming.weaken _))
        (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment))).bind
      ((componentDensityMeaning.rename Renaming.raviReverseComponent
          (FirstOrderContext.cons FirstOrder.nnreal
            (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)))).bind
        ((metaDensityMeaning.rename (Renaming.skip _ (Renaming.weaken _))
            (FirstOrderContext.cons FirstOrder.nnreal (FirstOrderContext.cons FirstOrder.nnreal
              (FirstOrderContext.cons latentType
                (FirstOrderContext.cons result environment))))).bind
          ⟨show HigherOrder.Interpretable
              (Code.raviEstimateValue (context := latent :: ty :: context)) from
            HigherOrder.Interpretable.of_pure Code.raviEstimateValue_pure⟩)))

/-- RAVI's reverse estimate read first-order from its parts' readings has the
meta sampler's kernel at the handed point pushed to `m(u) k(x | u) / r(u | x)`. -/
@[trust_claim] theorem raviReverse_delivers
    (metaSamplerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result environment) latentType metaSampler)
    (mixingDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType environment) .nnreal mixingDensity)
    (componentDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)) .nnreal
      componentDensity)
    (metaDensityMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)) .nnreal
      metaDensity)
    {point : ty.denote base} {input : Env base context}
    {mixingWeight componentWeight metaWeight : latent.denote base → NNReal}
    (mixingLaw : ∀ draw, mixingDensityMeaning.kernel (draw, input) =
      Measure.dirac weightSpace (mixingWeight draw))
    (componentLaw : ∀ draw, componentDensityMeaning.kernel (point, (draw, input)) =
      Measure.dirac weightSpace (componentWeight draw))
    (metaLaw : ∀ draw, metaDensityMeaning.kernel (draw, (point, input)) =
      Measure.dirac weightSpace (metaWeight draw))
    (estimateMeasurable : MeasurableMap latentType.space weightSpace (fun draw =>
      NNReal.mul (NNReal.mul (mixingWeight draw) (componentWeight draw))
        (NNReal.div NNReal.one (metaWeight draw)))) :
    (raviReverseFirstOrder (environment := environment) (result := result)
        (latentType := latentType) metaSamplerMeaning mixingDensityMeaning
        componentDensityMeaning metaDensityMeaning).kernel (point, input) =
      (metaSamplerMeaning.kernel (point, input)).map _ estimateMeasurable :=
  raviReverse_kernel (environment := environment) (result := result)
    (latentType := latentType) _ metaSamplerMeaning mixingDensityMeaning
    componentDensityMeaning metaDensityMeaning mixingLaw componentLaw metaLaw estimateMeasurable

end FirstOrderCompositions

namespace Interpretation

variable {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
  (result : FirstOrder ty)

/-- Interpret the reciprocal draw from the weighted sampler and the density
code. -/
noncomputable def reciprocalOfWeighted {sampler : context ⊢ Prob (Ty.product ty .nnreal)}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Interpretation environment (.product result .nnreal) sampler)
    (densityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal density) :
    Interpretation environment (.product result .nnreal)
      (Code.reciprocalOfWeighted sampler density) :=
  samplerInterpretation.bind
    ((ret _ (ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
        (ValueMeasurable.var _ .head))).bind
      ((densityInterpretation.rename _ (Renaming.lift (Renaming.weaken _))).bind
        (ret _ (quotientDraw_measurable environment result))))

variable {environment result}

/-- The reciprocal draw's law is the weighted sampler's law with each weight
multiplied by the reciprocal of the value the density code reads at the draw. -/
theorem reciprocalOfWeighted_law {sampler : context ⊢ Prob (Ty.product ty .nnreal)}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Interpretation environment (.product result .nnreal) sampler)
    (densityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, ⟦densityInterpretation⟧ (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    ⟦reciprocalOfWeighted environment result samplerInterpretation densityInterpretation⟧ input =
      (⟦samplerInterpretation⟧ input).map
        (fun draw => (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (weight draw.1))))
        (Problib.Inference.density_weight_measurable
          (Problib.Inference.weight_inverse_measurable weightMeasurable)) := by
  have law := reciprocalOfWeighted_kernel
    (.ofInterpretation (reciprocalOfWeighted environment result samplerInterpretation
      densityInterpretation))
    (.ofInterpretation samplerInterpretation) (.ofInterpretation densityInterpretation)
    (input := input) (weight := weight) (fun point => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact densityLaw point) weightMeasurable
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

section Ravi

variable {latent : Ty} {latentType : FirstOrder latent}
  {mixingSampler : context ⊢ Prob latent} {componentSampler : (context, latent) ⊢ Prob ty}
  {metaSampler : (context, ty) ⊢ Prob latent} {mixingDensity : (context, latent) ⊢ Prob ℝ≥0}
  {componentDensity : (context, latent, ty) ⊢ Prob ℝ≥0}
  {metaDensity : (context, ty, latent) ⊢ Prob ℝ≥0}
  (mixingSamplerInterpretation : Interpretation environment latentType mixingSampler)
  (componentSamplerInterpretation :
    Interpretation (FirstOrderContext.cons latentType environment) result componentSampler)
  (metaSamplerInterpretation :
    Interpretation (FirstOrderContext.cons result environment) latentType metaSampler)
  (mixingDensityInterpretation :
    Interpretation (FirstOrderContext.cons latentType environment) .nnreal mixingDensity)
  (componentDensityInterpretation : Interpretation
    (FirstOrderContext.cons result (FirstOrderContext.cons latentType environment)) .nnreal
    componentDensity)
  (metaDensityInterpretation : Interpretation
    (FirstOrderContext.cons latentType (FirstOrderContext.cons result environment)) .nnreal
    metaDensity)

/-- Interpret RAVI's forward draw. -/
noncomputable def raviForward :
    Interpretation environment (.product result .nnreal)
      (Code.raviForward mixingSampler componentSampler mixingDensity componentDensity
        metaDensity) :=
  mixingSamplerInterpretation.bind (componentSamplerInterpretation.bind
    ((mixingDensityInterpretation.rename _ (Renaming.weaken _)).bind
      ((componentDensityInterpretation.rename _ (Renaming.weaken _)).bind
        ((metaDensityInterpretation.rename _ Renaming.raviForwardMeta).bind
          (ret _ (raviForwardDraw_measurable environment result latentType))))))

/-- Interpret RAVI's reverse estimate. -/
noncomputable def raviReverse :
    Interpretation (FirstOrderContext.cons result environment) .nnreal
      (Code.raviReverse metaSampler mixingDensity componentDensity metaDensity) :=
  metaSamplerInterpretation.bind
    ((mixingDensityInterpretation.rename _ (Renaming.lift (Renaming.weaken _))).bind
      ((componentDensityInterpretation.rename _ Renaming.raviReverseComponent).bind
        ((metaDensityInterpretation.rename _ (Renaming.skip _ (Renaming.weaken _))).bind
          (ret _ (raviEstimateValue_measurable (FirstOrderContext.cons latentType
            (FirstOrderContext.cons result environment)))))))

variable {mixingSamplerInterpretation componentSamplerInterpretation
  metaSamplerInterpretation mixingDensityInterpretation componentDensityInterpretation
  metaDensityInterpretation}

/-- RAVI's forward law: the semiproduct of the mixing and component samplers,
each pair `(u, x)` sent to `x` with `r(u | x) / (m(u) k(x | u))`. -/
theorem raviForward_law {input : Env base context}
    {mixing : Measure latentType.space} {component : Kernel latentType.space result.space}
    (mixingSamplerLaw : ⟦mixingSamplerInterpretation⟧ input = mixing)
    (componentSamplerLaw : ∀ draw, ⟦componentSamplerInterpretation⟧ (draw, input) =
      component draw)
    (componentFinite : Kernel.IsSFinite component)
    {mixingWeight : latent.denote base → NNReal}
    {componentWeight : latent.denote base → ty.denote base → NNReal}
    {metaWeight : ty.denote base → latent.denote base → NNReal}
    (mixingLaw : ∀ draw, ⟦mixingDensityInterpretation⟧ (draw, input) =
      Measure.dirac weightSpace (mixingWeight draw))
    (componentLaw : ∀ draw point, ⟦componentDensityInterpretation⟧ (point, (draw, input)) =
      Measure.dirac weightSpace (componentWeight draw point))
    (metaLaw : ∀ point draw, ⟦metaDensityInterpretation⟧ (draw, (point, input)) =
      Measure.dirac weightSpace (metaWeight point draw))
    (drawMeasurable : MeasurableMap (Space.product latentType.space result.space)
      (Space.product result.space weightSpace) (fun pair => (pair.2, NNReal.mul
        (metaWeight pair.2 pair.1)
        (NNReal.div NNReal.one (NNReal.mul (mixingWeight pair.1) (componentWeight pair.1 pair.2)))))) :
    ⟦raviForward (environment := environment) (result := result)
        (latentType := latentType) mixingSamplerInterpretation componentSamplerInterpretation
        mixingDensityInterpretation componentDensityInterpretation metaDensityInterpretation⟧
        input =
      (mixing.semiproduct component componentFinite).map _ drawMeasurable := by
  have law := raviForward_kernel
    (.ofInterpretation (raviForward (environment := environment) (result := result)
      (latentType := latentType) mixingSamplerInterpretation componentSamplerInterpretation
      mixingDensityInterpretation componentDensityInterpretation metaDensityInterpretation))
    (.ofInterpretation mixingSamplerInterpretation)
    (.ofInterpretation componentSamplerInterpretation)
    (.ofInterpretation mixingDensityInterpretation)
    (.ofInterpretation componentDensityInterpretation)
    (.ofInterpretation metaDensityInterpretation)
    (input := input) (mixing := mixing) (component := component)
    (mixingWeight := mixingWeight) (componentWeight := componentWeight)
    (metaWeight := metaWeight)
    (by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact mixingSamplerLaw)
    (fun draw => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact componentSamplerLaw draw)
    componentFinite
    (fun draw => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact mixingLaw draw)
    (fun draw point => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact componentLaw draw point)
    (fun point draw => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact metaLaw point draw)
    drawMeasurable
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

/-- RAVI's reverse law at a handed point: the meta sampler's law there, each
draw `u` sent to `m(u) k(x | u) / r(u | x)`. -/
theorem raviReverse_law {point : ty.denote base} {input : Env base context}
    {mixingWeight componentWeight metaWeight : latent.denote base → NNReal}
    (mixingLaw : ∀ draw, ⟦mixingDensityInterpretation⟧ (draw, input) =
      Measure.dirac weightSpace (mixingWeight draw))
    (componentLaw : ∀ draw, ⟦componentDensityInterpretation⟧ (point, (draw, input)) =
      Measure.dirac weightSpace (componentWeight draw))
    (metaLaw : ∀ draw, ⟦metaDensityInterpretation⟧ (draw, (point, input)) =
      Measure.dirac weightSpace (metaWeight draw))
    (estimateMeasurable : MeasurableMap latentType.space weightSpace (fun draw =>
      NNReal.mul (NNReal.mul (mixingWeight draw) (componentWeight draw))
        (NNReal.div NNReal.one (metaWeight draw)))) :
    ⟦raviReverse (environment := environment) (result := result)
        (latentType := latentType) metaSamplerInterpretation mixingDensityInterpretation
        componentDensityInterpretation metaDensityInterpretation⟧ (point, input) =
      (⟦metaSamplerInterpretation⟧ (point, input)).map _ estimateMeasurable := by
  have law := raviReverse_kernel (environment := environment) (result := result)
    (latentType := latentType)
    (.ofInterpretation (raviReverse (environment := environment) (result := result)
      (latentType := latentType) metaSamplerInterpretation mixingDensityInterpretation
      componentDensityInterpretation metaDensityInterpretation))
    (.ofInterpretation metaSamplerInterpretation)
    (.ofInterpretation mixingDensityInterpretation)
    (.ofInterpretation componentDensityInterpretation)
    (.ofInterpretation metaDensityInterpretation)
    (point := point) (input := input) (mixingWeight := mixingWeight)
    (componentWeight := componentWeight) (metaWeight := metaWeight)
    (fun draw => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact mixingLaw draw)
    (fun draw => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact componentLaw draw)
    (fun draw => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact metaLaw draw)
    estimateMeasurable
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

end Ravi

end Interpretation

end Semantics

end RePPL.Ch

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Ch Ch.Semantics
open RePPL.Ag.Continuous

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- A properly weighted sampler for a program and an exact density code of it
against a reference give a reciprocal sampler against that reference. It
draws `(x, w)`, reads the density `g` at `x`, and returns `(x, w / g(x))`,
reading `w / 0` as zero. Its weighted draws are properly weighted for the
reference restricted to `{g ≠ 0}` (`properlyWeighted_weighted_reciprocal`), and
the code's density is finite everywhere. -/
@[macro_inline, template Rank.qualifiedGeneral] def reciprocalOfWeighted
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {grade : Grade} {program : Code context grade ty}
    {reference : Kernel source result.space}
    (sampler : Encoded.ChurchWeightedSamplerAnswer source environment result program encoding)
    (density : Encoded.ChurchDensityCodeAnswer source environment result grade program reference
      encoding) :
    ChurchReciprocalAnswer source environment result grade program reference encoding where
  exhibit := Code.reciprocalOfWeighted sampler.exhibit density.exhibit
  ledger := sampler.ledger.append density.ledger
  holds := by
    obtain ⟨weight, ⟨densityInterpretation, densityLaw⟩, agreement⟩ := density.realization
    obtain ⟨samplerInterpretation, samplerKernel⟩ := sampler.realization
    have sameTarget : density.target = sampler.target :=
      (churchLawSubject context grade ty).functional density.denotation sampler.denotation
    have densitySatisfied := (Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [sameTarget] at densitySatisfied
    obtain ⟨densityMeasurable, isDensity⟩ := densitySatisfied
    let step := Interpretation.reciprocalOfWeighted environment result samplerInterpretation
      densityInterpretation
    refine ⟨sampler.target, ⟦step⟧.precomp encoding.encode encoding.measurable,
      sampler.denotation,
      ⟨density.witness, ⟨densityMeasurable, isDensity⟩, fun parameter => ?_⟩, ⟨step, rfl⟩⟩
    let weightAt := fun point => weight (parameter, point)
    have reads : density.witness parameter = fun point => ENNReal.finite (weightAt point) :=
      funext fun point => (agreement parameter point).symm
    have slice := Kernel.jointly_measurable_slice densityMeasurable parameter
    rw [reads] at slice
    have weightMeasurable : MeasurableMap result.space weightSpace weightAt :=
      nnreal_measurable slice
    have samplerAt : ⟦samplerInterpretation⟧ (encoding.encode parameter) =
        (show Kernel source (Space.product result.space weightSpace) from sampler.witness)
          parameter :=
      congrArg (fun kernel : Kernel source (Space.product result.space weightSpace) =>
        kernel parameter) samplerKernel
    have properlyWeighted := (Request.pullback_sat _ _ _ _).mp sampler.satisfaction parameter
    rw [← samplerAt] at properlyWeighted
    have atParameter := isDensity parameter
    rw [reads] at atParameter
    have support : (fun point => ENNReal.finite (weightAt point) ≠ ENNReal.zero) =
        fun point => weightAt point ≠ NNReal.zero :=
      funext fun point => propext ⟨fun nonzero equal => nonzero (congrArg ENNReal.finite equal),
        fun nonzero equal => nonzero (ENNReal.finite.inj equal)⟩
    rw [reads]
    refine ⟨finite_ae_of_code _ weightAt, ?_⟩
    rw [support, Kernel.precomp_apply, Interpretation.reciprocalOfWeighted_law samplerInterpretation
      densityInterpretation (input := encoding.encode parameter) (weight := weightAt)
      (fun point => densityLaw (parameter, point)) weightMeasurable]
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
    (componentFinite : Kernel.IsSFinite (component.precomp (fun other => (parameter, other))
      (Kernel.pair_left_measurable parameter)))
    (metaFinite : Kernel.IsSFinite (metaKernel.precomp (fun value => (parameter, value))
      (Kernel.pair_left_measurable parameter))),
    Measure.AbsolutelyContinuous
      (((mixing parameter).bind (component.precomp (fun other => (parameter, other))
        (Kernel.pair_left_measurable parameter))).semiproduct _ metaFinite)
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
    (componentFinite : Kernel.IsSFinite (component.precomp (fun other => (parameter, other))
      (Kernel.pair_left_measurable parameter)))
    (metaFinite : Kernel.IsSFinite (metaKernel.precomp (fun value => (parameter, value))
      (Kernel.pair_left_measurable parameter))),
    Measure.AbsolutelyContinuous
      (((mixing parameter).semiproduct _ componentFinite).map (fun pair => (pair.2, pair.1))
        (Space.swap_measurable latentSpace valueSpace))
      (((mixing parameter).bind (component.precomp (fun other => (parameter, other))
        (Kernel.pair_left_measurable parameter))).semiproduct _ metaFinite)

/-- A density read from code is measurable as a weight. -/
theorem codeWeight_measurable {weight : α × β → NNReal} {density : α → β → ENNReal}
    (agreement : ∀ parameter value, ENNReal.finite (weight (parameter, value)) =
      density parameter value)
    (measurable : ENNRealMeasurable (Space.product source latentSpace)
      (fun pair => density pair.1 pair.2)) :
    MeasurableMap (Space.product source latentSpace) weightSpace weight := by
  have reads : (fun pair : α × β => density pair.1 pair.2) =
      fun pair => ENNReal.finite (weight pair) :=
    funext fun pair => (agreement pair.1 pair.2).symm
  rw [reads] at measurable
  intro region
  exact weight_measurable_of_finite measurable

/-- A law with a density read from code is its reference weighted by the code's
weight. -/
theorem codeDensity_eq {weight : α × β → NNReal} {density : α → β → ENNReal}
    (agreement : ∀ parameter value, ENNReal.finite (weight (parameter, value)) =
      density parameter value)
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
  Space.pair_measurable (MeasurableMap.comp (Kernel.pair_left_measurable parameter)
    (Space.first_measurable latentSpace valueSpace)) (Space.second_measurable latentSpace valueSpace)

/-- The parameter and the third coordinate of a nested triple. -/
theorem outerThird_measurable :
    MeasurableMap (Space.product (Space.product source valueSpace) latentSpace)
      (Space.product source latentSpace) (fun triple => (triple.1.1, triple.2)) :=
  Space.pair_measurable (MeasurableMap.comp (Space.first_measurable source valueSpace)
    (Space.first_measurable _ latentSpace)) (Space.second_measurable _ latentSpace)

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
@[macro_inline] def raviForward {environment : FirstOrderContext context}
    {result : FirstOrder ty} {latent : Ty} {latentType : FirstOrder latent}
    {encoding : Encoding source environment} {mixing : context ⊢ Prob latent}
    {component : (context, latent) ⊢ Prob ty} {metaProgram : (context, ty) ⊢ Prob latent}
    {reference : Kernel source result.space} {latentReference : Kernel source latentType.space}
    [referenceFinite : SFiniteKernel reference] [latentFinite : SFiniteKernel latentReference]
    (mixingSampler : Encoded.ChurchSampleAnswer source environment latentType mixing encoding)
    (componentSampler : Encoded.ChurchSampleAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result component
      (Encoding.extend latentType (inner := encoding)))
    (mixingDensity : Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProgram
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : Nonempty (Interpretation environment latentType mixing))
    (componentMeaning : Nonempty (Interpretation (FirstOrderContext.cons latentType environment)
      result component))
    (metaMeaning : Nonempty (Interpretation (FirstOrderContext.cons result environment)
      latentType metaProgram))
    (support : RaviForwardSupport
      (familyView source environment latentType encoding.encode encoding.measurable mixingDensity.target)
      (familyView (Space.product source latentType.space)
          (FirstOrderContext.cons latentType environment) result
          (Encoding.extend latentType (inner := encoding)).encode
          (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space)
          (FirstOrderContext.cons result environment) latentType
          (Encoding.extend result (inner := encoding)).encode
          (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    ChurchReciprocalAnswer source environment result .prob (.bind mixing component) reference
      encoding where
  exhibit := Code.raviForward mixingSampler.exhibit componentSampler.exhibit
    mixingDensity.exhibit componentDensity.exhibit metaDensity.exhibit
  ledger := (mixingSampler.ledger.append componentSampler.ledger).append
    ((mixingDensity.ledger.append componentDensity.ledger).append metaDensity.ledger)
  holds := by
    obtain ⟨mixingWeight, ⟨mixingDensityI, mixingLaw⟩, mixingAgreement⟩ :=
      mixingDensity.realization
    obtain ⟨componentWeight, ⟨componentDensityI, componentLaw⟩, componentAgreement⟩ :=
      componentDensity.realization
    obtain ⟨metaWeight, ⟨metaDensityI, metaLaw⟩, metaAgreement⟩ := metaDensity.realization
    obtain ⟨mixingSamplerI, mixingSamplerKernel⟩ := mixingSampler.realization
    obtain ⟨mixingExact, _⟩ := mixingSampler.satisfaction
    obtain ⟨componentSamplerI, componentSamplerKernel⟩ := componentSampler.realization
    obtain ⟨componentExact, _⟩ := componentSampler.satisfaction
    obtain ⟨mixingMeasurable, mixingIsDensity⟩ :=
      (Request.pullback_sat _ _ _ _).mp mixingDensity.satisfaction
    obtain ⟨componentMeasurable, componentIsDensity⟩ :=
      (Request.pullback_sat _ _ _ _).mp componentDensity.satisfaction
    obtain ⟨metaMeasurable, metaIsDensity⟩ :=
      (Request.pullback_sat _ _ _ _).mp metaDensity.satisfaction
    let mixingProgramI := chosen mixingMeaning
    let componentProgramI := chosen componentMeaning
    let metaProgramI := chosen metaMeaning
    have mixingWeightMeasurable : MeasurableMap (Space.product source latentType.space) weightSpace mixingWeight :=
      codeWeight_measurable mixingAgreement mixingMeasurable
    have componentWeightMeasurable : MeasurableMap (Space.product (Space.product source latentType.space) result.space) weightSpace componentWeight :=
      codeWeight_measurable componentAgreement componentMeasurable
    have metaWeightMeasurable : MeasurableMap (Space.product (Space.product source result.space) latentType.space) weightSpace metaWeight :=
      codeWeight_measurable metaAgreement metaMeasurable
    let programI : Interpretation environment result (.bind mixing component) :=
      mixingProgramI.bind componentProgramI
    let step := Interpretation.raviForward (environment := environment) (result := result)
      (latentType := latentType) mixingSamplerI componentSamplerI mixingDensityI
      componentDensityI metaDensityI
    let density : α → ty.denote base → ENNReal := fun parameter =>
      mixtureDensity (latentReference parameter) (fun other => mixingWeight (parameter, other))
        (fun pair => componentWeight ((parameter, pair.1), pair.2))
    have densityMeasurable : ENNRealMeasurable (Space.product source result.space)
        (fun pair => density pair.1 pair.2) :=
      Kernel.lintegral_measurable_joint
        (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
        (latentFinite.sfinite.precomp _ _)
        (function := fun pair other => ENNReal.finite (NNReal.mul (mixingWeight (pair.1, other))
          (componentWeight ((pair.1, other), pair.2))))
        (finite_weight_measurable (weight_mul_measurable
          (MeasurableMap.comp mixingWeightMeasurable outerThird_measurable)
          (MeasurableMap.comp componentWeightMeasurable innerSwap_measurable)))
    have forward : ∀ parameter,
        Measure.IsDensity (⟦programI⟧ (encoding.encode parameter)) (reference parameter)
            (density parameter) ∧
          ProperlyWeighted ((reference parameter).restrict fun value =>
            density parameter value ≠ ENNReal.zero) (⟦step⟧ (encoding.encode parameter)) := by
      intro parameter
      have componentFinite := componentProgramI.meaning.sfinite.precomp
        (fun other => (other, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity latentType.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter)))
      have metaFinite := metaProgramI.meaning.sfinite.precomp
        (fun value => (value, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter)))
      have mixingAtTarget :
          familyView source environment latentType encoding.encode encoding.measurable mixingDensity.target parameter =
          ⟦mixingProgramI⟧ (encoding.encode parameter) :=
        law_target_apply mixingDensity mixingProgramI parameter
      have componentAtTarget :
          (familyView (Space.product source latentType.space)
          (FirstOrderContext.cons latentType environment) result
          (Encoding.extend latentType (inner := encoding)).encode
          (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target).precomp (fun other => (parameter, other))
          (Kernel.pair_left_measurable parameter) =
          ⟦componentProgramI⟧.precomp (fun other => (other, encoding.encode parameter))
            (Space.pair_measurable (MeasurableMap.identity latentType.space)
              (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
        Kernel.ext fun other =>
          law_target_apply componentDensity componentProgramI (parameter, other)
      have metaAtTarget :
          (familyView (Space.product source result.space)
          (FirstOrderContext.cons result environment) latentType
          (Encoding.extend result (inner := encoding)).encode
          (Encoding.extend result (inner := encoding)).measurable metaDensity.target).precomp (fun value => (parameter, value))
          (Kernel.pair_left_measurable parameter) =
          ⟦metaProgramI⟧.precomp (fun value => (value, encoding.encode parameter))
            (Space.pair_measurable (MeasurableMap.identity result.space)
              (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
        Kernel.ext fun value =>
          law_target_apply metaDensity metaProgramI (parameter, value)
      have supportAt := support parameter
      rw [mixingAtTarget, componentAtTarget, metaAtTarget] at supportAt
      have probability := programI.probability (encoding.encode parameter)
      rw [show ⟦programI⟧ (encoding.encode parameter) = _ from
        Meaning.bind_apply _ _ _] at probability
      obtain ⟨isDensity, properlyWeighted⟩ := ravi_forward_mixture
        (referenceFinite.sfinite.measure parameter) (latentFinite.sfinite.measure parameter)
        (MeasurableMap.comp mixingWeightMeasurable (Kernel.pair_left_measurable parameter))
        (mixingAtTarget.symm.trans (codeDensity_eq mixingAgreement (mixingIsDensity parameter)))
        componentFinite
        (MeasurableMap.comp componentWeightMeasurable (pairBelow_measurable parameter))
        (fun other => (law_target_apply componentDensity componentProgramI
          (parameter, other)).symm.trans
            (codeDensity_eq componentAgreement (componentIsDensity (parameter, other))))
        probability (fun value => metaProgramI.probability (value, encoding.encode parameter))
        metaFinite (MeasurableMap.comp metaWeightMeasurable (pairBelow_measurable parameter))
        (fun value => (law_target_apply metaDensity metaProgramI (parameter, value)).symm.trans
          (codeDensity_eq metaAgreement (metaIsDensity (parameter, value))))
        (supportAt componentFinite metaFinite)
      refine ⟨(Meaning.bind_apply _ _ _).trans isDensity, ?_⟩
      rw [Interpretation.raviForward_law
        ((congrArg (fun kernel : Kernel source latentType.space => kernel parameter)
          (mixingSamplerKernel.trans mixingExact)).trans
          (law_target_apply mixingSampler mixingProgramI parameter))
        (fun draw => (congrArg (fun kernel : Kernel (Space.product source latentType.space)
            result.space => kernel (parameter, draw))
          (componentSamplerKernel.trans componentExact)).trans
          (law_target_apply componentSampler componentProgramI (parameter, draw)))
        componentFinite (fun draw => mixingLaw (parameter, draw))
        (fun draw point => componentLaw ((parameter, draw), point))
        (fun point draw => metaLaw ((parameter, point), draw))]
      exact properlyWeighted
    apply law_holds_of programI
    refine ⟨⟦step⟧.precomp encoding.encode encoding.measurable,
      ⟨density, ⟨densityMeasurable, fun parameter => (forward parameter).1⟩,
        fun parameter => ⟨?_, (forward parameter).2⟩⟩, ⟨step, rfl⟩⟩
    exact Measure.finite_ae_of_density (Kernel.jointly_measurable_slice densityMeasurable parameter)
      (forward parameter).1
      (programI.probability (encoding.encode parameter)).to_finite.univ_finite

/-- RAVI's reverse template. At a handed point `x` it draws `u` from the meta
program `R[x]` and returns `m(u) k(x | u) / r(u | x)`, reading `t / 0` as
zero. Its mean at `x` is a density of the mixture `Q = let u ← M in K[u]`
against the reference, under the measure-form support condition
(`ravi_reverse_mixture`). It is not registered: no goal determines the meta
program. -/
@[macro_inline] def raviReverse {environment : FirstOrderContext context}
    {result : FirstOrder ty} {latent : Ty} {latentType : FirstOrder latent}
    {encoding : Encoding source environment} {mixing : context ⊢ Prob latent}
    {component : (context, latent) ⊢ Prob ty} {metaProgram : (context, ty) ⊢ Prob latent}
    {reference : Kernel source result.space} {latentReference : Kernel source latentType.space}
    [referenceFinite : SFiniteKernel reference] [latentFinite : SFiniteKernel latentReference]
    (metaSampler : Encoded.ChurchSampleAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType metaProgram
      (Encoding.extend result (inner := encoding)))
    (mixingDensity : Encoded.ChurchDensityCodeAnswer source environment latentType .prob mixing
      latentReference encoding)
    (componentDensity : Encoded.ChurchDensityCodeAnswer (Space.product source latentType.space)
      (FirstOrderContext.cons latentType environment) result .prob component
      (reference.precomp Prod.fst (Space.first_measurable source latentType.space))
      (Encoding.extend latentType (inner := encoding)))
    (metaDensity : Encoded.ChurchDensityCodeAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) latentType .prob metaProgram
      (latentReference.precomp Prod.fst (Space.first_measurable source result.space))
      (Encoding.extend result (inner := encoding)))
    (mixingMeaning : Nonempty (Interpretation environment latentType mixing))
    (componentMeaning : Nonempty (Interpretation (FirstOrderContext.cons latentType environment)
      result component))
    (metaMeaning : Nonempty (Interpretation (FirstOrderContext.cons result environment)
      latentType metaProgram))
    (support : RaviReverseSupport
      (familyView source environment latentType encoding.encode encoding.measurable mixingDensity.target)
      (familyView (Space.product source latentType.space)
          (FirstOrderContext.cons latentType environment) result
          (Encoding.extend latentType (inner := encoding)).encode
          (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target)
      (familyView (Space.product source result.space)
          (FirstOrderContext.cons result environment) latentType
          (Encoding.extend result (inner := encoding)).encode
          (Encoding.extend result (inner := encoding)).measurable metaDensity.target)) :
    ChurchDensityEstimateAnswer source environment result .prob (.bind mixing component)
      reference encoding where
  exhibit := Code.raviReverse metaSampler.exhibit mixingDensity.exhibit componentDensity.exhibit
    metaDensity.exhibit
  ledger := metaSampler.ledger.append
    ((mixingDensity.ledger.append componentDensity.ledger).append metaDensity.ledger)
  holds := by
    obtain ⟨mixingWeight, ⟨mixingDensityI, mixingLaw⟩, mixingAgreement⟩ :=
      mixingDensity.realization
    obtain ⟨componentWeight, ⟨componentDensityI, componentLaw⟩, componentAgreement⟩ :=
      componentDensity.realization
    obtain ⟨metaWeight, ⟨metaDensityI, metaLaw⟩, metaAgreement⟩ := metaDensity.realization
    obtain ⟨metaSamplerI, metaSamplerKernel⟩ := metaSampler.realization
    obtain ⟨metaExact, _⟩ := metaSampler.satisfaction
    obtain ⟨mixingMeasurable, mixingIsDensity⟩ :=
      (Request.pullback_sat _ _ _ _).mp mixingDensity.satisfaction
    obtain ⟨componentMeasurable, componentIsDensity⟩ :=
      (Request.pullback_sat _ _ _ _).mp componentDensity.satisfaction
    obtain ⟨metaMeasurable, metaIsDensity⟩ :=
      (Request.pullback_sat _ _ _ _).mp metaDensity.satisfaction
    let mixingProgramI := chosen mixingMeaning
    let componentProgramI := chosen componentMeaning
    let metaProgramI := chosen metaMeaning
    have mixingWeightMeasurable : MeasurableMap (Space.product source latentType.space) weightSpace mixingWeight :=
      codeWeight_measurable mixingAgreement mixingMeasurable
    have componentWeightMeasurable : MeasurableMap (Space.product (Space.product source latentType.space) result.space) weightSpace componentWeight :=
      codeWeight_measurable componentAgreement componentMeasurable
    have metaWeightMeasurable : MeasurableMap (Space.product (Space.product source result.space) latentType.space) weightSpace metaWeight :=
      codeWeight_measurable metaAgreement metaMeasurable
    let programI : Interpretation environment result (.bind mixing component) :=
      mixingProgramI.bind componentProgramI
    let step := Interpretation.raviReverse (environment := environment) (result := result)
      (latentType := latentType) metaSamplerI mixingDensityI componentDensityI
      metaDensityI
    let estimate : (α × ty.denote base) × latent.denote base → NNReal := fun triple =>
      NNReal.mul (NNReal.mul (mixingWeight (triple.1.1, triple.2))
        (componentWeight ((triple.1.1, triple.2), triple.1.2)))
        (NNReal.div NNReal.one (metaWeight triple))
    have estimateMeasurable : MeasurableMap
        (Space.product (Space.product source result.space) latentType.space) weightSpace
        estimate :=
      weight_mul_measurable (weight_mul_measurable
        (MeasurableMap.comp mixingWeightMeasurable outerThird_measurable)
        (MeasurableMap.comp componentWeightMeasurable innerSwap_measurable))
        (weight_inverse_measurable metaWeightMeasurable)
    let density : α → ty.denote base → ENNReal := fun parameter value =>
      lintegral (⟦metaProgramI⟧ (value, encoding.encode parameter)) fun other =>
        ENNReal.finite (estimate ((parameter, value), other))
    have densityMeasurable : ENNRealMeasurable (Space.product source result.space)
        (fun pair => density pair.1 pair.2) :=
      Kernel.lintegral_measurable_joint
        (⟦metaProgramI⟧.precomp _ (Encoding.extend result (inner := encoding)).measurable)
        (metaProgramI.meaning.sfinite.precomp _ _)
        (function := fun pair other => ENNReal.finite (estimate (pair, other)))
        (finite_weight_measurable estimateMeasurable)
    apply law_holds_of programI
    refine ⟨
      ⟦step⟧.precomp _ (Encoding.extend result (inner := encoding)).measurable,
      ⟨density, ⟨densityMeasurable, fun parameter => ?_⟩,
        ⟨fun pair => step.probability _, fun pair => ?_⟩⟩, ⟨step, rfl⟩⟩
    · have componentFinite := componentProgramI.meaning.sfinite.precomp
        (fun other => (other, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity latentType.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter)))
      have metaFinite := metaProgramI.meaning.sfinite.precomp
        (fun value => (value, encoding.encode parameter))
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant _ environment.space (encoding.encode parameter)))
      have mixingAtTarget :
          familyView source environment latentType encoding.encode encoding.measurable mixingDensity.target parameter =
          ⟦mixingProgramI⟧ (encoding.encode parameter) :=
        law_target_apply mixingDensity mixingProgramI parameter
      have componentAtTarget :
          (familyView (Space.product source latentType.space)
          (FirstOrderContext.cons latentType environment) result
          (Encoding.extend latentType (inner := encoding)).encode
          (Encoding.extend latentType (inner := encoding)).measurable componentDensity.target).precomp (fun other => (parameter, other))
          (Kernel.pair_left_measurable parameter) =
          ⟦componentProgramI⟧.precomp (fun other => (other, encoding.encode parameter))
            (Space.pair_measurable (MeasurableMap.identity latentType.space)
              (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
        Kernel.ext fun other =>
          law_target_apply componentDensity componentProgramI (parameter, other)
      have metaAtTarget :
          (familyView (Space.product source result.space)
          (FirstOrderContext.cons result environment) latentType
          (Encoding.extend result (inner := encoding)).encode
          (Encoding.extend result (inner := encoding)).measurable metaDensity.target).precomp (fun value => (parameter, value))
          (Kernel.pair_left_measurable parameter) =
          ⟦metaProgramI⟧.precomp (fun value => (value, encoding.encode parameter))
            (Space.pair_measurable (MeasurableMap.identity result.space)
              (MeasurableMap.constant _ environment.space (encoding.encode parameter))) :=
        Kernel.ext fun value =>
          law_target_apply metaDensity metaProgramI (parameter, value)
      have supportAt := support parameter
      rw [mixingAtTarget, componentAtTarget, metaAtTarget] at supportAt
      have isDensity := ravi_reverse_mixture
        (referenceFinite.sfinite.measure parameter) (latentFinite.sfinite.measure parameter)
        (MeasurableMap.comp mixingWeightMeasurable (Kernel.pair_left_measurable parameter))
        (mixingAtTarget.symm.trans (codeDensity_eq mixingAgreement (mixingIsDensity parameter)))
        componentFinite
        (MeasurableMap.comp componentWeightMeasurable (pairBelow_measurable parameter))
        (fun other => (law_target_apply componentDensity componentProgramI
          (parameter, other)).symm.trans
            (codeDensity_eq componentAgreement (componentIsDensity (parameter, other))))
        metaFinite (MeasurableMap.comp metaWeightMeasurable (pairBelow_measurable parameter))
        (fun value => (law_target_apply metaDensity metaProgramI (parameter, value)).symm.trans
          (codeDensity_eq metaAgreement (metaIsDensity (parameter, value))))
        (supportAt componentFinite metaFinite)
      exact (Meaning.bind_apply _ _ _).trans isDensity
    · change lintegral (⟦step⟧ (pair.2, encoding.encode pair.1)) _ = _
      rw [Interpretation.raviReverse_law (fun draw => mixingLaw (pair.1, draw))
        (fun draw => componentLaw ((pair.1, draw), pair.2))
        (fun draw => metaLaw (pair, draw))
        (MeasurableMap.comp estimateMeasurable (Kernel.pair_left_measurable pair)),
        lintegral_map _ _ _ (finite_weight_measurable (MeasurableMap.identity weightSpace))]
      have samplerAt : ⟦metaSamplerI⟧ (pair.2, encoding.encode pair.1) =
          ⟦metaProgramI⟧ (pair.2, encoding.encode pair.1) :=
        (congrArg (fun kernel : Kernel (Space.product source result.space) latentType.space =>
          kernel pair) (metaSamplerKernel.trans metaExact)).trans
          (law_target_apply metaSampler metaProgramI pair)
      rw [samplerAt]

end RePPL.Ag.Templates
