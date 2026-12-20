module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Ch.Meaning.Measurable.WeightQuotient
public import RePPL.Inference.Weighted.Request
import RePPL.Inference.Density.Template
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Weighted.Estimators.Estimate
public import RePPL.Inference.Weighted.Estimators.Step
public import RePPL.Inference.Density.Densities.Condition
public import RePPL.Inference.Density.Request
public import RePPL.Inference.Density.Code
public import RePPL.Inference.Weighted.Estimators.RatioSupport
public import RePPL.Inference.Exact.Tools
public import RePPL.Ch.Meaning.Safe.Normalize
public import Probability.Measure.Integral.Density.AlmostEverywhere
public import Probability.Measure.Integral.Density.Ratio
public import Probability.Measure.Integral.Lebesgue.Zero
import RePPL.Ch.Surface.Notation
meta import Trust.Claim
meta import RePPL.Inference.Density.Template
meta import RePPL.Inference.Weighted.Estimators.Step
meta import RePPL.Inference.Density.Densities.Condition
meta import RePPL.Ch.Surface.Notation

@[expose] public section

/-! The importance template, and densities that feed it.

An importance step draws `x` from a sampler for the proposal `q` and pairs it
with the weight `dπ/dq(x)`, read by density code at the draw. The step is a
Church program with one parameter and two holes (`importance.body`):

* the parameter is the proposal `q`;
* `importance.sampler` is an `ExactSampler q` answer, at the law
  (`Encoded.SampleAnswer`), whose exhibit is the program that runs;
* `importance.density` is a `ChurchDensityEstimateAnswer` for the target
  against `q`'s law, whose exhibit fills the weight. A density code answers
  it through `estimateOfDensity`.

The template has no reference binder, so `apply_rule importance (proposal := q)`
leaves `derive` every premise. The contract reads the body as an SMC step
(`Templates/SMCStep.lean`): the sampler at unit weight draws, the estimate is
the numerator, and the transform keeps the draw. `reciprocalImportance` is
that SMC step for any reciprocal sampler and estimate against one reference, and
its law is Probability's `barycenterKernel_smcStep` read through
`lintegral_support_density`. The proposal's draws, carried with the estimate,
are properly weighted for the target's unnormalized measure.

The density premise has several producers:

* `derive`, where a certificate relates the target to `q`: a scored program
  against the program it scores (`conditionCodeRealizer`), or against any
  program that program has a density against (`conditionChainAgainst`, such
  as another Gaussian call);
* `densityCodeOfValue`, which delivers a value density as the code returning
  it, so lane C's `importanceStep` calls `importance`;
* `ratioDensity`, from the target's and `q`'s densities against one named
  reference `ν`. Its exhibit reads both density codes and divides, and Church
  reads `t / 0` as zero. Its obligation, `ratioDensity.support`, is that the
  target is absolutely continuous with respect to `q`, stated on measures
  because the answers' densities are only almost everywhere determined;
  `support_null` reads it back as the density-level premise of Probability's
  `isDensity_densityRatio`. `condition_support` closes it when `q` is the
  program the target scores.

A scored program's density against a reference is its likelihood times the
density of the program it scores. `conditionChainDerivative` and
`conditionChainRealizer` register that chain rule against a reference kernel,
and `conditionChainAgainst` against another program's kernel.
`conditionChainValueRealizer` delivers the same density as a value, for density
answers such as the targets of an SMCP3 move.
-/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimators.Importance

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Inference.Weighted.Estimate Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.Exact.Church RePPL.Inference.Weighted.Estimate RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Weighting RePPL.Inference.Density.Densities.Condition RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded

/-! ### The template

The contract follows the body's interpretation, so it is stated below, after
`FirstOrderInterpretation.importanceStep` and its law. -/
/-- Importance-sampling rule (`WeightedSampler model`): draws `x` from a
caller-chosen normalized `Prob` proposal `proposal`, evaluates an unbiased
density estimate (or exact density) `w` of `model` against `law proposal` at
`x`, and returns `(x, w)` properly weighted for `model`'s unnormalized
`Measure` law.

Requires explicit parameter `proposal : ⊢ Prob X` and discharges three
premises: `Interpreted proposal`, `ExactSampler proposal`, and
`DensityEstimate model (law proposal)` (which also supplies absolute continuity
of `model` with respect to `proposal`).

Surface usage inside `request s : WeightedSampler model := by`:
`apply_rule importance (proposal := myProposal)`, letting `derive` discharge
the sampler and density premises automatically. -/
algorithm importance {X} {model : X} : Weighted.Request.WeightedSampler model where
  parameters (proposal : ⊢ Prob X)
  premises (proposalInterpretation : Core.Interpreted proposal)
             (sampler : ExactSampler proposal)
             (density : DensityEstimate model (law proposal))
  body do
               let x ← sampler
               let w ← density x
               return (x, w)

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-! ### A scored program's density through its proposal -/
/-- The density through a middle kernel: the middle's density against the
reference times the kernel's density against the middle. -/
noncomputable def chainDensity {β : Type} (outer inner : α → β → ENNReal) : α → β → ENNReal :=
  fun parameter value => ENNReal.mul (inner parameter value) (outer parameter value)

/-- A scored program has a density against any reference its proposal has
one against: the proposal's density times the likelihood. -/
@[church]
noncomputable def conditionChainDerivative (environment : FirstOrderContext context)
    (result : FirstOrder ty) {proposal : context ⊢ Prob ty} (likelihood : (context, ty) ⊢ ℝ≥0)
    {pure : Pure likelihood}
    (likelihoodMeasurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) likelihood pure)
    (interpretation : FirstOrderInterpretation environment result
      (Code.condition proposal likelihood))
    (proposalInterpretation : FirstOrderInterpretation environment result proposal)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {reference : Kernel source result.space}
    (inner : Kernel.RadonNikodymDerivative
      ((proposalInterpretation).kernel.precomp encode measurable) reference) :
    Kernel.RadonNikodymDerivative ((interpretation).kernel.precomp encode measurable)
      reference where
  density := chainDensity (conditionDensity likelihood encode (pure := pure)) inner.density
  density_measurable :=
    (Kernel.RadonNikodymDerivative.trans
      (conditionProgramDerivative environment result likelihood likelihoodMeasurable interpretation
        (proposalInterpretation) encode measurable)
      inner).density_measurable
  reconstruct :=
    (Kernel.RadonNikodymDerivative.trans
      (conditionProgramDerivative environment result likelihood likelihoodMeasurable interpretation
        (proposalInterpretation) encode measurable)
      inner).reconstruct

/-- The chain rule against another program's kernel: a scored program has a
density against any program its proposal has one against. -/
@[church]
noncomputable def conditionChainAgainst (environment : FirstOrderContext context)
    (result : FirstOrder ty) {proposal referenceProgram : context ⊢ Prob ty}
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) likelihood pure)
    (interpretation : FirstOrderInterpretation environment result
      (Code.condition proposal likelihood))
    (proposalInterpretation : FirstOrderInterpretation environment result proposal)
    (referenceInterpretation : FirstOrderInterpretation environment result referenceProgram)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (inner : Kernel.RadonNikodymDerivative
      ((proposalInterpretation).kernel.precomp encode measurable)
      ((referenceInterpretation).kernel.precomp encode measurable)) :
    Kernel.RadonNikodymDerivative ((interpretation).kernel.precomp encode measurable)
      ((referenceInterpretation).kernel.precomp encode measurable) :=
  conditionChainDerivative environment result likelihood likelihoodMeasurable interpretation
    proposalInterpretation encode measurable inner

/-- The likelihood as a value beneath the inner density's binder. -/
def likelihoodBeneath {environment : FirstOrderContext context} {result : FirstOrder ty}
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) likelihood pure) :
    ChurchValue (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      (.real .nonneg) :=
  (ChurchValue.mul ⟨(ch% point, density ⊢ density), ⟨rfl, ValueMeasurable.var _ .head⟩⟩
    (ChurchValue.weaken ⟨likelihood, ⟨pure, likelihoodMeasurable⟩⟩ (.real .nonneg)))

set_option backward.proofsInPublic true in
/-- The chain density as Church code: run the inner density's code, then
multiply its value by the likelihood. -/
@[church, macro_inline]
def conditionChainRealizer {environment : FirstOrderContext context} {result : FirstOrder ty}
    {likelihood : (context, ty) ⊢ ℝ≥0} {pure : Pure likelihood}
    (likelihoodMeasurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) likelihood pure)
    {encode : α → Env base context} {inner : α → ty.denote base → ENNReal}
    (innerRealizer : Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode environment result encode) inner) :
    Core.Request.Realizer (Exact.Deterministic.churchDensityCode environment result encode)
      (chainDensity (conditionDensity likelihood encode (pure := pure)) inner) where
  exhibit :=
    let inner : (context, ty) ⊢ Prob ℝ≥0 := innerRealizer.exhibit
    (ch% do
      let density ← inner
      (likelihoodBeneath likelihood likelihoodMeasurable).toCode : (context, ty) ⊢ Prob ℝ≥0)
  realization := by
    obtain ⟨weight, ⟨innerInterpretation, law⟩, agreement⟩ := innerRealizer.realization
    let beneath := likelihoodBeneath (environment := environment) (result := result) likelihood
      likelihoodMeasurable
    refine ⟨fun pair => beneath.eval (weight pair, densityEncode encode pair),
      ⟨innerInterpretation.bind beneath.toCodeInterpretation, fun pair => ?_⟩, ?_⟩
    · exact (dirac_bind_apply innerInterpretation beneath.toCodeInterpretation (law pair)).trans
        (beneath.toCode_apply _)
    · intro parameter value
      change ENNReal.finite ((ChurchValue.mul _ _).eval _) = _
      rw [ChurchValue.mul_eval_finite]
      rw [ChurchValue.weaken_eval]
      simp only [ChurchValue.eval, phrase_eval, Var.get]
      change ENNReal.mul (ENNReal.finite (weight (parameter, value))) _ = _
      rw [agreement parameter value]
      rfl

/-- The chain density as a pure value: the inner density's delivered value
times the likelihood. A density answer carries a value, so a target read
against a reference other than its proposal, such as Lebesgue measure, needs
this realizer beside the code one. -/
@[church, macro_inline]
def conditionChainValueRealizer {environment : FirstOrderContext context} {result : FirstOrder ty}
    {likelihood : (context, ty) ⊢ ℝ≥0} {pure : Pure likelihood}
    (likelihoodMeasurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) likelihood pure)
    {encode : α → Env base context} {inner : α → ty.denote base → ENNReal}
    (innerRealizer : Core.Request.Realizer
      (Exact.Plan.churchDensityFamily environment result encode) inner) :
    Core.Request.Realizer (Exact.Plan.churchDensityFamily environment result encode)
      (chainDensity (conditionDensity likelihood encode (pure := pure)) inner) where
  exhibit := innerRealizer.exhibit.mul ⟨likelihood, ⟨pure, likelihoodMeasurable⟩⟩
  realization parameter value := by
    rw [ChurchValue.mul_eval_finite, innerRealizer.realization parameter value]
    rfl

/-- The likelihood delivers a scored program's density against its proposal
as code as well as a value, so a density-code premise against the proposal's
law is answered by the likelihood itself. -/
@[church, macro_inline]
def conditionCodeRealizer {environment : FirstOrderContext context} {result : FirstOrder ty}
    (encode : α → Env base context) (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) likelihood pure) :
    Core.Request.Realizer (Exact.Deterministic.churchDensityCode environment result encode)
      (conditionDensity likelihood encode (pure := pure)) :=
  densityValueRealizer ⟨⟨likelihood, ⟨pure, likelihoodMeasurable⟩⟩, fun _ _ => rfl⟩

/-! ### Support from measures -/
/-- Absolute continuity between two measures with densities against one base
makes the base null where the proposal's density vanishes and the target's
does not. This is the support premise of Probability's `isDensity_densityRatio`,
read from the measures instead of their chosen densities. -/
theorem support_null {β : Type} {space : Space β} {target proposal base : Measure space}
    {targetDensity proposalDensity : β → ENNReal}
    (targetMeasurable : ENNRealMeasurable space targetDensity)
    (proposalMeasurable : ENNRealMeasurable space proposalDensity)
    (targetIsDensity : Measure.IsDensity target base targetDensity)
    (proposalIsDensity : Measure.IsDensity proposal base proposalDensity)
    (continuous : Measure.AbsolutelyContinuous target proposal) :
    base (fun value => proposalDensity value = ENNReal.zero ∧ targetDensity value ≠ ENNReal.zero) =
      ENNReal.zero := by
  have vanishing : space.Measurable (fun value => proposalDensity value = ENNReal.zero) :=
    proposalMeasurable.eq_set (ENNRealMeasurable.constant space ENNReal.zero)
  have proposalNull : proposal (fun value => proposalDensity value = ENNReal.zero) =
      ENNReal.zero := by
    rw [proposalIsDensity.eq_withDensity, Measure.withDensity_apply _ _ vanishing]
    exact lintegral_eq_zero_of_ae_zero
      ((Measure.ae_restrict_mem base vanishing).mono fun _ member => member)
  have targetNull := continuous vanishing proposalNull
  rw [targetIsDensity.eq_withDensity, Measure.withDensity_apply _ _ vanishing] at targetNull
  have restricted :=
    Measure.AE.of_restrict (ae_zero_of_lintegral_eq_zero targetMeasurable targetNull)
  exact Measure.NullSet.mono restricted fun {_} member implied => member.2 (implied member.1)

end RePPL.Inference.Weighted.Estimators.Importance

namespace RePPL.Ch

/-! ### Syntax -/
/-- The quotient `t / s` of the target's density value `t` beneath the
proposal's value `s`, as `Code.weightQuotient`. It returns `0` at `s = 0`,
and the template claims nothing there: `s` is the proposal's density at its
own draw, whose zero set is null under the proposal. -/
def Syntax.Core.Code.densityQuotientValue {context : Ctx} {ty : Type.Ty} :
    (context, ty, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 :=
  let numerator : (context, ty, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 := ch% point, target, proposal ⊢ target
  let denominator : (context, ty, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 := ch% point, target, proposal ⊢ proposal
  Code.weightQuotient numerator Binding.Renaming.id denominator

/-- One program's density against another's law, from both density codes
against a shared reference: read both at the point and divide. -/
def Syntax.Core.Code.densityQuotient {context : Ctx} {ty : Type.Ty}
    (targetDensity proposalDensity : (context, ty) ⊢ Prob ℝ≥0) : (context, ty) ⊢ Prob ℝ≥0 :=
  ch% do
    let target ← targetDensity
    let proposal ← proposalDensity
    return Code.densityQuotientValue

/-- The drawn point paired with the weight read beneath it. -/
def Syntax.Core.Code.importanceDraw {context : Ctx} {ty : Type.Ty} :
    (context, ty, ℝ≥0) ⊢ Type.Ty.product ty (.real .nonneg) :=
  ch% point, density ⊢ (point, density)

/-- One weighted draw: run the sampler, read the density code at its draw,
and return the draw with the value. The sampler and the density are the
holes. It is the importance template's body. -/
def Syntax.Core.Code.importanceStep {context : Ctx} {ty : Type.Ty} (sampler : context ⊢ Prob ty)
    (density : (context, ty) ⊢ Prob ℝ≥0) : context ⊢ Prob (Type.Ty.product ty (.real .nonneg)) :=
  RePPL.Inference.Weighted.Estimators.Importance.importance.body sampler density

theorem Syntax.Core.Code.densityQuotientValue_pure {context : Ctx} {ty : Type.Ty} :
    Pure (Code.densityQuotientValue (context := context) (ty := ty)) := by
  exact Code.weightQuotient_pure rfl rfl

theorem Syntax.Core.Code.importanceDraw_pure {context : Ctx} {ty : Type.Ty}
    (total : ty.total = true) : Pure (Code.importanceDraw (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.importanceDraw, Phrase.admitted, Type.Ty.total]

@[trust_claim] theorem Syntax.Core.Code.densityQuotientValue_safe {context : Ctx} {ty : Type.Ty} :
    Meaning.Safe (Code.densityQuotientValue (context := context) (ty := ty))
      Probability.Measure.Set.univ :=
  RePPL.Inference.Weighted.Estimators.Ratio.weightQuotient_safe
    (Meaning.Safe.var (.tail .head)) (Meaning.Safe.var .head)

@[trust_claim] theorem Syntax.Core.Code.importanceDraw_safe {context : Ctx} {ty : Type.Ty} :
    Meaning.Safe (Code.importanceDraw (context := context) (ty := ty))
      Probability.Measure.Set.univ :=
  Meaning.Safe.pair (Meaning.Safe.var (.tail .head)) (Meaning.Safe.var .head)

end RePPL.Ch

namespace RePPL.Ch

namespace HigherOrder.FirstOrderInterpretation

open Carrier.Base RePPL.Inference.Weighted.Estimate Syntax Meaning.Space Carrier.Space
open Probability.Measure Probability.Measure.Real Probability.Real
variable {context : Core.Ctx} {ty : Type.Ty} (environment : FirstOrderContext context)
  (result : FirstOrder ty)

/-- Interpret the quotient from its two density codes. -/
theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.densityQuotient
    {targetDensity proposalDensity : (context, ty) ⊢ Prob ℝ≥0}
    (targetInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) targetDensity)
    (proposalDensityInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) proposalDensity) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) (Core.Code.densityQuotient targetDensity proposalDensity) :=
  targetInterpretation.bind
    ((proposalDensityInterpretation.rename (Binding.Renaming.weaken (.real .nonneg)) _).bind
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret Core.Code.densityQuotientValue_pure))

/-- Interpret the step from its sampler and its density code. -/
theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.importanceStep
    {sampler : context ⊢ Prob ty} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      sampler)
    (densityInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) density) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Core.Code.importanceStep sampler density) :=
  samplerInterpretation.bind (densityInterpretation.bind
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
      (Core.Code.importanceDraw_pure result.total)))

variable {environment result}

/-- Where both density codes are Diracs, the quotient's law is the Dirac at
the quotient of their values. -/
theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.densityQuotient_law
    {targetDensity proposalDensity : (context, ty) ⊢ Prob ℝ≥0}
    (targetInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) targetDensity)
    (proposalDensityInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) proposalDensity)
    {input : Core.Env base (ty :: context)} {targetValue proposalValue : NNReal}
    (targetLaw : (targetInterpretation).kernel input =
      Measure.dirac (realSpace .nonneg) targetValue)
    (proposalLaw : (proposalDensityInterpretation).kernel input =
      Measure.dirac (realSpace .nonneg) proposalValue) :
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.densityQuotient environment result
          targetInterpretation proposalDensityInterpretation).kernel
        input =
      Measure.dirac (realSpace .nonneg) (importanceWeightValue targetValue proposalValue) := by
  let output := Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
    (e := FirstOrderContext.cons (.real .nonneg)
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment)))
    (o := (.real .nonneg)) (value := Core.Code.densityQuotientValue)
    Core.Code.densityQuotientValue_pure
  let proposalReading := proposalDensityInterpretation.rename
    (Binding.Renaming.weaken (.real .nonneg))
    (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
  refine (RePPL.Inference.Exact.Deterministic.dirac_bind_apply targetInterpretation
      (proposalReading.bind output) targetLaw).trans
    ?_
  refine (RePPL.Inference.Exact.Deterministic.dirac_bind_apply proposalReading output
      (value := proposalValue) ?_).trans
    ((Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval
        Core.Code.densityQuotientValue_pure output _).trans
      ?_)
  · exact (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename
        proposalDensityInterpretation (Binding.Renaming.weaken (.real .nonneg)) _ _).trans
      ((congrArg proposalDensityInterpretation.kernel
          (Binding.Renaming.eval_weaken base (context := ty :: context) (bound := (.real .nonneg))
            targetValue input)).trans
        proposalLaw)
  · rw [importanceWeightValue_div]
    change Measure.dirac _ ((Core.Code.weightQuotient (.var (.tail .head)) Binding.Renaming.id
      (.var .head)).eval base (Core.Code.weightQuotient_pure rfl rfl) (proposalValue, targetValue, input)) = _
    rw [Core.Code.weightQuotient_eval _ _ _ _ rfl rfl, Binding.Renaming.eval_id]
    simp only [phrase_eval, Core.Var.get]
    change Measure.dirac _ (NNReal.ofReal (Construction.Dedekind.div
      (NNReal.toReal targetValue) (NNReal.toReal proposalValue))) = _
    rw [← NNReal.toReal_div, Probability.Real.NNReal.ofReal_toReal]
    rfl

/-- The step's law is the sampler's law pushed onto pairs by the value the
density code reads at each draw. -/
theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.importanceStep_law
    {sampler : context ⊢ Prob ty} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      sampler)
    (densityInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) (.real .nonneg) density)
    {input : Core.Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point,
      (densityInterpretation).kernel (point, input) =
        Measure.dirac (realSpace .nonneg) (weight point))
    (weightMeasurable : MeasurableMap result.space nonnegativeBorel weight) :
    ((Meaning.Safe.FirstOrder.FirstOrderInterpretation.importanceStep environment result
          samplerInterpretation densityInterpretation).kernel)
        input =
      ((samplerInterpretation).kernel input).map (fun point => (point, weight point))
        (Space.pair_measurable (MeasurableMap.identity result.space) weightMeasurable) := by
  have scalarMeasurable : MeasurableMap result.space (realSpace .nonneg) weight := by
    exact weightMeasurable
  have rawLaw :
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.importanceStep environment result
              samplerInterpretation densityInterpretation).kernel
            input =
          (samplerInterpretation.kernel input).map (fun point => (point, weight point))
            (Space.pair_measurable (MeasurableMap.identity result.space) scalarMeasurable) := by
    let output := Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
      (e := FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      (o := .product result (.real .nonneg)) (value := Core.Code.importanceDraw)
      (Core.Code.importanceDraw_pure result.total)
    refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply result
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.importanceStep environment result
          samplerInterpretation densityInterpretation)
        (densityInterpretation.bind output) input).trans
      ?_
    refine (congrArg (Measure.bind (samplerInterpretation.kernel input))
        (Kernel.ext fun point => ?_)).trans
      (Measure.bind_deterministic _ _ _)
    rw [Kernel.precomp_apply]
    rw [Kernel.deterministic_apply]
    exact (RePPL.Inference.Exact.Deterministic.dirac_bind_apply densityInterpretation output
        (value := weight point) (densityLaw point)).trans
      (by
        rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval
            (Core.Code.importanceDraw_pure result.total) output _]
        simp only [Core.Code.importanceDraw, phrase_eval, Core.Var.get] <;> rfl)
  exact rawLaw

end HigherOrder.FirstOrderInterpretation

end RePPL.Ch

namespace RePPL.Inference.Weighted.Estimators.Importance

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Inference.Weighted.Estimate Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.Exact.Church RePPL.Inference.Weighted.Estimate RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Weighting RePPL.Inference.Density.Densities.Condition RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-! ### Premise producers -/
/-- A probability program samples its own law. -/
@[macro_inline] def selfSampler {environment : FirstOrderContext context}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {proposal : context ⊢ Prob ty} (proposalInterpretation : Meaning.Safe proposal Set.univ) :
    Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt (Exact.Encoded.lawEncoding measurable) ty) proposal :=
  Exact.Sampler.Law.selfAt _ proposal proposalInterpretation

/-- `ratioDensity`: the model's density against the proposal's law, from the
two programs' densities against one reference `ν`. The exhibit reads both
density codes at the point and divides. `support` is the obligation: the
model is absolutely continuous with respect to the proposal. The contract is
Probability's `isDensity_densityRatio`. -/
@[macro_inline] def ratioDensity {grade : Grade} {model : Code context grade ty}
    {proposal : context ⊢ Prob ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {reference : Kernel source result.space}
    (proposalInterpretation : Meaning.Safe proposal Set.univ)
    (targetDensity : Exact.Deterministic.ChurchDensityCodeAnswer source environment result encode
      measurable grade model reference)
    (proposalDensity : Exact.Deterministic.ChurchDensityCodeAnswer source environment result
      encode measurable .prob proposal reference)
    (support : ∀ parameter,
      Measure.AbsolutelyContinuous
        (familyView source environment result encode measurable targetDensity.target parameter)
        (familyView source environment result encode measurable proposalDensity.target parameter)) :
    Exact.Deterministic.ChurchDensityCodeAnswer source environment result encode measurable grade
      model
      (((⟨proposalInterpretation⟩ : FirstOrderInterpretation environment result
          proposal)).kernel.precomp
        encode measurable) where
  exhibit := Code.densityQuotient targetDensity.exhibit proposalDensity.exhibit
  holds := by
    obtain ⟨targetWeight, ⟨targetInterpretation, targetLaw⟩, targetAgreement⟩ :=
      targetDensity.realization
    obtain ⟨proposalWeight, ⟨proposalDensityInterpretation, proposalLaw⟩, proposalAgreement⟩ :=
      proposalDensity.realization
    obtain ⟨targetMeasurable, targetIsDensity⟩ := targetDensity.satisfaction
    obtain ⟨proposalMeasurable, proposalIsDensity⟩ := proposalDensity.satisfaction
    let quotient := fun pair => importanceWeightValue (targetWeight pair) (proposalWeight pair)
    refine ⟨targetDensity.target,
      fun parameter point => ENNReal.finite (quotient (parameter, point)), targetDensity.denotation,
      ⟨?_, fun parameter => ?_⟩, quotient,
      ⟨FirstOrderInterpretation.densityQuotient environment result targetInterpretation
          proposalDensityInterpretation,
        fun pair =>
          FirstOrderInterpretation.densityQuotient_law (environment := environment)
            (result := result) targetInterpretation proposalDensityInterpretation (targetLaw pair)
            (proposalLaw pair)⟩,
      fun _ _ => rfl⟩
    · have targetReads : (fun pair : α × ty.denote base => targetDensity.witness pair.1 pair.2) =
          fun pair => ENNReal.finite (targetWeight pair) := funext fun pair =>
        (targetAgreement pair.1 pair.2).symm
      have proposalReads : (fun pair : α × ty.denote base =>
            proposalDensity.witness pair.1 pair.2) =
          fun pair => ENNReal.finite (proposalWeight pair) := funext fun pair =>
        (proposalAgreement pair.1 pair.2).symm
      rw [targetReads] at targetMeasurable
      rw [proposalReads] at proposalMeasurable
      change ENNRealMeasurable _ (fun pair => ENNReal.finite (quotient pair))
      rw [show (fun pair => ENNReal.finite (quotient pair)) =
          fun pair =>
            ENNReal.finite (Probability.Measure.densityRatio
              (fun pair => ENNReal.finite (targetWeight pair))
              (fun pair => ENNReal.finite (proposalWeight pair)) pair)
          from funext fun pair =>
            congrArg ENNReal.finite (importanceWeightValue_eq targetWeight proposalWeight pair)]
      exact densityRatio_measurable targetMeasurable proposalMeasurable
    · let targetAt := fun point => targetWeight (parameter, point)
      let proposalAt := fun point => proposalWeight (parameter, point)
      have targetReads : targetDensity.witness parameter =
          fun point => ENNReal.finite (targetAt point) := funext fun point =>
        (targetAgreement parameter point).symm
      have proposalReads : proposalDensity.witness parameter =
          fun point => ENNReal.finite (proposalAt point) := funext fun point =>
        (proposalAgreement parameter point).symm
      have targetSlice := Kernel.jointly_measurable_slice targetMeasurable parameter
      have proposalSlice := Kernel.jointly_measurable_slice proposalMeasurable parameter
      have targetAtDensity := targetIsDensity parameter
      have proposalAtDensity := proposalIsDensity parameter
      rw [targetReads] at targetSlice targetAtDensity
      rw [proposalReads] at proposalSlice proposalAtDensity
      have proposalSame : familyView source environment result encode measurable
            proposalDensity.target parameter =
          ((⟨proposalInterpretation⟩ : FirstOrderInterpretation environment result proposal)).kernel
            (encode parameter) :=
        law_target_reading_apply proposalDensity
          ((⟨proposalInterpretation⟩ : FirstOrderInterpretation environment result proposal))
          parameter
      have ratio := isDensity_densityRatio targetSlice proposalSlice targetAtDensity
        proposalAtDensity (by
          rw [proposalSame,
            (((⟨proposalInterpretation⟩ : FirstOrderInterpretation environment result
                proposal)).kernel_isProbability
              _).univ_eq_one]
          exact fun top => nomatch top) (fun _ top => nomatch top)
        (support_null targetSlice proposalSlice targetAtDensity proposalAtDensity
          (support parameter))
      rw [proposalSame] at ratio
      change Measure.IsDensity _ (((⟨proposalInterpretation⟩ : FirstOrderInterpretation environment result proposal)).kernel (encode parameter))
        (fun point => ENNReal.finite (importanceWeightValue (targetAt point) (proposalAt point)))
      rw [show (fun point =>
            ENNReal.finite (importanceWeightValue (targetAt point) (proposalAt point))) =
          fun point =>
            ENNReal.finite (Probability.Measure.densityRatio
              (fun point => ENNReal.finite (targetAt point))
              (fun point => ENNReal.finite (proposalAt point)) point)
          from funext fun point =>
            congrArg ENNReal.finite (importanceWeightValue_eq targetAt proposalAt point)]
      exact ratio

/-! ### Importance through an SMC step -/
/-- Integrating a density, times an integrand, against the reference restricted
to where the proposal's density is positive gives the target's integral, when
the target is absolutely continuous with respect to the proposal. -/
@[trust_claim] theorem lintegral_support_density {β : Type} {space : Space β}
    {reference target proposal : Measure space} {density support : β → ENNReal}
    (densityMeasurable : ENNRealMeasurable space density)
    (supportMeasurable : ENNRealMeasurable space support)
    (targetDensity : Measure.IsDensity target reference density)
    (proposalDensity : Measure.IsDensity proposal reference support)
    (continuous : Measure.AbsolutelyContinuous target proposal) {function : β → ENNReal}
    (measurable : ENNRealMeasurable space function) :
    lintegral (reference.restrict fun point => support point ≠ ENNReal.zero)
        (fun point => ENNReal.mul (density point) (function point)) =
      lintegral target function := by
  have vanishing :=
    ENNRealMeasurable.eq_set supportMeasurable (ENNRealMeasurable.constant space ENNReal.zero)
  have region : space.Measurable (fun point => support point ≠ ENNReal.zero) :=
    space.complement vanishing
  have nullProposal : proposal (fun point => support point = ENNReal.zero) = ENNReal.zero := by
    rw [proposalDensity, Measure.withDensity_apply_eq_zero_iff supportMeasurable vanishing]
    have empty : Set.inter (fun point => support point = ENNReal.zero)
          (fun point => support point ≠ ENNReal.zero) = Set.empty := Set.ext fun _ =>
      ⟨fun both => both.2 both.1, fun none => nomatch none⟩
    rw [empty]
    exact reference.empty_apply
  have outside : Set.complement (fun point => support point ≠ ENNReal.zero) =
      fun point => support point = ENNReal.zero := Set.ext fun _ =>
    ⟨fun outside => Classical.byContradiction outside, fun vanishes nonzero => nonzero vanishes⟩
  rw [← lintegral_withDensity _ densityMeasurable measurable,
    Measure.withDensity_restrict _ _ region, ← targetDensity,
    Measure.restrict_eq_self_of_complement_null]
  show target _ = ENNReal.zero
  rw [outside]
  exact continuous vanishing nullProposal

/-- A reciprocal sampler for a proposal and a density estimate for a model,
against one reference, give the facts of the SMC step that draws `(x, v)`, reads
the estimate at `x`, and returns `(x, v · e)`. The SMC step equation is
`lintegral_support_density`, whose obligation is the support condition: the
model is absolutely continuous with respect to the proposal. -/
@[trust_claim] theorem reciprocalImportance_facts {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (reciprocal : ChurchReciprocalAnswer source environment result .prob proposal reference
      encoding)
    (estimate : ChurchDensityEstimateAnswer source environment result grade model reference
      encoding)
    (support : ∀ parameter,
      Measure.AbsolutelyContinuous
        (familyView source environment result encoding.encode encoding.measurable estimate.target
          parameter)
        (familyView source environment result encoding.encode encoding.measurable reciprocal.target
          parameter)) :
    Step.SMCStepFacts environment result result encoding.encode model reciprocal.exhibit
      estimate.exhibit (.var .head) := by
  obtain ⟨proposalDensity, ⟨proposalMeasurable, proposalIsDensity⟩, properlyWeighted⟩ :=
    sat_reciprocallyWeighted.mp ((Core.Request.pullback_sat _ _ _ _).mp reciprocal.satisfaction)
  obtain ⟨density, ⟨densityMeasurable, isDensity⟩, unbiased⟩ :=
    sat_unbiasedDensity.mp ((Core.Request.pullback_sat _ _ _ _).mp estimate.satisfaction)
  obtain ⟨drawMeaning, drawKernel⟩ := reciprocal.realization
  obtain ⟨numeratorMeaning, numeratorKernel⟩ := estimate.realization
  let modelMeaning := law_meaning estimate
  refine ⟨modelMeaning, drawMeaning, numeratorMeaning, result.total,
    ValueMeasurable.var (FirstOrderContext.cons result environment) .head, density,
    fun parameter => ?_, fun parameter function measurable => ?_⟩
  · have estimated := unbiased.section parameter
    rw [← numeratorKernel] at estimated
    exact estimated
  · have properlyWeightedAt := (properlyWeighted parameter).2
    rw [← drawKernel, Kernel.precomp_apply] at properlyWeightedAt
    have modelAt : modelMeaning.kernel (encoding.encode parameter) =
        familyView source environment result encoding.encode encoding.measurable estimate.target
          parameter := (law_target_reading_apply estimate modelMeaning parameter).symm
    rw [properlyWeightedAt.change, modelAt]
    simpa only [phrase_eval, Var.get] using lintegral_support_density
      (Kernel.jointly_measurable_slice densityMeasurable parameter)
      (Kernel.jointly_measurable_slice proposalMeasurable parameter) (isDensity parameter)
      (proposalIsDensity parameter) (support parameter) measurable

/-- Importance from a reciprocal sampler for the proposal and a density
estimate for the model, against one reference: draw `(x, v)`, read the
estimate `e` at `x`, and return `(x, v · e)`. Its obligation is that the
model is absolutely continuous with respect to the proposal. It is not
registered, because no properly weighted goal fixes the reference. -/
@[macro_inline, trust_claim] def reciprocalImportance {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (reciprocal : ChurchReciprocalAnswer source environment result .prob proposal reference
      encoding)
    (estimate : ChurchDensityEstimateAnswer source environment result grade model reference
      encoding)
    (support : ∀ parameter,
      Measure.AbsolutelyContinuous
        (familyView source environment result encoding.encode encoding.measurable estimate.target
          parameter)
        (familyView source environment result encoding.encode encoding.measurable reciprocal.target
          parameter)) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer source environment model
      encoding :=
  Step.smcStepSampler (Step.smcStepCode reciprocal.exhibit estimate.exhibit (ch% point ⊢ point))
    (Meaning.Rewrite.LawRefines.refl _).kernelRefines
    (reciprocalImportance_facts reciprocal estimate support)

/-- A density estimate against a proposal's law gives the support condition: a
measure with a density is absolutely continuous with respect to its
reference. -/
@[trust_claim] theorem density_support {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : Meaning.Safe proposal Set.univ)
    (density : ChurchDensityEstimateAnswer source environment result grade model
      (encoding.read
        ((⟨proposalMeaning⟩ : FirstOrderInterpretation environment result proposal)).kernel)
      encoding)
    (parameter : α) :
    Measure.AbsolutelyContinuous
      (familyView source environment result encoding.encode encoding.measurable density.target
        parameter)
      ((encoding.read
          ((⟨proposalMeaning⟩ : FirstOrderInterpretation environment result proposal)).kernel)
        parameter) := by
  obtain ⟨weight, ⟨_, isDensity⟩, _⟩ := sat_unbiasedDensity.mp ((Core.Request.pullback_sat _ _ _ _).mp density.satisfaction)
  rw [isDensity parameter]
  apply Measure.absolutelyContinuous_withDensity

/-! ### The template -/
/-- The importance contract: the body is `reciprocalImportance`'s SMC step at
the sampler's unit-weight draws, whose support condition the density estimate
against the proposal's law gives. -/
contract importance by
  exact (Step.smcStepSampler (importance.body sampler.exhibit density.exhibit)
    (Step.importance_lawRefines _ _).kernelRefines
    (reciprocalImportance_facts (Estimate.unitReciprocal sampler proposalInterpretation) density
      fun parameter => by
        rw [law_target_reading_apply (Estimate.unitReciprocal sampler proposalInterpretation)
            (law_meaning (Estimate.unitReciprocal sampler proposalInterpretation)) parameter,
          ← Kernel.precomp_apply _ encoding.encode encoding.measurable]
        exact density_support proposalInterpretation density parameter)).holds

attribute [api rules, explicit_cut] importance

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

@[trust_claim] theorem condition_law {proposal : context ⊢ Prob ty}
    {likelihood : Val (ty :: context) (.real .nonneg)}
    (condSafe : Safe (Code.condition proposal likelihood) Measure.Set.univ)
    (proposalSafe : Safe proposal Measure.Set.univ)
    (likelihoodSafe : Safe likelihood Measure.Set.univ)
    (input : (environment context).Carrier) :
    Laws.embed .sfin (space ty) (meaning (Code.condition proposal likelihood) condSafe input) =
      SFinite.weight
        (Hom.comp finiteWeight
          (Hom.comp (meaning likelihood likelihoodSafe)
            (QuasiBorel.Space.pair (Hom.identity (space ty))
              (Hom.constant (space ty) (environment context) input))))
        (Laws.embed .prob (space ty) (meaning proposal proposalSafe input)) := by
  let scoredSafe : Safe (.score likelihood) Measure.Set.univ := Safe.score likelihoodSafe
  let retVal : Val (.unit :: ty :: context) ty := .var (.tail .head)
  let bodySafe : Safe (.bind (.score likelihood) (.ret retVal)) Measure.Set.univ :=
    Safe.bind scoredSafe (Safe.ret (Safe.var (.tail .head)))
  change Laws.embed (Grade.prob.join (Grade.sfin.join Grade.prob)) (space ty)
      (meaning (.bind proposal (.bind (.score likelihood) (.ret retVal))) condSafe input) = _
  erw [bind_embed_everywhere proposal _ condSafe proposalSafe bodySafe input, SFinite.weight_apply]
  refine congrArg (SFinite.bind _) (Hom.ext fun value => ?_)
  change Laws.embed (Grade.sfin.join Grade.prob) (space ty)
      (meaning (.bind (.score likelihood) (.ret retVal)) bodySafe (value, input)) =
    SFinite.weightedPoint (space ty)
      (ENNReal.finite (meaning likelihood likelihoodSafe (value, input)), value)
  erw [bind_embed_everywhere (.score likelihood) (.ret retVal) bodySafe scoredSafe
      (Safe.ret (Safe.var (.tail .head))) (value, input)]
  rw [Safe.Rules.score_apply _ scoredSafe likelihoodSafe (value, input),
    Ch.Meaning.Space.Primitive.scoreValue_apply]
  erw [SFinite.bind_map, SFinite.score_bind]
  change SFinite.scale (space ty)
      (ENNReal.finite (meaning likelihood likelihoodSafe (value, input)),
        Laws.embed .prob (space ty)
          (meaning (.ret retVal) (Safe.ret (Safe.var (.tail .head))) ((), value, input))) = _
  rw [Safe.Rules.ret_everywhere_of retVal (Safe.ret (Safe.var (.tail .head)))
      (Safe.var (.tail .head)) ((), value, input),
    Safe.Values.var_apply (context := .unit :: ty :: context) (.tail .head)
      (Safe.var (.tail .head)) ((), value, input),
    Ch.Meaning.Space.Laws.embed_unit]
  rfl

/-- Conditioned program density against its proposal's QBS law, delivered as code. -/
@[macro_inline, trust_claim] def conditionCodeAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {proposal : context ⊢ Prob ty}
    (proposalSafe : Safe proposal Measure.Set.univ)
    (likelihood : Exact.Law.Continuous.Law.Scalar (ty :: context)) :
    Core.Law.LawAnswer
      (Density.Law.densityCodeAt encode ty fun x =>
        Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)))
      (Code.condition proposal likelihood.value) where
  exhibit := ch% pure likelihood.value
  holds := by
    let condSafe : Safe (Code.condition proposal likelihood.value) Measure.Set.univ :=
      Safe.bind proposalSafe (Safe.bind (Safe.score likelihood.safe) (Safe.ret (Safe.var (.tail .head))))
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp finiteWeight
        (Hom.comp likelihood.eval (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode))
    refine ⟨Hom.comp (Laws.embed .sfin (space ty))
        (meaning (Code.condition proposal likelihood.value) condSafe),
      witness, Core.Law.lawDenotation _ condSafe, fun x => ?_, Safe.ret likelihood.safe,
      fun x value => ⟨likelihood.eval (value, encode x),
        Safe.Rules.ret_everywhere_of likelihood.value (Safe.ret likelihood.safe) likelihood.safe _,
        rfl⟩⟩
    exact condition_law condSafe proposalSafe likelihood.safe (encode x)

/-- Chain rule for a conditioned program's scalar density at arbitrary QBS
encoding and result type. -/
@[macro_inline, trust_claim] def conditionChainAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {proposal : context ⊢ Prob ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (likelihood : Exact.Law.Continuous.Law.Scalar (ty :: context))
    (inner : Core.Law.LawAnswer (Density.Law.densityAt encode ty reference) proposal) :
    Core.Law.LawAnswer (Density.Law.densityAt encode ty reference)
      (Code.condition proposal likelihood.value) where
  exhibit :=
    ⟨ch% inner.exhibit.value * likelihood.value,
      Bool.and_eq_true_iff.mpr ⟨inner.exhibit.executable, likelihood.executable⟩⟩
  holds := by
    obtain ⟨_, innerWitness, ⟨proposalSafe, rfl⟩, innerSat, innerReal⟩ := inner.holds
    let innerW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := innerWitness
    let innerScalar : Exact.Law.Continuous.Law.Scalar (ty :: context) := inner.exhibit
    let condSafe : Safe (Code.condition proposal likelihood.value) Measure.Set.univ :=
      Safe.bind proposalSafe (Safe.bind (Safe.score likelihood.safe) (Safe.ret (Safe.var (.tail .head))))
    let likeW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp finiteWeight
        (Hom.comp likelihood.eval (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode))
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (QuasiBorel.Space.pair innerW likeW)
    let prodScalar : Exact.Law.Continuous.Law.Scalar (ty :: context) :=
      ⟨.mul (d := .nonneg) (e := .nonneg) rfl innerScalar.value likelihood.value,
        Bool.and_eq_true_iff.mpr ⟨innerScalar.executable, likelihood.executable⟩⟩
    refine ⟨Hom.comp (Laws.embed .sfin (space ty))
        (meaning (Code.condition proposal likelihood.value) condSafe),
      witness, Core.Law.lawDenotation _ condSafe, fun x => ?_, fun x value => ?_⟩
    · change Laws.embed .sfin (space ty)
          (meaning (Code.condition proposal likelihood.value) condSafe (encode x)) = _
      rw [condition_law condSafe proposalSafe likelihood.safe (encode x)]
      have hInner : Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)) =
          SFinite.weight (Density.Law.sectionWeight innerW x) (reference x) := innerSat x
      rw [hInner, SFinite.weight_weight]
      rfl
    · change ENNReal.finite (meaning prodScalar.value prodScalar.safe (value, encode x)) =
        ENNReal.mul (innerW (value, x)) (ENNReal.finite (likelihood.eval (value, encode x)))
      rw [Safe.Values.binary_apply _ _ _ prodScalar.safe innerScalar.safe likelihood.safe]
      change ENNReal.finite (NNReal.mul (innerScalar.eval (value, encode x))
          (likelihood.eval (value, encode x))) = _
      rw [← ENNReal.finite_mul_finite, innerReal x value]

/-- Chain rule for a conditioned program's code density at arbitrary QBS
encoding and result type. -/
@[macro_inline, trust_claim] def conditionChainCodeAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {proposal : context ⊢ Prob ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (likelihood : Exact.Law.Continuous.Law.Scalar (ty :: context))
    (inner : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) proposal) :
    Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference)
      (Code.condition proposal likelihood.value) where
  exhibit :=
    let factor := likelihood.value
    ch% do
      let density ← inner.exhibit
      return density * factor
  holds := by
    obtain ⟨_, innerWitness, ⟨proposalSafe, rfl⟩, innerSat, innerCodeSafe, innerReal⟩ := inner.holds
    let innerW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := innerWitness
    let condSafe : Safe (Code.condition proposal likelihood.value) Measure.Set.univ :=
      Safe.bind proposalSafe (Safe.bind (Safe.score likelihood.safe) (Safe.ret (Safe.var (.tail .head))))
    let likeWeakSafe : Safe (likelihood.value.weaken (.real .nonneg)) Measure.Set.univ :=
      Safe.rename likelihood.value (Syntax.Binding.Renaming.weaken (.real .nonneg)) likelihood.safe
    let prodVal : Val (.real .nonneg :: ty :: context) (.real .nonneg) :=
      .mul (d := .nonneg) (e := .nonneg) rfl (.var .head) (likelihood.value.weaken (.real .nonneg))
    let prodValSafe : Safe prodVal Measure.Set.univ :=
      Safe.binary (.mul rfl) (Safe.var .head) likeWeakSafe
    let exhibitSafe : Safe (.bind inner.exhibit (.ret prodVal)) Measure.Set.univ :=
      Safe.bind innerCodeSafe (Safe.ret prodValSafe)
    let likeW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp finiteWeight
        (Hom.comp likelihood.eval (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode))
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (QuasiBorel.Space.pair innerW likeW)
    refine ⟨Hom.comp (Laws.embed .sfin (space ty))
        (meaning (Code.condition proposal likelihood.value) condSafe),
      witness, Core.Law.lawDenotation _ condSafe, fun x => ?_, exhibitSafe, fun x value => ?_⟩
    · change Laws.embed .sfin (space ty)
          (meaning (Code.condition proposal likelihood.value) condSafe (encode x)) = _
      rw [condition_law condSafe proposalSafe likelihood.safe (encode x)]
      have hInner : Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)) =
          SFinite.weight (Density.Law.sectionWeight innerW x) (reference x) := innerSat x
      rw [hInner, SFinite.weight_weight]
      rfl
    · obtain ⟨w, hLaw, hFin⟩ := innerReal x value
      refine ⟨NNReal.mul w (likelihood.eval (value, encode x)), ?_, ?_⟩
      · apply Laws.embed_injective .prob (space (.real .nonneg))
        erw [bind_embed_everywhere inner.exhibit (.ret prodVal) exhibitSafe innerCodeSafe
            (Safe.ret prodValSafe) (value, encode x),
          hLaw, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        change Laws.embed .prob (space (.real .nonneg))
            (meaning (.ret prodVal) (Safe.ret prodValSafe) (w, value, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of prodVal (Safe.ret prodValSafe) prodValSafe (w, value, encode x),
          Safe.Values.binary_apply _ _ _ prodValSafe (Safe.var .head) likeWeakSafe,
          Safe.Values.var_apply (context := .real .nonneg :: ty :: context) .head (Safe.var .head)
            (w, value, encode x),
          Safe.Meaning.weaken (bound := .real .nonneg) likelihood.value likelihood.safe likeWeakSafe
            w (value, encode x)]
        rfl
      · rw [← ENNReal.finite_mul_finite, hFin]
        rfl

/-- Ratio of two deterministic density codes against a shared reference at
arbitrary QBS encoding and result type. -/
@[macro_inline, trust_claim] def ratioDensityCodeAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (proposalSafe : Safe proposal Measure.Set.univ)
    (targetDensity : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) model)
    (proposalDensity : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) proposal)
    (support : ∀ x,
      Measure.AbsolutelyContinuous (targetDensity.target (encode x)).val
        (proposalDensity.target (encode x)).val) :
    Core.Law.LawAnswer
      (Density.Law.densityCodeAt encode ty fun x =>
        Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)))
      model where
  exhibit := Code.densityQuotient targetDensity.exhibit proposalDensity.exhibit
  holds := by
    obtain ⟨targetTarget, targetWitness, targetDen, targetSat, targetCodeSafe, targetReal⟩ :=
      targetDensity.holds
    obtain ⟨proposalTarget, proposalWitness, proposalDen, proposalSat, proposalCodeSafe, proposalReal⟩ :=
      proposalDensity.holds
    let targetW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := targetWitness
    let proposalW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := proposalWitness
    have hProposalDen : proposalTarget =
        Hom.comp (Laws.embed .prob (space ty)) (meaning proposal proposalSafe) :=
      (Core.Law.churchLawSubject context .prob ty).functional proposalDen
        (Core.Law.lawDenotation proposal proposalSafe)
    let propWeak := proposalDensity.exhibit.rename (Syntax.Binding.Renaming.weaken (.real .nonneg))
    let propWeakSafe : Safe propWeak Measure.Set.univ :=
      Safe.rename proposalDensity.exhibit (Syntax.Binding.Renaming.weaken (.real .nonneg))
        proposalCodeSafe
    let innerSafe : Safe (.bind propWeak (.ret Code.densityQuotientValue)) Measure.Set.univ :=
      Safe.bind propWeakSafe (Safe.ret Code.densityQuotientValue_safe)
    let exhibitSafe : Safe (Code.densityQuotient targetDensity.exhibit proposalDensity.exhibit)
        Measure.Set.univ :=
      Safe.bind targetCodeSafe innerSafe
    let quotEstimator : Hom (QuasiBorel.Space.product (space ty) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning (Code.densityQuotient targetDensity.exhibit proposalDensity.exhibit) exhibitSafe)
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Weighted.Estimate.estimatorMean quotEstimator
    have hQuotAt : ∀ x y tw pw,
        meaning targetDensity.exhibit targetCodeSafe (y, encode x) =
          Laws.unit .prob (space (.real .nonneg)) tw →
        meaning proposalDensity.exhibit proposalCodeSafe (y, encode x) =
          Laws.unit .prob (space (.real .nonneg)) pw →
        meaning (Code.densityQuotient targetDensity.exhibit proposalDensity.exhibit)
            exhibitSafe (y, encode x) =
          Laws.unit .prob (space (.real .nonneg)) (NNReal.div tw pw) := by
      intro x y tw pw hT hP
      apply Laws.embed_injective .prob (space (.real .nonneg))
      unfold Code.densityQuotient
      erw [bind_embed_everywhere targetDensity.exhibit _ exhibitSafe targetCodeSafe innerSafe
          (y, encode x),
        hT, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
      change Laws.embed .prob (space (.real .nonneg))
          (meaning (.bind propWeak (.ret Code.densityQuotientValue)) innerSafe (tw, y, encode x)) = _
      erw [bind_embed_everywhere propWeak (.ret Code.densityQuotientValue) innerSafe propWeakSafe
          (Safe.ret Code.densityQuotientValue_safe) (tw, y, encode x)]
      have hPropWeak : meaning propWeak propWeakSafe (tw, y, encode x) =
          meaning proposalDensity.exhibit proposalCodeSafe (y, encode x) :=
        Safe.Meaning.weaken (bound := .real .nonneg) proposalDensity.exhibit proposalCodeSafe
          propWeakSafe tw (y, encode x)
      rw [hPropWeak, hP, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
      change Laws.embed .prob (space (.real .nonneg))
          (meaning (.ret Code.densityQuotientValue) (Safe.ret Code.densityQuotientValue_safe)
            (pw, tw, y, encode x)) = _
      rw [Safe.Rules.ret_everywhere_of Code.densityQuotientValue
          (Safe.ret Code.densityQuotientValue_safe) Code.densityQuotientValue_safe
          (pw, tw, y, encode x)]
      unfold Code.densityQuotientValue
      rw [Ratio.weightQuotient_meaning (.var (.tail .head)) Syntax.Binding.Renaming.id (.var .head)
          Code.densityQuotientValue_safe (Safe.var (.tail .head)) (Safe.var .head)
          (pw, tw, y, encode x) (pw, tw, y, encode x) (fun _ => rfl),
        Safe.Values.var_apply (context := .real .nonneg :: .real .nonneg :: ty :: context)
          (.tail .head) (Safe.var (.tail .head)) (pw, tw, y, encode x),
        Safe.Values.var_apply (context := .real .nonneg :: .real .nonneg :: ty :: context)
          .head (Safe.var .head) (pw, tw, y, encode x)]
      rfl
    refine ⟨targetTarget, witness, targetDen, fun x => ?_, exhibitSafe, fun x y => ?_⟩
    · apply SFinite.Law.ext
      rw [SFinite.weight_val]
      have hTargetDens : Measure.IsDensity (targetTarget (encode x)).val (reference x).val
          (Density.Law.sectionWeight targetW x) := by
        change (targetTarget (encode x)).val = _
        rw [targetSat x, SFinite.weight_val]
      have hProposalDens : Measure.IsDensity (proposalTarget (encode x)).val (reference x).val
          (Density.Law.sectionWeight proposalW x) := by
        change (proposalTarget (encode x)).val = _
        rw [proposalSat x, SFinite.weight_val]
      have hPropEq : proposalTarget (encode x) =
          Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)) :=
        congrArg (fun f => f (encode x)) hProposalDen
      have hPropFin : (proposalTarget (encode x)).val Measure.Set.univ ≠ ENNReal.top := by
        rw [hPropEq]
        change (meaning proposal proposalSafe (encode x)).val.val Measure.Set.univ ≠ ENNReal.top
        rw [(meaning proposal proposalSafe (encode x)).val.property.univ_eq_one]
        exact fun top => nomatch top
      have hTargetFin : ∀ y, Density.Law.sectionWeight targetW x y ≠ ENNReal.top := by
        intro y hTop
        obtain ⟨tw, _, hTFin⟩ := targetReal x y
        change targetW (y, x) = ENNReal.top at hTop
        rw [← hTFin] at hTop
        exact nomatch hTop
      have hTT : targetTarget = targetDensity.target :=
        (Core.Law.churchLawSubject context grade ty).functional targetDen targetDensity.denotation
      have hPT : proposalTarget = proposalDensity.target :=
        (Core.Law.churchLawSubject context .prob ty).functional proposalDen proposalDensity.denotation
      have hSupp : Measure.AbsolutelyContinuous (targetTarget (encode x)).val
          (proposalTarget (encode x)).val := by
        rw [hTT, hPT]
        exact support x
      have hRatio := Measure.isDensity_densityRatio
        (SFinite.weight_measurable (Density.Law.sectionWeight targetW x))
        (SFinite.weight_measurable (Density.Law.sectionWeight proposalW x))
        hTargetDens hProposalDens hPropFin hTargetFin
        (Ratio.support_null_law
          (SFinite.weight_measurable (Density.Law.sectionWeight targetW x))
          (SFinite.weight_measurable (Density.Law.sectionWeight proposalW x))
          hTargetDens hProposalDens hSupp)
      rw [hPropEq] at hRatio
      have hSec : (Density.Law.sectionWeight witness x).apply =
          fun y => ENNReal.finite (Measure.densityRatio
            (Density.Law.sectionWeight targetW x)
            (Density.Law.sectionWeight proposalW x) y) := by
        funext y
        obtain ⟨tw, hTLaw, hTFin⟩ := targetReal x y
        obtain ⟨pw, hPLaw, hPFin⟩ := proposalReal x y
        change witness (y, x) = _
        rw [Weighted.Estimate.estimatorMean_apply]
        change Measure.lintegral
            (meaning (Code.densityQuotient targetDensity.exhibit proposalDensity.exhibit)
              exhibitSafe (y, encode x)).val.val ENNReal.finite = _
        rw [hQuotAt x y tw pw hTLaw hPLaw]
        refine (Measure.lintegral_dirac _ _ (SFinite.weight_measurable finiteWeight)).trans ?_
        apply congrArg ENNReal.finite
        have hEqT : Density.Law.sectionWeight targetW x y = ENNReal.finite tw := hTFin.symm
        have hEqP : Density.Law.sectionWeight proposalW x y = ENNReal.finite pw := hPFin.symm
        classical
        unfold Measure.densityRatio
        rw [hEqT, hEqP]
        by_cases hZero : pw = NNReal.zero
        · have hZ : ENNReal.finite pw = ENNReal.zero := by rw [hZero]; rfl
          rw [ite_eq_left hZ]
          apply NNReal.ext
          rw [NNReal.toReal_div, hZero, NNReal.toReal_zero,
            Probability.Real.Construction.Dedekind.div_zero]
        · have hNz : ENNReal.finite pw ≠ ENNReal.zero := fun h => hZero (ENNReal.finite.inj h)
          rw [ite_eq_right hNz]
      rw [hSec]
      exact hRatio
    · obtain ⟨tw, hTLaw, _⟩ := targetReal x y
      obtain ⟨pw, hPLaw, _⟩ := proposalReal x y
      refine ⟨NNReal.div tw pw, hQuotAt x y tw pw hTLaw hPLaw, ?_⟩
      change _ = witness (y, x)
      rw [Weighted.Estimate.estimatorMean_apply]
      change _ = Measure.lintegral
          (meaning (Code.densityQuotient targetDensity.exhibit proposalDensity.exhibit)
            exhibitSafe (y, encode x)).val.val ENNReal.finite
      rw [hQuotAt x y tw pw hTLaw hPLaw]
      exact (Measure.lintegral_dirac _ _ (SFinite.weight_measurable finiteWeight)).symm

/-- Law-level facts for reciprocal importance sampling at arbitrary QBS
encoding and result type. -/
@[trust_claim] theorem reciprocalImportanceAt_facts {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (reciprocal : Core.Law.LawAnswer (Weighted.Estimate.reciprocalAt encode ty reference) proposal)
    (estimate : Core.Law.LawAnswer (Weighted.Estimate.densityEstimateAt encode ty reference) model)
    (support : ∀ x,
      Measure.AbsolutelyContinuous (estimate.target (encode x)).val
        (reciprocal.target (encode x)).val) :
    Step.SMCStepFactsAt encode model reciprocal.exhibit estimate.exhibit (.var .head) := by
  obtain ⟨propTarget, propSampler, propDen, ⟨propDens, propSat, propRecip⟩, propSamplerSafe,
    propSamplerReal⟩ := reciprocal.holds
  obtain ⟨modelTarget, estWitness, ⟨modelSafe, hModelDen⟩, ⟨modelDens, modelSat, modelUnbiased⟩,
    estSafe, estReal⟩ := estimate.holds
  let recCode : Code context .prob (.product ty (.real .nonneg)) := reciprocal.exhibit
  let propDensW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := propDens
  let modelDensW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := modelDens
  refine ⟨modelSafe, propSamplerSafe, estSafe, Safe.var .head, modelDensW, fun x u => ?_, fun x => ?_⟩
  · rw [estReal x u]
    exact modelUnbiased x u
  · apply SFinite.Law.ext
    have hMapId :
        Hom.comp (meaning (.var (.head : Var (ty :: context) ty)) (Safe.var .head))
          (QuasiBorel.Space.pair (Hom.identity (space ty))
            (Hom.constant (space ty) (environment context) (encode x))) =
        Hom.identity (space ty) := by
      apply Hom.ext
      intro u
      change meaning (.var (.head : Var (ty :: context) ty)) (Safe.var .head) (u, encode x) = u
      rw [Safe.Values.var_apply]
      rfl
    rw [hMapId, SFinite.map_id]
    have hDrawLane :
        (SFinite.bind
            (Laws.embed .prob (space (.product ty (.real .nonneg)))
              (meaning recCode propSamplerSafe (encode x)))
            (SFinite.weightedLane (space ty))).val =
          (reference x).val.restrict fun point =>
            Density.Law.sectionWeight propDensW x point ≠ ENNReal.zero := by
      have hRecX := (propRecip x).2
      rw [propSamplerReal] at hRecX
      exact hRecX
    have hModelAt : (Laws.embed grade (space ty) (meaning model modelSafe (encode x))).val =
        (modelTarget (encode x)).val :=
      congrArg (fun f => (f (encode x)).val) hModelDen.symm
    change (SFinite.weight (Density.Law.sectionWeight modelDensW x)
        (SFinite.bind
          (Laws.embed .prob (space (.product ty (.real .nonneg)))
            (meaning recCode propSamplerSafe (encode x)))
          (SFinite.weightedLane (space ty)))).val = _
    rw [SFinite.weight_val, hDrawLane, hModelAt]
    apply (Measure.eq_iff_lintegral _ _).mpr
    intro fn hFn
    rw [Measure.lintegral_withDensity _ (SFinite.weight_measurable (Density.Law.sectionWeight modelDensW x)) hFn]
    have hModelDens : Measure.IsDensity (modelTarget (encode x)).val (reference x).val
        (Density.Law.sectionWeight modelDensW x) := by
      change (modelTarget (encode x)).val = _
      rw [modelSat x, SFinite.weight_val]
    have hPropDens : Measure.IsDensity (propTarget (encode x)).val (reference x).val
        (Density.Law.sectionWeight propDensW x) := by
      change (propTarget (encode x)).val = _
      rw [propSat x, SFinite.weight_val]
    have hMT : modelTarget = estimate.target :=
      (Core.Law.churchLawSubject context grade ty).functional ⟨modelSafe, hModelDen⟩ estimate.denotation
    have hPT : propTarget = reciprocal.target :=
      (Core.Law.churchLawSubject context .prob ty).functional propDen reciprocal.denotation
    have hSupp : Measure.AbsolutelyContinuous (modelTarget (encode x)).val
        (propTarget (encode x)).val := by
      rw [hMT, hPT]
      exact support x
    exact lintegral_support_density
      (SFinite.weight_measurable (Density.Law.sectionWeight modelDensW x))
      (SFinite.weight_measurable (Density.Law.sectionWeight propDensW x))
      hModelDens hPropDens hSupp hFn

/-- Reciprocal importance sampling at arbitrary QBS encoding and result type. -/
@[macro_inline, trust_claim] def reciprocalImportanceAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (reciprocal : Core.Law.LawAnswer (Weighted.Estimate.reciprocalAt encode ty reference) proposal)
    (estimate : Core.Law.LawAnswer (Weighted.Estimate.densityEstimateAt encode ty reference) model)
    (support : ∀ x,
      Measure.AbsolutelyContinuous (estimate.target (encode x)).val
        (reciprocal.target (encode x)).val) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty) model :=
  Step.smcStepSamplerAt (Step.smcStepCode reciprocal.exhibit estimate.exhibit (ch% point ⊢ point))
    (Meaning.Rewrite.LawRefines.refl _)
    (reciprocalImportanceAt_facts reciprocal estimate support)

/-- Importance sampling at arbitrary QBS encoding and result type (including
higher-order contexts and closure-valued result types). -/
@[macro_inline, trust_claim] def importanceAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    (proposalSafe : Safe proposal Measure.Set.univ)
    (sampler : Core.Law.LawAnswer (Exact.Sampler.Law.exactSamplerAt encode ty) proposal)
    (density : Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt encode ty fun x =>
        Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)))
      model) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty) model :=
  Step.smcStepSamplerAt (importance.body sampler.exhibit density.exhibit)
    (Step.importance_lawRefines sampler.exhibit density.exhibit)
    (reciprocalImportanceAt_facts (Estimate.unitReciprocalAt sampler proposalSafe) density
      fun x => by
        obtain ⟨modelTarget, _, modelDen, ⟨modelDens, modelSat, _⟩, _⟩ := density.holds
        let modelDensW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := modelDens
        have hModelAt : (density.target (encode x)).val =
            ((Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x))).val).withDensity
              (Density.Law.sectionWeight modelDensW x) := by
          have hT : density.target = modelTarget :=
            (Core.Law.churchLawSubject context grade ty).functional density.denotation modelDen
          rw [hT, modelSat x, SFinite.weight_val]
        have hRecTarget : (Estimate.unitReciprocalAt sampler proposalSafe).target (encode x) =
            Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)) := by
          have hD := (Core.Law.churchLawSubject context .prob ty).functional
            (Estimate.unitReciprocalAt sampler proposalSafe).denotation
            (Core.Law.lawDenotation proposal proposalSafe)
          exact congrArg (fun f => f (encode x)) hD
        rw [hModelAt, hRecTarget]
        intro region hMeas hNull
        exact Measure.absolutelyContinuous_withDensity _ _ hMeas hNull)

end LawQBS

end RePPL.Inference.Weighted.Estimators.Importance
