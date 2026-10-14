import RePPL.Ag.Weighted.Finite
import RePPL.Ag.Templates.Command
import RePPL.Ag.Templates.Requests
import RePPL.Ag.Templates.Estimate
import RePPL.Ag.Templates.Stage
import RePPL.Ag.Continuous.Condition
import RePPL.Ag.Continuous.Density
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ag.Continuous.Tools
import Problib.Measure.Integral.Density.AlmostEverywhere
import Problib.Measure.Integral.Density.Ratio
import Problib.Measure.Integral.Lebesgue.Zero
import RePPL.Ch.Surface.Notation
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! The importance template, and densities that feed it.

An importance step draws `x` from a sampler for the proposal `q` and pairs it
with the weight `dπ/dq(x)`, read by density code at the draw. The step is a
Church program with one parameter and two holes (`importance.body`):

* the parameter is the proposal `q`;
* `importance.sampler` is a `ChurchSampleAnswer` for `q`, whose exhibit is the
  program that runs;
* `importance.density` is a `ChurchDensityEstimateAnswer` for the target
  against `q`'s law, whose exhibit fills the weight. A density code answers
  it through `estimateOfDensity`.

The template has no reference binder, so `cut_with importance (proposal := q)`
leaves `derive` every premise. The contract reads the body as a stage
(`Templates/Stage.lean`): the sampler at unit weight draws, the estimate is
the numerator, and the transform keeps the draw. `reciprocalImportance` is
that stage for any reciprocal sampler and estimate against one reference, and
its law is Problib's `barycenterKernel_stage` read through
`lintegral_support_density`. The proposal's draws, carried with the estimate,
are properly weighted for the target's unnormalized measure. A positive finite
mass turns that into the request for proper weighting up to a constant that
`importancePlan` answers (`importanceWeighted`).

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
  `support_null` reads it back as the density-level premise of Problib's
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

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Inference
open Ch Ch.Semantics
open RePPL.Ag.Continuous

/-! ### The template

The contract follows the body's interpretation, so it is stated below, after
`Interpretation.importanceStep` and its law. -/

/-- The importance template. The proposal is the parameter. A sampler of the
proposal and the model's density against the proposal's law are the
premises, and their exhibits fill the step's holes. The contract reads the
body as `reciprocalImportance`'s stage: the proposal's draws, carried with
the estimate, are properly weighted for the model's unnormalized measure. -/
template importance {X} {model : X} : WeightedSampler model where
  parameters (proposal : ⊢ Prob X)
  premises   (modelInterpretation : Interpreted model)
             (proposalInterpretation : Interpreted proposal)
             (sampler : ExactSampler proposal)
             (density : DensityEstimate model (law proposal))
  body       do
               let x ← sampler
               let w ← density x
               return (x, w)

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-! ### A scored program's density through its proposal -/

/-- The density through a middle kernel: the middle's density against the
reference times the kernel's density against the middle. -/
noncomputable def chainDensity {β : Type} (outer inner : α → β → ENNReal) :
    α → β → ENNReal :=
  fun parameter value => ENNReal.mul (inner parameter value) (outer parameter value)

/-- A scored program has a density against any reference its proposal has
one against: the proposal's density times the likelihood. -/
@[church]
noncomputable def conditionChainDerivative
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal : context ⊢ Prob ty}
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    (interpretation : Interpretation environment result (Code.condition proposal likelihood))
    (proposalInterpretation : Interpretation environment result proposal)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {reference : Kernel source result.space}
    (inner : Kernel.RadonNikodymDerivative
      (⟦chosen ⟨proposalInterpretation⟩⟧.precomp encode measurable) reference) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable) reference where
  density := chainDensity (conditionDensity likelihood encode (pure := pure)) inner.density
  density_measurable := (Kernel.RadonNikodymDerivative.trans
    (conditionProgramDerivative environment result likelihood likelihoodMeasurable
      interpretation (chosen ⟨proposalInterpretation⟩) encode measurable) inner).density_measurable
  reconstruct := (Kernel.RadonNikodymDerivative.trans
    (conditionProgramDerivative environment result likelihood likelihoodMeasurable
      interpretation (chosen ⟨proposalInterpretation⟩) encode measurable) inner).reconstruct

/-- The chain rule against another program's kernel: a scored program has a
density against any program its proposal has one against. -/
@[church]
noncomputable def conditionChainAgainst
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal referenceProgram : context ⊢ Prob ty}
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    (interpretation : Interpretation environment result (Code.condition proposal likelihood))
    (proposalInterpretation : Interpretation environment result proposal)
    (referenceInterpretation : Interpretation environment result referenceProgram)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (inner : Kernel.RadonNikodymDerivative
      (⟦chosen ⟨proposalInterpretation⟩⟧.precomp encode measurable)
      (⟦referenceInterpretation⟧.precomp encode measurable)) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (⟦referenceInterpretation⟧.precomp encode measurable) :=
  conditionChainDerivative environment result likelihood likelihoodMeasurable interpretation
    proposalInterpretation encode measurable inner

/-- The likelihood as a value beneath the inner density's binder. -/
def likelihoodBeneath {environment : FirstOrderContext context} {result : FirstOrder ty}
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure) :
    ChurchValue (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment))
      .nnreal :=
  (ChurchValue.mul ⟨.var .head, ⟨rfl, ValueMeasurable.var _ .head⟩⟩
    (ChurchValue.weaken ⟨likelihood, ⟨pure, likelihoodMeasurable⟩⟩ .nnreal))

/-- The chain density as Church code: run the inner density's code, then
multiply its value by the likelihood. -/
@[church, macro_inline]
def conditionChainRealizer {environment : FirstOrderContext context} {result : FirstOrder ty}
    {likelihood : (context, ty) ⊢ ℝ≥0} {pure : Pure likelihood}
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    {encode : α → Env base context} {inner : α → ty.denote base → ENNReal}
    (innerRealizer : Realizer (churchDensityCode environment result encode) inner) :
    Realizer (churchDensityCode environment result encode)
      (chainDensity (conditionDensity likelihood encode (pure := pure)) inner) where
  exhibit := .bind innerRealizer.exhibit
    (likelihoodBeneath likelihood likelihoodMeasurable).toCode
  realization := by
    obtain ⟨weight, ⟨innerInterpretation, law⟩, agreement⟩ := innerRealizer.realization
    let beneath := likelihoodBeneath (environment := environment) (result := result) likelihood
      likelihoodMeasurable
    refine ⟨fun pair => beneath.eval (weight pair, densityEncode encode pair),
      ⟨innerInterpretation.bind beneath.toCodeInterpretation, fun pair => ?_⟩, ?_⟩
    · exact dirac_bind_apply innerInterpretation beneath.toCodeInterpretation (law pair)
    · intro parameter value
      change ENNReal.finite ((ChurchValue.mul _ _).eval _) = _
      rw [ChurchValue.mul_eval_finite, ChurchValue.weaken_eval]
      change ENNReal.mul (ENNReal.finite (weight (parameter, value))) _ = _
      rw [agreement parameter value]
      rfl

/-- The chain density as a pure value: the inner density's delivered value
times the likelihood. A density answer carries a value, so a target read
against a reference other than its proposal, such as Lebesgue measure, needs
this realizer beside the code one. -/
@[church, macro_inline]
def conditionChainValueRealizer {environment : FirstOrderContext context}
    {result : FirstOrder ty} {likelihood : (context, ty) ⊢ ℝ≥0} {pure : Pure likelihood}
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    {encode : α → Env base context} {inner : α → ty.denote base → ENNReal}
    (innerRealizer : Realizer (churchDensityFamily environment result encode) inner) :
    Realizer (churchDensityFamily environment result encode)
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
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure) :
    Realizer (churchDensityCode environment result encode)
      (conditionDensity likelihood encode (pure := pure)) :=
  densityValueRealizer ⟨⟨likelihood, ⟨pure, likelihoodMeasurable⟩⟩, fun _ _ => rfl⟩

/-! ### Support from measures -/

/-- Absolute continuity between two measures with densities against one base
makes the base null where the proposal's density vanishes and the target's
does not. This is the support premise of Problib's `isDensity_densityRatio`,
read from the measures instead of their chosen densities. -/
theorem support_null {β : Type} {space : Space β} {target proposal base : Measure space}
    {targetDensity proposalDensity : β → ENNReal}
    (targetMeasurable : ENNRealMeasurable space targetDensity)
    (proposalMeasurable : ENNRealMeasurable space proposalDensity)
    (targetIsDensity : Measure.IsDensity target base targetDensity)
    (proposalIsDensity : Measure.IsDensity proposal base proposalDensity)
    (continuous : Measure.AbsolutelyContinuous target proposal) :
    base (fun value => proposalDensity value = ENNReal.zero ∧
      targetDensity value ≠ ENNReal.zero) = ENNReal.zero := by
  have vanishing : space.Measurable (fun value => proposalDensity value = ENNReal.zero) :=
    proposalMeasurable.eq_set (ENNRealMeasurable.constant space ENNReal.zero)
  have proposalNull : proposal (fun value => proposalDensity value = ENNReal.zero) =
      ENNReal.zero := by
    rw [proposalIsDensity.eq_withDensity, Measure.withDensity_apply _ _ vanishing]
    exact lintegral_eq_zero_of_ae_zero
      ((Measure.ae_restrict_mem base vanishing).mono fun _ member => member)
  have targetNull := continuous vanishing proposalNull
  rw [targetIsDensity.eq_withDensity, Measure.withDensity_apply _ _ vanishing] at targetNull
  have restricted := Measure.AE.of_restrict (ae_zero_of_lintegral_eq_zero targetMeasurable targetNull)
  exact Measure.NullSet.mono restricted fun {_} member implied => member.2 (implied member.1)

end RePPL.Ag.Templates

namespace RePPL.Ch

/-! ### Syntax -/

/-- The quotient `t / s` of the target's density value `t` beneath the
proposal's value `s`. Church has no nonnegative division, so the quotient
divides the real readings and clamps once; it reads `t / 0` as zero. -/
def Code.densityQuotientValue {context : Ctx} {ty : Ty} : (context, ty, ℝ≥0, ℝ≥0) ⊢ ℝ≥0 :=
  .toNNReal (.realDiv (.nnrealToReal (.var (.tail .head))) (.nnrealToReal (.var .head)))

/-- One program's density against another's law, from both density codes
against a shared reference: read both at the point and divide. -/
def Code.densityQuotient {context : Ctx} {ty : Ty}
    (targetDensity proposalDensity : (context, ty) ⊢ Prob ℝ≥0) : (context, ty) ⊢ Prob ℝ≥0 :=
  .bind targetDensity (.bind (proposalDensity.weaken .nnreal) (.ret Code.densityQuotientValue))

/-- The drawn point paired with the weight read beneath it. -/
def Code.importanceDraw {context : Ctx} {ty : Ty} :
    (context, ty, ℝ≥0) ⊢ Ty.product ty .nnreal :=
  .pair (.var (.tail .head)) (.var .head)

/-- One weighted draw: run the sampler, read the density code at its draw,
and return the draw with the value. The sampler and the density are the
holes. It is the importance template's body. -/
def Code.importanceStep {context : Ctx} {ty : Ty} (sampler : context ⊢ Prob ty)
    (density : (context, ty) ⊢ Prob ℝ≥0) : context ⊢ Prob (Ty.product ty .nnreal) :=
  RePPL.Ag.Templates.importance.body sampler density

theorem Code.densityQuotientValue_pure {context : Ctx} {ty : Ty} :
    Pure (Code.densityQuotientValue (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.densityQuotientValue, Phrase.admitted, Ty.total]

theorem Code.importanceDraw_pure {context : Ctx} {ty : Ty} (total : ty.total = true) :
    Pure (Code.importanceDraw (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Code.importanceDraw, Phrase.admitted, Ty.total]

namespace Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Inference (weightSpace)

/-- The quotient is measurable in the two density values. -/
theorem densityQuotientValue_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueMeasurable
      (FirstOrderContext.cons .nnreal (FirstOrderContext.cons .nnreal
        (FirstOrderContext.cons result environment)))
      .nnreal Code.densityQuotientValue Code.densityQuotientValue_pure := by
  intro set
  let inner := FirstOrderContext.cons .nnreal (FirstOrderContext.cons .nnreal
    (FirstOrderContext.cons result environment))
  exact ValueMeasurable.toNNReal (ValueMeasurable.realDiv
    (ValueMeasurable.nnrealToReal (ValueMeasurable.var inner (.tail .head)))
    (ValueMeasurable.nnrealToReal (ValueMeasurable.var inner .head)))

/-- The returned pair is measurable in the value and the draw. -/
theorem importanceDraw_measurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueMeasurable
      (FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment))
      (.product result .nnreal) Code.importanceDraw (Code.importanceDraw_pure result.total) := by
  intro set
  let inner := FirstOrderContext.cons .nnreal (FirstOrderContext.cons result environment)
  exact ValueMeasurable.pair (ValueMeasurable.var inner (.tail .head))
    (ValueMeasurable.var inner .head)

namespace Interpretation

variable {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
  (result : FirstOrder ty)

/-- Interpret the quotient from its two density codes. -/
noncomputable def densityQuotient {targetDensity proposalDensity : (context, ty) ⊢ Prob ℝ≥0}
    (targetInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal targetDensity)
    (proposalDensityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal proposalDensity) :
    Interpretation (FirstOrderContext.cons result environment) .nnreal
      (Code.densityQuotient targetDensity proposalDensity) :=
  targetInterpretation.bind
    ((proposalDensityInterpretation.rename _ (Renaming.weaken .nnreal)).bind
      (ret _ (densityQuotientValue_measurable environment result)))

/-- Interpret the step from its sampler and its density code. -/
noncomputable def importanceStep {sampler : context ⊢ Prob ty}
    {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Interpretation environment result sampler)
    (densityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal density) :
    Interpretation environment (.product result .nnreal) (Code.importanceStep sampler density) :=
  samplerInterpretation.bind
    (densityInterpretation.bind (ret _ (importanceDraw_measurable environment result)))

variable {environment result}

/-- Where both density codes are Diracs, the quotient's law is the Dirac at
the quotient of their values. -/
theorem densityQuotient_law {targetDensity proposalDensity : (context, ty) ⊢ Prob ℝ≥0}
    (targetInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal targetDensity)
    (proposalDensityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal proposalDensity)
    {input : Env base (ty :: context)} {targetValue proposalValue : NNReal}
    (targetLaw : ⟦targetInterpretation⟧ input = Measure.dirac weightSpace targetValue)
    (proposalLaw : ⟦proposalDensityInterpretation⟧ input = Measure.dirac weightSpace proposalValue) :
    ⟦densityQuotient environment result targetInterpretation proposalDensityInterpretation⟧ input =
      Measure.dirac weightSpace (importanceWeightValue targetValue proposalValue) := by
  refine (RePPL.Ag.Continuous.dirac_bind_apply targetInterpretation _
    (value := targetValue) targetLaw).trans ?_
  refine (RePPL.Ag.Continuous.dirac_bind_apply
    (proposalDensityInterpretation.rename _ (Renaming.weaken .nnreal)) _
    (value := proposalValue) ?_).trans rfl
  exact (Interpretation.rename_apply _ _ _ _).trans
    ((congrArg proposalDensityInterpretation.meaning.kernel
      (Renaming.eval_weaken base (context := ty :: context) (bound := .nnreal)
        targetValue input)).trans proposalLaw)

/-- The step's law is the sampler's law pushed onto pairs by the value the
density code reads at each draw. -/
theorem importanceStep_law {sampler : context ⊢ Prob ty} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerInterpretation : Interpretation environment result sampler)
    (densityInterpretation :
      Interpretation (FirstOrderContext.cons result environment) .nnreal density)
    {input : Env base context} {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, ⟦densityInterpretation⟧ (point, input) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap result.space weightSpace weight) :
    ⟦importanceStep environment result samplerInterpretation densityInterpretation⟧ input =
      (⟦samplerInterpretation⟧ input).map (fun point => (point, weight point))
        (Space.pair_measurable (MeasurableMap.identity result.space) weightMeasurable) := by
  refine (Meaning.bind_apply _ _ input).trans ?_
  refine (congrArg (Measure.bind (⟦samplerInterpretation⟧ input))
    (Kernel.ext fun point => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  exact (RePPL.Ag.Continuous.dirac_bind_apply densityInterpretation _
    (value := weight point) (densityLaw point)).trans rfl

end Interpretation

end Semantics

end RePPL.Ch

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Ch Ch.Semantics
open RePPL.Ag.Continuous

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-! ### Premise producers -/

/-- A density answer delivered as a value is one delivered as the code that
returns it. -/
@[macro_inline] def densityCodeOfValue {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {grade : Grade} {program : Code context grade ty} {reference : Kernel source result.space}
    (density : ChurchDensityAnswer source environment result encode measurable grade program
      reference) :
    ChurchDensityCodeAnswer source environment result encode measurable grade program reference where
  exhibit := density.exhibit.toCode
  ledger := density.ledger
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realizes⟩ := density.holds
    exact ⟨target, witness, denotes, satisfied,
      (densityValueRealizer (environment := environment) (point := result)
        ⟨density.exhibit, realizes⟩).realization⟩

/-- A probability program samples its own law. -/
@[macro_inline] def selfSampler {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Nonempty (Interpretation environment result proposal)) :
    ChurchSampleAnswer source environment result encode measurable proposal :=
  churchSampleAnswer source environment result encode measurable (chosen proposalInterpretation)
    ((Deliverable.self (chosen proposalInterpretation)).restrict encode measurable)

/-- `ratioDensity`: the model's density against the proposal's law, from the
two programs' densities against one reference `ν`. The exhibit reads both
density codes at the point and divides. `support` is the obligation: the
model is absolutely continuous with respect to the proposal. The contract is
Problib's `isDensity_densityRatio`. -/
@[macro_inline] def ratioDensity {grade : Grade} {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {reference : Kernel source result.space}
    (proposalInterpretation : Nonempty (Interpretation environment result proposal))
    (targetDensity : ChurchDensityCodeAnswer source environment result encode measurable grade
      model reference)
    (proposalDensity : ChurchDensityCodeAnswer source environment result encode measurable .prob
      proposal reference)
    (support : ∀ parameter, Measure.AbsolutelyContinuous
      (familyView source environment result encode measurable targetDensity.target parameter)
      (familyView source environment result encode measurable proposalDensity.target parameter)) :
    ChurchDensityCodeAnswer source environment result encode measurable grade model
      (⟦chosen proposalInterpretation⟧.precomp encode measurable) where
  exhibit := Code.densityQuotient targetDensity.exhibit proposalDensity.exhibit
  ledger := targetDensity.ledger.append proposalDensity.ledger
  holds := by
    obtain ⟨targetWeight, ⟨targetInterpretation, targetLaw⟩, targetAgreement⟩ :=
      targetDensity.realization
    obtain ⟨proposalWeight, ⟨proposalDensityInterpretation, proposalLaw⟩, proposalAgreement⟩ :=
      proposalDensity.realization
    obtain ⟨targetMeasurable, targetIsDensity⟩ := targetDensity.satisfaction
    obtain ⟨proposalMeasurable, proposalIsDensity⟩ := proposalDensity.satisfaction
    let quotient := fun pair => importanceWeightValue (targetWeight pair) (proposalWeight pair)
    refine ⟨targetDensity.target, fun parameter point => ENNReal.finite (quotient (parameter, point)),
      targetDensity.denotation, ⟨?_, fun parameter => ?_⟩, quotient,
      ⟨Interpretation.densityQuotient environment result targetInterpretation
        proposalDensityInterpretation, fun pair => Interpretation.densityQuotient_law
          targetInterpretation proposalDensityInterpretation (targetLaw pair) (proposalLaw pair)⟩,
      fun _ _ => rfl⟩
    · have targetReads : (fun pair : α × ty.denote base => targetDensity.witness pair.1 pair.2) =
          fun pair => ENNReal.finite (targetWeight pair) :=
        funext fun pair => (targetAgreement pair.1 pair.2).symm
      have proposalReads :
          (fun pair : α × ty.denote base => proposalDensity.witness pair.1 pair.2) =
            fun pair => ENNReal.finite (proposalWeight pair) :=
        funext fun pair => (proposalAgreement pair.1 pair.2).symm
      rw [targetReads] at targetMeasurable
      rw [proposalReads] at proposalMeasurable
      change ENNRealMeasurable _ (fun pair => ENNReal.finite (quotient pair))
      rw [show (fun pair => ENNReal.finite (quotient pair)) = fun pair =>
          ENNReal.finite (Problib.Measure.densityRatio (fun pair => ENNReal.finite (targetWeight pair))
            (fun pair => ENNReal.finite (proposalWeight pair)) pair) from
        funext fun pair => congrArg ENNReal.finite
          (importanceWeightValue_eq targetWeight proposalWeight pair)]
      exact densityRatio_measurable targetMeasurable proposalMeasurable
    · let targetAt := fun point => targetWeight (parameter, point)
      let proposalAt := fun point => proposalWeight (parameter, point)
      have targetReads : targetDensity.witness parameter = fun point =>
          ENNReal.finite (targetAt point) :=
        funext fun point => (targetAgreement parameter point).symm
      have proposalReads : proposalDensity.witness parameter = fun point =>
          ENNReal.finite (proposalAt point) :=
        funext fun point => (proposalAgreement parameter point).symm
      have targetSlice := Kernel.jointly_measurable_slice targetMeasurable parameter
      have proposalSlice := Kernel.jointly_measurable_slice proposalMeasurable parameter
      have targetAtDensity := targetIsDensity parameter
      have proposalAtDensity := proposalIsDensity parameter
      rw [targetReads] at targetSlice targetAtDensity
      rw [proposalReads] at proposalSlice proposalAtDensity
      have proposalSame :
          familyView source environment result encode measurable proposalDensity.target parameter =
            ⟦chosen proposalInterpretation⟧ (encode parameter) :=
        law_target_apply proposalDensity (chosen proposalInterpretation) parameter
      have ratio := isDensity_densityRatio targetSlice proposalSlice targetAtDensity
        proposalAtDensity
        (by
          rw [proposalSame, ((chosen proposalInterpretation).probability _).univ_eq_one]
          exact fun top => nomatch top)
        (fun _ top => nomatch top)
        (support_null targetSlice proposalSlice targetAtDensity proposalAtDensity
          (support parameter))
      rw [proposalSame] at ratio
      change Measure.IsDensity _ (⟦chosen proposalInterpretation⟧ (encode parameter))
        (fun point => ENNReal.finite (importanceWeightValue (targetAt point) (proposalAt point)))
      rw [show (fun point => ENNReal.finite (importanceWeightValue (targetAt point)
          (proposalAt point))) = fun point => ENNReal.finite (Problib.Measure.densityRatio
            (fun point => ENNReal.finite (targetAt point))
            (fun point => ENNReal.finite (proposalAt point)) point) from
        funext fun point => congrArg ENNReal.finite
          (importanceWeightValue_eq targetAt proposalAt point)]
      exact ratio

/-! ### Importance through a stage -/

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
  have vanishing := ENNRealMeasurable.eq_set supportMeasurable
    (ENNRealMeasurable.constant space ENNReal.zero)
  have region : space.Measurable (fun point => support point ≠ ENNReal.zero) :=
    space.complement vanishing
  have nullProposal : proposal (fun point => support point = ENNReal.zero) = ENNReal.zero := by
    rw [proposalDensity, Measure.withDensity_apply_eq_zero_iff supportMeasurable vanishing]
    have empty : Set.inter (fun point => support point = ENNReal.zero)
        (fun point => support point ≠ ENNReal.zero) = Set.empty :=
      Set.ext fun _ => ⟨fun both => both.2 both.1, fun none => nomatch none⟩
    rw [empty]
    exact reference.empty_apply
  have outside : Set.complement (fun point => support point ≠ ENNReal.zero) =
      fun point => support point = ENNReal.zero :=
    Set.ext fun _ => ⟨fun outside => Classical.byContradiction outside,
      fun vanishes nonzero => nonzero vanishes⟩
  rw [← lintegral_withDensity _ densityMeasurable measurable,
    Measure.withDensity_restrict _ _ region, ← targetDensity,
    Measure.restrict_eq_self_of_complement_null]
  show target _ = ENNReal.zero
  rw [outside]
  exact continuous vanishing nullProposal

/-- A reciprocal sampler for a proposal and a density estimate for a model,
against one reference, give the facts of the stage that draws `(x, v)`, reads
the estimate at `x`, and returns `(x, v · e)`. The stage equation is
`lintegral_support_density`, whose obligation is the support condition: the
model is absolutely continuous with respect to the proposal. -/
@[trust_claim] theorem reciprocalImportance_facts {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (modelInterpreted : Nonempty (Interpretation environment result model))
    (proposalInterpreted : Nonempty (Interpretation environment result proposal))
    (reciprocal : ChurchReciprocalAnswer source environment result .prob proposal reference
      encoding)
    (estimate : ChurchDensityEstimateAnswer source environment result grade model reference
      encoding)
    (support : ∀ (modelMeaning : Interpretation environment result model)
      (proposalMeaning : Interpretation environment result proposal) parameter,
      Measure.AbsolutelyContinuous (⟦modelMeaning⟧ (encoding.encode parameter))
        (⟦proposalMeaning⟧ (encoding.encode parameter))) :
    StageFacts environment result result encoding.encode model reciprocal.exhibit
      estimate.exhibit (.var .head) := by
  obtain ⟨proposalDensity, ⟨proposalMeasurable, proposalIsDensity⟩, properlyWeighted⟩ :=
    sat_reciprocallyWeighted.mp ((Request.pullback_sat _ _ _ _).mp reciprocal.satisfaction)
  obtain ⟨density, ⟨densityMeasurable, isDensity⟩, unbiased⟩ :=
    sat_unbiasedDensity.mp ((Request.pullback_sat _ _ _ _).mp estimate.satisfaction)
  obtain ⟨drawMeaning, drawKernel⟩ := reciprocal.realization
  obtain ⟨numeratorMeaning, numeratorKernel⟩ := estimate.realization
  let modelMeaning := chosen modelInterpreted
  let proposalMeaning := chosen proposalInterpreted
  refine ⟨modelMeaning, drawMeaning, numeratorMeaning, result.total,
    ValueMeasurable.var (FirstOrderContext.cons result environment) .head, density,
    fun parameter => ?_, fun parameter function measurable => ?_⟩
  · have estimated := unbiased.section parameter
    rw [← numeratorKernel] at estimated
    exact estimated
  · have properlyWeightedAt := (properlyWeighted parameter).2
    rw [← drawKernel, Kernel.precomp_apply] at properlyWeightedAt
    have modelAt : ⟦modelMeaning⟧ (encoding.encode parameter) = familyView source environment result encoding.encode encoding.measurable estimate.target parameter := by
      exact (law_target_apply estimate modelMeaning parameter).symm
    have proposalAt :
        ⟦proposalMeaning⟧ (encoding.encode parameter) = familyView source environment result encoding.encode encoding.measurable reciprocal.target parameter := by
      exact (law_target_apply reciprocal proposalMeaning parameter).symm
    have continuous : Measure.AbsolutelyContinuous (⟦modelMeaning⟧ (encoding.encode parameter))
        (⟦proposalMeaning⟧ (encoding.encode parameter)) :=
      support modelMeaning proposalMeaning parameter
    rw [modelAt, proposalAt] at continuous
    rw [properlyWeightedAt.change, modelAt]
    exact lintegral_support_density (Kernel.jointly_measurable_slice densityMeasurable parameter)
      (Kernel.jointly_measurable_slice proposalMeasurable parameter) (isDensity parameter)
      (proposalIsDensity parameter) continuous measurable

/-- Importance from a reciprocal sampler for the proposal and a density
estimate for the model, against one reference: draw `(x, v)`, read the
estimate `e` at `x`, and return `(x, v · e)`. Its obligation is that the
model is absolutely continuous with respect to the proposal. It is not
registered, because no properly weighted goal fixes the reference. -/
@[macro_inline, trust_claim] def reciprocalImportance {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (modelInterpreted : Nonempty (Interpretation environment result model))
    (proposalInterpreted : Nonempty (Interpretation environment result proposal))
    (reciprocal : ChurchReciprocalAnswer source environment result .prob proposal reference
      encoding)
    (estimate : ChurchDensityEstimateAnswer source environment result grade model reference
      encoding)
    (support : ∀ (modelMeaning : Interpretation environment result model)
      (proposalMeaning : Interpretation environment result proposal) parameter,
      Measure.AbsolutelyContinuous (⟦modelMeaning⟧ (encoding.encode parameter))
        (⟦proposalMeaning⟧ (encoding.encode parameter))) :
    Encoded.ChurchWeightedSamplerAnswer source environment result model encoding :=
  stageSampler (stageCode reciprocal.exhibit estimate.exhibit (.var .head))
    (Phrase.Refines.refl _) (reciprocalImportance_facts modelInterpreted proposalInterpreted reciprocal estimate support)
    (ledger := reciprocal.ledger.append estimate.ledger)

/-- A density estimate against a proposal's law gives the support condition: a
measure with a density is absolutely continuous with respect to its
reference. -/
@[trust_claim] theorem density_support {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encoding : Encoding source environment} {grade : Grade} {model : Code context grade ty}
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : Nonempty (Interpretation environment result proposal))
    (density : ChurchDensityEstimateAnswer source environment result grade model
      (encoding.read ⟦chosen proposalMeaning⟧) encoding)
    (modelReading : Interpretation environment result model)
    (proposalReading : Interpretation environment result proposal) (parameter : α) :
    Measure.AbsolutelyContinuous (⟦modelReading⟧ (encoding.encode parameter))
      (⟦proposalReading⟧ (encoding.encode parameter)) := by
  obtain ⟨weight, ⟨_, isDensity⟩, _⟩ := sat_unbiasedDensity.mp ((Request.pullback_sat _ _ _ _).mp density.satisfaction)
  have modelAt : ⟦modelReading⟧ (encoding.encode parameter) =
      familyView source environment result encoding.encode encoding.measurable density.target parameter :=
    (law_target_apply density modelReading parameter).symm
  have proposalAt : ⟦proposalReading⟧ (encoding.encode parameter) =
      (encoding.read ⟦chosen proposalMeaning⟧) parameter :=
    congrArg (fun kernel : Kernel environment.space result.space =>
      kernel (encoding.encode parameter))
      (Interpretation.unique proposalReading (chosen proposalMeaning))
  rw [modelAt, proposalAt, isDensity parameter]
  apply Measure.absolutelyContinuous_withDensity

/-! ### The template -/

/-- The importance contract: the body is `reciprocalImportance`'s stage at
the sampler's unit-weight draws, whose support condition the density estimate
against the proposal's law gives. -/
contract importance by
  exact (stageSampler (importance.body sampler.exhibit density.exhibit)
    (importance_refines _ _)
    (reciprocalImportance_facts modelInterpretation proposalInterpretation
      (unitReciprocal sampler proposalInterpretation) density
      (density_support proposalInterpretation density))).holds

/-- A properly weighted answer for a scored source, with positive finite mass,
is a sampler properly weighted up to a constant for its normalization: the
answer `importancePlan` gives, here from two densities instead of one
derivative. -/
@[macro_inline] def importanceWeighted {scored : context ⊢ Measure ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    (properlyWeighted : ChurchWeightedSamplerAnswer source environment result encode measurable scored)
    (normalized : Nonempty (Interpretation environment result (.normalize scored)))
    (mass : MassEvidence
      (familyView source environment result encode measurable properlyWeighted.target)) :
    ChurchWeightedUpToConstantAnswer source environment result encode measurable scored :=
  { Answer.ofView (familyView source environment result encode measurable)
    (lawFamilyDenotation source environment result encode measurable (chosen normalized))
    (Answer.ofGuarantee
    (anchor := sampleRequest (churchFamily source environment result .prob encode measurable))
    (interface := churchFamily source environment (.product result .nnreal) .prob encode
      measurable)
    (g := weightedUpToConstant)
    (S := identitySubject _) rfl
    (exact := ⟦chosen normalized⟧.precomp encode measurable)
    (candidate := properlyWeighted.witness)
    ⟨rfl, fun parameter => (chosen normalized).probability (encode parameter)⟩
    (weightedUpToConstant_of_properlyWeighted
      (familyView source environment result encode measurable properlyWeighted.target)
      (⟦chosen normalized⟧.precomp encode measurable) properlyWeighted.witness
      ((Request.pullback_sat _ _ _ _).mp properlyWeighted.satisfaction) mass (fun parameter => by
        obtain ⟨scoredMeaning, scoredDerivation, _, _⟩ := (chosen normalized).derivation
        let scoredInterpretation : Interpretation environment result scored :=
          ⟨scoredMeaning, scoredDerivation⟩
        obtain ⟨ready, equal⟩ :=
          Interpretation.normalize_inversion (chosen normalized) scoredInterpretation
        have scoredAt : ⟦scoredInterpretation⟧ (encode parameter) =
            familyView source environment result encode measurable properlyWeighted.target
              parameter :=
          (law_target_apply properlyWeighted scoredInterpretation parameter).symm
        have defined : Measure.IsNormalizable (⟦scoredInterpretation⟧ (encode parameter)) := by
          rw [scoredAt]
          exact mass.normalizable parameter
        calc
          (⟦chosen normalized⟧.precomp encode measurable) parameter =
              ⟦chosen normalized⟧ (encode parameter) :=
            Kernel.precomp_apply _ _ _ _
          _ = ⟦scoredInterpretation.normalize ready⟧ (encode parameter) :=
            congrArg (fun kernel : Kernel environment.space result.space =>
              kernel (encode parameter)) equal
          _ = Measure.normalize (⟦scoredInterpretation⟧ (encode parameter)) defined :=
            Meaning.normalize_apply scoredInterpretation.meaning ready (encode parameter)
          _ = Measure.normalize
              (familyView source environment result encode measurable properlyWeighted.target
                parameter) (mass.normalizable parameter) :=
            Measure.normalize_congr scoredAt defined (mass.normalizable parameter)))
    ⟨properlyWeighted.exhibit, properlyWeighted.realization⟩) with ledger := properlyWeighted.ledger }

/-! ### Obligations -/

/-- The support obligation when the proposal is the program the model scores:
a scored measure is absolutely continuous with respect to the measure it
scores. -/
theorem condition_support {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {proposal : context ⊢ Prob ty} {likelihood : (context, ty) ⊢ ℝ≥0} {pure : Pure likelihood}
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    {modelRequest proposalRequest : Request (Kernel source result.space)}
    (model : Answer (churchLawSubject context .sfin ty)
      (modelRequest.pullback (familyView source environment result encode measurable))
      (Code.condition proposal likelihood))
    (sampler : Answer (churchLawSubject context .prob ty)
      (proposalRequest.pullback (familyView source environment result encode measurable)) proposal)
    (modelMeaning : Nonempty (Interpretation environment result (Code.condition proposal likelihood)))
    (proposalMeaning : Nonempty (Interpretation environment result proposal))
    (parameter : α) :
    Measure.AbsolutelyContinuous
      (familyView source environment result encode measurable model.target parameter)
      (familyView source environment result encode measurable sampler.target parameter) := by
  obtain ⟨modelInterpretation⟩ := modelMeaning
  obtain ⟨proposalInterpretation⟩ := proposalMeaning
  rw [law_target_apply model modelInterpretation,
    law_target_apply sampler proposalInterpretation, ← Kernel.precomp_apply _ encode measurable,
    ← Kernel.precomp_apply _ encode measurable]
  exact (conditionProgramDerivative environment result likelihood likelihoodMeasurable
    modelInterpretation proposalInterpretation encode measurable).absolutelyContinuous parameter

end RePPL.Ag.Templates
