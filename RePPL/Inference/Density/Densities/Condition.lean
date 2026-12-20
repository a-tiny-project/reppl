module
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Core.Request
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Inference.Density.Registry
public import RePPL.Ch.Meaning.Reading.DerivedRead
public import RePPL.Ch.Meaning.Measurable.Substitution
public import Probability.Measure.Kernel.RadonNikodym.Basic
public import Probability.Measure.Kernel.Precomp
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! A scored proposal has its Church likelihood as its exact density.

The source syntax is the bind-score-return expansion of `Code.condition`.
The law accepts any interpretations of that source and of its proposal, so a
request can use the interpretations already present at its site.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Condition

open Probability.Measure Probability.Real
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- Read a Church likelihood at the returned value and encoded parameter. -/
@[trust_claim] noncomputable def conditionDensity {context : Ctx} {ty : Ty} {α : Type}
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood} (encode : α → Env base context) :
    α → ty.denote base → ENNReal :=
  fun parameter value => ENNReal.finite (likelihood.eval base pure (value, encode parameter))

/-- The bind-score-return expansion is `Code.condition`. -/
@[trust_claim] theorem condition_expansion {context : Ctx} {ty : Ty} (proposal : context ⊢ Prob ty)
    (likelihood : (context, ty) ⊢ ℝ≥0) :
    Code.condition proposal likelihood =
      .bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head)))) :=
  rfl

/-- Two observations of one proposal draw, with no intervening draw. -/
def consecutiveCondition {context : Ctx} {ty : Ty} (proposal : context ⊢ Prob ty)
    (first second : (context, ty) ⊢ ℝ≥0) : context ⊢ Measure ty :=
  ch% do
    let draw ← proposal
    score first
    score (second.weaken .unit)
    pure draw

/-- Interpret the adjacent scores through their one proposal draw. -/
theorem consecutiveInterpretation {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : FirstOrderInterpretation environment result proposal)
    (first second : (context, ty) ⊢ ℝ≥0) {firstPure : Pure first} {secondPure : Pure second}
    (_firstMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .nonneg)
      first firstPure)
    (secondMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .nonneg)
      second secondPure) :
    FirstOrderInterpretation environment result (consecutiveCondition proposal first second) :=
  proposalInterpretation.bind ((FirstOrderInterpretation.score (weight := first) firstPure).bind
    ((FirstOrderInterpretation.score (weight := (second.weaken .unit))
        (show ValueEvidence _ _ (second.weaken .unit)
          from ⟨_,
            (ValueMeasurable.rename secondMeasurable
              (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment))
              (Renaming.weaken .unit))⟩).pure).bind
      (FirstOrderInterpretation.ret (value := (.var (.tail (.tail .head)))) result.total)))

/-- Interpret the merged score as one conditioning likelihood. -/
theorem mergedConditionInterpretation {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : FirstOrderInterpretation environment result proposal)
    (first second : (context, ty) ⊢ ℝ≥0) {firstPure : Pure first} {secondPure : Pure second}
    (_firstMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .nonneg)
      first firstPure)
    (_secondMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .nonneg)
      second secondPure) :
    FirstOrderInterpretation environment result
      (Code.condition proposal (.mul (d := .nonneg) (e := .nonneg) rfl first second)) :=
  proposalInterpretation.bind
    ((FirstOrderInterpretation.score (weight := .mul (d := .nonneg) (e := .nonneg) rfl first second)
        (both firstPure secondPure)).bind
      (FirstOrderInterpretation.ret result.total))

/-- Scoring a proposal gives the exact Radon-Nikodym derivative against it. -/
@[church, trust_claim]
noncomputable def conditionDerivative {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) {grade : Grade}
    {proposal : Code context grade ty} (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) likelihood pure)
    (interpretation : FirstOrderInterpretation environment result
      (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))))
    (referenceInterpretation : FirstOrderInterpretation environment result proposal) {α : Type}
    {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative ((interpretation).kernel.precomp encode measurable)
      ((referenceInterpretation).kernel.precomp encode measurable) where
  density := conditionDensity likelihood encode (pure := pure)
  density_measurable := by
    have read : MeasurableMap (Space.product source result.space)
        (FirstOrderContext.cons result environment).space (fun pair => (pair.2, encode pair.1)) :=
      Space.pair_measurable (Space.second_measurable source result.space)
        (MeasurableMap.comp measurable (Space.first_measurable source result.space))
    exact (ValueMeasurable.weight likelihoodMeasurable).comp read
  reconstruct := by
    intro parameter
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    exact FirstOrderInterpretation.kernel_bind_score_ret_apply interpretation
      referenceInterpretation
      ((FirstOrderInterpretation.score (weight := likelihood) pure).bind
        (FirstOrderInterpretation.ret (value := .var (.tail .head)) result.total))
      pure (encode parameter)

/-- The surface conditioning constructor has the same density certificate. -/
@[church]
noncomputable def conditionProgramDerivative {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal : context ⊢ Prob ty} (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) likelihood pure)
    (interpretation : FirstOrderInterpretation environment result
      (Code.condition proposal likelihood))
    (referenceInterpretation : FirstOrderInterpretation environment result proposal) {α : Type}
    {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative ((interpretation).kernel.precomp encode measurable)
      ((referenceInterpretation).kernel.precomp encode measurable) :=
  conditionDerivative environment result likelihood likelihoodMeasurable interpretation
    referenceInterpretation encode measurable

/-- The likelihood itself delivers the derivative as a pure Church value. -/
@[church, trust_claim]
noncomputable def conditionRealizer {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) {α : Type}
    (encode : α → Env base context) (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable : ValueMeasurable (FirstOrderContext.cons result environment)
      (.real .nonneg) likelihood pure) :
    Core.Request.Realizer (Exact.Plan.churchDensityFamily environment result encode)
      (conditionDensity likelihood encode (pure := pure)) where
  exhibit := ⟨likelihood, ⟨pure, likelihoodMeasurable⟩⟩
  realization := fun _ _ => rfl

/-- Adjacent scores on one draw merge before the density certificate is read. -/
@[church]
theorem consecutive_condition_rewrite {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : FirstOrderInterpretation environment result proposal)
    (first second : (context, ty) ⊢ ℝ≥0) {firstPure : Pure first} {secondPure : Pure second}
    (firstMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .nonneg)
      first firstPure)
    (secondMeasurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .nonneg)
      second secondPure) :
    (consecutiveInterpretation environment result proposalInterpretation first second
        firstMeasurable secondMeasurable).kernel =
      (mergedConditionInterpretation environment result proposalInterpretation first second
        firstMeasurable secondMeasurable).kernel := by
  have shiftedPure : Pure (second.weaken .unit) :=
    (second.admitted_rename (Renaming.weaken .unit)).trans secondPure
  apply Kernel.ext
  intro input
  erw [FirstOrderInterpretation.kernel_bind_apply result
    (consecutiveInterpretation environment result proposalInterpretation first second
      firstMeasurable secondMeasurable)
    ((FirstOrderInterpretation.score (weight := first) firstPure).bind
      ((FirstOrderInterpretation.score (weight := second.weaken .unit) shiftedPure).bind
        (FirstOrderInterpretation.ret (value := .var (.tail (.tail .head))) result.total)))
    input,
    FirstOrderInterpretation.kernel_bind_apply result
      (mergedConditionInterpretation environment result proposalInterpretation first second
        firstMeasurable secondMeasurable)
      ((FirstOrderInterpretation.score (weight := .mul (d := .nonneg) (e := .nonneg) rfl first second)
          (both firstPure secondPure)).bind
        (FirstOrderInterpretation.ret (value := .var (.tail .head)) result.total))
      input]
  apply congrArg (Measure.bind (proposalInterpretation.kernel input))
  apply Kernel.ext
  intro point
  rw [Kernel.precomp_apply, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_bind_apply (e := FirstOrderContext.cons result environment)
      .unit _
      ((FirstOrderInterpretation.score (weight := second.weaken .unit) shiftedPure).bind
        (FirstOrderInterpretation.ret (value := .var (.tail (.tail .head))) result.total))
      (point, input),
    FirstOrderInterpretation.kernel_score_apply _ firstPure, Measure.smul_bind, Measure.dirac_bind,
    Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_bind_apply
      (e := FirstOrderContext.cons .unit (FirstOrderContext.cons result environment)) .unit _
      (FirstOrderInterpretation.ret (value := .var (.tail (.tail .head))) result.total)
      ((), point, input),
    FirstOrderInterpretation.kernel_score_apply _
      ((second.admitted_rename (Renaming.weaken .unit)).trans secondPure),
    Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_eval
      (e := FirstOrderContext.cons .unit
        (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment)))
      (o := result) (value := .var (.tail (.tail .head))) result.total,
    FirstOrderInterpretation.kernel_bind_apply (e := FirstOrderContext.cons result environment)
      .unit _ (FirstOrderInterpretation.ret (value := .var (.tail .head)) result.total)
      (point, input),
    FirstOrderInterpretation.kernel_score_apply
      (weight := .mul (d := .nonneg) (e := .nonneg) rfl first second) _ (both firstPure secondPure),
    Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_eval
      (e := FirstOrderContext.cons .unit (FirstOrderContext.cons result environment)) (o := result)
      (value := .var (.tail .head)) result.total,
    Measure.smul_smul]
  simp only [phrase_eval, Var.get]
  change Measure.smul
      (ENNReal.mul (ENNReal.finite (first.eval base firstPure (point, input)))
        (ENNReal.finite ((second.weaken .unit).eval base shiftedPure ((), (point, input)))))
      (Measure.dirac result.space point) =
    Measure.smul _ (Measure.dirac result.space point)
  apply congrArg (fun factor => Measure.smul factor (Measure.dirac result.space point))
  have shiftedRead : (second.weaken .unit).eval base shiftedPure ((), (point, input)) =
      second.eval base secondPure (point, input) := by
    have renamed := congrFun (Phrase.eval_rename base second (Renaming.weaken .unit) shiftedPure)
      ((), (point, input))
    have identityEnv : Env.tabulate base
          (fun {resultType : Ty} (boundVar : Var (ty :: context) resultType) =>
            boundVar.get base (point, input)) = (point, input) := by
      apply Env.ext base
      intro resultType boundVar
      simp
    change (second.weaken .unit).eval base shiftedPure ((), (point, input)) =
      second.eval base _ (Env.tabulate base
        (fun {resultType : Ty} (boundVar : Var (ty :: context) resultType) =>
          boundVar.get base (point, input))) at renamed
    rw [identityEnv] at renamed
    exact renamed
  rw [shiftedRead]
  exact (ENNReal.finite_mul_finite _ _).trans
    (congrArg ENNReal.finite (nonnegative_mul_eval _ _).symm)

end RePPL.Inference.Density.Densities.Condition
