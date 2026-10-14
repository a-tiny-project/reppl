import RePPL.Ag.Continuous.Registry
import RePPL.Ch.Semantics.Conditioning
import Problib.Measure.Kernel.RadonNikodym.Basic
import Problib.Measure.Kernel.Precomp
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! A scored proposal has its Church likelihood as its exact density.

The source syntax is the bind-score-return expansion of `Code.condition`.
The law accepts any interpretations of that source and of its proposal, so a
request can use the interpretations already present at its site.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Real
open Ch Ch.Semantics

/-- Read a Church likelihood at the returned value and encoded parameter. -/
@[trust_claim] noncomputable def conditionDensity {context : Ctx} {ty : Ty} {α : Type}
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (encode : α → Env base context) : α → ty.denote base → ENNReal :=
  fun parameter value =>
    ENNReal.finite (likelihood.eval base pure (value, encode parameter))

/-- The bind-score-return expansion is `Code.condition`. -/
@[trust_claim] theorem condition_expansion {context : Ctx} {ty : Ty}
    (proposal : context ⊢ Prob ty)
    (likelihood : (context, ty) ⊢ ℝ≥0) :
    Code.condition proposal likelihood =
      .bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head)))) :=
  rfl

/-- Two observations of one proposal draw, with no intervening draw. -/
def consecutiveCondition {context : Ctx} {ty : Ty}
    (proposal : context ⊢ Prob ty)
    (first second : (context, ty) ⊢ ℝ≥0) : context ⊢ Measure ty :=
  .bind proposal (.bind (.score first)
    (.bind (.score (second.weaken .unit))
      (.ret (.var (.tail (.tail .head))))))

/-- Interpret the adjacent scores through their one proposal draw. -/
noncomputable def consecutiveInterpretation {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Interpretation environment result proposal)
    (first second : (context, ty) ⊢ ℝ≥0)
    {firstPure : Pure first} {secondPure : Pure second}
    (firstMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal first firstPure)
    (secondMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal second secondPure) :
    Interpretation environment result (consecutiveCondition proposal first second) :=
  proposalInterpretation.bind
    ((Interpretation.score first firstMeasurable).bind
      ((Interpretation.score (second.weaken .unit)
        (ValueMeasurable.rename secondMeasurable
          (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment))
          (Renaming.weaken .unit))).bind
        (Interpretation.ret (.var (.tail (.tail .head)))
          (ValueMeasurable.var
            (FirstOrderContext.cons .unit
              (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment)))
            (.tail (.tail .head))))))

/-- Interpret the merged score as one conditioning likelihood. -/
noncomputable def mergedConditionInterpretation {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Interpretation environment result proposal)
    (first second : (context, ty) ⊢ ℝ≥0)
    {firstPure : Pure first} {secondPure : Pure second}
    (firstMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal first firstPure)
    (secondMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal second secondPure) :
    Interpretation environment result
      (Code.condition proposal (.nnrealMul first second)) :=
  proposalInterpretation.condition (.nnrealMul first second)
    (ValueMeasurable.nnrealMul firstMeasurable secondMeasurable)

/-- Scoring a proposal gives the exact Radon-Nikodym derivative against it. -/
@[church, trust_claim]
noncomputable def conditionDerivative {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {grade : Grade} {proposal : Code context grade ty}
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    (interpretation : Interpretation environment result
      (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))))
    (referenceInterpretation : Interpretation environment result proposal)
    {α : Type} {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative
      (⟦interpretation⟧.precomp encode measurable)
      (⟦referenceInterpretation⟧.precomp encode measurable) where
  density := conditionDensity likelihood encode (pure := pure)
  density_measurable := by
    have read : MeasurableMap (Space.product source result.space)
        (FirstOrderContext.cons result environment).space
        (fun pair => (pair.2, encode pair.1)) :=
      Space.pair_measurable (Space.second_measurable source result.space)
        (MeasurableMap.comp measurable (Space.first_measurable source result.space))
    exact (ValueMeasurable.weight likelihoodMeasurable).comp read
  reconstruct := by
    intro parameter
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    have same := Interpretation.unique interpretation
      (referenceInterpretation.bind
        ((Interpretation.score likelihood likelihoodMeasurable).bind
          (Interpretation.ret (.var (.tail .head))
            (ValueMeasurable.var (FirstOrderContext.cons .unit
              (FirstOrderContext.cons result environment)) (.tail .head)))))
    rw [congrArg (fun kernel => kernel (encode parameter)) same]
    exact Interpretation.bind_score_ret_apply referenceInterpretation likelihood
      likelihoodMeasurable (encode parameter)

/-- The surface conditioning constructor has the same density certificate. -/
@[church]
noncomputable def conditionProgramDerivative {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal : context ⊢ Prob ty}
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    (interpretation : Interpretation environment result (Code.condition proposal likelihood))
    (referenceInterpretation : Interpretation environment result proposal)
    {α : Type} {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative
      (⟦interpretation⟧.precomp encode measurable)
      (⟦referenceInterpretation⟧.precomp encode measurable) :=
  conditionDerivative environment result likelihood likelihoodMeasurable
    interpretation referenceInterpretation encode measurable

/-- The likelihood itself delivers the derivative as a pure Church value. -/
@[church, trust_claim]
noncomputable def conditionRealizer {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {α : Type} (encode : α → Env base context)
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (likelihoodMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure) :
    Realizer (churchDensityFamily environment result encode)
      (conditionDensity likelihood encode (pure := pure)) where
  exhibit := ⟨likelihood, ⟨pure, likelihoodMeasurable⟩⟩
  realization := fun _ _ => rfl

/-- Adjacent scores on one draw merge before the density certificate is read. -/
@[church]
theorem consecutive_condition_rewrite {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Interpretation environment result proposal)
    (first second : (context, ty) ⊢ ℝ≥0)
    {firstPure : Pure first} {secondPure : Pure second}
    (firstMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal first firstPure)
    (secondMeasurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal second secondPure) :
    ⟦consecutiveInterpretation environment result proposalInterpretation first second
      firstMeasurable secondMeasurable⟧ =
    ⟦mergedConditionInterpretation environment result proposalInterpretation first second
      firstMeasurable secondMeasurable⟧ := by
  apply Kernel.ext
  intro input
  change (proposalInterpretation.meaning.bind
    ((Interpretation.score first firstMeasurable).meaning.bind
      ((Interpretation.score (second.weaken .unit)
        (ValueMeasurable.rename secondMeasurable
          (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment))
          (Renaming.weaken .unit))).meaning.bind
        (Interpretation.ret (.var (.tail (.tail .head)))
          (ValueMeasurable.var
            (FirstOrderContext.cons .unit
              (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment)))
            (.tail (.tail .head)))).meaning))).kernel input = _
  rw [Meaning.bind_apply]
  change _ = (proposalInterpretation.meaning.bind
    ((Interpretation.score (.nnrealMul first second)
      (ValueMeasurable.nnrealMul firstMeasurable secondMeasurable)).meaning.bind
        (Interpretation.ret (.var (.tail .head))
          (ValueMeasurable.var
            (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment))
            (.tail .head))).meaning)).kernel input
  rw [Meaning.bind_apply]
  apply congrArg (Measure.bind (proposalInterpretation.meaning.kernel input))
  apply Kernel.ext
  intro point
  rw [Kernel.precomp_apply, Kernel.precomp_apply]
  change ((Meaning.score first firstMeasurable).bind
      ((Meaning.score (second.weaken .unit)
        (ValueMeasurable.rename secondMeasurable
          (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment))
          (Renaming.weaken .unit))).bind
        (Meaning.ret (.var (.tail (.tail .head)))
          (ValueMeasurable.var
            (FirstOrderContext.cons .unit
              (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment)))
            (.tail (.tail .head)))))).kernel (point, input) = _
  rw [Interpretation.score_score_apply]
  change _ = ((Meaning.score (.nnrealMul first second)
      (ValueMeasurable.nnrealMul firstMeasurable secondMeasurable)).bind
        (Meaning.ret (.var (.tail .head))
          (ValueMeasurable.var
            (FirstOrderContext.cons .unit (FirstOrderContext.cons result environment))
            (.tail .head)))).kernel (point, input)
  rw [Meaning.bind_apply, Meaning.score_apply, Measure.smul_bind,
    Measure.dirac_bind, Kernel.precomp_apply]
  have shiftedPure : Pure (second.weaken .unit) :=
    (second.admitted_rename (Renaming.weaken .unit)).trans secondPure
  change Measure.smul
      (ENNReal.mul (ENNReal.finite (first.eval base firstPure (point, input)))
        (ENNReal.finite ((second.weaken .unit).eval base shiftedPure ((), (point, input)))))
      (Measure.dirac result.space point) =
    Measure.smul
      (ENNReal.finite ((Val.nnrealMul first second).eval base _ (point, input)))
      (Measure.dirac result.space point)
  apply congrArg (fun factor => Measure.smul factor (Measure.dirac result.space point))
  have shiftedRead :
      (second.weaken .unit).eval base shiftedPure ((), (point, input)) =
        second.eval base secondPure (point, input) := by
    have renamed := congrFun
      (Phrase.eval_rename base second (Renaming.weaken .unit) shiftedPure)
      ((), (point, input))
    have identityEnv :
        Env.tabulate base
          (fun {resultType : Ty} (boundVar : Var (ty :: context) resultType) =>
            boundVar.get base (point, input)) =
          (point, input) := by
      apply Env.ext base
      intro resultType boundVar
      simp
    change (second.weaken .unit).eval base shiftedPure ((), (point, input)) =
      second.eval base _ (Env.tabulate base
        (fun {resultType : Ty} (boundVar : Var (ty :: context) resultType) =>
          boundVar.get base (point, input))) at renamed
    rw [identityEnv] at renamed
    exact renamed
  rw [shiftedRead, ENNReal.finite_mul_finite]
  rfl

end RePPL.Ag.Continuous
