import RePPL.Ch.Semantics.Interpretation
import RePPL.Ch.TypeNotation
import Problib.Measure.Integral.Density.Finite
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics.Interpretation

open Problib.Measure Problib.Measure.Real Problib.Real

/-- A source return continuation denotes measurable pushforward with captured inputs. -/
@[trust_claim] theorem bind_ret_apply {context : Ctx} {first ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {source : Code context grade first}
    (interpretation : Interpretation environment firstType source)
    (value : (context, first) ⊢ ty) {pure : Pure value}
    (measurable :
      ValueMeasurable (FirstOrderContext.cons firstType environment) result value pure)
    (input : Env base context) :
    (interpretation.bind (ret value measurable)).meaning.kernel input =
      (interpretation.meaning.kernel input).map
        (fun sampled => value.eval base pure (sampled, input))
        (measurable.comp (Space.pair_measurable (MeasurableMap.identity firstType.space)
          (MeasurableMap.constant firstType.space environment.space input))) := by
  exact (Meaning.bind_apply interpretation.meaning (Meaning.ret value measurable) input).trans
    (Measure.bind_deterministic _ _ _)

/-- A deterministic analytic continuation pushes the existing source measure
forward. Its input retains the surrounding environment. -/
@[trust_claim] theorem bind_realFn_apply {context : Ctx} {first : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {source : Code context grade first}
    (interpretation : Interpretation environment firstType source)
    (function : RealFunction) (argument : (context, first) ⊢ ℝ) {pure : Pure argument}
    (measurable :
      ValueMeasurable (FirstOrderContext.cons firstType environment) .real argument pure)
    (input : Env base context) :
    (interpretation.bind (realFn function argument measurable)).meaning.kernel input =
      (interpretation.meaning.kernel input).map
        (fun sampled => realFunction function (argument.eval base pure (sampled, input)))
        (MeasurableMap.comp (realFunction_measurable function)
          (measurable.comp (Space.pair_measurable (MeasurableMap.identity firstType.space)
            (MeasurableMap.constant firstType.space environment.space input)))) := by
  exact (Meaning.bind_apply interpretation.meaning (Meaning.realFn function argument measurable)
    input).trans (Measure.bind_deterministic _ _ _)

/-- Binding a deterministic library call substitutes its real result into the
continuation. No independent random source is introduced. -/
@[trust_claim] theorem realFn_bind_apply {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (function : RealFunction) (argument : context ⊢ ℝ) {pure : Pure argument}
    (measurable : ValueMeasurable environment .real argument pure)
    {body : Code (.real :: context) grade ty}
    (continuation : Interpretation (FirstOrderContext.cons .real environment) result body)
    (input : Env base context) :
    ((realFn function argument measurable).bind continuation).meaning.kernel input =
      continuation.meaning.kernel (realFunction function (argument.eval base pure input), input) := by
  exact (Meaning.bind_apply (Meaning.realFn function argument measurable) continuation.meaning
    input).trans (Measure.dirac_bind _ _)

/-- Interpret the derived real-valued Uniform source through its bind and
measurable inclusion, retaining a source derivation. -/
@[trust_claim] noncomputable def uniformReal {context : Ctx} (environment : FirstOrderContext context) :
    Interpretation environment .real (Code.uniformReal (context := context)) :=
  (uniform environment).bind (ret (.intervalToReal (.var .head))
    (ValueMeasurable.intervalToReal
      (ValueMeasurable.var (FirstOrderContext.cons .unitInterval environment) .head)))

/-- The converted draw has exactly the real volume law restricted to [0,1]. -/
@[trust_claim] theorem uniformReal_law {context : Ctx} (environment : FirstOrderContext context)
    (input : Env base context) :
    (uniformReal environment).meaning.kernel input = restrictedUnit :=
  (bind_ret_apply (uniform environment) (.intervalToReal (.var .head))
    (ValueMeasurable.intervalToReal
      (ValueMeasurable.var (FirstOrderContext.cons .unitInterval environment) .head)) input).trans
    uniform01_map_unitInclusion

/-- A score followed by return preserves the returned value and its exact weight. -/
@[trust_claim] theorem score_ret_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (weight : context ⊢ ℝ≥0) {weightPure : Pure weight}
    (weightMeasurable : ValueMeasurable environment .nnreal weight weightPure)
    (value : (context, Unit) ⊢ ty) {valuePure : Pure value}
    (valueMeasurable :
      ValueMeasurable (FirstOrderContext.cons .unit environment) result value valuePure)
    (input : Env base context) :
    ((score weight weightMeasurable).bind (ret value valueMeasurable)).meaning.kernel input =
      Measure.smul (ENNReal.finite (weight.eval base weightPure input))
        (Measure.dirac result.space (value.eval base valuePure ((), input))) := by
  apply (Meaning.bind_apply (Meaning.score weight weightMeasurable)
    (Meaning.ret value valueMeasurable) input).trans
  rw [Meaning.score_apply, Measure.smul_bind, Measure.dirac_bind]
  rfl

/-- Two consecutive scores multiply before their shared continuation runs. -/
@[trust_claim] theorem score_score_apply {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (first : context ⊢ ℝ≥0) {firstPure : Pure first}
    (firstMeasurable : ValueMeasurable environment .nnreal first firstPure)
    (second : (context, Unit) ⊢ ℝ≥0) {secondPure : Pure second}
    (secondMeasurable :
      ValueMeasurable (FirstOrderContext.cons .unit environment) .nnreal second secondPure)
    (continuation : Meaning
      (FirstOrderContext.cons .unit (FirstOrderContext.cons .unit environment)) result grade)
    (input : Env base context) :
    ((Meaning.score first firstMeasurable).bind
      ((Meaning.score second secondMeasurable).bind continuation)).kernel input =
      Measure.smul
        (ENNReal.mul (ENNReal.finite (first.eval base firstPure input))
          (ENNReal.finite (second.eval base secondPure ((), input))))
        (continuation.kernel ((), ((), input))) := by
  rw [Meaning.bind_apply, Meaning.score_apply, Measure.smul_bind, Measure.dirac_bind,
    Kernel.precomp_apply, Meaning.bind_apply, Meaning.score_apply, Measure.smul_bind,
    Measure.dirac_bind, Kernel.precomp_apply, Measure.smul_smul]

/-- Bind-score-return reweights any s-finite source by its Church likelihood. -/
@[trust_claim] theorem bind_score_ret_apply {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : Code context grade ty} (interpretation : Interpretation environment result source)
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (measurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    (input : Env base context) :
    (interpretation.bind ((score likelihood measurable).bind
      (ret (.var (.tail .head))
        (ValueMeasurable.var (FirstOrderContext.cons .unit
          (FirstOrderContext.cons result environment)) (.tail .head))))).meaning.kernel input =
      (interpretation.meaning.kernel input).withDensity
        (fun sampled => ENNReal.finite (likelihood.eval base pure (sampled, input))) := by
  apply (Meaning.bind_apply interpretation.meaning _ input).trans
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.bind_apply _ _ setMeasurable, Measure.withDensity_apply _ _ setMeasurable,
    ← lintegral_indicator _ set setMeasurable]
  apply lintegral_congr
  intro sampled
  change (((score likelihood measurable).bind (ret (.var (.tail .head))
    (ValueMeasurable.var (FirstOrderContext.cons .unit
      (FirstOrderContext.cons result environment)) (.tail .head)))).meaning.kernel
    (sampled, input)) set = _
  rw [score_ret_apply, Measure.smul_apply_measurable _ _ setMeasurable,
    Measure.dirac_apply _ _ setMeasurable]
  classical
  change ENNReal.mul _ (if set sampled then ENNReal.one else ENNReal.zero) = _
  by_cases member : set sampled
  · simp [member, ennrealIndicator, ennrealPiecewise, ENNReal.mul_one]
  · simp [member, ennrealIndicator, ennrealPiecewise, ENNReal.mul_zero]

/-- Interpret Church conditioning through its bind-score-return expansion. -/
noncomputable def condition {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (interpretation : Interpretation environment result source)
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (measurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure) :
    Interpretation environment result (Code.condition source likelihood) :=
  interpretation.bind ((score likelihood measurable).bind
    (ret (.var (.tail .head))
      (ValueMeasurable.var (FirstOrderContext.cons .unit
        (FirstOrderContext.cons result environment)) (.tail .head))))

/-- Source conditioning is exactly density weighting of its original source measure. -/
@[trust_claim] theorem condition_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (interpretation : Interpretation environment result source)
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (measurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    (input : Env base context) :
    (interpretation.condition likelihood measurable).meaning.kernel input =
      (interpretation.meaning.kernel input).withDensity
        (fun sampled => ENNReal.finite (likelihood.eval base pure (sampled, input))) :=
  bind_score_ret_apply interpretation likelihood measurable input

/-- Conditioning a probability on a likelihood bounded at the input, and
positive on a region the probability charges, has positive finite evidence. -/
@[trust_claim] theorem condition_normalizable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {source : context ⊢ Prob ty} (interpretation : Interpretation environment result source)
    (likelihood : (context, ty) ⊢ ℝ≥0) {pure : Pure likelihood}
    (measurable :
      ValueMeasurable (FirstOrderContext.cons result environment) .nnreal likelihood pure)
    (input : Env base context) (bound : NNReal)
    (bounded : ∀ sampled, NNReal.le (likelihood.eval base pure (sampled, input)) bound)
    {region : Set (ty.denote base)}
    (charged : ENNReal.lt ENNReal.zero (interpretation.meaning.kernel input region))
    (positive : ∀ sampled, region sampled →
      NNReal.lt NNReal.zero (likelihood.eval base pure (sampled, input))) :
    Measure.IsNormalizable
      ((interpretation.condition likelihood measurable).meaning.kernel input) := by
  rw [condition_apply]
  exact Measure.withDensity_isNormalizable_of_bounded
    (interpretation.probability input).to_finite
    ((ValueMeasurable.weight measurable).comp
      (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant result.space environment.space input)))
    (bound := ENNReal.finite bound) True.intro bounded charged positive

end RePPL.Ch.Semantics.Interpretation
