import RePPL.Distributions.Normal.ADEV
import RePPL.Distributions.Normal.Polar.Delivery
import RePPL.Ag.Continuous.Gaussian
import RePPL.Ag.Continuous.Density
import Trust.Claim

/-! The densities of `gaussian`, registered once where they are true.

A density request about a program that calls `gaussian` needs three facts:
the termination of the call's retry loop, the call's density certificate, and
Church code that realizes the density. The termination is registered with the
sampler, in `Polar.Family`, so it reaches every caller. The other two are
registered here under `@[church]`, so `derive` finds them at every call without
a `using` list.

* `gaussianCallCertificate` is the density of `gaussian argument` against
  Lebesgue measure, at every encoded point: the Normal density at the
  argument, whose variance is positive by its type. It is `Normal.densityCertificate`
  pulled back along the argument, read through the call's substitution.
  `gaussianCertificate` is the same fact for `gaussian` itself, whose parameters
  are its environment's head.
* `gaussianCallRatioCertificate` is the density of one call against another: the
  quotient of their Normal densities. The Normal density is positive
  everywhere, so either call's law is absolutely continuous with respect to the
  other's, which is the quotient rule's premise.
* `gaussianCallRealizer`, `gaussianRealizer` and `gaussianCallRatioRealizer`
  deliver each density as Church code, reading the parameters as the call's own
  arguments beneath the point's binder. Each is keyed by the density it
  realizes.
* `gaussianCallValueRealizer` delivers a call's density as a pure value,
  `Ag.Continuous.gaussianWeight`, which a density answer can carry and code
  cannot: the formula's rows `expPositive`, `positiveSqrt` and `positivePi`
  are pure.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Polar Polar.Family
open RePPL.Ag RePPL.Ag.Continuous
open ADEV (callSubstitution callSubstitution_measurable)

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-! ### Certificates -/

/-- The Normal density at a call's argument, read at every encoded point. -/
noncomputable def gaussianCallDensity (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument) (encode : α → Env base context) :
    α → Carrier → ENNReal :=
  fun parameter value => ENNReal.finite
    (Normal.density (Normal.decode (argument.eval base evidence.pure (encode parameter))) value)

/-- A call's density is jointly measurable, through its argument's evidence. -/
@[trust_claim] theorem gaussianCallDensity_measurable (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source borel)
      (fun pair => gaussianCallDensity argument evidence encode pair.1 pair.2) :=
  ENNRealMeasurable.comp
    (map := fun pair : Normal.Parameters × Carrier => ENNReal.finite (Normal.density pair.1 pair.2))
    (before := fun pair : α × Carrier =>
      (Normal.decode (argument.eval base evidence.pure (encode pair.1)), pair.2))
    Normal.density_measurable
    (Space.pair_measurable
      (MeasurableMap.comp Normal.decode_measurable
        (MeasurableMap.comp (MeasurableMap.comp evidence.measurable measurable)
          (Space.first_measurable source borel)))
      (Space.second_measurable source borel))

/-- The density of `gaussian argument` against Lebesgue measure, at every
encoded point. The argument's variance is positive by its type. -/
@[church, trust_claim]
noncomputable def gaussianCallCertificate {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument)
    (interpretation : Interpretation environment (.real : FirstOrder (ty% ℝ))
      (gaussian.subst (callSubstitution argument)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source volume) where
  density := gaussianCallDensity argument evidence encode
  density_measurable := gaussianCallDensity_measurable argument evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.meaning.kernel (encode parameter)) volume _
    rw [interpretation.unique (gaussianMeaning.subst environment
      (callSubstitution argument) (callSubstitution_measurable environment argument evidence))]
    show Measure.IsDensity
      (gaussianMeaning.meaning.kernel (argument.eval base evidence.pure (encode parameter), ()))
      volume _
    rw [gaussian_law_at]
    exact Normal.densityCertificate.reconstruct _

/-- The Normal density at `gaussian`'s own parameters, the head of its
environment. -/
noncomputable def gaussianDensityAt (encode : α → Env base [parameterType]) :
    α → Carrier → ENNReal :=
  fun parameter value => ENNReal.finite (Normal.density (Normal.decode (encode parameter).1) value)

/-- The density of `gaussian` against Lebesgue measure, at every encoded
point. -/
@[church, trust_claim]
noncomputable def gaussianCertificate
    (interpretation : Interpretation parameterEnvironment (.real : FirstOrder (ty% ℝ)) gaussian)
    (encode : α → Env base [parameterType])
    (measurable : MeasurableMap source parameterEnvironment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source volume) where
  density := gaussianDensityAt encode
  density_measurable := ENNRealMeasurable.comp
    (map := fun pair : Normal.Parameters × Carrier => ENNReal.finite (Normal.density pair.1 pair.2))
    (before := fun pair : α × Carrier => (Normal.decode (encode pair.1).1, pair.2))
    Normal.density_measurable
    (Space.pair_measurable
      (MeasurableMap.comp Normal.decode_measurable
        (MeasurableMap.comp (MeasurableMap.comp (Space.first_measurable _ _) measurable)
          (Space.first_measurable source borel)))
      (Space.second_measurable source borel))
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.meaning.kernel (encode parameter)) volume _
    rw [interpretation.unique gaussianMeaning]
    show Measure.IsDensity (gaussianMeaning.meaning.kernel ((encode parameter).1, ())) volume _
    rw [gaussian_law_at]
    exact Normal.densityCertificate.reconstruct _

/-- A positive real's reading as a finite value is not zero. -/
private theorem finite_ne_zero {value : NNReal} (positive : lt zero value.toReal) :
    ENNReal.finite value ≠ ENNReal.zero := by
  intro equal
  have reading := congrArg ENNReal.toReal equal
  change value.toReal = zero at reading
  rw [reading] at positive
  exact lt_irrefl zero positive

/-- The quotient of the Normal densities at two calls' arguments. -/
noncomputable def gaussianCallRatioDensity (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument)
    (argument₀ : context ⊢ parameterType)
    (evidence₀ : ValueEvidence environment parameterOrder argument₀) (encode : α → Env base context) :
    α → Carrier → ENNReal :=
  fun parameter value => ENNReal.finite (NNReal.ofReal (div
    (Normal.density (Normal.decode (argument.eval base evidence.pure (encode parameter)))
      value).toReal
    (Normal.density (Normal.decode (argument₀.eval base evidence₀.pure (encode parameter)))
      value).toReal))

/-- The quotient rule at two calls, each against Lebesgue measure. The
reference call's density is positive everywhere. -/
private noncomputable def gaussianCallQuotient {argument argument₀ : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument)
    (evidence₀ : ValueEvidence environment parameterOrder argument₀)
    (interpretation : Interpretation environment (.real : FirstOrder (ty% ℝ))
      (gaussian.subst (callSubstitution argument)))
    (referenceInterpretation : Interpretation environment (.real : FirstOrder (ty% ℝ))
      (gaussian.subst (callSubstitution argument₀)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (⟦referenceInterpretation⟧.precomp encode measurable) :=
  derivativeQuotient (gaussianCallCertificate evidence interpretation encode measurable)
    (gaussianCallCertificate evidence₀ referenceInterpretation encode measurable)
    (fun _ _ => True.intro) (fun _ _ => True.intro)
    (fun parameter value => finite_ne_zero (Problib.Analysis.Gaussian.density_positive _ _
      (argument₀.eval base evidence₀.pure (encode parameter)).2.property value))

/-- The density of one call of `gaussian` against another: the quotient of
their Normal densities, at every encoded point. -/
@[church, trust_claim]
noncomputable def gaussianCallRatioCertificate {argument argument₀ : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument)
    (evidence₀ : ValueEvidence environment parameterOrder argument₀)
    (interpretation : Interpretation environment (.real : FirstOrder (ty% ℝ))
      (gaussian.subst (callSubstitution argument)))
    (referenceInterpretation : Interpretation environment (.real : FirstOrder (ty% ℝ))
      (gaussian.subst (callSubstitution argument₀)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (⟦referenceInterpretation⟧.precomp encode measurable) where
  density := gaussianCallRatioDensity argument evidence argument₀ evidence₀ encode
  density_measurable := (gaussianCallQuotient evidence evidence₀ interpretation
    referenceInterpretation encode measurable).density_measurable
  reconstruct := (gaussianCallQuotient evidence evidence₀ interpretation
    referenceInterpretation encode measurable).reconstruct

/-! ### Realizers -/

/-- The point a density is read at, the head of its context. -/
def gaussianPoint : ChurchValue (FirstOrderContext.cons .real environment) .real :=
  ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩

/-- The point reads the head of the context. -/
@[trust_claim] theorem gaussianPoint_eval (value : Carrier) (input : Env base context) :
    (gaussianPoint (environment := environment)).eval (value, input) = value :=
  rfl

/-- A call's mean, beneath the point's binder. -/
def gaussianCallMean {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument) :
    ChurchValue (FirstOrderContext.cons .real environment) .real :=
  ChurchValue.weaken ⟨.fst argument, ⟨_, ValueMeasurable.fst (leftType := .real)
    (rightType := .positive) evidence.measurable⟩⟩ .real

/-- A call's positive variance, beneath the point's binder. -/
def gaussianCallVariance {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument) :
    ChurchValue (FirstOrderContext.cons .real environment) .positive :=
  ChurchValue.weaken ⟨.snd argument, ⟨_, ValueMeasurable.snd (leftType := .real)
    (rightType := .positive) evidence.measurable⟩⟩ .real

/-- The mean beneath the binder reads the call's first argument. -/
@[trust_claim] theorem gaussianCallMean_eval {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument) (value : Carrier)
    (input : Env base context) :
    (gaussianCallMean evidence).eval (value, input) = (argument.eval base evidence.pure input).1 := by
  rw [gaussianCallMean, ChurchValue.weaken_eval]
  rfl

/-- The variance beneath the binder reads the call's second argument. -/
@[trust_claim] theorem gaussianCallVariance_eval {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument) (value : Carrier)
    (input : Env base context) :
    (gaussianCallVariance evidence).eval (value, input) = (argument.eval base evidence.pure input).2 := by
  rw [gaussianCallVariance, ChurchValue.weaken_eval]
  rfl

/-- A call's density as Church code: the Gaussian density at the point, with
the call's own arguments as mean and variance. -/
@[church, macro_inline, trust_claim]
def gaussianCallRealizer {argument : context ⊢ parameterType}
    {evidence : ValueEvidence environment parameterOrder argument} {encode : α → Env base context} :
    Realizer (churchDensityCode environment .real encode)
      (gaussianCallDensity argument evidence encode) :=
  gaussianDensityRealizer (density := gaussianCallDensity argument evidence encode) gaussianPoint
    (gaussianCallMean evidence) (gaussianCallVariance evidence) fun parameter value => by
      rw [gaussianPoint_eval (environment := environment), gaussianCallMean_eval, gaussianCallVariance_eval]
      rfl

/-- The mean of `gaussian` itself, the first of its parameters. -/
def gaussianHeadMean : ChurchValue (FirstOrderContext.cons .real parameterEnvironment) .real :=
  ⟨.fst (.var (.tail .head)),
    ⟨rfl, ValueMeasurable.fst (rightType := .positive) (ValueMeasurable.var _ _)⟩⟩

/-- The positive variance of `gaussian` itself, the second of its
parameters. -/
def gaussianHeadVariance :
    ChurchValue (FirstOrderContext.cons .real parameterEnvironment) .positive :=
  ⟨.snd (.var (.tail .head)),
    ⟨rfl, ValueMeasurable.snd (leftType := .real) (ValueMeasurable.var _ _)⟩⟩

/-- The density of `gaussian` itself as Church code. -/
@[church, macro_inline, trust_claim]
def gaussianRealizer {encode : α → Env base [parameterType]} :
    Realizer (churchDensityCode parameterEnvironment .real encode) (gaussianDensityAt encode) :=
  gaussianDensityRealizer (density := gaussianDensityAt encode) gaussianPoint gaussianHeadMean gaussianHeadVariance
    fun _ value => by
      rw [gaussianPoint_eval (environment := parameterEnvironment)]
      rfl

/-- The quotient of two calls' densities as Church code, each Gaussian density
at the point with its call's arguments. -/
@[church, macro_inline, trust_claim]
def gaussianCallRatioRealizer {argument argument₀ : context ⊢ parameterType}
    {evidence : ValueEvidence environment parameterOrder argument}
    {evidence₀ : ValueEvidence environment parameterOrder argument₀} {encode : α → Env base context} :
    Realizer (churchDensityCode environment .real encode)
      (gaussianCallRatioDensity argument evidence argument₀ evidence₀ encode) :=
  gaussianRatioRealizer
    (density := gaussianCallRatioDensity argument evidence argument₀ evidence₀ encode)
    gaussianPoint (gaussianCallMean evidence) (gaussianCallVariance evidence) gaussianPoint
    (gaussianCallMean evidence₀) (gaussianCallVariance evidence₀) fun parameter value => by
      rw [gaussianPoint_eval (environment := environment), gaussianCallMean_eval, gaussianCallVariance_eval, gaussianCallMean_eval,
        gaussianCallVariance_eval]
      rfl

/-- A Gaussian call's density against Lebesgue measure as a pure value: the
Gaussian density at the point, with the call's own arguments as mean and
variance. -/
@[church, macro_inline]
def gaussianCallValueRealizer {argument : context ⊢ parameterType}
    {evidence : ValueEvidence environment parameterOrder argument}
    {encode : α → Env base context} :
    Realizer (churchDensityFamily environment .real encode)
      (gaussianCallDensity argument evidence encode) where
  exhibit := gaussianWeightValue gaussianPoint (gaussianCallMean evidence)
    (gaussianCallVariance evidence)
  realization parameter value := by
    rw [gaussianWeightValue_eval, gaussianPoint_eval (environment := environment),
      gaussianCallMean_eval, gaussianCallVariance_eval]
    rfl

end RePPL.Distributions.Normal
