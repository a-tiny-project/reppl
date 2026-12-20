module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Normal.Density
public import RePPL.Distributions.Prelude.Normal
public import RePPL.Inference.Exact.Distributions.NormalDelivery
public import RePPL.Inference.Density.Densities.Gaussian
public import RePPL.Inference.Density.Request
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Density

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Scalar Ch.Carrier.Space
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Polar Polar.Proposal Polar.Family.Kernel
open RePPL.Inference.Core.Request RePPL.Inference.Density.Densities.Gaussian RePPL.Inference.Density.Request RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic
open Polar.Reading (callSubstitution_measurable)

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

@[church, trust_claim]
noncomputable def gaussianCallCertificate {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .all : FirstOrder (ty% ℝ)) (ch% gaussian argument : Code context .prob (.real .all)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source Carrier.Stock.Real.real.measure) where
  density := gaussianCallDensityReading argument evidence encode
  density_measurable := (gaussianCallDensity_measurable argument evidence encode measurable).comp
    (Space.product_map (MeasurableMap.identity source) (real_inclusion_measurable .all))
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.kernel (encode parameter))
      Carrier.Stock.Real.real.measure _
    have imagesPure : ∀ {ty : Ty} (boundVar : Var [parameterType] ty),
        Pure (Polar.Reading.callSubstitution argument boundVar) :=
      (callSubstitution_measurable environment argument evidence).pure
    have images : ∀ {ty : Ty} (boundVar : Var [parameterType] ty),
        Meaning.Safe (Polar.Reading.callSubstitution argument boundVar)
          Probability.Measure.Set.univ := fun boundVar =>
            Meaning.Safe.of_pure
              (phrase := Polar.Reading.callSubstitution argument boundVar)
              (imagesPure boundVar) Probability.Measure.Set.univ
    let called := Polar.Reading.gaussianReading.subst environment
      (Polar.Reading.callSubstitution argument)
      images
    have kernels :=
      Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_congr interpretation called rfl
    have callRead := Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply called
      Polar.Reading.gaussianReading imagesPure images (encode parameter)
    have read : interpretation.kernel (encode parameter) =
        (Normal.kernel (Normal.decode (argument.eval base evidence.pure (encode parameter)))).map
          Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
      refine (congrArg
          (fun law : Kernel environment.space (realSpace .all) => law (encode parameter))
          kernels).trans
        ?_
      exact callRead.trans (gaussian_kernel_at Polar.Reading.gaussianReading
        (argument.eval base evidence.pure (encode parameter)))
    exact Eq.mpr
      (congrArg
        (fun law =>
          Measure.IsDensity law Carrier.Stock.Real.real.measure
            (fun value => gaussianCallDensity argument evidence encode parameter value.val))
        read)
      (realDensity (Normal.densityCertificate.reconstruct _)
        (Kernel.jointly_measurable_slice Normal.densityCertificate.density_measurable _))

/-- The Normal density at `gaussian`'s own parameters, the head of its
environment. -/
noncomputable def gaussianDensityAt (encode : α → Env base [parameterType]) :
    α → Carrier → ENNReal :=
  fun parameter value => ENNReal.finite (Normal.density (Normal.decode (encode parameter).1) value)

noncomputable def gaussianDensityReadingAt (encode : α → Env base [parameterType]) :
    α → base.Refined .all → ENNReal :=
  fun parameter value => gaussianDensityAt encode parameter value.val

@[church, trust_claim]
noncomputable def gaussianCertificate
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation parameterEnvironment
      (.real .all : FirstOrder (ty% ℝ)) gaussian)
    (encode : α → Env base [parameterType])
    (measurable : MeasurableMap source parameterEnvironment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source Carrier.Stock.Real.real.measure) where
  density := gaussianDensityReadingAt encode
  density_measurable :=
    (Normal.densityCertificate.precomp _
        (MeasurableMap.comp Normal.decode_measurable
          (MeasurableMap.comp (Space.first_measurable _ _) measurable))).density_measurable.comp
      (Space.product_map (MeasurableMap.identity source) (real_inclusion_measurable .all))
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.kernel (encode parameter))
      Carrier.Stock.Real.real.measure _
    have read := gaussian_kernel_at interpretation (encode parameter).1
    have eta : ((encode parameter).1, ()) = encode parameter := by
      rcases encode parameter with ⟨_, ⟨⟩⟩
      rfl
    rw [eta] at read
    rw [read]
    exact realDensity (Normal.densityCertificate.reconstruct _)
      (Kernel.jointly_measurable_slice Normal.densityCertificate.density_measurable _)

/-- A positive real's reading as a finite value is not zero. -/
theorem finite_ne_zero {value : NNReal} (positive : lt zero value.toReal) :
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
    (evidence₀ : ValueEvidence environment parameterOrder argument₀)
    (encode : α → Env base context) : α → Carrier → ENNReal :=
  fun parameter value =>
    ENNReal.finite (NNReal.ofReal (div
      (Normal.density (Normal.decode (argument.eval base evidence.pure (encode parameter)))
        value).toReal
      (Normal.density (Normal.decode (argument₀.eval base evidence₀.pure (encode parameter)))
        value).toReal))

noncomputable def gaussianCallRatioDensityReading (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument)
    (argument₀ : context ⊢ parameterType)
    (evidence₀ : ValueEvidence environment parameterOrder argument₀)
    (encode : α → Env base context) : α → base.Refined .all → ENNReal :=
  fun parameter value =>
    gaussianCallRatioDensity argument evidence argument₀ evidence₀ encode parameter value.val

/-- The quotient rule at two calls, each against Lebesgue measure. The
reference call's density is positive everywhere. -/
noncomputable def gaussianCallQuotient {argument argument₀ : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument)
    (evidence₀ : ValueEvidence environment parameterOrder argument₀)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .all : FirstOrder (ty% ℝ)) (ch% gaussian argument : Code context .prob (.real .all)))
    (referenceInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .all : FirstOrder (ty% ℝ)) (ch% gaussian argument₀ : Code context .prob (.real .all)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (referenceInterpretation.kernel.precomp encode measurable) :=
  derivativeQuotient (gaussianCallCertificate evidence interpretation encode measurable)
    (gaussianCallCertificate evidence₀ referenceInterpretation encode measurable)
    (fun _ _ => True.intro) (fun _ _ => True.intro) (fun parameter value =>
      finite_ne_zero (Probability.Analysis.Gaussian.density_positive _ _
        (argument₀.eval base evidence₀.pure (encode parameter)).2.property value.val))

@[church, trust_claim]
noncomputable def gaussianCallRatioCertificate {argument argument₀ : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument)
    (evidence₀ : ValueEvidence environment parameterOrder argument₀)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .all : FirstOrder (ty% ℝ)) (ch% gaussian argument : Code context .prob (.real .all)))
    (referenceInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.real .all : FirstOrder (ty% ℝ)) (ch% gaussian argument₀ : Code context .prob (.real .all)))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (referenceInterpretation.kernel.precomp encode measurable) where
  density := gaussianCallRatioDensityReading argument evidence argument₀ evidence₀ encode
  density_measurable :=
    (gaussianCallQuotient evidence evidence₀ interpretation referenceInterpretation encode
      measurable).density_measurable
  reconstruct :=
    (gaussianCallQuotient evidence evidence₀ interpretation referenceInterpretation encode
      measurable).reconstruct

/-! ### Realizers -/

/-- The point a density is read at, the head of its context. -/
def gaussianPoint : ChurchValue (FirstOrderContext.cons (.real .all) environment) (.real .all) :=
  ⟨ch% point ⊢ point, ⟨rfl, ValueMeasurable.var _ _⟩⟩

/-- The point reads the head of the context. -/
@[trust_claim] theorem gaussianPoint_eval (value : base.Refined .all) (input : Env base context) :
    (gaussianPoint (environment := environment)).eval (value, input) = value := by
  simp only [gaussianPoint, ChurchValue.eval, phrase_eval, Var.get]

/-- A call's mean, beneath the point's binder. -/
def gaussianCallMean {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument) :
    ChurchValue (FirstOrderContext.cons (.real .all) environment) (.real .all) :=
  ChurchValue.weaken
    ⟨ch% argument.1,
      ⟨_,
        ValueMeasurable.fst (leftType := .real .all) (rightType := .real .positive)
          evidence.measurable⟩⟩
    (.real .all)

/-- A call's positive variance, beneath the point's binder. -/
def gaussianCallVariance {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument) :
    ChurchValue (FirstOrderContext.cons (.real .all) environment) (.real .positive) :=
  ChurchValue.weaken
    ⟨ch% argument.2,
      ⟨_,
        ValueMeasurable.snd (leftType := .real .all) (rightType := .real .positive)
          evidence.measurable⟩⟩
    (.real .all)

/-- The mean beneath the binder reads the call's first argument. -/
@[trust_claim] theorem gaussianCallMean_eval {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument) (value : base.Refined .all)
    (input : Env base context) :
    (gaussianCallMean evidence).eval (value, input) =
      (argument.eval base evidence.pure input).1 := by
  rw [gaussianCallMean, ChurchValue.weaken_eval]
  simp only [ChurchValue.eval, phrase_eval] <;> rfl

/-- The variance beneath the binder reads the call's second argument. -/
@[trust_claim] theorem gaussianCallVariance_eval {argument : context ⊢ parameterType}
    (evidence : ValueEvidence environment parameterOrder argument) (value : base.Refined .all)
    (input : Env base context) :
    (gaussianCallVariance evidence).eval (value, input) =
      (argument.eval base evidence.pure input).2 := by
  rw [gaussianCallVariance, ChurchValue.weaken_eval]
  simp only [ChurchValue.eval, phrase_eval] <;> rfl

set_option backward.proofsInPublic true in
@[church, macro_inline, trust_claim]
def gaussianCallRealizer {argument : context ⊢ parameterType}
    {evidence : ValueEvidence environment parameterOrder argument} {encode : α → Env base context} :
    Realizer (churchDensityCode environment (.real .all) encode)
      (gaussianCallDensityReading argument evidence encode) :=
  gaussianDensityRealizer (density := gaussianCallDensity argument evidence encode) gaussianPoint
    (gaussianCallMean evidence) (gaussianCallVariance evidence) fun parameter value => by
      rw [gaussianPoint_eval (environment := environment), gaussianCallMean_eval,
        gaussianCallVariance_eval]
      rfl

/-- The mean of `gaussian` itself, the first of its parameters. -/
def gaussianHeadMean :
    ChurchValue (FirstOrderContext.cons (.real .all) parameterEnvironment) (.real .all) :=
  ⟨ch% parameters, point ⊢ parameters.1,
    ⟨rfl, ValueMeasurable.fst (rightType := .real .positive) (ValueMeasurable.var _ _)⟩⟩

/-- The positive variance of `gaussian` itself, the second of its
parameters. -/
def gaussianHeadVariance :
    ChurchValue (FirstOrderContext.cons (.real .all) parameterEnvironment) (.real .positive) :=
  ⟨ch% parameters, point ⊢ parameters.2,
    ⟨rfl, ValueMeasurable.snd (leftType := .real .all) (ValueMeasurable.var _ _)⟩⟩

set_option backward.proofsInPublic true in
@[church, macro_inline, trust_claim]
def gaussianRealizer {encode : α → Env base [parameterType]} :
    Realizer (churchDensityCode parameterEnvironment (.real .all) encode)
      (gaussianDensityReadingAt encode) :=
  gaussianDensityRealizer (density := gaussianDensityAt encode) gaussianPoint gaussianHeadMean
    gaussianHeadVariance fun _ value => by
      rw [gaussianPoint_eval (environment := parameterEnvironment)]
      simp only [gaussianHeadMean, gaussianHeadVariance, ChurchValue.eval, phrase_eval, Var.get] <;>
        rfl

set_option backward.proofsInPublic true in
@[church, macro_inline, trust_claim]
def gaussianCallRatioRealizer {argument argument₀ : context ⊢ parameterType}
    {evidence : ValueEvidence environment parameterOrder argument}
    {evidence₀ : ValueEvidence environment parameterOrder argument₀}
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment (.real .all) encode)
      (gaussianCallRatioDensityReading argument evidence argument₀ evidence₀ encode) :=
  gaussianRatioRealizer
    (density := gaussianCallRatioDensity argument evidence argument₀ evidence₀ encode) gaussianPoint
    (gaussianCallMean evidence) (gaussianCallVariance evidence) gaussianPoint
    (gaussianCallMean evidence₀) (gaussianCallVariance evidence₀) fun parameter value => by
      rw [gaussianPoint_eval (environment := environment), gaussianCallMean_eval,
        gaussianCallVariance_eval, gaussianCallMean_eval, gaussianCallVariance_eval]
      rfl

set_option backward.proofsInPublic true in
@[church, macro_inline]
def gaussianCallValueRealizer {argument : context ⊢ parameterType}
    {evidence : ValueEvidence environment parameterOrder argument} {encode : α → Env base context} :
    Realizer (churchDensityFamily environment (.real .all) encode)
      (gaussianCallDensityReading argument evidence encode) where
  exhibit := gaussianWeightValue gaussianPoint (gaussianCallMean evidence)
    (gaussianCallVariance evidence)
  realization parameter value := by
    rw [gaussianWeightValue_eval, gaussianPoint_eval (environment := environment),
      gaussianCallMean_eval, gaussianCallVariance_eval]
    rfl

end RePPL.Distributions.Normal.Density

attribute [church] RePPL.Distributions.Prelude.Normal.normal_safe
