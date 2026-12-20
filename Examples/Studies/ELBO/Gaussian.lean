module
meta import RePPL.Inference.Density.Distributions.Normal
public import RePPL.Inference.ADEV.Sound
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.ELBO.Models

public import RePPL.Inference.ADEV.Distributions.Normal.Quadratic
public import RePPL.Distributions.Normal.Density
public import RePPL.Inference.ADEV.ELBO.Composition
public import RePPL.Inference.Derive
import RePPL.Inference.Derive.ADEV
public import RePPL.Inference.ADEV.Expose
meta import Trust.Claim
import RePPL.Meta.ShareProofs
public import RePPL.Inference.Density.Distributions.Normal

@[expose] public section

/-! The ELBO of a conjugate Gaussian model under a Gaussian guide.

The model draws a latent `z ~ N(μ₀, v₀)` and observes `y ~ N(z, v)`. Its
constants are a `Model`, and `logModel` is its log density at the latent,
`log p(z) + log p(y | z)`, which reads no parameter, so every guide's ELBO
shares it. The guide here is `N(m, τ)` at its mean `m`, with the variance `τ`
fixed. `elbo` draws the latent from the guide and returns
`log p(z) + log p(y | z) - log q_m(z)`, and its mean at `m` is the ELBO. Each
log density is the logarithm of the formula a Gaussian density answer delivers.
Each is written out in `ch def` as the formula of the library's `logGaussian`,
and `log_quotient` reads its value.

`gradient` is `derive`'s answer to the forward request in `m`. `derive` cuts
the guide's draw at `gaussianCall` and leaves the summary's interchange and the
bind's integrability. Both close because the integrand is a quadratic in the
standard draw. `gradient_derivative` proves that the delivered derivative is the
exact gradient `(m* - m)/s²`, and `elbo_intended` reads the program's mean as
`∫ (log p(z) - log q_m(z)) q_m(z) dz`, with `q_m` the density the guide's
density answer delivers.
-/

set_option autoImplicit false

namespace Examples.Studies.ELBO.Gaussian

open RePPL.Inference.ADEV.ELBO.Composition
open Examples.Studies.ELBO.Models.Gaussian
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space RePPL.Inference.Density.Densities.Gaussian RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.Exact.Plan RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Admissibility
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Analysis.Logarithm (logIntegral)
open Probability.Analysis (pi exp exp_add exp_log)
open RePPL.Distributions.Normal RePPL.Distributions.Normal.LogDensity RePPL.Distributions.Normal.Density
open RePPL.Inference.ADEV.Distributions.Normal RePPL.Distributions.Normal RePPL.Inference.ADEV.Distributions.Normal.Quadratic
open RePPL.Distributions.Normal.Polar.Proposal (parameterOrder)
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)

/-- A rational variance is positive on the carrier. -/
theorem variance_positive (variance : RatIn .positive) :
    lt zero (selection.ofRat variance.val) := by
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 variance.val).mpr (Domain.holdsRat_positive variance.property)

/-! ### The model's log density -/

section Model

variable (model : Model)

variable {context : Ctx}

/-- The model's log code computes `log p(z) + log p(y | z)` at the latent. -/
@[trust_claim] theorem logModel_eval (pure : Pure (logModel model (context := context)))
    (latent : selection.Carrier) (rest : Env base context) :
    ((logModel model).eval base pure (Carrier.Stock.Real.realLift latent, rest)).val =
      add
        (LogDensity.logDensity latent (selection.ofRat model.priorMean)
          (selection.ofRat model.priorVariance.val))
        (LogDensity.logDensity (selection.ofRat model.observation) latent
          (selection.ofRat model.noiseVariance.val)) := by
  dsimp only [logModel] at pure ⊢
  simp only [phrase_eval, UnaryOp.eval, BinaryOp.eval, Var.get]
  refine _root_.congr (congrArg add ?_) ?_
  · exact log_quotient _ _
      (mul_positive (mul_positive ofRat_two_positive Probability.Analysis.pi_positive)
        (variance_positive model.priorVariance))
  · exact log_quotient _ _
      (mul_positive (mul_positive ofRat_two_positive Probability.Analysis.pi_positive)
        (variance_positive model.noiseVariance))

/-- The model's density at the latent `z`: the prior's density at `z` times the
likelihood's density at the observation. It reads no parameter. -/
noncomputable def modelDensity {α : Type} (_ : α) (latent : selection.Carrier) :
    selection.Carrier :=
  mul
    (NNReal.toReal (Probability.Analysis.Gaussian.density (selection.ofRat model.priorMean)
      (selection.ofRat model.priorVariance.val) latent))
    (NNReal.toReal (Probability.Analysis.Gaussian.density latent
      (selection.ofRat model.noiseVariance.val) (selection.ofRat model.observation)))

/-- The model's log code exponentiates to the model's density at every encoded
parameter. -/
@[trust_claim] theorem model_agrees {α : Type} (encode : α → Env base context) (parameter : α)
    (latent : (ty% ℝ).denote base) :
    exp ((logModel model).eval base rfl (latent, encode parameter)).val =
      modelDensity model parameter latent.val := by
  refine (congrArg exp
      (logModel_eval model (context := context) rfl latent.val (encode parameter))).trans
    ?_
  rw [logDensity_eq _ _ _ (variance_positive model.priorVariance),
    logDensity_eq _ _ _ (variance_positive model.noiseVariance), exp_add,
    exp_log _
      (Probability.Analysis.Gaussian.density_positive _ _ (variance_positive model.priorVariance)
        _),
    exp_log _
      (Probability.Analysis.Gaussian.density_positive _ _ (variance_positive model.noiseVariance)
        _)]
  rfl

end Model

/-! ### The ELBO under a guide of fixed variance -/

variable (model : Model) (guideVariance : RatIn .positive)

/-- The ELBO's integrand as a real function of the guide's mean and the latent. -/
noncomputable def integrand (mean latent : selection.Carrier) : selection.Carrier :=
  sub
    (add
      (LogDensity.logDensity latent (selection.ofRat model.priorMean)
        (selection.ofRat model.priorVariance.val))
      (LogDensity.logDensity (selection.ofRat model.observation) latent
        (selection.ofRat model.noiseVariance.val)))
    (LogDensity.logDensity latent mean (selection.ofRat guideVariance.val))

/-- The guide's log code computes `log q_m(z)` at the latent and the mean. -/
@[trust_claim] theorem logGuide_eval (pure : Pure (logGuide guideVariance))
    (latent mean : selection.Carrier) :
    ((logGuide guideVariance).eval base pure
        (Carrier.Stock.Real.realLift latent, Carrier.Stock.Real.realLift mean, ())).val =
      LogDensity.logDensity latent mean (selection.ofRat guideVariance.val) := by
  dsimp only [logGuide] at pure ⊢
  simp only [phrase_eval, UnaryOp.eval, BinaryOp.eval, Var.get]
  exact log_quotient _ _
    (mul_positive (mul_positive ofRat_two_positive Probability.Analysis.pi_positive)
      (variance_positive guideVariance))

/-- The objective's code computes the integrand. -/
@[trust_claim] theorem objective_eval (pure : Pure (objective model guideVariance))
    (latent : (ty% ℝ).denote base) (input : Env base [.real .all]) :
    ((objective model guideVariance).eval base pure (latent, input)).val =
      integrand model guideVariance input.1.val latent.val := by
  unfold integrand
  rw [← logModel_eval model (context := [.real .all]) rfl latent.val input,
    ← logGuide_eval guideVariance rfl latent.val input.1.val]
  simp only [objective, phrase_eval] <;> rfl

/-- The guide's standard deviation `√τ`. -/
noncomputable def spread : selection.Carrier :=
  (Probability.Analysis.sqrt (NNReal.ofReal (selection.ofRat guideVariance.val))).val

/-- At the guide's affine draw `m + √τ · ε`, the integrand is a quadratic in the
standard draw `ε`: each log density's point less its mean is affine in it. -/
@[trust_claim] theorem integrand_quadratic (mean : selection.Carrier) :
    Quadratic fun draw =>
      integrand model guideVariance mean (add mean (mul (spread guideVariance) draw)) := by
  unfold integrand
  refine Quadratic.difference
    (Quadratic.sum (Quadratic.logDensity _ ?_) (Quadratic.logDensity _ ?_))
    (Quadratic.logDensity _ ?_)
  · exact ⟨sub mean (selection.ofRat model.priorMean), spread guideVariance, fun draw => by
      dsimp only
      real_grind⟩
  · exact ⟨sub (selection.ofRat model.observation) mean, neg (spread guideVariance), fun draw => by
      dsimp only
      real_grind⟩
  · exact ⟨zero, spread guideVariance, fun draw => by
      dsimp only
      real_grind⟩

/-! ### The ELBO and its gradient in closed form -/

/-- The ELBO at the guide's mean `m`: the two-point rule of the integrand at the
guide's affine draw, which is the integrand's mean under the guide because the
integrand is a quadratic in the standard draw. -/
noncomputable def elboValue (mean : selection.Carrier) : selection.Carrier :=
  hermiteMean fun draw =>
    integrand model guideVariance mean (add mean (mul (spread guideVariance) draw))

/-- The ELBO's gradient in the guide's mean, `-(m - μ₀)/v₀ + (y - m)/v`, which is
`(m* - m)/s²` at the posterior's mean `m*` and variance `s²`. -/
noncomputable def gradientValue (mean : selection.Carrier) : selection.Carrier :=
  add
    (neg
      (div (sub mean (selection.ofRat model.priorMean)) (selection.ofRat model.priorVariance.val)))
    (div (sub (selection.ofRat model.observation) mean) (selection.ofRat model.noiseVariance.val))

/-- The guide's argument is pure and measurable. -/
def guideEvidence :
    ValueEvidence Euclidean.real.parameter_context parameterOrder (guideArgument guideVariance) :=
  ⟨rfl, Evidence.valueMeasurable _ _ _ rfl⟩

/-- The guide argument's dual is pure and measurable. -/
def dualGuideEvidence :
    ValueEvidence (dual_firstOrderContext Euclidean.real.parameter_context)
      (dual_firstOrder parameterOrder) (dualValue (guideArgument guideVariance)) :=
  ⟨rfl, Evidence.valueMeasurable _ _ _ rfl⟩

/-- The program is the guide's call followed by the integrand, with the call's
substitution written out at the family's `parameterType`, as the Gaussian
return laws state it. -/
@[trust_claim] theorem elbo_site :
    elbo model guideVariance =
      .bind
        (RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst
          (Assignment.cons (bound := RePPL.Distributions.Normal.Polar.Proposal.parameterType)
            (guideArgument guideVariance) Assignment.nil).substitution)
        (.ret (objective model guideVariance)) :=
  rfl

/-- At every reading of the program, its mean at the guide's mean `m` is the
ELBO there. The program equality `elbo_site` transfers the Gaussian return
law through kernel congruence. -/
@[trust_claim] theorem elbo_mean
    (reading : FirstOrderInterpretation Euclidean.real.parameter_context (.real .all)
      (elbo model guideVariance))
    (mean : selection.Carrier) :
    HasRealIntegral (reading.kernel (Carrier.Stock.Real.realLift mean, ()))
      (fun sample => sample.val) (elboValue model guideVariance mean) := by
  exact_kernel (return_integral Euclidean.real.parameter_context (guideArgument guideVariance)
    (guideEvidence guideVariance) (objective model guideVariance)
    rfl (Carrier.Stock.Real.realLift mean, ())
    ((integrand_quadratic model guideVariance mean).integral.congr fun _ => by
      rw [objective_eval model guideVariance rfl]
      simp only [guideArgument, phrase_eval, Var.get] <;> rfl)) using (elbo_site model guideVariance)

/-- The ELBO moves with the guide's mean only through its two quadratic
penalties: the guide's own term and the normalizers stay put. -/
theorem elboValue_shift (mean : selection.Carrier) :
    elboValue model guideVariance mean =
      add (elboValue model guideVariance zero)
        (neg (add
          (mul
            (sub
              (mul (sub mean (selection.ofRat model.priorMean))
                (sub mean (selection.ofRat model.priorMean)))
              (mul (selection.ofRat model.priorMean) (selection.ofRat model.priorMean)))
            (inverse (mul (selection.ofRat 2) (selection.ofRat model.priorVariance.val))))
          (mul
            (sub
              (mul (sub (selection.ofRat model.observation) mean)
                (sub (selection.ofRat model.observation) mean))
              (mul (selection.ofRat model.observation) (selection.ofRat model.observation)))
            (inverse (mul (selection.ofRat 2) (selection.ofRat model.noiseVariance.val)))))) := by
  unfold elboValue hermiteMean integrand LogDensity.logDensity
  generalize spread guideVariance = root
  generalize logIntegral (mul (mul (selection.ofRat 2) pi)
    (selection.ofRat model.priorVariance.val)) = priorNormalizer
  generalize logIntegral (mul (mul (selection.ofRat 2) pi)
    (selection.ofRat model.noiseVariance.val)) = noiseNormalizer
  generalize logIntegral (mul (mul (selection.ofRat 2) pi)
    (selection.ofRat guideVariance.val)) = guideNormalizer
  real_grind

/-- The ELBO's derivative in the guide's mean is `gradientValue`. -/
@[trust_claim] theorem elboValue_hasDerivative (mean : selection.Carrier) :
    HasDerivative (elboValue model guideVariance) mean (gradientValue model mean) := by
  obtain ⟨slope, moving, same⟩ : ∃ slope, HasDerivative (fun point =>
      add (elboValue model guideVariance zero) (neg (add
        (mul (sub (mul (sub point (selection.ofRat model.priorMean))
              (sub point (selection.ofRat model.priorMean)))
            (mul (selection.ofRat model.priorMean) (selection.ofRat model.priorMean)))
          (inverse (mul (selection.ofRat 2) (selection.ofRat model.priorVariance.val))))
        (mul (sub (mul (sub (selection.ofRat model.observation) point)
              (sub (selection.ofRat model.observation) point))
            (mul (selection.ofRat model.observation) (selection.ofRat model.observation)))
          (inverse (mul (selection.ofRat 2) (selection.ofRat model.noiseVariance.val)))))))
        mean slope ∧
      slope = gradientValue model mean :=
    ⟨_, hasDerivative_add (hasDerivative_const _ mean) (hasDerivative_neg (hasDerivative_add
      (hasDerivative_mul (hasDerivative_sub (hasDerivative_mul
          (hasDerivative_sub (hasDerivative_identity mean) (hasDerivative_const _ mean))
          (hasDerivative_sub (hasDerivative_identity mean) (hasDerivative_const _ mean)))
        (hasDerivative_const _ mean)) (hasDerivative_const _ mean))
      (hasDerivative_mul (hasDerivative_sub (hasDerivative_mul
          (hasDerivative_sub (hasDerivative_const _ mean) (hasDerivative_identity mean))
          (hasDerivative_sub (hasDerivative_const _ mean) (hasDerivative_identity mean)))
        (hasDerivative_const _ mean)) (hasDerivative_const _ mean)))), by
      unfold gradientValue
      real_grind⟩
  rw [← same,
    show elboValue model guideVariance = _ from funext (elboValue_shift model guideVariance)]
  exact moving

/-! ### The gradient by `derive` -/

/-- Every guide mean is valid. -/
def everywhere : (ty% ℝ).denote base → Prop := fun _ => True

/-- The guide's argument needs nothing at any environment: it is a variable and
a literal. -/
theorem guideArgument_admissible (environment : Env base [.real .all]) :
    Admissible .two (guideArgument guideVariance) rfl environment :=
  ⟨trivial, trivial⟩

/-- The objective needs nothing at any environment: every row is total on its
carrier. -/
theorem objective_admissible (environment : Env base [.real .all, .real .all]) :
    Admissible .two (objective model guideVariance) rfl environment := by
  repeat' (first | exact True.intro | refine And.intro ?_ ?_ | intro _)

/-- `derive` answers the forward request about the ELBO in the guide's mean. It
cuts the guide's draw at the Gaussian summary and leaves two premises: the
summary's interchange and the bind's integrability. Both close because the
integrand is a quadratic in the standard draw at every guide mean. -/
@[trust_claim] noncomputable def gradient :
    DirectionalAnswer .real everywhere (elbo model guideVariance) := by
  share_proofs
    derive
    case interchange =>
      exact quadratic_interchange _ (guideArgument guideVariance) (guideEvidence guideVariance)
        (dualGuideEvidence guideVariance) _
        (fun _ _ _ _ => guideArgument_admissible guideVariance _)
        fun curve _ _ _ step =>
          (integrand_quadratic model guideVariance (curve step).1.val).congr fun _ => by
            rw [return_value _ _ (objective model guideVariance) rfl]
            refine Eq.trans ?_ (objective_eval model guideVariance rfl _ (curve step)).symm
            simp only [guideArgument, phrase_eval, Var.get] <;> rfl
    all_goals
      intro curve dualInput related inside
      expose_generated
      exact BindIntegrable.ofGaussianReturn _ (guideArgument guideVariance)
        (guideEvidence guideVariance) (dualGuideEvidence guideVariance)
        (objective model guideVariance) rfl _
        (fun _ _ _ _ => guideArgument_admissible guideVariance _)
        (fun _ _ _ _ _ => objective_admissible model guideVariance _)
        (fun curve _ _ _ step =>
          (integrand_quadratic model guideVariance (curve step).1.val).congr fun _ => by
            rw [objective_eval model guideVariance rfl]
            simp only [guideArgument, phrase_eval, Var.get] <;> rfl)
        curve dualInput related inside

/-- The program has a first-order reading: the one its answer's law denotes. -/
theorem elbo_reading :
    FirstOrderInterpretation Euclidean.real.parameter_context (.real .all)
      (elbo model guideVariance) := by
  obtain ⟨interpretable, _⟩ :=
    (RePPL.Inference.Core.Law.sem_churchLaw_iff _ _).mp (gradient model guideVariance).denotation
  exact ⟨interpretable⟩

/-- The delivered derivative at every guide mean, in direction one, is the
exact ELBO gradient `gradientValue`. -/
@[trust_claim] theorem gradient_derivative (mean : selection.Carrier) :
    (gradient model guideVariance).jet.derivative ⟨Carrier.Stock.Real.realLift mean, trivial⟩
        (Carrier.Stock.Real.realLift one) = gradientValue model mean :=
  HasDerivative.unique
    (hasDirectionalDerivative_line.mp ((gradient model guideVariance).correct
      (elbo_reading model guideVariance) (fun point => elboValue model guideVariance point.val)
      (fun point => elbo_mean model guideVariance (elbo_reading model guideVariance) point.val.val)
      ⟨Carrier.Stock.Real.realLift mean, trivial⟩ (Carrier.Stock.Real.realLift one)))
    (elboValue_hasDerivative model guideVariance mean)

/-- Under every reading of the delivered estimator, its second coordinate at
the guide's mean `m`, in direction one, has the exact ELBO gradient as its
mean. -/
@[trust_claim] theorem gradient_estimates
    (estimator : FirstOrderInterpretation Euclidean.real.estimator_context pair_type
      (gradient model guideVariance).exhibit)
    (mean : selection.Carrier) :
    HasRealIntegral
      (estimator.kernel (Carrier.Stock.Real.realLift one, Carrier.Stock.Real.realLift mean, ()))
      (fun pair => pair.2.val) (gradientValue model mean) := by
  obtain ⟨chosen, laws⟩ := (gradient model guideVariance).realization
  have same : chosen.kernel = estimator.kernel := rfl
  rw [← same, laws ⟨Carrier.Stock.Real.realLift mean, trivial⟩ (Carrier.Stock.Real.realLift one),
    ← gradient_derivative model guideVariance mean]
  exact ((gradient model guideVariance).estimates ⟨Carrier.Stock.Real.realLift mean, trivial⟩
    (Carrier.Stock.Real.realLift one)).tangentMean

/-! ### The intended ELBO from the guide's density answer -/

/-- The guide's density against Lebesgue measure. `derive` delivers it as a pure
value: the Gaussian density at the guide's mean and variance. -/
noncomputable def guideDensity :
    ChurchDensityAnswer Euclidean.real.parameter_context.space Euclidean.real.parameter_context
      (.real .all) id (MeasurableMap.identity _) .prob
      (ch% gaussian (guideArgument guideVariance) : Code [.real .all] .prob (.real .all))
      (Kernel.const _ Carrier.Stock.Real.real.measure) := by
  derive

/-- The guide's delivered density is the Gaussian density `N(m, τ)`. -/
@[trust_claim] theorem guideDensity_eval (latent : (ty% ℝ).denote base)
    (rest : Env base [.real .all]) :
    (guideDensity guideVariance).exhibit.eval (latent, rest) =
      Probability.Analysis.Gaussian.density rest.1.val (selection.ofRat guideVariance.val)
        latent.val := by
  rw [show (guideDensity guideVariance).exhibit =
      gaussianWeightValue gaussianPoint (gaussianCallMean (guideEvidence guideVariance))
        (gaussianCallVariance (guideEvidence guideVariance))
      from rfl,
    gaussianWeightValue_eval, gaussianCallMean_eval, gaussianCallVariance_eval]
  simp only [guideArgument, gaussianPoint, ChurchValue.eval, phrase_eval, Var.get] <;> rfl

/-- The guide's log code exponentiates to the density the guide's density
answer delivers. -/
@[trust_claim] theorem guide_agrees (parameter : Env base [.real .all])
    (latent : (ty% ℝ).denote base) :
    exp ((logGuide guideVariance).eval base rfl (latent, id parameter)).val =
      deliveredDensity (guideDensity guideVariance) parameter latent := by
  unfold deliveredDensity
  refine (congrArg exp (logGuide_eval guideVariance rfl latent.val parameter.1.val)).trans ?_
  rw [guideDensity_eval, logDensity_eq _ _ _ (variance_positive guideVariance)]
  exact exp_log _
    (Probability.Analysis.Gaussian.density_positive _ _ (variance_positive guideVariance) _)

/-- An integral against the line's Lebesgue measure is the integral of the
lifted reading against Lebesgue measure on the carrier. -/
private theorem line_integral {integrand : (ty% ℝ).denote base → selection.Carrier}
    {value : selection.Carrier}
    (integral : HasRealIntegral Carrier.Stock.Real.real.measure integrand value) :
    HasRealIntegral Real.volume (fun latent => integrand (Carrier.Stock.Real.realLift latent))
      value := by
  rw [Carrier.Stock.Real.real_eq_map] at integral
  exact Probability.Inference.Derivative.Continuous.hasRealIntegral_of_map _ _ _ integral

/-- The ELBO program's mean at the guide's mean `m` is the intended ELBO
`∫ (log p(z) + log p(y | z) - log q_m(z)) q_m(z) dz` against Lebesgue measure,
with `q_m` the density the guide's density answer delivers. -/
@[trust_claim] theorem elbo_intended (mean : selection.Carrier) :
    HasRealIntegral Real.volume
      (fun latent =>
        mul
          (sub (logIntegral (modelDensity model (Carrier.Stock.Real.realLift mean, ()) latent))
            (logIntegral (deliveredDensity (guideDensity guideVariance)
              (Carrier.Stock.Real.realLift mean, ()) (Carrier.Stock.Real.realLift latent))))
          (deliveredDensity (guideDensity guideVariance) (Carrier.Stock.Real.realLift mean, ())
            (Carrier.Stock.Real.realLift latent)))
      (elboValue model guideVariance mean) := by
  have intended := RePPL.Inference.ADEV.ELBO.Composition.elbo_of_densities (guideDensity guideVariance)
    (logModel model) (logGuide guideVariance) rfl rfl
    (fun parameter latent => modelDensity model parameter latent.val) (model_agrees model id)
    (guide_agrees guideVariance) (elbo_reading model guideVariance)
    (Carrier.Stock.Real.realLift mean, ())
    (elbo_mean model guideVariance (elbo_reading model guideVariance) mean)
  exact line_integral intended

end Examples.Studies.ELBO.Gaussian
