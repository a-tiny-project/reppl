module
import RePPL.Inference.Derive.ADEV
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.ELBO.Models

public import Examples.Studies.ELBO.Gaussian
public import RePPL.Inference.ADEV.Expose
meta import Trust.Claim
import RePPL.Meta.ShareProofs

@[expose] public section

/-! The ELBO of the conjugate Gaussian model under a Gaussian guide whose mean
and variance both move.

The model is `Gaussian`'s, with log density `logModel`. The guide is
`N(m, exp ρ)` at the parameter `(m, ρ)`. The log variance `ρ` ranges over the
reals, so the parameter is a point of the plane in its identity encoding.
`elbo` draws the latent from the guide and returns
`log p(z) + log p(y | z) - log q_{m,ρ}(z)`. Its mean at `(m, ρ)` is the ELBO
`-((m - μ₀)² + e^ρ)/(2v₀) - ((y - m)² + e^ρ)/(2v) + ρ/2` plus a constant.

`gradient` is `derive`'s answer to the forward request in `(m, ρ)`. It leaves
the premises `Gaussian.gradient` leaves, and they close the same way: at every
parameter the integrand is a quadratic in the standard draw, now at a moving
variance. `gradient_derivative` proves that the delivered derivative in the
direction `(dm, dρ)` is
`dm · (-(m - μ₀)/v₀ + (y - m)/v) + dρ · (1/2 - e^ρ/(2v₀) - e^ρ/(2v))`, which
vanishes in every direction exactly at the posterior's mean and variance.
-/

set_option autoImplicit false

namespace Examples.Studies.ELBO.GaussianScale

open Examples.Studies.ELBO.Models.GaussianScale
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Admissibility
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Analysis Probability.Analysis.Logarithm
open RePPL.Distributions.Normal RePPL.Distributions.Normal.LogDensity
open RePPL.Inference.ADEV.Distributions.Normal RePPL.Distributions.Normal RePPL.Inference.ADEV.Distributions.Normal.Quadratic
open RePPL.Distributions.Normal.Polar.Proposal (parameterOrder)
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)
open Examples.Studies.ELBO.Models.Gaussian (Model logModel)
open Examples.Studies.ELBO.Gaussian (logModel_eval variance_positive)

/-- Every guide parameter is valid. -/
def everywhere : (ty% ℝ × ℝ).denote base → Prop := fun _ => True

variable (model : Model)

/-- A parameter `(m, ρ)` of the carrier as a point of the plane. -/
noncomputable def lift (parameter : selection.Carrier × selection.Carrier) :
    (ty% ℝ × ℝ).denote base :=
  (Carrier.Stock.Real.realLift parameter.1, Carrier.Stock.Real.realLift parameter.2)

/-- The ELBO's integrand as a real function of the parameter and the latent. -/
noncomputable def integrand (parameter : selection.Carrier × selection.Carrier)
    (latent : selection.Carrier) : selection.Carrier :=
  sub
    (add
      (LogDensity.logDensity latent (selection.ofRat model.priorMean)
        (selection.ofRat model.priorVariance.val))
      (LogDensity.logDensity (selection.ofRat model.observation) latent
        (selection.ofRat model.noiseVariance.val)))
    (LogDensity.logDensity latent parameter.1 (exp parameter.2))

/-- The guide's log code computes `log q_{m,ρ}(z)` at the latent and the
parameter. -/
@[trust_claim] theorem logGuide_eval (pure : Pure logGuide) (latent : selection.Carrier)
    (parameter : selection.Carrier × selection.Carrier) :
    (logGuide.eval base pure (Carrier.Stock.Real.realLift latent, lift parameter, ())).val =
      LogDensity.logDensity latent parameter.1 (exp parameter.2) := by
  dsimp only [logGuide] at pure ⊢
  simp only [phrase_eval, UnaryOp.eval, BinaryOp.eval, Var.get]
  exact log_quotient _ _
    (mul_positive (mul_positive ofRat_two_positive pi_positive) (exp_positive _))

/-- The objective's code computes the integrand. -/
@[trust_claim] theorem objective_eval (pure : Pure (objective model)) (latent : (ty% ℝ).denote base)
    (input : Env base [ty% ℝ × ℝ]) :
    ((objective model).eval base pure (latent, input)).val =
      integrand model (input.1.1.val, input.1.2.val) latent.val := by
  unfold integrand
  rw [← logModel_eval model (context := [ty% ℝ × ℝ]) rfl latent.val input,
    ← logGuide_eval rfl latent.val (input.1.1.val, input.1.2.val)]
  simp only [objective, phrase_eval] <;> rfl

/-- The guide's standard deviation `√(exp ρ)`. -/
noncomputable def spread (logVariance : selection.Carrier) : selection.Carrier :=
  (Probability.Analysis.sqrt (NNReal.ofReal (exp logVariance))).val

/-- At the guide's affine draw `m + √(exp ρ) · ε`, the integrand is a quadratic
in the standard draw `ε`: each log density's point less its mean is affine in
it, and every variance stays put as the draw moves. -/
@[trust_claim] theorem integrand_quadratic (parameter : selection.Carrier × selection.Carrier) :
    Quadratic fun draw =>
      integrand model parameter (add parameter.1 (mul (spread parameter.2) draw)) := by
  unfold integrand
  refine Quadratic.difference
    (Quadratic.sum (Quadratic.logDensity _ ?_) (Quadratic.logDensity _ ?_))
    (Quadratic.logDensity _ ?_)
  · exact ⟨sub parameter.1 (selection.ofRat model.priorMean), spread parameter.2, fun draw => by
      dsimp only
      real_grind⟩
  · exact ⟨sub (selection.ofRat model.observation) parameter.1, neg (spread parameter.2),
      fun draw => by
        dsimp only
        real_grind⟩
  · exact ⟨zero, spread parameter.2, fun draw => by
      dsimp only
      real_grind⟩

/-! ### The ELBO and its gradient in closed form -/

/-- The ELBO at the parameter `(m, ρ)`: the two-point rule of the integrand at
the guide's affine draw, which is the integrand's mean under the guide because
the integrand is a quadratic in the standard draw. -/
noncomputable def elboValue (parameter : selection.Carrier × selection.Carrier) :
    selection.Carrier :=
  hermiteMean fun draw =>
    integrand model parameter (add parameter.1 (mul (spread parameter.2) draw))

/-- The ELBO's part that moves with neither coordinate:
`1/2 + log(2π)/2 - log(2π v₀)/2 - log(2π v)/2`. -/
noncomputable def offset : selection.Carrier :=
  sub
    (sub
      (add (div one (selection.ofRat 2))
        (div (logIntegral (mul (selection.ofRat 2) pi)) (selection.ofRat 2)))
      (div
        (logIntegral (mul (mul (selection.ofRat 2) pi) (selection.ofRat model.priorVariance.val)))
        (selection.ofRat 2)))
    (div (logIntegral (mul (mul (selection.ofRat 2) pi) (selection.ofRat model.noiseVariance.val)))
      (selection.ofRat 2))

/-- The ELBO in closed form at `(m, ρ)`:
`-((m - μ₀)² + e^ρ)/(2v₀) - ((y - m)² + e^ρ)/(2v) + ρ/2` plus `offset`. -/
noncomputable def closedForm (parameter : selection.Carrier × selection.Carrier) :
    selection.Carrier :=
  add (offset model)
    (add
      (neg (add
        (mul
          (add
            (mul (sub parameter.1 (selection.ofRat model.priorMean))
              (sub parameter.1 (selection.ofRat model.priorMean)))
            (exp parameter.2))
          (inverse (mul (selection.ofRat 2) (selection.ofRat model.priorVariance.val))))
        (mul
          (add
            (mul (sub (selection.ofRat model.observation) parameter.1)
              (sub (selection.ofRat model.observation) parameter.1))
            (exp parameter.2))
          (inverse (mul (selection.ofRat 2) (selection.ofRat model.noiseVariance.val))))))
      (mul parameter.2 (inverse (selection.ofRat 2))))

/-- At the guide's own affine draw, its log density reads only the standard
draw and the log variance: `-ε²/2 - (log(2π) + ρ)/2`. -/
theorem guide_logDensity (mean logVariance draw : selection.Carrier) :
    LogDensity.logDensity (add mean (mul (spread logVariance) draw)) mean (exp logVariance) =
      sub (neg (div (mul draw draw) (selection.ofRat 2)))
        (div (add (logIntegral (mul (selection.ofRat 2) pi)) logVariance) (selection.ofRat 2)) := by
  have nonzero : exp logVariance ≠ zero := fun vanished =>
    lt_irrefl zero (vanished ▸ exp_positive logVariance)
  have square : mul (spread logVariance) (spread logVariance) = exp logVariance :=
    sqrt_mul_sqrt _ (exp_positive logVariance)
  have normalizer : logIntegral (mul (mul (selection.ofRat 2) pi) (exp logVariance)) =
      add (logIntegral (mul (selection.ofRat 2) pi)) logVariance := by
    rw [log_mul _ _ (mul_positive ofRat_two_positive pi_positive) (exp_positive logVariance),
      log_exp]
  have ratio : div
        (mul (sub (add mean (mul (spread logVariance) draw)) mean)
          (sub (add mean (mul (spread logVariance) draw)) mean))
        (mul (selection.ofRat 2) (exp logVariance)) = div (mul draw draw) (selection.ofRat 2) := by
    have cancel := mul_inverse_cancel nonzero
    rw [div_eq_mul_inverse, div_eq_mul_inverse, inverse_mul ofRat_two_nonzero nonzero]
    generalize spread logVariance = root at square ⊢
    generalize inverse (exp logVariance) = reciprocal at cancel ⊢
    generalize exp logVariance = rate at square cancel ⊢
    subst square
    generalize inverse (selection.ofRat 2) = half
    real_grind
  unfold LogDensity.logDensity
  rw [ratio, normalizer]

/-- The ELBO is its closed form. -/
theorem elboValue_eq (parameter : selection.Carrier × selection.Carrier) :
    elboValue model parameter = closedForm model parameter := by
  obtain ⟨mean, logVariance⟩ := parameter
  have square : mul (spread logVariance) (spread logVariance) = exp logVariance :=
    sqrt_mul_sqrt _ (exp_positive logVariance)
  unfold elboValue hermiteMean integrand
  dsimp only
  rw [guide_logDensity, guide_logDensity]
  unfold closedForm offset LogDensity.logDensity
  simp only [div_eq_mul_inverse]
  generalize logIntegral (mul (selection.ofRat 2) pi) = circle
  generalize logIntegral (mul (mul (selection.ofRat 2) pi)
    (selection.ofRat model.priorVariance.val)) = priorNormalizer
  generalize logIntegral (mul (mul (selection.ofRat 2) pi)
    (selection.ofRat model.noiseVariance.val)) = noiseNormalizer
  generalize inverse (mul (selection.ofRat 2) (selection.ofRat model.priorVariance.val)) = priorScale
  generalize inverse (mul (selection.ofRat 2) (selection.ofRat model.noiseVariance.val)) = noiseScale
  generalize spread logVariance = root at square ⊢
  generalize exp logVariance = rate at square ⊢
  subst square
  real_grind

/-- The ELBO's derivative in the direction `(dm, dρ)` at `(m, ρ)`:
`dm · (-(m - μ₀)/v₀ + (y - m)/v) + dρ · (1/2 - e^ρ/(2v₀) - e^ρ/(2v))`. -/
noncomputable def gradientValue (parameter direction : selection.Carrier × selection.Carrier) :
    selection.Carrier :=
  add
    (mul direction.1
      (add
        (neg (div (sub parameter.1 (selection.ofRat model.priorMean))
          (selection.ofRat model.priorVariance.val)))
        (div (sub (selection.ofRat model.observation) parameter.1)
          (selection.ofRat model.noiseVariance.val))))
    (mul direction.2
      (sub (div one (selection.ofRat 2))
        (add
          (div (exp parameter.2)
            (mul (selection.ofRat 2) (selection.ofRat model.priorVariance.val)))
          (div (exp parameter.2)
            (mul (selection.ofRat 2) (selection.ofRat model.noiseVariance.val))))))

/-- Along every line through `(m, ρ)`, the ELBO's derivative is
`gradientValue`. -/
@[trust_claim] theorem elboValue_hasDirectionalDerivative
    (parameter direction : selection.Carrier × selection.Carrier) :
    HasDirectionalDerivative (fun point => elboValue model (point.1.val, point.2.val))
      ((Euclidean.product .real .real).line (lift parameter) (lift direction))
      (gradientValue model parameter direction) := by
  obtain ⟨mean, logVariance⟩ := parameter
  obtain ⟨meanStep, logVarianceStep⟩ := direction
  have priorNonzero : selection.ofRat model.priorVariance.val ≠ zero := fun vanished =>
    lt_irrefl zero (vanished ▸ variance_positive model.priorVariance)
  have noiseNonzero : selection.ofRat model.noiseVariance.val ≠ zero := fun vanished =>
    lt_irrefl zero (vanished ▸ variance_positive model.noiseVariance)
  have meanMoves : HasDerivative (fun step => add mean (mul meanStep step)) zero
      (add zero (add (mul zero zero) (mul meanStep one))) :=
    hasDerivative_add (hasDerivative_const _ zero)
      (hasDerivative_mul (hasDerivative_const _ zero) (hasDerivative_identity zero))
  have logVarianceMoves : HasDerivative (fun step => add logVariance (mul logVarianceStep step))
      zero (add zero (add (mul zero zero) (mul logVarianceStep one))) :=
    hasDerivative_add (hasDerivative_const _ zero)
      (hasDerivative_mul (hasDerivative_const _ zero) (hasDerivative_identity zero))
  have rateMoves := hasDerivative_comp
    (inner := fun step => add logVariance (mul logVarianceStep step)) (hasDerivative_exp _)
    logVarianceMoves
  obtain ⟨slope, moving, same⟩ : ∃ slope, HasDerivative (fun step => closedForm model
      (add mean (mul meanStep step), add logVariance (mul logVarianceStep step))) zero slope ∧
      slope = gradientValue model (mean, logVariance) (meanStep, logVarianceStep) :=
    ⟨_, hasDerivative_add (hasDerivative_const _ zero) (hasDerivative_add (hasDerivative_neg
      (hasDerivative_add
        (hasDerivative_mul (hasDerivative_add (hasDerivative_mul
            (hasDerivative_sub meanMoves (hasDerivative_const _ zero))
            (hasDerivative_sub meanMoves (hasDerivative_const _ zero))) rateMoves)
          (hasDerivative_const _ zero))
        (hasDerivative_mul (hasDerivative_add (hasDerivative_mul
            (hasDerivative_sub (hasDerivative_const _ zero) meanMoves)
            (hasDerivative_sub (hasDerivative_const _ zero) meanMoves)) rateMoves)
          (hasDerivative_const _ zero))))
      (hasDerivative_mul logVarianceMoves (hasDerivative_const _ zero))), by
      unfold gradientValue
      dsimp only
      simp only [mul_zero, add_zero, div_eq_mul_inverse,
        inverse_mul ofRat_two_nonzero priorNonzero, inverse_mul ofRat_two_nonzero noiseNonzero]
      real_grind⟩
  show HasDerivative
    (fun step =>
      elboValue model (add mean (mul meanStep step), add logVariance (mul logVarianceStep step)))
    zero _
  rw [show elboValue model = closedForm model from funext (elboValue_eq model), ← same]
  exact moving

/-! ### The gradient by `derive` -/

/-- The guide's argument is pure and measurable. -/
def guideEvidence :
    ValueEvidence (Euclidean.product .real .real).parameter_context parameterOrder guideArgument :=
  ⟨rfl, Evidence.valueMeasurable _ _ _ rfl⟩

/-- The guide argument's dual is pure and measurable. -/
def dualGuideEvidence :
    ValueEvidence (dual_firstOrderContext (Euclidean.product .real .real).parameter_context)
      (dual_firstOrder parameterOrder) (dualValue guideArgument) :=
  ⟨rfl, Evidence.valueMeasurable _ _ _ rfl⟩

/-- The program is the guide's call followed by the integrand, with the call's
substitution written out at the family's `parameterType`, as the Gaussian
return laws state it. -/
@[trust_claim] theorem elbo_site :
    elbo model =
      .bind
        (RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian.subst
          (Assignment.cons (bound := RePPL.Distributions.Normal.Polar.Proposal.parameterType)
            guideArgument Assignment.nil).substitution)
        (.ret (objective model)) :=
  rfl

/-- At every reading of the program, its mean at the parameter `(m, ρ)` is the
ELBO there. The program equality `elbo_site` transfers the Gaussian return
law through kernel congruence. -/
@[trust_claim] theorem elbo_mean
    (reading : FirstOrderInterpretation (Euclidean.product .real .real).parameter_context
      (.real .all) (elbo model))
    (parameter : selection.Carrier × selection.Carrier) :
    HasRealIntegral (reading.kernel (lift parameter, ())) (fun sample => sample.val)
      (elboValue model parameter) := by
  exact_kernel (return_integral (Euclidean.product .real .real).parameter_context guideArgument
    guideEvidence (objective model) rfl (lift parameter, ())
    ((integrand_quadratic model parameter).integral.congr fun _ => by
      rw [objective_eval model rfl]
      simp only [guideArgument, phrase_eval, Var.get] <;> rfl)) using (elbo_site model)

/-- The guide's argument needs nothing at any environment. -/
theorem guideArgument_admissible (environment : Env base [ty% ℝ × ℝ]) :
    Admissible .two guideArgument rfl environment := by
  repeat' (first | exact True.intro | refine And.intro ?_ ?_ | intro _)

/-- The objective needs nothing at any environment: every row is total on its
carrier. -/
theorem objective_admissible (environment : Env base [ty% ℝ, ty% ℝ × ℝ]) :
    Admissible .two (objective model) rfl environment := by
  repeat' (first | exact True.intro | refine And.intro ?_ ?_ | intro _)

/-- `derive` answers the forward request about the ELBO in the guide's mean and
log variance. It cuts the guide's draw at the Gaussian summary and leaves the
summary's interchange and the bind's integrability. Both close because the
integrand is a quadratic in the standard draw at every parameter. -/
@[trust_claim] noncomputable def gradient :
    DirectionalAnswer (.product .real .real) everywhere (elbo model) := by
  share_proofs
    derive
    case interchange =>
      exact quadratic_interchange _ guideArgument guideEvidence dualGuideEvidence _
        (fun _ _ _ _ => guideArgument_admissible _)
        fun curve _ _ _ step =>
          (integrand_quadratic model ((curve step).1.1.val, (curve step).1.2.val)).congr fun _ => by
            rw [return_value _ _ (objective model) rfl]
            refine Eq.trans ?_ (objective_eval model rfl _ (curve step)).symm
            simp only [guideArgument, phrase_eval, Var.get] <;> rfl
    all_goals
      intro curve dualInput related inside
      expose_generated
      exact BindIntegrable.ofGaussianReturn _ guideArgument guideEvidence dualGuideEvidence
        (objective model) rfl _
        (fun _ _ _ _ => guideArgument_admissible _) (fun _ _ _ _ _ => objective_admissible model _)
        (fun curve _ _ _ step =>
          (integrand_quadratic model ((curve step).1.1.val, (curve step).1.2.val)).congr fun _ => by
            rw [objective_eval model rfl]
            simp only [guideArgument, phrase_eval, Var.get] <;> rfl)
        curve dualInput related inside

/-- The program has a first-order reading: the one its answer's law denotes. -/
theorem elbo_reading :
    FirstOrderInterpretation (Euclidean.product .real .real).parameter_context (.real .all)
      (elbo model) := by
  obtain ⟨interpretable, _⟩ := (RePPL.Inference.Core.Law.sem_churchLaw_iff _ _).mp (gradient model).denotation
  exact ⟨interpretable⟩

/-- The delivered derivative at every parameter, in every direction, is the
exact ELBO derivative `gradientValue`. -/
@[trust_claim] theorem gradient_derivative
    (parameter direction : selection.Carrier × selection.Carrier) :
    (gradient model).jet.derivative ⟨lift parameter, trivial⟩ (lift direction) =
      gradientValue model parameter direction :=
  HasDerivative.unique
    ((gradient model).correct (elbo_reading model)
      (fun point => elboValue model (point.1.val, point.2.val))
      (fun point => elbo_mean model (elbo_reading model) (point.val.1.val, point.val.2.val))
      ⟨lift parameter, trivial⟩ (lift direction))
    (elboValue_hasDirectionalDerivative model parameter direction)

/-- Under every reading of the delivered estimator, its second coordinate at
the parameter `(m, ρ)` and the direction `(dm, dρ)` has the exact directional
derivative as its mean. -/
@[trust_claim] theorem gradient_estimates
    (estimator : FirstOrderInterpretation (Euclidean.product .real .real).estimator_context
      pair_type (gradient model).exhibit)
    (parameter direction : selection.Carrier × selection.Carrier) :
    HasRealIntegral (estimator.kernel (lift direction, lift parameter, ())) (fun pair => pair.2.val)
      (gradientValue model parameter direction) := by
  obtain ⟨chosen, laws⟩ := (gradient model).realization
  have same : chosen.kernel = estimator.kernel := rfl
  rw [← same, laws ⟨lift parameter, trivial⟩ (lift direction),
    ← gradient_derivative model parameter direction]
  exact ((gradient model).estimates ⟨lift parameter, trivial⟩ (lift direction)).tangentMean

end Examples.Studies.ELBO.GaussianScale
