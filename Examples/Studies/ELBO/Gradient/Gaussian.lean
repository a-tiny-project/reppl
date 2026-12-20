module
import RePPL.Ch.Meaning.Memo.Carrier

public import Examples.Studies.ELBO.Gaussian
public import RePPL.Inference.ADEV.Reverse.Request
meta import Trust.Claim

@[expose] public section

/-! Reverse-mode gradients of the conjugate Gaussian ELBO.

A line answer for `Gaussian.elbo` guarantees its covector's mean in the
guide's mean `m`, not how its program computes the covector. The theorems here
hold for every line answer, whatever route delivered it, and under every
reading of the delivered program.

The covector has the exact gradient `(m* - m)/s²` for its mean at every guide
mean (`covector_mean`). The forward answer `Gaussian.gradient` is its oracle:
the forward estimator's tangent in direction one has that mean too
(`covector_estimates`). The ELBO's difference quotients at `m` tend to that
mean (`covector_quotients`). The ELBO is quadratic in `m`, so over every step
`h` its central difference is `2h` times the gradient, exactly
(`central_difference`), and the covector's mean is that difference's slope
(`covector_difference`).
-/

set_option autoImplicit false

namespace Examples.Studies.ELBO.Gradient.Gaussian

open RePPL.Ch RePPL.Ch.Syntax.Type.Domain RePPL.Inference.Density.Laws RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.PAP.Analytic RePPL.Ch.Carrier.PAP.Slope RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Memo.Carrier RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Reverse.Request RePPL.Inference.ADEV.Reverse.Interface
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Examples.Studies.ELBO.Models.Gaussian
open Examples.Studies.ELBO.Gaussian

variable (model : Model) (guideVariance : RatIn .positive)

/-- Every line answer's covector has the exact ELBO gradient
`-(m - μ₀)/v₀ + (y - m)/v` for its mean, at every guide mean `m`. -/
@[trust_claim] theorem covector_mean
    (answer : LineUnbiasedGradientAnswer .real everywhere (elbo model guideVariance))
    (reverse : FirstOrderInterpretation Euclidean.real.parameter_context
      (covectorResult_firstOrder (.real .all)) answer.exhibit)
    (mean : selection.Carrier) (coordinate : Fin Euclidean.real.dimension) :
    HasRealIntegral (reverse.kernel (Carrier.Stock.Real.realLift mean, ()))
      (fun result =>
        Euclidean.real.chart (Carrier.Stock.Real.realLift mean)
          (delivered Euclidean.real (Carrier.Stock.Real.realLift mean) result) coordinate)
      (gradientValue model mean) := by
  have moves := hasDirectionalDerivative_line.mpr (elboValue_hasDerivative model guideVariance mean)
  exact answer.coordinate_mean (elbo_reading model guideVariance)
    (fun point => elboValue model guideVariance point.val)
    (fun point => elbo_mean model guideVariance (elbo_reading model guideVariance) point.val.val)
    reverse ⟨Carrier.Stock.Real.realLift mean, trivial⟩ coordinate
    (by rw [axis_real coordinate]; exact moves)

/-- Against the forward estimates: the covector and the forward answer's
estimator along the axis have one mean, the exact gradient. -/
@[trust_claim] theorem covector_estimates
    (answer : LineUnbiasedGradientAnswer .real everywhere (elbo model guideVariance))
    (reverse : FirstOrderInterpretation Euclidean.real.parameter_context
      (covectorResult_firstOrder (.real .all)) answer.exhibit)
    (estimator : FirstOrderInterpretation Euclidean.real.estimator_context pair_type
      (gradient model guideVariance).exhibit)
    (mean : selection.Carrier) (coordinate : Fin Euclidean.real.dimension) :
    HasRealIntegral (reverse.kernel (Carrier.Stock.Real.realLift mean, ()))
        (fun result =>
          Euclidean.real.chart (Carrier.Stock.Real.realLift mean)
            (delivered Euclidean.real (Carrier.Stock.Real.realLift mean) result) coordinate)
        (gradientValue model mean) ∧
      HasRealIntegral
        (estimator.kernel (axis Euclidean.real coordinate, Carrier.Stock.Real.realLift mean, ()))
        (fun pair => pair.2.val) (gradientValue model mean) := by
  rw [axis_real coordinate]
  exact ⟨covector_mean model guideVariance answer reverse mean coordinate,
    gradient_estimates model guideVariance estimator mean⟩

/-- Against difference quotients: the ELBO's difference quotients at `m` tend
to the covector's mean. -/
@[trust_claim] theorem covector_quotients
    (answer : LineUnbiasedGradientAnswer .real everywhere (elbo model guideVariance))
    (reverse : FirstOrderInterpretation Euclidean.real.parameter_context
      (covectorResult_firstOrder (.real .all)) answer.exhibit)
    (mean : selection.Carrier) (coordinate : Fin Euclidean.real.dimension) :
    ∃ slope,
      HasRealIntegral (reverse.kernel (Carrier.Stock.Real.realLift mean, ()))
          (fun result =>
            Euclidean.real.chart (Carrier.Stock.Real.realLift mean)
              (delivered Euclidean.real (Carrier.Stock.Real.realLift mean) result) coordinate)
          slope ∧ HasDerivative (elboValue model guideVariance) mean slope :=
  ⟨_, covector_mean model guideVariance answer reverse mean coordinate,
    elboValue_hasDerivative model guideVariance mean⟩

/-- The ELBO is quadratic in the guide's mean, so over every step `h` its
central difference is `2h` times the gradient. -/
theorem central_difference (mean step : selection.Carrier) :
    sub (elboValue model guideVariance (add mean step))
        (elboValue model guideVariance (sub mean step)) =
      mul (add step step) (gradientValue model mean) := by
  have priorNonzero : selection.ofRat model.priorVariance.val ≠ zero := fun vanished =>
    lt_irrefl zero (vanished ▸ variance_positive model.priorVariance)
  have noiseNonzero : selection.ofRat model.noiseVariance.val ≠ zero := fun vanished =>
    lt_irrefl zero (vanished ▸ variance_positive model.noiseVariance)
  rw [elboValue_shift model guideVariance (add mean step),
    elboValue_shift model guideVariance (sub mean step)]
  unfold gradientValue
  simp only [div_eq_mul_inverse, inverse_mul ofRat_two_nonzero priorNonzero,
    inverse_mul ofRat_two_nonzero noiseNonzero]
  generalize elboValue model guideVariance zero = origin
  real_grind

/-- Against finite differences: over every step `h`, the ELBO's central
difference is `2h` times the covector's mean. -/
@[trust_claim] theorem covector_difference
    (answer : LineUnbiasedGradientAnswer .real everywhere (elbo model guideVariance))
    (reverse : FirstOrderInterpretation Euclidean.real.parameter_context
      (covectorResult_firstOrder (.real .all)) answer.exhibit)
    (mean step : selection.Carrier) (coordinate : Fin Euclidean.real.dimension) :
    ∃ slope,
      HasRealIntegral (reverse.kernel (Carrier.Stock.Real.realLift mean, ()))
          (fun result =>
            Euclidean.real.chart (Carrier.Stock.Real.realLift mean)
              (delivered Euclidean.real (Carrier.Stock.Real.realLift mean) result) coordinate)
          slope ∧
        sub (elboValue model guideVariance (add mean step))
            (elboValue model guideVariance (sub mean step)) = mul (add step step) slope :=
  ⟨_, covector_mean model guideVariance answer reverse mean coordinate,
    central_difference model guideVariance mean step⟩

end Examples.Studies.ELBO.Gradient.Gaussian
