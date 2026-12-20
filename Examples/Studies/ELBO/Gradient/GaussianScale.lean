module
import RePPL.Ch.Meaning.Memo.Carrier

public import Examples.Studies.ELBO.GaussianScale
public import RePPL.Inference.ADEV.Reverse.Request
meta import Trust.Claim

@[expose] public section

/-! Reverse-mode gradients of the Gaussian ELBO in the guide's mean and log
variance.

A line answer for `GaussianScale.elbo`, whose guide is `N(m, exp ρ)`,
guarantees its covector's mean in `(m, ρ)`, not how its program computes the
covector. The theorems here hold for every line answer, whatever route
delivered it, and under every reading of the delivered program.

In each coordinate the covector has the ELBO's exact partial derivative for
its mean (`covector_mean`), which in the mean is `-(m - μ₀)/v₀ + (y - m)/v`
(`covector_mean_mean`). The forward answer `GaussianScale.gradient` is
its oracle: along each coordinate's axis the forward estimator's tangent has
the same mean (`covector_estimates`). The ELBO's difference quotients along
each axis tend to that mean (`covector_quotients`), and in the mean, where the
ELBO is quadratic, its central difference over every step `h` is exactly `2h`
times it (`covector_difference`).
-/

set_option autoImplicit false

namespace Examples.Studies.ELBO.Gradient.GaussianScale

open RePPL.Ch RePPL.Inference.Density.Laws RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.PAP.Analytic RePPL.Ch.Carrier.PAP.Slope RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Memo.Carrier RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Reverse.Request RePPL.Inference.ADEV.Reverse.Interface
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Analysis Probability.Analysis.Logarithm
open Examples.Studies.ELBO.Models.Gaussian (Model)
open Examples.Studies.ELBO.Gaussian (variance_positive)
open Examples.Studies.ELBO.Models.GaussianScale
open Examples.Studies.ELBO.GaussianScale

variable (model : Model)

/-- The guide's mean, the first coordinate. -/
abbrev meanCoordinate : Fin (Euclidean.product .real .real).dimension := ⟨0, Nat.zero_lt_two⟩

/-- A coordinate's axis, read on the carrier. -/
noncomputable def axisValue (coordinate : Fin (Euclidean.product .real .real).dimension) :
    selection.Carrier × selection.Carrier :=
  ((axis (.product .real .real) coordinate).1.val, (axis (.product .real .real) coordinate).2.val)

/-- The mean's axis moves the mean alone. -/
theorem axis_mean : axisValue meanCoordinate = (one, zero) := rfl

/-- Every line answer's covector has, in each coordinate, the ELBO's exact
derivative along that coordinate's axis for its mean. -/
@[trust_claim] theorem covector_mean
    (answer : LineUnbiasedGradientAnswer (.product .real .real) everywhere (elbo model))
    (reverse : FirstOrderInterpretation (Euclidean.product .real .real).parameter_context
      (covectorResult_firstOrder _) answer.exhibit)
    (parameter : selection.Carrier × selection.Carrier)
    (coordinate : Fin (Euclidean.product .real .real).dimension) :
    HasRealIntegral (reverse.kernel (lift parameter, ()))
      (fun result =>
        (Euclidean.product .real .real).chart (lift parameter)
          (delivered (.product .real .real) (lift parameter) result) coordinate)
      (gradientValue model parameter (axisValue coordinate)) :=
  answer.coordinate_mean (elbo_reading model)
    (fun point => elboValue model (point.1.val, point.2.val))
    (fun point => elbo_mean model (elbo_reading model) (point.val.1.val, point.val.2.val)) reverse
    ⟨lift parameter, trivial⟩ coordinate
    (elboValue_hasDirectionalDerivative model parameter (axisValue coordinate))

/-- In the mean's coordinate the covector's mean is `-(m - μ₀)/v₀ + (y - m)/v`. -/
@[trust_claim] theorem covector_mean_mean
    (answer : LineUnbiasedGradientAnswer (.product .real .real) everywhere (elbo model))
    (reverse : FirstOrderInterpretation (Euclidean.product .real .real).parameter_context
      (covectorResult_firstOrder _) answer.exhibit)
    (parameter : selection.Carrier × selection.Carrier) :
    HasRealIntegral (reverse.kernel (lift parameter, ()))
      (fun result =>
        (Euclidean.product .real .real).chart (lift parameter)
          (delivered (.product .real .real) (lift parameter) result) meanCoordinate)
      (add
        (neg (div (sub parameter.1 (selection.ofRat model.priorMean))
          (selection.ofRat model.priorVariance.val)))
        (div (sub (selection.ofRat model.observation) parameter.1)
          (selection.ofRat model.noiseVariance.val))) := by
  have read := covector_mean model answer reverse parameter meanCoordinate
  rw [axis_mean] at read
  simpa only [gradientValue, one_mul, zero_mul, add_zero] using read

/-- Against the forward estimates: in each coordinate, the covector and the
forward answer's estimator along the coordinate's axis have one mean, the
ELBO's exact derivative along it. -/
@[trust_claim] theorem covector_estimates
    (answer : LineUnbiasedGradientAnswer (.product .real .real) everywhere (elbo model))
    (reverse : FirstOrderInterpretation (Euclidean.product .real .real).parameter_context
      (covectorResult_firstOrder _) answer.exhibit)
    (estimator : FirstOrderInterpretation (Euclidean.product .real .real).estimator_context
      pair_type (gradient model).exhibit)
    (parameter : selection.Carrier × selection.Carrier)
    (coordinate : Fin (Euclidean.product .real .real).dimension) :
    HasRealIntegral (reverse.kernel (lift parameter, ()))
        (fun result =>
          (Euclidean.product .real .real).chart (lift parameter)
            (delivered (.product .real .real) (lift parameter) result) coordinate)
        (gradientValue model parameter (axisValue coordinate)) ∧
      HasRealIntegral
        (estimator.kernel (axis (.product .real .real) coordinate, lift parameter, ()))
        (fun pair => pair.2.val) (gradientValue model parameter (axisValue coordinate)) :=
  ⟨covector_mean model answer reverse parameter coordinate,
    gradient_estimates model estimator parameter (axisValue coordinate)⟩

/-- Against difference quotients: in each coordinate, the ELBO's difference
quotients along the coordinate's axis tend to the covector's mean. -/
@[trust_claim] theorem covector_quotients
    (answer : LineUnbiasedGradientAnswer (.product .real .real) everywhere (elbo model))
    (reverse : FirstOrderInterpretation (Euclidean.product .real .real).parameter_context
      (covectorResult_firstOrder _) answer.exhibit)
    (parameter : selection.Carrier × selection.Carrier)
    (coordinate : Fin (Euclidean.product .real .real).dimension) :
    ∃ slope,
      HasRealIntegral (reverse.kernel (lift parameter, ()))
          (fun result =>
            (Euclidean.product .real .real).chart (lift parameter)
              (delivered (.product .real .real) (lift parameter) result) coordinate)
          slope ∧
        HasDirectionalDerivative (fun point => elboValue model (point.1.val, point.2.val))
          ((Euclidean.product .real .real).line (lift parameter)
            (axis (.product .real .real) coordinate))
          slope :=
  ⟨_, covector_mean model answer reverse parameter coordinate,
    elboValue_hasDirectionalDerivative model parameter (axisValue coordinate)⟩

/-- The ELBO is quadratic in the guide's mean, so over every step `h` its
central difference in the mean is `2h` times its derivative there. -/
theorem central_difference (parameter : selection.Carrier × selection.Carrier)
    (step : selection.Carrier) :
    sub (elboValue model (add parameter.1 step, parameter.2))
        (elboValue model (sub parameter.1 step, parameter.2)) =
      mul (add step step)
        (add
          (neg (div (sub parameter.1 (selection.ofRat model.priorMean))
            (selection.ofRat model.priorVariance.val)))
          (div (sub (selection.ofRat model.observation) parameter.1)
            (selection.ofRat model.noiseVariance.val))) := by
  have priorNonzero : selection.ofRat model.priorVariance.val ≠ zero := fun vanished =>
    lt_irrefl zero (vanished ▸ variance_positive model.priorVariance)
  have noiseNonzero : selection.ofRat model.noiseVariance.val ≠ zero := fun vanished =>
    lt_irrefl zero (vanished ▸ variance_positive model.noiseVariance)
  rw [elboValue_eq, elboValue_eq]
  unfold closedForm
  dsimp only
  simp only [div_eq_mul_inverse, inverse_mul ofRat_two_nonzero priorNonzero,
    inverse_mul ofRat_two_nonzero noiseNonzero]
  generalize offset model = base
  generalize exp parameter.2 = rate
  real_grind

/-- Against finite differences in the mean: over every step `h`, the ELBO's
central difference in the mean is `2h` times the covector's mean there. -/
@[trust_claim] theorem covector_difference
    (answer : LineUnbiasedGradientAnswer (.product .real .real) everywhere (elbo model))
    (reverse : FirstOrderInterpretation (Euclidean.product .real .real).parameter_context
      (covectorResult_firstOrder _) answer.exhibit)
    (parameter : selection.Carrier × selection.Carrier) (step : selection.Carrier) :
    ∃ slope,
      HasRealIntegral (reverse.kernel (lift parameter, ()))
          (fun result =>
            (Euclidean.product .real .real).chart (lift parameter)
              (delivered (.product .real .real) (lift parameter) result) meanCoordinate)
          slope ∧
        sub (elboValue model (add parameter.1 step, parameter.2))
            (elboValue model (sub parameter.1 step, parameter.2)) = mul (add step step) slope :=
  ⟨_, covector_mean_mean model answer reverse parameter, central_difference model parameter step⟩

end Examples.Studies.ELBO.Gradient.GaussianScale
