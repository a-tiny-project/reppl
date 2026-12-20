module
import RePPL.Ch.Meaning.Memo.Carrier

public import Examples.Studies.ELBO.Mixture
public import RePPL.Inference.ADEV.Reverse.Request
meta import Trust.Claim

@[expose] public section

/-! Reverse-mode gradients of the two-lane mixture's ELBO.

A line answer for `Mixture.elbo` guarantees its covector's mean in the
guide's log odds `θ`, not how its program computes the covector. The theorems
here hold for every line answer, whatever route delivered it, and under every
reading of the delivered program.

The draw is discrete. A route that samples the lane carries no gradient along
a path through the draw, so its covector needs the guide's score. A route that
enumerates both lanes differentiates the finite expectation instead. Every
line answer's covector has the exact gradient `q₀ q₁ (J₁ - J₀ - θ)` for its
mean (`covector_mean`). The forward answer `Mixture.gradient` is its oracle:
the forward estimator's tangent in direction one has that mean too
(`covector_estimates`). The ELBO's difference quotients tend to the covector's
mean (`covector_quotients`).
-/

set_option autoImplicit false

namespace Examples.Studies.ELBO.Gradient.Mixture

open RePPL.Ch RePPL.Inference.Density.Laws RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Law.Function RePPL.Ch.Carrier.Law.Giry RePPL.Ch.Carrier.PAP.Analytic RePPL.Ch.Carrier.PAP.Slope RePPL.Ch.Carrier.Presentation RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Uniform RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Measurable.Substitution RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Memo.Carrier RePPL.Ch.Meaning.Space.Keys RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Syntax.FirstOrder RePPL.Ch.Syntax.FirstOrderDecision RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Reverse.Request RePPL.Inference.ADEV.Reverse.Interface
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Examples.Studies.ELBO.Models.Mixture
open Examples.Studies.ELBO.Mixture

variable (c : Constants)

/-- Every line answer's covector has the exact ELBO gradient
`q₀ q₁ (J₁ - J₀ - θ)` for its mean, at every log odds `θ`. -/
@[trust_claim] theorem covector_mean (answer : LineUnbiasedGradientAnswer .real everywhere (elbo c))
    (reverse : FirstOrderInterpretation Euclidean.real.parameter_context
      (covectorResult_firstOrder (.real .all)) answer.exhibit)
    (odds : selection.Carrier) (coordinate : Fin Euclidean.real.dimension) :
    HasRealIntegral (reverse.kernel (Carrier.Stock.Real.realLift odds, ()))
      (fun result =>
        Euclidean.real.chart (Carrier.Stock.Real.realLift odds)
          (delivered Euclidean.real (Carrier.Stock.Real.realLift odds) result) coordinate)
      (gradientValue c odds) := by
  have moves := hasDirectionalDerivative_line.mpr (elboValue_hasDerivative c odds)
  exact answer.coordinate_mean (elbo_reading c) (fun point => elboValue c point.val)
    (fun point => elbo_mean c (elbo_reading c) point.val.val) reverse
    ⟨Carrier.Stock.Real.realLift odds, trivial⟩ coordinate
    (by rw [axis_real coordinate]; exact moves)

/-- Against the forward estimates: the covector and the forward answer's
estimator along the axis have one mean, the exact gradient. -/
@[trust_claim] theorem covector_estimates
    (answer : LineUnbiasedGradientAnswer .real everywhere (elbo c))
    (reverse : FirstOrderInterpretation Euclidean.real.parameter_context
      (covectorResult_firstOrder (.real .all)) answer.exhibit)
    (estimator : FirstOrderInterpretation Euclidean.real.estimator_context pair_type
      (gradient c).exhibit)
    (odds : selection.Carrier) (coordinate : Fin Euclidean.real.dimension) :
    HasRealIntegral (reverse.kernel (Carrier.Stock.Real.realLift odds, ()))
        (fun result =>
          Euclidean.real.chart (Carrier.Stock.Real.realLift odds)
            (delivered Euclidean.real (Carrier.Stock.Real.realLift odds) result) coordinate)
        (gradientValue c odds) ∧
      HasRealIntegral
        (estimator.kernel (axis Euclidean.real coordinate, Carrier.Stock.Real.realLift odds, ()))
        (fun pair => pair.2.val) (gradientValue c odds) := by
  rw [axis_real coordinate]
  exact ⟨covector_mean c answer reverse odds coordinate, gradient_estimates c estimator odds⟩

/-- Against difference quotients: the ELBO's difference quotients at `θ` tend
to the covector's mean. -/
@[trust_claim] theorem covector_quotients
    (answer : LineUnbiasedGradientAnswer .real everywhere (elbo c))
    (reverse : FirstOrderInterpretation Euclidean.real.parameter_context
      (covectorResult_firstOrder (.real .all)) answer.exhibit)
    (odds : selection.Carrier) (coordinate : Fin Euclidean.real.dimension) :
    ∃ slope,
      HasRealIntegral (reverse.kernel (Carrier.Stock.Real.realLift odds, ()))
          (fun result =>
            Euclidean.real.chart (Carrier.Stock.Real.realLift odds)
              (delivered Euclidean.real (Carrier.Stock.Real.realLift odds) result) coordinate)
          slope ∧ HasDerivative (elboValue c) odds slope :=
  ⟨_, covector_mean c answer reverse odds coordinate, elboValue_hasDerivative c odds⟩

end Examples.Studies.ELBO.Gradient.Mixture
