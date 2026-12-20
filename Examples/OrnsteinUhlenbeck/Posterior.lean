module

public import Examples.OrnsteinUhlenbeck.Approximation
public import Probability.Inference.SecondMoment.Gaussian
public import Probability.Measure.TestBound.Normalize
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.OrnsteinUhlenbeck

open RePPL Probability Probability.Measure Probability.Measure.Real
open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis.OrnsteinUhlenbeck

noncomputable section

variable {v : selection.Carrier}

theorem scored_total (hv : lt zero v) :
    ((Analysis.Gaussian.law zero v).withDensity quadratic) Set.univ = ENNReal.ofReal v := by
  rw [Measure.withDensity_apply _ _ borel.univ, Measure.restrict_univ, second_moment hv]

theorem scored_normalizable (hv : lt zero v) :
    ((Analysis.Gaussian.law zero v).withDensity quadratic).IsNormalizable := by
  constructor
  · exact ⟨by rw [scored_total hv]; exact ENNReal.ofReal_finite v⟩
  · rw [scored_total hv]
    exact fun h => hv.2 (ENNReal.ofReal_eq_zero_iff.mp h)

theorem three_positive : lt zero (selection.ofRat 3) := by real_grind

@[trust_claim] theorem posterior_quadratic {μ : Measure borel} (hv : lt zero v)
    (law : μ = (Analysis.Gaussian.law zero v).withDensity quadratic) (defined : μ.IsNormalizable) :
    lintegral (μ.normalize defined) quadratic = ENNReal.ofReal (mul (selection.ofRat 3) v) := by
  subst μ
  rw [TestBound.normalized_integral_iff, scored_total hv,
    ← ofReal_mul (mul_positive three_positive hv).1 hv.1, mul_assoc,
    lintegral_withDensity _ quadratic_measurable quadratic_measurable,
    ← (Probability.Inference.gaussian_fourth hv).lintegral_ofReal (fun _ => mul_self_nonnegative _)]
  exact lintegral_congr _ fun x => (ofReal_mul (mul_self_nonnegative x) (mul_self_nonnegative x)).symm

theorem exact_scored (ρ : Input) :
    target transition ρ = (Analysis.Gaussian.law zero one).withDensity quadratic := by
  rw [target, exact_terminal (positive ρ).1]
  rfl

theorem exact_normalizable (ρ : Input) : (target transition ρ).IsNormalizable := by
  rw [exact_scored]
  exact scored_normalizable one_positive

theorem approximate_scored (ρ : Input) :
    read sampler.target ρ =
      (Analysis.Gaussian.law zero (add one (excess (stepSize ρ) (steps ρ)))).withDensity quadratic := by
  rw [scored_law sampler.denotation]
  exact congrArg (fun μ : Measure borel => μ.withDensity quadratic)
    (euler_terminal (positive ρ) (steps ρ))

theorem approximate_normalizable (ρ : Input) : (read sampler.target ρ).IsNormalizable := by
  rw [approximate_scored]
  exact scored_normalizable (variance_positive _ _)

@[trust_claim] theorem posterior_error_iff (ρ : Input) (ε : ENNReal) :
    TestBound ((target transition ρ).normalize (exact_normalizable ρ))
      ((read sampler.target ρ).normalize (approximate_normalizable ρ)) quadratic ε ↔
      ENNReal.le (ENNReal.mul (ENNReal.ofReal (selection.ofRat 3)) (bias ρ)) ε := by
  unfold TestBound bias
  have nn := excess_nonnegative (stepSize ρ) (steps ρ)
  rw [posterior_quadratic one_positive (exact_scored ρ),
    posterior_quadratic (variance_positive _ _) (approximate_scored ρ),
    mul_add, mul_one, ENNReal.ofReal_add three_positive.1 (mul_nonnegative three_positive.1 nn),
    ofReal_mul three_positive.1 nn, ENNReal.Within.add_iff (ENNReal.ofReal_finite _)]

end

end Examples.OrnsteinUhlenbeck
