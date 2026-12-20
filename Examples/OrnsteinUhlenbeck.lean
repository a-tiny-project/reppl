module

public import Examples.OrnsteinUhlenbeck.MonteCarlo
public import Examples.OrnsteinUhlenbeck.Posterior
public import Probability.Measure.Convergence.Ratio
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.OrnsteinUhlenbeck

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core Ch.Carrier.Base Ch.Carrier.Space Ch.Syntax.Type
open Ch.Carrier.Stock.Real
open Probability Probability.Measure Probability.Measure.Real
open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis.OrnsteinUhlenbeck
open Probability.Analysis.Real Probability.Analysis.Real.SignedSeries
open RePPL.Inference.Exact.Forms.MonteCarlo

noncomputable section

def square : Val (.real .all :: Γ) (.real .all) := ch% x ⊢ x²

theorem square_pure : Pure square := rfl

theorem numerator_pure : Pure (weightedIntegrand square) :=
  weightedIntegrand_pure inputs (.real .all) square_pure

def numerator (ρ : Input) (x : lane.denote base) : selection.Carrier :=
  ((weightedIntegrand square).eval base numerator_pure (x, ρ)).val

theorem numerator_apply (ρ : Input) (x : lane.denote base) :
    numerator ρ x = mul (mul x.1.val x.1.val) (weight ρ x) := by
  rw [numerator, weightedIntegrand_eval square_pure, weight, drawnWeight_eval]
  simp only [square, phrase_eval, Var.get, BinaryOp.eval]
  rfl

theorem numerator_measurable (ρ : Input) : MeasurableMap laneType.space borel (numerator ρ) := by
  have first : MeasurableMap laneType.space borel (fun x => x.1.val) :=
    MeasurableMap.comp realEquivalence.forward_measurable
      (Space.first_measurable (Syntax.FirstOrder.real .all).space nonnegativeBorel)
  rw [funext (numerator_apply ρ)]
  exact fun {_} => measurable_mul (measurable_mul first first) (weight_measurable ρ)

theorem numerator_attach (ρ : Input) (x : selection.Carrier) :
    numerator ρ (attach x) = mul (mul x x) (mul x x) := by
  rw [numerator_apply, weight_attach]
  rfl

def numeratorMean (ρ : Input) := mul (selection.ofRat 3) (mul (evidence ρ) (evidence ρ))

def numeratorVariance (ρ : Input) :=
  mul (selection.ofRat 96) (mul (mul (evidence ρ) (evidence ρ)) (mul (evidence ρ) (evidence ρ)))

@[trust_claim] theorem numerator_mean (ρ : Input) :
    HasRealIntegral (interpretation.kernel ρ) (numerator ρ) (numeratorMean ρ) := by
  rw [draw_kernel, euler_terminal (positive ρ)]
  apply HasRealIntegral.map attach_measurable (numerator_measurable ρ)
  simp only [numerator_attach]
  exact Probability.Inference.gaussian_fourth (variance_positive _ _)

@[trust_claim] theorem numerator_variance (ρ : Input) :
    HasRealIntegral (interpretation.kernel ρ)
      (fun x => mul (sub (numerator ρ x) (numeratorMean ρ)) (sub (numerator ρ x) (numeratorMean ρ)))
      (numeratorVariance ρ) := by
  rw [draw_kernel, euler_terminal (positive ρ)]
  have meas : MeasurableMap laneType.space borel (fun x => sub (numerator ρ x) (numeratorMean ρ)) :=
    measurable_sub (numerator_measurable ρ) (MeasurableMap.constant _ _ (numeratorMean ρ))
  apply HasRealIntegral.map attach_measurable (measurable_mul meas meas)
  simp only [numerator_attach]
  exact Probability.Inference.gaussian_fourth_variance (variance_positive _ _)

def posteriorEstimate (count : Nat) (ρ : Input) (table : (Ty.tensor [count + 1] lane).denote base) :=
  ((importanceSelfNormalized (count + 1) square).eval base
    (importanceSelfNormalized_pure _ inputs (.real .all) square_pure) (table, ρ)).val

def numeratorMSE (count : Nat) (ρ : Input) :=
  errorAt count (numeratorMean ρ) (numeratorVariance ρ) (selection.ofRat 3)

@[trust_claim] theorem posterior_tail (count : Nat) (ρ : Input) {ε : selection.Carrier}
    (he : le zero ε) :
    let c := add (selection.ofRat 3) ε
    ENNReal.le (ENNReal.mul (ENNReal.ofReal (mul ε ε))
      (tables count ρ (farEvent (posteriorEstimate count ρ) (selection.ofRat 3) ε)))
      (ENNReal.ofReal (mul (selection.ofRat 2)
        (add (numeratorMSE count ρ) (mul (mul c c) (mse count ρ))))) := by
  have num := error_against count interpretation numerator_pure ρ (mul (selection.ofRat 3) one)
    (numerator_mean ρ) (numerator_variance ρ)
  have bound := ratio_tail (A := estimateAt count inputs laneType numerator_pure ρ)
    (B := estimate count ρ) (r := selection.ofRat 3) he one_positive.1 num (squared_error count ρ)
  rw [mul_one, mul_one, abs_of_nonnegative three_positive.1] at bound
  have same : posteriorEstimate count ρ = fun table =>
      div (estimateAt count inputs laneType numerator_pure ρ table) (estimate count ρ table) :=
    funext fun table => selfNormalizedEstimate_eval _ inputs laneType numerator_pure weightPure table ρ
  rw [same]
  exact bound

@[trust_claim] theorem fixed_posterior (ρ : Input) :
    ConvergesInProbability (fun count => tables count ρ) (fun count => posteriorEstimate count ρ)
      (mul (selection.ofRat 3) (evidence ρ)) := by
  have nz : evidence ρ ≠ zero := nonzero_of_positive (variance_positive _ _)
  have limit := self_normalized_converges interpretation numerator_pure weightPure ρ
    (numerator_mean ρ) (numerator_variance ρ) (weight_mean ρ) (weight_variance ρ) nz
  rw [numeratorMean, ← mul_assoc, div_eq_mul_inverse, mul_assoc, mul_inverse_cancel nz,
    mul_one] at limit
  exact limit

theorem numerator_limit : ConvergesTo (fun n => numeratorMean (grid n)) (selection.ofRat 3) := by
  have limit := converges_to_mul (converges_to_const (selection.ofRat 3))
    (converges_to_mul evidence_limit evidence_limit)
  rw [one_mul, mul_one] at limit
  exact limit

theorem numerator_sampling_limit {count : Nat → Nat}
    (more : ConvergesTo (fun n => mesh (count n)) zero) :
    ConvergesTo (fun n => varianceOfMean (count n) (numeratorVariance (grid n))) zero := by
  have sq := converges_to_mul evidence_limit evidence_limit
  have limit := converges_to_mul more (converges_to_mul (converges_to_const (selection.ofRat 96))
    (converges_to_mul sq sq))
  rw [zero_mul] at limit
  simpa only [varianceOfMean, reciprocal, numeratorVariance] using limit

@[trust_claim] theorem posterior_consistent {count : Nat → Nat}
    (more : ConvergesTo (fun n => mesh (count n)) zero) :
    ConvergesInProbability (fun n => tables (count n) (grid n))
      (fun n => posteriorEstimate (count n) (grid n)) (selection.ofRat 3) := by
  have num := consistent_refinement interpretation numerator_pure grid count
    (fun n => numerator_mean (grid n)) (fun n => numerator_variance (grid n))
    numerator_limit (numerator_sampling_limit more)
  have ratio := ratio_refinement numerator_pure weightPure (env := inputs) (result := laneType)
    (count := count) (input := grid) (nonzero_of_positive one_positive) num (consistent more)
  rw [div_eq_mul_inverse, inverse_one, mul_one] at ratio
  exact ratio

end

end Examples.OrnsteinUhlenbeck
