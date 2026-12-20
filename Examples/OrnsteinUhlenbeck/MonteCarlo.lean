module

public import Examples.OrnsteinUhlenbeck.Weights
public import RePPL.Inference.Exact.Forms.MonteCarlo.Approximation
public import Probability.Inference.SecondMoment.Gaussian
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.OrnsteinUhlenbeck

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core Ch.Carrier.Base Ch.Carrier.Space Ch.Syntax.Type
open Probability Probability.Measure Probability.Measure.Real
open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis.OrnsteinUhlenbeck
open Probability.Analysis.Real Probability.Analysis.Real.SignedSeries
open RePPL.Inference.Exact.Forms.MonteCarlo

noncomputable section

def evidence (ρ : Input) := add one (excess (stepSize ρ) (steps ρ))

def weightVariance (ρ : Input) := mul (selection.ofRat 2) (mul (evidence ρ) (evidence ρ))

theorem weightPure : Pure (drawnWeight (context := Γ) (ty := .real .all)) :=
  drawnWeight_pure (.real .all)

def weight (ρ : Input) (x : lane.denote base) : selection.Carrier :=
  (drawnWeight.eval base weightPure (x, ρ)).val

theorem weight_measurable (ρ : Input) : MeasurableMap laneType.space borel (weight ρ) := by
  unfold weight
  simp only [drawnWeight_eval]
  exact MeasurableMap.comp Probability.Inference.weight_toReal_measurable
    (Space.second_measurable (Syntax.FirstOrder.real .all).space nonnegativeBorel)

theorem weight_attach (ρ : Input) (x : selection.Carrier) : weight ρ (attach x) = mul x x := by
  rw [weight, drawnWeight_eval]
  exact NNReal.toReal_ofReal (mul_self_nonnegative x)

@[trust_claim] theorem weight_mean (ρ : Input) :
    HasRealIntegral (interpretation.kernel ρ) (weight ρ) (evidence ρ) := by
  rw [draw_kernel, euler_terminal (positive ρ)]
  apply HasRealIntegral.map attach_measurable (weight_measurable ρ)
  simpa only [weight_attach, sub_zero, evidence] using
    Analysis.Gaussian.variance_expectation zero _ (variance_positive (stepSize ρ) (steps ρ))

@[trust_claim] theorem weight_variance (ρ : Input) :
    HasRealIntegral (interpretation.kernel ρ)
      (fun x => mul (sub (weight ρ x) (evidence ρ)) (sub (weight ρ x) (evidence ρ)))
      (weightVariance ρ) := by
  rw [draw_kernel, euler_terminal (positive ρ)]
  have meas : MeasurableMap laneType.space borel (fun x => sub (weight ρ x) (evidence ρ)) :=
    measurable_sub (weight_measurable ρ) (MeasurableMap.constant _ _ _)
  apply HasRealIntegral.map attach_measurable (measurable_mul meas meas)
  simp only [weight_attach]
  exact Probability.Inference.gaussian_square_variance (variance_positive (stepSize ρ) (steps ρ))

def estimate (count : Nat) (ρ : Input) :=
  estimateAt count inputs laneType weightPure ρ

def tables (count : Nat) (ρ : Input) :=
  (drawsFirstOrder (count + 1) interpretation).kernel ρ

def mse (count : Nat) (ρ : Input) :=
  errorAt count (evidence ρ) (weightVariance ρ) one

@[trust_claim] theorem squared_error (count : Nat) (ρ : Input) :
    HasRealIntegral (tables count ρ)
      (fun table => mul (sub (estimate count ρ table) one) (sub (estimate count ρ table) one))
      (mse count ρ) :=
  error_against count interpretation weightPure ρ one (weight_mean ρ) (weight_variance ρ)

theorem reciprocal (count : Nat) :
    selection.ofRat (Shape.reciprocalCount [count + 1]) = mesh count :=
  reciprocalCount_eq_inverse count

@[trust_claim] theorem mse_formula (count : Nat) (ρ : Input) :
    mse count ρ = add (mul (mesh count) (weightVariance ρ))
      (mul (excess (stepSize ρ) (steps ρ)) (excess (stepSize ρ) (steps ρ))) := by
  rw [mse, errorAt, varianceOfMean, reciprocal, evidence]
  real_grind

@[trust_claim] theorem evidence_limit : ConvergesTo (fun n => evidence (grid n)) one := by
  have limit := converges_to_add (converges_to_const one) (bias_vanishes (fun n => n + 1))
  rw [add_zero] at limit
  simp only [evidence, grid_steps]
  exact limit

theorem sampling_limit {count : Nat → Nat}
    (more : ConvergesTo (fun n => mesh (count n)) zero) :
    ConvergesTo (fun n => varianceOfMean (count n) (weightVariance (grid n))) zero := by
  have limit := converges_to_mul more (converges_to_mul (converges_to_const (selection.ofRat 2))
    (converges_to_mul evidence_limit evidence_limit))
  rw [zero_mul] at limit
  simpa only [varianceOfMean, reciprocal, weightVariance] using limit

@[trust_claim] theorem mse_limit {count : Nat → Nat}
    (more : ConvergesTo (fun n => mesh (count n)) zero) :
    ConvergesTo (fun n => mse (count n) (grid n)) zero :=
  error_vanishes evidence_limit (sampling_limit more)

@[trust_claim] theorem consistent {count : Nat → Nat}
    (more : ConvergesTo (fun n => mesh (count n)) zero) :
    ConvergesInProbability (fun n => tables (count n) (grid n))
      (fun n => estimate (count n) (grid n)) one :=
  consistent_refinement interpretation weightPure grid count
    (fun n => weight_mean (grid n)) (fun n => weight_variance (grid n))
    evidence_limit (sampling_limit more)

@[trust_claim] theorem fixed_grid_limit (ρ : Input) :
    ConvergesTo (fun count => mse count ρ)
      (mul (excess (stepSize ρ) (steps ρ)) (excess (stepSize ρ) (steps ρ))) := by
  have limit := converges_to_add (reciprocalCount_mul_null (weightVariance ρ))
    (converges_to_const (mul (excess (stepSize ρ) (steps ρ)) (excess (stepSize ρ) (steps ρ))))
  rw [zero_add] at limit
  simp only [mse, errorAt, evidence, show ∀ a, sub (add one a) one = a from fun a => by real_grind]
  exact limit

private theorem square_bound {x y : selection.Carrier} (hx : le zero x) (hxy : le x y) :
    le (mul x x) (mul y y) :=
  le_trans (mul_le_mul_nonnegative_right hxy hx)
    (mul_le_mul_nonnegative_left hxy (le_trans hx hxy))

@[trust_claim] theorem mse_bound (count : Nat) (ρ : Input) (small : le (stepSize ρ) one) :
    le (mse count ρ)
      (add (mul (mesh count) (selection.ofRat 8)) (mul (stepSize ρ) (stepSize ρ))) := by
  rw [mse_formula]
  have hd := excess_upper (positive ρ).1 small (steps ρ)
  have upper : le (evidence ρ) (selection.ofRat 2) := by
    unfold evidence
    real_grind
  have square := square_bound (variance_positive _ _).1 upper
  have variance := mul_le_mul_nonnegative_left square ofRat_two_positive.1
  rw [show mul (selection.ofRat 2) (mul (selection.ofRat 2) (selection.ofRat 2)) = selection.ofRat 8
    by real_grind] at variance
  exact add_le_add (mul_le_mul_nonnegative_left variance (mesh_positive count).1)
    (square_bound (excess_nonnegative _ _) hd)

def quadraticSchedule (n : Nat) := (n + 1) * (n + 1) - 1

theorem quadratic_count (n : Nat) : quadraticSchedule n + 1 = (n + 1) * (n + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))

theorem quadratic_mesh (n : Nat) : mesh (quadraticSchedule n) = mul (mesh n) (mesh n) := by
  unfold mesh
  rw [quadratic_count, Rat.natCast_mul, ofRat_mul, inverse_mul_total]

@[trust_claim] theorem quadratic_error (n : Nat) :
    le (mse (quadraticSchedule n) (grid n))
      (mul (selection.ofRat 9) (mul (mesh n) (mesh n))) := by
  have bound := mse_bound (quadraticSchedule n) (grid n) (mesh_small n)
  rw [quadratic_mesh, show stepSize (grid n) = mesh n from rfl] at bound
  real_grind

@[trust_claim] theorem quadratic_consistency :
    ConvergesInProbability (fun n => tables (quadraticSchedule n) (grid n))
      (fun n => estimate (quadraticSchedule n) (grid n)) one := by
  apply consistent
  have finer : ConvergesTo mesh zero := by
    apply convergesTo_of_le_inverse one_positive.1 (fun n => (mesh_positive n).1)
    intro n
    rw [one_mul]
    exact le_refl _
  have limit := converges_to_mul finer finer
  rw [mul_zero] at limit
  simp only [quadratic_mesh]
  exact limit

end

end Examples.OrnsteinUhlenbeck
