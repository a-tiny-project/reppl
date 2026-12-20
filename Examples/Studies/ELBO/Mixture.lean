module
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.ELBO.Models

public import RePPL.Distributions.Normal.LogDensity
public import RePPL.Distributions.Prelude
public import RePPL.Inference.ADEV.Distributions.Normal
public import RePPL.Inference.ADEV.Distributions.Categorical
public import RePPL.Inference.Derive
import RePPL.Inference.Derive.ADEV
public import RePPL.Inference.ADEV.Expose
meta import Trust.Claim
import RePPL.Meta.ShareProofs

@[expose] public section

/-! The ELBO of a two-lane Gaussian mixture under a categorical guide.

The model draws a lane `k` with prior weights `(π₀, π₁)` and observes
`y ~ N(μ_k, σ²)`. The guide draws the lane with weights `(1, exp θ)`, so its
masses are `q₀ = 1 / (1 + exp θ)` and `q₁ = exp θ / (1 + exp θ)`, and its one
parameter `θ` is lane one's log odds. `elbo` draws the lane from the guide and
returns `log p(y, k) - log q_θ(k)`, where `-log q_θ(0) = log(1 + exp θ)` and
`-log q_θ(1) = log(1 + exp θ) - θ`. Its mean at `θ` is the ELBO.

`gradient` is `derive`'s answer to the forward request in `θ`. `derive` cuts
the guide's draw at the categorical score summary and leaves the summary's
support condition and the bind's integrability. The weights are positive at
every lane, and every law in the bind is finitely many point masses.
`gradient_derivative` proves that the delivered derivative is the exact
gradient `q₀ q₁ (J₁ - J₀ - θ)`, with `J_k = log p(y, k)`.
-/

set_option autoImplicit false

namespace Examples.Studies.ELBO.Mixture

open Examples.Studies.ELBO.Models.Mixture
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Scalar RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Admissibility RePPL.Inference.ADEV.Rules.Score RePPL.Inference.ADEV.Rules.Integrability RePPL.Inference.ADEV.Rules
open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Analysis.Logarithm
open RePPL.Distributions.Normal RePPL.Distributions.Normal.LogDensity
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real
open Probability.Analysis.Real

variable (c : Constants)

/-- `log p(y, k)` at a lane, as a real number. -/
noncomputable def jointAt (lane : Fin 2) : selection.Carrier :=
  add (logIntegral (selection.ofRat (c.weight lane).val))
    (logDensity (selection.ofRat c.observation) (selection.ofRat (c.mean lane))
      (selection.ofRat c.variance.val))

/-- The ELBO's integrand at the log odds `θ` and a lane. -/
noncomputable def integrand (odds : selection.Carrier) (lane : Shape.Index [2]) :
    selection.Carrier :=
  add (if lane.1 = 0 then jointAt c 0 else sub (jointAt c 1) odds)
    (logIntegral (add (selection.ofRat 1) (exp odds)))

/-- The likelihood's code at the lane `k` computes the logarithm of the
Gaussian density's formula, which is `log N(y; μ_k, σ²)`. -/
theorem likelihood_eval (lane : Fin 2) :
    logIntegral (div
        (exp (neg (div
          (mul (sub (selection.ofRat c.observation) (selection.ofRat (c.mean lane)))
            (sub (selection.ofRat c.observation) (selection.ofRat (c.mean lane))))
          (mul (selection.ofRat 2) (selection.ofRat c.variance.val)))))
        (Probability.Analysis.sqrt (NNReal.ofReal
          (mul (mul (selection.ofRat 2) pi) (selection.ofRat c.variance.val)))).val) =
      logDensity (selection.ofRat c.observation) (selection.ofRat (c.mean lane))
        (selection.ofRat c.variance.val) := by
  have positive : lt zero (selection.ofRat c.variance.val) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 c.variance.val).mpr (Domain.holdsRat_positive c.variance.property)
  exact log_quotient _ _ (mul_positive (mul_positive ofRat_two_positive pi_positive) positive)

/-- The objective's code computes the integrand. -/
@[trust_claim] theorem objective_eval (pure : Pure (objective c)) (lane : Shape.Index [2])
    (odds : selection.Carrier) :
    ((objective c).eval base pure (lane, Carrier.Stock.Real.realLift odds, ())).val =
      integrand c odds lane := by
  obtain ⟨⟨index, bound⟩, ⟨⟩⟩ := lane
  match index, bound with
  | 0, _ =>
      simp only [objective, phrase_eval, Var.get]
      change sub (add (logIntegral (selection.ofRat (c.weight 0).val))
          (logIntegral (div (exp (neg (div (mul (sub (selection.ofRat c.observation)
                  (selection.ofRat (c.mean 0)))
                (sub (selection.ofRat c.observation) (selection.ofRat (c.mean 0))))
              (mul (selection.ofRat 2) (selection.ofRat c.variance.val)))))
            ((Probability.Analysis.sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) pi)
              (selection.ofRat c.variance.val)))).val))))
        (sub (selection.ofRat 0) (logIntegral (add (selection.ofRat 1) (exp odds)))) =
        add (jointAt c 0) (logIntegral (add (selection.ofRat 1) (exp odds)))
      rw [likelihood_eval, ofRat_zero]
      unfold jointAt
      generalize logIntegral (selection.ofRat (c.weight 0).val) = prior
      generalize logDensity (selection.ofRat c.observation) (selection.ofRat (c.mean 0))
        (selection.ofRat c.variance.val) = likelihood
      generalize logIntegral (add (selection.ofRat 1) (exp odds)) = normalizer
      real_grind
  | 1, _ =>
      simp only [objective, phrase_eval, Var.get]
      change sub (add (logIntegral (selection.ofRat (c.weight 1).val))
          (logIntegral (div (exp (neg (div (mul (sub (selection.ofRat c.observation)
                  (selection.ofRat (c.mean 1)))
                (sub (selection.ofRat c.observation) (selection.ofRat (c.mean 1))))
              (mul (selection.ofRat 2) (selection.ofRat c.variance.val)))))
            ((Probability.Analysis.sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) pi)
              (selection.ofRat c.variance.val)))).val))))
        (sub odds (logIntegral (add (selection.ofRat 1) (exp odds)))) =
        add (sub (jointAt c 1) odds) (logIntegral (add (selection.ofRat 1) (exp odds)))
      rw [likelihood_eval]
      unfold jointAt
      generalize logIntegral (selection.ofRat (c.weight 1).val) = prior
      generalize logDensity (selection.ofRat c.observation) (selection.ofRat (c.mean 1))
        (selection.ofRat c.variance.val) = likelihood
      generalize logIntegral (add (selection.ofRat 1) (exp odds)) = normalizer
      real_grind

/-! ### The ELBO and its gradient in closed form -/

/-- The guide's total weight `1 + exp θ`. -/
noncomputable def total (odds : selection.Carrier) : selection.Carrier :=
  add (selection.ofRat 1) (exp odds)

/-- The guide's total weight is positive. -/
theorem total_positive (odds : selection.Carrier) : lt zero (total odds) := by
  have one : lt zero (selection.ofRat 1) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 1).mpr (by decide)
  exact add_positive one (exp_positive odds)

/-- The ELBO at the log odds `θ`, `q₀ (J₀ + log(1 + exp θ)) + q₁ (J₁ - θ + log(1 + exp θ))`,
at the guide's masses `q₀ = 1 / (1 + exp θ)` and `q₁ = exp θ / (1 + exp θ)`. -/
noncomputable def elboValue (odds : selection.Carrier) : selection.Carrier :=
  add (mul (div (selection.ofRat 1) (total odds)) (add (jointAt c 0) (logIntegral (total odds))))
    (mul (div (exp odds) (total odds)) (add (sub (jointAt c 1) odds) (logIntegral (total odds))))

/-- The ELBO's derivative in the log odds, `q₀ q₁ (J₁ - J₀ - θ)`. It vanishes at
the posterior's log odds `J₁ - J₀`. -/
noncomputable def gradientValue (odds : selection.Carrier) : selection.Carrier :=
  mul (div (exp odds) (mul (total odds) (total odds))) (sub (sub (jointAt c 1) (jointAt c 0)) odds)

/-- A two-lane categorical law's mean is its two shares' weighted sum. -/
theorem twoLanes_mean (weightsAt : Shape.Index [2] → NNReal)
    (reading : Shape.Index [2] → selection.Carrier) :
    HasRealIntegral (Probability.Analysis.categorical (indexLanes 2).list weightsAt) reading
      (add
        (mul (NNReal.toReal (NNReal.div (weightsAt (0, ())) (laneTotal 2 weightsAt)))
          (reading (0, ())))
        (add
          (mul (NNReal.toReal (NNReal.div (weightsAt (1, ())) (laneTotal 2 weightsAt)))
            (reading (1, ())))
          zero)) :=
  Probability.Analysis.hasRealIntegral_categorical _ _ _

/-- At every reading of the program, its mean at the log odds `θ` is the ELBO
there. -/
@[trust_claim] theorem elbo_mean
    (reading : FirstOrderInterpretation Euclidean.real.parameter_context (.real .all) (elbo c))
    (odds : selection.Carrier) :
    HasRealIntegral (reading.kernel (Carrier.Stock.Real.realLift odds, ()))
      (fun sample => sample.val) (elboValue c odds) := by
  have nonzero : laneTotal 2 (guideWeights.eval base rfl (Carrier.Stock.Real.realLift odds, ())) ≠
      NNReal.zero := by
    intro vanished
    have read := congrArg NNReal.toReal vanished
    simp only [guideWeights, phrase_eval, Var.get] at read
    change add (selection.ofRat 1) (add (exp odds) zero) = zero at read
    rw [add_zero] at read
    have positive := total_positive odds
    unfold total at positive
    rw [read] at positive
    exact lt_irrefl zero positive
  have mean :=
    (twoLanes_mean (guideWeights.eval base rfl (Carrier.Stock.Real.realLift odds, ()))
        (integrand c odds)).congr
      fun lane => (objective_eval c rfl lane odds).symm
  have value : add
        (mul
          (NNReal.toReal (NNReal.div
            (guideWeights.eval base rfl (Carrier.Stock.Real.realLift odds, ()) (0, ()))
            (laneTotal 2 (guideWeights.eval base rfl (Carrier.Stock.Real.realLift odds, ())))))
          (integrand c odds (0, ())))
        (add
          (mul
            (NNReal.toReal (NNReal.div
              (guideWeights.eval base rfl (Carrier.Stock.Real.realLift odds, ()) (1, ()))
              (laneTotal 2 (guideWeights.eval base rfl (Carrier.Stock.Real.realLift odds, ())))))
            (integrand c odds (1, ())))
          zero) = elboValue c odds := by
    simp only [guideWeights, phrase_eval, Var.get]
    change add (mul (div (selection.ofRat 1) (add (selection.ofRat 1) (add (exp odds) zero)))
        (integrand c odds (0, ())))
      (add (mul (div (exp odds) (add (selection.ofRat 1) (add (exp odds) zero)))
        (integrand c odds (1, ()))) zero) = _
    rw [add_zero, add_zero]
    rfl
  erw [bind_return_apply (.index [2]) (objective c) rfl reading (Carrier.Stock.Real.realLift odds, ())]
  refine Probability.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _
    (real_inclusion_measurable .all) ?_
  erw [RePPL.Distributions.Categorical.Law.code_reading (context := [.real .all]) (weights := guideWeights)
    rfl _ (Carrier.Stock.Real.realLift odds, ()), laneDraw_positive 2 _ nonzero]
  exact value ▸ mean

/-- The ELBO's derivative in the log odds is `gradientValue`. -/
@[trust_claim] theorem elboValue_hasDerivative (odds : selection.Carrier) :
    HasDerivative (elboValue c) odds (gradientValue c odds) := by
  have positive := total_positive odds
  have nonzero : total odds ≠ zero := fun vanished => lt_irrefl zero (vanished ▸ positive)
  have totalMoves : HasDerivative total odds (add zero (exp odds)) :=
    hasDerivative_add (hasDerivative_const _ odds) (hasDerivative_exp odds)
  have logMoves : HasDerivative (fun point => logIntegral (total point)) odds
      (mul (inverse (total odds)) (add zero (exp odds))) :=
    hasDerivative_comp (hasDerivative_log positive) totalMoves
  obtain ⟨slope, moving, same⟩ : ∃ slope, HasDerivative (elboValue c) odds slope ∧
      slope = gradientValue c odds :=
    ⟨_, hasDerivative_add
      (hasDerivative_mul (hasDerivative_div (hasDerivative_const _ odds) totalMoves nonzero)
        (hasDerivative_add (hasDerivative_const _ odds) logMoves))
      (hasDerivative_mul (hasDerivative_div (hasDerivative_exp odds) totalMoves nonzero)
        (hasDerivative_add (hasDerivative_sub (hasDerivative_const _ odds)
          (hasDerivative_identity odds)) logMoves)), by
      have cancel := mul_inverse_cancel nonzero
      unfold gradientValue
      simp only [div_eq_mul_inverse, inverse_mul nonzero nonzero]
      unfold total at cancel ⊢
      generalize exp odds = rate at cancel ⊢
      generalize inverse (add (selection.ofRat 1) rate) = reciprocal at cancel ⊢
      generalize logIntegral (add (selection.ofRat 1) rate) = normalizer
      real_grind⟩
  rw [← same]
  exact moving

/-! ### The gradient by `derive` -/

/-- Every log odds is valid. -/
def everywhere : (ty% ℝ).denote base → Prop := fun _ => True

/-- The guide's weights need nothing at any environment. -/
theorem guideWeights_admissible (environment : Env base [.real .all]) :
    Admissible .two guideWeights rfl environment := by
  repeat' (first | exact True.intro | refine And.intro ?_ ?_ | intro _)

/-- The guide's weights `(1, exp θ)` are positive at every lane. -/
theorem guideWeights_positive (input : Env base [.real .all]) (lane : Shape.Index [2]) :
    lt zero (NNReal.toReal (guideWeights.eval base rfl input lane)) := by
  match lane with
  | (0, ()) =>
      simp only [guideWeights, phrase_eval, Var.get]
      show lt zero (selection.ofRat 1)
      rw [← ofRat_zero]
      exact (ofRat_lt_iff 0 1).mpr (by decide)
  | (1, ()) =>
      simp only [guideWeights, phrase_eval, Var.get]
      exact exp_positive _

/-- `derive` answers the forward request about the ELBO in the guide's log odds.
It cuts the guide's draw at the categorical score summary and leaves two
premises: the summary's support condition and the bind's integrability. The
weights are positive at every lane, and the call's law, the generated score
draw and the return are each finitely many point masses at every input. -/
@[trust_claim] noncomputable def gradient : DirectionalAnswer .real everywhere (elbo c) := by
  share_proofs
    derive
    · intro curve _ _ _
      exact CategoricalSupport.of_positive (guideWeights_admissible _) (guideWeights_positive _)
    · intro curve dualInput _ _
      expose_generated
      exact BindIntegrable.ofPointMasses
        (NearZeroOn.of_forall fun _ =>
          pointMasses_bind (.index [2]) _ (FirstOrderInterpretation.ret
              (by rfl)) (pointMasses_call (by rfl) _ _) fun _ => pointMasses_ret _ _)
        (Generated.bind_pointMasses _ _ (Generated.categoricalScore_pointMasses _ _ _) fun _ =>
          pointMasses_ret _ _)
        fun _ => pointMasses_ret _ _

/-- The program has a first-order reading: the one its answer's law denotes. -/
theorem elbo_reading :
    FirstOrderInterpretation Euclidean.real.parameter_context (.real .all) (elbo c) := by
  obtain ⟨interpretable, _⟩ := (RePPL.Inference.Core.Law.sem_churchLaw_iff _ _).mp (gradient c).denotation
  exact ⟨interpretable⟩

/-- The delivered derivative at every log odds, in direction one, is the exact
ELBO gradient `gradientValue`. -/
@[trust_claim] theorem gradient_derivative (odds : selection.Carrier) :
    (gradient c).jet.derivative ⟨Carrier.Stock.Real.realLift odds, trivial⟩
        (Carrier.Stock.Real.realLift one) = gradientValue c odds :=
  HasDerivative.unique
    (hasDirectionalDerivative_line.mp ((gradient c).correct (elbo_reading c)
      (fun point => elboValue c point.val) (fun point => elbo_mean c (elbo_reading c) point.val.val)
      ⟨Carrier.Stock.Real.realLift odds, trivial⟩ (Carrier.Stock.Real.realLift one)))
    (elboValue_hasDerivative c odds)

/-- Under every reading of the delivered estimator, its second coordinate at
the log odds `θ`, in direction one, has the exact ELBO gradient as its mean. -/
@[trust_claim] theorem gradient_estimates
    (estimator : FirstOrderInterpretation Euclidean.real.estimator_context pair_type
      (gradient c).exhibit)
    (odds : selection.Carrier) :
    HasRealIntegral
      (estimator.kernel (Carrier.Stock.Real.realLift one, Carrier.Stock.Real.realLift odds, ()))
      (fun pair => pair.2.val) (gradientValue c odds) := by
  obtain ⟨chosen, laws⟩ := (gradient c).realization
  have same : chosen.kernel = estimator.kernel := rfl
  rw [← same, laws ⟨Carrier.Stock.Real.realLift odds, trivial⟩ (Carrier.Stock.Real.realLift one),
    ← gradient_derivative c odds]
  exact ((gradient c).estimates ⟨Carrier.Stock.Real.realLift odds, trivial⟩
    (Carrier.Stock.Real.realLift one)).tangentMean

/-! ### The intended ELBO -/

/-- The guide's mass at a lane: `q₀ = 1 / (1 + exp θ)` and
`q₁ = exp θ / (1 + exp θ)`. -/
noncomputable def guideMass (odds : selection.Carrier) : Shape.Index [2] → selection.Carrier
  | (0, ()) => div (selection.ofRat 1) (total odds)
  | (1, ()) => div (exp odds) (total odds)

/-- The ELBO is `Σ_k q_θ(k) (log p(y, k) - log q_θ(k))` over the two lanes. -/
@[trust_claim] theorem elboValue_intended (odds : selection.Carrier) :
    elboValue c odds =
      add (mul (guideMass odds (0, ())) (sub (jointAt c 0) (logIntegral (guideMass odds (0, ())))))
        (mul (guideMass odds (1, ()))
          (sub (jointAt c 1) (logIntegral (guideMass odds (1, ()))))) := by
  have positive := total_positive odds
  have one : lt zero (selection.ofRat 1) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 1).mpr (by decide)
  have first : logIntegral (guideMass odds (0, ())) = neg (logIntegral (total odds)) := by
    show logIntegral (div (selection.ofRat 1) (total odds)) = _
    rw [div_eq_mul_inverse, log_mul _ _ one (inverse_of_positive_positive positive),
      log_inverse _ positive, ofRat_one, log_one]
    real_grind
  have second : logIntegral (guideMass odds (1, ())) = sub odds (logIntegral (total odds)) := by
    show logIntegral (div (exp odds) (total odds)) = _
    rw [div_eq_mul_inverse, log_mul _ _ (exp_positive odds) (inverse_of_positive_positive positive),
      log_exp, log_inverse _ positive]
    real_grind
  rw [first, second]
  show _ = add (mul (div (selection.ofRat 1) (total odds)) _) (mul (div (exp odds) (total odds)) _)
  unfold elboValue
  generalize logIntegral (total odds) = normalizer
  real_grind

end Examples.Studies.ELBO.Mixture
