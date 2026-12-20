module

public import RePPL.Inference.Weighted.Moment.MonteCarlo
public import RePPL.Inference.Exact.Forms.MonteCarlo.Approximation
public import Probability.Measure.TestBound.Real
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Moment.MonteCarlo

open RePPL.Ch RePPL.Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Carrier.Space
open Ch.Meaning.Safe.FirstOrder RePPL.Inference.Exact.Forms.MonteCarlo
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind Probability.Inference

variable {Γ : Ctx} {τ : Ty} {env : FirstOrderContext Γ} {result : Syntax.FirstOrder τ}
  {program : Code Γ .prob (.product τ (.real .nonneg))}
  {f : Val (τ :: Γ) (.real .all)} {μ ν : Measure result.space} {truth raw ε δ : Carrier}

noncomputable section

def reading (pure : Pure f) (input : Env base Γ) (x : τ.denote base) :=
  (f.eval base pure (x, input)).val

@[trust_claim] theorem weighted_error_bound (count : Nat)
    (sampler : FirstOrderInterpretation env (.product result (.real .nonneg)) program)
    (pure : Pure f) (input : Env base Γ)
    (proper : ProperlyWeighted ν (sampler.kernel input))
    (exact : HasRealIntegral μ (reading pure input) truth)
    (he : le zero ε) (hd : le zero δ)
    (positive : TestBound μ ν (fun x => ENNReal.ofReal (reading pure input x)) (ENNReal.ofReal ε))
    (negative : TestBound μ ν (fun x => ENNReal.ofReal (neg (reading pure input x))) (ENNReal.ofReal δ))
    (finite : HasRealIntegral (secondMoment (sampler.kernel input))
      (fun x => mul (reading pure input x) (reading pure input x)) raw) :
    ENNReal.le (meanSquare ((drawsFirstOrder (count + 1) sampler).kernel input)
        (estimateAt count env (.product result (.real .nonneg))
          (weightedIntegrand_pure env result pure) input) truth)
      (ENNReal.add (ENNReal.ofReal (varianceOfMean count raw))
        (ENNReal.ofReal (mul (add ε δ) (add ε δ)))) := by
  obtain ⟨m, integral, bias⟩ := TestBound.signed exact he hd positive negative
  have mean := monte_carlo_unbiased_at (count + 1) (Nat.succ_pos count) sampler
    (weightedIntegrand_pure env result pure) input
    ((proper.hasRealIntegral integral).congr fun x => (weightedIntegrand_eval pure _ x input).symm)
  have spread := weighted_mean_square_error count sampler pure input proper integral finite
  erw [meanSquare_split ((drawsFirstOrder (count + 1) sampler).kernel_isProbability input) mean spread]
  refine ENNReal.add_le_add (ENNReal.ofReal_monotone ?_) (ENNReal.ofReal_monotone ?_)
  · change le (varianceOfMean count (sub raw (mul m m))) _
    unfold varianceOfMean
    rw [reciprocalCount_eq_inverse]
    apply mul_le_mul_nonnegative_left _ (inverse_of_positive_positive (ofRat_succ_positive count)).1
    have := mul_self_nonnegative m
    real_grind
  · rw [Probability.Analysis.Real.abs_sub_comm] at bias
    exact Probability.Analysis.Real.mul_self_le_of_abs_le bias

@[trust_claim] theorem answer_error_bound {α : Type} {source : Space α}
    {encode : α → Env base Γ} {measurable : MeasurableMap source env.space encode}
    {grade : Grade} {p : Code Γ grade τ}
    (sampler : Core.Law.LawAnswer
      ((Weighted.Request.weightedSamplerRequest (Exact.Tools.churchWeightedFamily source env
        result encode measurable)).pullback (Exact.Plan.familyView source env result encode measurable))
      p)
    (moment : ChurchSecondMomentAnswer source env result encode measurable sampler.exhibit)
    (run : FirstOrderInterpretation env (.product result (.real .nonneg)) sampler.exhibit)
    (pure : Pure f) (count : Nat) (x : α)
    (exact : HasRealIntegral μ (reading pure (encode x)) truth)
    (he : le zero ε) (hd : le zero δ)
    (positive : TestBound μ (Exact.Plan.familyView source env result encode measurable sampler.target x)
      (fun y => ENNReal.ofReal (reading pure (encode x) y)) (ENNReal.ofReal ε))
    (negative : TestBound μ (Exact.Plan.familyView source env result encode measurable sampler.target x)
      (fun y => ENNReal.ofReal (neg (reading pure (encode x) y))) (ENNReal.ofReal δ))
    (finite : HasRealIntegral (momentLaw moment x)
      (fun y => mul (reading pure (encode x) y) (reading pure (encode x) y)) raw) :
    ENNReal.le (meanSquare ((drawsFirstOrder (count + 1) run).kernel (encode x))
        (estimateAt count env (.product result (.real .nonneg))
          (weightedIntegrand_pure env result pure) (encode x)) truth)
      (ENNReal.add (ENNReal.ofReal (varianceOfMean count raw))
        (ENNReal.ofReal (mul (add ε δ) (add ε δ)))) := by
  rw [moment_witness_reading_apply moment run x] at finite
  exact weighted_error_bound count run pure (encode x) (answer_properlyWeighted_reading_at sampler run x)
    exact he hd positive negative finite

end

end RePPL.Inference.Weighted.Moment.MonteCarlo
