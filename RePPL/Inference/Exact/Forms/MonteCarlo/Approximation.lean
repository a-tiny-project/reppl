module

public import RePPL.Inference.Exact.Forms.MonteCarlo
public import Probability.Analysis.Real.SignedSeries.Products
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Forms.MonteCarlo

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder
open Probability.Measure Probability.Measure.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real Probability.Analysis.Real.SignedSeries

variable {Γ : Ctx} {τ : Ty} {env : FirstOrderContext Γ} {result : Syntax.FirstOrder τ}
  {program : Code Γ .prob τ} {f : Val (τ :: Γ) (.real .all)}

noncomputable section

def varianceOfMean (count : Nat) (variance : Carrier) : Carrier :=
  mul (selection.ofRat (Shape.reciprocalCount [count + 1])) variance

def errorAt (count : Nat) (mean variance truth : Carrier) : Carrier :=
  add (varianceOfMean count variance) (mul (sub mean truth) (sub mean truth))

def estimateAt (count : Nat) (env : FirstOrderContext Γ) (result : Syntax.FirstOrder τ)
    (pure : Pure f) (input : Env base Γ) (table : (Ty.tensor [count + 1] τ).denote base) : Carrier :=
  ((monteCarloEstimate (count + 1) f).eval base
    (monteCarloEstimate_pure (count + 1) env result pure) (table, input)).val

@[trust_claim] theorem error_against (count : Nat)
    (sampler : FirstOrderInterpretation env result program) (pure : Pure f)
    (input : Env base Γ) {mean variance : Carrier} (truth : Carrier)
    (integral : HasRealIntegral (sampler.kernel input)
      (fun x => (f.eval base pure (x, input)).val) mean)
    (spread : HasRealIntegral (sampler.kernel input) (fun x =>
      mul (sub (f.eval base pure (x, input)).val mean) (sub (f.eval base pure (x, input)).val mean))
      variance) :
    HasRealIntegral ((drawsFirstOrder (count + 1) sampler).kernel input)
      (fun table => mul (sub (estimateAt count env result pure input table) truth)
        (sub (estimateAt count env result pure input table) truth))
      (errorAt count mean variance truth) :=
  hasRealIntegral_squared_error ((drawsFirstOrder (count + 1) sampler).kernel_isProbability input)
    (monte_carlo_unbiased_at (count + 1) (Nat.succ_pos count) sampler pure input integral)
    (monte_carlo_mean_square_error count sampler pure input integral spread) truth

@[trust_claim] theorem error_vanishes {count : Nat → Nat} {mean variance : Nat → Carrier}
    {truth : Carrier}
    (accurate : ConvergesTo mean truth)
    (concentrates : ConvergesTo (fun n => varianceOfMean (count n) (variance n)) zero) :
    ConvergesTo (fun n => errorAt (count n) (mean n) (variance n) truth) zero := by
  have bias := converges_to_sub accurate (converges_to_const truth)
  have sum := converges_to_add concentrates (converges_to_mul bias bias)
  rw [sub_self, mul_zero, add_zero] at sum
  exact sum

@[trust_claim] theorem consistent_refinement
    (sampler : FirstOrderInterpretation env result program) (pure : Pure f)
    (input : Nat → Env base Γ) (count : Nat → Nat)
    {mean variance : Nat → Carrier}
    {truth : Carrier}
    (integral : ∀ n, HasRealIntegral (sampler.kernel (input n))
      (fun x => (f.eval base pure (x, input n)).val) (mean n))
    (spread : ∀ n, HasRealIntegral (sampler.kernel (input n)) (fun x =>
      mul (sub (f.eval base pure (x, input n)).val (mean n))
        (sub (f.eval base pure (x, input n)).val (mean n))) (variance n))
    (accurate : ConvergesTo mean truth)
    (concentrates : ConvergesTo (fun n => varianceOfMean (count n) (variance n)) zero) :
    ConvergesInProbability
      (fun n => (drawsFirstOrder (count n + 1) sampler).kernel (input n))
      (fun n => estimateAt (count n) env result pure (input n)) truth :=
  convergesInProbability_of_meanSquare
    (fun n => error_against (count n) sampler pure (input n) truth (integral n) (spread n))
    (error_vanishes accurate concentrates)

def ratioAt (count : Nat) (env : FirstOrderContext Γ) (result : Syntax.FirstOrder τ)
    {g : Val (τ :: Γ) (.real .all)} (num : Pure f) (den : Pure g) (input : Env base Γ)
    (table : (Ty.tensor [count + 1] τ).denote base) : Carrier :=
  ((selfNormalizedEstimate (count + 1) f g).eval base
    (selfNormalizedEstimate_pure (count + 1) env result num den) (table, input)).val

@[trust_claim] theorem ratio_refinement {g : Val (τ :: Γ) (.real .all)}
    (num : Pure f) (den : Pure g) {input : Nat → Env base Γ} {count : Nat → Nat}
    {tables : (n : Nat) → Measure (tableSpace (count n + 1) result.space)}
    {a b : Carrier} (nonzero : b ≠ zero)
    (numerator : ConvergesInProbability tables
      (fun n => estimateAt (count n) env result num (input n)) a)
    (denominator : ConvergesInProbability tables
      (fun n => estimateAt (count n) env result den (input n)) b) :
    ConvergesInProbability tables (fun n => ratioAt (count n) env result num den (input n))
      (div a b) := by
  have same : (fun n => ratioAt (count n) env result num den (input n)) =
      fun n table => div (estimateAt (count n) env result num (input n) table)
        (estimateAt (count n) env result den (input n) table) :=
    funext fun n => funext fun table =>
      selfNormalizedEstimate_eval _ env result num den table (input n)
  rw [same]
  exact convergesInProbability_div nonzero numerator denominator

end

end RePPL.Inference.Exact.Forms.MonteCarlo
