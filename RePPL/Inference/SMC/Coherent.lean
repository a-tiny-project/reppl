module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Base
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Core
public import RePPL.Distributions.Functions.LogSumExp
public import RePPL.Inference.SMC.CollapsedIBIS
public import RePPL.Inference.SMC.RunSMC
public import RePPL.Inference.SMC.WeightedMass
public import Probability.Analysis.Exponential
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import RePPL.Meta.Kernel
meta import Trust.Claim

@[expose] public section

/-! # Coherent predictive-averaging particle ensembles

Reusable combinators and exact laws for coherent sequential Monte Carlo
ensembles `{(state_p, w_p)}_{p=1}^P`:

1. **Exact predictive mixture and online log-likelihood telescoping**:
   Defines normalized mixture prediction `p̂(y_t | y_{<t}) = Σ_p w̄_p p(y_t | state_p)`
   and coherent weight update `w'_p = w_p · p(y_t | state_p)` (in log space,
   `log w'_p = log w_p + log p(y_t | state_p)`), proving:
   - `predictiveMixture_eq_ratio`: `p̂(y_t | y_{<t}) = Ẑ_t / Ẑ_{t-1}`;
   - `coherentLogPredictive_eq_log_mixture`: log-space `LogSumExp` difference
     equals `log (Σ_p w̄_p exp ℓ_p)`;
   - `coherentResample_preserves_weightSum` and `coherentLogResample_preserves_logWeightSum`:
     mean-weight-preserving resampling (systematic or multinomial) leaves `Ẑ_t`
     and `log Ẑ_t` invariant;
   - `predictiveProduct_telescopes` and `logPredictiveSum_telescopes`:
     `∏_{t=1}^T p̂(y_t | y_{<t}) = Ẑ_T` and `∑_{t=1}^T log p̂(y_t | y_{<t}) = log Ẑ_T`
     pathwise across arbitrary ESS-triggered resampling schedules.
2. **Checked `LawAnswer` and exact unbiased marginal likelihood**:
   - `coherentStepAt`: updates particle weights coherently BEFORE ESS-triggered
     resampling (`Step.settle (Bind.stepAt ...) (Resample.whenStepAt ...)`),
     strictly isolating per-particle internal state;
   - `coherentSmcAt`, `coherentSmcRefreshedAt`, `coherentMarkovSmcRefreshedAt`,
     `coherentBatchSmcRefreshedAt`: checked `weightedPopulationAt` law answers
     for `Code.foldM`;
   - `coherentMarginalLikelihoodAt`, `coherentRefreshedMarginalLikelihoodAt`:
     checked `MassEstimateAnswer` proving the coherent filter's mean weight
     `Ẑ_T = ∏_t p̂(y_t | y_{<t})` is an exact unbiased estimator of the true
     marginal likelihood `Z_T`.
3. **Choir-lowerable `ch def` log-weight ensemble and systematic resampling**:
   Provides pure, total `ch def` combinators (`logSumExpVecFn`,
   `logWeightsNormalizeFn`, `coherentLogPredictiveFn`, `coherentPredictiveFn`,
   `coherentLogWeightUpdateFn`, `coherentLogEssFn`, `systematicPickFn`,
   `systematicResampleCode`, `coherentLogFilterStep`) operating on
   `LogPopulationTy count state = (state × ℝ)^[count]`.
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Coherent

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel
open Probability.Analysis
open Probability.Analysis.Logarithm
open Probability.Measure.Real (Carrier)
open Probability.Real
open Probability.Real.Construction.Dedekind
open RePPL.Inference.MCMC.Invariant.Law
open RePPL.Inference.SMC.CollapsedIBIS
open RePPL.Inference.SMC.Population
open RePPL.Inference.SMC.Population.Law
open RePPL.Inference.Weighted.Law

/-! ### Exact online predictive averaging and telescoping identities -/

section AnalyticTelescoping

noncomputable section

/-- Sum of a real-valued array over `Fin count`. -/
def weightSum {count : Nat} (weights : Fin count → Carrier) : Carrier :=
  (List.finRange count).foldr (fun p acc => add (weights p) acc) zero

/-- Sum of a list of reals. -/
def listRealSum (xs : List Carrier) : Carrier :=
  xs.foldr add zero

/-- Product of a list of reals. -/
def listRealProd (xs : List Carrier) : Carrier :=
  xs.foldr mul one

/-- Normalized particle weight `w̄_p = w_p / Σ_q w_q`. -/
def normalizedWeight {count : Nat} (weights : Fin count → Carrier) (p : Fin count) : Carrier :=
  div (weights p) (weightSum weights)

/-- Coherent predictive mixture `p̂(y_t | y_{<t}) = Σ_p w̄_p L_p`. -/
def predictiveMixture {count : Nat} (weights likelihoods : Fin count → Carrier) : Carrier :=
  weightSum (fun p => mul (normalizedWeight weights p) (likelihoods p))

/-- Coherent multiplicative particle weight update `w'_p = w_p · L_p`. -/
def updatedWeights {count : Nat} (weights likelihoods : Fin count → Carrier) : Fin count → Carrier :=
  fun p => mul (weights p) (likelihoods p)

/-- Mean particle weight `Ẑ = (Σ_p w_p) / count`. -/
def meanWeightReal {count : Nat} (weights : Fin count → Carrier) : Carrier :=
  div (weightSum weights) (selection.ofRat (count : Rat))

/-- Log total particle weight `log (Σ_p exp (log w_p))`. -/
def logWeightSum {count : Nat} (logWeights : Fin count → Carrier) : Carrier :=
  logIntegral (weightSum (fun p => exp (logWeights p)))

/-- Coherent additive log-weight update `log w'_p = log w_p + ℓ_p`. -/
def updatedLogWeights {count : Nat} (logWeights logLiks : Fin count → Carrier) :
    Fin count → Carrier :=
  fun p => add (logWeights p) (logLiks p)

/-- Coherent one-step predictive log-likelihood
`log p̂(y_t | y_{<t}) = log Σ_p exp(log w_p + ℓ_p) - log Σ_p exp(log w_p)`. -/
def coherentLogPredictive {count : Nat} (logWeights logLiks : Fin count → Carrier) : Carrier :=
  sub (logWeightSum (updatedLogWeights logWeights logLiks)) (logWeightSum logWeights)

/-- Uniformly reset weights after resampling: every child receives the mean
weight `W / count`, preserving total weight identically. -/
def resampledWeights {count : Nat} (weights : Fin count → Carrier) : Fin count → Carrier :=
  fun _ => meanWeightReal weights

/-- Uniformly reset log-weights after resampling: every child receives
`log (W / count) = logWeightSum lw - log count`. -/
def resampledLogWeights {count : Nat} (logWeights : Fin count → Carrier) : Fin count → Carrier :=
  fun _ => sub (logWeightSum logWeights) (logIntegral (selection.ofRat (count : Rat)))

private theorem foldr_add_scale {ι : Type} (factor : Carrier) (f : ι → Carrier) :
    ∀ xs : List ι,
      xs.foldr (fun p acc => add (mul (f p) factor) acc) zero =
        mul (xs.foldr (fun p acc => add (f p) acc) zero) factor
  | [] => by
      simp only [List.foldr_nil]
      real_grind
  | x :: xs => by
      simp only [List.foldr_cons, foldr_add_scale factor f xs]
      real_grind

private theorem natCast_rat_zero : ((0 : Nat) : Rat) = 0 := rfl

private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  have hac : a ≤ c := Rat.le_trans (Rat.le_of_lt hab) (Rat.le_of_lt hbc)
  apply Rat.lt_of_le_of_ne hac
  intro heq
  subst heq
  have hba : b = a := Rat.le_antisymm (Rat.le_of_lt hbc) (Rat.le_of_lt hab)
  rw [hba] at hbc
  exact Rat.lt_irrefl hbc

private theorem natCast_rat_pos : ∀ n : Nat, 0 < n → (0 : Rat) < (n : Rat)
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => by
      rw [Rat.natCast_add]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · decide +kernel
      · have h1 : (0 : Rat) < (n : Rat) := natCast_rat_pos n hn
        have h2 : (0 : Rat) < (1 : Rat) := by decide +kernel
        have h3 : (n : Rat) < (n : Rat) + (1 : Rat) := by
          have := (Rat.add_lt_add_left (a := 0) (b := 1) (c := (n : Rat))).mpr h2
          rwa [Rat.add_zero] at this
        exact rat_lt_trans h1 h3

private theorem foldr_add_const {ι : Type} (value : Carrier) :
    ∀ xs : List ι,
      xs.foldr (fun _ acc => add value acc) zero = mul (selection.ofRat (xs.length : Rat)) value
  | [] => by
      simp only [List.foldr_nil, List.length_nil]
      rw [natCast_rat_zero, ofRat_zero]
      real_grind
  | _ :: xs => by
      simp only [List.foldr_cons, List.length_cons, foldr_add_const value xs]
      have hcast : selection.ofRat (((xs.length + 1 : Nat) : Rat)) =
          add (selection.ofRat (xs.length : Rat)) one := by
        rw [← ofRat_one, ← ofRat_add, Rat.natCast_add]
        rfl
      rw [hcast]
      real_grind

private theorem foldr_add_nonneg {ι : Type} (f : ι → Carrier) (hf : ∀ x, le zero (f x)) :
    ∀ xs : List ι, le zero (xs.foldr (fun p acc => add (f p) acc) zero)
  | [] => le_refl zero
  | x :: xs => by
      have hx := hf x
      have hxs := foldr_add_nonneg f hf xs
      simp only [List.foldr_cons]
      real_grind

private theorem le_foldr_add {ι : Type} (f : ι → Carrier) (hf : ∀ x, le zero (f x)) {a : ι} :
    ∀ {xs : List ι}, a ∈ xs → le (f a) (xs.foldr (fun p acc => add (f p) acc) zero)
  | _ :: xs, .head _ => by
      have hxs := foldr_add_nonneg f hf xs
      simp only [List.foldr_cons]
      real_grind
  | x :: xs, .tail _ hmem => by
      have hx := hf x
      have htail := le_foldr_add f hf hmem
      simp only [List.foldr_cons]
      real_grind

theorem count_rat_positive (count : Nat) [NeZero count] :
    lt zero (selection.ofRat (count : Rat)) := by
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 (count : Rat)).mpr (natCast_rat_pos count (Nat.pos_of_neZero count))

theorem count_rat_nonzero (count : Nat) [NeZero count] :
    selection.ofRat (count : Rat) ≠ zero :=
  nonzero_of_positive (count_rat_positive count)

theorem weightSum_const {count : Nat} (value : Carrier) :
    weightSum (count := count) (fun _ => value) = mul (selection.ofRat (count : Rat)) value := by
  unfold weightSum
  rw [foldr_add_const, List.length_finRange]

theorem weightSum_exp_positive {count : Nat} [NeZero count] (logWeights : Fin count → Carrier) :
    lt zero (weightSum (fun p => exp (logWeights p))) := by
  let p0 : Fin count := ⟨0, Nat.pos_of_neZero count⟩
  have hmem : p0 ∈ List.finRange count := List.mem_finRange p0
  have hle := le_foldr_add (fun p => exp (logWeights p)) (fun p => (exp_positive _).1) hmem
  exact lt_of_lt_of_le (exp_positive (logWeights p0)) hle

theorem weightSum_scale_right {count : Nat} (f : Fin count → Carrier) (factor : Carrier) :
    weightSum (fun p => mul (f p) factor) = mul (weightSum f) factor :=
  foldr_add_scale factor f (List.finRange count)

/-- Normalized weights sum to `1` whenever total weight is nonzero. -/
@[trust_claim] theorem normalizedWeight_sum_eq_one {count : Nat}
    {weights : Fin count → Carrier} (hsum : weightSum weights ≠ zero) :
    weightSum (normalizedWeight weights) = one := by
  have heq : normalizedWeight weights = fun p => mul (weights p) (inverse (weightSum weights)) :=
    funext fun p => div_eq_mul_inverse _ _
  rw [heq, weightSum_scale_right, mul_inverse_cancel hsum]

/-- Exact one-step ratio identity: the normalized mixture predictive probability
`Σ_p w̄_p L_p` equals the ratio of updated to prior total weights `W_t / W_{t-1}`. -/
@[trust_claim] theorem predictiveMixture_eq_ratio {count : Nat}
    (weights likelihoods : Fin count → Carrier) :
    predictiveMixture weights likelihoods =
      div (weightSum (updatedWeights weights likelihoods)) (weightSum weights) := by
  unfold predictiveMixture normalizedWeight updatedWeights
  have heq : (fun p => mul (div (weights p) (weightSum weights)) (likelihoods p)) =
      fun p => mul (mul (weights p) (likelihoods p)) (inverse (weightSum weights)) := by
    funext p
    rw [div_eq_mul_inverse]
    real_grind
  rw [heq, weightSum_scale_right, div_eq_mul_inverse]

/-- Exact one-step ratio identity in terms of mean weights `Ẑ_t / Ẑ_{t-1}`. -/
@[trust_claim] theorem predictiveMixture_eq_meanWeight_ratio {count : Nat} [NeZero count]
    (weights likelihoods : Fin count → Carrier) :
    predictiveMixture weights likelihoods =
      div (meanWeightReal (updatedWeights weights likelihoods)) (meanWeightReal weights) := by
  rw [predictiveMixture_eq_ratio]
  unfold meanWeightReal
  have hcnz := count_rat_nonzero count
  by_cases hsum : weightSum weights = zero
  · rw [hsum, zero_div, div_zero, div_zero]
  · have hmeanNz : div (weightSum weights) (selection.ofRat (count : Rat)) ≠ zero := by
      intro h
      apply hsum
      have := congrArg (fun z => mul z (selection.ofRat (count : Rat))) h
      rwa [div_mul_cancel _ hcnz, zero_mul] at this
    apply mul_right_cancel_of_nonzero hsum
    apply mul_right_cancel_of_nonzero hmeanNz
    have hL :
        mul (mul (div (weightSum (updatedWeights weights likelihoods)) (weightSum weights))
          (weightSum weights)) (div (weightSum weights) (selection.ofRat (count : Rat))) =
        mul (weightSum (updatedWeights weights likelihoods))
          (div (weightSum weights) (selection.ofRat (count : Rat))) := by
      rw [div_mul_cancel _ hsum]
    have hR :
        mul (mul (div (div (weightSum (updatedWeights weights likelihoods))
            (selection.ofRat (count : Rat)))
          (div (weightSum weights) (selection.ofRat (count : Rat))))
          (weightSum weights))
          (div (weightSum weights) (selection.ofRat (count : Rat))) =
        mul (div (weightSum (updatedWeights weights likelihoods))
            (selection.ofRat (count : Rat)))
          (weightSum weights) := by
      rw [mul_assoc, mul_comm (weightSum weights) _, ← mul_assoc, div_mul_cancel _ hmeanNz]
    rw [hL, hR, div_eq_mul_inverse, div_eq_mul_inverse]
    real_grind

/-- Log-space predictive mixture identity:
`log Σ_p exp(log w_p + ℓ_p) - log Σ_p exp(log w_p) = log (Σ_p w̄_p exp ℓ_p)`. -/
@[trust_claim] theorem coherentLogPredictive_eq_log_mixture {count : Nat} [NeZero count]
    (logWeights logLiks : Fin count → Carrier) :
    coherentLogPredictive logWeights logLiks =
      logIntegral (predictiveMixture (fun p => exp (logWeights p)) (fun p => exp (logLiks p))) := by
  rw [predictiveMixture_eq_ratio]
  unfold coherentLogPredictive logWeightSum updatedLogWeights updatedWeights
  have hnum : weightSum (fun p => exp (add (logWeights p) (logLiks p))) =
      weightSum (fun p => mul (exp (logWeights p)) (exp (logLiks p))) := by
    congr 1
    funext p
    exact exp_add _ _
  have hnumPos : lt zero (weightSum (fun p => mul (exp (logWeights p)) (exp (logLiks p)))) := by
    rw [← hnum]
    exact weightSum_exp_positive (fun p => add (logWeights p) (logLiks p))
  have hdenPos : lt zero (weightSum (fun p => exp (logWeights p))) :=
    weightSum_exp_positive logWeights
  rw [hnum, div_eq_mul_inverse,
    log_mul _ _ hnumPos (inverse_of_positive_positive hdenPos),
    log_inverse _ hdenPos, sub_eq_add_neg]

/-- Uniformly resetting weights to the mean weight after resampling preserves
total weight identically. -/
@[trust_claim] theorem coherentResample_preserves_weightSum {count : Nat} [NeZero count]
    (weights : Fin count → Carrier) :
    weightSum (resampledWeights weights) = weightSum weights := by
  unfold resampledWeights meanWeightReal
  rw [weightSum_const, mul_comm, div_mul_cancel _ (count_rat_nonzero count)]

/-- Uniformly resetting weights to the mean weight preserves the mean weight
identically. -/
@[trust_claim] theorem coherentResample_preserves_meanWeight {count : Nat} [NeZero count]
    (weights : Fin count → Carrier) :
    meanWeightReal (resampledWeights weights) = meanWeightReal weights := by
  unfold meanWeightReal
  rw [coherentResample_preserves_weightSum]

/-- Uniformly resetting log-weights to `logWeightSum lw - log count` preserves
`logWeightSum` identically. -/
@[trust_claim] theorem coherentLogResample_preserves_logWeightSum {count : Nat} [NeZero count]
    (logWeights : Fin count → Carrier) :
    logWeightSum (resampledLogWeights logWeights) = logWeightSum logWeights := by
  unfold resampledLogWeights
  unfold logWeightSum
  have hcPos := count_rat_positive count
  have hsumPos := weightSum_exp_positive logWeights
  rw [weightSum_const]
  have hexp : exp (sub (logIntegral (weightSum (fun p => exp (logWeights p))))
      (logIntegral (selection.ofRat (count : Rat)))) =
      div (weightSum (fun p => exp (logWeights p))) (selection.ofRat (count : Rat)) := by
    rw [sub_eq_add_neg, exp_add, exp_neg, exp_log _ hsumPos, exp_log _ hcPos, div_eq_mul_inverse]
  rw [hexp, mul_comm, div_mul_cancel _ (count_rat_nonzero count)]

/-- One step of a coherent log-weight particle trajectory: a per-particle
log-likelihood vector `logLiks` and a Boolean indicating whether ESS-triggered
resampling occurred after the coherent weight update. -/
structure CoherentLogStep (count : Nat) where
  logLiks : Fin count → Carrier
  didResample : Bool

/-- Advance log-weights through one coherent step: update `log w_p += ℓ_p`
first, then optionally reset uniformly after ESS-triggered resampling. -/
def advanceLogWeights {count : Nat} (lw : Fin count → Carrier) (s : CoherentLogStep count) :
    Fin count → Carrier :=
  let updated := updatedLogWeights lw s.logLiks
  if s.didResample then resampledLogWeights updated else updated

/-- Fold log-weights across a sequence of coherent steps. -/
def foldLogWeights {count : Nat} (init : Fin count → Carrier) :
    List (CoherentLogStep count) → Fin count → Carrier
  | [] => init
  | s :: rest => foldLogWeights (advanceLogWeights init s) rest

/-- Online sum of coherent one-step predictive log-likelihoods
`∑_{t=1}^T log p̂(y_t | y_{<t})` along a sequence of steps. -/
def sumCoherentLogPredictives {count : Nat} (init : Fin count → Carrier) :
    List (CoherentLogStep count) → Carrier
  | [] => zero
  | s :: rest =>
      add (coherentLogPredictive init s.logLiks)
        (sumCoherentLogPredictives (advanceLogWeights init s) rest)

/-- Exact pathwise online marginal log-likelihood telescoping theorem:
across any sequence of observations and any ESS-triggered resampling schedule,
`∑_{t=1}^T log p̂(y_t | y_{<t}) = logWeightSum lw_T - logWeightSum lw_0`. -/
@[trust_claim] theorem logPredictiveSum_telescopes {count : Nat} [NeZero count]
    (init : Fin count → Carrier) (steps : List (CoherentLogStep count)) :
    sumCoherentLogPredictives init steps =
      sub (logWeightSum (foldLogWeights init steps)) (logWeightSum init) := by
  induction steps generalizing init with
  | nil =>
      simp only [sumCoherentLogPredictives, foldLogWeights, sub_self]
  | cons s rest ih =>
      simp only [sumCoherentLogPredictives, foldLogWeights]
      rw [ih (advanceLogWeights init s)]
      have hres : logWeightSum (advanceLogWeights init s) =
          logWeightSum (updatedLogWeights init s.logLiks) := by
        unfold advanceLogWeights
        cases s.didResample
        · rfl
        · exact coherentLogResample_preserves_logWeightSum _
      rw [hres]
      unfold coherentLogPredictive
      real_grind

/-- Starting from uniform zero log-weights (`w_p = 1`, `Ẑ_0 = 1`), the sum of
coherent online predictive log-likelihoods equals `log Ẑ_T = log (meanWeight w_T)`
identically across any ESS-triggered resampling schedule. -/
@[trust_claim] theorem logPredictiveSum_eq_logMeanWeight {count : Nat} [NeZero count]
    (steps : List (CoherentLogStep count)) :
    sumCoherentLogPredictives (fun _ : Fin count => zero) steps =
      logIntegral (meanWeightReal (fun p => exp (foldLogWeights (fun _ => zero) steps p))) := by
  rw [logPredictiveSum_telescopes]
  have hinit : logWeightSum (fun _ : Fin count => zero) =
      logIntegral (selection.ofRat (count : Rat)) := by
    unfold logWeightSum
    have hexp0 : (fun _ : Fin count => exp zero) = fun _ => one := funext fun _ => exp_zero
    rw [hexp0, weightSum_const, mul_one]
  rw [hinit]
  unfold logWeightSum meanWeightReal
  have hsumPos := weightSum_exp_positive (foldLogWeights (fun _ => zero) steps)
  have hcPos := count_rat_positive count
  rw [div_eq_mul_inverse, log_mul _ _ hsumPos (inverse_of_positive_positive hcPos),
    log_inverse _ hcPos, sub_eq_add_neg]

/-- Product of coherent one-step predictive probabilities `∏_{t=1}^T p̂(y_t | y_{<t})`
along a sequence of coherent log-weight steps. -/
def prodCoherentPredictives {count : Nat} (init : Fin count → Carrier) :
    List (CoherentLogStep count) → Carrier
  | [] => one
  | s :: rest =>
      mul (predictiveMixture (fun p => exp (init p)) (fun p => exp (s.logLiks p)))
        (prodCoherentPredictives (advanceLogWeights init s) rest)

/-- Exact pathwise multiplicative marginal likelihood telescoping theorem:
starting from uniform zero log-weights (`w_p = 1`),
`∏_{t=1}^T p̂(y_t | y_{<t}) = Ẑ_T = meanWeightReal (exp ∘ lw_T)`. -/
@[trust_claim] theorem predictiveProduct_telescopes {count : Nat} [NeZero count]
    (steps : List (CoherentLogStep count)) :
    prodCoherentPredictives (fun _ : Fin count => zero) steps =
      meanWeightReal (fun p => exp (foldLogWeights (fun _ => zero) steps p)) := by
  have hexpProd : ∀ (init : Fin count → Carrier) (ss : List (CoherentLogStep count)),
      exp (sumCoherentLogPredictives init ss) = prodCoherentPredictives init ss := by
    intro init ss
    induction ss generalizing init with
    | nil =>
        simp only [sumCoherentLogPredictives, prodCoherentPredictives, exp_zero]
    | cons s rest ih =>
        simp only [sumCoherentLogPredictives, prodCoherentPredictives, exp_add]
        rw [ih, coherentLogPredictive_eq_log_mixture]
        have hpos : lt zero (predictiveMixture (fun p => exp (init p)) (fun p => exp (s.logLiks p))) := by
          rw [predictiveMixture_eq_ratio]
          have hnum : weightSum (updatedWeights (fun p => exp (init p)) (fun p => exp (s.logLiks p))) =
              weightSum (fun p => exp (add (init p) (s.logLiks p))) := by
            congr 1
            funext p
            exact (exp_add _ _).symm
          rw [hnum]
          exact div_positive (weightSum_exp_positive _) (weightSum_exp_positive _)
        rw [exp_log _ hpos]
  rw [← hexpProd, logPredictiveSum_eq_logMeanWeight]
  exact exp_log _ (div_positive (weightSum_exp_positive _) (count_rat_positive count))

end

end AnalyticTelescoping

/-! ### Checked coherent SMC `LawAnswer` and exact unbiased marginal likelihood -/

section LawAnswers

variable {context : Ctx} {row state : Ty} {X : Core.Law.QSpace.{0}}
  {encode : Hom X (environment context)} {count : Nat} [NeZero count]

/-- Coherent population step: updates each particle's state and weight
independently via `extend` FIRST (zero cross-particle state contamination),
then applies ESS-triggered adaptive resampling via `Resample.whenStepAt`. -/
@[macro_inline, trust_claim] def coherentStepAt {grade : Grade}
    {step : Code (row :: state :: context) grade state}
    (threshold : Probability.Discrete.NNRat)
    (extend : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      step) :
    Step.StepAnswer (extendEncoding row encode) count count (step.rename Space.Laws.swap) :=
  Step.settle (Bind.stepAt count (Weighted.Law.swapAt extend))
    (Resample.whenStepAt count threshold)

/-- Checked coherent SMC without rejuvenation: updates particle weights
coherently before ESS-triggered adaptive resampling at every runtime row. -/
@[macro_inline, trust_claim] def coherentSmcAt {grade : Grade}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {rows : Val context (.list row)}
    (threshold : Probability.Discrete.NNRat)
    (rowsSafe : Safe rows Measure.Set.univ)
    (population : Core.Law.LawAnswer (weightedPopulationAt encode state count) initial)
    (extend : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      step) :
    Core.Law.LawAnswer (weightedPopulationAt encode state count)
      (Code.foldM initial step rows) :=
  Fold.foldAt rowsSafe population (coherentStepAt threshold extend)

/-- Checked coherent SMC with prefix-invariant per-particle rejuvenation:
at every runtime row, updates particle weights coherently first, then triggers
ESS-adaptive resampling, then rejuvenates each particle independently without
cross-contaminating particle internal sufficient statistics. -/
@[macro_inline, trust_claim] def coherentSmcRefreshedAt {grade : Grade}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {rows : Val context (.list row)}
    {refresh : Code (state :: row :: context) .prob state}
    (threshold : Probability.Discrete.NNRat)
    (initialSafe : Safe initial Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (refreshSafe : Safe refresh Measure.Set.univ)
    (population : Core.Law.LawAnswer (weightedPopulationAt encode state count) initial)
    (extend : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      step)
    (keeps : ∀ x visited value remaining,
      FirstOrder.List.decode (meaning rows rowsSafe (encode x)) = visited ++ value :: remaining →
      Ch.Meaning.Square.Carries.Invariant
        (Fold.reached initialSafe stepSafe (encode x) (visited ++ [value]))
        (sectionLaw (Hom.comp (Laws.embed .prob (space state)) (meaning refresh refreshSafe))
          (extendEncoding row encode (value, x)))) :
    Core.Law.LawAnswer (weightedPopulationAt encode state count)
      (Code.foldM initial step rows) :=
  Fold.refreshedAt initialSafe stepSafe rowsSafe refreshSafe population
    (coherentStepAt threshold extend)
    (Rejuvenate.kernelStepAt count refreshSafe)
    keeps

/-- Coherent Markov-plus-score SMC with coherent weight update before
ESS-triggered resampling and prefix-invariant rejuvenation. -/
@[macro_inline, trust_claim] def coherentMarkovSmcRefreshedAt
    (threshold : Probability.Discrete.NNRat)
    (initial : Code context .prob state)
    (initialSafe : Safe initial Measure.Set.univ)
    (propose : Code (row :: state :: context) .prob state)
    (proposeSafe : Safe propose Measure.Set.univ)
    (weight : Val (state :: row :: state :: context) (.real .nonneg))
    (weightSafe : Safe weight Measure.Set.univ)
    (rows : Val context (.list row))
    (rowsSafe : Safe rows Measure.Set.univ)
    (refresh : Code (state :: row :: context) .prob state)
    (refreshSafe : Safe refresh Measure.Set.univ)
    (keeps : ∀ x visited value remaining,
      FirstOrder.List.decode (meaning rows rowsSafe (encode x)) = visited ++ value :: remaining →
      Ch.Meaning.Square.Carries.Invariant
        (Fold.reached (Safe.lift initialSafe) (markovScoreStep_safe proposeSafe weightSafe)
          (encode x) (visited ++ [value]))
        (sectionLaw (Hom.comp (Laws.embed .prob (space state)) (meaning refresh refreshSafe))
          (extendEncoding row encode (value, x)))) :
    Core.Law.LawAnswer (weightedPopulationAt encode state count)
      (Code.foldM (.lift initial) (markovScoreStep propose weight) rows) :=
  coherentSmcRefreshedAt threshold (Safe.lift initialSafe)
    (markovScoreStep_safe proposeSafe weightSafe) rowsSafe refreshSafe
    (Replicate.replicateAt count (selfWeightedLiftAt initial initialSafe))
    (markovScoreWeightedAt propose weight proposeSafe weightSafe)
    keeps

/-- Coherent deterministic sufficient-statistic SMC with coherent weight update
before ESS-triggered resampling and prefix-invariant rejuvenation. -/
@[macro_inline, trust_claim] def coherentBatchSmcRefreshedAt
    (threshold : Probability.Discrete.NNRat)
    (initial : Code context .prob state)
    (initialSafe : Safe initial Measure.Set.univ)
    (stepVal : Val (row :: state :: context) (.product state (.real .nonneg)))
    (stepValSafe : Safe stepVal Measure.Set.univ)
    (rows : Val context (.list row))
    (rowsSafe : Safe rows Measure.Set.univ)
    (refresh : Code (state :: row :: context) .prob state)
    (refreshSafe : Safe refresh Measure.Set.univ)
    (keeps : ∀ x visited value remaining,
      FirstOrder.List.decode (meaning rows rowsSafe (encode x)) = visited ++ value :: remaining →
      Ch.Meaning.Square.Carries.Invariant
        (Fold.reached (Safe.lift initialSafe) (deterministicScoreStep_safe stepValSafe)
          (encode x) (visited ++ [value]))
        (sectionLaw (Hom.comp (Laws.embed .prob (space state)) (meaning refresh refreshSafe))
          (extendEncoding row encode (value, x)))) :
    Core.Law.LawAnswer (weightedPopulationAt encode state count)
      (Code.foldM (.lift initial) (deterministicScoreStep stepVal) rows) :=
  coherentSmcRefreshedAt threshold (Safe.lift initialSafe)
    (deterministicScoreStep_safe stepValSafe) rowsSafe refreshSafe
    (Replicate.replicateAt count (selfWeightedLiftAt initial initialSafe))
    (deterministicScoreWeightedAt stepVal stepValSafe)
    keeps

/-- Exact unbiased marginal likelihood `MassEstimateAnswer` for coherent SMC:
the final mean particle weight `Ẑ_T = ∏_{t=1}^T p̂(y_t | y_{<t})` is an exact
unbiased estimator of the target sequential model's marginal likelihood `Z_T`. -/
@[macro_inline, trust_claim] noncomputable def coherentMarginalLikelihoodAt {grade : Grade}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {rows : Val context (.list row)}
    (threshold : Probability.Discrete.NNRat)
    (rowsSafe : Safe rows Measure.Set.univ)
    (population : Core.Law.LawAnswer (weightedPopulationAt encode state count) initial)
    (extend : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      step) :
    Weighted.LawEstimate.MassEstimateAnswer encode (Code.foldM initial step rows) :=
  WeightedMass.ofPopulationAt count (coherentSmcAt threshold rowsSafe population extend)

/-- Exact unbiased marginal likelihood `MassEstimateAnswer` for refreshed
coherent SMC with prefix-invariant per-particle rejuvenation. -/
@[macro_inline, trust_claim] noncomputable def coherentRefreshedMarginalLikelihoodAt {grade : Grade}
    {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    {rows : Val context (.list row)}
    {refresh : Code (state :: row :: context) .prob state}
    (threshold : Probability.Discrete.NNRat)
    (initialSafe : Safe initial Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (refreshSafe : Safe refresh Measure.Set.univ)
    (population : Core.Law.LawAnswer (weightedPopulationAt encode state count) initial)
    (extend : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      step)
    (keeps : ∀ x visited value remaining,
      FirstOrder.List.decode (meaning rows rowsSafe (encode x)) = visited ++ value :: remaining →
      Ch.Meaning.Square.Carries.Invariant
        (Fold.reached initialSafe stepSafe (encode x) (visited ++ [value]))
        (sectionLaw (Hom.comp (Laws.embed .prob (space state)) (meaning refresh refreshSafe))
          (extendEncoding row encode (value, x)))) :
    Weighted.LawEstimate.MassEstimateAnswer encode (Code.foldM initial step rows) :=
  WeightedMass.ofPopulationAt count
    (coherentSmcRefreshedAt threshold initialSafe stepSafe rowsSafe refreshSafe population
      extend keeps)

end LawAnswers

/-! ### Choir-lowerable `ch def` coherent log-weight particle combinators -/

section ChurchCombinators

/-- Log-weight weighted particle population `{(state_p, log w_p)}_{p=1}^count`. -/
abbrev LogPopulationTy (count : Nat) (state : Ty) : Ty :=
  ty% (state × ℝ)^[count]

/-- Runtime list of all indices of shape `[count]` in canonical enumeration order. -/
def indexList {c : Ctx} (count : Nat) : Val c (.list (.index [count])) := ch% range [count]

/-- First index `0` of shape `[count]` for `count > 0`. -/
def firstIndex {c : Ctx} (count : Nat) [NeZero count] : Val c (.index [count]) :=
  ch% (⟨0, Nat.pos_of_neZero count⟩ : Fin count)

/-- Positive real literal `(count : ℝ>0)` for `count > 0`. -/
def countPositive {c : Ctx} (count : Nat) [NeZero count] : Val c (.real .positive) :=
  .rat .positive ⟨(count : Rat), by
    simp [Domain.HoldsRat]
    exact natCast_rat_pos count (Nat.pos_of_neZero count)⟩

variable {c : Ctx}

/-- Numerically stable `log (Σ_p exp xs[p])` as a pure Church function value. -/
ch def logSumExpVecFn over c {count : Nat} [NeZero count] ⊢ ℝ^[count] → ℝ :=
  fun xs =>
    let center : ℝ := maximum xs
    let shifted : ℝ≥0 :=
      sum (tabulate fun (p : Fin [count]) => toNNReal (exp (xs[p] - center) : ℝ>0))
    match toPositive? (toReal shifted) with
    | inl _ => center
    | inr pos => center + log pos

/-- Exact normalized mixture weights `w̄_p = exp(log w_p - logSumExp logWeights)`
summing to `1`. -/
ch def logWeightsNormalizeFn over c {count : Nat} [NeZero count] ⊢ ℝ^[count] → ℝ≥0^[count] :=
  fun logWeights =>
    let lse := logSumExpVecFn (count := count)
    let logZ : ℝ := lse logWeights
    tabulate fun (p : Fin [count]) => toNNReal (exp (logWeights[p] - logZ) : ℝ>0)

/-- Exact coherent one-step predictive log-likelihood
`log (Σ_p w̄_p exp ℓ_p) = logSumExp(log w_p + ℓ_p) - logSumExp(log w_p)`. -/
ch def coherentLogPredictiveFn over c {count : Nat} [NeZero count] ⊢
    ℝ^[count] → ℝ^[count] → ℝ :=
  fun logWeights logLiks =>
    let lse := logSumExpVecFn (count := count)
    let updated : ℝ^[count] := tabulate fun (p : Fin [count]) => logWeights[p] + logLiks[p]
    lse updated - lse logWeights

/-- Exact coherent normalized predictive mixture `Σ_p w̄_p probs[p]`. -/
ch def coherentPredictiveFn over c {count : Nat} [NeZero count] ⊢
    ℝ^[count] → ℝ≥0^[count] → ℝ≥0 :=
  fun logWeights probs =>
    let normalize := logWeightsNormalizeFn (count := count)
    let normWeights := normalize logWeights
    sum (tabulate fun (p : Fin [count]) => normWeights[p] * probs[p])

/-- Coherent particle log-weight update `log w_p += log p(y_t | state_p)`,
preserving every particle's internal state without cross-contamination. -/
ch def coherentLogWeightUpdateFn over c {count : Nat} {state : Ty} ⊢
    LogPopulationTy count state → ℝ^[count] → LogPopulationTy count state :=
  fun ensemble logLiks =>
    tabulate fun (p : Fin [count]) => (ensemble[p].1, ensemble[p].2 + logLiks[p])

/-- Effective sample size `ESS = 1 / Σ_p w̄_p²` computed from log-weights. -/
ch def coherentLogEssFn over c {count : Nat} [NeZero count] ⊢ ℝ^[count] → ℝ≥0 :=
  fun logWeights =>
    let normalize := logWeightsNormalizeFn (count := count)
    let normWeights := normalize logWeights
    let sumSq : ℝ≥0 := sum (tabulate fun (p : Fin [count]) => normWeights[p] * normWeights[p])
    match toPositive? (toReal sumSq) with
    | inl _ => 0
    | inr pos => toNNReal ((1 : ℝ>0) / pos)

/-- Zero-based real position `0, 1, ..., count - 1` of an index `target : Fin [count]`. -/
ch def indexPositionFn over c {count : Nat} ⊢ Fin [count] → ℝ :=
  fun target =>
    (foldr
      (fun (idx : Fin [count]) (rest : (𝔹 × ℝ) → ℝ) (acc : 𝔹 × ℝ) =>
        if acc.1 then rest acc
        else if idx == target then rest (true, acc.2)
        else rest (false, acc.2 + (1 : ℝ)))
      (fun acc => acc.2)
      (indexList count) : (𝔹 × ℝ) → ℝ) (false, (0 : ℝ))

/-- Pick the first parent index whose cumulative normalized weight exceeds `target`. -/
ch def systematicPickFn over c {count : Nat} [NeZero count] ⊢
    ℝ≥0^[count] → ℝ → Fin [count] :=
  fun normWeights target =>
    (foldr
      (fun (idx : Fin [count]) (rest : (𝔹 × Fin [count] × ℝ) → Fin [count])
          (acc : 𝔹 × Fin [count] × ℝ) =>
        if acc.1 then rest acc
        else
          let nextCum : ℝ := acc.2.2 + toReal normWeights[idx]
          if target < nextCum then rest (true, idx, nextCum)
          else rest (false, idx, nextCum))
      (fun acc => acc.2.1)
      (indexList count) : (𝔹 × Fin [count] × ℝ) → Fin [count])
      (false, firstIndex count, (0 : ℝ))

/-- Deterministic gather for systematic resampling at uniform offset `u : 𝕀`:
copies each child's ancestor state verbatim (never averaging internal sufficient
statistics across particles) and sets each child's log-weight to the exact
log mean weight `logWeightSum - log count`. -/
ch def systematicGatherFn over c {count : Nat} [NeZero count] {state : Ty} ⊢
    LogPopulationTy count state → 𝕀 → LogPopulationTy count state :=
  fun ensemble offset =>
    let lse := logSumExpVecFn (count := count)
    let normalize := logWeightsNormalizeFn (count := count)
    let posOf := indexPositionFn (count := count)
    let pick := systematicPickFn (count := count)
    let logWeights : ℝ^[count] := tabulate fun (p : Fin [count]) => ensemble[p].2
    let normWeights := normalize logWeights
    let logMeanW : ℝ := lse logWeights - log (countPositive count)
    tabulate fun (child : Fin [count]) =>
      let target : ℝ := (toReal offset + posOf child) / countPositive count
      let parent := pick normWeights target
      (ensemble[parent].1, logMeanW)

/-- ESS-triggered systematic resampling of a log-weighted particle ensemble.
Draws a single uniform offset `u ← uniform` and resamples only when
`ESS < threshold`, preserving total log marginal weight identically. -/
ch def systematicResampleCode over c {count : Nat} [NeZero count] {state : Ty}
    (ensemble : LogPopulationTy count state) (threshold : ℝ≥0) ⊢
    Prob (LogPopulationTy count state) := do
  let essOf := coherentLogEssFn (count := count)
  let gather := systematicGatherFn (count := count) (state := state)
  let logWeights : ℝ^[count] := tabulate fun (p : Fin [count]) => ensemble[p].2
  let ess : ℝ≥0 := essOf logWeights
  if toReal ess < toReal threshold then
    let offset ← uniform
    return gather ensemble offset
  else
    return ensemble

/-- Coherent one-step log-weight particle filter update and ESS-triggered
systematic resampling without rejuvenation:
1. Computes exact coherent mixture predictive log-likelihood `stepLogPred`.
2. Accumulates `logZNext = logZ + stepLogPred`.
3. Updates particle log-weights coherently (`log w_p += logLiks[p]`).
4. Applies ESS-triggered systematic resampling (preserving `logZ` and particle
   state isolation).
Callers with stochastic per-particle rejuvenation kernels can immediately follow
this step with `vmap` over the returned ensemble. -/
ch def coherentLogResampleStep over c {count : Nat} [NeZero count] {state : Ty}
    (ensemble : LogPopulationTy count state) (logZ : ℝ) (logLiks : ℝ^[count])
    (threshold : ℝ≥0) ⊢
    Prob ((LogPopulationTy count state × ℝ) × ℝ) := do
  let predOf := coherentLogPredictiveFn (count := count)
  let updateOf := coherentLogWeightUpdateFn (count := count) (state := state)
  let logWeights : ℝ^[count] := tabulate fun (p : Fin [count]) => ensemble[p].2
  let stepLogPred : ℝ := predOf logWeights logLiks
  let logZNext : ℝ := logZ + stepLogPred
  let updated := updateOf ensemble logLiks
  let resampled ← systematicResampleCode updated threshold
  return ((resampled, logZNext), stepLogPred)

/-- Complete coherent one-step log-weight particle filter transition with pure
per-particle rejuvenation / consolidation `rejuvenate : state → state` applied
independently to each lane while keeping its log-weight intact. -/
ch def coherentLogFilterStep over c {count : Nat} [NeZero count] {state : Ty}
    (ensemble : LogPopulationTy count state) (logZ : ℝ) (logLiks : ℝ^[count])
    (threshold : ℝ≥0) (rejuvenate : state → state) ⊢
    Prob ((LogPopulationTy count state × ℝ) × ℝ) := do
  let step ← coherentLogResampleStep ensemble logZ logLiks threshold
  let resampled := step.1.1
  let refreshed : LogPopulationTy count state :=
    tabulate fun (p : Fin [count]) => (rejuvenate resampled[p].1, resampled[p].2)
  return ((refreshed, step.1.2), step.2)

theorem logSumExpVecFn_pure {count : Nat} [NeZero count] :
    Pure (logSumExpVecFn (c := c) (count := count)) := by kernel_rfl
theorem logWeightsNormalizeFn_pure {count : Nat} [NeZero count] :
    Pure (logWeightsNormalizeFn (c := c) (count := count)) := by kernel_rfl
theorem coherentLogPredictiveFn_pure {count : Nat} [NeZero count] :
    Pure (coherentLogPredictiveFn (c := c) (count := count)) := by kernel_rfl
theorem coherentPredictiveFn_pure {count : Nat} [NeZero count] :
    Pure (coherentPredictiveFn (c := c) (count := count)) := by kernel_rfl
theorem coherentLogEssFn_pure {count : Nat} [NeZero count] :
    Pure (coherentLogEssFn (c := c) (count := count)) := by kernel_rfl
theorem indexPositionFn_pure {count : Nat} :
    Pure (indexPositionFn (c := c) (count := count)) := by kernel_rfl
theorem systematicPickFn_pure {count : Nat} [NeZero count] :
    Pure (systematicPickFn (c := c) (count := count)) := by kernel_rfl

end ChurchCombinators

end RePPL.Inference.SMC.Coherent
