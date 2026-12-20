module

public meta import RePPL.Ch.Syntax.Type.Glyph
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation

public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Surface.Derived.Index
public import RePPL.Ch.Carrier.Stock.Real
public import RePPL.Inference.Circuits.Pruning
public import Probability.Analysis.Exponential
public import Probability.Analysis.Gaussian.Dominator
public import Probability.Analysis.Real.Absolute
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

/-! # Pruned Finite-Support Mixture with Explicit `"none"` Fallback over `Circuits/Pruning`

This module provides a small, domain-agnostic probabilistic primitive for a
bounded candidate set `S` (`|S| ≤ B`) competing against an explicit `"none"`
fallback event with arbitrary log-score `sNone`, together with axiom-clean
probabilistic and pruning laws and orthogonal Choir-lowerable `ch def`
combinators.

## Mathematical guarantees (Part 1 and Part 2)
- **Exact normalization and shift invariance**: `pointerWeights_sum_one`,
  `pointerWeights_empty_abstains`, `pointerWeights_shift_invariant`, and
  `piNone_eq_logistic_margin` (exact Bernoulli-logit identity
  `π_none = σ(sNone - logSumExp_{a ∈ S} s_a)` so callers can compose any
  external regression or Polya-Gamma learner for `sNone`).
- **Mean-field voting marginal**:
  `p_vote(y) = π_none · p_base(y) + ∑_{i : Fin B} π_i · p_emit(i, y)`
  proved nonnegative (`votingProb_nonneg`), normalized (`votingProb_sum_one`),
  exact base recovery when `S = ∅` (`votingProb_empty_eq_base`), log-concave
  (`votingProb_log_ge_expected_log`), KL-dominant over expected component KL
  (`kl_voting_le_expected_component_kl`), and M-projection optimal
  (`votingProb_minimizes_expected_kl`).
- **Exact `retained + residual` pruning algebra**: inherits `LawSplit`,
  `latentSplit`, `IntegralEnvelopeAnswer`, `MassEnvelopeAnswer`, and
  `prunedBackoffIntegral` from `RePPL.Inference.Circuits.Pruning` with `"none"`
  always retained (`keepWithNone_none_true`, `pointerLawSplit`,
  `pointerPrunedEnvelope`, `pointerPrunedMassEnvelope`, `pointerExactBackoff`),
  plus exact pointwise `δ` and `L1` `2 δ` truncation perturbation bounds
  (`truncated_voting_pointwise_error`, `truncated_voting_l1_error`).

## Composable Choir-lowerable `ch def` combinators (Part 3)
- Pure value combinators parameterized by arbitrary `sNone : ℝ`, `active : 𝔹^[B]`,
  `scores : ℝ^[B]`, `baseDist : ℝ≥0^[V]`, and `emitDists : (ℝ≥0^[V])^[B]`:
  `keepWithNoneMask`, `activeCountReal`, `hasActive`, `maxActiveScoreVal`,
  `candidateLogSumExp`, `attentionWeights`, `meanFieldVoteGeneral`, and
  `pointMassSmoothedVote`.
- Declarative `Prob` mixture components: `drawFallbackOrCandidate`,
  `drawFromProbs`, and `prunedMixtureEmit`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Pointer

open Probability Probability.Measure Probability.Measure.Real
open Probability.Real Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Analysis.Logarithm
open Probability.Analysis.Gaussian Probability.Analysis.Real
open Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Carrier.Space RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning
open RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad
open RePPL.Inference.Core.Law RePPL.Inference.Exact.Law
open RePPL.Inference.Exact.Law.Continuous.Law
open RePPL.Inference.Circuits.Pruning
open scoped Probability.Real.Grind

/-! ### Part 1: Exact Finite-Support `"none"` Fallback Mixture & KL-Dominance -/

section MathematicalSemantics

private theorem finSum_congr {n : Nat} {f g : Fin n → Carrier} (eq : ∀ i, f i = g i) :
    additiveLaws.finSum n f = additiveLaws.finSum n g := by
  have h : f = g := funext eq
  rw [h]

private theorem finSum_zero_fn (n : Nat) :
    additiveLaws.finSum n (fun _ => (0 : Carrier)) = 0 := by
  induction n with
  | zero => exact Probability.Real.Grind.zero_eq
  | succ n ih =>
      show Dedekind.add (0 : Carrier) (additiveLaws.finSum n fun _ => (0 : Carrier)) = 0
      rw [ih]
      clear ih
      real_grind

private theorem finSum_le {n : Nat} {f g : Fin n → Carrier} (bound : ∀ i, f i ≤ g i) :
    additiveLaws.finSum n f ≤ additiveLaws.finSum n g := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
      have h0 := bound 0
      have ht := ih fun i => bound i.succ
      clear ih bound
      show Dedekind.add (f 0) (additiveLaws.finSum n fun i => f i.succ) ≤
        Dedekind.add (g 0) (additiveLaws.finSum n fun i => g i.succ)
      real_grind

private theorem finSum_nonneg {n : Nat} {f : Fin n → Carrier} (nonneg : ∀ i, (0 : Carrier) ≤ f i) :
    (0 : Carrier) ≤ additiveLaws.finSum n f := by
  rw [← finSum_zero_fn n]
  exact finSum_le nonneg

private theorem finSum_mul_left (n : Nat) (c : Carrier) (f : Fin n → Carrier) :
    additiveLaws.finSum n (fun i => c * f i) = c * additiveLaws.finSum n f := by
  induction n with
  | zero =>
      show Dedekind.zero = c * Dedekind.zero
      real_grind
  | succ n ih =>
      show Dedekind.add (c * f 0) (additiveLaws.finSum n fun i => c * f i.succ) =
        c * Dedekind.add (f 0) (additiveLaws.finSum n fun i => f i.succ)
      rw [ih (fun i => f i.succ)]
      clear ih
      real_grind

private theorem finSum_div_right (n : Nat) (f : Fin n → Carrier) (denom : Carrier) :
    additiveLaws.finSum n (fun i => f i / denom) = additiveLaws.finSum n f / denom := by
  induction n with
  | zero =>
      show Dedekind.zero = Dedekind.zero / denom
      real_grind
  | succ n ih =>
      show Dedekind.add (f 0 / denom) (additiveLaws.finSum n fun i => f i.succ / denom) =
        Dedekind.add (f 0) (additiveLaws.finSum n fun i => f i.succ) / denom
      rw [ih (fun i => f i.succ)]
      clear ih
      real_grind

private theorem finSum_add_grind (n : Nat) (f g : Fin n → Carrier) :
    additiveLaws.finSum n (fun i => f i + g i) =
      additiveLaws.finSum n f + additiveLaws.finSum n g := by
  show additiveLaws.finSum n (fun i => Dedekind.add (f i) (g i)) =
    Dedekind.add (additiveLaws.finSum n f) (additiveLaws.finSum n g)
  exact additiveLaws.finSum_add n f g

private theorem finSum_sub (n : Nat) (f g : Fin n → Carrier) :
    additiveLaws.finSum n (fun i => f i - g i) =
      additiveLaws.finSum n f - additiveLaws.finSum n g := by
  induction n with
  | zero =>
      show Dedekind.zero = Dedekind.zero - Dedekind.zero
      real_grind
  | succ n ih =>
      show Dedekind.add (f 0 - g 0) (additiveLaws.finSum n fun i => f i.succ - g i.succ) =
        Dedekind.add (f 0) (additiveLaws.finSum n fun i => f i.succ) -
          Dedekind.add (g 0) (additiveLaws.finSum n fun i => g i.succ)
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      clear ih
      real_grind

private theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Carrier) :
    additiveLaws.finSum m (fun i => additiveLaws.finSum n (fun j => f i j)) =
      additiveLaws.finSum n (fun j => additiveLaws.finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
      show Dedekind.zero = additiveLaws.finSum n (fun _ => Dedekind.zero)
      rw [show (fun _ : Fin n => Dedekind.zero) = fun _ => (0 : Carrier) by
        funext _; exact Probability.Real.Grind.zero_eq]
      rw [finSum_zero_fn]
      exact Probability.Real.Grind.zero_eq
  | succ m ih =>
      show Dedekind.add (additiveLaws.finSum n fun j => f 0 j)
          (additiveLaws.finSum m fun i => additiveLaws.finSum n fun j => f i.succ j) =
        additiveLaws.finSum n fun j =>
          Dedekind.add (f 0 j) (additiveLaws.finSum m fun i => f i.succ j)
      rw [ih (fun i j => f i.succ j), additiveLaws.finSum_add]

private theorem prod_nonneg {a b : Carrier} (ha : (0 : Carrier) ≤ a) (hb : (0 : Carrier) ≤ b) :
    (0 : Carrier) ≤ a * b := by
  rw [← Probability.Real.Grind.zero_eq] at ha hb ⊢
  exact mul_nonnegative ha hb

private theorem div_nonneg' {a b : Carrier} (ha : (0 : Carrier) ≤ a) (hb : (0 : Carrier) ≤ b) :
    (0 : Carrier) ≤ a / b := by
  rw [← Probability.Real.Grind.zero_eq] at ha hb ⊢
  exact div_nonnegative ha hb

private theorem mul_div_mul_left' {c a b : Carrier} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  have hcb : c * b ≠ 0 := by grind
  have h1 : ((c * a) / (c * b)) * (c * b) = c * a := by grind
  have h2 : (a / b) * b = a := by grind
  have h3 : ((c * a) / (c * b)) * (c * b) = (a / b) * (c * b) := by grind
  grind

/-- Count of active candidates `|S| ≤ B`. -/
def activeCountNat : {B : Nat} → (Fin B → Bool) → Nat
  | 0, _ => 0
  | _ + 1, active => (if active 0 then 1 else 0) + activeCountNat (fun i => active i.succ)

/-- Active candidate count never exceeds the candidate budget `B`. -/
theorem activeCountNat_le_budget : ∀ {B : Nat} (active : Fin B → Bool), activeCountNat active ≤ B
  | 0, _ => Nat.le_refl 0
  | _ + 1, active => by
      have ih := activeCountNat_le_budget (fun i => active i.succ)
      unfold activeCountNat
      cases active 0 <;> simp <;> omega

/-- An all-false mask has active count zero. -/
theorem activeCountNat_zero_of_all_false :
    ∀ {B : Nat} {active : Fin B → Bool}, (∀ i, active i = false) → activeCountNat active = 0
  | 0, _, _ => rfl
  | _ + 1, active, allFalse => by
      unfold activeCountNat
      rw [allFalse 0, activeCountNat_zero_of_all_false (fun i => allFalse i.succ)]
      rfl

/-- Positive active count witnesses at least one active candidate index. -/
theorem exists_active_of_count_pos :
    ∀ {B : Nat} {active : Fin B → Bool}, 0 < activeCountNat active → ∃ i : Fin B, active i = true
  | 0, _, pos => by simp [activeCountNat] at pos
  | _ + 1, active, pos => by
      cases h0 : active 0
      · have restPos : 0 < activeCountNat (fun i => active i.succ) := by
          simp [activeCountNat, h0] at pos
          exact pos
        obtain ⟨i, hi⟩ := exists_active_of_count_pos restPos
        exact ⟨i.succ, hi⟩
      · exact ⟨0, h0⟩

noncomputable section Weights

/-- Unnormalized weight `exp(sNone)` of the explicit `"none"` fallback event. -/
def unnormNone (sNone : Carrier) : Carrier :=
  exp sNone

/-- Unnormalized weight of candidate slot `i`: `exp(scores i)` if active, `0` otherwise. -/
def unnormCand {B : Nat} (active : Fin B → Bool) (scores : Fin B → Carrier)
    (i : Fin B) : Carrier :=
  if active i then exp (scores i) else 0

/-- Partition function `Z = exp(sNone) + ∑_{i ∈ S} exp(scores i)`. -/
def partitionZ {B : Nat} (sNone : Carrier) (active : Fin B → Bool)
    (scores : Fin B → Carrier) : Carrier :=
  unnormNone sNone + additiveLaws.finSum B (unnormCand active scores)

/-- Normalized `"none"` fallback probability `π_none = exp(sNone) / Z`. -/
def piNone {B : Nat} (sNone : Carrier) (active : Fin B → Bool)
    (scores : Fin B → Carrier) : Carrier :=
  unnormNone sNone / partitionZ sNone active scores

/-- Normalized candidate probability `π_i = 1_{active i} exp(scores i) / Z`. -/
def piCand {B : Nat} (sNone : Carrier) (active : Fin B → Bool)
    (scores : Fin B → Carrier) (i : Fin B) : Carrier :=
  unnormCand active scores i / partitionZ sNone active scores

/-- `exp(sNone)` is strictly positive for any log-score `sNone`. -/
theorem unnormNone_pos (sNone : Carrier) : (0 : Carrier) < unnormNone sNone := by
  have h := exp_positive sNone
  rwa [Probability.Real.Grind.zero_eq] at h

/-- Every unnormalized candidate weight is nonnegative. -/
theorem unnormCand_nonneg {B : Nat} (active : Fin B → Bool) (scores : Fin B → Carrier)
    (i : Fin B) : (0 : Carrier) ≤ unnormCand active scores i := by
  unfold unnormCand
  split
  · have h := exp_positive (scores i)
    rw [Probability.Real.Grind.zero_eq] at h
    exact h.1
  · exact le_refl 0

/-- The partition function `Z` is strictly positive for every mask (including `S = ∅`). -/
@[trust_claim] theorem partitionZ_pos {B : Nat} (sNone : Carrier)
    (active : Fin B → Bool) (scores : Fin B → Carrier) :
    (0 : Carrier) < partitionZ sNone active scores := by
  have hNone := unnormNone_pos sNone
  have hCand := finSum_nonneg (unnormCand_nonneg active scores)
  unfold partitionZ
  grind

/-- The `"none"` fallback probability is strictly positive. -/
@[trust_claim] theorem piNone_pos {B : Nat} (sNone : Carrier)
    (active : Fin B → Bool) (scores : Fin B → Carrier) :
    (0 : Carrier) < piNone sNone active scores := by
  have hN := unnormNone_pos sNone
  have hZ := partitionZ_pos sNone active scores
  unfold piNone
  rw [← Probability.Real.Grind.zero_eq] at hN hZ ⊢
  exact div_positive hN hZ

/-- Every candidate weight `π_i` is nonnegative. -/
@[trust_claim] theorem piCand_nonneg {B : Nat} (sNone : Carrier)
    (active : Fin B → Bool) (scores : Fin B → Carrier) (i : Fin B) :
    (0 : Carrier) ≤ piCand sNone active scores i :=
  div_nonneg' (unnormCand_nonneg active scores i) (partitionZ_pos sNone active scores).1

/-- Inactive candidates always receive zero weight. -/
@[trust_claim] theorem piCand_inactive {B : Nat} (sNone : Carrier)
    (active : Fin B → Bool) (scores : Fin B → Carrier) {i : Fin B} (inactive : active i = false) :
    piCand sNone active scores i = 0 := by
  unfold piCand unnormCand
  rw [inactive]
  simp only [Bool.false_eq_true, ↓reduceIte]
  grind

/-- Exact normalization of the `"none"` fallback and candidate weights:
`π_none + ∑_{i : Fin B} π_i = 1`. -/
@[trust_claim] theorem pointerWeights_sum_one {B : Nat} (sNone : Carrier)
    (active : Fin B → Bool) (scores : Fin B → Carrier) :
    piNone sNone active scores + additiveLaws.finSum B (piCand sNone active scores) = 1 := by
  have hZPos := partitionZ_pos sNone active scores
  have hZNe : partitionZ sNone active scores ≠ 0 := by grind
  unfold piNone piCand
  rw [finSum_div_right]
  unfold partitionZ at hZNe ⊢
  grind

/-- Clean abstention on an empty candidate set (`S = ∅`): `π_none = 1` and
every `π_i = 0`, for every fallback log-score `sNone`. -/
@[trust_claim] theorem pointerWeights_empty_abstains {B : Nat} (sNone : Carrier)
    {active : Fin B → Bool} (scores : Fin B → Carrier) (allFalse : ∀ i, active i = false) :
    piNone sNone active scores = 1 ∧ ∀ i, piCand sNone active scores i = 0 := by
  have allZero : ∀ i, piCand sNone active scores i = 0 := fun i =>
    piCand_inactive sNone active scores (allFalse i)
  have hSum := pointerWeights_sum_one sNone active scores
  rw [finSum_congr allZero, finSum_zero_fn] at hSum
  exact ⟨by grind, allZero⟩

/-- Shift invariance of max-shifted softmax: subtracting any `shift` from both
`sNone` and all candidate scores leaves `(π_none, π_i)` unchanged. -/
@[trust_claim] theorem pointerWeights_shift_invariant {B : Nat} (sNone : Carrier)
    (active : Fin B → Bool) (scores : Fin B → Carrier) (shift : Carrier) :
    let wNoneS := exp (sNone - shift)
    let wCandS := fun i : Fin B => if active i then exp (scores i - shift) else 0
    let zS := wNoneS + additiveLaws.finSum B wCandS
    wNoneS / zS = piNone sNone active scores ∧
      ∀ i : Fin B, wCandS i / zS = piCand sNone active scores i := by
  intro wNoneS wCandS zS
  have factorPos : (0 : Carrier) < exp (-shift) := by
    have h := exp_positive (-shift)
    rwa [Probability.Real.Grind.zero_eq] at h
  have factorNe : exp (-shift) ≠ 0 := by grind
  have expShift : ∀ x : Carrier, exp (x - shift) = exp (-shift) * exp x := fun x => by
    have h : x - shift = add (neg shift) x := by real_grind
    rw [h, exp_add]
    rfl
  have hNoneEq : wNoneS = exp (-shift) * unnormNone sNone := expShift sNone
  have hCandEq : ∀ i, wCandS i = exp (-shift) * unnormCand active scores i := fun i => by
    show (if active i then exp (scores i - shift) else 0) =
      exp (-shift) * (if active i then exp (scores i) else 0)
    cases active i
    · simp; grind
    · simp [expShift (scores i)]
  have hZEq : zS = exp (-shift) * partitionZ sNone active scores := by
    show wNoneS + additiveLaws.finSum B wCandS =
      exp (-shift) * (unnormNone sNone + additiveLaws.finSum B (unnormCand active scores))
    rw [hNoneEq, finSum_congr hCandEq, finSum_mul_left]
    grind
  have hZPos := partitionZ_pos sNone active scores
  have hZNe : partitionZ sNone active scores ≠ 0 := by grind
  refine ⟨?_, fun i => ?_⟩
  · rw [hNoneEq, hZEq]
    unfold piNone
    exact mul_div_mul_left' factorNe hZNe
  · rw [hCandEq i, hZEq]
    unfold piCand
    exact mul_div_mul_left' factorNe hZNe

/-- Exact Bernoulli-logit link for the `"none"` event: whenever at least one
candidate is active (`|S| > 0`), `π_none = σ(sNone - logSumExp_{a ∈ S} s_a)`
where `σ(η) = 1 / (1 + exp(-η))`. -/
@[trust_claim] theorem piNone_eq_logistic_margin {B : Nat} (sNone : Carrier)
    {active : Fin B → Bool} (scores : Fin B → Carrier) (hasCand : 0 < activeCountNat active) :
    let sumCand := additiveLaws.finSum B (unnormCand active scores)
    let lseCand := logIntegral sumCand
    let margin := sNone - lseCand
    piNone sNone active scores = inverse (1 + exp (-margin)) := by
  intro sumCand lseCand margin
  obtain ⟨idx, hIdx⟩ := exists_active_of_count_pos hasCand
  have sumCandPos : (0 : Carrier) < sumCand := by
    have singlePos : (0 : Carrier) < unnormCand active scores idx := by
      unfold unnormCand
      rw [hIdx]
      simp only [↓reduceIte]
      have h := exp_positive (scores idx)
      rwa [Probability.Real.Grind.zero_eq] at h
    have leSum : ∀ (n : Nat) (f : Fin n → Carrier) (k : Fin n),
        (∀ j, (0 : Carrier) ≤ f j) → f k ≤ additiveLaws.finSum n f := by
      intro n f k fn
      induction n with
      | zero => exact Fin.elim0 k
      | succ n ih =>
          refine Fin.cases ?_ ?_ k
          · have tailNN := finSum_nonneg (fun j => fn j.succ)
            clear ih fn
            show f 0 ≤ Dedekind.add (f 0) (additiveLaws.finSum n fun j => f j.succ)
            real_grind
          · intro j
            have h0 := fn 0
            have ht := ih (fun r => f r.succ) j (fun r => fn r.succ)
            clear ih fn
            show f j.succ ≤ Dedekind.add (f 0) (additiveLaws.finSum n fun r => f r.succ)
            real_grind
    have hLe := leSum B (unnormCand active scores) idx (unnormCand_nonneg active scores)
    grind
  have sumCandPos' : lt zero sumCand := by rwa [← Probability.Real.Grind.zero_eq] at sumCandPos
  have expLse : exp lseCand = sumCand := exp_log sumCand sumCandPos'
  have expNegMargin : exp (-margin) = sumCand / unnormNone sNone := by
    have eqArg : -margin = add lseCand (neg sNone) := by
      show -(sNone - lseCand) = _
      real_grind
    unfold unnormNone
    rw [eqArg, exp_add, expLse, exp_neg]
    real_grind
  have uPos := unnormNone_pos sNone
  have uNe : unnormNone sNone ≠ 0 := by grind
  have zPos := partitionZ_pos sNone active scores
  have zNe : partitionZ sNone active scores ≠ 0 := by grind
  have denEq : 1 + exp (-margin) = partitionZ sNone active scores / unnormNone sNone := by
    rw [expNegMargin]
    unfold partitionZ
    grind
  rw [denEq]
  unfold piNone
  have rhsNe : partitionZ sNone active scores / unnormNone sNone ≠ 0 := by grind
  have invId : inverse (partitionZ sNone active scores / unnormNone sNone) =
      unnormNone sNone / partitionZ sNone active scores := by
    have hProd : (partitionZ sNone active scores / unnormNone sNone) *
        (unnormNone sNone / partitionZ sNone active scores) = 1 := by grind
    have hInv := mul_inverse_cancel (value := partitionZ sNone active scores / unnormNone sNone)
      (by rwa [Probability.Real.Grind.zero_eq])
    real_grind
  exact invId.symm

/-! ### Mean-Field Voting Marginal & Convexity / KL-Dominance -/

/-- Mean-field voting predictive distribution over `Fin (V + 1)`:
`p_vote(y) = π_none · p_base(y) + ∑_{i : Fin B} π_i · p_emit(i, y)`. -/
def votingProb {B V : Nat} (wNone : Carrier) (wCand : Fin B → Carrier)
    (pBase : Fin (V + 1) → Carrier) (pEmit : Fin B → Fin (V + 1) → Carrier)
    (y : Fin (V + 1)) : Carrier :=
  wNone * pBase y + additiveLaws.finSum B (fun i => wCand i * pEmit i y)

/-- Non-negativity of the mean-field voting distribution. -/
@[trust_claim] theorem votingProb_nonneg {B V : Nat} {wNone : Carrier} {wCand : Fin B → Carrier}
    {pBase : Fin (V + 1) → Carrier} {pEmit : Fin B → Fin (V + 1) → Carrier}
    (wNoneNN : (0 : Carrier) ≤ wNone) (wCandNN : ∀ i, (0 : Carrier) ≤ wCand i)
    (baseNN : ∀ y, (0 : Carrier) ≤ pBase y) (emitNN : ∀ i y, (0 : Carrier) ≤ pEmit i y)
    (y : Fin (V + 1)) :
    (0 : Carrier) ≤ votingProb wNone wCand pBase pEmit y := by
  have h1 := prod_nonneg wNoneNN (baseNN y)
  have h2 := finSum_nonneg fun i => prod_nonneg (wCandNN i) (emitNN i y)
  unfold votingProb
  grind

/-- Strict positivity of `votingProb y` whenever `wNone > 0` and `pBase y > 0`. -/
@[trust_claim] theorem votingProb_pos {B V : Nat} {wNone : Carrier} {wCand : Fin B → Carrier}
    {pBase : Fin (V + 1) → Carrier} {pEmit : Fin B → Fin (V + 1) → Carrier} {y : Fin (V + 1)}
    (wNonePos : (0 : Carrier) < wNone) (wCandNN : ∀ i, (0 : Carrier) ≤ wCand i)
    (basePos : (0 : Carrier) < pBase y) (emitNN : ∀ i, (0 : Carrier) ≤ pEmit i y) :
    (0 : Carrier) < votingProb wNone wCand pBase pEmit y := by
  have h1 : (0 : Carrier) < wNone * pBase y := by
    rw [← Probability.Real.Grind.zero_eq] at wNonePos basePos ⊢
    exact mul_positive wNonePos basePos
  have h2 := finSum_nonneg fun i => prod_nonneg (wCandNN i) (emitNN i)
  unfold votingProb
  grind

/-- Exact normalization of the mean-field voting distribution:
`∑_y p_vote(y) = 1` whenever `π_none + ∑_i π_i = 1`, `∑_y p_base(y) = 1`, and
each `∑_y p_emit(i, y) = 1`. -/
@[trust_claim] theorem votingProb_sum_one {B V : Nat} {wNone : Carrier} {wCand : Fin B → Carrier}
    {pBase : Fin (V + 1) → Carrier} {pEmit : Fin B → Fin (V + 1) → Carrier}
    (wSum : wNone + additiveLaws.finSum B wCand = 1)
    (baseSum : additiveLaws.finSum (V + 1) pBase = 1)
    (emitSum : ∀ i, additiveLaws.finSum (V + 1) (pEmit i) = 1) :
    additiveLaws.finSum (V + 1) (votingProb wNone wCand pBase pEmit) = 1 := by
  unfold votingProb
  rw [finSum_add_grind, finSum_mul_left, baseSum, finSum_swap]
  have eachTerm : ∀ i : Fin B,
      additiveLaws.finSum (V + 1) (fun y => wCand i * pEmit i y) = wCand i := fun i => by
    rw [finSum_mul_left, emitSum i]
    grind
  rw [finSum_congr eachTerm]
  grind

/-- On an empty candidate set (`S = ∅`), the voting distribution equals `pBase`
identically. -/
@[trust_claim] theorem votingProb_empty_eq_base {B V : Nat} (sNone : Carrier)
    {active : Fin B → Bool} (scores : Fin B → Carrier) (allFalse : ∀ i, active i = false)
    (pBase : Fin (V + 1) → Carrier) (pEmit : Fin B → Fin (V + 1) → Carrier) (y : Fin (V + 1)) :
    votingProb (piNone sNone active scores) (piCand sNone active scores) pBase pEmit y =
      pBase y := by
  obtain ⟨hNone, hCand⟩ := pointerWeights_empty_abstains sNone scores allFalse
  unfold votingProb
  have zeros : ∀ i, piCand sNone active scores i * pEmit i y = 0 := fun i => by
    rw [hCand i]; grind
  rw [hNone, finSum_congr zeros, finSum_zero_fn]
  grind

private theorem log_ratio_le {a b : Carrier} (aPos : (0 : Carrier) < a) (bPos : (0 : Carrier) < b) :
    logIntegral a - logIntegral b ≤ a / b - 1 := by
  have aPos' : lt zero a := by rwa [← Probability.Real.Grind.zero_eq] at aPos
  have bPos' : lt zero b := by rwa [← Probability.Real.Grind.zero_eq] at bPos
  have invBPos : lt zero (inverse b) := inverse_of_positive_positive bPos'
  have qPos : lt zero (div a b) := div_positive aPos' bPos'
  have tangent := exp_tangent (logIntegral (div a b))
  rw [exp_log (div a b) qPos, div_eq_mul_inverse, log_mul a (inverse b) aPos' invBPos,
    log_inverse b bPos'] at tangent
  real_grind

/-- Pointwise log-concavity (Jensen inequality) for the mean-field voting
mixture: `π_none · log p_base(y) + ∑_i π_i · log p_emit(i, y) ≤ log p_vote(y)`. -/
@[trust_claim] theorem votingProb_log_ge_expected_log {B V : Nat}
    {wNone : Carrier} {wCand : Fin B → Carrier}
    {pBase : Fin (V + 1) → Carrier} {pEmit : Fin B → Fin (V + 1) → Carrier}
    (wNonePos : (0 : Carrier) < wNone) (wCandNN : ∀ i, (0 : Carrier) ≤ wCand i)
    (wSum : wNone + additiveLaws.finSum B wCand = 1)
    {y : Fin (V + 1)} (basePos : (0 : Carrier) < pBase y)
    (emitPos : ∀ i, (0 : Carrier) < pEmit i y) :
    wNone * logIntegral (pBase y) +
        additiveLaws.finSum B (fun i => wCand i * logIntegral (pEmit i y)) ≤
      logIntegral (votingProb wNone wCand pBase pEmit y) := by
  let pv := votingProb wNone wCand pBase pEmit y
  have pvPos : (0 : Carrier) < pv :=
    votingProb_pos wNonePos wCandNN basePos (fun i => (emitPos i).1)
  have pvNe : pv ≠ 0 := by grind
  have hBase : wNone * (logIntegral (pBase y) - logIntegral pv) ≤ wNone * (pBase y / pv - 1) := by
    have t := log_ratio_le basePos pvPos
    have h := prod_nonneg wNonePos.1
      (show (0 : Carrier) ≤ (pBase y / pv - 1) - (logIntegral (pBase y) - logIntegral pv) by grind)
    grind
  have hCand : ∀ i, wCand i * (logIntegral (pEmit i y) - logIntegral pv) ≤
      wCand i * (pEmit i y / pv - 1) := fun i => by
    have t := log_ratio_le (emitPos i) pvPos
    have h := prod_nonneg (wCandNN i)
      (show (0 : Carrier) ≤ (pEmit i y / pv - 1) - (logIntegral (pEmit i y) - logIntegral pv) by grind)
    grind
  have hCandSum := finSum_le hCand
  have lhsEq :
      wNone * (logIntegral (pBase y) - logIntegral pv) +
          additiveLaws.finSum B (fun i => wCand i * (logIntegral (pEmit i y) - logIntegral pv)) =
        (wNone * logIntegral (pBase y) +
          additiveLaws.finSum B (fun i => wCand i * logIntegral (pEmit i y))) -
          logIntegral pv := by
    have expand : ∀ i, wCand i * (logIntegral (pEmit i y) - logIntegral pv) =
        wCand i * logIntegral (pEmit i y) - logIntegral pv * wCand i := fun i => by grind
    rw [finSum_congr expand, finSum_sub, finSum_mul_left]
    grind
  have rhsEq :
      wNone * (pBase y / pv - 1) +
          additiveLaws.finSum B (fun i => wCand i * (pEmit i y / pv - 1)) = 0 := by
    have expand : ∀ i, wCand i * (pEmit i y / pv - 1) =
        (wCand i * pEmit i y) / pv - wCand i := fun i => by grind
    rw [finSum_congr expand, finSum_sub, finSum_div_right]
    have pvDef : wNone * pBase y + additiveLaws.finSum B (fun i => wCand i * pEmit i y) = pv := rfl
    grind
  grind

/-- Finite discrete KL divergence `KL(q ‖ p) = ∑_y q(y) · log(q(y) / p(y))`
on `Fin (V + 1)` (with `0 · log 0 = 0`). -/
def finiteKL {V : Nat} (q p : Fin (V + 1) → Carrier) : Carrier := by
  classical
  exact additiveLaws.finSum (V + 1) fun y =>
    if q y = 0 then 0 else q y * (logIntegral (q y) - logIntegral (p y))

/-- Gibbs' inequality: `KL(q ‖ p) ≥ 0` for discrete probability distributions
`q, p` on `Fin (V + 1)` with `p > 0`. -/
@[trust_claim] theorem finiteKL_nonneg {V : Nat} {q p : Fin (V + 1) → Carrier}
    (qNN : ∀ y, (0 : Carrier) ≤ q y) (qSum : additiveLaws.finSum (V + 1) q = 1)
    (pPos : ∀ y, (0 : Carrier) < p y) (pSum : additiveLaws.finSum (V + 1) p = 1) :
    (0 : Carrier) ≤ finiteKL q p := by
  classical
  unfold finiteKL
  have termBound : ∀ y : Fin (V + 1),
      q y - p y ≤ (if q y = 0 then 0 else q y * (logIntegral (q y) - logIntegral (p y))) := fun y => by
    by_cases h0 : q y = 0
    · rw [ite_eq_left h0, h0]
      have hp := (pPos y).1
      grind
    · rw [ite_eq_right h0]
      have qPos : (0 : Carrier) < q y := by
        have hnn := qNN y
        have : q y ≠ 0 := h0
        grind
      have t := log_ratio_le (pPos y) qPos
      have h := prod_nonneg qPos.1
        (show (0 : Carrier) ≤ (p y / q y - 1) - (logIntegral (p y) - logIntegral (q y)) by grind)
      have qNe : q y ≠ 0 := h0
      have hEq : q y * (p y / q y - 1 - (logIntegral (p y) - logIntegral (q y))) =
          p y - q y + q y * (logIntegral (q y) - logIntegral (p y)) := by grind
      rw [hEq] at h
      grind
  have sumBound := finSum_le termBound
  rw [finSum_sub, qSum, pSum] at sumBound
  grind

/-- Exact convexity and KL-dominance of the mean-field voting distribution over
expected component KL divergence:
`KL(q ‖ p_vote) ≤ π_none · KL(q ‖ p_base) + ∑_i π_i · KL(q ‖ p_emit i)`. -/
@[trust_claim] theorem kl_voting_le_expected_component_kl {B V : Nat}
    {wNone : Carrier} {wCand : Fin B → Carrier}
    {q pBase : Fin (V + 1) → Carrier} {pEmit : Fin B → Fin (V + 1) → Carrier}
    (wNonePos : (0 : Carrier) < wNone) (wCandNN : ∀ i, (0 : Carrier) ≤ wCand i)
    (wSum : wNone + additiveLaws.finSum B wCand = 1)
    (qNN : ∀ y, (0 : Carrier) ≤ q y)
    (basePos : ∀ y, (0 : Carrier) < pBase y)
    (emitPos : ∀ i y, (0 : Carrier) < pEmit i y) :
    finiteKL q (votingProb wNone wCand pBase pEmit) ≤
      wNone * finiteKL q pBase + additiveLaws.finSum B (fun i => wCand i * finiteKL q (pEmit i)) := by
  classical
  unfold finiteKL
  rw [← finSum_mul_left]
  have expandInner : ∀ i : Fin B,
      wCand i * additiveLaws.finSum (V + 1)
          (fun y => if q y = 0 then 0 else q y * (logIntegral (q y) - logIntegral (pEmit i y))) =
        additiveLaws.finSum (V + 1)
          (fun y => wCand i * (if q y = 0 then 0 else q y * (logIntegral (q y) - logIntegral (pEmit i y)))) :=
    fun i => (finSum_mul_left (V + 1) (wCand i) _).symm
  rw [finSum_congr expandInner, finSum_swap, ← finSum_add_grind]
  refine finSum_le fun y => ?_
  by_cases h0 : q y = 0
  · simp only [h0, ↓reduceIte]
    have zAll : ∀ i, wCand i * (0 : Carrier) = 0 := fun i => by grind
    rw [finSum_congr zAll, finSum_zero_fn]
    grind
  · simp only [h0, ↓reduceIte]
    have jensen := votingProb_log_ge_expected_log wNonePos wCandNN wSum (basePos y) (fun i => emitPos i y)
    have hScaled := prod_nonneg (qNN y)
      (show (0 : Carrier) ≤ logIntegral (votingProb wNone wCand pBase pEmit y) -
        (wNone * logIntegral (pBase y) +
          additiveLaws.finSum B (fun i => wCand i * logIntegral (pEmit i y))) by grind)
    have rhsExpand :
        additiveLaws.finSum B (fun i => wCand i * (q y * (logIntegral (q y) - logIntegral (pEmit i y)))) =
          q y * logIntegral (q y) * additiveLaws.finSum B wCand -
            q y * additiveLaws.finSum B (fun i => wCand i * logIntegral (pEmit i y)) := by
      have step : ∀ i, wCand i * (q y * (logIntegral (q y) - logIntegral (pEmit i y))) =
          (q y * logIntegral (q y)) * wCand i - q y * (wCand i * logIntegral (pEmit i y)) := fun i => by
        grind
      rw [finSum_congr step, finSum_sub, finSum_mul_left, finSum_mul_left]
    rw [rhsExpand]
    have hEq :
        q y * (logIntegral (votingProb wNone wCand pBase pEmit y) -
            (wNone * logIntegral (pBase y) +
              additiveLaws.finSum B (fun i => wCand i * logIntegral (pEmit i y)))) =
          (wNone * (q y * (logIntegral (q y) - logIntegral (pBase y))) +
            (q y * logIntegral (q y) * additiveLaws.finSum B wCand -
              q y * additiveLaws.finSum B (fun i => wCand i * logIntegral (pEmit i y)))) -
            q y * (logIntegral (q y) - logIntegral (votingProb wNone wCand pBase pEmit y)) := by
      grind
    rw [hEq] at hScaled
    grind

/-- Exact Pythagorean decomposition of expected component KL around the
mean-field voting marginal `p_vote`:
`E_a[KL(p(·|a) ‖ r)] = E_a[KL(p(·|a) ‖ p_vote)] + KL(p_vote ‖ r)`. -/
@[trust_claim] theorem expected_kl_pythagorean {B V : Nat}
    {wNone : Carrier} {wCand : Fin B → Carrier}
    {pBase r : Fin (V + 1) → Carrier} {pEmit : Fin B → Fin (V + 1) → Carrier}
    (wNonePos : (0 : Carrier) < wNone) (wCandNN : ∀ i, (0 : Carrier) ≤ wCand i)
    (basePos : ∀ y, (0 : Carrier) < pBase y)
    (emitPos : ∀ i y, (0 : Carrier) < pEmit i y) :
    let pVote := votingProb wNone wCand pBase pEmit
    wNone * finiteKL pBase r + additiveLaws.finSum B (fun i => wCand i * finiteKL (pEmit i) r) =
      (wNone * finiteKL pBase pVote +
        additiveLaws.finSum B (fun i => wCand i * finiteKL (pEmit i) pVote)) +
        finiteKL pVote r := by
  classical
  intro pVote
  unfold finiteKL
  have baseNe : ∀ y, pBase y ≠ 0 := fun y => by have h := basePos y; grind
  have emitNe : ∀ i y, pEmit i y ≠ 0 := fun i y => by have h := emitPos i y; grind
  have voteNe : ∀ y, pVote y ≠ 0 := fun y => by
    have h := votingProb_pos wNonePos wCandNN (basePos y) (fun i => (emitPos i y).1)
    grind
  have rewriteSide : ∀ target : Fin (V + 1) → Carrier,
      wNone * additiveLaws.finSum (V + 1)
          (fun y => if pBase y = 0 then 0 else pBase y * (logIntegral (pBase y) - logIntegral (target y))) +
        additiveLaws.finSum B (fun i => wCand i * additiveLaws.finSum (V + 1)
          (fun y => if pEmit i y = 0 then 0 else pEmit i y * (logIntegral (pEmit i y) - logIntegral (target y)))) =
      additiveLaws.finSum (V + 1)
        (fun y => wNone * (pBase y * logIntegral (pBase y)) +
          additiveLaws.finSum B (fun i => wCand i * (pEmit i y * logIntegral (pEmit i y))) -
          pVote y * logIntegral (target y)) := fun target => by
    rw [← finSum_mul_left]
    have innerEq : ∀ i, wCand i * additiveLaws.finSum (V + 1)
        (fun y => if pEmit i y = 0 then 0 else pEmit i y * (logIntegral (pEmit i y) - logIntegral (target y))) =
        additiveLaws.finSum (V + 1) (fun y => wCand i * (pEmit i y * (logIntegral (pEmit i y) - logIntegral (target y)))) :=
      fun i => by
        rw [← finSum_mul_left]
        exact finSum_congr fun y => by rw [ite_eq_right (emitNe i y)]
    rw [finSum_congr innerEq, finSum_swap, ← finSum_add_grind]
    refine finSum_congr fun y => ?_
    rw [ite_eq_right (baseNe y)]
    have splitCand : additiveLaws.finSum B
        (fun i => wCand i * (pEmit i y * (logIntegral (pEmit i y) - logIntegral (target y)))) =
        additiveLaws.finSum B (fun i => wCand i * (pEmit i y * logIntegral (pEmit i y))) -
        logIntegral (target y) * additiveLaws.finSum B (fun i => wCand i * pEmit i y) := by
      have step : ∀ i, wCand i * (pEmit i y * (logIntegral (pEmit i y) - logIntegral (target y))) =
          wCand i * (pEmit i y * logIntegral (pEmit i y)) -
          logIntegral (target y) * (wCand i * pEmit i y) := fun i => by grind
      rw [finSum_congr step, finSum_sub, finSum_mul_left]
    rw [splitCand]
    have pvDef : pVote y = wNone * pBase y + additiveLaws.finSum B (fun i => wCand i * pEmit i y) := rfl
    rw [pvDef]
    grind
  rw [rewriteSide r, rewriteSide pVote]
  have klVote : additiveLaws.finSum (V + 1)
      (fun y => if pVote y = 0 then 0 else pVote y * (logIntegral (pVote y) - logIntegral (r y))) =
      additiveLaws.finSum (V + 1) (fun y => pVote y * logIntegral (pVote y) - pVote y * logIntegral (r y)) :=
    finSum_congr fun y => by rw [ite_eq_right (voteNe y)]; grind
  rw [klVote, ← finSum_add_grind]
  exact finSum_congr fun y => by grind

/-- Mean-field M-projection optimality: the voting distribution `p_vote`
minimizes expected KL divergence `E_a[KL(p(·|a) ‖ r)]` over all positive
predictive distributions `r` on `Fin (V + 1)`. -/
@[trust_claim] theorem votingProb_minimizes_expected_kl {B V : Nat}
    {wNone : Carrier} {wCand : Fin B → Carrier}
    {pBase r : Fin (V + 1) → Carrier} {pEmit : Fin B → Fin (V + 1) → Carrier}
    (wNonePos : (0 : Carrier) < wNone) (wCandNN : ∀ i, (0 : Carrier) ≤ wCand i)
    (wSum : wNone + additiveLaws.finSum B wCand = 1)
    (basePos : ∀ y, (0 : Carrier) < pBase y) (baseSum : additiveLaws.finSum (V + 1) pBase = 1)
    (emitPos : ∀ i y, (0 : Carrier) < pEmit i y)
    (emitSum : ∀ i, additiveLaws.finSum (V + 1) (pEmit i) = 1)
    (rPos : ∀ y, (0 : Carrier) < r y) (rSum : additiveLaws.finSum (V + 1) r = 1) :
    let pVote := votingProb wNone wCand pBase pEmit
    wNone * finiteKL pBase pVote + additiveLaws.finSum B (fun i => wCand i * finiteKL (pEmit i) pVote) ≤
      wNone * finiteKL pBase r + additiveLaws.finSum B (fun i => wCand i * finiteKL (pEmit i) r) := by
  intro pVote
  have pyth := expected_kl_pythagorean (r := r) wNonePos wCandNN basePos emitPos
  have voteNN : ∀ y, (0 : Carrier) ≤ pVote y :=
    votingProb_nonneg wNonePos.1 wCandNN (fun y => (basePos y).1) (fun i y => (emitPos i y).1)
  have voteSum : additiveLaws.finSum (V + 1) pVote = 1 :=
    votingProb_sum_one wSum baseSum emitSum
  have klNN := finiteKL_nonneg voteNN voteSum rPos rSum
  grind

/-! ### Exact Truncation Perturbation Bounds for Pruned Support `S` -/

/-- Exact pointwise truncation bound: when an untruncated mixture marginal
decomposes as `p_full(y) = (1 - δ) · p_trunc(y) + δ · p_tail(y)` with pruned
tail mass `δ ≥ 0`, every symbol's predictive probability shifts by at most `δ`
and `p_full` lies in `[(1 - δ) · p_trunc, (1 - δ) · p_trunc + δ]`. -/
@[trust_claim] theorem truncated_voting_pointwise_error {V : Nat} {δ : Carrier}
    (δNN : (0 : Carrier) ≤ δ)
    {pTrunc pTail : Fin (V + 1) → Carrier}
    (truncBounds : ∀ y, (0 : Carrier) ≤ pTrunc y ∧ pTrunc y ≤ 1)
    (tailBounds : ∀ y, (0 : Carrier) ≤ pTail y ∧ pTail y ≤ 1)
    (y : Fin (V + 1)) :
    let pFull := (1 - δ) * pTrunc y + δ * pTail y
    abs (pFull - pTrunc y) ≤ δ ∧
      (1 - δ) * pTrunc y ≤ pFull ∧
      pFull ≤ (1 - δ) * pTrunc y + δ := by
  intro pFull
  have ⟨trNN, trLe1⟩ := truncBounds y
  have ⟨taNN, taLe1⟩ := tailBounds y
  have diffEq : pFull - pTrunc y = δ * (pTail y - pTrunc y) := by
    show (1 - δ) * pTrunc y + δ * pTail y - pTrunc y = _
    grind
  have lo : -δ ≤ δ * (pTail y - pTrunc y) := by
    have h := prod_nonneg δNN (show (0 : Carrier) ≤ (pTail y - pTrunc y) + 1 by grind)
    grind
  have hi : δ * (pTail y - pTrunc y) ≤ δ := by
    have h := prod_nonneg δNN (show (0 : Carrier) ≤ 1 - (pTail y - pTrunc y) by grind)
    grind
  have tailProdNN := prod_nonneg δNN taNN
  have tailProdLe : δ * pTail y ≤ δ := by
    have h := prod_nonneg δNN (show (0 : Carrier) ≤ 1 - pTail y by grind)
    grind
  refine ⟨?_, ?_, ?_⟩
  · rw [diffEq]
    exact abs_le.mpr ⟨by real_grind, by real_grind⟩
  · show (1 - δ) * pTrunc y ≤ (1 - δ) * pTrunc y + δ * pTail y
    grind
  · show (1 - δ) * pTrunc y + δ * pTail y ≤ (1 - δ) * pTrunc y + δ
    grind

/-- Exact `L1` (twice total variation) truncation bound:
`∑_y |p_full(y) - p_trunc(y)| ≤ 2 · δ`. -/
@[trust_claim] theorem truncated_voting_l1_error {V : Nat} {δ : Carrier}
    (δNN : (0 : Carrier) ≤ δ)
    {pTrunc pTail : Fin (V + 1) → Carrier}
    (truncNN : ∀ y, (0 : Carrier) ≤ pTrunc y) (truncSum : additiveLaws.finSum (V + 1) pTrunc = 1)
    (tailNN : ∀ y, (0 : Carrier) ≤ pTail y) (tailSum : additiveLaws.finSum (V + 1) pTail = 1) :
    additiveLaws.finSum (V + 1)
        (fun y => abs (((1 - δ) * pTrunc y + δ * pTail y) - pTrunc y)) ≤
      2 * δ := by
  have termLe : ∀ y : Fin (V + 1),
      abs (((1 - δ) * pTrunc y + δ * pTail y) - pTrunc y) ≤ δ * (pTail y + pTrunc y) := fun y => by
    have diffEq : ((1 - δ) * pTrunc y + δ * pTail y) - pTrunc y = δ * (pTail y - pTrunc y) := by grind
    rw [diffEq]
    have lo : -(δ * (pTail y + pTrunc y)) ≤ δ * (pTail y - pTrunc y) := by
      have h := prod_nonneg δNN (show (0 : Carrier) ≤ 2 * pTail y by have := tailNN y; grind)
      grind
    have hi : δ * (pTail y - pTrunc y) ≤ δ * (pTail y + pTrunc y) := by
      have h := prod_nonneg δNN (show (0 : Carrier) ≤ 2 * pTrunc y by have := truncNN y; grind)
      grind
    exact abs_le.mpr ⟨by real_grind, by real_grind⟩
  have sumLe := finSum_le termLe
  rw [finSum_mul_left, finSum_add_grind, tailSum, truncSum] at sumLe
  grind

end Weights

end MathematicalSemantics

/-! ### Part 2: Exact `retained + residual` Pruning Laws over `Circuits/Pruning` -/

section PruningBridge

/-- Latent choice over `B` finite candidate slots plus an explicit `"none"`
fallback event: `inl ()` selects `"none"` and `inr idx` selects candidate `idx`. -/
abbrev PointerLatent (B : Nat) : Ty := .sum .unit (.index [B])

/-- Retention predicate over `PointerLatent B` that always retains `"none"`
(`inl () ↦ true`) and delegates candidate slots `inr pos` to `keepSlot`. -/
def keepWithNone {context : Ctx} {B : Nat}
    (keepSlot : Val (.index [B] :: context) .bool) :
    Val (PointerLatent B :: context) .bool :=
  ch% latent ⊢
    match latent with
    | inl _none => true
    | inr slot => keepSlot slot

/-- Safety preservation for `keepWithNone`. -/
theorem keepWithNone_safe {context : Ctx} {B : Nat}
    {keepSlot : Val (.index [B] :: context) .bool} (slotSafe : Safe keepSlot Set.univ) :
    Safe (keepWithNone keepSlot) Set.univ :=
  Safe.valueSumCases (Safe.var .head) (Safe.bool true)
    (Safe.rename keepSlot _ slotSafe)

/-- The `"none"` fallback branch is never pruned by `keepWithNone`. -/
@[trust_claim] theorem keepWithNone_none_true {context : Ctx} {B : Nat}
    {keepSlot : Val (.index [B] :: context) .bool} (slotSafe : Safe keepSlot Set.univ)
    (input : (environment context).Carrier) :
    meaning (keepWithNone keepSlot) (keepWithNone_safe slotSafe)
      ((Sum.inl () : (space (PointerLatent B)).Carrier), input) = true := by
  unfold keepWithNone
  rw [Safe.Values.valueSumCases_apply _ _ _ (keepWithNone_safe slotSafe)
      (Safe.var .head) (Safe.bool true) (Safe.rename keepSlot _ slotSafe)
      ((Sum.inl () : (space (PointerLatent B)).Carrier), input),
    Space.Operations.sumCases_apply, Safe.Values.var_apply]
  exact Safe.Rules.bool_apply (context := .unit :: PointerLatent B :: context) true (Safe.bool true) _

/-- Exact `retained + residual` decomposition of any finite-support fallback
mixture program `Code.bind prior emit` under retention predicate `keepSlot`,
with `"none"` strictly preserved in the retained branch. -/
@[trust_claim] theorem pointerLawSplit {context : Ctx} {X : QSpace}
    (encode : Hom X (environment context))
    {B : Nat} {priorGrade emitGrade : Grade} {result : Ty}
    (prior : Code context priorGrade (PointerLatent B))
    (keepSlot : Val (.index [B] :: context) .bool)
    (emit : Code (PointerLatent B :: context) emitGrade result)
    (priorSafe : Safe prior Set.univ) (slotSafe : Safe keepSlot Set.univ)
    (emitSafe : Safe emit Set.univ) :
    LawSplit encode (.bind prior emit)
      (retainedProgram prior (keepWithNone keepSlot) emit)
      (residualProgram prior (keepWithNone keepSlot) emit) :=
  latentSplit encode prior (keepWithNone keepSlot) emit priorSafe (keepWithNone_safe slotSafe) emitSafe

/-- Mode (b) certified `IntegralEnvelopeAnswer` for a pruned fallback mixture,
inherited directly from `Pruning.envelopeBindResidualBound`: brackets the exact
untruncated integral inside `[I_retained, I_retained + priorResidualUpper * emitResidualUpper]`
with zero silent zeroing. -/
@[macro_inline, trust_claim] def pointerPrunedEnvelope {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {B : Nat} {priorGrade emitGrade : Grade} {result : Ty}
    {prior : Code context priorGrade (PointerLatent B)}
    {keepSlot : Val (.index [B] :: context) .bool}
    {emit : Code (PointerLatent B :: context) emitGrade result}
    {integrand : (space result).Carrier → ENNReal}
    (integrandMeas : ENNRealMeasurable (space result).toMeasurable integrand)
    (priorSafe : Safe prior Set.univ) (slotSafe : Safe keepSlot Set.univ)
    (emitSafe : Safe emit Set.univ)
    (retainedInt : IntegralAnswer encode (retainedProgram prior (keepWithNone keepSlot) emit) integrand)
    (priorResidualUpper emitResidualUpper : Scalar context)
    (priorResBound : ∀ x,
      ENNReal.le
        (lintegral (Laws.embed priorGrade (space (PointerLatent B)) (meaning prior priorSafe (encode x))).val
          (fun a => match (meaning (keepWithNone keepSlot) (keepWithNone_safe slotSafe) (a, encode x) : Bool) with
            | true => ENNReal.zero | false => ENNReal.one))
        (ENNReal.finite (priorResidualUpper.eval (encode x))))
    (emitResBound : ∀ x a,
      meaning (keepWithNone keepSlot) (keepWithNone_safe slotSafe) (a, encode x) = false →
      ENNReal.le
        (lintegral (Laws.embed emitGrade (space result) (meaning emit emitSafe (a, encode x))).val
          integrand)
        (ENNReal.finite (emitResidualUpper.eval (encode x)))) :
    IntegralEnvelopeAnswer encode (.bind prior emit) integrand :=
  envelopeBindResidualBound integrandMeas priorSafe (keepWithNone_safe slotSafe) emitSafe
    retainedInt priorResidualUpper emitResidualUpper priorResBound emitResBound

/-- Mode (b) certified `MassEnvelopeAnswer` for a pruned fallback mixture given
exact retained mass and certified tail mass upper bound `residualUpper`. -/
@[macro_inline, trust_claim] def pointerPrunedMassEnvelope {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {B : Nat} {priorGrade emitGrade : Grade} {result : Ty}
    {prior : Code context priorGrade (PointerLatent B)}
    {keepSlot : Val (.index [B] :: context) .bool}
    {emit : Code (PointerLatent B :: context) emitGrade result}
    (priorSafe : Safe prior Set.univ) (slotSafe : Safe keepSlot Set.univ)
    (emitSafe : Safe emit Set.univ)
    (retainedMass : IntegralAnswer encode (retainedProgram prior (keepWithNone keepSlot) emit)
      (fun _ => ENNReal.one))
    (residualUpper : Scalar context)
    (residualBound : ∀ x,
      ENNReal.le
        (SFinite.mass (space result)
          (Laws.embed (Grade.join priorGrade .sfin) (space result)
            (meaning (residualProgram prior (keepWithNone keepSlot) emit)
              (pointerLawSplit encode prior keepSlot emit priorSafe slotSafe emitSafe).residualSafe
              (encode x))))
        (ENNReal.finite (residualUpper.eval (encode x)))) :
    MassEnvelopeAnswer encode (.bind prior emit) :=
  prunedMassEnvelope
    (pointerLawSplit encode prior keepSlot emit priorSafe slotSafe emitSafe)
    retainedMass residualUpper residualBound

/-- Mode (a) exact backoff rule for a pruned fallback mixture whose pruned tail
emits from `backoff`. -/
@[macro_inline, trust_claim] def pointerExactBackoff {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {B : Nat} {priorGrade emitGrade backoffGrade : Grade} {result : Ty}
    {prior : Code context priorGrade (PointerLatent B)}
    {keepSlot : Val (.index [B] :: context) .bool}
    {emit : Code (PointerLatent B :: context) emitGrade result}
    {backoff : Code context backoffGrade result}
    {integrand : (space result).Carrier → ENNReal}
    (priorSafe : Safe prior Set.univ) (slotSafe : Safe keepSlot Set.univ)
    (emitSafe : Safe emit Set.univ) (backoffSafe : Safe backoff Set.univ)
    (retainedAnswer : IntegralAnswer encode (retainedProgram prior (keepWithNone keepSlot) emit) integrand)
    (backoffMass : Scalar context)
    (backoffAnswer : IntegralAnswer encode backoff integrand)
    (residualEqBackoff : ∀ x,
      Laws.embed (Grade.join priorGrade .sfin) (space result)
          (meaning (residualProgram prior (keepWithNone keepSlot) emit)
            (pointerLawSplit encode prior keepSlot emit priorSafe slotSafe emitSafe).residualSafe
            (encode x)) =
        SFinite.scale (space result)
          (ENNReal.finite (backoffMass.eval (encode x)),
            Laws.embed backoffGrade (space result) (meaning backoff backoffSafe (encode x)))) :
    IntegralAnswer encode (.bind prior emit) integrand :=
  prunedBackoffIntegral
    (pointerLawSplit encode prior keepSlot emit priorSafe slotSafe emitSafe)
    retainedAnswer backoffMass backoffAnswer backoffSafe residualEqBackoff

end PruningBridge

/-! ### Part 3: Orthogonal Choir-Lowerable `ch def` Combinators & `Prob` Mixture -/

section ChoirCombinators

/-- `ch def`-callable constant list of all indices `0, ..., n - 1` of shape `[n]`. -/
def indexPositions (n : Nat) : Val [] (.list (.index [n])) := ch% range n

/-- `ch def`-callable constant natural literal `n`. -/
def natConst (n : Nat) : Val [] .nat := ch% n

/-- Surface retention predicate always keeping `"none"` (`inl () ↦ true`) and
checking `mask[slot]` on candidate slots. -/
ch def keepWithNoneMask {B : Nat} (mask : 𝔹^[B]) (latent : PointerLatent B) : 𝔹 :=
  match latent with
  | inl _none => true
  | inr slot => mask[slot]

/-- Real count of active candidates `|S| : ℝ≥0`. -/
ch def activeCountReal {B : Nat} (active : 𝔹^[B]) : ℝ≥0 :=
  ∑ i : Fin [B], if active[i] then (1 : ℝ≥0) else (0 : ℝ≥0)

/-- Whether at least one candidate is active (`|S| > 0`). -/
ch def hasActive {B : Nat} (active : 𝔹^[B]) : 𝔹 :=
  0 < toReal (activeCountReal active)

/-- Exact maximum score over active candidates (`0` when no candidate is active),
computed in a single fold without reading inactive slots. -/
ch def maxActiveScoreVal {B : Nat} (active : 𝔹^[B]) (scores : ℝ^[B]) : ℝ :=
  (foldr (fun (slot : Fin [B]) => fun (st : 𝔹 × ℝ) =>
    if active[slot] then
      if st.1 then (true, if st.2 < scores[slot] then scores[slot] else st.2)
      else (true, scores[slot])
    else st) (false, (0 : ℝ)) (indexPositions B)).2

/-- Numerically stable `log (∑_{i ∈ S} exp (scores[i]))` over active candidates
(`0` when no candidate is active), giving the exact competitor offset in
`piNone_eq_logistic_margin`. -/
ch def candidateLogSumExp {B : Nat} (active : 𝔹^[B]) (scores : ℝ^[B]) : ℝ :=
  if hasActive active then
    let m := maxActiveScoreVal active scores
    let sumExpNN : ℝ≥0 := ∑ i : Fin [B], if active[i] then
      let e : ℝ>0 := exp (scores[i] - m)
      toNNReal e
    else (0 : ℝ≥0)
    match toPositive? (toReal sumExpNN) with
    | inl _ => m
    | inr pos => m + log pos
  else 0

/-- Numerically stable max-shifted softmax over `"none"` (`sNone`) and active
candidates `(active, scores)`, returning `(π_none, π_cand)` with
`π_none + ∑_i π_cand[i] = 1` and `π_none = 1` when `active` is all false. -/
ch def attentionWeights {B : Nat} (sNone : ℝ) (active : 𝔹^[B]) (scores : ℝ^[B]) :
    ℝ≥0 × ℝ≥0^[B] :=
  let mCand := maxActiveScoreVal active scores
  let shift := if hasActive active then (if sNone < mCand then mCand else sNone) else sNone
  let wNone : ℝ>0 := exp (sNone - shift)
  let wCand : ℝ≥0^[B] := ⟨(i : Fin [B]) ↦
    if active[i] then
      let e : ℝ>0 := exp (scores[i] - shift)
      toNNReal e
    else (0 : ℝ≥0)⟩
  let z : ℝ>0 := wNone + (∑ i : Fin [B], wCand[i])
  (toNNReal (wNone / z), ⟨(i : Fin [B]) ↦ toNNReal (toReal wCand[i] / z)⟩)

/-- Mean-field voting predictive distribution for arbitrary base distribution
`baseDist` and per-candidate emission distributions `emitDists`:
`p_vote[y] = π_none · baseDist[y] + ∑_i π_cand[i] · emitDists[i][y]`. -/
ch def meanFieldVoteGeneral {B V : Nat} (piNone : ℝ≥0) (piCand : ℝ≥0^[B])
    (baseDist : ℝ≥0^[V]) (emitDists : (ℝ≥0^[V])^[B]) : ℝ≥0^[V] :=
  ⟨(y : Fin [V]) ↦
    piNone * baseDist[y] + (∑ i : Fin [B], piCand[i] * emitDists[i][y])⟩

/-- Thin helper for smoothed point-mass candidate emissions
`(1 - smooth) · 1_{y = targets[i]} + smooth / V` mixed with `baseDist`. -/
ch def pointMassSmoothedVote {B V : Nat} (piNone : ℝ≥0) (piCand : ℝ≥0^[B])
    (baseDist : ℝ≥0^[V]) (targets : (Fin [V])^[B]) (smooth : 𝕀) : ℝ≥0^[V] :=
  let keepMass : ℝ≥0 := toNNReal (1 - toReal smooth)
  let uniformMass : ℝ≥0 :=
    match toPositive? (toReal (natConst V)) with
    | inl _ => toNNReal 0
    | inr denom => toNNReal (toReal smooth / denom)
  ⟨(y : Fin [V]) ↦
    piNone * baseDist[y] +
      (∑ i : Fin [B], piCand[i] * (if targets[i] == y then keepMass + uniformMass else uniformMass))⟩

/-- Declarative `Prob` prior over `PointerLatent B`: draws `"none"` (`inl ()`)
with probability `π_none` or an active candidate `inr slot` with probability
`π_cand[slot]` from `attentionWeights sNone active scores`. -/
ch def drawFallbackOrCandidate {B : Nat} (sNone : ℝ) (active : 𝔹^[B]) (scores : ℝ^[B]) ⊢
    Prob (PointerLatent B) := do
  let weights := attentionWeights sNone active scores
  let u ← uniform
  let target : ℝ := toReal u
  let noneMass : ℝ := toReal weights.1
  if target < noneMass then
    return inl ()
  else
    let picked := (foldr (fun (slot : Fin [B]) => fun (st : ℝ × 𝔹 × PointerLatent B) =>
      let nextCum := st.1 + toReal weights.2[slot]
      if st.2.1 then st
      else if active[slot] && target < nextCum then (nextCum, true, inr slot)
      else (nextCum, false, st.2.2)) (noneMass, false, (inl () : PointerLatent B))
      (indexPositions B)).2.2
    return picked

/-- Total `Prob` draw from a discrete nonnegative weight vector `probs : ℝ≥0^[V]`
via inverse-CDF folding over `indexPositions V`. -/
ch def drawFromProbs {V : Nat} [NeZero V] (probs : ℝ≥0^[V]) ⊢ Prob (Fin [V]) := do
  let total : ℝ≥0 := ∑ y : Fin [V], probs[y]
  let u ← uniform
  let target : ℝ := toReal u * toReal total
  let picked := (foldr (fun (slot : Fin [V]) => fun (st : ℝ × 𝔹 × Fin [V]) =>
    let nextCum := st.1 + toReal probs[slot]
    if st.2.1 then st
    else if target < nextCum then (nextCum, true, slot)
    else (nextCum, false, st.2.2)) ((0 : ℝ), false, (0 : Fin [V]))
    (indexPositions V)).2.2
  return picked

/-- Declarative `Prob` finite-support fallback mixture: draws `latent` from
`drawFallbackOrCandidate sNone active scores` and emits from `baseDist` on
`"none"` (`inl ()`) or `emitDists[slot]` on candidate `inr slot`. -/
ch def prunedMixtureEmit {B V : Nat} [NeZero V] (sNone : ℝ)
    (active : 𝔹^[B]) (scores : ℝ^[B])
    (baseDist : ℝ≥0^[V]) (emitDists : (ℝ≥0^[V])^[B]) ⊢ Prob (Fin [V]) := do
  let latent ← drawFallbackOrCandidate sNone active scores
  match latent with
  | inl _none => drawFromProbs baseDist
  | inr slot => drawFromProbs emitDists[slot]

end ChoirCombinators

end RePPL.Inference.Circuits.Pointer
