module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Base
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Core
public import RePPL.Distributions.Functions.List
public import RePPL.Distributions.PolyaGamma.Identity
public import RePPL.Inference.MCMC.Gibbs
public import RePPL.Inference.SMC.Coherent
public import RePPL.Inference.SMC.CollapsedIBIS
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import RePPL.Meta.Kernel
meta import Trust.Claim

@[expose] public section

/-! # Quadratic `(R, Ω)` site summaries and model-agnostic rolling-buffer consolidation

General-purpose, model-agnostic building blocks for sufficient-statistic
consolidation and bounded rolling-buffer rejuvenation plugging into
`CollapsedIBIS` and `Coherent` SMC:

1. **Scalar `(R, Ω)` quadratic site-summary monoid (`QuadSummary`)**:
   Accumulates residual linear potential `R` and nonnegative precision `Ω ≥ 0`
   with exponential forgetting (`γ ∈ [0, 1]`) or exact windowing (`γ = 1`),
   cavity removal, and closed-form ridge/Gaussian solve `w = R / (λ + Ω)`,
   `v = 1 / (λ + Ω)` with zero learning-rate tuning. Proves exact monoid laws,
   cavity cancellation, and exact equivalence to sequential scalar Polya-Gamma
   conjugate updates (`QuadSummary.accumulateList_eq_sequentialPg`), plus scalar
   Choir-lowerable `ch def` primitives (`quadEmptyFn`, `quadObserveFn`,
   `quadDecayFn`, `quadCavityFn`, `quadCombineFn`, `quadSolveFn`).
2. **Explicit typed approximation premise and generic monotone window replay**:
   `ConsolidationApproxPremise` records buffer length `L`, sweep count
   `K_sweep`, episode horizon `T`, forgetting factor `γ`, and cavity staleness
   bound honestly. For ANY observation type `obs`, ANY state type `state`, ANY
   objective `objective : List obs → state → Carrier`, and ANY window-monotone
   kernel `step : List obs → state → state`, proves
   `windowRejuvenation_monotone_of_exactRegime` (exact full-history improvement
   when `L ≥ T`, `γ = 1`, zero staleness) and `windowRejuvenation_monotone_on_window`.
3. **Model-agnostic Choir-lowerable rolling-buffer rejuvenation combinators**:
   Parameterized over arbitrary `obs : Ty` and `state : Ty` with zero hard-coded
   dense feature dimensions (`pushBufferFn`, `rollingBufferSweepsFn`,
   `rollingBufferStepFn`, `consolidateLogPopulationWithFn`). Any user or model
   kernel `List obs → state → state` (dense PG-CAVI, sparse unit codes,
   `K × K` table updates, or scalar `QuadSummary` replay) plugs into the exact
   same combinators.
4. **Stochastic `Prob` window rejuvenation and SMC lifting**:
   `rollingBufferProbSweeps` (with `rollingBufferProbSweeps_invariant`),
   `liftWindowRejuvenationCode` (with `liftWindowRejuvenation_invariant` and
   `invariant_of_bind_invariant`), and `liftConsolidationRefresh` (with
   `liftConsolidationRefresh_invariant`) lift arbitrary stochastic or
   deterministic window rejuvenation kernels cleanly into `CollapsedIBIS` and
   `Coherent` SMC.
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Consolidation

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open RePPL.Distributions.Functions.List
open RePPL.Distributions.PolyaGamma.Identity
open RePPL.Inference.SMC.Coherent
open RePPL.Inference.SMC.CollapsedIBIS
open Probability Probability.QuasiBorel
open Probability.Measure.Real (Carrier)
open Probability.Real
open Probability.Real.Construction.Dedekind

/-! ### Analytic `(R, Ω)` quadratic site summary -/

section AnalyticSummary

noncomputable section

/-- Scalar quadratic sufficient-statistic site summary `(R, Ω)` with `Ω ≥ 0`. -/
structure QuadSummary where
  potential : Carrier
  precision : Carrier
  precisionNonneg : le zero precision

namespace QuadSummary

/-- Empty `(0, 0)` quadratic summary. -/
def empty : QuadSummary where
  potential := zero
  precision := zero
  precisionNonneg := le_refl zero

/-- Observe a single site `(r, ω)` with `ω ≥ 0`. -/
def observe (s : QuadSummary) (r ω : Carrier) (hω : le zero ω) : QuadSummary where
  potential := add s.potential r
  precision := add s.precision ω
  precisionNonneg := by
    have h1 := s.precisionNonneg
    real_grind

/-- Combine two independent quadratic summaries `(R₁ + R₂, Ω₁ + Ω₂)`. -/
def combine (a b : QuadSummary) : QuadSummary where
  potential := add a.potential b.potential
  precision := add a.precision b.precision
  precisionNonneg := by
    have h1 := a.precisionNonneg
    have h2 := b.precisionNonneg
    real_grind

/-- Apply exponential forgetting factor `γ ≥ 0`: `(γ R, γ Ω)`. -/
def decay (γ : Carrier) (hγ : le zero γ) (s : QuadSummary) : QuadSummary where
  potential := mul γ s.potential
  precision := mul γ s.precision
  precisionNonneg := mul_nonnegative hγ s.precisionNonneg

/-- Exact cavity removal of a site `(r, ω)` when `ω ≤ s.precision`. -/
def cavity (s : QuadSummary) (r ω : Carrier) (hle : le ω s.precision) : QuadSummary where
  potential := sub s.potential r
  precision := sub s.precision ω
  precisionNonneg := sub_nonnegative hle

/-- Closed-form posterior precision `λ + Ω > 0` for prior precision `λ > 0`. -/
def posteriorPrecision (priorPrec : Carrier) (s : QuadSummary) : Carrier :=
  add priorPrec s.precision

theorem posteriorPrecision_positive {priorPrec : Carrier} (hPrior : lt zero priorPrec)
    (s : QuadSummary) : lt zero (s.posteriorPrecision priorPrec) := by
  unfold posteriorPrecision
  have hω := s.precisionNonneg
  real_grind

/-- Closed-form posterior variance `1 / (λ + Ω) > 0` with zero learning-rate tuning. -/
def posteriorVariance (priorPrec : Carrier) (s : QuadSummary) : Carrier :=
  inverse (s.posteriorPrecision priorPrec)

theorem posteriorVariance_positive {priorPrec : Carrier} (hPrior : lt zero priorPrec)
    (s : QuadSummary) : lt zero (s.posteriorVariance priorPrec) :=
  inverse_of_positive_positive (s.posteriorPrecision_positive hPrior)

/-- Closed-form posterior mean `R / (λ + Ω)` for zero-mean Gaussian prior `N(0, 1 / λ)`. -/
def posteriorMean (priorPrec : Carrier) (s : QuadSummary) : Carrier :=
  div s.potential (s.posteriorPrecision priorPrec)

/-- Closed-form posterior mean `(λ m₀ + R) / (λ + Ω)` for general Gaussian prior `N(m₀, 1 / λ)`. -/
def posteriorMeanWithPrior (m₀ priorPrec : Carrier) (s : QuadSummary) : Carrier :=
  div (add (mul priorPrec m₀) s.potential) (s.posteriorPrecision priorPrec)

theorem ext {a b : QuadSummary} (hp : a.potential = b.potential)
    (hq : a.precision = b.precision) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨hp, hq⟩

/-- `combine` is associative. -/
@[trust_claim] theorem combine_assoc (a b c : QuadSummary) :
    combine (combine a b) c = combine a (combine b c) := by
  apply ext <;> simp only [combine] <;> real_grind

/-- `combine` is commutative. -/
@[trust_claim] theorem combine_comm (a b : QuadSummary) :
    combine a b = combine b a := by
  apply ext <;> simp only [combine] <;> real_grind

/-- `empty` is the left identity of `combine`. -/
@[trust_claim] theorem empty_combine (a : QuadSummary) :
    combine empty a = a := by
  apply ext <;> simp only [combine, empty] <;> real_grind

/-- `decay 1` is the identity on quadratic summaries. -/
@[trust_claim] theorem decay_one (s : QuadSummary) :
    decay one one_nonnegative s = s := by
  apply ext <;> simp only [decay, one_mul]

/-- Removing an observed site by `cavity` cancels `observe` identically. -/
@[trust_claim] theorem cavity_observe_cancel (s : QuadSummary) (r ω : Carrier)
    (hω : le zero ω) :
    let observed := s.observe r ω hω
    observed.cavity r ω (by
      change le ω (add s.precision ω)
      have hs := s.precisionNonneg
      real_grind) = s := by
  apply ext <;> simp only [observe, cavity] <;> real_grind

/-- Exact equivalence between one `(R, Ω)` summary update and one scalar
Polya-Gamma conjugate posterior update from `PolyaGamma.Identity`. -/
@[trust_claim] theorem observe_eq_pgPosterior (m₀ priorPrec κ ω : Carrier)
    (hPrior : lt zero priorPrec) (hω : lt zero ω) (s : QuadSummary) :
    let vCur := s.posteriorVariance priorPrec
    let mCur := s.posteriorMeanWithPrior m₀ priorPrec
    let next := s.observe κ ω (le_of_lt hω)
    next.posteriorMeanWithPrior m₀ priorPrec = pgPosteriorMean mCur vCur κ ω ∧
      next.posteriorVariance priorPrec = pgPosteriorVariance vCur ω := by
  intro vCur mCur next
  have hcurPrecPos : lt zero (s.posteriorPrecision priorPrec) := s.posteriorPrecision_positive hPrior
  have hcurPrecNz : s.posteriorPrecision priorPrec ≠ zero := nonzero_of_positive hcurPrecPos
  have hvCurPos : lt zero vCur := inverse_of_positive_positive hcurPrecPos
  have hprecAdd : next.posteriorPrecision priorPrec = add (s.posteriorPrecision priorPrec) ω := by
    unfold posteriorPrecision next observe
    real_grind
  have hvEq : next.posteriorVariance priorPrec = pgPosteriorVariance vCur ω := by
    rw [pgPosteriorVariance_precision_form hvCurPos hω]
    unfold posteriorVariance vCur posteriorVariance
    rw [inverse_inverse, hprecAdd]
  refine ⟨?_, hvEq⟩
  rw [pgPosteriorMean_precision_form hvCurPos hω, ← hvEq]
  unfold posteriorMeanWithPrior next observe posteriorVariance
  have hdiv : div mCur vCur = add (mul priorPrec m₀) s.potential := by
    unfold mCur posteriorMeanWithPrior vCur posteriorVariance
    rw [div_eq_mul_inverse, inverse_inverse, div_mul_cancel _ hcurPrecNz]
  rw [hdiv, div_eq_mul_inverse, mul_comm]
  congr 1
  real_grind

/-- Accumulating a list of `(κ, ω)` sites into a `(R, Ω)` summary with exact
windowing (`γ = 1`). -/
def accumulateList : List (Carrier × { ω : Carrier // lt zero ω }) → QuadSummary
  | [] => empty
  | (κ, ω) :: rest => (accumulateList rest).observe κ ω.val (le_of_lt ω.property)

/-- Sequential exact scalar Polya-Gamma posterior updates across a list of sites. -/
def sequentialPgPosterior (m₀ v₀ : Carrier) :
    List (Carrier × { ω : Carrier // lt zero ω }) → Carrier × Carrier
  | [] => (m₀, v₀)
  | (κ, ω) :: rest =>
      let prev := sequentialPgPosterior m₀ v₀ rest
      (pgPosteriorMean prev.1 prev.2 κ ω.val, pgPosteriorVariance prev.2 ω.val)

/-- Exact equivalence theorem: accumulating any list of `(κ, ω)` sites into a
single `(R, Ω)` summary and solving once produces the identical posterior mean
and variance as running sequential exact Polya-Gamma conjugate updates from
`N(m₀, 1 / λ)`. -/
@[trust_claim] theorem accumulateList_eq_sequentialPg (m₀ priorPrec : Carrier)
    (hPrior : lt zero priorPrec)
    (sites : List (Carrier × { ω : Carrier // lt zero ω })) :
    let summary := accumulateList sites
    (summary.posteriorMeanWithPrior m₀ priorPrec, summary.posteriorVariance priorPrec) =
      sequentialPgPosterior m₀ (inverse priorPrec) sites := by
  induction sites with
  | nil =>
      simp only [accumulateList, sequentialPgPosterior, posteriorMeanWithPrior,
        posteriorVariance, posteriorPrecision, empty, add_zero]
      have hPriorNz := nonzero_of_positive hPrior
      apply Prod.ext
      · dsimp only
        rw [mul_comm, div_eq_mul_inverse, mul_assoc, mul_inverse_cancel hPriorNz, mul_one]
      · rfl
  | cons head tail ih =>
      rcases head with ⟨κ, ω⟩
      dsimp only [accumulateList, sequentialPgPosterior]
      have hstep := observe_eq_pgPosterior m₀ priorPrec κ ω.val hPrior ω.property (accumulateList tail)
      dsimp only at hstep
      have h1 : (sequentialPgPosterior m₀ (inverse priorPrec) tail).1 =
          (accumulateList tail).posteriorMeanWithPrior m₀ priorPrec :=
        (congrArg Prod.fst ih).symm
      have h2 : (sequentialPgPosterior m₀ (inverse priorPrec) tail).2 =
          (accumulateList tail).posteriorVariance priorPrec :=
        (congrArg Prod.snd ih).symm
      rw [h1, h2]
      exact Prod.ext hstep.1 hstep.2

end QuadSummary

/-! ### Explicit typed approximation premise and model-agnostic window replay -/

/-- Explicit typed trust boundary for rolling-buffer consolidation.
Records buffer truncation length `bufferLength` (`L`), sweep count `sweepCount`
(`K_sweep`), episode horizon `episodeHorizon` (`T`), exponential forgetting
factor `decayFactor` (`γ ∈ [0, 1]`), and cavity/prior staleness bound honestly
so callers distinguish exact full-history monotone ascent from bounded-memory
streaming approximations. -/
structure ConsolidationApproxPremise where
  bufferLength : Nat
  sweepCount : Nat
  episodeHorizon : Nat
  decayFactor : Carrier
  cavityStalenessBound : Carrier
  decay_in_unit : le zero decayFactor ∧ le decayFactor one
  staleness_nonneg : le zero cavityStalenessBound

namespace ConsolidationApproxPremise

/-- Number of oldest episodes dropped by rolling-buffer truncation (`T - L`). -/
def truncationGap (p : ConsolidationApproxPremise) : Nat :=
  p.episodeHorizon - p.bufferLength

/-- Exact full-history consolidation regime: buffer covers all `T` episodes
(`L ≥ T`), no exponential forgetting (`γ = 1`), and zero cavity staleness. -/
def ExactRegime (p : ConsolidationApproxPremise) : Prop :=
  p.episodeHorizon ≤ p.bufferLength ∧
    p.decayFactor = one ∧
    p.cavityStalenessBound = zero

theorem truncationGap_zero_of_exact {p : ConsolidationApproxPremise}
    (hexact : p.ExactRegime) : p.truncationGap = 0 :=
  Nat.sub_eq_zero_of_le hexact.1

end ConsolidationApproxPremise

/-- Iterate an arbitrary window rejuvenation kernel `step : List obs → state → state`
`kSweeps` times over a window `window : List obs`. -/
def iteratedWindowStep {obs state : Type} (step : List obs → state → state) :
    Nat → List obs → state → state
  | 0, _, s => s
  | k + 1, window, s => iteratedWindowStep step k window (step window s)

/-- Model-agnostic monotone replay theorem: for ANY observation type `obs`, ANY
state type `state`, ANY invariant `Inv`, ANY real objective `objective`, and ANY
window kernel `step` that preserves `Inv` and monotonically improves `objective`
on `window`, iterating `step` `kSweeps` times preserves `Inv` and monotonically
improves `objective`. -/
@[trust_claim] theorem iteratedWindowStep_monotone {obs state : Type}
    (Inv : List obs → state → Prop)
    (objective : List obs → state → Carrier)
    (step : List obs → state → state)
    (hstep : ∀ window s, Inv window s →
      Inv window (step window s) ∧ le (objective window s) (objective window (step window s)))
    (window : List obs) :
    ∀ (kSweeps : Nat) (s : state), Inv window s →
      Inv window (iteratedWindowStep step kSweeps window s) ∧
        le (objective window s) (objective window (iteratedWindowStep step kSweeps window s))
  | 0, s, hinv => ⟨hinv, le_refl _⟩
  | k + 1, s, hinv => by
      obtain ⟨hinv1, hmono1⟩ := hstep window s hinv
      obtain ⟨hinvF, hmonoRest⟩ := iteratedWindowStep_monotone Inv objective step hstep window k _ hinv1
      exact ⟨hinvF, le_trans hmono1 hmonoRest⟩

/-- Exact-regime rolling-buffer rejuvenation theorem (model-agnostic): when the
typed premise `premise` satisfies `ExactRegime` (`L ≥ T`, `γ = 1`, zero cavity
staleness), running `premise.sweepCount` sweeps of ANY monotone window kernel
`step` over `episodes.take premise.bufferLength` leaves the full episode history
intact and monotonically improves `objective episodes`. -/
@[trust_claim] theorem windowRejuvenation_monotone_of_exactRegime {obs state : Type}
    (Inv : List obs → state → Prop)
    (objective : List obs → state → Carrier)
    (step : List obs → state → state)
    (hstep : ∀ window s, Inv window s →
      Inv window (step window s) ∧ le (objective window s) (objective window (step window s)))
    (premise : ConsolidationApproxPremise) (hexact : premise.ExactRegime)
    (episodes : List obs) (hhorizon : episodes.length = premise.episodeHorizon)
    (s : state) (hinv : Inv episodes s) :
    let window := episodes.take premise.bufferLength
    let final := iteratedWindowStep step premise.sweepCount window s
    window = episodes ∧
      Inv episodes final ∧
      le (objective episodes s) (objective episodes final) := by
  intro window final
  have hwin : window = episodes := List.take_of_length_le (hhorizon.symm ▸ hexact.1)
  obtain ⟨hinvF, hmono⟩ := iteratedWindowStep_monotone Inv objective step hstep episodes
    premise.sweepCount s hinv
  refine ⟨hwin, ?_, ?_⟩
  · dsimp only [final]
    rwa [hwin]
  · dsimp only [final]
    rwa [hwin]

/-- Windowed-surrogate monotonicity theorem for approximate streaming regimes
(`L < T` or `γ < 1`): even when `premise.truncationGap > 0`, running
`premise.sweepCount` sweeps of ANY monotone window kernel `step` on
`episodes.take premise.bufferLength` preserves `Inv` and monotonically improves
`objective` on the retained window. -/
@[trust_claim] theorem windowRejuvenation_monotone_on_window {obs state : Type}
    (Inv : List obs → state → Prop)
    (objective : List obs → state → Carrier)
    (step : List obs → state → state)
    (hstep : ∀ window s, Inv window s →
      Inv window (step window s) ∧ le (objective window s) (objective window (step window s)))
    (premise : ConsolidationApproxPremise)
    (episodes : List obs) (s : state)
    (hinv : Inv (episodes.take premise.bufferLength) s) :
    let window := episodes.take premise.bufferLength
    let final := iteratedWindowStep step premise.sweepCount window s
    Inv window final ∧ le (objective window s) (objective window final) :=
  iteratedWindowStep_monotone Inv objective step hstep (episodes.take premise.bufferLength)
    premise.sweepCount s hinv

end

end AnalyticSummary

/-! ### Choir-lowerable scalar `(R, Ω)` primitives and generic rolling-buffer combinators -/

section ChurchCombinators

/-- Scalar `(R, Ω)` quadratic site summary type `ℝ × ℝ≥0`. -/
abbrev QuadSummaryTy : Ty := ty% ℝ × ℝ≥0

variable {c : Ctx}

/-- Empty scalar `(R, Ω)` site summary `(0, 0)`. -/
ch def quadEmptyFn over c ⊢ QuadSummaryTy :=
  ((0 : ℝ), (0 : ℝ≥0))

/-- Accumulate a scalar site `(r, ω)` into `(R, Ω)`. -/
ch def quadObserveFn over c ⊢ QuadSummaryTy → ℝ → ℝ≥0 → QuadSummaryTy :=
  fun summary residual precision =>
    (summary.1 + residual, summary.2 + precision)

/-- Apply exponential forgetting `γ : ℝ≥0` to `(R, Ω)`. -/
ch def quadDecayFn over c ⊢ ℝ≥0 → QuadSummaryTy → QuadSummaryTy :=
  fun gamma summary =>
    (toReal gamma * summary.1, gamma * summary.2)

/-- Remove a site `(r, ω)` from `(R, Ω)` (cavity formation). -/
ch def quadCavityFn over c ⊢ QuadSummaryTy → ℝ → ℝ≥0 → QuadSummaryTy :=
  fun summary residual precision =>
    (summary.1 - residual, toNNReal (toReal summary.2 - toReal precision))

/-- Combine two scalar `(R, Ω)` summaries. -/
ch def quadCombineFn over c ⊢ QuadSummaryTy → QuadSummaryTy → QuadSummaryTy :=
  fun left right =>
    (left.1 + right.1, left.2 + right.2)

/-- Closed-form ridge/Gaussian solve `(R / (λ + Ω), 1 / (λ + Ω))` with zero
learning-rate tuning. -/
ch def quadSolveFn over c ⊢ ℝ>0 → QuadSummaryTy → ℝ × ℝ>0 :=
  fun priorPrecision summary =>
    let totalPrec : ℝ>0 := priorPrecision + summary.2
    (summary.1 / totalPrec, (1 : ℝ>0) / totalPrec)

/-- Push a new observation onto a bounded rolling buffer and truncate to at most
`bufferLen` most recent entries (`L`). Works for any observation type `obs : Ty`. -/
ch def pushBufferFn over c {obs : Ty} ⊢
    ℕ → obs → List obs → List obs :=
  fun bufferLen item buffer =>
    let takeFn := takeAtFn (α := obs)
    takeFn bufferLen (item :: buffer)

/-- Model-agnostic rolling-buffer sweep combinator: statically unrolls `kSweeps`
passes of an arbitrary user/model window kernel `kernel : List obs → state → state`
over a bounded window `List obs` (Choir-lowerable for any total `obs`, `state`). -/
def rollingBufferSweepsFn {obs state : Ty} :
    Nat → Val c (.arrow (.arrow (.list obs) (.arrow state state))
      (.arrow (.list obs) (.arrow state state)))
  | 0 => ch% fun (_kernel : List obs → state → state) (_window : List obs) (cur : state) =>
      cur
  | k + 1 =>
      ch% fun (kernel : List obs → state → state) (window : List obs) (cur : state) =>
        let prev := rollingBufferSweepsFn (obs := obs) (state := state) k
        prev kernel window (kernel window cur)

/-- Model-agnostic one-step rolling-buffer update: appends `item : obs` onto the
bounded window of length `bufferLen`, then runs `kSweeps` passes of the arbitrary
user/model window kernel `kernel : List obs → state → state`. -/
def rollingBufferStepFn {obs state : Ty} (kSweeps : Nat) :
    Val c (.arrow (.arrow (.list obs) (.arrow state state))
      (.arrow .nat (.arrow obs (.arrow (.product state (.list obs)) (.product state (.list obs)))))) :=
  ch% fun (kernel : List obs → state → state) (bufferLen : ℕ) (item : obs)
      (pair : state × List obs) =>
    let push := pushBufferFn (obs := obs)
    let sweeps := rollingBufferSweepsFn (obs := obs) (state := state) kSweeps
    let nextWindow := push bufferLen item pair.2
    let nextState := sweeps kernel nextWindow pair.1
    (nextState, nextWindow)

/-- Apply `kSweeps` of an arbitrary user/model window kernel
`kernel : List obs → state → state` independently to every particle lane in a
`LogPopulationTy count (state × List obs)`, preserving every particle's
log-weight and internal rolling-buffer isolation. -/
def consolidateLogPopulationWithFn {count : Nat} {obs state : Ty} (kSweeps : Nat) :
    Val c (.arrow (.arrow (.list obs) (.arrow state state))
      (.arrow (LogPopulationTy count (.product state (.list obs)))
        (LogPopulationTy count (.product state (.list obs))))) :=
  ch% fun (kernel : List obs → state → state)
      (ensemble : LogPopulationTy count (state × List obs)) =>
    let sweeps := rollingBufferSweepsFn (obs := obs) (state := state) kSweeps
    tabulate fun (p : Fin [count]) =>
      let entry := ensemble[p]
      let nextState := sweeps kernel entry.1.2 entry.1.1
      ((nextState, entry.1.2), entry.2)

theorem quadEmptyFn_pure : Pure (quadEmptyFn (c := c)) := by kernel_rfl
theorem quadObserveFn_pure : Pure (quadObserveFn (c := c)) := by kernel_rfl
theorem quadDecayFn_pure : Pure (quadDecayFn (c := c)) := by kernel_rfl
theorem quadCavityFn_pure : Pure (quadCavityFn (c := c)) := by kernel_rfl
theorem quadCombineFn_pure : Pure (quadCombineFn (c := c)) := by kernel_rfl
theorem quadSolveFn_pure : Pure (quadSolveFn (c := c)) := by kernel_rfl

/-- `quadSolveFn` evaluates to `(summary.posteriorMean λ, summary.posteriorVariance λ)` on `base`. -/
@[trust_claim] theorem quadSolveFn_eval (env : Env base c)
    (pure : Pure (quadSolveFn (c := c)))
    (priorPrec : base.Refined .positive)
    (summary : QuadSummaryTy.denote base) :
    let out := (quadSolveFn (c := c)).eval base pure env priorPrec summary
    let s : QuadSummary := ⟨summary.1.val, summary.2.val, summary.2.property⟩
    out.1.val = s.posteriorMean priorPrec.val ∧
      out.2.val = s.posteriorVariance priorPrec.val := by
  revert pure
  unfold quadSolveFn QuadSummary.posteriorMean QuadSummary.posteriorVariance
    QuadSummary.posteriorPrecision
  intro pure
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, LiteralForm.denote]
  change div summary.1.val (add priorPrec.val summary.2.val) =
      div summary.1.val (add priorPrec.val summary.2.val) ∧
    div (selection.ofRat 1) (add priorPrec.val summary.2.val) =
      inverse (add priorPrec.val summary.2.val)
  refine ⟨rfl, ?_⟩
  rw [ofRat_one, div_eq_mul_inverse, one_mul]

end ChurchCombinators

/-! ### Stochastic `Prob` rolling-buffer sweeps and SMC lifting -/

section SmcLifting

variable {context : Ctx} {latent summary state obs row : Ty}

/-- Statically unroll `kSweeps` passes of an arbitrary stochastic `Prob` window
rejuvenation kernel `step : Code (state :: List obs :: context) .prob state`
holding the rolling window `List obs` fixed. -/
def rollingBufferProbSweeps
    (step : Code (state :: .list obs :: context) .prob state) :
    Nat → Code (state :: .list obs :: context) .prob state
  | 0 => ch% current ⊢ pure current
  | k + 1 =>
      let rest := rollingBufferProbSweeps step k
      ch% do
        let updated ← step
        rest.rename (Renaming.lift (Renaming.weaken state))

theorem rollingBufferProbSweeps_safe
    {step : Code (state :: .list obs :: context) .prob state}
    (stepSafe : Safe step Measure.Set.univ) :
    ∀ kSweeps : Nat, Safe (rollingBufferProbSweeps step kSweeps) Measure.Set.univ
  | 0 => Safe.ret (Safe.var _)
  | k + 1 =>
      Safe.bind stepSafe
        (Safe.rename (rollingBufferProbSweeps step k) _ (rollingBufferProbSweeps_safe stepSafe k))

/-- Iterated stochastic rolling-buffer sweeps preserve any `step`-invariant law
on `state` for every sweep count `kSweeps`. -/
@[trust_claim] theorem rollingBufferProbSweeps_invariant
    (step : Code (state :: .list obs :: context) .prob state)
    (stepSafe : Safe step Measure.Set.univ)
    (windowVal : (space (.list obs)).Carrier) (input : (environment context).Carrier)
    (stateLaw : SFinite.Law (space state))
    (inv : Ch.Meaning.Square.Carries.Invariant stateLaw
      (MCMC.Invariant.Law.sectionLaw
        (Hom.comp (Laws.embed .prob (space state)) (meaning step stepSafe))
        (windowVal, input))) :
    ∀ kSweeps : Nat,
      Ch.Meaning.Square.Carries.Invariant stateLaw
        (MCMC.Invariant.Law.sectionLaw
          (Hom.comp (Laws.embed .prob (space state))
            (meaning (rollingBufferProbSweeps step kSweeps)
              (rollingBufferProbSweeps_safe stepSafe kSweeps)))
          (windowVal, input))
  | 0 => by
      unfold Ch.Meaning.Square.Carries.Invariant Ch.Meaning.Square.Carries.Carries
      have hId :
          MCMC.Invariant.Law.sectionLaw
            (Hom.comp (Laws.embed .prob (space state))
              (meaning (rollingBufferProbSweeps step 0)
                (rollingBufferProbSweeps_safe stepSafe 0)))
            (windowVal, input) =
          SFinite.unit (space state) := by
        refine Hom.ext fun s => ?_
        change Laws.embed .prob (space state)
          (meaning (context := state :: .list obs :: context) (.ret (.var .head))
            (Safe.ret (Safe.var .head)) (s, windowVal, input)) =
          SFinite.pure (space state) s
        rw [Safe.Rules.ret_everywhere_of (.var .head) (Safe.ret (Safe.var .head)) (Safe.var .head),
          Space.Laws.embed_unit .prob, Safe.Values.var_apply]
        rfl
      rw [hId, SFinite.bind_unit]
  | k + 1 => by
      have ih := rollingBufferProbSweeps_invariant step stepSafe windowVal input stateLaw inv k
      unfold Ch.Meaning.Square.Carries.Invariant Ch.Meaning.Square.Carries.Carries at inv ih ⊢
      have hComp :
          MCMC.Invariant.Law.sectionLaw
            (Hom.comp (Laws.embed .prob (space state))
              (meaning (rollingBufferProbSweeps step (k + 1))
                (rollingBufferProbSweeps_safe stepSafe (k + 1))))
            (windowVal, input) =
          Hom.comp
            (SFinite.extend
              (MCMC.Invariant.Law.sectionLaw
                (Hom.comp (Laws.embed .prob (space state))
                  (meaning (rollingBufferProbSweeps step k)
                    (rollingBufferProbSweeps_safe stepSafe k)))
                (windowVal, input)))
            (MCMC.Invariant.Law.sectionLaw
              (Hom.comp (Laws.embed .prob (space state)) (meaning step stepSafe))
              (windowVal, input)) := by
        refine Hom.ext fun s => ?_
        let rest := rollingBufferProbSweeps step k
        let restSafe := rollingBufferProbSweeps_safe stepSafe k
        let renSafe := Safe.rename rest (Renaming.lift (Renaming.weaken state)) restSafe
        change Laws.embed (Grade.join .prob .prob) (space state)
          (meaning (.bind step (rest.rename (Renaming.lift (Renaming.weaken state))))
            (Safe.bind stepSafe renSafe) (s, windowVal, input)) = _
        rw [Safe.Meaning.bind_embed_everywhere (context := state :: .list obs :: context)
          (left := .prob) (right := .prob)
          step (rest.rename (Renaming.lift (Renaming.weaken state)))
          (Safe.bind stepSafe renSafe) stepSafe renSafe (s, windowVal, input)]
        change SFinite.bind _ _ = SFinite.bind _ _
        congr 1
        refine Hom.ext fun s' => ?_
        change Laws.embed .prob (space state)
            (meaning (rest.rename (Renaming.lift (Renaming.weaken state))) renSafe
              (s', s, windowVal, input)) =
          Laws.embed .prob (space state) (meaning rest restSafe (s', windowVal, input))
        congr 1
        exact rename_at rest restSafe (Renaming.lift (Renaming.weaken state)) renSafe
          (s', s, windowVal, input) (s', windowVal, input) fun
            | .head => rfl
            | .tail .head => rfl
            | .tail (.tail _) => rfl
      rw [hComp, ← SFinite.bind_assoc, inv, ih]

/-- Substitution unpacking `(state × List obs)` into separate `(state, List obs)` binders. -/
@[reducible] def windowLiftSubst :
    Substitution (state :: .list obs :: row :: context)
      (.product state (.list obs) :: row :: context) := fun {_} v =>
  match v with
  | .head => .projectFirst (.var .head)
  | .tail v =>
      match v with
      | .head => .projectSecond (.var .head)
      | .tail v => .var (.tail v)

theorem windowLiftSubst_safe :
    ∀ {ty : Ty} (v : Var (state :: .list obs :: row :: context) ty),
      Safe (windowLiftSubst (state := state) (obs := obs) (row := row) v) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail .head => Safe.projectSecond (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

/-- Lift an arbitrary stochastic window-dependent rejuvenation kernel
`moveState : Code (state :: List obs :: row :: context) .prob state` into a
joint `(state, List obs)` rejuvenation kernel for `CollapsedIBIS` and `Coherent`
SMC, preserving each particle's rolling window verbatim. -/
@[reducible] def liftWindowRejuvenationCode
    (moveState : Code (state :: .list obs :: row :: context) .prob state) :
    Code (.product state (.list obs) :: row :: context) .prob (.product state (.list obs)) :=
  let rejuvenate := moveState.subst windowLiftSubst
  ch% window ⊢ do
    let updated ← rejuvenate
    return (updated, window.2)

theorem liftWindowRejuvenationCode_safe
    {moveState : Code (state :: .list obs :: row :: context) .prob state}
    (moveSafe : Safe moveState Measure.Set.univ) :
    Safe (liftWindowRejuvenationCode moveState) Measure.Set.univ :=
  Safe.bind (Safe.subst moveState windowLiftSubst windowLiftSubst_safe moveSafe)
    (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))

/-- Exact fiber invariance of `liftWindowRejuvenationCode`: any `moveState`-invariant
conditional law on `state` at window `windowVal` lifts to an invariant fiber law
on `(state, List obs)`. -/
@[trust_claim] theorem liftWindowRejuvenation_invariant
    (moveState : Code (state :: .list obs :: row :: context) .prob state)
    (moveSafe : Safe moveState Measure.Set.univ)
    (windowVal : (space (.list obs)).Carrier)
    (rowVal : (space row).Carrier) (input : (environment context).Carrier)
    (stateLaw : SFinite.Law (space state))
    (inv : SFinite.bind stateLaw
      (MCMC.Invariant.Law.sectionLaw
        (Hom.comp (Laws.embed .prob (space state)) (meaning moveState moveSafe))
        (windowVal, rowVal, input)) = stateLaw) :
    let embed : Hom (space state) (space (.product state (.list obs))) :=
      Space.pair (Hom.identity (space state)) (Hom.constant _ _ windowVal)
    Ch.Meaning.Square.Carries.Invariant
      (SFinite.map embed stateLaw)
      (MCMC.Invariant.Law.sectionLaw
        (Hom.comp (Laws.embed .prob (space (.product state (.list obs))))
          (meaning (liftWindowRejuvenationCode moveState)
            (liftWindowRejuvenationCode_safe moveSafe)))
        (rowVal, input)) := by
  intro embed
  unfold Ch.Meaning.Square.Carries.Invariant Ch.Meaning.Square.Carries.Carries
  rw [SFinite.bind_map]
  have hStep :
      Hom.comp
        (MCMC.Invariant.Law.sectionLaw
          (Hom.comp (Laws.embed .prob (space (.product state (.list obs))))
            (meaning (liftWindowRejuvenationCode moveState)
              (liftWindowRejuvenationCode_safe moveSafe)))
          (rowVal, input))
        embed =
      Hom.comp (SFinite.map embed)
        (MCMC.Invariant.Law.sectionLaw
          (Hom.comp (Laws.embed .prob (space state)) (meaning moveState moveSafe))
          (windowVal, rowVal, input)) := by
    refine Hom.ext fun s => ?_
    change Laws.embed (Grade.join .prob .prob) (space (.product state (.list obs)))
      (meaning (liftWindowRejuvenationCode moveState)
        (liftWindowRejuvenationCode_safe moveSafe) (embed s, rowVal, input)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) _ _
      (liftWindowRejuvenationCode_safe moveSafe)
      (Safe.subst moveState windowLiftSubst windowLiftSubst_safe moveSafe)
      (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))
      (embed s, rowVal, input)]
    have hSub : meaning (moveState.subst windowLiftSubst)
        (Safe.subst moveState windowLiftSubst windowLiftSubst_safe moveSafe)
        (embed s, rowVal, input) =
        meaning moveState moveSafe (s, windowVal, rowVal, input) := by
      refine subst_at moveState moveSafe windowLiftSubst windowLiftSubst_safe _
        (embed s, rowVal, input) (s, windowVal, rowVal, input) ?_
      intro ty v
      cases v with
      | head =>
          exact (Safe.Rules.projectFirst_apply
            (context := .product state (.list obs) :: row :: context)
            (.var .head) (Safe.projectFirst (Safe.var .head)) (Safe.var .head)
            (embed s, rowVal, input)).trans (by rw [Safe.Values.var_apply]; rfl)
      | tail v =>
          cases v with
          | head =>
              exact (Safe.Rules.projectSecond_apply
                (context := .product state (.list obs) :: row :: context)
                (.var .head) (Safe.projectSecond (Safe.var .head)) (Safe.var .head)
                (embed s, rowVal, input)).trans (by rw [Safe.Values.var_apply]; rfl)
          | tail v => exact Safe.Values.var_apply (.tail v) _ _
    rw [hSub]
    have hCont :
        Hom.comp (Laws.embed .prob (space (.product state (.list obs))))
          (Hom.comp
            (meaning (.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))))
              (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _)))))
            (Space.pair (Hom.identity (space state))
              (Hom.constant (space state) (environment (.product state (.list obs) :: row :: context))
                (embed s, rowVal, input)))) =
        Hom.comp (SFinite.unit (space (.product state (.list obs)))) embed := by
      refine Hom.ext fun s' => ?_
      change Laws.embed .prob (space (.product state (.list obs)))
        (meaning (context := state :: .product state (.list obs) :: row :: context)
          (.ret (.pair (.var .head) (.projectSecond (.var (.tail .head)))))
          (Safe.ret (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))))
          (s', embed s, rowVal, input)) =
        SFinite.pure (space (.product state (.list obs))) (embed s')
      rw [Safe.Rules.ret_everywhere_of _ _ (Safe.pair (Safe.var _) (Safe.projectSecond (Safe.var _))),
        Space.Laws.embed_unit .prob,
        Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)),
        Safe.Values.var_apply,
        Safe.Rules.projectSecond_apply _ _ (Safe.var _),
        Safe.Values.var_apply]
      rfl
    rw [hCont]
    exact (SFinite.bind_map _ _ _).symm.trans (SFinite.bind_unit _)
  rw [hStep, ← SFinite.map_bind, inv]

/-- Mixture invariance helper: if a kernel `step` leaves every fiber `fiber a`
invariant, then `step` leaves any mixture `SFinite.bind baseLaw fiber` invariant. -/
@[trust_claim] theorem invariant_of_bind_invariant {A B : Core.Law.QSpace.{0}}
    (baseLaw : SFinite.Law A) (fiber : Hom A (SFinite.object B))
    (step : Hom B (SFinite.object B))
    (hfib : ∀ a, Ch.Meaning.Square.Carries.Invariant (fiber a) step) :
    Ch.Meaning.Square.Carries.Invariant (SFinite.bind baseLaw fiber) step := by
  unfold Ch.Meaning.Square.Carries.Invariant Ch.Meaning.Square.Carries.Carries at hfib ⊢
  rw [SFinite.bind_assoc]
  congr 1
  exact Hom.ext fun a => hfib a

/-- Lift a latent rejuvenation kernel `moveZ` and a deterministic summary /
consolidation rebuild `consolidate` into a joint `(latent, summary)` rejuvenation
kernel for `CollapsedIBIS` and `Coherent` SMC via `liftTableRefreshCode`. -/
@[reducible] def liftConsolidationRefresh
    (moveZ : Code (latent :: row :: context) .prob latent)
    (consolidate : Val (latent :: row :: context) summary) :
    Code (.product latent summary :: row :: context) .prob (.product latent summary) :=
  liftTableRefreshCode moveZ consolidate

/-- Exact invariance of `liftConsolidationRefresh` on the deterministic
consolidation graph over any `moveZ`-invariant latent law. -/
@[trust_claim] theorem liftConsolidationRefresh_invariant
    (moveZ : Code (latent :: row :: context) .prob latent)
    (consolidate : Val (latent :: row :: context) summary)
    (moveSafe : Safe moveZ Measure.Set.univ)
    (consolidateSafe : Safe consolidate Measure.Set.univ)
    (rowVal : (space row).Carrier) (input : (environment context).Carrier)
    (latentLaw : SFinite.Law (space latent))
    (inv : SFinite.bind latentLaw
      (MCMC.Invariant.Law.sectionLaw
        (Hom.comp (Laws.embed .prob (space latent)) (meaning moveZ moveSafe))
        (rowVal, input)) = latentLaw) :
    let graph : Hom (space latent) (space (.product latent summary)) :=
      Space.pair (Hom.identity (space latent))
        (Hom.comp (meaning consolidate consolidateSafe)
          (Space.pair (Hom.identity (space latent)) (Hom.constant _ _ (rowVal, input))))
    Ch.Meaning.Square.Carries.Invariant
      (SFinite.map graph latentLaw)
      (MCMC.Invariant.Law.sectionLaw
        (Hom.comp (Laws.embed .prob (space (.product latent summary)))
          (meaning (liftConsolidationRefresh moveZ consolidate)
            (liftTableRefreshCode_safe moveSafe consolidateSafe)))
        (rowVal, input)) :=
  liftTableRefresh_invariant moveZ consolidate moveSafe consolidateSafe rowVal input latentLaw inv

end SmcLifting

end RePPL.Inference.SMC.Consolidation
