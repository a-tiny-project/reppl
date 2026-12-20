module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Base
public import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Core
public import RePPL.Distributions.PolyaGamma.Code
public import RePPL.Distributions.PolyaGamma.Identity
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import RePPL.Meta.Kernel
meta import Trust.Claim

@[expose] public section

/-! # Polya-Gamma mean-field variational coordinate ascent (PG-CAVI)

Factors the dense linear-logit diagonal-Gaussian PG-CAVI kernel and its exact
multi-site variational ELBO monotonicity proofs cleanly inside Layer 2
(`RePPL.Distributions.PolyaGamma`), separate from model-agnostic SMC
consolidation in `RePPL.Inference.SMC.Consolidation`:

1. **Exact multi-site multi-feature PG-CAVI variational lower bound**:
   Defines `QuadEpisode D`, `optimalXi`, `episodeSiteElbo`, `diagonalPriorKL`,
   `multiSiteElbo`, and exact Gauss-Seidel coordinate updates (`pgCoordUpdate`,
   `pgCoordSweepList`, `pgFullSweep`, `pgIteratedSweeps`), proving exact
   monotone ELBO ascent at every local `ξ` refresh, every coordinate update,
   every full sweep, and across iterated sweeps (`multiSiteElbo_xi_monotone`,
   `multiSiteElbo_coord_monotone`, `multiSiteElbo_sweep_monotone`,
   `multiSiteElbo_iteratedSweeps_monotone`).
2. **Composable Choir-lowerable window kernel**:
   Exposes `pgCoordSweepStepFn : ℝ>0 → List (EpisodeEntryTy D) → DiagBeliefTy D → DiagBeliefTy D`,
   so applying a prior precision `λ : ℝ>0` produces a standard window step
   `List (EpisodeEntryTy D) → DiagBeliefTy D → DiagBeliefTy D` that plugs
   directly into `RePPL.Inference.SMC.Consolidation`'s generic rolling-buffer
   combinators (`rollingBufferSweepsFn`, `rollingBufferStepFn`,
   `consolidateLogPopulationWithFn`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.PolyaGamma.Variational

open RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base
open RePPL.Distributions.PolyaGamma.Identity
open RePPL.Distributions.PolyaGamma.Code
open Probability.Analysis
open Probability.Analysis.Logarithm
open Probability.Measure.Real (Carrier)
open Probability.Real
open Probability.Real.Construction.Dedekind

/-! ### Analytic multi-site multi-feature PG-CAVI ELBO and exact coordinate ascent -/

section AnalyticVariational

noncomputable section

/-- Sum of a list of Dedekind reals. -/
def listRealSum : List Carrier → Carrier :=
  List.foldr add zero

/-- One labeled linear-feature episode `(x_t, y_t)` of feature dimension `D`. -/
structure QuadEpisode (D : Nat) where
  features : Fin D → Carrier
  label : Carrier

/-- Sum over `Fin D`. -/
def finSum {D : Nat} (f : Fin D → Carrier) : Carrier :=
  (List.finRange D).foldr (fun d acc => add (f d) acc) zero

/-- Update coordinate `d` of a vector `Fin D → Carrier`. -/
def updateCoord {D : Nat} (vec : Fin D → Carrier) (d : Fin D) (val : Carrier) : Fin D → Carrier :=
  fun j => if j = d then val else vec j

theorem updateCoord_self {D : Nat} (vec : Fin D → Carrier) (d : Fin D) (val : Carrier) :
    updateCoord vec d val d = val := by
  unfold updateCoord
  split
  · rfl
  · contradiction

theorem updateCoord_ne {D : Nat} (vec : Fin D → Carrier) {d j : Fin D}
    (h : j ≠ d) (val : Carrier) :
    updateCoord vec d val j = vec j := by
  unfold updateCoord
  split
  · contradiction
  · rfl

/-- Linear predictor mean `x · μ` for a diagonal Gaussian belief `(μ, v)`. -/
def predMean {D : Nat} (features μ : Fin D → Carrier) : Carrier :=
  finSum (fun d => mul (features d) (μ d))

/-- Linear predictor variance `Σ_d v_d x_d²` for a diagonal Gaussian belief `(μ, v)`. -/
def predVar {D : Nat} (features v : Fin D → Carrier) : Carrier :=
  finSum (fun d => mul (v d) (mul (features d) (features d)))

/-- Optimal local variational parameter `ξ_t = √((x_t · μ)² + Σ_d v_d x_{t,d}²)`. -/
def optimalXi {D : Nat} (ep : QuadEpisode D) (μ v : Fin D → Carrier) : Carrier :=
  let m := predMean ep.features μ
  let s := predVar ep.features v
  (sqrt (NNReal.ofReal (add (mul m m) s))).val

/-- Expected Jaakkola-Jordan site lower bound of episode `ep` under diagonal
Gaussian belief `(μ, v)` at expansion point `ξ`. -/
def episodeSiteElbo {D : Nat} (ep : QuadEpisode D) (μ v : Fin D → Carrier) (ξ : Carrier) :
    Carrier :=
  pgCaviSiteElbo ep.label (predMean ep.features μ) (predVar ep.features v) ξ

/-- Prior KL divergence `KL(∏_d N(μ_d, v_d) ‖ ∏_d N(0, 1 / λ))`. -/
def diagonalPriorKL {D : Nat} (priorPrec : Carrier) (μ v : Fin D → Carrier) : Carrier :=
  finSum (fun d => gaussianKL (μ d) (v d) zero (inverse priorPrec))

/-- Exact multi-site, multi-feature PG-CAVI variational lower bound (ELBO)
over an episode list `episodes` paired with local variational parameters `xis`. -/
def multiSiteElbo {D : Nat} (priorPrec : Carrier) (episodes : List (QuadEpisode D))
    (μ v : Fin D → Carrier) (xis : List Carrier) : Carrier :=
  sub (listRealSum (episodes.zipWith (fun ep ξ => episodeSiteElbo ep μ v ξ) xis))
    (diagonalPriorKL priorPrec μ v)

/-- Exact cavity residual linear potential `R_d` for coordinate `d` across
episodes paired with `xis`. -/
def coordCavityPotential {D : Nat} (d : Fin D) (episodes : List (QuadEpisode D))
    (μ : Fin D → Carrier) (xis : List Carrier) : Carrier :=
  listRealSum (episodes.zipWith (fun ep ξ =>
    let x := ep.features d
    let total := predMean ep.features μ
    let cavityMean := sub total (mul x (μ d))
    let residual := sub (kappa ep.label) (mul (pgMean ξ) cavityMean)
    mul residual x) xis)

/-- Exact site precision `Ω_d = Σ_t pgMean(ξ_t) x_{t,d}²` for coordinate `d`. -/
def coordSitePrecision {D : Nat} (d : Fin D) (episodes : List (QuadEpisode D))
    (xis : List Carrier) : Carrier :=
  listRealSum (episodes.zipWith (fun ep ξ =>
    mul (pgMean ξ) (mul (ep.features d) (ep.features d))) xis)

private theorem foldr_add_nonneg_fin {ι : Type} (f : ι → Carrier) (hf : ∀ i, le zero (f i)) :
    ∀ xs : List ι, le zero (xs.foldr (fun i acc => add (f i) acc) zero)
  | [] => le_refl zero
  | x :: xs => by
      have hx := hf x
      have hxs := foldr_add_nonneg_fin f hf xs
      simp only [List.foldr_cons]
      real_grind

theorem predVar_nonneg {D : Nat} (features : Fin D → Carrier) {v : Fin D → Carrier}
    (hv : ∀ d, lt zero (v d)) : le zero (predVar features v) := by
  unfold predVar finSum
  apply foldr_add_nonneg_fin
  intro d
  have hsq : le zero (mul (features d) (features d)) := by
    rcases le_total zero (features d) with h | h
    · exact mul_nonnegative h h
    · have nh := neg_nonnegative_iff.mpr h
      have := mul_nonnegative nh nh
      real_grind
  exact mul_nonnegative (le_of_lt (hv d)) hsq

theorem coordSitePrecision_nonneg {D : Nat} (d : Fin D) (episodes : List (QuadEpisode D))
    (xis : List Carrier) : le zero (coordSitePrecision d episodes xis) := by
  unfold coordSitePrecision listRealSum
  induction episodes generalizing xis with
  | nil => simp [le_refl]
  | cons ep rest ih =>
      cases xis with
      | nil => simp [le_refl]
      | cons ξ xrest =>
          simp only [List.zipWith_cons_cons, List.foldr_cons]
          have htail := ih xrest
          have hsq : le zero (mul (ep.features d) (ep.features d)) := by
            rcases le_total zero (ep.features d) with h | h
            · exact mul_nonnegative h h
            · have nh := neg_nonnegative_iff.mpr h
              have := mul_nonnegative nh nh
              real_grind
          have hhead : le zero (mul (pgMean ξ) (mul (ep.features d) (ep.features d))) :=
            mul_nonnegative (le_of_lt (pgMean_positive ξ)) hsq
          real_grind

/-- One exact Gauss-Seidel coordinate update on coordinate `d` using its
`(R_d, Ω_d)` cavity summary and zero-learning-rate ridge solve
`μ'_d = R_d / (λ + Ω_d)`, `v'_d = 1 / (λ + Ω_d)`. -/
def pgCoordUpdate {D : Nat} (priorPrec : Carrier) (d : Fin D)
    (episodes : List (QuadEpisode D)) (xis : List Carrier)
    (μ v : Fin D → Carrier) : (Fin D → Carrier) × (Fin D → Carrier) :=
  let r := coordCavityPotential d episodes μ xis
  let omega := coordSitePrecision d episodes xis
  let totalPrec := add priorPrec omega
  (updateCoord μ d (div r totalPrec), updateCoord v d (inverse totalPrec))

theorem pgCoordUpdate_var_positive {D : Nat} {priorPrec : Carrier} (hPrior : lt zero priorPrec)
    (d : Fin D) (episodes : List (QuadEpisode D)) (xis : List Carrier)
    (μ v : Fin D → Carrier) (hv : ∀ j, lt zero (v j)) :
    ∀ j, lt zero ((pgCoordUpdate priorPrec d episodes xis μ v).2 j) := by
  intro j
  unfold pgCoordUpdate
  dsimp only
  by_cases hj : j = d
  · subst hj
    rw [updateCoord_self]
    have hω := coordSitePrecision_nonneg j episodes xis
    exact inverse_of_positive_positive (by real_grind)
  · rw [updateCoord_ne _ hj]
    exact hv j

private theorem foldr_update_split {ι : Type} [DecidableEq ι] (f g : ι → Carrier)
    (d : ι) (hother : ∀ j, j ≠ d → g j = f j) :
    ∀ xs : List ι, xs.Nodup → d ∈ xs →
      sub (xs.foldr (fun j acc => add (g j) acc) zero)
          (xs.foldr (fun j acc => add (f j) acc) zero) =
        sub (g d) (f d)
  | [], _, hmem => (List.not_mem_nil hmem).elim
  | x :: xs, hnodup, hmem => by
      simp only [List.nodup_cons] at hnodup
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hmem with rfl | htail
      · have htailEq :
            xs.foldr (fun j acc => add (g j) acc) zero =
            xs.foldr (fun j acc => add (f j) acc) zero := by
          have hcongr : ∀ {ys : List ι}, (∀ j ∈ ys, g j = f j) →
              ys.foldr (fun j acc => add (g j) acc) zero =
              ys.foldr (fun j acc => add (f j) acc) zero := by
            intro ys hys
            induction ys with
            | nil => rfl
            | cons y ys ih =>
                simp only [List.foldr_cons, hys y (List.mem_cons_self ..),
                  ih (fun j hj => hys j (List.mem_cons_of_mem _ hj))]
          exact hcongr (fun j hj => hother j (fun h => hnodup.1 (h ▸ hj)))
        rw [htailEq]
        real_grind
      · have hxd : x ≠ d := fun h => hnodup.1 (h ▸ htail)
        have hheadEq : g x = f x := hother x hxd
        have hrec := foldr_update_split f g d hother xs hnodup.2 htail
        rw [hheadEq]
        real_grind

theorem finSum_update_diff {D : Nat} (f g : Fin D → Carrier) (d : Fin D)
    (hother : ∀ j, j ≠ d → g j = f j) :
    sub (finSum g) (finSum f) = sub (g d) (f d) :=
  foldr_update_split f g d hother (List.finRange D) (List.nodup_finRange D) (List.mem_finRange d)

/-- Exact monotonicity of the local variational `ξ` update across all episodes
in `multiSiteElbo`. -/
@[trust_claim] theorem multiSiteElbo_xi_monotone {D : Nat} (priorPrec : Carrier)
    (episodes : List (QuadEpisode D)) (μ v : Fin D → Carrier) (hv : ∀ d, lt zero (v d))
    (xis : List Carrier) (hlen : xis.length = episodes.length) :
    le (multiSiteElbo priorPrec episodes μ v xis)
      (multiSiteElbo priorPrec episodes μ v (episodes.map (fun ep => optimalXi ep μ v))) := by
  unfold multiSiteElbo
  have hdata :
      le (listRealSum (episodes.zipWith (fun ep ξ => episodeSiteElbo ep μ v ξ) xis))
        (listRealSum (episodes.zipWith (fun ep ξ => episodeSiteElbo ep μ v ξ)
          (episodes.map (fun ep => optimalXi ep μ v)))) := by
    induction episodes generalizing xis with
    | nil =>
        cases xis with
        | nil => exact le_refl zero
        | cons _ _ => simp at hlen
    | cons ep rest ih =>
        cases xis with
        | nil => simp at hlen
        | cons ξ xrest =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            simp only [List.map_cons, List.zipWith_cons_cons, listRealSum, List.foldr_cons]
            have hhead : le (episodeSiteElbo ep μ v ξ)
                (episodeSiteElbo ep μ v (optimalXi ep μ v)) :=
              pgCaviSiteElbo_xi_monotone (predVar_nonneg ep.features hv) ξ
            have htail := ih xrest hlen
            unfold listRealSum at htail
            real_grind
  real_grind

private theorem episodeSiteElbo_coord_diff {D : Nat} (ep : QuadEpisode D)
    (μ v : Fin D → Carrier) (d : Fin D) (μNew vNew ξ : Carrier) :
    let x := ep.features d
    let cavityMean := sub (predMean ep.features μ) (mul x (μ d))
    let r := mul (sub (kappa ep.label) (mul (pgMean ξ) cavityMean)) x
    let ωSite := mul (pgMean ξ) (mul x x)
    sub (episodeSiteElbo ep (updateCoord μ d μNew) (updateCoord v d vNew) ξ)
        (episodeSiteElbo ep μ v ξ) =
      sub (sub (mul r μNew) (mul (div ωSite two) (add (mul μNew μNew) vNew)))
        (sub (mul r (μ d)) (mul (div ωSite two) (add (mul (μ d) (μ d)) (v d)))) := by
  intro x cavityMean r ωSite
  unfold episodeSiteElbo
  rw [pgCaviSiteElbo_centered, pgCaviSiteElbo_centered]
  have hmeanDiff :
      sub (predMean ep.features (updateCoord μ d μNew)) (predMean ep.features μ) =
        sub (mul x μNew) (mul x (μ d)) := by
    unfold predMean
    have h := finSum_update_diff (fun j => mul (ep.features j) (μ j))
      (fun j => mul (ep.features j) (updateCoord μ d μNew j)) d
      (fun j hj => by rw [updateCoord_ne _ hj])
    simpa only [updateCoord_self] using h
  have hvarDiff :
      sub (predVar ep.features (updateCoord v d vNew)) (predVar ep.features v) =
        sub (mul vNew (mul x x)) (mul (v d) (mul x x)) := by
    unfold predVar
    have h := finSum_update_diff (fun j => mul (v j) (mul (ep.features j) (ep.features j)))
      (fun j => mul (updateCoord v d vNew j) (mul (ep.features j) (ep.features j))) d
      (fun j hj => by rw [updateCoord_ne _ hj])
    simpa only [updateCoord_self] using h
  have hnewMean : predMean ep.features (updateCoord μ d μNew) = add cavityMean (mul x μNew) := by
    dsimp only [cavityMean]
    real_grind
  have holdMean : predMean ep.features μ = add cavityMean (mul x (μ d)) := by
    dsimp only [cavityMean]
    real_grind
  have hlam : jjLambda ξ = div (pgMean ξ) two := rfl
  have hωDiv : div ωSite two = mul (jjLambda ξ) (mul x x) := by
    dsimp only [ωSite]
    rw [hlam, div_eq_mul_inverse, div_eq_mul_inverse]
    real_grind
  have hpg : pgMean ξ = mul two (jjLambda ξ) := pgMean_eq_two_mul_jjLambda ξ
  rw [hnewMean, hωDiv]
  have hnewVar : predVar ep.features (updateCoord v d vNew) =
      add (predVar ep.features v) (sub (mul vNew (mul x x)) (mul (v d) (mul x x))) := by
    real_grind
  rw [hnewVar, holdMean]
  dsimp only [r]
  rw [hpg]
  real_grind

private theorem dataTerm_coord_diff {D : Nat} (episodes : List (QuadEpisode D))
    (μ v : Fin D → Carrier) (d : Fin D) (μNew vNew : Carrier) (xis : List Carrier) :
    let R := coordCavityPotential d episodes μ xis
    let Ω := coordSitePrecision d episodes xis
    sub (listRealSum (episodes.zipWith
          (fun ep ξ => episodeSiteElbo ep (updateCoord μ d μNew) (updateCoord v d vNew) ξ) xis))
        (listRealSum (episodes.zipWith (fun ep ξ => episodeSiteElbo ep μ v ξ) xis)) =
      sub (sub (mul R μNew) (mul (div Ω two) (add (mul μNew μNew) vNew)))
        (sub (mul R (μ d)) (mul (div Ω two) (add (mul (μ d) (μ d)) (v d)))) := by
  induction episodes generalizing xis with
  | nil =>
      simp only [coordCavityPotential, coordSitePrecision, List.zipWith_nil_left,
        listRealSum, List.foldr_nil]
      real_grind
  | cons ep rest ih =>
      cases xis with
      | nil =>
          simp only [coordCavityPotential, coordSitePrecision, List.zipWith_nil_right,
            listRealSum, List.foldr_nil]
          real_grind
      | cons ξ xrest =>
          simp only [coordCavityPotential, coordSitePrecision, List.zipWith_cons_cons,
            listRealSum, List.foldr_cons]
          have hhead := episodeSiteElbo_coord_diff ep μ v d μNew vNew ξ
          have htail := ih xrest
          dsimp only [coordCavityPotential, coordSitePrecision, listRealSum] at htail
          dsimp only at hhead
          have hdivAdd : ∀ a b : Carrier, div (add a b) two = add (div a two) (div b two) := by
            intro a b
            rw [div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse]
            real_grind
          rw [hdivAdd]
          real_grind

/-- Exact monotonicity of a single Gauss-Seidel `(R_d, Ω_d)` coordinate update:
solving `μ'_d = R_d / (λ + Ω_d)` and `v'_d = 1 / (λ + Ω_d)` maximizes
`multiSiteElbo` globally in `(μ_d, v_d)` with zero learning-rate tuning. -/
@[trust_claim] theorem multiSiteElbo_coord_monotone {D : Nat} {priorPrec : Carrier}
    (hPrior : lt zero priorPrec) (d : Fin D) (episodes : List (QuadEpisode D))
    (xis : List Carrier) (μ v : Fin D → Carrier) (hv : ∀ j, lt zero (v j)) :
    let next := pgCoordUpdate priorPrec d episodes xis μ v
    le (multiSiteElbo priorPrec episodes μ v xis)
      (multiSiteElbo priorPrec episodes next.1 next.2 xis) := by
  intro next
  let R := coordCavityPotential d episodes μ xis
  let Ω := coordSitePrecision d episodes xis
  let A := add priorPrec Ω
  let μNew := div R A
  let vNew := inverse A
  have hΩnonneg : le zero Ω := coordSitePrecision_nonneg d episodes xis
  have hAPos : lt zero A := by
    dsimp only [A]
    real_grind
  have hANz : A ≠ zero := nonzero_of_positive hAPos
  have hvOldPos : lt zero (v d) := hv d
  have hvNewPos : lt zero vNew := inverse_of_positive_positive hAPos
  have hPriorNz : priorPrec ≠ zero := nonzero_of_positive hPrior
  have hAeq : A = add priorPrec Ω := rfl
  have hR : R = mul A μNew := by
    dsimp only [R, A, μNew]
    rw [mul_comm, div_mul_cancel _ hANz]
  have hAvNew : mul A vNew = one := mul_inverse_cancel hANz
  have hdiffData := dataTerm_coord_diff episodes μ v d μNew vNew xis
  have hdiffKL :
      sub (diagonalPriorKL priorPrec (updateCoord μ d μNew) (updateCoord v d vNew))
          (diagonalPriorKL priorPrec μ v) =
        sub (gaussianKL μNew vNew zero (inverse priorPrec))
          (gaussianKL (μ d) (v d) zero (inverse priorPrec)) := by
    unfold diagonalPriorKL
    have h := finSum_update_diff
      (fun j => gaussianKL (μ j) (v j) zero (inverse priorPrec))
      (fun j => gaussianKL (updateCoord μ d μNew j) (updateCoord v d vNew j) zero (inverse priorPrec))
      d (fun j hj => by rw [updateCoord_ne _ hj, updateCoord_ne _ hj])
    simpa only [updateCoord_self] using h
  have hklSimp : ∀ (m s : Carrier), lt zero s →
      gaussianKL m s zero (inverse priorPrec) =
        div (sub (sub (mul priorPrec (add s (mul m m))) one)
          (logIntegral (mul priorPrec s))) two := by
    intro m s hs
    unfold gaussianKL
    have hsub0 : sub m zero = m := by real_grind
    have hdivInv : div (add s (mul m m)) (inverse priorPrec) = mul priorPrec (add s (mul m m)) := by
      rw [div_eq_mul_inverse, inverse_inverse, mul_comm]
    have hlogDiv : logIntegral (div (inverse priorPrec) s) = neg (logIntegral (mul priorPrec s)) := by
      have hpos : lt zero (mul priorPrec s) := mul_positive hPrior hs
      have hinvEq : div (inverse priorPrec) s = inverse (mul priorPrec s) := by
        rw [div_eq_mul_inverse, inverse_mul hPriorNz (nonzero_of_positive hs)]
      rw [hinvEq, log_inverse _ hpos]
    rw [hsub0, hdivInv, hlogDiv]
    congr 1
  have hlogDiff :
      sub (logIntegral (mul priorPrec vNew)) (logIntegral (mul priorPrec (v d))) =
        neg (logIntegral (mul A (v d))) := by
    have hp1 : lt zero (mul priorPrec vNew) := mul_positive hPrior hvNewPos
    have hAvOldPos : lt zero (mul A (v d)) := mul_positive hAPos hvOldPos
    have hprod : mul (mul priorPrec vNew) (mul A (v d)) = mul priorPrec (v d) := by
      calc
        mul (mul priorPrec vNew) (mul A (v d))
            = mul (mul priorPrec (v d)) (mul A vNew) := by real_grind
        _ = mul priorPrec (v d) := by rw [hAvNew, mul_one]
    have hlm := log_mul _ _ hp1 hAvOldPos
    rw [hprod] at hlm
    real_grind
  have hElboDiff :
      sub (multiSiteElbo priorPrec episodes next.1 next.2 xis)
          (multiSiteElbo priorPrec episodes μ v xis) =
        add (mul (div A two) (mul (sub (μ d) μNew) (sub (μ d) μNew)))
          (div (sub (sub (mul A (v d)) one) (logIntegral (mul A (v d)))) two) := by
    have h1 :
        sub (multiSiteElbo priorPrec episodes next.1 next.2 xis)
            (multiSiteElbo priorPrec episodes μ v xis) =
          sub (sub (listRealSum (episodes.zipWith
              (fun ep ξ => episodeSiteElbo ep (updateCoord μ d μNew) (updateCoord v d vNew) ξ) xis))
            (listRealSum (episodes.zipWith (fun ep ξ => episodeSiteElbo ep μ v ξ) xis)))
            (sub (diagonalPriorKL priorPrec (updateCoord μ d μNew) (updateCoord v d vNew))
              (diagonalPriorKL priorPrec μ v)) := by
      unfold multiSiteElbo next pgCoordUpdate
      real_grind
    rw [h1, hdiffData, hdiffKL, hklSimp μNew vNew hvNewPos, hklSimp (μ d) (v d) hvOldPos]
    have hdivSub : ∀ a b : Carrier, sub (div a two) (div b two) = div (sub a b) two := by
      intro a b
      rw [div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse]
      real_grind
    change sub (sub (sub (mul R μNew) (mul (div Ω two) (add (mul μNew μNew) vNew)))
        (sub (mul R (μ d)) (mul (div Ω two) (add (mul (μ d) (μ d)) (v d)))))
      (sub (div (sub (sub (mul priorPrec (add vNew (mul μNew μNew))) one)
          (logIntegral (mul priorPrec vNew))) two)
        (div (sub (sub (mul priorPrec (add (v d) (mul (μ d) (μ d)))) one)
          (logIntegral (mul priorPrec (v d)))) two)) = _
    rw [hdivSub]
    have hlogRewrite :
        sub (sub (sub (mul priorPrec (add vNew (mul μNew μNew))) one)
            (logIntegral (mul priorPrec vNew)))
          (sub (sub (mul priorPrec (add (v d) (mul (μ d) (μ d)))) one)
            (logIntegral (mul priorPrec (v d)))) =
        add (sub (mul priorPrec (add vNew (mul μNew μNew)))
            (mul priorPrec (add (v d) (mul (μ d) (μ d)))))
          (logIntegral (mul A (v d))) := by
      have hld := hlogDiff
      real_grind
    rw [hlogRewrite]
    have h2nz := two_nonzero
    apply mul_right_cancel_of_nonzero h2nz
    have cDiv : ∀ z : Carrier, mul (div z two) two = z := fun z => div_mul_cancel z h2nz
    rw [sub_mul, cDiv, add_mul (mul (div A two) (mul (sub (μ d) μNew) (sub (μ d) μNew))), cDiv]
    have hL2 : mul (sub (sub (mul R μNew) (mul (div Ω two) (add (mul μNew μNew) vNew)))
        (sub (mul R (μ d)) (mul (div Ω two) (add (mul (μ d) (μ d)) (v d))))) two =
        sub (sub (mul two (mul R μNew)) (mul Ω (add (mul μNew μNew) vNew)))
          (sub (mul two (mul R (μ d))) (mul Ω (add (mul (μ d) (μ d)) (v d)))) := by
      have cΩ := cDiv Ω
      real_grind
    have hR1 : mul (mul (div A two) (mul (sub (μ d) μNew) (sub (μ d) μNew))) two =
        mul A (mul (sub (μ d) μNew) (sub (μ d) μNew)) := by
      have cA := cDiv A
      real_grind
    rw [hL2, hR1, hR, hAeq]
    have hAv : mul (add priorPrec Ω) vNew = one := hAvNew
    real_grind
  have hterm1 : le zero (mul (div A two) (mul (sub (μ d) μNew) (sub (μ d) μNew))) := by
    have hsq : le zero (mul (sub (μ d) μNew) (sub (μ d) μNew)) := by
      rcases le_total zero (sub (μ d) μNew) with h | h
      · exact mul_nonnegative h h
      · have nh := neg_nonnegative_iff.mpr h
        have := mul_nonnegative nh nh
        real_grind
    exact mul_nonnegative (le_of_lt (div_positive hAPos two_positive)) hsq
  have hterm2 : le zero (div (sub (sub (mul A (v d)) one) (logIntegral (mul A (v d)))) two) := by
    have hlog := log_le_sub_one (mul_positive hAPos hvOldPos)
    apply div_nonnegative _ (le_of_lt two_positive)
    real_grind
  have hnonneg : le zero (sub (multiSiteElbo priorPrec episodes next.1 next.2 xis)
      (multiSiteElbo priorPrec episodes μ v xis)) := by
    rw [hElboDiff]
    real_grind
  real_grind

/-- Gauss-Seidel coordinate sweep over a list of coordinates `coords`. -/
def pgCoordSweepList {D : Nat} (priorPrec : Carrier) (episodes : List (QuadEpisode D))
    (xis : List Carrier) :
    List (Fin D) → (Fin D → Carrier) × (Fin D → Carrier) → (Fin D → Carrier) × (Fin D → Carrier)
  | [], state => state
  | d :: rest, state =>
      pgCoordSweepList priorPrec episodes xis rest
        (pgCoordUpdate priorPrec d episodes xis state.1 state.2)

theorem pgCoordSweepList_monotone {D : Nat} {priorPrec : Carrier} (hPrior : lt zero priorPrec)
    (episodes : List (QuadEpisode D)) (xis : List Carrier) :
    ∀ (coords : List (Fin D)) (state : (Fin D → Carrier) × (Fin D → Carrier)),
      (∀ d, lt zero (state.2 d)) →
        (∀ d, lt zero ((pgCoordSweepList priorPrec episodes xis coords state).2 d)) ∧
        le (multiSiteElbo priorPrec episodes state.1 state.2 xis)
          (multiSiteElbo priorPrec episodes
            (pgCoordSweepList priorPrec episodes xis coords state).1
            (pgCoordSweepList priorPrec episodes xis coords state).2 xis)
  | [], state, hv => ⟨hv, le_refl _⟩
  | d :: rest, state, hv => by
      let mid := pgCoordUpdate priorPrec d episodes xis state.1 state.2
      have hmidPos : ∀ j, lt zero (mid.2 j) :=
        pgCoordUpdate_var_positive hPrior d episodes xis state.1 state.2 hv
      have hstep : le (multiSiteElbo priorPrec episodes state.1 state.2 xis)
          (multiSiteElbo priorPrec episodes mid.1 mid.2 xis) :=
        multiSiteElbo_coord_monotone hPrior d episodes xis state.1 state.2 hv
      obtain ⟨hfinPos, hrest⟩ := pgCoordSweepList_monotone hPrior episodes xis rest mid hmidPos
      exact ⟨hfinPos, le_trans hstep hrest⟩

/-- One complete PG-CAVI variational sweep over a window `episodes`:
refreshes every episode's `ξ_t = √((x_t · μ)² + Σ_d v_d x_{t,d}²)`, then sweeps
all `D` coordinates via exact `(R_d, Ω_d)` cavity ridge updates. -/
def pgFullSweep {D : Nat} (priorPrec : Carrier) (episodes : List (QuadEpisode D))
    (state : ((Fin D → Carrier) × (Fin D → Carrier)) × List Carrier) :
    ((Fin D → Carrier) × (Fin D → Carrier)) × List Carrier :=
  let xisNew := episodes.map (fun ep => optimalXi ep state.1.1 state.1.2)
  let beliefNew := pgCoordSweepList priorPrec episodes xisNew (List.finRange D) state.1
  (beliefNew, xisNew)

/-- Iterate `kSweeps` complete PG-CAVI sweeps over `episodes`. -/
def pgIteratedSweeps {D : Nat} (priorPrec : Carrier) (episodes : List (QuadEpisode D)) :
    Nat → ((Fin D → Carrier) × (Fin D → Carrier)) × List Carrier →
      ((Fin D → Carrier) × (Fin D → Carrier)) × List Carrier
  | 0, state => state
  | k + 1, state => pgIteratedSweeps priorPrec episodes k (pgFullSweep priorPrec episodes state)

/-- Exact monotonicity theorem for one complete PG-CAVI sweep. -/
@[trust_claim] theorem multiSiteElbo_sweep_monotone {D : Nat} {priorPrec : Carrier}
    (hPrior : lt zero priorPrec) (episodes : List (QuadEpisode D))
    (μ v : Fin D → Carrier) (hv : ∀ d, lt zero (v d))
    (xis : List Carrier) (hlen : xis.length = episodes.length) :
    let next := pgFullSweep priorPrec episodes ((μ, v), xis)
    (∀ d, lt zero (next.1.2 d)) ∧
      next.2.length = episodes.length ∧
      le (multiSiteElbo priorPrec episodes μ v xis)
        (multiSiteElbo priorPrec episodes next.1.1 next.1.2 next.2) := by
  intro next
  have hxi := multiSiteElbo_xi_monotone priorPrec episodes μ v hv xis hlen
  obtain ⟨hvNew, hcoords⟩ := pgCoordSweepList_monotone hPrior episodes
    (episodes.map (fun ep => optimalXi ep μ v)) (List.finRange D) (μ, v) hv
  refine ⟨hvNew, List.length_map _, le_trans hxi hcoords⟩

/-- Exact monotonicity theorem for `kSweeps` iterated PG-CAVI sweeps. -/
@[trust_claim] theorem multiSiteElbo_iteratedSweeps_monotone {D : Nat} {priorPrec : Carrier}
    (hPrior : lt zero priorPrec) (episodes : List (QuadEpisode D)) :
    ∀ (kSweeps : Nat) (μ v : Fin D → Carrier) (_hv : ∀ d, lt zero (v d))
      (xis : List Carrier) (_hlen : xis.length = episodes.length),
      let final := pgIteratedSweeps priorPrec episodes kSweeps ((μ, v), xis)
      (∀ d, lt zero (final.1.2 d)) ∧
        le (multiSiteElbo priorPrec episodes μ v xis)
          (multiSiteElbo priorPrec episodes final.1.1 final.1.2 final.2)
  | 0, μ, v, hv, _, _ => ⟨hv, le_refl _⟩
  | k + 1, μ, v, hv, xis, hlen => by
      obtain ⟨hv1, hlen1, hstep1⟩ := multiSiteElbo_sweep_monotone hPrior episodes μ v hv xis hlen
      obtain ⟨hvF, hrest⟩ := multiSiteElbo_iteratedSweeps_monotone hPrior episodes k _ _ hv1 _ hlen1
      exact ⟨hvF, le_trans hstep1 hrest⟩

end

end AnalyticVariational

/-! ### Composable Choir-lowerable PG-CAVI window kernel -/

section ChurchKernel

/-- Diagonal Gaussian belief type `ℝ^[D] × ℝ>0^[D]`. -/
abbrev DiagBeliefTy (D : Nat) : Ty := ty% ℝ^[D] × ℝ>0^[D]

/-- Linear-logit episode entry `(features, kappa)` of dimension `D`. -/
abbrev EpisodeEntryTy (D : Nat) : Ty := ty% ℝ^[D] × ℝ

variable {c : Ctx}

/-- All coordinate indices `[0, ..., D - 1]` as a λCh list of `Fin [D]`. -/
def coordList (D : Nat) : Val c (.list (.index [D])) := ch% range D

/-- Attach current exact-expectation Polya-Gamma precisions `ω_t = pgOmegaFn ξ_t`
to every episode `(x_t, κ_t)` in a window under diagonal Gaussian belief `(μ, v)`. -/
ch def pgBufferRefreshOmegaFn over c {D : Nat} ⊢
    DiagBeliefTy D → List (EpisodeEntryTy D) → List (EpisodeEntryTy D × ℝ>0) :=
  fun belief window =>
    let predict := pgDiagonalPredictFn (D := D)
    foldr
      (fun (ep : EpisodeEntryTy D) (rest : List (EpisodeEntryTy D × ℝ>0)) =>
        let pred := predict belief ep.1
        let xi : ℝ := toReal (sqrt (toNNReal (pred.1 * pred.1 + toReal pred.2)))
        let omega : ℝ>0 := pgOmegaFn xi
        (ep, omega) :: rest)
      []
      window

/-- One exact Gauss-Seidel coordinate update of coordinate `coord : Fin [D]`
across a weighted window `List ((x_t, κ_t), ω_t)` via `(R_d, Ω_d)` cavity
accumulation and ridge solve `(R_d / (λ + Ω_d), 1 / (λ + Ω_d))`. -/
ch def pgBufferCoordStepFn over c {D : Nat} ⊢
    ℝ>0 → Fin [D] → List (EpisodeEntryTy D × ℝ>0) → DiagBeliefTy D → DiagBeliefTy D :=
  fun priorPrecision coord weightedWindow belief =>
    let summary : ℝ × ℝ≥0 :=
      foldr
        (fun (item : EpisodeEntryTy D × ℝ>0) (acc : ℝ × ℝ≥0) =>
          let x : ℝ := item.1.1[coord]
          let totalLogit : ℝ := sum (tabulate fun (j : Fin [D]) => belief.1[j] * item.1.1[j])
          let cavityMean : ℝ := totalLogit - belief.1[coord] * x
          let residual : ℝ := (item.1.2 - toReal item.2 * cavityMean) * x
          let sitePrec : ℝ≥0 := toNNReal (toReal item.2 * (x * x))
          (acc.1 + residual, acc.2 + sitePrec))
        ((0 : ℝ), (0 : ℝ≥0))
        weightedWindow
    let totalPrec : ℝ>0 := priorPrecision + summary.2
    let solvedMean : ℝ := summary.1 / totalPrec
    let solvedVar : ℝ>0 := (1 : ℝ>0) / totalPrec
    (tabulate fun (j : Fin [D]) => if j == coord then solvedMean else belief.1[j],
      tabulate fun (j : Fin [D]) => if j == coord then solvedVar else belief.2[j])

/-- Composable single-sweep PG-CAVI window kernel: given a prior precision
`λ : ℝ>0`, yields a window kernel `List (EpisodeEntryTy D) → DiagBeliefTy D → DiagBeliefTy D`
that refreshes `ω_t = pgOmegaFn ξ_t` and runs a Gauss-Seidel coordinate sweep,
plugging directly into `RePPL.Inference.SMC.Consolidation`'s generic rolling-buffer
combinators. -/
ch def pgCoordSweepStepFn over c {D : Nat} ⊢
    ℝ>0 → List (EpisodeEntryTy D) → DiagBeliefTy D → DiagBeliefTy D :=
  fun priorPrecision window belief =>
    let refresh := pgBufferRefreshOmegaFn (D := D)
    let coordStep := pgBufferCoordStepFn (D := D)
    let weightedWindow := refresh belief window
    foldr
      (fun (coord : Fin [D]) (cur : DiagBeliefTy D) =>
        coordStep priorPrecision coord weightedWindow cur)
      belief
      (coordList D)

theorem pgBufferRefreshOmegaFn_pure {D : Nat} : Pure (pgBufferRefreshOmegaFn (c := c) (D := D)) := by
  kernel_rfl

theorem pgBufferCoordStepFn_pure {D : Nat} : Pure (pgBufferCoordStepFn (c := c) (D := D)) := by
  kernel_rfl

theorem pgCoordSweepStepFn_pure {D : Nat} : Pure (pgCoordSweepStepFn (c := c) (D := D)) := by
  kernel_rfl

end ChurchKernel

end RePPL.Distributions.PolyaGamma.Variational
