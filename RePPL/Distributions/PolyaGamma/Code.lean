module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Base
public import RePPL.Ch.Carrier.Stock.Real
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Core
public import RePPL.Distributions.GaussianVector.Update
public import RePPL.Distributions.PolyaGamma.Identity
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import RePPL.Meta.Kernel
meta import Trust.Claim

@[expose] public section

/-! # Polya-Gamma and MacKay predictive moderation combinators as Church code

Pure, total, Choir-lowerable `ch def` combinators for Polya-Gamma `PG(1, c)`
data augmentation, deterministic PG-CAVI updates, scalar and vector Gaussian
conjugate updates, and MacKay probit predictive moderation:

- `kappaFn`: centered label potential `κ = y - 1 / 2`.
- `pgOmegaExactFn`, `jjLambdaExactFn`: exact `PG(1, c)` expectation
  `tanh(|c| / 2) / (2 |c|)` (limit `1 / 4` at `c = 0`) and Jaakkola-Jordan
  curvature `λ(c) = pgMean c / 2`, proved equal to `Identity.pgMean` and
  `Identity.jjLambda` everywhere on `base`.
- `pgOmegaFn`, `jjLambdaFn`: float-safe smooth variants using the second-order
  Maclaurin polynomial `1 / 4 - c² / 48` for `|c| < 1 / 1000`.
- `mackayScaleFn`, `mackayLogitFn`, `mackayPredictiveFn`: MacKay probit
  moderation `σ(μ / √(1 + (π / 8) v))`, proved equal to `Identity.mackayScale`,
  `Identity.mackayLogit`, and `Identity.mackayPredictive`.
- `pgScalarUpdateFn`, `pgScalarCaviStepFn`: closed-form scalar conditional
  Gaussian posterior `(μ', v')` given `ω > 0` and one PG-CAVI step.
- `pgNetworkObservationFn`, `pgNetworkCollapseFn`, `pgNetworkUpdateFn`:
  linear-Gaussian network Polya-Gamma conjugate updates via
  `GaussianVector.Update`.
- `pgDiagonalPredictFn`, `pgDiagonalPredictiveProbFn`,
  `pgDiagonalRank1UpdateFn`, `pgDiagonalSiteUpdateFn`: `O(D)` diagonal Gaussian
  vector predictive moderation, exact rank-1 marginal moment-matched update, and
  coordinate-wise variational site update.
-/

set_option autoImplicit false

namespace RePPL.Distributions.PolyaGamma.Code

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Ch.Meaning
open RePPL.Distributions.GaussianVector
open RePPL.Distributions.PolyaGamma.Identity
open Probability.Analysis
open Probability.Analysis.Real
open Probability.Measure.Real (Carrier)
open Probability.Real
open Probability.Real.Construction.Dedekind
open scoped Rat

section Combinators

variable {c : Ctx}

/-- Positive rational literal `1 / 4` in `Domain.positive`. -/
def quarterPos : Domain.RatIn .positive := ⟨1 /. 4, by decide +kernel⟩

/-- Centered Bernoulli-logit linear potential `κ = y - 1 / 2`. -/
ch def kappaFn over c ⊢ ℝ → ℝ :=
  fun y => y - (1 /. 2 : ℝ)

/-- Exact `PG(1, x)` expectation `tanh(|x| / 2) / (2 |x|)` with exact limit `1 / 4`
at `x = 0`. -/
ch def pgOmegaExactFn over c ⊢ ℝ → ℝ>0 :=
  fun x =>
    let mag := |x|
    match toPositive? mag with
    | inl _ => (quarterPos : ℝ>0)
    | inr pos =>
        match toPositive? (tanh (toReal pos / (2 : ℝ>0)) / ((2 : ℝ>0) * pos)) with
        | inl _ => (quarterPos : ℝ>0)
        | inr omega => omega

/-- Numerically smooth `PG(1, x)` expectation for floating-point Choir/Accy
execution: uses the second-order Taylor polynomial `1 / 4 - x² / 48` on
`|x| < 1 / 1000` and `tanh(|x| / 2) / (2 |x|)` outside. -/
ch def pgOmegaFn over c ⊢ ℝ → ℝ>0 :=
  fun x =>
    let mag := |x|
    if mag < (1 /. 1000 : ℝ) then
      match toPositive? ((1 /. 4 : ℝ) - (x * x) / (48 : ℝ>0)) with
      | inl _ => (quarterPos : ℝ>0)
      | inr omega => omega
    else
      match toPositive? mag with
      | inl _ => (quarterPos : ℝ>0)
      | inr pos =>
          match toPositive? (tanh (toReal pos / (2 : ℝ>0)) / ((2 : ℝ>0) * pos)) with
          | inl _ => (quarterPos : ℝ>0)
          | inr omega => omega

/-- Exact Jaakkola-Jordan curvature `λ(ξ) = pgOmegaExactFn ξ / 2`. -/
ch def jjLambdaExactFn over c ⊢ ℝ → ℝ>0 :=
  fun xi => pgOmegaExactFn xi / (2 : ℝ>0)

/-- Smooth Jaakkola-Jordan curvature `λ(ξ) = pgOmegaFn ξ / 2`. -/
ch def jjLambdaFn over c ⊢ ℝ → ℝ>0 :=
  fun xi => pgOmegaFn xi / (2 : ℝ>0)

/-- MacKay probit moderation denominator `√(1 + (π / 8) v)`. -/
ch def mackayScaleFn over c ⊢ ℝ≥0 → ℝ>0 :=
  fun variance => sqrt ((1 : ℝ>0) + toNNReal (π / (8 : ℝ>0)) * variance)

/-- MacKay moderated predictive logit `μ / √(1 + (π / 8) v)`. -/
ch def mackayLogitFn over c ⊢ ℝ → ℝ≥0 → ℝ :=
  fun mean variance => mean / mackayScaleFn variance

/-- MacKay probit-moderated predictive probability `σ(μ / √(1 + (π / 8) v))`. -/
ch def mackayPredictiveFn over c ⊢ ℝ → ℝ≥0 → 𝕀 :=
  fun mean variance => logistic (mackayLogitFn mean variance)

/-- Closed-form conditional scalar Gaussian posterior `(μ', v')` given prior
`(m₀, v₀)`, centered potential `κ`, and Polya-Gamma precision `ω > 0`. -/
ch def pgScalarUpdateFn over c ⊢ ℝ → ℝ>0 → ℝ → ℝ>0 → ℝ × ℝ>0 :=
  fun priorMean priorVariance kappa omega =>
    let denom : ℝ>0 := (1 : ℝ>0) + priorVariance * omega
    let postVar : ℝ>0 := priorVariance / denom
    let postMean : ℝ := (priorMean + toReal priorVariance * kappa) / denom
    (postMean, postVar)

/-- One deterministic scalar PG-CAVI step: computes `ω = pgOmegaFn ξ`, updates
the Gaussian posterior `(μ', v')`, and updates `ξ' = √(μ'² + v')`. -/
ch def pgScalarCaviStepFn over c ⊢ ℝ → ℝ>0 → ℝ → ℝ → (ℝ × ℝ>0) × ℝ :=
  fun priorMean priorVariance kappa xi =>
    let omega : ℝ>0 := pgOmegaFn xi
    let updated := pgScalarUpdateFn priorMean priorVariance kappa omega
    let xiNext : ℝ := toReal (sqrt (toNNReal (updated.1 * updated.1 + toReal updated.2)))
    (updated, xiNext)

/-- Pseudo-observation `((intercept, coeffs, 1 / ω), κ / ω)` bridging a linear
Polya-Gamma site to `GaussianVector.Update`. -/
ch def pgNetworkObservationFn over c ⊢
    ℝ → List ℝ → ℝ → ℝ>0 → GaussianVector.Update.ObservationTy :=
  fun intercept coeffs kappa omega =>
    let invOmega : ℝ>0 := (1 : ℝ>0) / omega
    ((intercept, coeffs, invOmega), kappa / omega)

/-- Exact conditional linear-Gaussian belief network posterior given Polya-Gamma
precision `ω > 0`, lowering through `GaussianVector.Update.collapseFn`. -/
ch def pgNetworkCollapseFn over c ⊢
    List GaussianVector.Network.RowTy → ℝ → List ℝ → ℝ → ℝ>0 →
      List GaussianVector.Network.RowTy :=
  fun rows intercept coeffs kappa omega =>
    GaussianVector.Update.collapseFn rows (pgNetworkObservationFn intercept coeffs kappa omega)

/-- Single-pass conditional Gaussian evidence and updated belief rows given
Polya-Gamma precision `ω > 0`, lowering through `GaussianVector.Update.updateFn`. -/
ch def pgNetworkUpdateFn over c ⊢
    List GaussianVector.Network.RowTy → ℝ → List ℝ → ℝ → ℝ>0 →
      ℝ≥0 × List GaussianVector.Network.RowTy :=
  fun rows intercept coeffs kappa omega =>
    GaussianVector.Update.updateFn rows (pgNetworkObservationFn intercept coeffs kappa omega)

/-- Predictive logit mean and variance `(x · μ, Σ_d v_d x_d²)` of a diagonal
Gaussian belief `(μ, v)` at feature vector `x`. -/
ch def pgDiagonalPredictFn over c {D : Nat} ⊢
    (ℝ^[D] × ℝ>0^[D]) → ℝ^[D] → ℝ × ℝ≥0 :=
  fun belief features =>
    let meanLogit : ℝ := sum (tabulate fun (d : Fin [D]) => belief.1[d] * features[d])
    let varLogit : ℝ≥0 := sum (tabulate fun (d : Fin [D]) =>
      toNNReal (toReal belief.2[d] * (features[d] * features[d])))
    (meanLogit, varLogit)

/-- MacKay probit-moderated predictive probability for a diagonal Gaussian
belief `(μ, v)` at feature vector `x`. -/
ch def pgDiagonalPredictiveProbFn over c {D : Nat} ⊢
    (ℝ^[D] × ℝ>0^[D]) → ℝ^[D] → 𝕀 :=
  fun belief features =>
    let predict := pgDiagonalPredictFn (D := D)
    let pred := predict belief features
    mackayPredictiveFn pred.1 pred.2

/-- Exact `O(D)` rank-1 Sherman-Morrison marginal moment-matched posterior
update of a diagonal Gaussian prior `(μ, v)` conditioned on a Polya-Gamma
linear site `(x, κ, ω)`. -/
ch def pgDiagonalRank1UpdateFn over c {D : Nat} ⊢
    (ℝ^[D] × ℝ>0^[D]) → ℝ^[D] → ℝ → ℝ>0 → ℝ^[D] × ℝ>0^[D] :=
  fun belief features kappa omega =>
    let predict := pgDiagonalPredictFn (D := D)
    let pred := predict belief features
    let denom : ℝ>0 := (1 : ℝ>0) + toNNReal omega * pred.2
    let innov : ℝ := (kappa - toReal omega * pred.1) / denom
    let nextMean : ℝ^[D] := tabulate fun (d : Fin [D]) =>
      belief.1[d] + toReal belief.2[d] * features[d] * innov
    let nextVar : ℝ>0^[D] := tabulate fun (d : Fin [D]) =>
      let v := belief.2[d]
      let x := features[d]
      let selfTerm : ℝ≥0 := toNNReal (toReal v * (x * x))
      let restVar : ℝ≥0 := toNNReal (toReal pred.2 - toReal selfTerm)
      let numer : ℝ>0 := (1 : ℝ>0) + toNNReal omega * restVar
      v * (numer / denom)
    (nextMean, nextVar)

/-- Coordinate-wise variational site update for a diagonal Gaussian belief
`(μ, v)` at `(x, κ, ω)`, updating each coordinate against the cavity residual
`κ - ω (x · μ - μ_d x_d)`. -/
ch def pgDiagonalSiteUpdateFn over c {D : Nat} ⊢
    (ℝ^[D] × ℝ>0^[D]) → ℝ^[D] → ℝ → ℝ>0 → ℝ^[D] × ℝ>0^[D] :=
  fun belief features kappa omega =>
    let totalLogit : ℝ := sum (tabulate fun (d : Fin [D]) => belief.1[d] * features[d])
    let nextMean : ℝ^[D] := tabulate fun (d : Fin [D]) =>
      let x := features[d]
      let m := belief.1[d]
      let v := belief.2[d]
      let residual : ℝ := kappa - toReal omega * (totalLogit - m * x)
      let sitePrec : ℝ≥0 := toNNReal (toReal omega * (x * x))
      let denom : ℝ>0 := (1 : ℝ>0) + toNNReal v * sitePrec
      (m + toReal v * (residual * x)) / denom
    let nextVar : ℝ>0^[D] := tabulate fun (d : Fin [D]) =>
      let x := features[d]
      let v := belief.2[d]
      let sitePrec : ℝ≥0 := toNNReal (toReal omega * (x * x))
      let denom : ℝ>0 := (1 : ℝ>0) + toNNReal v * sitePrec
      v / denom
    (nextMean, nextVar)

theorem kappaFn_pure : Pure (kappaFn (c := c)) := by kernel_rfl
theorem pgOmegaExactFn_pure : Pure (pgOmegaExactFn (c := c)) := by kernel_rfl
theorem pgOmegaFn_pure : Pure (pgOmegaFn (c := c)) := by kernel_rfl
theorem jjLambdaExactFn_pure : Pure (jjLambdaExactFn (c := c)) := by kernel_rfl
theorem jjLambdaFn_pure : Pure (jjLambdaFn (c := c)) := by kernel_rfl
theorem mackayScaleFn_pure : Pure (mackayScaleFn (c := c)) := by kernel_rfl
theorem mackayLogitFn_pure : Pure (mackayLogitFn (c := c)) := by kernel_rfl
theorem mackayPredictiveFn_pure : Pure (mackayPredictiveFn (c := c)) := by kernel_rfl
theorem pgScalarUpdateFn_pure : Pure (pgScalarUpdateFn (c := c)) := by kernel_rfl
theorem pgScalarCaviStepFn_pure : Pure (pgScalarCaviStepFn (c := c)) := by kernel_rfl
theorem pgNetworkObservationFn_pure : Pure (pgNetworkObservationFn (c := c)) := by kernel_rfl
theorem pgNetworkCollapseFn_pure : Pure (pgNetworkCollapseFn (c := c)) := by kernel_rfl
theorem pgNetworkUpdateFn_pure : Pure (pgNetworkUpdateFn (c := c)) := by kernel_rfl
theorem pgDiagonalPredictFn_pure {D : Nat} : Pure (pgDiagonalPredictFn (c := c) (D := D)) := by kernel_rfl
theorem pgDiagonalPredictiveProbFn_pure {D : Nat} :
    Pure (pgDiagonalPredictiveProbFn (c := c) (D := D)) := by kernel_rfl
theorem pgDiagonalRank1UpdateFn_pure {D : Nat} :
    Pure (pgDiagonalRank1UpdateFn (c := c) (D := D)) := by kernel_rfl
theorem pgDiagonalSiteUpdateFn_pure {D : Nat} :
    Pure (pgDiagonalSiteUpdateFn (c := c) (D := D)) := by kernel_rfl

end Combinators

section Evaluation

variable {c : Ctx} (env : Env base c)

private theorem rat_half : base.rat (1 /. 2) = div one Identity.two := by
  change selection.ofRat (1 /. 2) = div one Identity.two
  apply mul_right_cancel_of_nonzero two_nonzero
  rw [div_mul_cancel _ two_nonzero]
  unfold Identity.two
  rw [← ofRat_mul]
  have h : (1 /. 2 : Rat) * 2 = 1 := by decide +kernel
  rw [h, ofRat_one]

private theorem rat_quarter : base.rat (1 /. 4) = div one four := by
  change selection.ofRat (1 /. 4) = div one four
  apply mul_right_cancel_of_nonzero four_nonzero
  rw [div_mul_cancel _ four_nonzero]
  unfold four
  rw [← ofRat_mul]
  have h : (1 /. 4 : Rat) * 4 = 1 := by decide +kernel
  rw [h, ofRat_one]

/-- `kappaFn` evaluates to `Identity.kappa` on `base`. -/
@[trust_claim] theorem kappaFn_eval (pure : Pure (kappaFn (c := c)))
    (y : base.Refined .all) :
    ((kappaFn (c := c)).eval base pure env y).val = kappa y.val := by
  revert pure
  unfold kappaFn kappa
  intro pure
  simp only [phrase_eval, Var.get, Ty.share, BinaryOp.eval, LiteralForm.denote]
  exact congrArg (sub y.val) rat_half

/-- `pgOmegaExactFn` evaluates to `Identity.pgMean` at every real on `base`. -/
@[trust_claim] theorem pgOmegaExactFn_eval (pure : Pure (pgOmegaExactFn (c := c)))
    (x : base.Refined .all) :
    ((pgOmegaExactFn (c := c)).eval base pure env x).val = pgMean x.val := by
  have hltIff : base.lt x.val (base.rat 0) = true ↔ lt x.val zero := by
    change @decide (lt x.val (selection.ofRat 0)) (Classical.propDecidable _) = true ↔ _
    rw [ofRat_zero, @decide_eq_true_eq (lt x.val zero) (Classical.propDecidable _)]
  revert pure
  unfold pgOmegaExactFn
  intro pure
  simp only [phrase_eval, Var.get, Ty.share, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote]
  cases hlt : base.lt x.val (base.rat 0)
  · dsimp only
    have hnotLt : ¬ lt x.val zero := fun h => by
      have := hltIff.mpr h
      rw [hlt] at this
      cases this
    have hxNonneg : le zero x.val := by
      by_cases h0 : le zero x.val
      · exact h0
      · exact False.elim (hnotLt ⟨(le_total x.val zero).resolve_right h0, h0⟩)
    by_cases hx0 : x.val = zero
    · split
      · rw [hx0, pgMean_zero]
        exact rat_quarter
      · next v hv =>
          have hvEq : v.val = x.val := Carrier.Base.classify_inr_val hv
          have hvPos : lt zero v.val := v.property
          rw [hvEq, hx0] at hvPos
          exact False.elim (lt_irrefl zero hvPos)
    · have hxPos : lt zero x.val := ⟨hxNonneg, fun h => hx0 (le_antisymm h hxNonneg)⟩
      have hvalEq :
          div (Ch.Carrier.Smooth.tanh (div x.val (selection.ofRat 2)))
            (mul (selection.ofRat 2) x.val) = pgMean x.val :=
        (pgMean_of_nonzero hx0).symm
      have hvalPos : lt zero
          (div (Ch.Carrier.Smooth.tanh (div x.val (selection.ofRat 2)))
            (mul (selection.ofRat 2) x.val)) :=
        hvalEq.symm ▸ pgMean_positive x.val
      split
      · next _ h1 =>
          have h1' : Carrier.Base.classify Domain.positive.Holds x.val = Sum.inl () := h1
          rw [Carrier.Base.classify_of_holds (holds := Domain.positive.Holds) hxPos] at h1'
          cases h1'
      · next v hv =>
          have hvEq : v.val = x.val := Carrier.Base.classify_inr_val hv
          split
          · next _ h2 =>
              have h2' : Carrier.Base.classify Domain.positive.Holds
                  (div (Ch.Carrier.Smooth.tanh (div v.val (selection.ofRat 2)))
                    (mul (selection.ofRat 2) v.val)) = Sum.inl () := h2
              rw [hvEq, Carrier.Base.classify_of_holds (holds := Domain.positive.Holds) hvalPos] at h2'
              cases h2'
          · next w hw =>
              have hwVal : w.val =
                  div (Ch.Carrier.Smooth.tanh (div v.val (selection.ofRat 2)))
                    (mul (selection.ofRat 2) v.val) :=
                Carrier.Base.classify_inr_val hw
              rw [hwVal, hvEq]
              exact hvalEq
  · dsimp only
    have hxNeg : lt x.val zero := hltIff.mp hlt
    have hnegPos : lt zero (neg x.val) := neg_positive_iff.mpr hxNeg
    have hvalEq :
        div (Ch.Carrier.Smooth.tanh (div (neg x.val) (selection.ofRat 2)))
          (mul (selection.ofRat 2) (neg x.val)) = pgMean x.val := by
      rw [← pgMean_of_nonzero (nonzero_of_positive hnegPos), pgMean_neg]
    have hvalPos : lt zero
        (div (Ch.Carrier.Smooth.tanh (div (neg x.val) (selection.ofRat 2)))
          (mul (selection.ofRat 2) (neg x.val))) :=
      hvalEq.symm ▸ pgMean_positive x.val
    split
    · next _ h1 =>
        have h1' : Carrier.Base.classify Domain.positive.Holds (neg x.val) = Sum.inl () := h1
        rw [Carrier.Base.classify_of_holds (holds := Domain.positive.Holds) hnegPos] at h1'
        cases h1'
    · next v hv =>
        have hvEq : v.val = neg x.val := Carrier.Base.classify_inr_val hv
        split
        · next _ h2 =>
            have h2' : Carrier.Base.classify Domain.positive.Holds
                (div (Ch.Carrier.Smooth.tanh (div v.val (selection.ofRat 2)))
                  (mul (selection.ofRat 2) v.val)) = Sum.inl () := h2
            rw [hvEq, Carrier.Base.classify_of_holds (holds := Domain.positive.Holds) hvalPos] at h2'
            cases h2'
        · next w hw =>
            have hwVal : w.val =
                div (Ch.Carrier.Smooth.tanh (div v.val (selection.ofRat 2)))
                  (mul (selection.ofRat 2) v.val) :=
              Carrier.Base.classify_inr_val hw
            rw [hwVal, hvEq]
            exact hvalEq

/-- `jjLambdaExactFn` evaluates to `Identity.jjLambda` at every real on `base`. -/
@[trust_claim] theorem jjLambdaExactFn_eval (pure : Pure (jjLambdaExactFn (c := c)))
    (ξ : base.Refined .all) :
    ((jjLambdaExactFn (c := c)).eval base pure env ξ).val = jjLambda ξ.val := by
  revert pure
  unfold jjLambdaExactFn jjLambda
  intro pure
  simp only [phrase_eval, Var.get, Ty.share]
  change div ((pgOmegaExactFn (c := .real .all :: c)).eval base _ (ξ, env) ξ).val (selection.ofRat 2) =
    div (pgMean ξ.val) Identity.two
  rw [pgOmegaExactFn_eval]

/-- `mackayScaleFn` evaluates to `Identity.mackayScale` at every `v ≥ 0` on `base`. -/
@[trust_claim] theorem mackayScaleFn_eval (pure : Pure (mackayScaleFn (c := c)))
    (v : base.Refined .nonneg) :
    ((mackayScaleFn (c := c)).eval base pure env v).val = mackayScale v.val := by
  revert pure
  unfold mackayScaleFn mackayScale
  intro pure
  simp only [phrase_eval, Var.get, Ty.share, NullaryOp.eval, UnaryOp.eval, BinaryOp.eval,
    LiteralForm.denote]
  have harg : add (selection.ofRat 1) (mul (div pi (selection.ofRat 8)) v.val) =
      add one (mul (div pi eight) v.val) := by
    rw [ofRat_one]
  change (sqrt (NNReal.ofReal (add (selection.ofRat 1) (mul (div pi (selection.ofRat 8)) v.val)))).val = _
  rw [harg]

/-- `mackayLogitFn` evaluates to `Identity.mackayLogit` at every `(μ, v ≥ 0)` on `base`. -/
@[trust_claim] theorem mackayLogitFn_eval (pure : Pure (mackayLogitFn (c := c)))
    (μ : base.Refined .all) (v : base.Refined .nonneg) :
    ((mackayLogitFn (c := c)).eval base pure env μ v).val = mackayLogit μ.val v.val := by
  revert pure
  unfold mackayLogitFn mackayLogit
  intro pure
  simp only [phrase_eval, Var.get, Ty.share]
  change div μ.val ((mackayScaleFn (c := .real .nonneg :: .real .all :: c)).eval base _ (v, μ, env) v).val =
    div μ.val (mackayScale v.val)
  rw [mackayScaleFn_eval]

/-- `mackayPredictiveFn` evaluates to `Identity.mackayPredictive` at every `(μ, v ≥ 0)` on `base`. -/
@[trust_claim] theorem mackayPredictiveFn_eval (pure : Pure (mackayPredictiveFn (c := c)))
    (μ : base.Refined .all) (v : base.Refined .nonneg) :
    ((mackayPredictiveFn (c := c)).eval base pure env μ v).val = mackayPredictive μ.val v.val := by
  revert pure
  unfold mackayPredictiveFn mackayPredictive
  intro pure
  simp only [phrase_eval, Var.get, Ty.share]
  change Ch.Carrier.Smooth.logistic
      ((mackayLogitFn (c := .real .nonneg :: .real .all :: c)).eval base _ (v, μ, env) μ v).val =
    Ch.Carrier.Smooth.logistic (mackayLogit μ.val v.val)
  rw [mackayLogitFn_eval]

/-- `pgScalarUpdateFn` evaluates to `(Identity.pgPosteriorMean, Identity.pgPosteriorVariance)`
at every runtime parameter tuple on `base`. -/
@[trust_claim] theorem pgScalarUpdateFn_eval (pure : Pure (pgScalarUpdateFn (c := c)))
    (m₀ : base.Refined .all) (v₀ : base.Refined .positive)
    (κ : base.Refined .all) (ω : base.Refined .positive) :
    let out := (pgScalarUpdateFn (c := c)).eval base pure env m₀ v₀ κ ω
    out.1.val = pgPosteriorMean m₀.val v₀.val κ.val ω.val ∧
      out.2.val = pgPosteriorVariance v₀.val ω.val := by
  revert pure
  unfold pgScalarUpdateFn pgPosteriorMean pgPosteriorVariance
  intro pure
  simp only [phrase_eval, Var.get, Ty.share, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote]
  change div (add m₀.val (mul v₀.val κ.val)) (add (selection.ofRat 1) (mul v₀.val ω.val)) =
      div (add m₀.val (mul v₀.val κ.val)) (add one (mul v₀.val ω.val)) ∧
    div v₀.val (add (selection.ofRat 1) (mul v₀.val ω.val)) =
      div v₀.val (add one (mul v₀.val ω.val))
  rw [ofRat_one]
  exact ⟨rfl, rfl⟩

end Evaluation

end RePPL.Distributions.PolyaGamma.Code
