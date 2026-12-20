module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Carrier.Base
public import RePPL.Ch.Carrier.Stock.Real
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Syntax.Core
public import RePPL.Distributions.Normal.Polar.Family.Kernel
public import RePPL.Distributions.PolyaGamma.Code
public import RePPL.Distributions.PolyaGamma.Identity
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import RePPL.Meta.Kernel
meta import Trust.Claim

@[expose] public section

/-! # Declarative `Prob` and `SFin` Polya-Gamma augmentation primitives

Compositional probabilistic-programming blocks for Bernoulli-logit observations
and exact conditional Gaussian Polya-Gamma augmentation transitions:

1. **Declarative Bernoulli-logit scoring (`SFin`)**:
   - `bernoulliLogitProbFn`: overflow-safe probability `σ(ψ)` / `σ(-ψ)` in `𝕀`,
     proved equal to `Identity.bernoulliLogitProb` on `base`
     (`bernoulliLogitProbFn_eval`) and linked directly to `Identity.pgMixture_identity`
     (`bernoulliLogitProbFn_eq_pgMixture`).
   - `bernoulliLogitLogLikFn`: overflow-safe exact log-likelihood in `ℝ`.
   - `bernoulliLogitObs`, `linearBernoulliLogitObs`: compositional `SFin Unit`
     observation scores for scalar and linear-feature logits.
2. **Exact conditional Gaussian Polya-Gamma transitions (`Prob`)**:
   - `pgScalarAugmentedStep`: draws from the exact conditional Normal posterior
     given prior `(m₀, v₀)`, centered potential `κ`, and auxiliary precision
     `ω > 0` via `Polar.Family.Kernel.gaussian (pgScalarUpdateFn m₀ v₀ κ ω)`.
     Proves `pgScalarAugmentedStep_safe`, `pgScalarAugmentedStep_kernel`
     (exact `FirstOrderInterpretation` equality to `Normal.kernel`), and
     `pgScalarAugmentedStep_posterior_bridge` (connecting the transition law to
     the normalized `pgPotential`-scored prior via `Identity.pgScalarPosterior_normalize`
     and to the `BernoulliLogit` likelihood via `Identity.pgMixture_identity`).
   - `pgScalarGibbsStep`: binary-label convenience wrapper over `pgScalarAugmentedStep`.
   - `pgDiagonalSample`, `pgDiagonalAugmentedStep`: composable `Prob (ℝ^[D])`
     diagonal-Gaussian prior/posterior draws using `pgDiagonalRank1UpdateFn`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.PolyaGamma.Prob

open RePPL.Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Carrier.Space
open Ch.Meaning Ch.Meaning.Safe.FirstOrder
open RePPL.Distributions.Normal
open RePPL.Distributions.PolyaGamma.Identity
open RePPL.Distributions.PolyaGamma.Code
open Probability.Measure
open Probability.Measure.Real (Carrier borel)
open Probability.Real
open Probability.Real.Construction.Dedekind
open scoped Rat

section DeclarativeBlocks

variable {c : Ctx}

/-- Overflow-safe Bernoulli-logit likelihood `σ(ψ)` for `y = true` and `σ(-ψ)`
for `y = false`, valued in `𝕀`. -/
ch def bernoulliLogitProbFn over c ⊢ 𝔹 → ℝ → 𝕀 :=
  fun y psi =>
    if y then logistic psi else logistic (-psi)

/-- Overflow-safe Bernoulli-logit log-likelihood `log σ(ψ)` for `y = true` and
`log σ(-ψ)` for `y = false`, valued in `ℝ`. -/
ch def bernoulliLogitLogLikFn over c ⊢ 𝔹 → ℝ → ℝ :=
  fun y psi =>
    if (0 : ℝ) < psi then
      let sp : ℝ := log ((1 : ℝ>0) + (exp (-psi) : ℝ>0))
      if y then -sp else -psi - sp
    else
      let sp : ℝ := log ((1 : ℝ>0) + (exp psi : ℝ>0))
      if y then psi - sp else -sp

/-- Declarative `Measure Unit` score for a scalar Bernoulli-logit observation
`y ~ BernoulliLogit(ψ)`. -/
ch def bernoulliLogitObs (y : 𝔹) (psi : ℝ) ⊢ Measure Unit :=
  score (toNNReal (bernoulliLogitProbFn y psi))

/-- Declarative `Measure Unit` score for a linear-predictor Bernoulli-logit
observation `y ~ BernoulliLogit(x · w)`. -/
ch def linearBernoulliLogitObs {D : Nat} (y : 𝔹) (x : ℝ^[D]) (w : ℝ^[D]) ⊢ Measure Unit :=
  score (toNNReal (bernoulliLogitProbFn y (sum (tabulate fun (d : Fin [D]) => x[d] * w[d]))))

/-- Posterior `(mean, variance)` argument for `pgScalarAugmentedStep`. -/
ch def pgScalarPosteriorArg (m₀ : ℝ) (v₀ : ℝ>0) (κ : ℝ) (ω : ℝ>0) ⊢ ℝ × ℝ>0 :=
  pgScalarUpdateFn m₀ v₀ κ ω

/-- Exact conditional Gaussian Gibbs / conjugate transition in `Prob ℝ`:
given prior `N(m₀, v₀)`, centered potential `κ = y - 1/2`, and Polya-Gamma
auxiliary precision `ω > 0`, draws directly from the exact conditional Gaussian
posterior `N((m₀ + v₀ κ) / (1 + v₀ ω), v₀ / (1 + v₀ ω))`. -/
ch def pgScalarAugmentedStep (m₀ : ℝ) (v₀ : ℝ>0) (κ : ℝ) (ω : ℝ>0) ⊢ Prob ℝ :=
  Polar.Family.Kernel.gaussian (pgScalarUpdateFn m₀ v₀ κ ω)

/-- Binary-label conditional Gaussian Gibbs transition in `Prob ℝ`: converts
`y : 𝔹` to centered potential `κ = ±1/2` and draws from `pgScalarAugmentedStep`. -/
ch def pgScalarGibbsStep (m₀ : ℝ) (v₀ : ℝ>0) (y : 𝔹) (ω : ℝ>0) ⊢ Prob ℝ :=
  pgScalarAugmentedStep m₀ v₀ (if y then (1 /. 2 : ℝ) else -(1 /. 2 : ℝ)) ω

/-- Draw a `D`-dimensional vector `w ~ ∏_d N(μ_d, v_d)` independently from a
diagonal Gaussian belief `(μ, v : ℝ^[D] × ℝ>0^[D])`. -/
ch def pgDiagonalSample {D : Nat} (belief : ℝ^[D] × ℝ>0^[D]) ⊢ Prob (ℝ^[D]) :=
  vmap (tabulate fun (d : Fin [D]) => (belief.1[d], belief.2[d])) fun (p : ℝ × ℝ>0) =>
    Polar.Family.Kernel.gaussian p

/-- Rank-1 Polya-Gamma conditional diagonal-Gaussian posterior draw in `Prob (ℝ^[D])`:
updates `belief` with `(x, κ, ω)` via `pgDiagonalRank1UpdateFn` and draws from
the updated diagonal Gaussian belief via `pgDiagonalSample`. -/
ch def pgDiagonalAugmentedStep {D : Nat} (belief : ℝ^[D] × ℝ>0^[D]) (x : ℝ^[D])
    (κ : ℝ) (ω : ℝ>0) ⊢ Prob (ℝ^[D]) := do
  let update := pgDiagonalRank1UpdateFn (D := D)
  let post := update belief x κ ω
  pgDiagonalSample post

theorem bernoulliLogitProbFn_pure : Pure (bernoulliLogitProbFn (c := c)) := by kernel_rfl

theorem bernoulliLogitLogLikFn_pure : Pure (bernoulliLogitLogLikFn (c := c)) := by kernel_rfl

theorem pgScalarPosteriorArg_pure : Pure pgScalarPosteriorArg := by kernel_rfl

end DeclarativeBlocks

/-! ### Exact kernel and Polya-Gamma mixture bridge proofs -/

section Proofs

/-- First-order typing context for `pgScalarAugmentedStep`: `(m₀ : ℝ) (v₀ : ℝ>0) (κ : ℝ) (ω : ℝ>0)`. -/
theorem pgScalarArgEnvironment : FirstOrderContext (ctx% [ℝ, ℝ>0, ℝ, ℝ>0]) :=
  ⟨.real .positive, .real .all, .real .positive, .real .all, True.intro⟩

/-- `bernoulliLogitProbFn` evaluates to `Identity.bernoulliLogitProb` on `base`
for both binary labels `true` (`y = 1`) and `false` (`y = 0`). -/
@[trust_claim] theorem bernoulliLogitProbFn_eval {c : Ctx} (env : Env base c)
    (pure : Pure (bernoulliLogitProbFn (c := c)))
    (y : Bool) (psi : base.Refined .all) :
    ((bernoulliLogitProbFn (c := c)).eval base pure env y psi).val =
      bernoulliLogitProb (if y then one else zero) psi.val := by
  revert pure
  unfold bernoulliLogitProbFn
  intro pure
  simp only [phrase_eval, Var.get, Ty.share, UnaryOp.eval]
  cases y
  · exact (bernoulliLogitProb_zero psi.val).symm
  · exact (bernoulliLogitProb_one psi.val).symm

/-- Direct Polya-Gamma mixture bridge for `bernoulliLogitProbFn`: for any
`PG(1, 0)` measure `μPG` (`IsPolyaGammaOneZero μPG`), the exact Bernoulli-logit
likelihood computed by `bernoulliLogitProbFn` equals half the `PG(1, 0)`
scale-mixture integral of `pgPotential (kappa y) ω ψ`. -/
@[trust_claim] theorem bernoulliLogitProbFn_eq_pgMixture {c : Ctx} (env : Env base c)
    (pure : Pure (bernoulliLogitProbFn (c := c)))
    {μPG : Measure borel} (hPG : IsPolyaGammaOneZero μPG)
    (y : Bool) (psi : base.Refined .all) :
    ENNReal.ofReal ((bernoulliLogitProbFn (c := c)).eval base pure env y psi).val =
      lintegral μPG (fun ω =>
        ENNReal.mul (ENNReal.ofReal (div one two))
          (ENNReal.finite (pgPotential (kappa (if y then one else zero)) ω psi.val))) := by
  rw [bernoulliLogitProbFn_eval env pure y psi]
  exact (pgMixture_identity hPG (if y then one else zero) psi.val).symm

/-- `bernoulliLogitObs` is safe everywhere. -/
@[trust_claim] theorem bernoulliLogitObs_safe :
    Safe bernoulliLogitObs Set.univ :=
  Safe.score (Safe.of_pure (by kernel_rfl) _)

/-- `linearBernoulliLogitObs` is safe everywhere. -/
@[trust_claim] theorem linearBernoulliLogitObs_safe {D : Nat} :
    Safe (linearBernoulliLogitObs (D := D)) Set.univ :=
  Safe.score (Safe.of_pure (by kernel_rfl) _)

/-- `pgScalarPosteriorArg` evaluates to `(pgPosteriorMean, pgPosteriorVariance)` on `base`. -/
theorem pgScalarPosteriorArg_eval (pure : Pure pgScalarPosteriorArg)
    (ω : base.Refined .positive) (κ : base.Refined .all)
    (v₀ : base.Refined .positive) (m₀ : base.Refined .all) :
    let out := pgScalarPosteriorArg.eval base pure (ω, κ, v₀, m₀, ())
    out.1.val = pgPosteriorMean m₀.val v₀.val κ.val ω.val ∧
      out.2.val = pgPosteriorVariance v₀.val ω.val := by
  revert pure
  unfold pgScalarPosteriorArg
  intro pure
  simp only [phrase_eval, Var.get]
  exact pgScalarUpdateFn_eval (c := ctx% [ℝ, ℝ>0, ℝ, ℝ>0]) (env := (ω, κ, v₀, m₀, ()))
    pgScalarUpdateFn_pure m₀ v₀ κ ω

/-- `pgScalarAugmentedStep` is safe everywhere. -/
@[trust_claim] theorem pgScalarAugmentedStep_safe :
    Safe pgScalarAugmentedStep Set.univ := by
  change Safe
    (Polar.Family.Kernel.gaussian.subst
      (Assignment.cons pgScalarPosteriorArg Assignment.nil).substitution) _
  apply Safe.subst
  · intro ty boundVar
    cases boundVar with
    | head => exact Safe.of_pure pgScalarPosteriorArg_pure _
    | tail impossible => nomatch impossible
  · exact Polar.Family.Kernel.gaussian_safe

/-- Exact `FirstOrderInterpretation` kernel theorem: `pgScalarAugmentedStep`
draws from the exact conditional Normal posterior law
`N(pgPosteriorMean m₀ v₀ κ ω, pgPosteriorVariance v₀ ω)`. -/
@[trust_claim] theorem pgScalarAugmentedStep_kernel
    (reading : FirstOrderInterpretation (Γ := ctx% [ℝ, ℝ>0, ℝ, ℝ>0])
      pgScalarArgEnvironment (.real .all) pgScalarAugmentedStep)
    (ω : base.Refined .positive) (κ : base.Refined .all)
    (v₀ : base.Refined .positive) (m₀ : base.Refined .all) :
    reading.kernel (ω, κ, v₀, m₀, ()) =
      (Normal.kernel
          ⟨(pgPosteriorMean m₀.val v₀.val κ.val ω.val, pgPosteriorVariance v₀.val ω.val),
            pgPosteriorVariance_positive v₀.property ω.property⟩).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  let called : FirstOrderInterpretation (Γ := ctx% [ℝ, ℝ>0, ℝ, ℝ>0])
      pgScalarArgEnvironment (.real .all)
      (Polar.Family.Kernel.gaussian.subst
        (Assignment.cons pgScalarPosteriorArg Assignment.nil).substitution) :=
    ⟨reading.safe⟩
  rw [FirstOrderInterpretation.kernel_congr reading called rfl]
  rw [Polar.Family.Kernel.gaussian_call_kernel pgScalarPosteriorArg_pure
      (Safe.of_pure pgScalarPosteriorArg_pure _) called (ω, κ, v₀, m₀, ())]
  have hval := pgScalarPosteriorArg_eval pgScalarPosteriorArg_pure ω κ v₀ m₀
  congr 1
  congr 1
  apply Subtype.ext
  exact Prod.ext hval.1 hval.2

/-- Exact Polya-Gamma posterior-and-mixture bridge for `pgScalarAugmentedStep`:
1. At every auxiliary precision `ω > 0`, `pgScalarAugmentedStep`'s probability
   kernel equals the exact normalized `pgPotential`-scored Normal prior
   `(Normal.Conjugate.priorKernel params).withDensity (pgPotential κ ω)`.
2. For any `PG(1, 0)` measure `μPG` (`IsPolyaGammaOneZero μPG`), marginalizing
   `(1 / 2) * pgPotential (kappa y) ω ψ` over `ω ~ μPG` recovers the exact
   Bernoulli-logit likelihood `bernoulliLogitProb y ψ`. -/
@[trust_claim] theorem pgScalarAugmentedStep_posterior_bridge
    (reading : FirstOrderInterpretation (Γ := ctx% [ℝ, ℝ>0, ℝ, ℝ>0])
      pgScalarArgEnvironment (.real .all) pgScalarAugmentedStep)
    (ω : base.Refined .positive) (κ : base.Refined .all)
    (v₀ : base.Refined .positive) (m₀ : base.Refined .all) :
    let params := pgConjugateParameters m₀.val v₀.val κ.val ω.val v₀.property ω.property
    let unnorm := (Normal.Conjugate.priorKernel params).withDensity
      (fun ψ => ENNReal.finite (pgPotential κ.val ω.val ψ))
    (∀ (norm : Measure.IsNormalizable unnorm),
      reading.kernel (ω, κ, v₀, m₀, ()) =
        (Measure.normalize unnorm norm).map
          Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable) ∧
      (∀ {μPG : Measure borel}, IsPolyaGammaOneZero μPG → ∀ y ψ : Carrier,
        lintegral μPG (fun w =>
            ENNReal.mul (ENNReal.ofReal (div one two))
              (ENNReal.finite (pgPotential (kappa y) w ψ))) =
          ENNReal.ofReal (bernoulliLogitProb y ψ)) := by
  intro params unnorm
  refine ⟨fun norm => ?_, fun hPG y ψ => pgMixture_identity hPG y ψ⟩
  rw [pgScalarAugmentedStep_kernel reading ω κ v₀ m₀,
    pgScalarPosterior_normalize m₀.val v₀.val κ.val ω.val v₀.property ω.property norm]

end Proofs

end RePPL.Distributions.PolyaGamma.Prob
