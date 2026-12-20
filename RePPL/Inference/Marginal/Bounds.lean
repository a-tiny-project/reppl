module

public import RePPL.Inference.Core.Bounds
public import RePPL.Inference.Exact.Forms.Bounds
public import RePPL.Inference.Marginal.Collapsed
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Bounds

open RePPL.Inference.Core
open RePPL.Inference.Core.Bounds
open RePPL.Inference.Exact.Forms.Bounds
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame
open Probability.Measure
open Probability.Measure.Divergence
open Probability.Real
open Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section CollapseKernelBridge

variable {context : Ctx} {grade : Grade} {ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- First-order kernel reading of a collapsed program `M` equals the kernel
bind of its residual and its exact `Prob` readback at every environment. -/
@[trust_claim] theorem collapsed_kernel_eq_bind
    {M : Code context grade ty} (collapsed : Collapsed M)
    {resFo : FirstOrder collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    (env : Env base context) :
    sourceMeaning.kernel env =
      (residualMeaning.kernel env).bind
        (readbackMeaning.kernel.precomp (fun r => (r, env))
          (Space.pair_measurable (MeasurableMap.identity resFo.space)
            (MeasurableMap.constant resFo.space environment.space env))) := by
  let progMeaning : FirstOrderInterpretation environment result collapsed.program :=
    residualMeaning.bind readbackMeaning
  have eqProg : sourceMeaning.kernel env = progMeaning.kernel env := by
    rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply,
      Ch.Meaning.FirstOrder.Values.lawMeasure_eq, Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
    have lawAt := collapsed.law (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment env)
    have hSrc : Marginal.law M collapsed.sourceSafe
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment env) =
        Ch.Meaning.Space.Monad.Laws.embed grade (Ch.Meaning.Space.Types.space ty)
          (Ch.Meaning.Safe.Meaning.meaning M sourceMeaning.safe
            (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment env)) := rfl
    have hPrg : Marginal.law collapsed.program collapsed.programSafe
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment env) =
        Ch.Meaning.Space.Monad.Laws.embed (collapsed.grade.join .prob)
          (Ch.Meaning.Space.Types.space ty)
          (Ch.Meaning.Safe.Meaning.meaning collapsed.program progMeaning.safe
            (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment env)) := rfl
    rw [hSrc, hPrg] at lawAt
    exact congrArg (fun law : SFinite.Law (Ch.Meaning.Space.Types.space ty) =>
      law.val.map (Ch.Meaning.Space.Comparison.toAtomic result)
        (Ch.Meaning.FirstOrder.Values.toAtomic_measurable result)) lawAt
  rw [eqProg]
  exact FirstOrderInterpretation.kernel_bind residualMeaning readbackMeaning env

/-- A collapsed program has the exact same total mass `Z` as its residual at
every environment. -/
@[trust_claim] theorem collapsed_mass_eq
    {M : Code context grade ty} (collapsed : Collapsed M)
    {resFo : FirstOrder collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    (env : Env base context) :
    sourceMeaning.kernel env Set.univ = residualMeaning.kernel env Set.univ := by
  rw [collapsed_kernel_eq_bind collapsed sourceMeaning residualMeaning readbackMeaning env,
    Measure.bind_apply _ _ result.space.univ]
  have oneFn : (fun r => readbackMeaning.kernel (r, env) Set.univ) = fun _ => ENNReal.one :=
    funext fun r => (readbackMeaning.kernel_isProbability (r, env)).univ_eq_one
  change lintegral (residualMeaning.kernel env)
    (fun r => readbackMeaning.kernel (r, env) Set.univ) = _
  rw [oneFn, lintegral_const, ENNReal.one_mul]

/-- A collapsed program has the exact same `logMass` as its residual at every
environment. -/
@[trust_claim] theorem collapsed_logMass_eq
    {M : Code context grade ty} (collapsed : Collapsed M)
    {resFo : FirstOrder collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    (env : Env base context) :
    logMass (sourceMeaning.kernel env) = logMass (residualMeaning.kernel env) := by
  unfold logMass
  rw [collapsed_mass_eq collapsed sourceMeaning residualMeaning readbackMeaning env]

/-- Normalization commutes with a trailing exact `Prob` readback:
`normalize (residual >>= readback) = (normalize residual) >>= readback`. -/
@[trust_claim] theorem collapsed_normalize_eq_bind_readback
    {M : Code context grade ty} (collapsed : Collapsed M)
    {resFo : FirstOrder collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    (env : Env base context)
    (normSrc : Measure.IsNormalizable (sourceMeaning.kernel env))
    (normRes : Measure.IsNormalizable (residualMeaning.kernel env)) :
    Measure.normalize (sourceMeaning.kernel env) normSrc =
      (Measure.normalize (residualMeaning.kernel env) normRes).bind
        (readbackMeaning.kernel.precomp (fun r => (r, env))
          (Space.pair_measurable (MeasurableMap.identity resFo.space)
            (MeasurableMap.constant resFo.space environment.space env))) := by
  have massSame := collapsed_mass_eq collapsed sourceMeaning residualMeaning readbackMeaning env
  have bindEq := collapsed_kernel_eq_bind collapsed sourceMeaning residualMeaning readbackMeaning env
  rcases ENNReal.exists_finite_of_finite normRes.finite.univ_finite with ⟨Z, hZ⟩
  have ZNeZero : Z ≠ NNReal.zero := fun eq0 => normRes.nonzero (by rw [hZ, eq0]; rfl)
  have hZSrc : sourceMeaning.kernel env Set.univ = ENNReal.finite Z := massSame.trans hZ
  rw [Measure.normalize_eq_of_total_eq _ normSrc hZSrc,
    Measure.normalize_eq_of_total_eq _ normRes hZ, bindEq, Measure.smul_bind]

end CollapseKernelBridge

section LogMassPreservation

variable {context : Ctx} {grade : Grade} {ty : Ty} {τ τ₁ τ₂ : Type}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {tables : Space τ} {tables₁ : Space τ₁} {tables₂ : Space τ₂}

/-- Transfer any `lowerBoundEReal` on `logMass` (such as ELBO or IWELBO) from
`collapsed.residual` to `M` with the EXACT same estimator exhibit (never
running `collapsed.readback`). -/
@[trust_claim] theorem collapsed_logMass_lowerBound
    {M : Code context grade ty} (collapsed : Collapsed M)
    {resFo : FirstOrder collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    {est : RealBoundEstimator environment.space tables}
    (bound : lowerBoundEReal (fun env => logMass (residualMeaning.kernel env)) est) :
    lowerBoundEReal (fun env => logMass (sourceMeaning.kernel env)) est :=
  lowerBoundEReal_mono
    (fun env => by
      rw [collapsed_logMass_eq collapsed sourceMeaning residualMeaning readbackMeaning env]
      exact EReal.le_refl _)
    bound

/-- Transfer any `upperBoundEReal` on `logMass` (such as EUBO or CUBO₂) from
`collapsed.residual` to `M` with the EXACT same estimator exhibit. -/
@[trust_claim] theorem collapsed_logMass_upperBound
    {M : Code context grade ty} (collapsed : Collapsed M)
    {resFo : FirstOrder collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    {est : RealBoundEstimator environment.space tables}
    (bound : upperBoundEReal (fun env => logMass (residualMeaning.kernel env)) est) :
    upperBoundEReal (fun env => logMass (sourceMeaning.kernel env)) est :=
  upperBoundEReal_mono
    (fun env => by
      rw [collapsed_logMass_eq collapsed sourceMeaning residualMeaning readbackMeaning env]
      exact EReal.le_refl _)
    bound

/-- Transfer a two-sided `sandwichEReal` on `logMass` from `collapsed.residual`
to `M` with the exact same pair of exhibits. -/
@[trust_claim] theorem collapsed_logMass_sandwich
    {M : Code context grade ty} (collapsed : Collapsed M)
    {resFo : FirstOrder collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    {estL : RealBoundEstimator environment.space tables₁}
    {estU : RealBoundEstimator environment.space tables₂}
    (sand : sandwichEReal (fun env => logMass (residualMeaning.kernel env)) (estL, estU)) :
    sandwichEReal (fun env => logMass (sourceMeaning.kernel env)) (estL, estU) :=
  ⟨collapsed_logMass_lowerBound collapsed sourceMeaning residualMeaning readbackMeaning sand.1,
   collapsed_logMass_upperBound collapsed sourceMeaning residualMeaning readbackMeaning sand.2⟩

end LogMassPreservation

section ReadbackCancellation

variable {context : Ctx} {ty : Ty} {τ : Type}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {tables : Space τ}

/-- Compile-time `Collapsed` readback cancellation for `KL` on normalized
`Prob` programs using the `Collapsed` witnesses directly when both share the
same residual type and readback program. -/
@[trust_claim] theorem collapsed_kl_cancel_same_readback
    {P Q : context ⊢ Prob ty}
    (colP : Collapsed P) (colQ : Collapsed Q)
    (sameRes : colP.result = colQ.result)
    (sameRead : sameRes ▸ colP.readback = colQ.readback)
    {resFo : FirstOrder colP.result}
    (pMeaning : FirstOrderInterpretation environment result P)
    (qMeaning : FirstOrderInterpretation environment result Q)
    (resPMeaning : FirstOrderInterpretation environment resFo colP.residual)
    (resQMeaning : FirstOrderInterpretation environment resFo (sameRes ▸ colQ.residual))
    (resPProb : ∀ env, Measure.IsProbability (resPMeaning.kernel env))
    (resQProb : ∀ env, Measure.IsProbability (resQMeaning.kernel env))
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result colP.readback)
    {est : RealBoundEstimator environment.space tables}
    (bound : upperBoundEReal
      (fun env => klEReal (resPMeaning.kernel env) (resQMeaning.kernel env)) est) :
    upperBoundEReal (fun env => klEReal (pMeaning.kernel env) (qMeaning.kernel env)) est := by
  cases colP with
  | mk exhP holdsP =>
    cases colQ with
    | mk exhQ holdsQ =>
      cases exhP with
      | mk gP rP resP aftP rdP =>
        cases exhQ with
        | mk gQ rQ resQ aftQ rdQ =>
          dsimp only [Collapsed.result, Collapsed.readback, Collapsed.residual] at *
          cases sameRes
          cases sameRead
          have pBind := collapsed_kernel_eq_bind ⟨⟨gP, rP, resP, aftP, rdP⟩, holdsP⟩
            pMeaning resPMeaning readbackMeaning
          have qBind := collapsed_kernel_eq_bind ⟨⟨gQ, rP, resQ, aftQ, rdP⟩, holdsQ⟩
            qMeaning resQMeaning readbackMeaning
          refine upperBoundEReal_mono (fun env => ?_)
            (kl_bind_same_right_upperBound
              (P := resPMeaning.kernel) (Q := resQMeaning.kernel)
              resPProb resQProb
              (K := fun env => readbackMeaning.kernel.precomp (fun r => (r, env))
                (Space.pair_measurable (MeasurableMap.identity resFo.space)
                  (MeasurableMap.constant resFo.space environment.space env)))
              (fun env r => readbackMeaning.kernel_isProbability (r, env))
              bound)
          rw [pBind env, qBind env]
          exact EReal.le_refl _

/-- Compile-time `Collapsed` readback cancellation for Jeffreys divergence on
two collapsed `Prob` programs sharing the same exact `readback`. -/
@[trust_claim] theorem collapsed_jeffreys_cancel_same_readback
    {P Q : context ⊢ Prob ty}
    (colP : Collapsed P) (colQ : Collapsed Q)
    (sameRes : colP.result = colQ.result)
    (sameRead : sameRes ▸ colP.readback = colQ.readback)
    {resFo : FirstOrder colP.result}
    (pMeaning : FirstOrderInterpretation environment result P)
    (qMeaning : FirstOrderInterpretation environment result Q)
    (resPMeaning : FirstOrderInterpretation environment resFo colP.residual)
    (resQMeaning : FirstOrderInterpretation environment resFo (sameRes ▸ colQ.residual))
    (resPProb : ∀ env, Measure.IsProbability (resPMeaning.kernel env))
    (resQProb : ∀ env, Measure.IsProbability (resQMeaning.kernel env))
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result colP.readback)
    {est : RealBoundEstimator environment.space tables}
    (bound : upperBoundEReal
      (fun env => jeffreysEReal (resPMeaning.kernel env) (resQMeaning.kernel env)) est) :
    upperBoundEReal (fun env => jeffreysEReal (pMeaning.kernel env) (qMeaning.kernel env)) est := by
  cases colP with
  | mk exhP holdsP =>
    cases colQ with
    | mk exhQ holdsQ =>
      cases exhP with
      | mk gP rP resP aftP rdP =>
        cases exhQ with
        | mk gQ rQ resQ aftQ rdQ =>
          dsimp only [Collapsed.result, Collapsed.readback, Collapsed.residual] at *
          cases sameRes
          cases sameRead
          have pBind := collapsed_kernel_eq_bind ⟨⟨gP, rP, resP, aftP, rdP⟩, holdsP⟩
            pMeaning resPMeaning readbackMeaning
          have qBind := collapsed_kernel_eq_bind ⟨⟨gQ, rP, resQ, aftQ, rdP⟩, holdsQ⟩
            qMeaning resQMeaning readbackMeaning
          refine upperBoundEReal_mono (fun env => ?_)
            (jeffreys_bind_same_right_upperBound
              (P := resPMeaning.kernel) (Q := resQMeaning.kernel)
              resPProb resQProb
              (K := fun env => readbackMeaning.kernel.precomp (fun r => (r, env))
                (Space.pair_measurable (MeasurableMap.identity resFo.space)
                  (MeasurableMap.constant resFo.space environment.space env)))
              (fun env r => readbackMeaning.kernel_isProbability (r, env))
              bound)
          rw [pBind env, qBind env]
          exact EReal.le_refl _

/-- Compile-time `Collapsed` posterior cancellation for `KL`: given a collapsed
unnormalized scored model `col : Collapsed M` and an approximate posterior
`Code.bind qRes col.readback` that reuses the exact conjugate `col.readback`,
any `upperBoundEReal` on `KL(normalize col.residual ‖ qRes)` directly
upper-bounds `KL(normalize M ‖ qRes >>= col.readback)` with the EXACT same
exhibit (never executing or scoring the collapsed latents). -/
@[trust_claim] theorem collapsed_posterior_kl_cancel_readback
    {grade : Grade} {M : Code context grade ty}
    (collapsed : Collapsed M) {resFo : FirstOrder collapsed.result}
    {qRes : context ⊢ Prob collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    (qResMeaning : FirstOrderInterpretation environment resFo qRes)
    (normSrc : ∀ env, Measure.IsNormalizable (sourceMeaning.kernel env))
    (normRes : ∀ env, Measure.IsNormalizable (residualMeaning.kernel env))
    {est : RealBoundEstimator environment.space tables}
    (bound : upperBoundEReal
      (fun env => klEReal
        (Measure.normalize (residualMeaning.kernel env) (normRes env))
        (qResMeaning.kernel env)) est) :
    upperBoundEReal
      (fun env => klEReal
        (Measure.normalize (sourceMeaning.kernel env) (normSrc env))
        ((qResMeaning.bind readbackMeaning).kernel env)) est := by
  refine upperBoundEReal_mono (fun env => ?_) bound
  unfold klEReal
  rw [collapsed_normalize_eq_bind_readback collapsed sourceMeaning residualMeaning readbackMeaning
      env (normSrc env) (normRes env),
    FirstOrderInterpretation.kernel_bind qResMeaning readbackMeaning env]
  exact (ereal_ofENNReal_le_iff _ _).mpr
    (kl_bind_same_right
      (Measure.normalize_isProbability _ (normRes env))
      (qResMeaning.kernel_isProbability env)
      (fun r => readbackMeaning.kernel_isProbability (r, env)))

/-- Compile-time `Collapsed` posterior cancellation for reverse `KL(q ‖ normalize M)`. -/
@[trust_claim] theorem collapsed_posterior_reverseKL_cancel_readback
    {grade : Grade} {M : Code context grade ty}
    (collapsed : Collapsed M) {resFo : FirstOrder collapsed.result}
    {qRes : context ⊢ Prob collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    (qResMeaning : FirstOrderInterpretation environment resFo qRes)
    (normSrc : ∀ env, Measure.IsNormalizable (sourceMeaning.kernel env))
    (normRes : ∀ env, Measure.IsNormalizable (residualMeaning.kernel env))
    {est : RealBoundEstimator environment.space tables}
    (bound : upperBoundEReal
      (fun env => klEReal
        (qResMeaning.kernel env)
        (Measure.normalize (residualMeaning.kernel env) (normRes env))) est) :
    upperBoundEReal
      (fun env => klEReal
        ((qResMeaning.bind readbackMeaning).kernel env)
        (Measure.normalize (sourceMeaning.kernel env) (normSrc env))) est := by
  refine upperBoundEReal_mono (fun env => ?_) bound
  unfold klEReal
  rw [collapsed_normalize_eq_bind_readback collapsed sourceMeaning residualMeaning readbackMeaning
      env (normSrc env) (normRes env),
    FirstOrderInterpretation.kernel_bind qResMeaning readbackMeaning env]
  exact (ereal_ofENNReal_le_iff _ _).mpr
    (kl_bind_same_right
      (qResMeaning.kernel_isProbability env)
      (Measure.normalize_isProbability _ (normRes env))
      (fun r => readbackMeaning.kernel_isProbability (r, env)))

/-- Compile-time `Collapsed` posterior cancellation for Jeffreys divergence:
drops the shared exact conjugate `collapsed.readback` at compile time, keeping
the residual bound exhibit completely unchanged. -/
@[trust_claim] theorem collapsed_posterior_jeffreys_cancel_readback
    {grade : Grade} {M : Code context grade ty}
    (collapsed : Collapsed M) {resFo : FirstOrder collapsed.result}
    {qRes : context ⊢ Prob collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    (qResMeaning : FirstOrderInterpretation environment resFo qRes)
    (normSrc : ∀ env, Measure.IsNormalizable (sourceMeaning.kernel env))
    (normRes : ∀ env, Measure.IsNormalizable (residualMeaning.kernel env))
    {est : RealBoundEstimator environment.space tables}
    (bound : upperBoundEReal
      (fun env => jeffreysEReal
        (Measure.normalize (residualMeaning.kernel env) (normRes env))
        (qResMeaning.kernel env)) est) :
    upperBoundEReal
      (fun env => jeffreysEReal
        (Measure.normalize (sourceMeaning.kernel env) (normSrc env))
        ((qResMeaning.bind readbackMeaning).kernel env)) est := by
  refine upperBoundEReal_mono (fun env => ?_) bound
  unfold jeffreysEReal
  rw [collapsed_normalize_eq_bind_readback collapsed sourceMeaning residualMeaning readbackMeaning
      env (normSrc env) (normRes env),
    FirstOrderInterpretation.kernel_bind qResMeaning readbackMeaning env]
  exact (ereal_ofENNReal_le_iff _ _).mpr
    (jeffreys_bind_same_right
      (Measure.normalize_isProbability _ (normRes env))
      (qResMeaning.kernel_isProbability env)
      (fun r => readbackMeaning.kernel_isProbability (r, env)))

/-- Extended `Unit ⊕ ℝ` version of `collapsed_posterior_jeffreys_cancel_readback`. -/
@[trust_claim] theorem collapsed_posterior_jeffreys_cancel_readback_ext
    {grade : Grade} {M : Code context grade ty}
    (collapsed : Collapsed M) {resFo : FirstOrder collapsed.result}
    {qRes : context ⊢ Prob collapsed.result}
    (sourceMeaning : FirstOrderInterpretation environment result M)
    (residualMeaning : FirstOrderInterpretation environment resFo collapsed.residual)
    (readbackMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons resFo environment) result collapsed.readback)
    (qResMeaning : FirstOrderInterpretation environment resFo qRes)
    (normSrc : ∀ env, Measure.IsNormalizable (sourceMeaning.kernel env))
    (normRes : ∀ env, Measure.IsNormalizable (residualMeaning.kernel env))
    {est : ExtBoundEstimator environment.space tables}
    (bound : upperBoundExt
      (fun env => jeffreysEReal
        (Measure.normalize (residualMeaning.kernel env) (normRes env))
        (qResMeaning.kernel env)) est) :
    upperBoundExt
      (fun env => jeffreysEReal
        (Measure.normalize (sourceMeaning.kernel env) (normSrc env))
        ((qResMeaning.bind readbackMeaning).kernel env)) est := by
  refine upperBoundExt_mono (fun env => ?_) bound
  unfold jeffreysEReal
  rw [collapsed_normalize_eq_bind_readback collapsed sourceMeaning residualMeaning readbackMeaning
      env (normSrc env) (normRes env),
    FirstOrderInterpretation.kernel_bind qResMeaning readbackMeaning env]
  exact (ereal_ofENNReal_le_iff _ _).mpr
    (jeffreys_bind_same_right
      (Measure.normalize_isProbability _ (normRes env))
      (qResMeaning.kernel_isProbability env)
      (fun r => readbackMeaning.kernel_isProbability (r, env)))

end ReadbackCancellation

end RePPL.Inference.Marginal.Bounds
