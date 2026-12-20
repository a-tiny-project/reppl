module

public import Probability.Measure.Divergence.DataProcessing
public import Probability.Measure.Normalization
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Measure.Divergence

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Analysis.Logarithm
open Probability.Inference

universe u v

public section

/-- A symmetric measure of mismatch between two distributions `μ` and `ν` that
penalizes both missing modes and misplaced mass, formed by summing the forward
and reverse KL divergences (the *Jeffreys divergence*
`J(μ, ν) = KL(μ ‖ ν) + KL(ν ‖ μ)`).

Valued in `ENNReal` (`[0, ∞]`). Vanishes on finite measures if and only if
`μ = ν`, upper-bounds both `KL(μ ‖ ν)` and `KL(ν ‖ μ)`, and can be estimated
without knowing an intractable normalizing constant `Z` because `log Z` cancels
between the two expectations. -/
@[expose] noncomputable def jeffreys {α : Type u} {space : Space α}
    (μ ν : Measure space) : ENNReal :=
  ENNReal.add (kl μ ν) (kl ν μ)

/-- Jeffreys divergence is symmetric. -/
@[trust_claim] theorem jeffreys_symm {α : Type u} {space : Space α}
    (μ ν : Measure space) : jeffreys μ ν = jeffreys ν μ :=
  ENNReal.add_comm (kl μ ν) (kl ν μ)

/-- Any finite measure has zero Jeffreys divergence from itself. -/
@[trust_claim] theorem jeffreys_self {α : Type u} {space : Space α}
    {μ : Measure space} (hμ : Measure.IsFinite μ) :
    jeffreys μ μ = ENNReal.zero := by
  unfold jeffreys
  rw [kl_self hμ, ENNReal.add_zero]

/-- Forward KL is bounded above by Jeffreys divergence. -/
@[trust_claim] theorem kl_le_jeffreys_left {α : Type u} {space : Space α}
    (μ ν : Measure space) : ENNReal.le (kl μ ν) (jeffreys μ ν) := by
  unfold jeffreys
  simpa only [ENNReal.add_zero] using ENNReal.add_le_add_left (ENNReal.zero_le (kl ν μ)) (kl μ ν)

/-- Reverse KL is bounded above by Jeffreys divergence. -/
@[trust_claim] theorem kl_le_jeffreys_right {α : Type u} {space : Space α}
    (μ ν : Measure space) : ENNReal.le (kl ν μ) (jeffreys μ ν) := by
  rw [jeffreys_symm]
  exact kl_le_jeffreys_left ν μ

/-- Missing forward support yields infinite Jeffreys divergence. -/
@[trust_claim] theorem jeffreys_of_not_ac_left {α : Type u} {space : Space α}
    {μ ν : Measure space} (notAC : ¬ Measure.AbsolutelyContinuous μ ν) :
    jeffreys μ ν = ENNReal.top := by
  unfold jeffreys
  rw [kl_of_not_ac notAC, ENNReal.top_add]

/-- Missing reverse support yields infinite Jeffreys divergence. -/
@[trust_claim] theorem jeffreys_of_not_ac_right {α : Type u} {space : Space α}
    {μ ν : Measure space} (notAC : ¬ Measure.AbsolutelyContinuous ν μ) :
    jeffreys μ ν = ENNReal.top := by
  rw [jeffreys_symm]
  exact jeffreys_of_not_ac_left notAC

/-- For finite measures, Jeffreys divergence vanishes if and only if the two
measures are equal. -/
@[trust_claim] theorem jeffreys_eq_zero_iff {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsFinite μ) (hν : Measure.IsFinite ν) :
    jeffreys μ ν = ENNReal.zero ↔ μ = ν := by
  constructor
  · intro zeroJ
    have klZero : kl μ ν = ENNReal.zero :=
      ENNReal.eq_zero_of_le_zero (zeroJ ▸ kl_le_jeffreys_left μ ν)
    exact (kl_eq_zero_iff hμ hν).mp klZero
  · intro eq
    subst eq
    exact jeffreys_self hμ

/-- Chain rule for Jeffreys divergence across `semiproduct` when both directions
have jointly measurable kernel Radon-Nikodym derivatives. -/
@[trust_claim] theorem jeffreys_semiproduct_chain_rule {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    {K₁ K₂ : Kernel source target}
    (hK₁ : ∀ x, Measure.IsProbability (K₁ x))
    (hK₂ : ∀ x, Measure.IsProbability (K₂ x))
    (d₁₂ : Kernel.RadonNikodymDerivative K₁ K₂)
    (d₂₁ : Kernel.RadonNikodymDerivative K₂ K₁) :
    jeffreys (μ₁.semiproduct K₁ (Kernel.IsSFinite.ofMarkov hK₁))
             (μ₂.semiproduct K₂ (Kernel.IsSFinite.ofMarkov hK₂)) =
      ENNReal.add (jeffreys μ₁ μ₂)
        (ENNReal.add (lintegral μ₁ (fun x => kl (K₁ x) (K₂ x)))
          (lintegral μ₂ (fun x => kl (K₂ x) (K₁ x)))) := by
  unfold jeffreys
  rw [kl_semiproduct_chain_rule hμ₁ hμ₂ hK₁ hK₂ d₁₂,
    kl_semiproduct_chain_rule hμ₂ hμ₁ hK₂ hK₁ d₂₁]
  rw [ENNReal.add_assoc, ← ENNReal.add_assoc (lintegral μ₁ _),
    ENNReal.add_comm (lintegral μ₁ _) (kl μ₂ μ₁), ENNReal.add_assoc (kl μ₂ μ₁),
    ← ENNReal.add_assoc]

/-- Shared downstream noise or simulation preserves symmetric mismatch: extending
two distributions `μ₁` and `μ₂` by the same Markov transition `K` leaves their
joint Jeffreys divergence unchanged (`J(μ₁ ⋉ K, μ₂ ⋉ K) = J(μ₁, μ₂)`).

Exact shared-continuation cancellation for Jeffreys divergence on joint
semiproducts when `μ₁, μ₂` are probability measures and `K` is a Markov kernel. -/
@[trust_claim] theorem jeffreys_semiproduct_same_right {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    {K : Kernel source target} (hK : ∀ x, Measure.IsProbability (K x)) :
    jeffreys (μ₁.semiproduct K (Kernel.IsSFinite.ofMarkov hK))
             (μ₂.semiproduct K (Kernel.IsSFinite.ofMarkov hK)) = jeffreys μ₁ μ₂ := by
  unfold jeffreys
  rw [kl_semiproduct_same_right hμ₁ hμ₂ hK, kl_semiproduct_same_right hμ₂ hμ₁ hK]

/-- Pushforward data-processing inequality for Jeffreys divergence. -/
@[trust_claim] theorem jeffreys_map_le {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    {f : α → β} (hf : MeasurableMap source target f) :
    ENNReal.le (jeffreys (μ₁.map f hf) (μ₂.map f hf)) (jeffreys μ₁ μ₂) :=
  ENNReal.add_le_add (kl_map_le hμ₁ hμ₂ hf) (kl_map_le hμ₂ hμ₁ hf)

/-- Post-processing can only reduce symmetric mismatch: passing two distributions
through the same stochastic channel `K` and marginalizing out the input can
never increase their Jeffreys divergence (`J(μ₁ >>= K, μ₂ >>= K) ≤ J(μ₁, μ₂)`).

Data-processing inequality for Jeffreys divergence under `Measure.bind` with a
shared Markov kernel `K`. -/
@[trust_claim] theorem jeffreys_bind_same_right {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    {K : Kernel source target} (hK : ∀ x, Measure.IsProbability (K x)) :
    ENNReal.le (jeffreys (μ₁.bind K) (μ₂.bind K)) (jeffreys μ₁ μ₂) :=
  ENNReal.add_le_add (kl_bind_same_right hμ₁ hμ₂ hK) (kl_bind_same_right hμ₂ hμ₁ hK)

/-- Additivity of Jeffreys divergence on independent product probability measures. -/
@[trust_claim] theorem jeffreys_prod {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source} {ν₁ ν₂ : Measure target}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    (hν₁ : Measure.IsProbability ν₁) (hν₂ : Measure.IsProbability ν₂) :
    jeffreys (Measure.prod μ₁ ν₁ (Measure.SFinite.ofFinite hν₁.to_finite))
             (Measure.prod μ₂ ν₂ (Measure.SFinite.ofFinite hν₂.to_finite)) =
      ENNReal.add (jeffreys μ₁ μ₂) (jeffreys ν₁ ν₂) := by
  unfold jeffreys
  rw [kl_prod hμ₁ hμ₂ hν₁ hν₂, kl_prod hμ₂ hμ₁ hν₂ hν₁,
    ENNReal.add_assoc, ← ENNReal.add_assoc (kl ν₁ ν₂),
    ENNReal.add_comm (kl ν₁ ν₂) (kl μ₂ μ₁), ENNReal.add_assoc (kl μ₂ μ₁),
    ← ENNReal.add_assoc]

/-- Average KL mismatch between two conditional inference distributions (for
example, the exact posterior and a variational approximation) across datasets
drawn from `marginal`.

Defined as `lintegral marginal (fun x => kl (pKernel x) (qKernel x))` in
`ENNReal`. -/
@[expose] noncomputable def expectedKL {α : Type u} {β : Type v}
    {obs : Space α} {latent : Space β}
    (marginal : Measure obs) (pKernel qKernel : Kernel obs latent) : ENNReal :=
  lintegral marginal (fun x => kl (pKernel x) (qKernel x))

/-- Average Jeffreys mismatch between two conditional distributions across
datasets drawn from `marginal`.

Defined as `lintegral marginal (fun x => jeffreys (pKernel x) (qKernel x))` in
`ENNReal`. Equals the joint Jeffreys divergence between the paired generative
models (`expectedJeffreys_eq_joint_jeffreys`). -/
@[expose] noncomputable def expectedJeffreys {α : Type u} {β : Type v}
    {obs : Space α} {latent : Space β}
    (marginal : Measure obs) (pKernel qKernel : Kernel obs latent) : ENNReal :=
  lintegral marginal (fun x => jeffreys (pKernel x) (qKernel x))

/-- Prior-predictive expected Jeffreys divergence equals the joint Jeffreys
divergence between `P_X ⋉ P_{Z|X}` and `P_X ⋉ Q`. -/
@[trust_claim] theorem expectedJeffreys_eq_joint_jeffreys {α : Type u} {β : Type v}
    {obs : Space α} {latent : Space β}
    {marginal : Measure obs} (hMarg : Measure.IsProbability marginal)
    {pKernel qKernel : Kernel obs latent}
    (hp : ∀ x, Measure.IsProbability (pKernel x))
    (hq : ∀ x, Measure.IsProbability (qKernel x))
    (dPQ : Kernel.RadonNikodymDerivative pKernel qKernel)
    (dQP : Kernel.RadonNikodymDerivative qKernel pKernel) :
    expectedJeffreys marginal pKernel qKernel =
      jeffreys (marginal.semiproduct pKernel (Kernel.IsSFinite.ofMarkov hp))
               (marginal.semiproduct qKernel (Kernel.IsSFinite.ofMarkov hq)) := by
  rw [jeffreys_semiproduct_chain_rule hMarg hMarg hp hq dPQ dQP, jeffreys_self hMarg.to_finite,
    ENNReal.zero_add]
  have measPQ : ENNRealMeasurable obs (fun x => kl (pKernel x) (qKernel x)) := by
    have eqFn : (fun x => kl (pKernel x) (qKernel x)) =
        fun x => lintegral (qKernel x) (fun z => klIntegrand (dPQ.density x z)) :=
      funext fun x => kl_eq_lintegral_of_isDensity (hp x).to_finite (hq x).to_finite
        (dPQ.fiber x).density_measurable (dPQ.reconstruct x)
    rw [eqFn]
    exact Kernel.lintegral_measurable_joint qKernel (Kernel.IsSFinite.ofMarkov hq)
      (function := fun x z => klIntegrand (dPQ.density x z))
      (klIntegrand_comp_measurable dPQ.density_measurable)
  have measQP : ENNRealMeasurable obs (fun x => kl (qKernel x) (pKernel x)) := by
    have eqFn : (fun x => kl (qKernel x) (pKernel x)) =
        fun x => lintegral (pKernel x) (fun z => klIntegrand (dQP.density x z)) :=
      funext fun x => kl_eq_lintegral_of_isDensity (hq x).to_finite (hp x).to_finite
        (dQP.fiber x).density_measurable (dQP.reconstruct x)
    rw [eqFn]
    exact Kernel.lintegral_measurable_joint pKernel (Kernel.IsSFinite.ofMarkov hp)
      (function := fun x z => klIntegrand (dQP.density x z))
      (klIntegrand_comp_measurable dQP.density_measurable)
  exact lintegral_add marginal measPQ measQP

/-- Pointwise algebraic cancellation of any observation-only normalizer `c`
(such as `log Z(x)`) between two log-ratio evaluations. -/
@[trust_claim] theorem sdos_pointwise_cancel (logP1 logQ1 logP2 logQ2 c : Carrier) :
    sub (sub (add logP1 c) logQ1) (sub (add logP2 c) logQ2) =
      sub (sub logP1 logQ1) (sub logP2 logQ2) := by
  real_grind

/-- Normalizer-free estimation of Jeffreys divergence (the *SDOS* identity): any
unknown constant `c` (such as the log evidence `log Z` of a Bayesian posterior)
cancels identically when subtracting the proposal expectation of the
unnormalized log ratio from the target expectation, leaving exact
`Jeffreys(μ, ν) ≥ 0`.

Requires probability measures `μ, ν` with mutual absolute continuity (`μ ≪ ν`
and `ν ≪ μ`), densities `p, q` against a common base measure, and certified
signed integrals `e₁, e₂` under `μ` and `ν`. -/
@[trust_claim] theorem jeffreys_eq_sdos_expectation {α : Type u} {space : Space α}
    {μ ν base : Measure space}
    (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν)
    {p q : α → ENNReal} (pMeas : ENNRealMeasurable space p) (qMeas : ENNRealMeasurable space q)
    (hp : Measure.IsDensity μ base p) (hq : Measure.IsDensity ν base q)
    (hAC1 : Measure.AbsolutelyContinuous μ ν) (hAC2 : Measure.AbsolutelyContinuous ν μ)
    (c e₁ e₂ : Carrier)
    (int₁ : HasRealIntegral μ (fun z => sub (add (logRatioReal (p z)) c) (logRatioReal (q z))) e₁)
    (int₂ : HasRealIntegral ν (fun z => sub (add (logRatioReal (p z)) c) (logRatioReal (q z))) e₂) :
    jeffreys μ ν = ENNReal.ofReal (sub e₁ e₂) ∧ le zero (sub e₁ e₂) := by
  have fwdInt : HasRealIntegral μ (fun z => sub (logRatioReal (p z)) (logRatioReal (q z))) (sub e₁ c) := by
    refine (int₁.sub (HasRealIntegral.const hμ c)).congr fun z => ?_
    real_grind
  have revInt : HasRealIntegral ν (fun z => sub (logRatioReal (q z)) (logRatioReal (p z))) (sub c e₂) := by
    refine ((HasRealIntegral.const hν c).sub int₂).congr fun z => ?_
    real_grind
  have ⟨kl1Eq, kl1Nonneg⟩ := kl_eq_ofReal_common_base hμ hν pMeas qMeas hp hq hAC1 fwdInt
  have ⟨kl2Eq, kl2Nonneg⟩ := kl_eq_ofReal_common_base hν hμ qMeas pMeas hq hp hAC2 revInt
  have sumCancel : add (sub e₁ c) (sub c e₂) = sub e₁ e₂ := by real_grind
  refine ⟨?_, ?_⟩
  · unfold jeffreys
    rw [kl1Eq, kl2Eq, ← ENNReal.ofReal_add kl1Nonneg kl2Nonneg, sumCancel]
  · rw [← sumCancel]
    exact add_nonnegative kl1Nonneg kl2Nonneg

/-- Exact KL-gap and ELBO lower bound on `log Z` from a `StrictReciprocal`
sampler for proposal `qLaw` targeting unnormalized density `pTilde`. -/
@[trust_claim] theorem elbo_le_logMass_of_strictReciprocal {α : Type u} {space : Space α}
    {base target qLaw : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    (baseSigma : Measure.SigmaFinite base)
    {pTilde q : α → NNReal}
    (pTildeMeas : MeasurableMap space nonnegativeBorel pTilde)
    (qMeas : MeasurableMap space nonnegativeBorel q)
    (targetDensity : Measure.IsDensity target base (fun z => ENNReal.finite (pTilde z)))
    (qDensity : Measure.IsDensity qLaw base (fun z => ENNReal.finite (q z)))
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero) (massEq : target Set.univ = ENNReal.finite Z)
    (strict : StrictReciprocal base qLaw weighted)
    (hAC : Measure.AbsolutelyContinuous qLaw (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero)))
    (rPosAE : weighted.AE (fun draw => draw.2 ≠ NNReal.zero))
    {entQ logPTildeQ negLogR : Carrier}
    (entQInt : HasRealIntegral qLaw (fun z => logIntegral (q z).toReal) entQ)
    (logPTildeInt : HasRealIntegral qLaw (fun z => logIntegral (pTilde z).toReal) logPTildeQ)
    (rInt : HasRealIntegral weighted (fun draw => neg (logIntegral draw.2.toReal)) negLogR) :
    le (sub logPTildeQ negLogR) (logIntegral Z.toReal) ∧
      ENNReal.le (kl qLaw (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero)))
        (ENNReal.ofReal (sub (logIntegral Z.toReal) (sub logPTildeQ negLogR))) := by
  let normCert := Measure.IsNormalizable.of_finite_mass massEq ZNeZero
  let posterior := Measure.normalize target normCert
  have postProb : Measure.IsProbability posterior := Measure.normalize_isProbability target normCert
  have ZPos : lt zero Z.toReal := ⟨Z.property, fun h => ZNeZero (NNReal.ext (le_antisymm h Z.property))⟩
  let pNorm : α → NNReal := fun z => NNReal.div (pTilde z) Z
  have pNormMeas : MeasurableMap space nonnegativeBorel pNorm := by
    let invZ := NNReal.div NNReal.one Z
    have eqMul : pNorm = fun z => NNReal.mul (pTilde z) invZ := by
      funext z
      apply NNReal.ext
      dsimp only [pNorm, invZ]
      rw [NNReal.toReal_div, NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one,
        div_eq_mul_inverse, div_eq_mul_inverse, one_mul]
    rw [eqMul]
    have prodMeas : MeasurableMap space nonnegativeBorel (fun z => NNReal.mul (pTilde z) invZ) :=
      weight_mul_measurable pTildeMeas (MeasurableMap.constant space nonnegativeBorel invZ)
    exact fun {set} => prodMeas
  have postDensity : Measure.IsDensity posterior base (fun z => ENNReal.finite (pNorm z)) := by
    rw [Measure.IsDensity]
    apply Measure.ext
    intro E hE
    have hNorm : posterior = Measure.smul (ENNReal.finite (NNReal.div NNReal.one Z)) target :=
      Measure.normalize_eq_of_total_eq target normCert massEq
    rw [hNorm, Measure.smul_apply_measurable _ _ hE, Measure.withDensity_apply base _ hE,
      targetDensity.apply hE,
      ← lintegral_smul (base.restrict E) (ENNReal.finite (NNReal.div NNReal.one Z))
        (finite_weight_measurable pTildeMeas)]
    apply lintegral_congr
    intro z
    rw [ENNReal.finite_mul_finite]
    apply congrArg ENNReal.finite
    apply NNReal.ext
    dsimp only [pNorm]
    rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_one,
      div_eq_mul_inverse, div_eq_mul_inverse, one_mul, mul_comm]
  have pTildePosPost : posterior.AE (fun z => pTilde z ≠ NNReal.zero) := by
    have vanishing : space.Measurable (fun z => pTilde z = NNReal.zero) := by
      have h := (finite_weight_measurable pTildeMeas).eq_set (ENNRealMeasurable.constant space ENNReal.zero)
      have eqSet : (fun z => pTilde z = NNReal.zero) = fun z => ENNReal.finite (pTilde z) = ENNReal.zero :=
        Set.ext fun z => ⟨fun eq => by rw [eq]; rfl, fun eq => ENNReal.finite_injective eq⟩
      rw [eqSet]
      exact h
    have postNull : posterior (fun z => pTilde z = NNReal.zero) = ENNReal.zero := by
      have hNorm : posterior = Measure.smul (ENNReal.finite (NNReal.div NNReal.one Z)) target :=
        Measure.normalize_eq_of_total_eq target normCert massEq
      rw [hNorm, Measure.smul_apply_measurable _ _ vanishing, targetDensity.eq_withDensity]
      have zeroT : (base.withDensity fun z => ENNReal.finite (pTilde z)) (fun z => pTilde z = NNReal.zero) =
          ENNReal.zero := by
        apply (Measure.withDensity_apply_eq_zero_iff (finite_weight_measurable pTildeMeas) vanishing).mpr
        exact base.null_empty.mono fun _ m => m.2 (congrArg ENNReal.finite m.1)
      rw [zeroT, ENNReal.mul_zero]
    exact Measure.NullSet.mono postNull fun _ h => Classical.byContradiction h
  have pTildePosQ : qLaw.AE (fun z => pTilde z ≠ NNReal.zero) := hAC.ae pTildePosPost
  have logNormAE : qLaw.AEEq
      (fun z => sub (logIntegral (pTilde z).toReal) (logIntegral Z.toReal))
      (fun z => logIntegral (pNorm z).toReal) := by
    refine pTildePosQ.mono fun z hz => ?_
    have pzPos : lt zero (pTilde z).toReal :=
      ⟨(pTilde z).property, fun h => hz (NNReal.ext (le_antisymm h (pTilde z).property))⟩
    show sub (logIntegral (pTilde z).toReal) (logIntegral Z.toReal) =
      logIntegral (NNReal.div (pTilde z) Z).toReal
    rw [NNReal.toReal_div, div_eq_mul_inverse,
      log_mul (pTilde z).toReal (inverse Z.toReal) pzPos (inverse_of_positive_positive ZPos),
      log_inverse Z.toReal ZPos, sub_eq_add_neg]
  have logPNormInt : HasRealIntegral qLaw (fun z => logIntegral (pNorm z).toReal)
      (sub logPTildeQ (logIntegral Z.toReal)) :=
    (logPTildeInt.sub (HasRealIntegral.const strict.probability (logIntegral Z.toReal))).congr_ae
      (MeasurableMap.comp log_measurable (MeasurableMap.comp weight_toReal_measurable pNormMeas)) logNormAE
  have klDiffInt : HasRealIntegral qLaw
      (fun z => sub (logRatioReal (ENNReal.finite (q z))) (logRatioReal (ENNReal.finite (pNorm z))))
      (sub entQ (sub logPTildeQ (logIntegral Z.toReal))) :=
    entQInt.sub logPNormInt
  have ⟨klEq, klNonneg⟩ := kl_eq_ofReal_common_base strict.probability postProb
    (finite_weight_measurable qMeas) (finite_weight_measurable pNormMeas)
    qDensity postDensity hAC klDiffInt
  have jensen := EReal.strictReciprocal_negLog_ge strict qMeas qDensity baseSigma rPosAE entQInt rInt
  have gapLe : le (sub entQ (sub logPTildeQ (logIntegral Z.toReal)))
      (sub (logIntegral Z.toReal) (sub logPTildeQ negLogR)) := by real_grind
  refine ⟨?_, ?_⟩
  · real_grind
  · rw [klEq]
    exact ENNReal.ofReal_monotone gapLe

/-- Exact KL-gap and EUBO upper bound on `log Z` from an `UnbiasedEstimate`
kernel `estQ` for proposal density `q` evaluated at draws from `posterior`. -/
@[trust_claim] theorem logMass_le_eubo_of_unbiasedEstimate {α : Type u} {space : Space α}
    {base target qLaw : Measure space}
    {pTilde q : α → NNReal}
    (pTildeMeas : MeasurableMap space nonnegativeBorel pTilde)
    (qMeas : MeasurableMap space nonnegativeBorel q)
    (targetDensity : Measure.IsDensity target base (fun z => ENNReal.finite (pTilde z)))
    (qDensity : Measure.IsDensity qLaw base (fun z => ENNReal.finite (q z)))
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero) (massEq : target Set.univ = ENNReal.finite Z)
    (hQProb : Measure.IsProbability qLaw)
    (hAC : Measure.AbsolutelyContinuous
      (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero)) qLaw)
    {estQ : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate (fun z => ENNReal.finite (q z)) estQ)
    (estPosAE : ∀ z, q z ≠ NNReal.zero → (estQ z).AE (fun w => w ≠ NNReal.zero))
    {logPTildeP negLogQP negLogEst : Carrier}
    {fiberBound : α → Carrier}
    (logPTildeInt : HasRealIntegral
      (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero))
      (fun z => logIntegral (pTilde z).toReal) logPTildeP)
    (negLogQInt : HasRealIntegral
      (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero))
      (fun z => neg (logIntegral (q z).toReal)) negLogQP)
    (fiberInt : ∀ z, q z ≠ NNReal.zero →
      HasRealIntegral (estQ z) (fun w => neg (logIntegral w.toReal)) (fiberBound z))
    (outerInt : HasRealIntegral
      (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero))
      fiberBound negLogEst) :
    le (logIntegral Z.toReal) (add logPTildeP negLogEst) ∧
      ENNReal.le (kl (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero)) qLaw)
        (ENNReal.ofReal (sub (add logPTildeP negLogEst) (logIntegral Z.toReal))) := by
  let normCert := Measure.IsNormalizable.of_finite_mass massEq ZNeZero
  let posterior := Measure.normalize target normCert
  have postProb : Measure.IsProbability posterior := Measure.normalize_isProbability target normCert
  have ZPos : lt zero Z.toReal := ⟨Z.property, fun h => ZNeZero (NNReal.ext (le_antisymm h Z.property))⟩
  let pNorm : α → NNReal := fun z => NNReal.div (pTilde z) Z
  have pNormMeas : MeasurableMap space nonnegativeBorel pNorm := by
    let invZ := NNReal.div NNReal.one Z
    have eqMul : pNorm = fun z => NNReal.mul (pTilde z) invZ := by
      funext z
      apply NNReal.ext
      dsimp only [pNorm, invZ]
      rw [NNReal.toReal_div, NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one,
        div_eq_mul_inverse, div_eq_mul_inverse, one_mul]
    rw [eqMul]
    have prodMeas : MeasurableMap space nonnegativeBorel (fun z => NNReal.mul (pTilde z) invZ) :=
      weight_mul_measurable pTildeMeas (MeasurableMap.constant space nonnegativeBorel invZ)
    exact fun {set} => prodMeas
  have postDensity : Measure.IsDensity posterior base (fun z => ENNReal.finite (pNorm z)) := by
    rw [Measure.IsDensity]
    apply Measure.ext
    intro E hE
    have hNorm : posterior = Measure.smul (ENNReal.finite (NNReal.div NNReal.one Z)) target :=
      Measure.normalize_eq_of_total_eq target normCert massEq
    rw [hNorm, Measure.smul_apply_measurable _ _ hE, Measure.withDensity_apply base _ hE,
      targetDensity.apply hE,
      ← lintegral_smul (base.restrict E) (ENNReal.finite (NNReal.div NNReal.one Z))
        (finite_weight_measurable pTildeMeas)]
    apply lintegral_congr
    intro z
    rw [ENNReal.finite_mul_finite]
    apply congrArg ENNReal.finite
    apply NNReal.ext
    dsimp only [pNorm]
    rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_one,
      div_eq_mul_inverse, div_eq_mul_inverse, one_mul, mul_comm]
  have pTildePosPost : posterior.AE (fun z => pTilde z ≠ NNReal.zero) := by
    have vanishing : space.Measurable (fun z => pTilde z = NNReal.zero) := by
      have h := (finite_weight_measurable pTildeMeas).eq_set (ENNRealMeasurable.constant space ENNReal.zero)
      have eqSet : (fun z => pTilde z = NNReal.zero) = fun z => ENNReal.finite (pTilde z) = ENNReal.zero :=
        Set.ext fun z => ⟨fun eq => by rw [eq]; rfl, fun eq => ENNReal.finite_injective eq⟩
      rw [eqSet]
      exact h
    have postNull : posterior (fun z => pTilde z = NNReal.zero) = ENNReal.zero := by
      have hNorm : posterior = Measure.smul (ENNReal.finite (NNReal.div NNReal.one Z)) target :=
        Measure.normalize_eq_of_total_eq target normCert massEq
      rw [hNorm, Measure.smul_apply_measurable _ _ vanishing, targetDensity.eq_withDensity]
      have zeroT : (base.withDensity fun z => ENNReal.finite (pTilde z)) (fun z => pTilde z = NNReal.zero) =
          ENNReal.zero := by
        apply (Measure.withDensity_apply_eq_zero_iff (finite_weight_measurable pTildeMeas) vanishing).mpr
        exact base.null_empty.mono fun _ m => m.2 (congrArg ENNReal.finite m.1)
      rw [zeroT, ENNReal.mul_zero]
    exact Measure.NullSet.mono postNull fun _ h => Classical.byContradiction h
  have qPosPost : posterior.AE (fun z => q z ≠ NNReal.zero) := by
    have vanishingQ : space.Measurable (fun z => q z = NNReal.zero) := by
      have h := (finite_weight_measurable qMeas).eq_set (ENNRealMeasurable.constant space ENNReal.zero)
      have eqSet : (fun z => q z = NNReal.zero) = fun z => ENNReal.finite (q z) = ENNReal.zero :=
        Set.ext fun z => ⟨fun eq => by rw [eq]; rfl, fun eq => ENNReal.finite_injective eq⟩
      rw [eqSet]
      exact h
    have qNull : qLaw (fun z => q z = NNReal.zero) = ENNReal.zero := by
      rw [qDensity.eq_withDensity]
      apply (Measure.withDensity_apply_eq_zero_iff (finite_weight_measurable qMeas) vanishingQ).mpr
      exact base.null_empty.mono fun _ m => m.2 (congrArg ENNReal.finite m.1)
    exact Measure.NullSet.mono (hAC vanishingQ qNull) fun _ h => Classical.byContradiction h
  have logNormAE : posterior.AEEq
      (fun z => sub (logIntegral (pTilde z).toReal) (logIntegral Z.toReal))
      (fun z => logIntegral (pNorm z).toReal) := by
    refine pTildePosPost.mono fun z hz => ?_
    have pzPos : lt zero (pTilde z).toReal :=
      ⟨(pTilde z).property, fun h => hz (NNReal.ext (le_antisymm h (pTilde z).property))⟩
    show sub (logIntegral (pTilde z).toReal) (logIntegral Z.toReal) =
      logIntegral (NNReal.div (pTilde z) Z).toReal
    rw [NNReal.toReal_div, div_eq_mul_inverse,
      log_mul (pTilde z).toReal (inverse Z.toReal) pzPos (inverse_of_positive_positive ZPos),
      log_inverse Z.toReal ZPos, sub_eq_add_neg]
  have logPNormInt : HasRealIntegral posterior (fun z => logIntegral (pNorm z).toReal)
      (sub logPTildeP (logIntegral Z.toReal)) :=
    (logPTildeInt.sub (HasRealIntegral.const postProb (logIntegral Z.toReal))).congr_ae
      (MeasurableMap.comp log_measurable (MeasurableMap.comp weight_toReal_measurable pNormMeas)) logNormAE
  have klDiffInt : HasRealIntegral posterior
      (fun z => sub (logRatioReal (ENNReal.finite (pNorm z))) (logRatioReal (ENNReal.finite (q z))))
      (add (sub logPTildeP (logIntegral Z.toReal)) negLogQP) := by
    refine (logPNormInt.add negLogQInt).congr fun z => ?_
    show add (logIntegral (pNorm z).toReal) (neg (logIntegral (q z).toReal)) =
      sub (logIntegral (pNorm z).toReal) (logIntegral (q z).toReal)
    exact (sub_eq_add_neg _ _).symm
  have ⟨klEq, klNonneg⟩ := kl_eq_ofReal_common_base postProb hQProb
    (finite_weight_measurable pNormMeas) (finite_weight_measurable qMeas)
    postDensity qDensity hAC klDiffInt
  have diffNonnegAE : posterior.AE (fun z => le zero (sub (fiberBound z) (neg (logIntegral (q z).toReal)))) := by
    refine qPosPost.mono fun z hqz => ?_
    have jensen := EReal.unbiasedEstimate_negLog_ge unbiased z hqz (estPosAE z hqz) (fiberInt z hqz)
    real_grind
  have diffInt : HasRealIntegral posterior
      (fun z => sub (fiberBound z) (neg (logIntegral (q z).toReal)))
      (sub negLogEst negLogQP) :=
    outerInt.sub negLogQInt
  have diffNonneg : le zero (sub negLogEst negLogQP) := by
    let clamped : α → Carrier := fun z =>
      (NNReal.ofReal (sub (fiberBound z) (neg (logIntegral (q z).toReal)))).toReal
    have clampedMeas : MeasurableMap space borel clamped :=
      MeasurableMap.comp toReal_measurable
        (ofReal_measurable.comp (measurable_sub outerInt.measurable negLogQInt.measurable)).measurableMap
    have clampedAE : posterior.AEEq
        (fun z => sub (fiberBound z) (neg (logIntegral (q z).toReal))) clamped :=
      diffNonnegAE.mono fun z hz => (NNReal.toReal_ofReal hz).symm
    have clampedInt : HasRealIntegral posterior clamped (sub negLogEst negLogQP) :=
      diffInt.congr_ae clampedMeas clampedAE
    exact HasRealIntegral.value_nonnegative (fun z => (NNReal.ofReal _).property) clampedInt
  have gapLe : le (add (sub logPTildeP (logIntegral Z.toReal)) negLogQP)
      (sub (add logPTildeP negLogEst) (logIntegral Z.toReal)) := by real_grind
  refine ⟨?_, ?_⟩
  · real_grind
  · rw [klEq]
    exact ENNReal.ofReal_monotone gapLe

/-- Sandwiching the log model evidence `log Z` between a lower bound (*ELBO*) and
an upper bound (*EUBO*) simultaneously bounds posterior approximation error:
the gap `eubo - elbo` cancels `log Z` identically and upper-bounds the symmetric
Jeffreys divergence `J(μ, ν)`.

Combines `KL(ν ‖ μ) ≤ logZ - elbo` and `KL(μ ‖ ν) ≤ eubo - logZ` with
`elbo ≤ logZ ≤ eubo` to yield `jeffreys μ ν ≤ ENNReal.ofReal (eubo - elbo)`. -/
@[trust_claim] theorem jeffreys_le_eubo_sub_elbo {α : Type u} {space : Space α}
    {μ ν : Measure space} {logZ elbo eubo : Carrier}
    (elboBound : ENNReal.le (kl ν μ) (ENNReal.ofReal (sub logZ elbo)))
    (euboBound : ENNReal.le (kl μ ν) (ENNReal.ofReal (sub eubo logZ)))
    (elboLe : le elbo logZ) (logZLe : le logZ eubo) :
    le elbo logZ ∧ le logZ eubo ∧
      ENNReal.le (jeffreys μ ν) (ENNReal.ofReal (sub eubo elbo)) := by
  refine ⟨elboLe, logZLe, ?_⟩
  unfold jeffreys
  have sumBound := ENNReal.add_le_add euboBound elboBound
  have nonneg1 : le zero (sub eubo logZ) := by real_grind
  have nonneg2 : le zero (sub logZ elbo) := by real_grind
  rw [← ENNReal.ofReal_add nonneg1 nonneg2] at sumBound
  have cancel : add (sub eubo logZ) (sub logZ elbo) = sub eubo elbo := by real_grind
  rwa [cancel] at sumBound

/-- AIDE single-direction KL upper bound: combining a `StrictReciprocal` sampler
for `μ` with an `UnbiasedEstimate` kernel for `ν` upper-bounds `KL(μ ‖ ν)`. -/
@[trust_claim] theorem kl_le_aide_of_strictReciprocal_and_unbiased {α : Type u} {space : Space α}
    {base μ ν : Measure space}
    {weighted : Measure (Space.product space nonnegativeBorel)}
    (baseSigma : Measure.SigmaFinite base)
    {p q : α → NNReal}
    (pMeas : MeasurableMap space nonnegativeBorel p)
    (qMeas : MeasurableMap space nonnegativeBorel q)
    (hp : Measure.IsDensity μ base (fun z => ENNReal.finite (p z)))
    (hq : Measure.IsDensity ν base (fun z => ENNReal.finite (q z)))
    (hνProb : Measure.IsProbability ν)
    (hAC : Measure.AbsolutelyContinuous μ ν)
    (strict : StrictReciprocal base μ weighted)
    (rPosAE : weighted.AE (fun draw => draw.2 ≠ NNReal.zero))
    {estQ : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate (fun z => ENNReal.finite (q z)) estQ)
    (estPosAE : ∀ z, q z ≠ NNReal.zero → (estQ z).AE (fun w => w ≠ NNReal.zero))
    {entP negLogQ negLogR negLogEst : Carrier}
    {fiberBound : α → Carrier}
    (entPInt : HasRealIntegral μ (fun z => logIntegral (p z).toReal) entP)
    (negLogQInt : HasRealIntegral μ (fun z => neg (logIntegral (q z).toReal)) negLogQ)
    (rInt : HasRealIntegral weighted (fun draw => neg (logIntegral draw.2.toReal)) negLogR)
    (fiberInt : ∀ z, q z ≠ NNReal.zero →
      HasRealIntegral (estQ z) (fun w => neg (logIntegral w.toReal)) (fiberBound z))
    (outerInt : HasRealIntegral μ fiberBound negLogEst) :
    ENNReal.le (kl μ ν) (ENNReal.ofReal (add negLogR negLogEst)) := by
  have qPosMu : μ.AE (fun z => q z ≠ NNReal.zero) := by
    have vanishingQ : space.Measurable (fun z => q z = NNReal.zero) := by
      have h := (finite_weight_measurable qMeas).eq_set (ENNRealMeasurable.constant space ENNReal.zero)
      have eqSet : (fun z => q z = NNReal.zero) = fun z => ENNReal.finite (q z) = ENNReal.zero :=
        Set.ext fun z => ⟨fun eq => by rw [eq]; rfl, fun eq => ENNReal.finite_injective eq⟩
      rw [eqSet]
      exact h
    have qNull : ν (fun z => q z = NNReal.zero) = ENNReal.zero := by
      rw [hq.eq_withDensity]
      apply (Measure.withDensity_apply_eq_zero_iff (finite_weight_measurable qMeas) vanishingQ).mpr
      exact base.null_empty.mono fun _ m => m.2 (congrArg ENNReal.finite m.1)
    exact Measure.NullSet.mono (hAC vanishingQ qNull) fun _ h => Classical.byContradiction h
  have klDiffInt : HasRealIntegral μ
      (fun z => sub (logRatioReal (ENNReal.finite (p z))) (logRatioReal (ENNReal.finite (q z))))
      (add entP negLogQ) := by
    refine (entPInt.add negLogQInt).congr fun z => ?_
    show add (logIntegral (p z).toReal) (neg (logIntegral (q z).toReal)) =
      sub (logIntegral (p z).toReal) (logIntegral (q z).toReal)
    exact (sub_eq_add_neg _ _).symm
  have ⟨klEq, _⟩ := kl_eq_ofReal_common_base strict.probability hνProb
    (finite_weight_measurable pMeas) (finite_weight_measurable qMeas) hp hq hAC klDiffInt
  have rBound := EReal.strictReciprocal_negLog_ge strict pMeas hp baseSigma rPosAE entPInt rInt
  have diffNonnegAE : μ.AE (fun z => le zero (sub (fiberBound z) (neg (logIntegral (q z).toReal)))) := by
    refine qPosMu.mono fun z hqz => ?_
    have jensen := EReal.unbiasedEstimate_negLog_ge unbiased z hqz (estPosAE z hqz) (fiberInt z hqz)
    real_grind
  have diffInt : HasRealIntegral μ
      (fun z => sub (fiberBound z) (neg (logIntegral (q z).toReal)))
      (sub negLogEst negLogQ) :=
    outerInt.sub negLogQInt
  have diffNonneg : le zero (sub negLogEst negLogQ) := by
    let clamped : α → Carrier := fun z =>
      (NNReal.ofReal (sub (fiberBound z) (neg (logIntegral (q z).toReal)))).toReal
    have clampedMeas : MeasurableMap space borel clamped :=
      MeasurableMap.comp toReal_measurable
        (ofReal_measurable.comp (measurable_sub outerInt.measurable negLogQInt.measurable)).measurableMap
    have clampedAE : μ.AEEq
        (fun z => sub (fiberBound z) (neg (logIntegral (q z).toReal))) clamped :=
      diffNonnegAE.mono fun z hz => (NNReal.toReal_ofReal hz).symm
    exact HasRealIntegral.value_nonnegative (fun z => (NNReal.ofReal _).property)
      (diffInt.congr_ae clampedMeas clampedAE)
  rw [klEq]
  exact ENNReal.ofReal_monotone (by real_grind)

end

end Probability.Measure.Divergence
