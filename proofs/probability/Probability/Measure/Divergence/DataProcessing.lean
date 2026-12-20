module

public import Probability.Measure.Divergence.KL
public import Probability.Measure.Equivalence
public import Probability.Measure.Integral.Lebesgue.Convergence
public import Probability.Measure.Kernel.Product
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Measure.Kernel.RadonNikodym.Basic
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Measure.Divergence

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Analysis.Logarithm
open Probability.Analysis.Gamma.Envelope

universe u v

public section

private theorem semiproduct_isProbability {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ : Measure source} (hμ : Measure.IsProbability μ)
    {K : Kernel source target} (hK : ∀ x, Measure.IsProbability (K x)) :
    Measure.IsProbability (μ.semiproduct K (Kernel.IsSFinite.ofMarkov hK)) := by
  constructor
  rw [Measure.semiproduct_apply _ _ _ (Space.product source target).univ]
  have constOne : (fun x => K x (Set.preimage (fun y => (x, y)) Set.univ)) = fun _ => ENNReal.one :=
    funext fun x => (hK x).univ_eq_one
  rw [constOne, lintegral_const, hμ.univ_eq_one, ENNReal.mul_one]

private theorem bind_eq_map_snd_semiproduct {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    (μ : Measure source) (K : Kernel source target) (hK : Kernel.IsSFinite K) :
    μ.bind K = (μ.semiproduct K hK).map Prod.snd (Space.second_measurable source target) := by
  apply Measure.ext
  intro set setMeas
  rw [Measure.bind_apply μ K setMeas,
    Measure.map_apply _ _ _ setMeas,
    Measure.semiproduct_apply _ _ _ (Space.second_measurable source target setMeas)]
  rfl

private theorem not_ac_semiproduct_of_not_ac_left {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source} {K₁ K₂ : Kernel source target}
    (hK₁ : ∀ x, Measure.IsProbability (K₁ x))
    (hK₂ : ∀ x, Measure.IsProbability (K₂ x))
    (notAC : ¬ Measure.AbsolutelyContinuous μ₁ μ₂) :
    ¬ Measure.AbsolutelyContinuous
        (μ₁.semiproduct K₁ (Kernel.IsSFinite.ofMarkov hK₁))
        (μ₂.semiproduct K₂ (Kernel.IsSFinite.ofMarkov hK₂)) := by
  intro jointAC
  apply notAC
  intro A AMeas μ₂Zero
  let cyl : Set (α × β) := Set.preimage Prod.fst A
  have cylMeas : (Space.product source target).Measurable cyl :=
    Space.first_measurable source target AMeas
  have evalSemi : ∀ (μ : Measure source) (K : Kernel source target)
      (hK : ∀ x, Measure.IsProbability (K x)),
      (μ.semiproduct K (Kernel.IsSFinite.ofMarkov hK)) cyl = μ A := by
    intro μ K hK
    rw [Measure.semiproduct_apply _ _ _ cylMeas]
    have sliceEq : (fun x => K x (Set.preimage (fun y => (x, y)) cyl)) =
        ennrealIndicator A (fun _ => ENNReal.one) := by
      funext x
      classical
      by_cases hx : A x
      · rw [ennrealIndicator_of_mem hx]
        have preUniv : Set.preimage (fun y : β => (x, y)) cyl = Set.univ :=
          Set.ext fun _ => ⟨fun _ => True.intro, fun _ => hx⟩
        rw [preUniv, (hK x).univ_eq_one]
      · rw [ennrealIndicator_of_not_mem hx]
        have preEmpty : Set.preimage (fun y : β => (x, y)) cyl = Set.empty :=
          Set.ext fun _ => ⟨fun h => hx h, False.elim⟩
        rw [preEmpty, Measure.empty_apply]
    rw [sliceEq, lintegral_indicator μ A AMeas, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.one_mul]
  have jointZero : (μ₂.semiproduct K₂ (Kernel.IsSFinite.ofMarkov hK₂)) cyl = ENNReal.zero := by
    rw [evalSemi μ₂ K₂ hK₂, μ₂Zero]
  have res := jointAC cylMeas jointZero
  rwa [evalSemi μ₁ K₁ hK₁] at res

private theorem kl_kernel_measurable {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {K₁ K₂ : Kernel source target}
    (hK₁ : ∀ x, Measure.IsProbability (K₁ x))
    (hK₂ : ∀ x, Measure.IsProbability (K₂ x))
    (d : Kernel.RadonNikodymDerivative K₁ K₂) :
    ENNRealMeasurable source (fun x => kl (K₁ x) (K₂ x)) := by
  have eqFn : (fun x => kl (K₁ x) (K₂ x)) =
      fun x => lintegral (K₂ x) (fun y => klIntegrand (d.density x y)) := by
    funext x
    exact kl_eq_lintegral_of_isDensity (hK₁ x).to_finite (hK₂ x).to_finite
      (d.fiber x).density_measurable (d.reconstruct x)
  rw [eqFn]
  exact Kernel.lintegral_measurable_joint K₂ (Kernel.IsSFinite.ofMarkov hK₂)
    (function := fun x y => klIntegrand (d.density x y))
    (klIntegrand_comp_measurable d.density_measurable)

/-- Decomposes the KL mismatch of a two-stage generative model into the mismatch
at the first stage plus the expected conditional mismatch at the second stage
(the *chain rule* for KL divergence).

For probability measures `μ₁, μ₂` and Markov kernels `K₁, K₂` with a jointly
measurable `Kernel.RadonNikodymDerivative K₁ K₂`, proves
`KL(μ₁ ⋉ K₁ ‖ μ₂ ⋉ K₂) = KL(μ₁ ‖ μ₂) + ∫ KL(K₁ x ‖ K₂ x) dμ₁(x)`. -/
@[trust_claim] theorem kl_semiproduct_chain_rule {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    {K₁ K₂ : Kernel source target}
    (hK₁ : ∀ x, Measure.IsProbability (K₁ x))
    (hK₂ : ∀ x, Measure.IsProbability (K₂ x))
    (d : Kernel.RadonNikodymDerivative K₁ K₂) :
    kl (μ₁.semiproduct K₁ (Kernel.IsSFinite.ofMarkov hK₁))
       (μ₂.semiproduct K₂ (Kernel.IsSFinite.ofMarkov hK₂)) =
      ENNReal.add (kl μ₁ μ₂) (lintegral μ₁ (fun x => kl (K₁ x) (K₂ x))) := by
  classical
  by_cases hAC : Measure.AbsolutelyContinuous μ₁ μ₂
  · let rn := Measure.RadonNikodymDerivative.ofFinite hμ₁.to_finite hμ₂.to_finite hAC
    let jointDensity : α × β → ENNReal := fun p => ENNReal.mul (rn.density p.1) (d.density p.1 p.2)
    have jointDensityMeas : ENNRealMeasurable (Space.product source target) jointDensity :=
      (rn.density_measurable.comp (Space.first_measurable source target)).mul d.density_measurable
    have jointRecon : Measure.IsDensity
        (μ₁.semiproduct K₁ (Kernel.IsSFinite.ofMarkov hK₁))
        (μ₂.semiproduct K₂ (Kernel.IsSFinite.ofMarkov hK₂))
        jointDensity := by
      rw [Measure.IsDensity]
      have k1Eq : K₁ = K₂.withDensity (Kernel.IsSFinite.ofMarkov hK₂) d.density d.density_measurable :=
        d.reconstruct_eq (Kernel.IsSFinite.ofMarkov hK₂)
      have semiEq : μ₁.semiproduct K₁ (Kernel.IsSFinite.ofMarkov hK₁) =
          (μ₂.withDensity rn.density).semiproduct
            (K₂.withDensity (Kernel.IsSFinite.ofMarkov hK₂) d.density d.density_measurable)
            (Kernel.IsSFinite.withDensity (Kernel.IsSFinite.ofMarkov hK₂) d.density d.density_measurable) := by
        apply Measure.ext
        intro E hE
        rw [Measure.semiproduct_apply _ _ _ hE, Measure.semiproduct_apply _ _ _ hE,
          ← rn.reconstruct_eq]
        apply lintegral_congr
        intro x
        rw [← k1Eq]
      rw [semiEq]
      exact Measure.semiproduct_withDensity μ₂ K₂ (Kernel.IsSFinite.ofMarkov hK₂)
        rn.density_measurable d.density_measurable
    have p1 := semiproduct_isProbability hμ₁ hK₁
    have p2 := semiproduct_isProbability hμ₂ hK₂
    rw [kl_eq_lintegral_of_isDensity p1.to_finite p2.to_finite jointDensityMeas jointRecon,
      lintegral_semiproduct μ₂ K₂ (Kernel.IsSFinite.ofMarkov hK₂)
        (klIntegrand_comp_measurable jointDensityMeas)]
    have rFinite : μ₂.AE (fun x => rn.density x ≠ ENNReal.top) :=
      Measure.finite_ae_of_density rn.density_measurable rn.reconstruct hμ₁.to_finite.univ_finite
    have innerAE : μ₂.AEEq
        (fun x => lintegral (K₂ x) (fun y => klIntegrand (jointDensity (x, y))))
        (fun x => ENNReal.add (klIntegrand (rn.density x))
          (ENNReal.mul (rn.density x) (kl (K₁ x) (K₂ x)))) := by
      refine rFinite.mono fun x hxFin => ?_
      have dSliceMeas : ENNRealMeasurable target (d.density x) := (d.fiber x).density_measurable
      have dIntOne : lintegral (K₂ x) (d.density x) = ENNReal.one := by
        have h := (d.reconstruct x).apply target.univ
        rw [(K₂ x).restrict_univ, (hK₁ x).univ_eq_one] at h
        exact h.symm
      have klFiber : kl (K₁ x) (K₂ x) = lintegral (K₂ x) (fun y => klIntegrand (d.density x y)) :=
        kl_eq_lintegral_of_isDensity (hK₁ x).to_finite (hK₂ x).to_finite dSliceMeas (d.reconstruct x)
      show lintegral (K₂ x) (fun y => klIntegrand (ENNReal.mul (rn.density x) (d.density x y))) =
        ENNReal.add (klIntegrand (rn.density x)) (ENNReal.mul (rn.density x) (kl (K₁ x) (K₂ x)))
      cases hrx : rn.density x with
      | top => exact False.elim (hxFin hrx)
      | finite r =>
          by_cases hr0 : r = NNReal.zero
          · subst hr0
            show lintegral (K₂ x) (fun y => klIntegrand (ENNReal.mul ENNReal.zero (d.density x y))) =
              ENNReal.add (klIntegrand ENNReal.zero) (ENNReal.mul ENNReal.zero (kl (K₁ x) (K₂ x)))
            have lhsFn : (fun y => klIntegrand (ENNReal.mul ENNReal.zero (d.density x y))) =
                fun _ => ENNReal.one :=
              funext fun y => by rw [ENNReal.zero_mul, klIntegrand_zero]
            rw [lhsFn, lintegral_const, (hK₂ x).univ_eq_one, ENNReal.mul_one,
              klIntegrand_zero, ENNReal.zero_mul, ENNReal.add_zero]
          · rcases le_total one r.toReal with geOne | leOne
            · let c : ENNReal := ENNReal.ofReal (mul r.toReal (logIntegral r.toReal))
              have pointwise : ∀ y,
                  ENNReal.add (klIntegrand (ENNReal.mul (ENNReal.finite r) (d.density x y))) c =
                    ENNReal.add (klIntegrand (ENNReal.finite r))
                      (ENNReal.add (ENNReal.mul (ENNReal.finite r) (klIntegrand (d.density x y)))
                        (ENNReal.mul (d.density x y) c)) :=
                fun y => klIntegrand_mul_ge_one geOne (d.density x y)
              have integrated := lintegral_congr (K₂ x) pointwise
              have mulMeas : ENNRealMeasurable target
                  (fun y => ENNReal.mul (ENNReal.finite r) (d.density x y)) :=
                (ENNRealMeasurable.constant target (ENNReal.finite r)).mul dSliceMeas
              rw [lintegral_add (K₂ x) (klIntegrand_comp_measurable mulMeas)
                  (ENNRealMeasurable.constant target c),
                lintegral_const, (hK₂ x).univ_eq_one, ENNReal.mul_one,
                lintegral_add (K₂ x) (ENNRealMeasurable.constant target _)
                  (((ENNRealMeasurable.constant target _).mul (klIntegrand_comp_measurable dSliceMeas)).add
                    (dSliceMeas.mul (ENNRealMeasurable.constant target c))),
                lintegral_const, (hK₂ x).univ_eq_one, ENNReal.mul_one,
                lintegral_add (K₂ x)
                  ((ENNRealMeasurable.constant target _).mul (klIntegrand_comp_measurable dSliceMeas))
                  (dSliceMeas.mul (ENNRealMeasurable.constant target c)),
                lintegral_smul (K₂ x) (ENNReal.finite r) (klIntegrand_comp_measurable dSliceMeas),
                ← klFiber] at integrated
              have dMulC : lintegral (K₂ x) (fun y => ENNReal.mul (d.density x y) c) = c := by
                have comm : (fun y => ENNReal.mul (d.density x y) c) =
                    fun y => ENNReal.mul c (d.density x y) := funext fun _ => ENNReal.mul_comm _ _
                rw [comm, lintegral_smul (K₂ x) c dSliceMeas, dIntOne, ENNReal.mul_one]
              rw [dMulC, ← ENNReal.add_assoc] at integrated
              exact ENNReal.add_right_cancel_of_finite (factor := c) (ENNReal.ofReal_finite _) integrated
            · let c : ENNReal := ENNReal.ofReal (mul r.toReal (neg (logIntegral r.toReal)))
              have pointwise : ∀ y,
                  ENNReal.add (klIntegrand (ENNReal.mul (ENNReal.finite r) (d.density x y)))
                    (ENNReal.mul (d.density x y) c) =
                    ENNReal.add (klIntegrand (ENNReal.finite r))
                      (ENNReal.add (ENNReal.mul (ENNReal.finite r) (klIntegrand (d.density x y))) c) :=
                fun y => klIntegrand_mul_lt_one hr0 leOne (d.density x y)
              have integrated := lintegral_congr (K₂ x) pointwise
              have mulMeas : ENNRealMeasurable target
                  (fun y => ENNReal.mul (ENNReal.finite r) (d.density x y)) :=
                (ENNRealMeasurable.constant target (ENNReal.finite r)).mul dSliceMeas
              rw [lintegral_add (K₂ x) (klIntegrand_comp_measurable mulMeas)
                  (dSliceMeas.mul (ENNRealMeasurable.constant target c)),
                lintegral_add (K₂ x) (ENNRealMeasurable.constant target _)
                  (((ENNRealMeasurable.constant target _).mul (klIntegrand_comp_measurable dSliceMeas)).add
                    (ENNRealMeasurable.constant target c)),
                lintegral_const, (hK₂ x).univ_eq_one, ENNReal.mul_one,
                lintegral_add (K₂ x)
                  ((ENNRealMeasurable.constant target _).mul (klIntegrand_comp_measurable dSliceMeas))
                  (ENNRealMeasurable.constant target c),
                lintegral_const, (hK₂ x).univ_eq_one, ENNReal.mul_one,
                lintegral_smul (K₂ x) (ENNReal.finite r) (klIntegrand_comp_measurable dSliceMeas),
                ← klFiber] at integrated
              have dMulC : lintegral (K₂ x) (fun y => ENNReal.mul (d.density x y) c) = c := by
                have comm : (fun y => ENNReal.mul (d.density x y) c) =
                    fun y => ENNReal.mul c (d.density x y) := funext fun _ => ENNReal.mul_comm _ _
                rw [comm, lintegral_smul (K₂ x) c dSliceMeas, dIntOne, ENNReal.mul_one]
              rw [dMulC, ← ENNReal.add_assoc] at integrated
              exact ENNReal.add_right_cancel_of_finite (factor := c) (ENNReal.ofReal_finite _) integrated
    have klKMeas : ENNRealMeasurable source (fun x => kl (K₁ x) (K₂ x)) :=
      kl_kernel_measurable hK₁ hK₂ d
    rw [lintegral_congr_ae innerAE,
      lintegral_add μ₂ (klIntegrand_comp_measurable rn.density_measurable)
        (rn.density_measurable.mul klKMeas),
      ← kl_eq_lintegral_of_isDensity hμ₁.to_finite hμ₂.to_finite rn.density_measurable rn.reconstruct,
      ← lintegral_withDensity μ₂ rn.density_measurable klKMeas,
      ← rn.reconstruct_eq]
  · rw [kl_of_not_ac hAC, ENNReal.top_add,
      kl_of_not_ac (not_ac_semiproduct_of_not_ac_left hK₁ hK₂ hAC)]

/-- Appending an identical simulation or observation channel to two models does
not change the KL divergence between their full joint traces (exact
*shared-continuation cancellation*).

For probability measures `μ₁, μ₂` and any shared Markov kernel `K`,
`KL(μ₁ ⋉ K ‖ μ₂ ⋉ K) = KL(μ₁ ‖ μ₂)`. -/
@[trust_claim] theorem kl_semiproduct_same_right {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    {K : Kernel source target} (hK : ∀ x, Measure.IsProbability (K x)) :
    kl (μ₁.semiproduct K (Kernel.IsSFinite.ofMarkov hK))
       (μ₂.semiproduct K (Kernel.IsSFinite.ofMarkov hK)) = kl μ₁ μ₂ := by
  rw [kl_semiproduct_chain_rule hμ₁ hμ₂ hK hK (Kernel.RadonNikodymDerivative.identity K)]
  have zeroFn : (fun x => kl (K x) (K x)) = fun _ => ENNReal.zero :=
    funext fun x => kl_self (hK x).to_finite
  rw [zeroFn, lintegral_zero, ENNReal.add_zero]

/-- Conditional KL decomposition when both semiproducts share the same first
marginal: `KL(μ ⋉ K₁ ‖ μ ⋉ K₂) = ∫ KL(K₁ x ‖ K₂ x) dμ(x)`. -/
@[trust_claim] theorem kl_semiproduct_same_left {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ : Measure source} (hμ : Measure.IsProbability μ)
    {K₁ K₂ : Kernel source target}
    (hK₁ : ∀ x, Measure.IsProbability (K₁ x))
    (hK₂ : ∀ x, Measure.IsProbability (K₂ x))
    (d : Kernel.RadonNikodymDerivative K₁ K₂) :
    kl (μ.semiproduct K₁ (Kernel.IsSFinite.ofMarkov hK₁))
       (μ.semiproduct K₂ (Kernel.IsSFinite.ofMarkov hK₂)) =
      lintegral μ (fun x => kl (K₁ x) (K₂ x)) := by
  rw [kl_semiproduct_chain_rule hμ hμ hK₁ hK₂ d, kl_self hμ.to_finite, ENNReal.zero_add]

/-- Additivity of KL divergence on independent product probability measures:
`KL(μ₁ ⊗ ν₁ ‖ μ₂ ⊗ ν₂) = KL(μ₁ ‖ μ₂) + KL(ν₁ ‖ ν₂)`. -/
@[trust_claim] theorem kl_prod {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source} {ν₁ ν₂ : Measure target}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    (hν₁ : Measure.IsProbability ν₁) (hν₂ : Measure.IsProbability ν₂) :
    kl (Measure.prod μ₁ ν₁ (Measure.SFinite.ofFinite hν₁.to_finite))
       (Measure.prod μ₂ ν₂ (Measure.SFinite.ofFinite hν₂.to_finite)) =
      ENNReal.add (kl μ₁ μ₂) (kl ν₁ ν₂) := by
  classical
  have prodEq : ∀ (μ : Measure source) (ν : Measure target) (hν : Measure.IsProbability ν),
      Measure.prod μ ν (Measure.SFinite.ofFinite hν.to_finite) =
        μ.semiproduct (Kernel.const source ν) (Kernel.IsSFinite.ofMarkov fun _ => hν) := by
    intro μ ν hν
    apply Measure.ext
    intro E hE
    rw [Measure.prod_apply μ ν (Measure.SFinite.ofFinite hν.to_finite) hE,
      Measure.semiproduct_apply _ _ _ hE]
    rfl
  rw [prodEq μ₁ ν₁ hν₁, prodEq μ₂ ν₂ hν₂]
  by_cases hACν : Measure.AbsolutelyContinuous ν₁ ν₂
  · let rnν := Measure.RadonNikodymDerivative.ofFinite hν₁.to_finite hν₂.to_finite hACν
    rw [kl_semiproduct_chain_rule hμ₁ hμ₂ (fun _ => hν₁) (fun _ => hν₂)
        (Kernel.RadonNikodymDerivative.const rnν source)]
    show ENNReal.add (kl μ₁ μ₂) (lintegral μ₁ (fun _ => kl ν₁ ν₂)) = _
    rw [lintegral_const, hμ₁.univ_eq_one, ENNReal.mul_one]
  · rw [kl_of_not_ac hACν, ENNReal.add_top]
    apply kl_of_not_ac
    intro jointAC
    apply hACν
    intro B BMeas ν₂Zero
    let cyl : Set (α × β) := Set.preimage Prod.snd B
    have cylMeas : (Space.product source target).Measurable cyl :=
      Space.second_measurable source target BMeas
    have evalConst : ∀ (μ : Measure source) (hμ : Measure.IsProbability μ)
        (ν : Measure target) (hν : Measure.IsProbability ν),
        (μ.semiproduct (Kernel.const source ν) (Kernel.IsSFinite.ofMarkov fun _ => hν)) cyl = ν B := by
      intro μ hμ ν hν
      rw [Measure.semiproduct_apply _ _ _ cylMeas]
      have sliceEq : (fun x => Kernel.const source ν x (Set.preimage (fun y => (x, y)) cyl)) =
          fun _ => ν B := funext fun _ => rfl
      rw [sliceEq, lintegral_const, hμ.univ_eq_one, ENNReal.mul_one]
    have jointZero : (μ₂.semiproduct (Kernel.const source ν₂) (Kernel.IsSFinite.ofMarkov fun _ => hν₂)) cyl =
        ENNReal.zero := by
      rw [evalConst μ₂ hμ₂ ν₂ hν₂, ν₂Zero]
    have res := jointAC cylMeas jointZero
    rwa [evalConst μ₁ hμ₁ ν₁ hν₁] at res

private theorem inv_nat_succ_pos (n : Nat) :
    lt zero (inverse (selection.ofRat ((n + 1 : Nat) : Rat))) := by
  have nPos : lt zero (selection.ofRat ((n + 1 : Nat) : Rat)) := by
    have hRat : (0 : Rat) < ((n + 1 : Nat) : Rat) := by
      have h0 : (0 : Rat) = ((0 : Nat) : Rat) := by decide
      rw [h0]
      exact Rat.natCast_lt_natCast.mpr (Nat.succ_pos n)
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 ((n + 1 : Nat) : Rat)).mpr hRat
  exact inverse_of_positive_positive nPos

private theorem inv_nat_succ_le_one (n : Nat) :
    le (inverse (selection.ofRat ((n + 1 : Nat) : Rat))) one := by
  have oneLe : le one (selection.ofRat ((n + 1 : Nat) : Rat)) := by
    have hRat : (1 : Rat) ≤ ((n + 1 : Nat) : Rat) := by
      have h1 : (1 : Rat) = ((1 : Nat) : Rat) := by decide
      rw [h1]
      exact Rat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le n))
    rw [← ofRat_one]
    exact (ofRat_le_iff 1 ((n + 1 : Nat) : Rat)).mpr hRat
  have h := inverse_le_inverse_of_positive one_positive oneLe
  rwa [inverse_one] at h

private theorem nat_succ_le_succ (n : Nat) :
    le (selection.ofRat ((n + 1 : Nat) : Rat)) (selection.ofRat ((n + 2 : Nat) : Rat)) := by
  apply (ofRat_le_iff ((n + 1 : Nat) : Rat) ((n + 2 : Nat) : Rat)).mpr
  exact Rat.natCast_le_natCast.mpr (Nat.le_succ (n + 1))

private theorem exists_nat_succ_ge (x : Carrier) :
    ∃ n : Nat, le x (selection.ofRat ((n + 1 : Nat) : Rat)) := by
  rcases exists_nat_strict_upper x with ⟨k, hk⟩
  refine ⟨k, le_trans hk.1 ?_⟩
  apply (ofRat_le_iff (k : Rat) ((k + 1 : Nat) : Rat)).mpr
  exact Rat.natCast_le_natCast.mpr (Nat.le_succ k)

private theorem exists_inv_nat_succ_le {x : Carrier} (xPos : lt zero x) :
    ∃ n : Nat, le (inverse (selection.ofRat ((n + 1 : Nat) : Rat))) x := by
  rcases exists_nat_succ_ge (inverse x) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h := inverse_le_inverse_of_positive (inverse_of_positive_positive xPos) hn
  rwa [inverse_inverse] at h

/-- Summarizing or transforming data can never make two distributions easier to
tell apart (the *data-processing inequality* for deterministic maps): applying
any function `f` to draws from `μ₁` and `μ₂` can only keep or reduce their KL
divergence.

For probability measures `μ₁, μ₂` and any `MeasurableMap source target f`,
`KL(f_* μ₁ ‖ f_* μ₂) ≤ KL(μ₁ ‖ μ₂)`. -/
@[trust_claim] theorem kl_map_le {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    {f : α → β} (hf : MeasurableMap source target f) :
    ENNReal.le (kl (μ₁.map f hf) (μ₂.map f hf)) (kl μ₁ μ₂) := by
  classical
  by_cases hAC : Measure.AbsolutelyContinuous μ₁ μ₂
  · have hACMap : Measure.AbsolutelyContinuous (μ₁.map f hf) (μ₂.map f hf) :=
      hAC.map f hf
    have hμ₁Map : Measure.IsProbability (μ₁.map f hf) := hμ₁.map f hf
    have hμ₂Map : Measure.IsProbability (μ₂.map f hf) := hμ₂.map f hf
    let rn := Measure.RadonNikodymDerivative.ofFinite hμ₁.to_finite hμ₂.to_finite hAC
    let r := rn.density
    have rMeas : ENNRealMeasurable source r := rn.density_measurable
    let rnMap := Measure.RadonNikodymDerivative.ofFinite hμ₁Map.to_finite hμ₂Map.to_finite hACMap
    let s := rnMap.density
    have sMeas : ENNRealMeasurable target s := rnMap.density_measurable
    rw [kl_eq_lintegral_of_isDensity hμ₁Map.to_finite hμ₂Map.to_finite sMeas rnMap.reconstruct,
      kl_eq_lintegral_of_isDensity hμ₁.to_finite hμ₂.to_finite rMeas rn.reconstruct]
    let E0 : Set β := fun y => s y = ENNReal.zero
    let Em : Set β := fun y => ENNReal.lt ENNReal.zero (s y) ∧ ENNReal.lt (s y) ENNReal.one
    let Ep : Set β := fun y => ENNReal.le ENNReal.one (s y) ∧ s y ≠ ENNReal.top
    have E0Meas : target.Measurable E0 :=
      sMeas.eq_set (ENNRealMeasurable.constant target ENNReal.zero)
    have EmMeas : target.Measurable Em :=
      target.inter (sMeas.ioi ENNReal.zero) (sMeas.iio ENNReal.one)
    have EpMeas : target.Measurable Ep :=
      target.inter (sMeas.ici ENNReal.one)
        (target.complement (sMeas.eq_set (ENNRealMeasurable.constant target ENNReal.top)))
    have sFinite : (μ₂.map f hf).AE (fun y => s y ≠ ENNReal.top) :=
      Measure.finite_ae_of_density sMeas rnMap.reconstruct hμ₁Map.to_finite.univ_finite
    have boundE0 : ENNReal.le
        (lintegral (μ₂.map f hf) (ennrealIndicator E0 (fun y => klIntegrand (s y))))
        (lintegral μ₂ (ennrealIndicator (Set.preimage f E0) (fun x => klIntegrand (r x)))) := by
      have zeroMap1 : (μ₁.map f hf) E0 = ENNReal.zero := by
        rw [rnMap.reconstruct_eq]
        apply (Measure.withDensity_apply_eq_zero_iff sMeas E0Meas).mpr
        exact (μ₂.map f hf).null_empty.mono fun _ m => m.2 m.1
      have zero1 : μ₁ (Set.preimage f E0) = ENNReal.zero := by
        rw [← Measure.map_apply μ₁ f hf E0Meas]
        exact zeroMap1
      rw [rn.reconstruct_eq] at zero1
      have rZeroOn : μ₂ (Set.inter (Set.preimage f E0) (fun x => r x ≠ ENNReal.zero)) = ENNReal.zero :=
        (Measure.withDensity_apply_eq_zero_iff rMeas (hf E0Meas)).mp zero1
      have rZeroAE : μ₂.AEEq
          (ennrealIndicator (Set.preimage f E0) (fun x => klIntegrand (r x)))
          (ennrealIndicator (Set.preimage f E0) (fun _ => ENNReal.one)) := by
        refine Measure.NullSet.mono rZeroOn fun x neq => ?_
        by_cases hx : Set.preimage f E0 x
        · refine ⟨hx, fun hr0 => neq ?_⟩
          dsimp only
          rw [ennrealIndicator_of_mem hx, ennrealIndicator_of_mem hx, hr0, klIntegrand_zero]
        · exact False.elim (neq (by
            dsimp only
            rw [ennrealIndicator_of_not_mem hx, ennrealIndicator_of_not_mem hx]))
      have lhsEq : ennrealIndicator E0 (fun y => klIntegrand (s y)) =
          ennrealIndicator E0 (fun _ => ENNReal.one) := by
        funext y
        by_cases hy : E0 y
        · rw [ennrealIndicator_of_mem hy, ennrealIndicator_of_mem hy, hy, klIntegrand_zero]
        · rw [ennrealIndicator_of_not_mem hy, ennrealIndicator_of_not_mem hy]
      rw [lhsEq, lintegral_indicator _ E0 E0Meas, lintegral_const, Measure.restrict_apply_univ,
        ENNReal.one_mul, Measure.map_apply μ₂ f hf E0Meas, lintegral_congr_ae rZeroAE,
        lintegral_indicator μ₂ (Set.preimage f E0) (hf E0Meas), lintegral_const,
        Measure.restrict_apply_univ, ENNReal.one_mul]
      exact ENNReal.le_refl _
    let EpN : Nat → Set β := fun n y =>
      ENNReal.le ENNReal.one (s y) ∧ ENNReal.le (s y) (ENNReal.ofReal (selection.ofRat ((n + 1 : Nat) : Rat)))
    have EpNMeas : ∀ n, target.Measurable (EpN n) := fun n =>
      target.inter (sMeas.ici ENNReal.one) (sMeas.iic _)
    have boundEpN : ∀ n, ENNReal.le
        (lintegral (μ₂.map f hf) (ennrealIndicator (EpN n) (fun y => klIntegrand (s y))))
        (lintegral μ₂ (ennrealIndicator (Set.preimage f (EpN n)) (fun x => klIntegrand (r x)))) := by
      intro n
      let F := EpN n
      have FMeas : target.Measurable F := EpNMeas n
      let preF := Set.preimage f F
      have preFMeas : source.Measurable preF := hf FMeas
      have logSMeas : ENNRealMeasurable target
          (ennrealIndicator F (fun y => ENNReal.ofReal (logIntegral (s y).toReal))) :=
        ENNRealMeasurable.indicator FMeas
          (ofReal_measurable.comp (MeasurableMap.comp log_measurable
            (MeasurableMap.comp toReal_measurable sMeas.measurableMap)))
      have pointwise : ∀ x, ENNReal.le
          (ENNReal.add
            (ennrealIndicator preF (fun x => ENNReal.mul (r x) (ENNReal.ofReal (logIntegral (s (f x)).toReal))) x)
            (ennrealIndicator preF (fun _ => ENNReal.one) x))
          (ENNReal.add
            (ennrealIndicator preF (fun x => klIntegrand (r x)) x)
            (ennrealIndicator preF (fun x => s (f x)) x)) := by
        intro x
        by_cases hx : preF x
        · rw [ennrealIndicator_of_mem hx, ennrealIndicator_of_mem hx,
            ennrealIndicator_of_mem hx, ennrealIndicator_of_mem hx]
          have hGe1 : ENNReal.le ENNReal.one (s (f x)) := hx.1
          have hLeN : ENNReal.le (s (f x)) (ENNReal.ofReal (selection.ofRat ((n + 1 : Nat) : Rat))) := hx.2
          have sFin : ENNReal.Finite (s (f x)) := ENNReal.finite_of_le hLeN (ENNReal.ofReal_finite _)
          have toRealGe1 : le one (s (f x)).toReal :=
            (ENNReal.toReal_le_toReal_iff (show ENNReal.Finite ENNReal.one from True.intro) sFin).mpr hGe1
          have eqOfReal : ENNReal.ofReal (s (f x)).toReal = s (f x) := ENNReal.ofReal_toReal sFin
          have tang := klIntegrand_tangent_ge_one (r x) toRealGe1
          rwa [eqOfReal] at tang
        · rw [ennrealIndicator_of_not_mem hx, ennrealIndicator_of_not_mem hx,
            ennrealIndicator_of_not_mem hx, ennrealIndicator_of_not_mem hx]
          exact ENNReal.le_refl _
      have lhsMeas1 : ENNRealMeasurable source
          (ennrealIndicator preF (fun x => ENNReal.mul (r x) (ENNReal.ofReal (logIntegral (s (f x)).toReal)))) :=
        ENNRealMeasurable.indicator preFMeas
          (rMeas.mul ((ofReal_measurable.comp (MeasurableMap.comp log_measurable
            (MeasurableMap.comp toReal_measurable sMeas.measurableMap))).comp hf))
      have lhsMeas2 : ENNRealMeasurable source (ennrealIndicator preF (fun _ => ENNReal.one)) :=
        ENNRealMeasurable.indicator preFMeas (ENNRealMeasurable.constant source ENNReal.one)
      have rhsMeas1 : ENNRealMeasurable source (ennrealIndicator preF (fun x => klIntegrand (r x))) :=
        ENNRealMeasurable.indicator preFMeas (klIntegrand_comp_measurable rMeas)
      have rhsMeas2 : ENNRealMeasurable source (ennrealIndicator preF (fun x => s (f x))) :=
        ENNRealMeasurable.indicator preFMeas (sMeas.comp hf)
      have integrated := lintegral_mono μ₂ pointwise
      rw [lintegral_add μ₂ lhsMeas1 lhsMeas2, lintegral_add μ₂ rhsMeas1 rhsMeas2] at integrated
      have term1 : lintegral μ₂ (ennrealIndicator preF
            (fun x => ENNReal.mul (r x) (ENNReal.ofReal (logIntegral (s (f x)).toReal)))) =
          lintegral (μ₂.map f hf) (ennrealIndicator F
            (fun y => ENNReal.mul (s y) (ENNReal.ofReal (logIntegral (s y).toReal)))) := by
        have eq1 : ennrealIndicator preF
            (fun x => ENNReal.mul (r x) (ENNReal.ofReal (logIntegral (s (f x)).toReal))) =
            fun x => ENNReal.mul (r x)
              (ennrealIndicator F (fun y => ENNReal.ofReal (logIntegral (s y).toReal)) (f x)) := by
          funext x
          by_cases hx : preF x
          · rw [ennrealIndicator_of_mem hx, ennrealIndicator_of_mem (region := F) hx]
          · rw [ennrealIndicator_of_not_mem hx, ennrealIndicator_of_not_mem (region := F) hx,
              ENNReal.mul_zero]
        rw [eq1, ← lintegral_withDensity μ₂ rMeas (logSMeas.comp hf), ← rn.reconstruct_eq,
          ← lintegral_map μ₁ f hf logSMeas, rnMap.reconstruct_eq,
          lintegral_withDensity (μ₂.map f hf) sMeas logSMeas]
        apply lintegral_congr
        intro y
        by_cases hy : F y
        · rw [ennrealIndicator_of_mem hy, ennrealIndicator_of_mem hy]
        · rw [ennrealIndicator_of_not_mem hy, ennrealIndicator_of_not_mem hy, ENNReal.mul_zero]
      have term2 : lintegral μ₂ (ennrealIndicator preF (fun _ => ENNReal.one)) =
          lintegral (μ₂.map f hf) (ennrealIndicator F (fun _ => ENNReal.one)) := by
        rw [lintegral_indicator μ₂ preF preFMeas, lintegral_const, Measure.restrict_apply_univ,
          ENNReal.one_mul, lintegral_indicator (μ₂.map f hf) F FMeas, lintegral_const,
          Measure.restrict_apply_univ, ENNReal.one_mul, Measure.map_apply μ₂ f hf FMeas]
      have termS : lintegral μ₂ (ennrealIndicator preF (fun x => s (f x))) =
          lintegral (μ₂.map f hf) (ennrealIndicator F s) :=
        (lintegral_map μ₂ f hf (ENNRealMeasurable.indicator FMeas sMeas)).symm
      have sIntFinite : ENNReal.Finite (lintegral (μ₂.map f hf) (ennrealIndicator F s)) := by
        have leTotal : ENNReal.le (lintegral (μ₂.map f hf) (ennrealIndicator F s)) ENNReal.one := by
          have mono := lintegral_mono (μ₂.map f hf) (lower := ennrealIndicator F s) (upper := s) fun y => by
            by_cases hy : F y
            · rw [ennrealIndicator_of_mem hy]; exact ENNReal.le_refl _
            · rw [ennrealIndicator_of_not_mem hy]; exact ENNReal.zero_le _
          have sTotal : lintegral (μ₂.map f hf) s = ENNReal.one := by
            have h := rnMap.reconstruct.apply target.univ
            rw [(μ₂.map f hf).restrict_univ, hμ₁Map.univ_eq_one] at h
            exact h.symm
          rwa [sTotal] at mono
        exact ENNReal.finite_of_le leTotal True.intro
      have lhsCombine : ENNReal.add
            (lintegral (μ₂.map f hf) (ennrealIndicator F
              (fun y => ENNReal.mul (s y) (ENNReal.ofReal (logIntegral (s y).toReal)))))
            (lintegral (μ₂.map f hf) (ennrealIndicator F (fun _ => ENNReal.one))) =
          ENNReal.add
            (lintegral (μ₂.map f hf) (ennrealIndicator F (fun y => klIntegrand (s y))))
            (lintegral (μ₂.map f hf) (ennrealIndicator F s)) := by
        rw [← lintegral_add (μ₂.map f hf)
              (ENNRealMeasurable.indicator FMeas (sMeas.mul (ofReal_measurable.comp
                (MeasurableMap.comp log_measurable (MeasurableMap.comp toReal_measurable sMeas.measurableMap)))))
              (ENNRealMeasurable.indicator FMeas (ENNRealMeasurable.constant target ENNReal.one)),
            ← lintegral_add (μ₂.map f hf)
              (ENNRealMeasurable.indicator FMeas (klIntegrand_comp_measurable sMeas))
              (ENNRealMeasurable.indicator FMeas sMeas)]
        apply lintegral_congr
        intro y
        by_cases hy : F y
        · rw [ennrealIndicator_of_mem hy, ennrealIndicator_of_mem hy,
            ennrealIndicator_of_mem hy, ennrealIndicator_of_mem hy]
          have sFin : ENNReal.Finite (s y) := ENNReal.finite_of_le hy.2 (ENNReal.ofReal_finite _)
          rcases ENNReal.exists_finite_of_finite sFin with ⟨sv, hsv⟩
          have ge1 : le one sv.toReal := by
            have := (ENNReal.toReal_le_toReal_iff (show ENNReal.Finite ENNReal.one from True.intro) sFin).mpr hy.1
            rwa [hsv, ENNReal.toReal_finite] at this
          have svPos : lt zero sv.toReal := lt_of_lt_of_le one_positive ge1
          have svNe0 : sv ≠ NNReal.zero := fun eq => svPos.2 (eq ▸ le_refl zero)
          have logNonneg : le zero (logIntegral sv.toReal) := by
            rw [← log_one]
            exact log_monotone one sv.toReal one_positive ge1
          rw [hsv, ENNReal.toReal_finite, klIntegrand_finite_pos svNe0,
            ← ENNReal.ofReal_toReal_finite sv, ENNReal.toReal_finite,
            ← ofReal_mul svPos.1 logNonneg, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (mul_nonnegative svPos.1 logNonneg) one_positive.1,
            ← ENNReal.ofReal_add (klIntegrandReal_nonneg svPos) svPos.1]
          apply congrArg ENNReal.ofReal
          unfold klIntegrandReal
          real_grind
        · rw [ennrealIndicator_of_not_mem hy, ennrealIndicator_of_not_mem hy,
            ennrealIndicator_of_not_mem hy, ennrealIndicator_of_not_mem hy]
      rw [term1, term2, termS, lhsCombine] at integrated
      exact ENNReal.le_of_add_le_add_right_of_finite sIntFinite integrated
    have boundEp : ENNReal.le
        (lintegral (μ₂.map f hf) (ennrealIndicator Ep (fun y => klIntegrand (s y))))
        (lintegral μ₂ (ennrealIndicator (Set.preimage f Ep) (fun x => klIntegrand (r x)))) := by
      have eqSup : ennrealIndicator Ep (fun y => klIntegrand (s y)) =
          fun y => ENNReal.iSup (fun n => ennrealIndicator (EpN n) (fun y => klIntegrand (s y)) y) := by
        funext y
        by_cases hy : Ep y
        · rw [ennrealIndicator_of_mem hy]
          apply ENNReal.le_antisymm
          · have sFin : ENNReal.Finite (s y) := ENNReal.finite_iff_ne_top.mpr hy.2
            rcases exists_nat_succ_ge (s y).toReal with ⟨n, hn⟩
            have inN : EpN n y := by
              refine ⟨hy.1, ?_⟩
              rw [← ENNReal.ofReal_toReal sFin]
              exact ENNReal.ofReal_monotone hn
            rw [← ennrealIndicator_of_mem (function := fun y => klIntegrand (s y)) inN]
            exact ENNReal.le_iSup (fun m => ennrealIndicator (EpN m) (fun y => klIntegrand (s y)) y) n
          · apply ENNReal.iSup_le
            intro n
            by_cases hn : EpN n y
            · rw [ennrealIndicator_of_mem hn]; exact ENNReal.le_refl _
            · rw [ennrealIndicator_of_not_mem hn]; exact ENNReal.zero_le _
        · rw [ennrealIndicator_of_not_mem hy]
          symm
          apply ENNReal.eq_zero_of_le_zero
          apply ENNReal.iSup_le
          intro n
          have notN : ¬ EpN n y := fun hn => hy ⟨hn.1, fun top => by
            have := ENNReal.finite_of_le hn.2 (ENNReal.ofReal_finite _)
            rw [top] at this
            exact this⟩
          rw [ennrealIndicator_of_not_mem notN]
          exact ENNReal.le_refl _
      rw [eqSup, lintegral_iSup (μ₂.map f hf)
        (fun n y => ennrealIndicator (EpN n) (fun y => klIntegrand (s y)) y)
        (fun n => ENNRealMeasurable.indicator (EpNMeas n) (klIntegrand_comp_measurable sMeas))
        (fun n y => by
          by_cases hn : EpN n y
          · have hn1 : EpN (n + 1) y := ⟨hn.1, ENNReal.le_trans hn.2
              (ENNReal.ofReal_monotone (nat_succ_le_succ n))⟩
            rw [ennrealIndicator_of_mem hn, ennrealIndicator_of_mem hn1]
            exact ENNReal.le_refl _
          · rw [ennrealIndicator_of_not_mem hn]
            exact ENNReal.zero_le _)]
      apply ENNReal.iSup_le
      intro n
      refine ENNReal.le_trans (boundEpN n) (lintegral_mono μ₂ fun x => ?_)
      by_cases hx : Set.preimage f (EpN n) x
      · have hxEp : Set.preimage f Ep x := ⟨hx.1, fun top => by
          have := ENNReal.finite_of_le hx.2 (ENNReal.ofReal_finite _)
          rw [top] at this
          exact this⟩
        rw [ennrealIndicator_of_mem hx, ennrealIndicator_of_mem hxEp]
        exact ENNReal.le_refl _
      · rw [ennrealIndicator_of_not_mem hx]
        exact ENNReal.zero_le _
    let EmN : Nat → Set β := fun n y =>
      ENNReal.le (ENNReal.ofReal (inverse (selection.ofRat ((n + 1 : Nat) : Rat)))) (s y) ∧
        ENNReal.lt (s y) ENNReal.one
    have EmNMeas : ∀ n, target.Measurable (EmN n) := fun n =>
      target.inter (sMeas.ici _) (sMeas.iio ENNReal.one)
    have boundEmN : ∀ n, ENNReal.le
        (lintegral (μ₂.map f hf) (ennrealIndicator (EmN n) (fun y => klIntegrand (s y))))
        (lintegral μ₂ (ennrealIndicator (Set.preimage f (EmN n)) (fun x => klIntegrand (r x)))) := by
      intro n
      let F := EmN n
      have FMeas : target.Measurable F := EmNMeas n
      let preF := Set.preimage f F
      have preFMeas : source.Measurable preF := hf FMeas
      have negLogSMeas : ENNRealMeasurable target
          (ennrealIndicator F (fun y => ENNReal.ofReal (neg (logIntegral (s y).toReal)))) :=
        ENNRealMeasurable.indicator FMeas
          (ofReal_measurable.comp (MeasurableMap.comp neg_measurable
            (MeasurableMap.comp log_measurable
              (MeasurableMap.comp toReal_measurable sMeas.measurableMap))))
      have pointwise : ∀ x, ENNReal.le
          (ennrealIndicator preF (fun _ => ENNReal.one) x)
          (ENNReal.add
            (ennrealIndicator preF (fun x => klIntegrand (r x)) x)
            (ENNReal.add
              (ennrealIndicator preF (fun x => ENNReal.mul (r x) (ENNReal.ofReal (neg (logIntegral (s (f x)).toReal)))) x)
              (ennrealIndicator preF (fun x => s (f x)) x))) := by
        intro x
        by_cases hx : preF x
        · rw [ennrealIndicator_of_mem hx, ennrealIndicator_of_mem hx,
            ennrealIndicator_of_mem hx, ennrealIndicator_of_mem hx]
          have sFin : ENNReal.Finite (s (f x)) := ENNReal.finite_of_le hx.2.1 True.intro
          have lbPos : lt zero (inverse (selection.ofRat ((n + 1 : Nat) : Rat))) := inv_nat_succ_pos n
          have lbLe : le (inverse (selection.ofRat ((n + 1 : Nat) : Rat))) (s (f x)).toReal := by
            have h := (ENNReal.toReal_le_toReal_iff (ENNReal.ofReal_finite _) sFin).mpr hx.1
            rwa [ENNReal.toReal_ofReal lbPos.1] at h
          have sPos : lt zero (s (f x)).toReal := lt_of_lt_of_le lbPos lbLe
          have sLe1 : le (s (f x)).toReal one :=
            (ENNReal.toReal_le_toReal_iff sFin (show ENNReal.Finite ENNReal.one from True.intro)).mpr hx.2.1
          have eqOfReal : ENNReal.ofReal (s (f x)).toReal = s (f x) := ENNReal.ofReal_toReal sFin
          have tang := klIntegrand_tangent_lt_one (r x) sPos sLe1
          rwa [eqOfReal] at tang
        · rw [ennrealIndicator_of_not_mem hx, ennrealIndicator_of_not_mem hx,
            ennrealIndicator_of_not_mem hx, ennrealIndicator_of_not_mem hx]
          exact ENNReal.zero_le _
      have rNegMeas : ENNRealMeasurable source
          (ennrealIndicator preF (fun x => ENNReal.mul (r x) (ENNReal.ofReal (neg (logIntegral (s (f x)).toReal))))) :=
        ENNRealMeasurable.indicator preFMeas
          (rMeas.mul ((ofReal_measurable.comp (MeasurableMap.comp neg_measurable
            (MeasurableMap.comp log_measurable (MeasurableMap.comp toReal_measurable sMeas.measurableMap)))).comp hf))
      have rhsMeas1 : ENNRealMeasurable source (ennrealIndicator preF (fun x => klIntegrand (r x))) :=
        ENNRealMeasurable.indicator preFMeas (klIntegrand_comp_measurable rMeas)
      have rhsMeas2 : ENNRealMeasurable source (ennrealIndicator preF (fun x => s (f x))) :=
        ENNRealMeasurable.indicator preFMeas (sMeas.comp hf)
      have integrated := lintegral_mono μ₂ pointwise
      rw [lintegral_add μ₂ rhsMeas1 (rNegMeas.add rhsMeas2),
        lintegral_add μ₂ rNegMeas rhsMeas2] at integrated
      have term1 : lintegral μ₂ (ennrealIndicator preF (fun _ => ENNReal.one)) =
          lintegral (μ₂.map f hf) (ennrealIndicator F (fun _ => ENNReal.one)) := by
        rw [lintegral_indicator μ₂ preF preFMeas, lintegral_const, Measure.restrict_apply_univ,
          ENNReal.one_mul, lintegral_indicator (μ₂.map f hf) F FMeas, lintegral_const,
          Measure.restrict_apply_univ, ENNReal.one_mul, Measure.map_apply μ₂ f hf FMeas]
      have termNeg : lintegral μ₂ (ennrealIndicator preF
            (fun x => ENNReal.mul (r x) (ENNReal.ofReal (neg (logIntegral (s (f x)).toReal))))) =
          lintegral (μ₂.map f hf) (ennrealIndicator F
            (fun y => ENNReal.mul (s y) (ENNReal.ofReal (neg (logIntegral (s y).toReal))))) := by
        have eq1 : ennrealIndicator preF
            (fun x => ENNReal.mul (r x) (ENNReal.ofReal (neg (logIntegral (s (f x)).toReal)))) =
            fun x => ENNReal.mul (r x)
              (ennrealIndicator F (fun y => ENNReal.ofReal (neg (logIntegral (s y).toReal))) (f x)) := by
          funext x
          by_cases hx : preF x
          · rw [ennrealIndicator_of_mem hx, ennrealIndicator_of_mem (region := F) hx]
          · rw [ennrealIndicator_of_not_mem hx, ennrealIndicator_of_not_mem (region := F) hx,
              ENNReal.mul_zero]
        rw [eq1, ← lintegral_withDensity μ₂ rMeas (negLogSMeas.comp hf), ← rn.reconstruct_eq,
          ← lintegral_map μ₁ f hf negLogSMeas, rnMap.reconstruct_eq,
          lintegral_withDensity (μ₂.map f hf) sMeas negLogSMeas]
        apply lintegral_congr
        intro y
        by_cases hy : F y
        · rw [ennrealIndicator_of_mem hy, ennrealIndicator_of_mem hy]
        · rw [ennrealIndicator_of_not_mem hy, ennrealIndicator_of_not_mem hy, ENNReal.mul_zero]
      have termS : lintegral μ₂ (ennrealIndicator preF (fun x => s (f x))) =
          lintegral (μ₂.map f hf) (ennrealIndicator F s) :=
        (lintegral_map μ₂ f hf (ENNRealMeasurable.indicator FMeas sMeas)).symm
      have cancelFinite : ENNReal.Finite (ENNReal.add
          (lintegral (μ₂.map f hf) (ennrealIndicator F
            (fun y => ENNReal.mul (s y) (ENNReal.ofReal (neg (logIntegral (s y).toReal))))))
          (lintegral (μ₂.map f hf) (ennrealIndicator F s))) := by
        have negFin : ENNReal.Finite (lintegral (μ₂.map f hf) (ennrealIndicator F
            (fun y => ENNReal.mul (s y) (ENNReal.ofReal (neg (logIntegral (s y).toReal)))))) := by
          have boundOne : ∀ y, ENNReal.le
              (ennrealIndicator F (fun y => ENNReal.mul (s y) (ENNReal.ofReal (neg (logIntegral (s y).toReal)))) y)
              ENNReal.one := by
            intro y
            by_cases hy : F y
            · rw [ennrealIndicator_of_mem hy]
              have sFin : ENNReal.Finite (s y) := ENNReal.finite_of_le hy.2.1 True.intro
              rcases ENNReal.exists_finite_of_finite sFin with ⟨sv, hsv⟩
              have lbPos := inv_nat_succ_pos n
              have lbLe : le (inverse (selection.ofRat ((n + 1 : Nat) : Rat))) sv.toReal := by
                have h := (ENNReal.toReal_le_toReal_iff (ENNReal.ofReal_finite _) sFin).mpr hy.1
                rwa [ENNReal.toReal_ofReal lbPos.1, hsv, ENNReal.toReal_finite] at h
              have svPos : lt zero sv.toReal := lt_of_lt_of_le lbPos lbLe
              have svLe1 : le sv.toReal one := by
                have h := (ENNReal.toReal_le_toReal_iff sFin (show ENNReal.Finite ENNReal.one from True.intro)).mpr hy.2.1
                rwa [hsv, ENNReal.toReal_finite] at h
              have negLogNonneg : le zero (neg (logIntegral sv.toReal)) := by
                have h := log_monotone sv.toReal one svPos svLe1
                rw [log_one] at h
                simpa only [neg_zero] using neg_le_neg_iff.mpr h
              have tang := log_le_sub_one (inverse_of_positive_positive svPos)
              rw [log_inverse sv.toReal svPos] at tang
              have scaled := mul_le_mul_nonnegative_left tang svPos.1
              rw [mul_sub, mul_inverse_cancel_of_positive svPos, mul_one] at scaled
              have le1 : le (mul sv.toReal (neg (logIntegral sv.toReal))) one := by real_grind
              rw [hsv, ENNReal.toReal_finite, ← ENNReal.ofReal_toReal_finite sv,
                ENNReal.toReal_finite, ← ofReal_mul svPos.1 negLogNonneg, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_monotone le1
            · rw [ennrealIndicator_of_not_mem hy]
              exact ENNReal.zero_le _
          have m := lintegral_mono (μ₂.map f hf) boundOne
          rw [lintegral_const, hμ₂Map.univ_eq_one, ENNReal.mul_one] at m
          exact ENNReal.finite_of_le m True.intro
        have sFin : ENNReal.Finite (lintegral (μ₂.map f hf) (ennrealIndicator F s)) := by
          have mono := lintegral_mono (μ₂.map f hf) (lower := ennrealIndicator F s) (upper := s) fun y => by
            by_cases hy : F y
            · rw [ennrealIndicator_of_mem hy]; exact ENNReal.le_refl _
            · rw [ennrealIndicator_of_not_mem hy]; exact ENNReal.zero_le _
          have sTotal : lintegral (μ₂.map f hf) s = ENNReal.one := by
            have h := rnMap.reconstruct.apply target.univ
            rw [(μ₂.map f hf).restrict_univ, hμ₁Map.univ_eq_one] at h
            exact h.symm
          rw [sTotal] at mono
          exact ENNReal.finite_of_le mono True.intro
        exact ENNReal.add_finite negFin sFin
      have oneSplit : lintegral (μ₂.map f hf) (ennrealIndicator F (fun _ => ENNReal.one)) =
          ENNReal.add
            (lintegral (μ₂.map f hf) (ennrealIndicator F (fun y => klIntegrand (s y))))
            (ENNReal.add
              (lintegral (μ₂.map f hf) (ennrealIndicator F
                (fun y => ENNReal.mul (s y) (ENNReal.ofReal (neg (logIntegral (s y).toReal))))))
              (lintegral (μ₂.map f hf) (ennrealIndicator F s))) := by
        rw [← lintegral_add (μ₂.map f hf)
              (ENNRealMeasurable.indicator FMeas (sMeas.mul (ofReal_measurable.comp
                (MeasurableMap.comp neg_measurable (MeasurableMap.comp log_measurable
                  (MeasurableMap.comp toReal_measurable sMeas.measurableMap))))))
              (ENNRealMeasurable.indicator FMeas sMeas),
            ← lintegral_add (μ₂.map f hf)
              (ENNRealMeasurable.indicator FMeas (klIntegrand_comp_measurable sMeas))
              ((ENNRealMeasurable.indicator FMeas (sMeas.mul (ofReal_measurable.comp
                (MeasurableMap.comp neg_measurable (MeasurableMap.comp log_measurable
                  (MeasurableMap.comp toReal_measurable sMeas.measurableMap)))))).add
                (ENNRealMeasurable.indicator FMeas sMeas))]
        apply lintegral_congr
        intro y
        by_cases hy : F y
        · rw [ennrealIndicator_of_mem hy, ennrealIndicator_of_mem hy,
            ennrealIndicator_of_mem hy, ennrealIndicator_of_mem hy]
          have sFin : ENNReal.Finite (s y) := ENNReal.finite_of_le hy.2.1 True.intro
          rcases ENNReal.exists_finite_of_finite sFin with ⟨sv, hsv⟩
          have lbPos := inv_nat_succ_pos n
          have lbLe : le (inverse (selection.ofRat ((n + 1 : Nat) : Rat))) sv.toReal := by
            have h := (ENNReal.toReal_le_toReal_iff (ENNReal.ofReal_finite _) sFin).mpr hy.1
            rwa [ENNReal.toReal_ofReal lbPos.1, hsv, ENNReal.toReal_finite] at h
          have svPos : lt zero sv.toReal := lt_of_lt_of_le lbPos lbLe
          have svNe0 : sv ≠ NNReal.zero := fun eq => svPos.2 (eq ▸ le_refl zero)
          have svLe1 : le sv.toReal one := by
            have h := (ENNReal.toReal_le_toReal_iff sFin (show ENNReal.Finite ENNReal.one from True.intro)).mpr hy.2.1
            rwa [hsv, ENNReal.toReal_finite] at h
          have negLogNonneg : le zero (neg (logIntegral sv.toReal)) := by
            have h := log_monotone sv.toReal one svPos svLe1
            rw [log_one] at h
            simpa only [neg_zero] using neg_le_neg_iff.mpr h
          rw [hsv, ENNReal.toReal_finite, klIntegrand_finite_pos svNe0,
            ← ENNReal.ofReal_toReal_finite sv, ENNReal.toReal_finite,
            ← ofReal_mul svPos.1 negLogNonneg, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (mul_nonnegative svPos.1 negLogNonneg) svPos.1,
            ← ENNReal.ofReal_add (klIntegrandReal_nonneg svPos)
              (add_nonnegative (mul_nonnegative svPos.1 negLogNonneg) svPos.1)]
          apply congrArg ENNReal.ofReal
          unfold klIntegrandReal
          real_grind
        · rw [ennrealIndicator_of_not_mem hy, ennrealIndicator_of_not_mem hy,
            ennrealIndicator_of_not_mem hy, ennrealIndicator_of_not_mem hy,
            ENNReal.zero_add, ENNReal.zero_add]
      rw [term1, termNeg, termS, oneSplit] at integrated
      exact ENNReal.le_of_add_le_add_right_of_finite cancelFinite integrated
    have boundEm : ENNReal.le
        (lintegral (μ₂.map f hf) (ennrealIndicator Em (fun y => klIntegrand (s y))))
        (lintegral μ₂ (ennrealIndicator (Set.preimage f Em) (fun x => klIntegrand (r x)))) := by
      have eqSup : ennrealIndicator Em (fun y => klIntegrand (s y)) =
          fun y => ENNReal.iSup (fun n => ennrealIndicator (EmN n) (fun y => klIntegrand (s y)) y) := by
        funext y
        by_cases hy : Em y
        · rw [ennrealIndicator_of_mem hy]
          apply ENNReal.le_antisymm
          · have sFin : ENNReal.Finite (s y) := ENNReal.finite_of_le hy.2.1 True.intro
            have sPos : lt zero (s y).toReal :=
              (ENNReal.toReal_lt_toReal_iff (show ENNReal.Finite ENNReal.zero from True.intro) sFin).mpr hy.1
            rcases exists_inv_nat_succ_le sPos with ⟨n, hn⟩
            have inN : EmN n y := by
              refine ⟨?_, hy.2⟩
              rw [← ENNReal.ofReal_toReal sFin]
              exact ENNReal.ofReal_monotone hn
            rw [← ennrealIndicator_of_mem (function := fun y => klIntegrand (s y)) inN]
            exact ENNReal.le_iSup (fun m => ennrealIndicator (EmN m) (fun y => klIntegrand (s y)) y) n
          · apply ENNReal.iSup_le
            intro n
            by_cases hn : EmN n y
            · rw [ennrealIndicator_of_mem hn]; exact ENNReal.le_refl _
            · rw [ennrealIndicator_of_not_mem hn]; exact ENNReal.zero_le _
        · rw [ennrealIndicator_of_not_mem hy]
          symm
          apply ENNReal.eq_zero_of_le_zero
          apply ENNReal.iSup_le
          intro n
          have notN : ¬ EmN n y := fun hn => hy ⟨by
            have pos := inv_nat_succ_pos n
            have zeroLt : ENNReal.lt ENNReal.zero (ENNReal.ofReal (inverse (selection.ofRat ((n + 1 : Nat) : Rat)))) := by
              rw [← ENNReal.ofReal_zero]
              exact (ENNReal.ofReal_lt_ofReal_iff (le_refl zero) pos.1).mpr pos
            exact ⟨ENNReal.le_trans zeroLt.1 hn.1, fun rev => zeroLt.2 (ENNReal.le_trans hn.1 rev)⟩, hn.2⟩
          rw [ennrealIndicator_of_not_mem notN]
          exact ENNReal.le_refl _
      rw [eqSup, lintegral_iSup (μ₂.map f hf)
        (fun n y => ennrealIndicator (EmN n) (fun y => klIntegrand (s y)) y)
        (fun n => ENNRealMeasurable.indicator (EmNMeas n) (klIntegrand_comp_measurable sMeas))
        (fun n y => by
          by_cases hn : EmN n y
          · have decInv : le (inverse (selection.ofRat ((n + 2 : Nat) : Rat)))
                (inverse (selection.ofRat ((n + 1 : Nat) : Rat))) := by
              have nPos : lt zero (selection.ofRat ((n + 1 : Nat) : Rat)) := by
                have hRat : (0 : Rat) < ((n + 1 : Nat) : Rat) := by
                  have h0 : (0 : Rat) = ((0 : Nat) : Rat) := by decide
                  rw [h0]
                  exact Rat.natCast_lt_natCast.mpr (Nat.succ_pos n)
                rw [← ofRat_zero]
                exact (ofRat_lt_iff 0 ((n + 1 : Nat) : Rat)).mpr hRat
              exact inverse_le_inverse_of_positive nPos (nat_succ_le_succ n)
            have hn1 : EmN (n + 1) y := ⟨ENNReal.le_trans (ENNReal.ofReal_monotone decInv) hn.1, hn.2⟩
            rw [ennrealIndicator_of_mem hn, ennrealIndicator_of_mem hn1]
            exact ENNReal.le_refl _
          · rw [ennrealIndicator_of_not_mem hn]
            exact ENNReal.zero_le _)]
      apply ENNReal.iSup_le
      intro n
      refine ENNReal.le_trans (boundEmN n) (lintegral_mono μ₂ fun x => ?_)
      by_cases hx : Set.preimage f (EmN n) x
      · have hxEm : Set.preimage f Em x := ⟨by
          have pos := inv_nat_succ_pos n
          have zeroLt : ENNReal.lt ENNReal.zero (ENNReal.ofReal (inverse (selection.ofRat ((n + 1 : Nat) : Rat)))) := by
            rw [← ENNReal.ofReal_zero]
            exact (ENNReal.ofReal_lt_ofReal_iff (le_refl zero) pos.1).mpr pos
          exact ⟨ENNReal.le_trans zeroLt.1 hx.1, fun rev => zeroLt.2 (ENNReal.le_trans hx.1 rev)⟩, hx.2⟩
        rw [ennrealIndicator_of_mem hx, ennrealIndicator_of_mem hxEm]
        exact ENNReal.le_refl _
      · rw [ennrealIndicator_of_not_mem hx]
        exact ENNReal.zero_le _
    have lhsSplit : (μ₂.map f hf).AEEq (fun y => klIntegrand (s y))
        (fun y => ENNReal.add (ennrealIndicator E0 (fun y => klIntegrand (s y)) y)
          (ENNReal.add (ennrealIndicator Em (fun y => klIntegrand (s y)) y)
            (ennrealIndicator Ep (fun y => klIntegrand (s y)) y))) := by
      refine sFinite.mono fun y hyFin => ?_
      dsimp only
      by_cases h0 : s y = ENNReal.zero
      · have in0 : E0 y := h0
        have notM : ¬ Em y := fun hm => hm.1.2 (h0 ▸ ENNReal.le_refl _)
        have notP : ¬ Ep y := fun hp => ENNReal.one_ne_zero (ENNReal.eq_zero_of_le_zero (h0 ▸ hp.1))
        rw [ennrealIndicator_of_mem in0, ennrealIndicator_of_not_mem notM,
          ennrealIndicator_of_not_mem notP, ENNReal.add_zero, ENNReal.add_zero]
      · have posS : ENNReal.lt ENNReal.zero (s y) := ENNReal.zero_lt_iff_ne_zero.mpr h0
        rcases ENNReal.le_total ENNReal.one (s y) with ge1 | le1
        · have inP : Ep y := ⟨ge1, hyFin⟩
          have not0 : ¬ E0 y := h0
          have notM : ¬ Em y := fun hm => hm.2.2 ge1
          rw [ennrealIndicator_of_not_mem not0, ennrealIndicator_of_not_mem notM,
            ennrealIndicator_of_mem inP, ENNReal.zero_add, ENNReal.zero_add]
        · by_cases eq1 : s y = ENNReal.one
          · have inP : Ep y := ⟨eq1 ▸ ENNReal.le_refl _, hyFin⟩
            have not0 : ¬ E0 y := h0
            have notM : ¬ Em y := fun hm => hm.2.2 (eq1 ▸ ENNReal.le_refl _)
            rw [ennrealIndicator_of_not_mem not0, ennrealIndicator_of_not_mem notM,
              ennrealIndicator_of_mem inP, ENNReal.zero_add, ENNReal.zero_add]
          · have lt1 : ENNReal.lt (s y) ENNReal.one := ⟨le1, fun rev => eq1 (ENNReal.le_antisymm le1 rev)⟩
            have inM : Em y := ⟨posS, lt1⟩
            have not0 : ¬ E0 y := h0
            have notP : ¬ Ep y := fun hp => lt1.2 hp.1
            rw [ennrealIndicator_of_not_mem not0, ennrealIndicator_of_mem inM,
              ennrealIndicator_of_not_mem notP, ENNReal.zero_add, ENNReal.add_zero]
    have rhsBound : ∀ x, ENNReal.le
        (ENNReal.add (ennrealIndicator (Set.preimage f E0) (fun x => klIntegrand (r x)) x)
          (ENNReal.add (ennrealIndicator (Set.preimage f Em) (fun x => klIntegrand (r x)) x)
            (ennrealIndicator (Set.preimage f Ep) (fun x => klIntegrand (r x)) x)))
        (klIntegrand (r x)) := by
      intro x
      by_cases h0 : E0 (f x)
      · have notM : ¬ Em (f x) := fun hm => hm.1.2 (h0 ▸ ENNReal.le_refl _)
        have notP : ¬ Ep (f x) := fun hp => ENNReal.one_ne_zero (ENNReal.eq_zero_of_le_zero (h0 ▸ hp.1))
        rw [ennrealIndicator_of_mem (region := Set.preimage f E0) h0,
          ennrealIndicator_of_not_mem (region := Set.preimage f Em) notM,
          ennrealIndicator_of_not_mem (region := Set.preimage f Ep) notP,
          ENNReal.add_zero, ENNReal.add_zero]
        exact ENNReal.le_refl _
      · by_cases hM : Em (f x)
        · have notP : ¬ Ep (f x) := fun hp => hM.2.2 hp.1
          rw [ennrealIndicator_of_not_mem (region := Set.preimage f E0) h0,
            ennrealIndicator_of_mem (region := Set.preimage f Em) hM,
            ennrealIndicator_of_not_mem (region := Set.preimage f Ep) notP,
            ENNReal.zero_add, ENNReal.add_zero]
          exact ENNReal.le_refl _
        · by_cases hP : Ep (f x)
          · rw [ennrealIndicator_of_not_mem (region := Set.preimage f E0) h0,
              ennrealIndicator_of_not_mem (region := Set.preimage f Em) hM,
              ennrealIndicator_of_mem (region := Set.preimage f Ep) hP,
              ENNReal.zero_add, ENNReal.zero_add]
            exact ENNReal.le_refl _
          · rw [ennrealIndicator_of_not_mem (region := Set.preimage f E0) h0,
              ennrealIndicator_of_not_mem (region := Set.preimage f Em) hM,
              ennrealIndicator_of_not_mem (region := Set.preimage f Ep) hP,
              ENNReal.zero_add, ENNReal.zero_add]
            exact ENNReal.zero_le _
    rw [lintegral_congr_ae lhsSplit,
      lintegral_add (μ₂.map f hf)
        (ENNRealMeasurable.indicator E0Meas (klIntegrand_comp_measurable sMeas))
        ((ENNRealMeasurable.indicator EmMeas (klIntegrand_comp_measurable sMeas)).add
          (ENNRealMeasurable.indicator EpMeas (klIntegrand_comp_measurable sMeas))),
      lintegral_add (μ₂.map f hf)
        (ENNRealMeasurable.indicator EmMeas (klIntegrand_comp_measurable sMeas))
        (ENNRealMeasurable.indicator EpMeas (klIntegrand_comp_measurable sMeas))]
    refine ENNReal.le_trans (ENNReal.add_le_add boundE0 (ENNReal.add_le_add boundEm boundEp)) ?_
    rw [← lintegral_add μ₂
          (ENNRealMeasurable.indicator (hf EmMeas) (klIntegrand_comp_measurable rMeas))
          (ENNRealMeasurable.indicator (hf EpMeas) (klIntegrand_comp_measurable rMeas)),
        ← lintegral_add μ₂
          (ENNRealMeasurable.indicator (hf E0Meas) (klIntegrand_comp_measurable rMeas))
          ((ENNRealMeasurable.indicator (hf EmMeas) (klIntegrand_comp_measurable rMeas)).add
            (ENNRealMeasurable.indicator (hf EpMeas) (klIntegrand_comp_measurable rMeas)))]
    exact lintegral_mono μ₂ rhsBound
  · rw [kl_of_not_ac hAC]
    exact ENNReal.le_top _

/-- Passing two distributions through the same stochastic transition `K` and
forgetting the intermediate state can only keep or reduce their KL divergence
(the *data-processing inequality* for Markov kernels).

For probability measures `μ₁, μ₂` and a shared Markov kernel `K`,
`KL(μ₁.bind K ‖ μ₂.bind K) ≤ KL(μ₁ ‖ μ₂)`. -/
@[trust_claim] theorem kl_bind_same_right {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    {K : Kernel source target} (hK : ∀ x, Measure.IsProbability (K x)) :
    ENNReal.le (kl (μ₁.bind K) (μ₂.bind K)) (kl μ₁ μ₂) := by
  have hSFinite := Kernel.IsSFinite.ofMarkov hK
  rw [bind_eq_map_snd_semiproduct μ₁ K hSFinite, bind_eq_map_snd_semiproduct μ₂ K hSFinite]
  have step := kl_map_le (semiproduct_isProbability hμ₁ hK) (semiproduct_isProbability hμ₂ hK)
    (Space.second_measurable source target)
  rwa [kl_semiproduct_same_right hμ₁ hμ₂ hK] at step

/-- Measurable equivalences preserve KL divergence identically. -/
@[trust_claim] theorem kl_map_equiv {α : Type u} {β : Type v}
    {source : Space α} {target : Space β}
    {μ₁ μ₂ : Measure source}
    (hμ₁ : Measure.IsProbability μ₁) (hμ₂ : Measure.IsProbability μ₂)
    (e : MeasurableEquivalence source target) :
    kl (μ₁.map e.forward e.forward_measurable) (μ₂.map e.forward e.forward_measurable) = kl μ₁ μ₂ := by
  apply ENNReal.le_antisymm
  · exact kl_map_le hμ₁ hμ₂ e.forward_measurable
  · have back := kl_map_le (hμ₁.map e.forward e.forward_measurable)
      (hμ₂.map e.forward e.forward_measurable) e.inverse_measurable
    have id1 : (μ₁.map e.forward e.forward_measurable).map e.inverse e.inverse_measurable = μ₁ := by
      rw [Measure.map_comp]
      have eqId : (fun x => e.inverse (e.forward x)) = id := funext e.inverse_forward
      exact (Measure.map_congr_function μ₁ _ (MeasurableMap.identity source) eqId).trans (Measure.map_id μ₁)
    have id2 : (μ₂.map e.forward e.forward_measurable).map e.inverse e.inverse_measurable = μ₂ := by
      rw [Measure.map_comp]
      have eqId : (fun x => e.inverse (e.forward x)) = id := funext e.inverse_forward
      exact (Measure.map_congr_function μ₂ _ (MeasurableMap.identity source) eqId).trans (Measure.map_id μ₂)
    rwa [id1, id2] at back

end

end Probability.Measure.Divergence
