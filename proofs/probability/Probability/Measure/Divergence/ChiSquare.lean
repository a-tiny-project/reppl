module

public import Probability.Inference.SecondMoment.Mean
public import Probability.Measure.Divergence.KL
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
open Probability.Analysis.Gamma.Envelope
open Probability.Inference

universe u v

public section

/-- Extended nonnegative pointwise Pearson `χ²` integrand `r ↦ (r - 1)²`, with
`⊤ ↦ ⊤`. -/
@[expose] noncomputable def chiSquareIntegrand : ENNReal → ENNReal
  | .finite x => ENNReal.ofReal (mul (sub x.toReal one) (sub x.toReal one))
  | .top => ENNReal.top

@[simp] theorem chiSquareIntegrand_zero : chiSquareIntegrand ENNReal.zero = ENNReal.one := by
  show ENNReal.ofReal (mul (sub zero one) (sub zero one)) = ENNReal.one
  have sq : mul (sub zero one) (sub zero one) = one := by real_grind
  rw [sq, ENNReal.ofReal_one]

@[simp] theorem chiSquareIntegrand_one : chiSquareIntegrand ENNReal.one = ENNReal.zero := by
  show ENNReal.ofReal (mul (sub one one) (sub one one)) = ENNReal.zero
  rw [sub_self, mul_zero, ENNReal.ofReal_zero]

@[simp] theorem chiSquareIntegrand_top : chiSquareIntegrand ENNReal.top = ENNReal.top := rfl

/-- `chiSquareIntegrand r = 0` holds if and only if `r = 1`. -/
@[trust_claim] theorem chiSquareIntegrand_eq_zero_iff (r : ENNReal) :
    chiSquareIntegrand r = ENNReal.zero ↔ r = ENNReal.one := by
  constructor
  · intro vanished
    cases r with
    | top =>
        exact False.elim (ENNReal.finite_ne_top NNReal.zero vanished.symm)
    | finite x =>
        have nonpos := ENNReal.ofReal_eq_zero_iff.mp vanished
        have nonneg := mul_self_nonnegative (sub x.toReal one)
        have zeroSq : mul (sub x.toReal one) (sub x.toReal one) = zero := le_antisymm nonpos nonneg
        apply congrArg ENNReal.finite
        apply NNReal.ext
        apply Classical.byContradiction
        intro neOne
        have diffNeZero : sub x.toReal one ≠ zero := by
          intro h0
          apply neOne
          rw [NNReal.toReal_one]
          real_grind
        have sqPos : lt zero (mul (sub x.toReal one) (sub x.toReal one)) := by
          rcases le_total zero (sub x.toReal one) with pos | negCase
          · exact mul_positive ⟨pos, fun h => diffNeZero (le_antisymm h pos)⟩
              ⟨pos, fun h => diffNeZero (le_antisymm h pos)⟩
          · have negPos : lt zero (neg (sub x.toReal one)) :=
              ⟨by simpa only [neg_zero] using neg_le_neg_iff.mpr negCase, fun h =>
                diffNeZero (by real_grind)⟩
            have p := mul_positive negPos negPos
            have eqNeg : mul (neg (sub x.toReal one)) (neg (sub x.toReal one)) =
                mul (sub x.toReal one) (sub x.toReal one) := by real_grind
            rwa [eqNeg] at p
        exact sqPos.2 (zeroSq ▸ le_refl zero)
  · intro eqOne
    subst eqOne
    exact chiSquareIntegrand_one

/-- Composition of `chiSquareIntegrand` with a measurable extended function is
measurable. -/
@[trust_claim] theorem chiSquareIntegrand_comp_measurable {α : Type u} {space : Space α}
    {f : α → ENNReal} (measurable : ENNRealMeasurable space f) :
    ENNRealMeasurable space (fun x => chiSquareIntegrand (f x)) := by
  classical
  have toRealMeas : MeasurableMap space borel (fun x => (f x).toReal) :=
    MeasurableMap.comp toReal_measurable measurable.measurableMap
  have diffMeas : MeasurableMap space borel (fun x => sub (f x).toReal one) :=
    measurable_sub toRealMeas (MeasurableMap.constant space borel one)
  have sqMeas : ENNRealMeasurable space
      (fun x => ENNReal.ofReal (mul (sub (f x).toReal one) (sub (f x).toReal one))) :=
    ofReal_measurable.comp (measurable_mul diffMeas diffMeas)
  have pieces := ENNRealMeasurable.piecewise
    (measurable.eq_set (ENNRealMeasurable.constant space ENNReal.top))
    (ENNRealMeasurable.constant space ENNReal.top)
    sqMeas
  refine (congrArg (ENNRealMeasurable space) (funext fun x => ?_)).mpr pieces
  unfold ennrealPiecewise
  dsimp only
  by_cases hT : f x = ENNReal.top
  · rw [ite_eq_left hT, hT, chiSquareIntegrand_top]
  · rw [ite_eq_right hT]
    cases hfx : f x with
    | top => exact False.elim (hT hfx)
    | finite v => rfl

/-- Pointwise comparison: `klIntegrand r ≤ chiSquareIntegrand r` for all `r`. -/
@[trust_claim] theorem klIntegrand_le_chiSquareIntegrand (r : ENNReal) :
    ENNReal.le (klIntegrand r) (chiSquareIntegrand r) := by
  cases r with
  | top =>
      rw [klIntegrand_top, chiSquareIntegrand_top]
      exact ENNReal.le_refl _
  | finite x =>
      by_cases h0 : x = NNReal.zero
      · subst h0
        show ENNReal.le (klIntegrand ENNReal.zero) (chiSquareIntegrand ENNReal.zero)
        rw [klIntegrand_zero, chiSquareIntegrand_zero]
        exact ENNReal.le_refl _
      · have xPos : lt zero x.toReal :=
          ⟨x.property, fun h => h0 (NNReal.ext (le_antisymm h x.property))⟩
        have tangent := log_le_sub_one xPos
        have scaled := mul_le_mul_nonnegative_left tangent xPos.1
        rw [klIntegrand_finite_pos h0]
        show ENNReal.le (ENNReal.ofReal (klIntegrandReal x.toReal))
          (ENNReal.ofReal (mul (sub x.toReal one) (sub x.toReal one)))
        apply ENNReal.ofReal_monotone
        unfold klIntegrandReal
        real_grind

/-- Measures the variance of importance weights when sampling from a proposal `ν`
to approximate a target `μ` (the *Pearson chi-square divergence*
`χ²(μ ‖ ν) = ∫ (dμ/dν - 1)² dν`). Small values indicate stable importance weights
and high effective sample size, while infinite values warn of heavy-tailed
weights or missing proposal support.

Evaluated in `ENNReal` (`[0, ∞]`). Equals `ENNReal.top` whenever `μ` or `ν` is
non-finite or `μ` is not absolutely continuous with respect to `ν`, and
upper-bounds `KL(μ ‖ ν)` (`kl_le_chiSquare`). -/
@[expose] noncomputable def chiSquare {α : Type u} {space : Space α}
    (μ ν : Measure space) : ENNReal := by
  classical
  exact if h : Measure.IsFinite μ ∧ Measure.IsFinite ν ∧ Measure.AbsolutelyContinuous μ ν then
    lintegral ν (fun x => chiSquareIntegrand
      ((Measure.RadonNikodymDerivative.ofFinite h.1 h.2.1 h.2.2).density x))
  else
    ENNReal.top

/-- Missing support yields infinite Pearson `χ²` divergence. -/
@[trust_claim] theorem chiSquare_of_not_ac {α : Type u} {space : Space α}
    {μ ν : Measure space} (notAC : ¬ Measure.AbsolutelyContinuous μ ν) :
    chiSquare μ ν = ENNReal.top := by
  classical
  unfold chiSquare
  exact dite_eq_right (fun h => notAC h.2.2)

/-- Pearson `χ²` divergence evaluated via any measurable Radon-Nikodym density. -/
@[trust_claim] theorem chiSquare_eq_lintegral_of_isDensity {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsFinite μ) (hν : Measure.IsFinite ν)
    {r : α → ENNReal} (rMeas : ENNRealMeasurable space r)
    (isDensity : Measure.IsDensity μ ν r) :
    chiSquare μ ν = lintegral ν (fun x => chiSquareIntegrand (r x)) := by
  classical
  have hAC : Measure.AbsolutelyContinuous μ ν := isDensity.absolutelyContinuous
  unfold chiSquare
  rw [dite_eq_left ⟨hμ, hν, hAC⟩]
  let rn := Measure.RadonNikodymDerivative.ofFinite hμ hν hAC
  have aeEq : ν.AEEq rn.density r :=
    rn.reconstruct.ae_eq isDensity (Measure.SigmaFinite.ofFinite hν) rn.density_measurable rMeas
  exact lintegral_congr_ae (aeEq.mono fun _ eq => congrArg chiSquareIntegrand eq)

/-- Any finite measure has zero Pearson `χ²` divergence from itself. -/
@[trust_claim] theorem chiSquare_self {α : Type u} {space : Space α}
    {μ : Measure space} (hμ : Measure.IsFinite μ) :
    chiSquare μ μ = ENNReal.zero := by
  have isD : Measure.IsDensity μ μ (fun _ => ENNReal.one) := (Measure.withDensity_one μ).symm
  rw [chiSquare_eq_lintegral_of_isDensity hμ hμ (ENNRealMeasurable.constant space ENNReal.one) isD]
  have zeroFn : (fun _ : α => chiSquareIntegrand ENNReal.one) = fun _ => ENNReal.zero :=
    funext fun _ => chiSquareIntegrand_one
  rw [zeroFn, lintegral_zero]

/-- For finite measures, `χ²(μ ‖ ν) = 0` holds if and only if `μ = ν`. -/
@[trust_claim] theorem chiSquare_eq_zero_iff {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsFinite μ) (hν : Measure.IsFinite ν) :
    chiSquare μ ν = ENNReal.zero ↔ μ = ν := by
  constructor
  · intro zeroChi
    have hAC : Measure.AbsolutelyContinuous μ ν := by
      apply Classical.byContradiction
      intro notAC
      rw [chiSquare_of_not_ac notAC] at zeroChi
      exact ENNReal.finite_ne_top NNReal.zero zeroChi.symm
    let rn := Measure.RadonNikodymDerivative.ofFinite hμ hν hAC
    rw [chiSquare_eq_lintegral_of_isDensity hμ hν rn.density_measurable rn.reconstruct] at zeroChi
    have aeZero := (lintegral_eq_zero_iff (chiSquareIntegrand_comp_measurable rn.density_measurable)).mp zeroChi
    have aeOne : ν.AEEq rn.density (fun _ => ENNReal.one) :=
      aeZero.mono fun _ eq => (chiSquareIntegrand_eq_zero_iff _).mp eq
    calc
      μ = ν.withDensity rn.density := rn.reconstruct_eq
      _ = ν.withDensity (fun _ => ENNReal.one) := Measure.withDensity_congr_ae aeOne
      _ = ν := Measure.withDensity_one ν
  · intro eq
    subst eq
    exact chiSquare_self hμ

/-- Controlling importance-weight variance automatically controls information loss:
KL divergence never exceeds Pearson chi-square divergence
(`KL(μ ‖ ν) ≤ χ²(μ ‖ ν)`).

Holds for all measures `μ, ν` in `ENNReal`, including when support fails and
both divergences equal `ENNReal.top`. -/
@[trust_claim] theorem kl_le_chiSquare {α : Type u} {space : Space α}
    (μ ν : Measure space) : ENNReal.le (kl μ ν) (chiSquare μ ν) := by
  classical
  unfold kl chiSquare
  by_cases h : Measure.IsFinite μ ∧ Measure.IsFinite ν ∧ Measure.AbsolutelyContinuous μ ν
  · rw [dite_eq_left h, dite_eq_left h]
    exact lintegral_mono ν fun x => klIntegrand_le_chiSquareIntegrand _
  · rw [dite_eq_right h, dite_eq_right h]
    exact ENNReal.le_refl _

/-- Second-moment identity for Pearson `χ²`: for probability measures
`μ = ν.withDensity r`, `χ²(μ ‖ ν) + 1 = ∫ r² dν`. -/
@[trust_claim] theorem chiSquare_add_one_eq_lintegral_sq {α : Type u} {space : Space α}
    {μ ν : Measure space} (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν)
    {r : α → ENNReal} (rMeas : ENNRealMeasurable space r)
    (isDensity : Measure.IsDensity μ ν r) :
    ENNReal.add (chiSquare μ ν) ENNReal.one =
      lintegral ν (fun x => ENNReal.mul (r x) (r x)) := by
  have rFinite : ν.AE (fun x => r x ≠ ENNReal.top) :=
    Measure.finite_ae_of_density rMeas isDensity hμ.to_finite.univ_finite
  have pointwise : ν.AEEq
      (fun x => ENNReal.add (chiSquareIntegrand (r x)) (ENNReal.add (r x) (r x)))
      (fun x => ENNReal.add (ENNReal.mul (r x) (r x)) ENNReal.one) := by
    refine rFinite.mono fun x hxFin => ?_
    dsimp only
    cases hrx : r x with
    | top => exact False.elim (hxFin hrx)
    | finite v =>
        show ENNReal.add (ENNReal.ofReal (mul (sub v.toReal one) (sub v.toReal one)))
            (ENNReal.add (ENNReal.finite v) (ENNReal.finite v)) =
          ENNReal.add (ENNReal.mul (ENNReal.finite v) (ENNReal.finite v)) ENNReal.one
        have ofV : ENNReal.ofReal v.toReal = ENNReal.finite v := ENNReal.ofReal_toReal_finite v
        have hv : le zero v.toReal := v.property
        rw [← ofV, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add hv hv,
          ← ENNReal.ofReal_add (mul_self_nonnegative _) (add_nonnegative hv hv),
          ← ofReal_mul hv hv,
          ← ENNReal.ofReal_add (mul_nonnegative hv hv) one_positive.1]
        apply congrArg ENNReal.ofReal
        real_grind
  have integrated := lintegral_congr_ae pointwise
  rw [lintegral_add ν (chiSquareIntegrand_comp_measurable rMeas) (rMeas.add rMeas),
    lintegral_add ν rMeas rMeas,
    lintegral_add ν (rMeas.mul rMeas) (ENNRealMeasurable.constant space ENNReal.one),
    lintegral_const, hν.univ_eq_one, ENNReal.mul_one,
    ← chiSquare_eq_lintegral_of_isDensity hμ.to_finite hν.to_finite rMeas isDensity] at integrated
  have rTotal : lintegral ν r = ENNReal.one := by
    have h := isDensity.apply space.univ
    rw [ν.restrict_univ, hμ.univ_eq_one] at h
    exact h.symm
  rw [rTotal, ← ENNReal.add_assoc] at integrated
  exact ENNReal.add_right_cancel_of_finite (factor := ENNReal.one) True.intro integrated

/-- Exact connection between `SecondMoment` and Pearson `χ²`: for deterministic
importance sampling from `proposal` targeting `target = proposal.withDensity density`
with positive finite mass `Z`,
`χ²(posterior ‖ proposal) = σ(1) / Z² - 1` (equivalently
`Z² · (χ²(posterior ‖ proposal) + 1) = σ(1)`). -/
@[trust_claim] theorem chiSquare_eq_secondMoment {α : Type u} {space : Space α}
    {target proposal : Measure space} (hProp : Measure.IsProbability proposal)
    {density : α → NNReal} (densityMeas : MeasurableMap space nonnegativeBorel density)
    (exact : target = proposal.withDensity (fun x => ENNReal.finite (density x)))
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero) (massEq : target Set.univ = ENNReal.finite Z) :
    chiSquare (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero))
        proposal =
      ENNReal.sub
        (ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (NNReal.mul Z Z)))
          (secondMoment (proposal.map (fun x => (x, density x))
            (Space.pair_measurable (MeasurableMap.identity space) densityMeas)) Set.univ))
        ENNReal.one := by
  let normCert := Measure.IsNormalizable.of_finite_mass massEq ZNeZero
  let posterior := Measure.normalize target normCert
  have postProb : Measure.IsProbability posterior := Measure.normalize_isProbability target normCert
  let ratio : α → NNReal := fun x => NNReal.div (density x) Z
  have ratioMeas : MeasurableMap space nonnegativeBorel ratio := by
    let invZ := NNReal.div NNReal.one Z
    have eqMul : ratio = fun x => NNReal.mul (density x) invZ := by
      funext x
      apply NNReal.ext
      dsimp only [ratio, invZ]
      rw [NNReal.toReal_div, NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one,
        div_eq_mul_inverse, div_eq_mul_inverse, one_mul]
    rw [eqMul]
    have prodMeas : MeasurableMap space nonnegativeBorel (fun x => NNReal.mul (density x) invZ) :=
      weight_mul_measurable densityMeas (MeasurableMap.constant space nonnegativeBorel invZ)
    exact fun {set} => prodMeas
  have postDensity : Measure.IsDensity posterior proposal (fun x => ENNReal.finite (ratio x)) := by
    rw [Measure.IsDensity]
    apply Measure.ext
    intro E hE
    have hNorm : posterior = Measure.smul (ENNReal.finite (NNReal.div NNReal.one Z)) target :=
      Measure.normalize_eq_of_total_eq target normCert massEq
    rw [hNorm, Measure.smul_apply_measurable _ _ hE, Measure.withDensity_apply proposal _ hE,
      exact, Measure.withDensity_apply proposal _ hE,
      ← lintegral_smul (proposal.restrict E) (ENNReal.finite (NNReal.div NNReal.one Z))
        (finite_weight_measurable densityMeas)]
    apply lintegral_congr
    intro x
    rw [ENNReal.finite_mul_finite]
    apply congrArg ENNReal.finite
    apply NNReal.ext
    dsimp only [ratio]
    rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_one,
      div_eq_mul_inverse, div_eq_mul_inverse, one_mul, mul_comm]
  have addOne := chiSquare_add_one_eq_lintegral_sq postProb hProp
    (finite_weight_measurable ratioMeas) postDensity
  have smMass : secondMoment (proposal.map (fun x => (x, density x))
        (Space.pair_measurable (MeasurableMap.identity space) densityMeas)) Set.univ =
      lintegral proposal (fun x => ENNReal.finite (NNReal.mul (density x) (density x))) := by
    rw [secondMoment_importance proposal densityMeas,
      Measure.withDensity_apply proposal _ space.univ, proposal.restrict_univ]
  have scaledEq : ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (NNReal.mul Z Z)))
      (secondMoment (proposal.map (fun x => (x, density x))
        (Space.pair_measurable (MeasurableMap.identity space) densityMeas)) Set.univ) =
      lintegral proposal (fun x => ENNReal.mul (ENNReal.finite (ratio x)) (ENNReal.finite (ratio x))) := by
    rw [smMass, ← lintegral_smul proposal _
      (finite_weight_measurable (weight_mul_measurable densityMeas densityMeas))]
    apply lintegral_congr
    intro x
    rw [ENNReal.finite_mul_finite, ENNReal.finite_mul_finite]
    apply congrArg ENNReal.finite
    apply NNReal.ext
    have ZPos : lt zero Z.toReal := ⟨Z.property, fun h => ZNeZero (NNReal.ext (le_antisymm h Z.property))⟩
    have ZNe : Z.toReal ≠ zero := (positive_iff_nonnegative_and_nonzero.mp ZPos).2
    have invMul : inverse (mul Z.toReal Z.toReal) = mul (inverse Z.toReal) (inverse Z.toReal) := by
      have zzNe : mul Z.toReal Z.toReal ≠ zero :=
        (positive_iff_nonnegative_and_nonzero.mp (mul_positive ZPos ZPos)).2
      apply mul_right_cancel_of_nonzero (factor := mul Z.toReal Z.toReal) zzNe
      rw [inverse_mul_cancel zzNe]
      symm
      calc
        mul (mul (inverse Z.toReal) (inverse Z.toReal)) (mul Z.toReal Z.toReal) =
            mul (inverse Z.toReal) (mul (mul (inverse Z.toReal) Z.toReal) Z.toReal) := by real_grind
        _ = one := by rw [inverse_mul_cancel ZNe, one_mul, inverse_mul_cancel ZNe]
    dsimp only [ratio]
    rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one, NNReal.toReal_mul,
      NNReal.toReal_mul, NNReal.toReal_mul, NNReal.toReal_div,
      div_eq_mul_inverse, one_mul, invMul]
    real_grind
  rw [scaledEq, ← addOne, ENNReal.add_sub_cancel_right (right := ENNReal.one) True.intro]

/-- Randomized importance-weighting upper bound on Pearson `χ²`: replacing an
exact density with an unbiased `DensityEstimate` kernel `est` can only increase
`σ(1) / Z² - 1`. -/
@[trust_claim] theorem chiSquare_le_secondMoment_of_unbiased {α : Type u} {space : Space α}
    {target proposal : Measure space} (hProp : Measure.IsProbability proposal)
    {density : α → NNReal} (densityMeas : MeasurableMap space nonnegativeBorel density)
    (exact : target = proposal.withDensity (fun x => ENNReal.finite (density x)))
    {Z : NNReal} (ZNeZero : Z ≠ NNReal.zero) (massEq : target Set.univ = ENNReal.finite Z)
    {est : Kernel space nonnegativeBorel}
    (unbiased : UnbiasedEstimate (fun x => ENNReal.finite (density x)) est) :
    ENNReal.le
      (chiSquare (Measure.normalize target (Measure.IsNormalizable.of_finite_mass massEq ZNeZero)) proposal)
      (ENNReal.sub
        (ENNReal.mul (ENNReal.finite (NNReal.div NNReal.one (NNReal.mul Z Z)))
          (secondMoment (proposal.semiproduct est (Kernel.IsSFinite.ofMarkov unbiased.probability)) Set.univ))
        ENNReal.one) := by
  rw [chiSquare_eq_secondMoment hProp densityMeas exact ZNeZero massEq]
  have mono := UnbiasedEstimate.secondMoment_le proposal densityMeas unbiased
    (ENNRealMeasurable.constant space ENNReal.one)
  rw [lintegral_const, ENNReal.one_mul, lintegral_const, ENNReal.one_mul] at mono
  exact ENNReal.sub_le_iff_le_add.mpr
    (ENNReal.le_trans
      (ENNReal.mul_le_mul_left mono (ENNReal.finite (NNReal.div NNReal.one (NNReal.mul Z Z))))
      (ENNReal.le_sub_add _ _))

end

end Probability.Measure.Divergence
