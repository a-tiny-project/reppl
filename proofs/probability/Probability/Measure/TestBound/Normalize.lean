module

public import Probability.Measure.TestBound
public import Probability.Measure.Normalization
public import Probability.Measure.Integral.Lebesgue.Measure
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.TestBound

open Probability.Real (ENNReal)

universe u

variable {α : Type u} {X : Space α} {μ ν : Measure X} {f g : α → ENNReal} {ε δ : ENNReal}

private theorem reconstruct (defined : μ.IsNormalizable) (f : α → ENNReal) :
    ENNReal.mul (μ Set.univ) (lintegral (μ.normalize defined) f) = lintegral μ f := by
  rw [← lintegral_smul_measure, Measure.smul_normalize]

@[trust_claim] theorem normalizable_of_mass (finite : μ.IsFinite)
    (mass : ENNReal.Within (μ Set.univ) (ν Set.univ) δ)
    (small : ENNReal.lt δ (μ Set.univ)) : ν.IsNormalizable where
  finite := ⟨ENNReal.finite_of_le mass.right
    (ENNReal.add_finite (ENNReal.finite_of_le small.1 finite.univ_finite) finite.univ_finite)⟩
  nonzero := by
    intro vanished
    have left := mass.left
    rw [vanished, ENNReal.add_zero] at left
    exact small.2 left

@[trust_claim] theorem normalized_integral_iff (defined : μ.IsNormalizable) (value : ENNReal) :
    lintegral (μ.normalize defined) f = value ↔
      lintegral μ f = ENNReal.mul value (μ Set.univ) := by
  rw [← reconstruct defined, ENNReal.mul_comm]
  exact ⟨fun h => h ▸ rfl, ENNReal.mul_right_cancel_of_finite defined.finite.univ_finite
    (ENNReal.zero_lt_iff_ne_zero.mpr defined.nonzero)⟩

@[trust_claim] theorem normalize {cap error : ENNReal}
    (source : μ.IsNormalizable) (approx : ν.IsNormalizable)
    (numerator : TestBound μ ν f ε) (mass : ENNReal.Within (μ Set.univ) (ν Set.univ) δ)
    (bounded : ENNReal.le (lintegral (ν.normalize approx) f) cap)
    (budget : ENNReal.le (ENNReal.add ε (ENNReal.mul cap δ)) (ENNReal.mul (μ Set.univ) error)) :
    TestBound (μ.normalize source) (ν.normalize approx) f error := by
  apply ENNReal.Within.unscale source.finite.univ_finite
    (ENNReal.zero_lt_iff_ne_zero.mpr source.nonzero)
  rw [reconstruct source]
  have rescale := (mass.symm.scale (lintegral (ν.normalize approx) f)).mono
    (ENNReal.mul_le_mul_right bounded δ)
  rw [ENNReal.mul_comm _ (ν Set.univ), reconstruct approx, ENNReal.mul_comm _ (μ Set.univ)] at rescale
  exact (numerator.trans rescale).mono budget

@[trust_claim] theorem posterior {cap error : ENNReal}
    (source : (μ.withDensity g).IsNormalizable) (approx : (ν.withDensity g).IsNormalizable)
    (mg : ENNRealMeasurable X g) (mf : ENNRealMeasurable X f)
    (numerator : TestBound μ ν (fun x => ENNReal.mul (g x) (f x)) ε)
    (mass : TestBound μ ν g δ) (bounded : ∀ x, ENNReal.le (f x) cap)
    (budget : ENNReal.le (ENNReal.add ε (ENNReal.mul cap δ)) (ENNReal.mul (lintegral μ g) error)) :
    TestBound ((μ.withDensity g).normalize source) ((ν.withDensity g).normalize approx) f error := by
  apply normalize source approx ((score mg mf).mpr numerator) (evidence.mpr mass) (cap := cap)
  · refine ENNReal.le_trans (lintegral_mono _ bounded) ?_
    rw [lintegral_const, (Measure.normalize_isProbability _ approx).univ_eq_one, ENNReal.mul_one]
    exact ENNReal.le_refl _
  · rw [Measure.withDensity_apply _ _ X.univ, Measure.restrict_univ]
    exact budget

end Probability.Measure.TestBound
