module

public import Probability.Measure.TestBound
public import Probability.Measure.Convergence
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure

open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure.Real

universe u

variable {α : Type u} {X : Space α} {μ ν : Measure X}
  {a b ε : Carrier} {f : α → Carrier}

@[trust_claim] theorem within_ofReal_iff (ha : le zero a) (hb : le zero b) (he : le zero ε) :
    ENNReal.Within (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal ε) ↔
      le (Analysis.Real.abs (sub a b)) ε := by
  rw [Analysis.Real.abs_le]
  constructor
  · rintro ⟨l, r⟩
    rw [← ENNReal.ofReal_add he hb, ENNReal.ofReal_le_ofReal_iff ha (add_nonnegative he hb)] at l
    rw [← ENNReal.ofReal_add he ha, ENNReal.ofReal_le_ofReal_iff hb (add_nonnegative he ha)] at r
    real_grind
  · rintro ⟨l, r⟩
    constructor
    · rw [← ENNReal.ofReal_add he hb]
      exact ENNReal.ofReal_monotone (by real_grind)
    · rw [← ENNReal.ofReal_add he ha]
      exact ENNReal.ofReal_monotone (by real_grind)

@[trust_claim] theorem TestBound.ofReal_iff (nonnegative : ∀ x, le zero (f x))
    (left : HasRealIntegral μ f a) (right : HasRealIntegral ν f b) (he : le zero ε) :
    TestBound μ ν (fun x => ENNReal.ofReal (f x)) (ENNReal.ofReal ε) ↔
      le (Analysis.Real.abs (sub a b)) ε := by
  unfold TestBound
  rw [left.lintegral_ofReal nonnegative, right.lintegral_ofReal nonnegative]
  exact within_ofReal_iff (left.value_nonnegative nonnegative) (right.value_nonnegative nonnegative) he

@[trust_claim] theorem TestBound.signed {δ : Carrier} (left : HasRealIntegral μ f a)
    (he : le zero ε) (hd : le zero δ)
    (positive : TestBound μ ν (fun x => ENNReal.ofReal (f x)) (ENNReal.ofReal ε))
    (negative : TestBound μ ν (fun x => ENNReal.ofReal (neg (f x))) (ENNReal.ofReal δ)) :
    ∃ b, HasRealIntegral ν f b ∧
      le (Analysis.Real.abs (sub a b)) (Construction.Dedekind.add ε δ) := by
  obtain ⟨mf, p, q, hp, hq, rfl⟩ := hasRealIntegral_iff_parts.mp left
  unfold TestBound at positive negative
  rw [hp] at positive
  rw [hq] at negative
  obtain ⟨s, hs⟩ := ENNReal.exists_finite_of_finite
    (positive.finite_right trivial (ENNReal.ofReal_finite _))
  obtain ⟨t, ht⟩ := ENNReal.exists_finite_of_finite
    (negative.finite_right trivial (ENNReal.ofReal_finite _))
  refine ⟨sub s.toReal t.toReal, hasRealIntegral_iff_parts.mpr ⟨mf, s, t, hs, ht, rfl⟩, ?_⟩
  have pos := (within_ofReal_iff p.property s.property he).mp (by
    rw [hs] at positive
    rw [ENNReal.ofReal_of_nonnegative p.property, ENNReal.ofReal_of_nonnegative s.property]
    exact positive)
  have negated := (within_ofReal_iff q.property t.property hd).mp (by
    rw [ht] at negative
    rw [ENNReal.ofReal_of_nonnegative q.property, ENNReal.ofReal_of_nonnegative t.property]
    exact negative)
  rw [Analysis.Real.abs_le] at pos negated ⊢
  change le (neg (Construction.Dedekind.add ε δ)) (sub (sub p.val q.val) (sub s.val t.val)) ∧
    le (sub (sub p.val q.val) (sub s.val t.val)) (Construction.Dedekind.add ε δ)
  real_grind

@[trust_claim] theorem meanSquare_le_of_within {variance : Carrier}
    (probability : μ.IsProbability) (mean : HasRealIntegral μ f a)
    (spread : HasRealIntegral μ (fun x => mul (sub (f x) a) (sub (f x) a)) variance)
    (ha : le zero a) (hb : le zero b) (he : le zero ε)
    (bias : ENNReal.Within (ENNReal.ofReal b) (ENNReal.ofReal a) (ENNReal.ofReal ε)) :
    ENNReal.le (meanSquare μ f b)
      (ENNReal.add (ENNReal.ofReal variance) (ENNReal.ofReal (mul ε ε))) := by
  rw [meanSquare_split probability mean spread]
  exact ENNReal.add_le_add_left (ENNReal.ofReal_monotone
    (Analysis.Real.mul_self_le_of_abs_le ((within_ofReal_iff ha hb he).mp bias.symm))) _

end Probability.Measure
