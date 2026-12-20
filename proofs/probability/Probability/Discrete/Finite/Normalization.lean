module

public import Probability.Discrete.Finite.PMF

@[expose] public section

namespace Probability.Discrete

universe u v

namespace FiniteMeasure

private theorem left_zero {a b : NNRat} (h : a + b = 0) : a = 0 := by
  apply NNRat.ext
  apply Rat.le_antisymm _ a.nonnegative
  have le : a.val + 0 ≤ a.val + b.val := Rat.add_le_add_left.mpr b.nonnegative
  simpa only [Rat.add_zero, ← NNRat.val_add, h, NNRat.val_zero] using le

theorem integral_of_total_zero {α : Type u} (measure : FiniteMeasure α)
    (zero : measure.total = 0) (integrand : α → NNRat) : measure.integral integrand = 0 := by
  rcases measure with ⟨weights⟩
  change totalWeights weights = 0 at zero
  change integralWeights integrand weights = 0
  induction weights with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨point,weight⟩
    rw [totalWeights] at zero
    have absent := left_zero zero
    rw [absent, NNRat.zero_add] at zero
    rw [integralWeights, absent, NNRat.zero_mul, NNRat.zero_add, ih zero]

end FiniteMeasure

namespace FinitePMF

open FiniteMeasure

variable {α : Type u} {β : Type v}

theorem weighted_normalize (measure : FiniteMeasure α) (live : measure.total ≠ 0)
    (integrand : α → NNRat) :
    measure.total * (normalize measure live).measure.integral integrand =
      measure.integral integrand := by
  rw [normalize, integral_scale, ← NNRat.mul_assoc, NNRat.mul_inverse_self, NNRat.one_mul]

@[macro_inline] def normalizeD (measure : FiniteMeasure α) (otherwise : FinitePMF α) :
    FinitePMF α :=
  (normalize? measure).getD otherwise

theorem weighted_normalizeD (measure : FiniteMeasure α) (otherwise : FinitePMF α)
    (integrand : α → NNRat) :
    measure.total * (normalizeD measure otherwise).measure.integral integrand =
      measure.integral integrand := by
  by_cases h : measure.total = 0
  · rw [h, NNRat.zero_mul, integral_of_total_zero measure h]
  · simpa only [normalizeD, normalize?, dite_eq_right h, Option.getD_some] using
      weighted_normalize measure h integrand

def conditional (measure : FiniteMeasure α) (kernel : α → FiniteMeasure β)
    (live : (measure.bind kernel).total ≠ 0) (otherwise : α → FinitePMF β) :
    FinitePMF (α × β) :=
  let marginal := measure.reweight fun x => (kernel x).total
  have positive : marginal.total ≠ 0 := by
    unfold marginal
    rwa [total_reweight, ← total_bind]
  (normalize marginal positive).bind fun x =>
    (normalizeD (kernel x) (otherwise x)).map (x,·)

theorem weighted_conditional (measure : FiniteMeasure α) (kernel : α → FiniteMeasure β)
    (live : (measure.bind kernel).total ≠ 0) (otherwise : α → FinitePMF β)
    (integrand : α × β → NNRat) :
    (measure.bind kernel).total *
        (conditional measure kernel live otherwise).measure.integral integrand =
      measure.integral fun x => (kernel x).integral fun y => integrand (x,y) := by
  have total : (measure.bind kernel).total =
      (measure.reweight fun x => (kernel x).total).total := by
    rw [total_reweight, total_bind]
  simp only [conditional, bind, map, integral_bind, integral_map]
  rw [total, weighted_normalize, integral_reweight]
  simp only [weighted_normalizeD]

end FinitePMF

end Probability.Discrete
