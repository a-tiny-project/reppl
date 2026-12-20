module

public import Probability.Real.Extended.Deficit
public import Probability.QuasiBorel.SFinite.Bind
import Probability.Measure.Integral.Lebesgue.Algebra

/-!
# Mass shortfall through a bind

A bound law loses at most what its source loses plus what its kernel loses,
weighted by the source's mass. The bounds are scaled by a finite factor so that
a caller carrying rational rows over a common denominator never divides: if
every fiber's scaled shortfall `s·(1 − m)` is at most `B`, the bind's scaled
shortfall is at most `s·(1 − μ) + μ·B`, where `μ` is the source's mass.
Subtraction is truncated, so neither bound needs any mass at most one. A bind's
mass is at most its source's when every fiber's is at most one.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

variable {domain codomain : Space realSource}

/-- A bound law's mass integrates its fibers' masses against the source. -/
theorem bind_univ (law : Law domain) (kernel : Hom domain (object codomain)) :
    (bind law kernel).val Set.univ =
      lintegral law.val (fun value => (kernel value).val Set.univ) := by
  have univMeasurable : codomain.toMeasurable.Measurable Set.univ := codomain.toMeasurable.univ
  rw [bind_val, Measure.bind_apply _ _ @univMeasurable]
  rfl

/-- A bound law has at most its source's mass when every fiber's mass is at
most one. -/
theorem bind_mass_le (law : Law domain) (kernel : Hom domain (object codomain))
    (fibers : ∀ value, ENNReal.le ((kernel value).val Set.univ) ENNReal.one) :
    ENNReal.le ((bind law kernel).val Set.univ) (law.val Set.univ) := by
  rw [bind_univ]
  refine ENNReal.le_trans (lintegral_mono _ fibers) ?_
  rw [lintegral_const, ENNReal.one_mul]
  exact ENNReal.le_refl _

/-- SHORTFALL. A bound law's scaled shortfall is at most its source's plus the
fibers' bound weighted by the source's mass. -/
theorem bind_shortfall (law : Law domain) (kernel : Hom domain (object codomain))
    {scale bound : ENNReal} (scaleFinite : ENNReal.Finite scale)
    (fibers : ∀ value, ENNReal.le
      (ENNReal.mul scale (ENNReal.sub ENNReal.one ((kernel value).val Set.univ))) bound) :
    ENNReal.le
      (ENNReal.mul scale (ENNReal.sub ENNReal.one ((bind law kernel).val Set.univ)))
      (ENNReal.add (ENNReal.mul scale (ENNReal.sub ENNReal.one (law.val Set.univ)))
        (ENNReal.mul (law.val Set.univ) bound)) := by
  let fiber := fun value => (kernel value).val Set.univ
  have univMeasurable : codomain.toMeasurable.Measurable Set.univ := codomain.toMeasurable.univ
  have fiberMeasurable : ENNRealMeasurable domain.toMeasurable fiber :=
    (toKernel kernel).measurable @univMeasurable
  -- Pointwise s ≤ B + s·m; integrate against the source.
  have integrated := lintegral_mono law.val fun value =>
    (ENNReal.scaled_sub_le_iff scaleFinite _ _).mp (fibers value)
  rw [lintegral_const,
    lintegral_add _ (ENNRealMeasurable.constant _ bound)
      (ENNRealMeasurable.const_mul scale fiberMeasurable),
    lintegral_const, lintegral_smul _ scale fiberMeasurable, ← bind_univ] at integrated
  -- s ≤ s·(1 − μ) + s·μ ≤ s·(1 − μ) + (B·μ + s·G).
  refine (ENNReal.scaled_sub_le_iff scaleFinite _ _).mpr ?_
  have split : ENNReal.le scale (ENNReal.add
      (ENNReal.mul scale (ENNReal.sub ENNReal.one (law.val Set.univ)))
      (ENNReal.mul scale (law.val Set.univ))) := by
    rw [← ENNReal.mul_add]
    conv => lhs; rw [← ENNReal.mul_one scale]
    exact ENNReal.mul_le_mul_left (ENNReal.le_sub_add _ _) scale
  refine ENNReal.le_trans split ?_
  refine ENNReal.le_trans (ENNReal.add_le_add_left integrated _) ?_
  rw [ENNReal.mul_comm bound, ENNReal.add_assoc]
  exact ENNReal.le_refl _

end

end Probability.QuasiBorel.SFinite
