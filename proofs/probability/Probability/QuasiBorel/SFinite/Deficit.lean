module

public import Probability.QuasiBorel.SFinite.Shortfall
public import Probability.QuasiBorel.SFinite.Mass
public import Probability.Measure.Extended.Algebra.Binary
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

@[trust_claim] theorem product_deficit_le {first second : ENNReal}
    (firstBound : ENNReal.le first ENNReal.one) :
    ENNReal.le (ENNReal.sub ENNReal.one (ENNReal.mul first second))
      (ENNReal.add (ENNReal.sub ENNReal.one first) (ENNReal.sub ENNReal.one second)) := by
  apply ENNReal.sub_le_iff_le_add.mpr
  have split := ENNReal.mul_le_mul_left (ENNReal.le_sub_add ENNReal.one second) first
  rw [ENNReal.mul_one, ENNReal.mul_add] at split
  have scaled := ENNReal.mul_le_mul_right firstBound (ENNReal.sub ENNReal.one second)
  rw [ENNReal.one_mul] at scaled
  have secondBound := ENNReal.le_trans split (ENNReal.add_le_add_right scaled (ENNReal.mul first second))
  have total := ENNReal.le_trans (ENNReal.le_sub_add ENNReal.one first)
    (ENNReal.add_le_add_left secondBound (ENNReal.sub ENNReal.one first))
  simpa only [ENNReal.add_assoc] using total

@[trust_claim] theorem bind_deficit_le_integral {domain codomain : Space realSource}
    (law : Law domain) (normalized : Measure.IsProbability law.val)
    (kernel : Hom domain (object codomain)) :
    ENNReal.le (ENNReal.sub ENNReal.one (mass codomain (bind law kernel)))
      (lintegral law.val (fun value => ENNReal.sub ENNReal.one (mass codomain (kernel value)))) := by
  apply ENNReal.sub_le_iff_le_add.mpr
  have kernelMeasurable : ENNRealMeasurable domain.toMeasurable
      (fun value => mass codomain (kernel value)) := weight_measurable (Hom.comp (mass codomain) kernel)
  have deficitMeasurable := (ENNRealMeasurable.constant domain.toMeasurable ENNReal.one).sub kernelMeasurable
  have integrated := lintegral_mono law.val fun value =>
    ENNReal.le_sub_add ENNReal.one (mass codomain (kernel value))
  rw [lintegral_const, normalized.univ_eq_one, ENNReal.one_mul,
    lintegral_add law.val deficitMeasurable kernelMeasurable] at integrated
  change ENNReal.le _ (ENNReal.add _ ((bind law kernel).val Set.univ))
  rw [bind_univ]
  exact integrated

end Probability.QuasiBorel.SFinite
