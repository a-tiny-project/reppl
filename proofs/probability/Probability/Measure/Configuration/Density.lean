module

public import Probability.Measure.Configuration.Integral
public import Probability.Measure.Kernel.Density
import Probability.Measure.Integral.Density.Dirac
import Probability.Measure.Kernel.Product.Transport
import Probability.Measure.Kernel.RadonNikodym.Product

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure

open Probability.Real
open scoped Probability.Real.AC

universe u

variable {α : Type u} {element : Space α} {reference : Measure element} {weight : α → ENNReal}

noncomputable def Measure.SFinite.withDensity (finite : Measure.SFinite reference)
    (mw : ENNRealMeasurable element weight) : Measure.SFinite (reference.withDensity weight) :=
  ((Kernel.IsSFinite.const (Space.discrete Unit) finite).withDensity
    (fun _ x => weight x) (mw.comp (Space.second_measurable _ _))).measure ()

theorem Measure.listPower_withDensity (finite : Measure.SFinite reference)
    (mw : ENNRealMeasurable element weight) (n : Nat) :
    Measure.listPower (reference.withDensity weight) (finite.withDensity mw) n =
      (Measure.listPower reference finite n).withDensity
        (List.foldr (fun x rest => ENNReal.mul (weight x) rest) ENNReal.one) := by
  induction n with
  | zero =>
      rw [Measure.listPower_zero, Measure.listPower_zero, Measure.dirac_withDensity _ _ mw.foldr_mul,
        List.foldr_nil, Measure.one_smul]
  | succ n ih =>
      rw [Measure.listPower_succ, Measure.listPower_succ,
        Measure.prod_congr_right _ _ ((finite.listPower n).withDensity mw.foldr_mul) ih,
        Measure.prod_withDensity reference (Measure.listPower reference finite n)
          (Measure.listPowerWithFinite reference finite n).2 mw mw.foldr_mul,
        ← Measure.map_withDensity _ _ _ mw.foldr_mul]
      simp only [List.foldr_cons, ENNReal.mul_comm]

theorem configurationReference_withDensity (finite : Measure.SFinite reference)
    (mw : ENNRealMeasurable element weight) (coefficient : Nat → NNReal) :
    configurationReference (reference.withDensity weight) (finite.withDensity mw) coefficient =
      (configurationReference reference finite coefficient).withDensity
        (List.foldr (fun x rest => ENNReal.mul (weight x) rest) ENNReal.one) := by
  apply Measure.ext
  intro set measured
  rw [Measure.withDensity_apply _ _ measured, configurationReference, configurationReference,
    Measure.restrict_sum _ measured, lintegral_sum, Measure.sum_apply _ measured]
  apply ENNReal.tsum_congr
  intro n
  rw [Measure.listPower_withDensity finite mw, Measure.smul_apply_measurable _ _ measured,
    Measure.withDensity_apply _ _ measured, Measure.restrict_smul _ _ measured, lintegral_smul_measure]

theorem unordered_configurationReference_withDensity (finite : Measure.SFinite reference)
    (mw : ENNRealMeasurable element weight) (coefficient : Nat → NNReal) :
    (configurationReference (reference.withDensity weight) (finite.withDensity mw) coefficient).map
        unorder (unorder_quotient_map element).measurable =
      ((configurationReference reference finite coefficient).map unorder
        (unorder_quotient_map element).measurable).withDensity
        (fun items => Unordered.foldMap items weight ENNReal.mul ENNReal.one) := by
  rw [configurationReference_withDensity finite mw]
  exact Measure.map_withDensity _ _ _ (ENNRealMeasurable.of_unorder
    (read := fun items => Unordered.foldMap items weight ENNReal.mul ENNReal.one) mw.foldr_mul)

end Probability.Measure
