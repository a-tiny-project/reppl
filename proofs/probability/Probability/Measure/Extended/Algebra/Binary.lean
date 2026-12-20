module

public import Probability.Measure.Extended.Algebra.Fixed

set_option autoImplicit false

/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Yury Kudryashov

Adapted from Mathlib/MeasureTheory/Constructions/BorelSpace/Real.lean at
commit 15fe1e4eb92a37c66db923a0fa96596d7b504a35.

Probability lifts finite-section measurability through canonical rational
approximations. This avoids a product-topology dependency.
-/

namespace Probability.Measure

open Probability.Real

universe u

namespace ENNRealMeasurable

variable {α : Type u} {source : Space α}
  {function left right : α → ENNReal}

public theorem mul
    (leftMeasurable : ENNRealMeasurable source left)
    (rightMeasurable : ENNRealMeasurable source right) :
    ENNRealMeasurable source
      (fun value => ENNReal.mul (left value) (right value)) :=
  of_fixed_sections (operation := ENNReal.mul) leftMeasurable (fun constant => const_mul constant rightMeasurable)
    (approximation_recovery ENNReal.mul_comm ENNReal.mul_iSup)

/-- Extended-nonnegative subtraction preserves measurability without finiteness
hypotheses. -/
public theorem sub
    (leftMeasurable : ENNRealMeasurable source left)
    (rightMeasurable : ENNRealMeasurable source right) :
    ENNRealMeasurable source (fun input => ENNReal.sub (left input) (right input)) := by
  intro threshold
  have comparison := ENNRealMeasurable.lt_set
    (ENNRealMeasurable.add (ENNRealMeasurable.constant source threshold) rightMeasurable)
    leftMeasurable
  have same : Set.preimage (fun input => ENNReal.sub (left input) (right input))
      (ennrealIoi threshold) =
      (fun input => ENNReal.lt (ENNReal.add threshold (right input)) (left input)) :=
    Set.ext fun _ => ENNReal.lt_sub_iff_add_lt
  rw [same]
  exact comparison

public theorem min
    (leftMeasurable : ENNRealMeasurable source left)
    (rightMeasurable : ENNRealMeasurable source right) :
    ENNRealMeasurable source
      (fun value => ENNReal.min (left value) (right value)) := by
  let included : Set α := fun value =>
    ENNReal.le (left value) (right value)
  have includedMeasurable := le_set leftMeasurable rightMeasurable
  have selected := piecewise includedMeasurable
    leftMeasurable rightMeasurable
  have equal : (fun value : α => ENNReal.min (left value) (right value)) =
      ennrealPiecewise included left right := by
    classical
    funext value
    by_cases leftRight : ENNReal.le (left value) (right value)
    · rw [ENNReal.min_eq_left leftRight]
      simp [ennrealPiecewise, included, leftRight]
    · have rightLeft := Or.resolve_left
        (ENNReal.le_total (left value) (right value)) leftRight
      rw [ENNReal.min_eq_right rightLeft]
      simp [ennrealPiecewise, included, leftRight]
  rw [equal]
  exact selected

end ENNRealMeasurable

end Probability.Measure
