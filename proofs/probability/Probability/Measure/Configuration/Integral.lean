module

public import Probability.Measure.Configuration.Fold
public import Probability.Measure.Configuration.Reference
public import Probability.Real.Extended.Natural
public import Probability.Real.Extended.Power

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure

open Probability.Real
open scoped Probability.Real.AC

universe u v

variable {α : Type u} {β : Type v} {element : Space α} {other : Space β}

theorem lintegral_prod_mul (left : Measure element) (right : Measure other)
    (finite : Measure.SFinite right) {f : α → ENNReal} {g : β → ENNReal}
    (mf : ENNRealMeasurable element f) (mg : ENNRealMeasurable other g) :
    lintegral (Measure.prod left right finite) (fun p => ENNReal.mul (f p.1) (g p.2)) =
      ENNReal.mul (lintegral left f) (lintegral right g) := by
  rw [lintegral_prod _ _ _
    ((mf.comp (Space.first_measurable _ _)).mul (mg.comp (Space.second_measurable _ _)))]
  calc
    _ = lintegral left (fun x => ENNReal.mul (lintegral right g) (f x)) := by
      apply lintegral_congr
      intro x
      exact (lintegral_smul right (f x) mg).trans (ENNReal.mul_comm _ _)
    _ = _ := (lintegral_smul left _ mf).trans (ENNReal.mul_comm _ _)

namespace ENNRealMeasurable

theorem of_unorder {read : Unordered α → ENNReal}
    (measurable : ENNRealMeasurable (Space.list element) (fun xs => read (unorder xs))) :
    ENNRealMeasurable (Space.unordered element) read :=
  of_measurableMap
    ((unorder_quotient_map element).lift_measurable (function := read) measurable.measurableMap)

variable {f : α → ENNReal}

theorem foldr_mul (mf : ENNRealMeasurable element f) :
    ENNRealMeasurable (Space.list element)
      (List.foldr (fun x rest => ENNReal.mul (f x) rest) ENNReal.one) :=
  of_measurableMap (ListSpace.foldr_measurable
    ((mf.comp (Space.first_measurable _ _)).mul
      (identity.comp (Space.second_measurable _ _))).measurableMap _)

theorem foldr_add (mf : ENNRealMeasurable element f) :
    ENNRealMeasurable (Space.list element)
      (List.foldr (fun x rest => ENNReal.add (f x) rest) ENNReal.zero) :=
  of_measurableMap (ListSpace.foldr_measurable
    ((mf.comp (Space.first_measurable _ _)).add
      (identity.comp (Space.second_measurable _ _))).measurableMap _)

end ENNRealMeasurable

noncomputable def traverseIntegral (draw : α → Measure other) :
    List α → (List β → ENNReal) → ENNReal
  | [], f => f []
  | x :: xs, f => lintegral (draw x) (fun y => traverseIntegral draw xs (fun ys => f (y :: ys)))

theorem traverseIntegral_const {reference : Measure other} (finite : Measure.SFinite reference)
    (slots : List α) {test : List β → ENNReal} (mt : ENNRealMeasurable (Space.list other) test) :
    traverseIntegral (fun _ => reference) slots test =
      lintegral (Measure.listPower reference finite slots.length) test := by
  induction slots generalizing test with
  | nil =>
    rw [traverseIntegral, List.length_nil, Measure.listPower_zero, lintegral_dirac _ _ mt]
  | cons x xs ih =>
    rw [traverseIntegral, List.length_cons, Measure.listPower_succ, lintegral_map _ _ _ mt,
      lintegral_prod _ _ _ (mt.comp (ListSpace.cons_measurable _))]
    apply lintegral_congr
    intro y
    exact ih (mt.comp (MeasurableMap.comp (ListSpace.cons_measurable _)
      (Space.pair_measurable (MeasurableMap.constant _ _ y) (MeasurableMap.identity _))))

theorem traverseIntegral_product (draw : α → Measure other)
    {weight : β → ENNReal} (mw : ENNRealMeasurable other weight) (items : List α) :
    traverseIntegral draw items
        (List.foldr (fun y rest => ENNReal.mul (weight y) rest) ENNReal.one) =
      items.foldr (fun x rest => ENNReal.mul (lintegral (draw x) weight) rest) ENNReal.one := by
  let product := List.foldr (fun y rest => ENNReal.mul (weight y) rest) ENNReal.one
  let expected := List.foldr (fun x rest => ENNReal.mul (lintegral (draw x) weight) rest) ENNReal.one
  suffices ∀ c, traverseIntegral draw items (fun ys => ENNReal.mul c (product ys)) =
      ENNReal.mul c (expected items) by
    simpa only [ENNReal.one_mul] using this ENNReal.one
  induction items with
  | nil => intro c; rfl
  | cons x xs ih =>
    intro c
    have next (y : β) :
        traverseIntegral draw xs (fun ys => ENNReal.mul c (product (y :: ys))) =
          ENNReal.mul (ENNReal.mul c (expected xs)) (weight y) := by
      simp only [product, List.foldr_cons, ← ENNReal.mul_assoc]
      rw [ih]
      rw [ENNReal.mul_assoc, ENNReal.mul_comm (weight y), ← ENNReal.mul_assoc]
    rw [traverseIntegral]
    simp only [next]
    rw [lintegral_smul _ _ mw, ENNReal.mul_assoc, ENNReal.mul_comm (expected xs)]
    rfl

variable {reference : Measure element} {weight signal : α → ENNReal}

theorem lintegral_listPower_product (finite : Measure.SFinite reference)
    (mw : ENNRealMeasurable element weight) (n : Nat) :
    lintegral (Measure.listPower reference finite n)
        (List.foldr (fun x rest => ENNReal.mul (weight x) rest) ENNReal.one) =
      ENNReal.pow (lintegral reference weight) n := by
  induction n with
  | zero =>
      rw [Measure.listPower_zero, lintegral_dirac _ _ mw.foldr_mul]
      rfl
  | succ n ih =>
      rw [Measure.listPower_succ, lintegral_map _ _ _ mw.foldr_mul, ENNReal.pow_succ, ← ih]
      exact lintegral_prod_mul reference _ _ mw mw.foldr_mul

theorem lintegral_listPower_sum (finite : Measure.SFinite reference)
    (probability : Measure.IsProbability reference)
    (ms : ENNRealMeasurable element signal) (n : Nat) :
    lintegral (Measure.listPower reference finite n)
        (List.foldr (fun x rest => ENNReal.add (signal x) rest) ENNReal.zero) =
      ENNReal.mul (ENNReal.natural n) (lintegral reference signal) := by
  induction n with
  | zero =>
      rw [Measure.listPower_zero, lintegral_dirac _ _ ms.foldr_add,
        ENNReal.natural_zero, ENNReal.zero_mul]
      rfl
  | succ n ih =>
      let total := List.foldr (fun x rest => ENNReal.add (signal x) rest) ENNReal.zero
      have split : ∀ x, lintegral (Measure.listPower reference finite n)
          (fun xs => total (x :: xs)) =
            ENNReal.add (signal x) (ENNReal.mul (ENNReal.natural n) (lintegral reference signal)) := by
        intro x
        unfold total
        simp only [List.foldr_cons]
        rw [lintegral_add _ (ENNRealMeasurable.constant _ _) ms.foldr_add, lintegral_const,
          (probability.listPower finite n).univ_eq_one, ENNReal.mul_one, ih]
      rw [Measure.listPower_succ, lintegral_map _ _ _ ms.foldr_add,
        lintegral_prod _ _ _ (ms.foldr_add.comp (ListSpace.cons_measurable _))]
      change lintegral reference (fun x =>
        lintegral (Measure.listPower reference finite n) (fun xs => total (x :: xs))) = _
      simp only [split]
      rw [lintegral_add _ ms (ENNRealMeasurable.constant _ _), lintegral_const,
        probability.univ_eq_one, ENNReal.mul_one, ENNReal.natural_add, ENNReal.natural_one,
        ENNReal.mul_comm (ENNReal.add _ _), ENNReal.mul_add, ENNReal.mul_one,
        ENNReal.mul_comm _ (ENNReal.natural n), ENNReal.add_comm]

theorem lintegral_unordered_configurationReference (finite : Measure.SFinite reference)
    (coefficient : Nat → NNReal) (read : Unordered α → ENNReal)
    (measurable : ENNRealMeasurable (Space.list element) (fun xs => read (unorder xs))) :
    lintegral ((configurationReference reference finite coefficient).map unorder
        (unorder_quotient_map element).measurable) read =
      ENNReal.tsum (fun n => ENNReal.mul (ENNReal.finite (coefficient n))
        (lintegral (Measure.listPower reference finite n) (fun xs => read (unorder xs)))) := by
  rw [lintegral_map _ _ _ (ENNRealMeasurable.of_unorder measurable), configurationReference,
    lintegral_sum_measure]
  apply ENNReal.tsum_congr
  intro n
  rw [lintegral_smul_measure]

theorem lintegral_configurationReference_product (finite : Measure.SFinite reference)
    (coefficient : Nat → NNReal) (mw : ENNRealMeasurable element weight) :
    lintegral ((configurationReference reference finite coefficient).map unorder
        (unorder_quotient_map element).measurable)
        (fun items => Unordered.foldMap items weight ENNReal.mul ENNReal.one) =
      ENNReal.tsum (fun n => ENNReal.mul (ENNReal.finite (coefficient n))
        (ENNReal.pow (lintegral reference weight) n)) := by
  refine (lintegral_unordered_configurationReference finite coefficient
    (fun items => Unordered.foldMap items weight ENNReal.mul ENNReal.one) mw.foldr_mul).trans ?_
  apply ENNReal.tsum_congr
  intro n
  exact congrArg (ENNReal.mul _) (lintegral_listPower_product finite mw n)

theorem lintegral_configurationReference_sum (finite : Measure.SFinite reference)
    (probability : Measure.IsProbability reference)
    (coefficient : Nat → NNReal) (ms : ENNRealMeasurable element signal) :
    lintegral ((configurationReference reference finite coefficient).map unorder
        (unorder_quotient_map element).measurable)
        (fun items => Unordered.foldMap items signal ENNReal.add ENNReal.zero) =
      ENNReal.tsum (fun n => ENNReal.mul (ENNReal.finite (coefficient n))
        (ENNReal.mul (ENNReal.natural n) (lintegral reference signal))) := by
  refine (lintegral_unordered_configurationReference finite coefficient
    (fun items => Unordered.foldMap items signal ENNReal.add ENNReal.zero) ms.foldr_add).trans ?_
  apply ENNReal.tsum_congr
  intro n
  exact congrArg (ENNReal.mul _) (lintegral_listPower_sum finite probability ms n)

end Probability.Measure
