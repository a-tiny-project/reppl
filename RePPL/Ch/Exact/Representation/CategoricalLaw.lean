module

public import RePPL.Ch.Exact.Table.Categorical
public import RePPL.Ch.Exact.Representation
public import RePPL.Ch.Carrier.Lanes
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.CategoricalLaw

open RePPL.Ch.Carrier.Lanes RePPL.Ch.Syntax
open Probability.Measure Probability.Real Probability.Real.Construction Probability.Analysis
open Probability.Inference

variable {count : Nat}

private theorem rows_total (weights : Type.Shape.Index [count] → Term.NNTerm) :
    (lanes : List (Type.Shape.Index [count])) →
      (Table.mk (lanes.map fun lane => (lane, weights lane))).total.denote =
        NNReal.additiveLaws.listSum (lanes.map fun lane => (weights lane).denote)
  | [] => Term.NNTerm.denote_zero
  | lane :: lanes => by
      change (Term.NNTerm.add (weights lane)
          (Table.mk (lanes.map fun lane => (lane, weights lane))).total).denote = _
      rw [Term.NNTerm.denote_add, rows_total weights lanes]
      rfl

private theorem rows_smul (weights : Type.Shape.Index [count] → Term.NNTerm) (factor : NNReal) :
    (lanes : List (Type.Shape.Index [count])) →
      Measure.smul (ENNReal.finite factor)
          ((Table.mk (lanes.map fun lane => (lane, weights lane))).toMeasure
            (Space.discrete (Type.Shape.Index [count]))) =
        Measure.listSum (lanes.map fun lane =>
          Measure.smul (ENNReal.finite (NNReal.mul factor (weights lane).denote))
            (Measure.dirac (Space.discrete (Type.Shape.Index [count])) lane))
  | [] => by
      change Measure.smul _ (Measure.zero _) = Measure.zero _
      apply Measure.ext
      intro set measurable
      rw [Measure.smul_apply_measurable _ _ measurable, Measure.zero_apply, ENNReal.mul_zero]
  | lane :: lanes => by
      change Measure.smul _ (Measure.add (Measure.smul _ (Measure.dirac _ lane))
          ((Table.mk (lanes.map fun lane => (lane, weights lane))).toMeasure
            (Space.discrete (Type.Shape.Index [count])))) =
        Measure.add (Measure.smul _ (Measure.dirac _ lane)) (Measure.listSum _)
      rw [Measure.smul_add, Measure.smul_smul, rows_smul weights factor lanes,
        ENNReal.finite_mul_finite]

private theorem one_div_mul (total weight : NNReal) :
    NNReal.mul (NNReal.div NNReal.one total) weight = NNReal.div weight total := by
  apply NNReal.ext
  rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_one,
    Dedekind.div_eq_mul_inverse, Dedekind.div_eq_mul_inverse, Dedekind.one_mul, Dedekind.mul_comm]

theorem laneRows_divide_total (weights : Type.Shape.Index [count] → Term.NNTerm)
    (positive : Dedekind.lt Dedekind.zero
      (Table.Categorical.laneRows count weights).total.val.denote) :
    ((Table.Categorical.laneRows count weights).divide
          ⟨(Table.Categorical.laneRows count weights).total.val, positive⟩).toMeasure
        (Space.discrete (Type.Shape.Index [count])) =
      categorical (Type.Shape.enumerate [count]) fun lane => (weights lane).denote := by
  rw [Table.toMeasure_divide]
  refine (rows_smul weights _ (Type.Shape.enumerate [count])).trans ?_
  unfold categorical categoricalShare
  rw [← rows_total weights (Type.Shape.enumerate [count])]
  refine congrArg Measure.listSum (List.map_congr_left fun lane _ => ?_)
  rw [one_div_mul]
  rfl

private theorem rows_toMeasure (weights : Type.Shape.Index [count] → Term.NNTerm) :
    (lanes : List (Type.Shape.Index [count])) →
      (Table.mk (lanes.map fun lane => (lane, weights lane))).toMeasure
          (Space.discrete (Type.Shape.Index [count])) =
        Measure.listSum (lanes.map fun lane =>
          Measure.smul (ENNReal.finite (weights lane).denote)
            (Measure.dirac (Space.discrete (Type.Shape.Index [count])) lane))
  | [] => rfl
  | _ :: lanes => congrArg (Measure.add _) (rows_toMeasure weights lanes)

private theorem ones_listSum :
    (lanes : List (Type.Shape.Index [count])) →
      NNReal.additiveLaws.listSum (lanes.map fun _ => NNReal.one) =
        NNReal.ofRat (lanes.length : Rat) Rat.natCast_nonneg
  | [] => (NNReal.ofRat_congr (by simp)).trans NNReal.ofRat_zero |>.symm
  | _ :: lanes => by
      change NNReal.add NNReal.one (NNReal.additiveLaws.listSum (lanes.map fun _ => NNReal.one)) = _
      rw [ones_listSum lanes, ← NNReal.ofRat_one, ← NNReal.ofRat_add]
      exact NNReal.ofRat_congr (by simp [Rat.add_comm])

private theorem reciprocalCount_denote [NeZero count] :
    (Term.NNTerm.ofRat (Type.Shape.reciprocalCount [count])
        (Type.Domain.holdsRat_nonneg (Type.Shape.reciprocalCount_nonneg [count]))).denote =
      NNReal.div NNReal.one
        (NNReal.additiveLaws.listSum ((Type.Shape.enumerate [count]).map fun _ => NNReal.one)) := by
  have share : (Term.NNTerm.ofRat (Type.Shape.reciprocalCount [count])
        (Type.Domain.holdsRat_nonneg (Type.Shape.reciprocalCount_nonneg [count]))).denote =
      (indexLanes count).share := by
    rw [Term.NNTerm.denote_ofRat]
    unfold Lanes.share
    apply NNReal.ofRat_congr
    change Rat.divInt 1 ((Type.Shape.enumerate [count]).length : Int) =
      (((Type.Shape.enumerate [count]).length : Nat) : Rat)⁻¹
    rw [Rat.divInt_eq_div, Rat.intCast_one, Rat.intCast_natCast, Rat.div_def, Rat.one_mul]
  have product := (indexLanes count).share_mul_count
  have nonzero : NNReal.ofRat ((indexLanes count).count : Rat) Rat.natCast_nonneg ≠
      NNReal.zero := fun vanished =>
        NNReal.one_ne_zero (product.symm.trans (by rw [vanished, NNReal.mul_zero]))
  rw [share, ones_listSum]
  exact NNReal.mul_right_cancel nonzero
    (product.trans (NNReal.div_mul_cancel NNReal.one nonzero).symm)

theorem uniformRows_toMeasure [NeZero count] :
    (Table.Categorical.laneRows count fun _ =>
          Term.NNTerm.ofRat (Type.Shape.reciprocalCount [count])
            (Type.Domain.holdsRat_nonneg (Type.Shape.reciprocalCount_nonneg [count]))).toMeasure
        (Space.discrete (Type.Shape.Index [count])) =
      categorical (Type.Shape.enumerate [count]) fun _ => NNReal.one := by
  refine (rows_toMeasure _ (Type.Shape.enumerate [count])).trans ?_
  unfold categorical categoricalShare
  refine congrArg Measure.listSum (List.map_congr_left fun _ _ => ?_)
  rw [reciprocalCount_denote]

theorem laneRows_total [NeZero count] (weights : Type.Shape.Index [count] → Term.NNTerm) :
    (Table.Categorical.laneRows count weights).total.denote = laneTotal count fun lane =>
      (weights lane).denote :=
  rows_total weights (Type.Shape.enumerate [count])

@[trust_claim] theorem categoricalTable?_sound [NeZero count]
    (weights : Type.Shape.Index [count] → Term.NNTerm) {table : Table (Type.Shape.Index [count])}
    (found : Table.Categorical.categoricalTable? count weights = some table) :
    table.toMeasure (Space.discrete (Type.Shape.Index [count])) = laneDraw count fun lane =>
      (weights lane).denote := by
  unfold Table.Categorical.categoricalTable? at found
  split at found
  · rename_i decided
    cases found
    have positive := (Term.NNTerm.positive?_sound decided).mp rfl
    have nonzero : (Table.Categorical.laneRows count weights).total.denote ≠ NNReal.zero := by
      intro vanished
      have real : (Table.Categorical.laneRows count weights).total.val.denote = Dedekind.zero :=
        congrArg NNReal.toReal vanished
      rw [real] at positive
      exact Dedekind.lt_irrefl _ positive
    rw [laneRows_divide_total weights positive,
      laneDraw_positive count _ (fun vanished => nonzero ((laneRows_total weights).trans vanished))]
    rfl
  · rename_i decided
    cases found
    have notPositive :
        ¬Dedekind.lt Dedekind.zero (Table.Categorical.laneRows count weights).total.val.denote := fun positive =>
          Bool.false_ne_true ((Term.NNTerm.positive?_sound decided).mpr positive)
    have zero : laneTotal count (fun lane => (weights lane).denote) = NNReal.zero := by
      rw [← laneRows_total]
      apply NNReal.ext
      exact Dedekind.le_antisymm
        (Classical.byContradiction fun above =>
          notPositive ⟨(Table.Categorical.laneRows count weights).total.property, above⟩)
        (Table.Categorical.laneRows count weights).total.property
    rw [uniformRows_toMeasure, laneDraw_zero count _ zero]
    rfl
  · cases found

theorem embedTable_index (table : Table (Type.Shape.Index [count])) :
    embedTable (FirstOrder.index [count]) table =
      table.toMeasure (Space.discrete (Type.Shape.Index [count])) := by
  cases table with
  | mk weights =>
      have same : (weights.map fun entry : Type.Shape.Index [count] × Term.NNTerm =>
            (entry.1, entry.2)) = weights := by
        induction weights with
        | nil => rfl
        | cons head tail induction => exact congrArg (head :: ·) induction
      change (Table.mk (weights.map fun entry => (entry.1, entry.2))).toMeasure _ = _
      exact congrArg (fun rows => (Table.mk rows).toMeasure (Space.discrete _)) same

end RePPL.Ch.Exact.Representation.CategoricalLaw
