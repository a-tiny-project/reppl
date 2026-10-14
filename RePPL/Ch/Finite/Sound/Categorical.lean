import RePPL.Distributions.Categorical.Call
import RePPL.Ch.Finite.Sound.Trust
import RePPL.Ch.Finite.Sound.Law
import RePPL.Ch.Finite.Phrase
import RePPL.Ch.Semantics.Meaning
import Trust.Claim

/-! # The categorical draw is sound

`categoricalTable?` lists every lane at its weight divided by the total weight.
Read as a measure, that is Problib's categorical law of the weights, which is
the draw's law at a positive total (`laneDraw_positive`). At a total decided
zero it lists every lane at the reciprocal lane count, which is the uniform law
the draw falls back to (`laneDraw_zero`). So a table the evaluator answers is
the lane draw at its weights (`categoricalTable?_sound`).

At the higher-order law the same algebra closes through the primitive's lane
draw on its discrete index: wherever the evaluator tabulates
`Code.categorical`, its table represents the primitive's law
(`categorical_represents`). The categorical call's
one law makes its table the primitive's (`call_represents`).
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Real Problib.Real.Construction Problib.Analysis
open Problib.Inference

variable {count : Nat}

/-- The total of lane rows names the sum of the weights' reals. -/
private theorem rows_total (weights : Shape.Index [count] → NNTerm) :
    (lanes : List (Shape.Index [count])) →
    (Table.mk (lanes.map fun lane => (lane, weights lane))).total.denote =
      NNReal.additiveLaws.listSum (lanes.map fun lane => (weights lane).denote)
  | [] => NNTerm.denote_zero
  | lane :: lanes => by
      change (NNTerm.add (weights lane)
          (Table.mk (lanes.map fun lane => (lane, weights lane))).total).denote = _
      rw [NNTerm.denote_add, rows_total weights lanes]
      rfl

/-- Lane rows scaled by a factor are the lanes' Dirac masses at the scaled
weights. -/
private theorem rows_smul (weights : Shape.Index [count] → NNTerm) (factor : NNReal) :
    (lanes : List (Shape.Index [count])) →
    Measure.smul (ENNReal.finite factor)
        ((Table.mk (lanes.map fun lane => (lane, weights lane))).toMeasure
          (Space.discrete (Shape.Index [count]))) =
      Measure.listSum (lanes.map fun lane =>
        Measure.smul (ENNReal.finite (NNReal.mul factor (weights lane).denote))
          (Measure.dirac (Space.discrete (Shape.Index [count])) lane))
  | [] => by
      change Measure.smul _ (Measure.zero _) = Measure.zero _
      apply Measure.ext
      intro set measurable
      rw [Measure.smul_apply_measurable _ _ measurable, Measure.zero_apply, ENNReal.mul_zero]
  | lane :: lanes => by
      change Measure.smul _ (Measure.add (Measure.smul _ (Measure.dirac _ lane))
          ((Table.mk (lanes.map fun lane => (lane, weights lane))).toMeasure
            (Space.discrete (Shape.Index [count])))) =
        Measure.add (Measure.smul _ (Measure.dirac _ lane)) (Measure.listSum _)
      rw [Measure.smul_add, Measure.smul_smul, rows_smul weights factor lanes,
        ENNReal.finite_mul_finite]

private theorem one_div_mul (total weight : NNReal) :
    NNReal.mul (NNReal.div NNReal.one total) weight = NNReal.div weight total := by
  apply NNReal.ext
  rw [NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_one,
    Dedekind.div_eq_mul_inverse, Dedekind.div_eq_mul_inverse, Dedekind.one_mul,
    Dedekind.mul_comm]

/-- Lane rows divided by their total represent the categorical law of the
weights. At a zero total both are zero, since division by zero is zero. -/
theorem laneRows_divide_total (weights : Shape.Index [count] → NNTerm) :
    ((laneRows count weights).divide (laneRows count weights).total).toMeasure
        (Space.discrete (Shape.Index [count])) =
      categorical (Shape.enumerate [count]) fun lane => (weights lane).denote := by
  rw [Table.toMeasure_divide]
  refine (rows_smul weights _ (Shape.enumerate [count])).trans ?_
  unfold categorical categoricalShare
  rw [← rows_total weights (Shape.enumerate [count])]
  refine congrArg Measure.listSum (List.map_congr_left fun lane _ => ?_)
  rw [one_div_mul]
  rfl

/-- Lane rows are the lanes' Dirac masses at their weights. -/
private theorem rows_toMeasure (weights : Shape.Index [count] → NNTerm) :
    (lanes : List (Shape.Index [count])) →
    (Table.mk (lanes.map fun lane => (lane, weights lane))).toMeasure
        (Space.discrete (Shape.Index [count])) =
      Measure.listSum (lanes.map fun lane =>
        Measure.smul (ENNReal.finite (weights lane).denote)
          (Measure.dirac (Space.discrete (Shape.Index [count])) lane))
  | [] => rfl
  | _ :: lanes => congrArg (Measure.add _) (rows_toMeasure weights lanes)

/-- Unit weights sum to the number of lanes. -/
private theorem ones_listSum : (lanes : List (Shape.Index [count])) →
    NNReal.additiveLaws.listSum (lanes.map fun _ => NNReal.one) =
      NNReal.ofRat (lanes.length : Rat) Rat.natCast_nonneg
  | [] => (NNReal.ofRat_congr (by simp)).trans NNReal.ofRat_zero |>.symm
  | _ :: lanes => by
      change NNReal.add NNReal.one (NNReal.additiveLaws.listSum (lanes.map fun _ => NNReal.one)) = _
      rw [ones_listSum lanes, ← NNReal.ofRat_one, ← NNReal.ofRat_add]
      exact NNReal.ofRat_congr (by simp [Rat.add_comm])

/-- The reciprocal count names one over the sum of unit weights. -/
private theorem reciprocalCount_denote [NeZero count] :
    (NNTerm.ofNNRat (Shape.reciprocalCount [count])).denote =
      NNReal.div NNReal.one
        (NNReal.additiveLaws.listSum ((Shape.enumerate [count]).map fun _ => NNReal.one)) := by
  have share : (NNTerm.ofNNRat (Shape.reciprocalCount [count])).denote =
      (indexLanes count).share := by
    rw [NNTerm.denote_ofNNRat]
    unfold Lanes.share
    apply NNReal.ofRat_congr
    change Rat.divInt 1 ((Shape.enumerate [count]).length : Int) =
      (((Shape.enumerate [count]).length : Nat) : Rat)⁻¹
    rw [Rat.divInt_eq_div, Rat.intCast_one, Rat.intCast_natCast, Rat.div_def, Rat.one_mul]
  have product := (indexLanes count).share_mul_count
  have nonzero : NNReal.ofRat ((indexLanes count).count : Rat) Rat.natCast_nonneg ≠
      NNReal.zero := fun vanished =>
    NNReal.one_ne_zero (product.symm.trans (by rw [vanished, NNReal.mul_zero]))
  rw [share, ones_listSum]
  exact NNReal.mul_right_cancel nonzero
    (product.trans (NNReal.div_mul_cancel NNReal.one nonzero).symm)

/-- Uniform rows at the reciprocal count represent the uniform categorical law. -/
theorem uniformRows_toMeasure [NeZero count] :
    (laneRows count fun _ => NNTerm.ofNNRat (Shape.reciprocalCount [count])).toMeasure
        (Space.discrete (Shape.Index [count])) =
      categorical (Shape.enumerate [count]) fun _ => NNReal.one := by
  refine (rows_toMeasure _ (Shape.enumerate [count])).trans ?_
  unfold categorical categoricalShare
  refine congrArg Measure.listSum (List.map_congr_left fun _ _ => ?_)
  rw [reciprocalCount_denote]

/-- The total of lane rows is the draw's total weight. -/
theorem laneRows_total [NeZero count] (weights : Shape.Index [count] → NNTerm) :
    (laneRows count weights).total.denote = laneTotal count fun lane => (weights lane).denote :=
  rows_total weights (Shape.enumerate [count])

/-- A categorical table the evaluator answers is the draw's law at the weights'
reals. -/
@[trust_claim] theorem categoricalTable?_sound [NeZero count] (weights : Shape.Index [count] → NNTerm)
    {table : Table (Shape.Index [count])} (found : categoricalTable? count weights = some table) :
    table.toMeasure (Space.discrete (Shape.Index [count])) =
      laneDraw count fun lane => (weights lane).denote := by
  unfold categoricalTable? at found
  split at found
  · rename_i decided
    cases found
    have positive := (NNTerm.positive?_sound decided).mp rfl
    have nonzero : (laneRows count weights).total.denote ≠ NNReal.zero := by
      intro vanished
      have real : (laneRows count weights).total.val.denote = Dedekind.zero :=
        congrArg NNReal.toReal vanished
      rw [real] at positive
      exact Dedekind.lt_irrefl _ positive
    rw [laneRows_divide_total weights,
      laneDraw_positive count _ (fun vanished => nonzero ((laneRows_total weights).trans vanished))]
    rfl
  · rename_i decided
    cases found
    have notPositive : ¬Dedekind.lt Dedekind.zero (laneRows count weights).total.val.denote :=
      fun positive => Bool.false_ne_true ((NNTerm.positive?_sound decided).mpr positive)
    have zero : laneTotal count (fun lane => (weights lane).denote) = NNReal.zero := by
      rw [← laneRows_total]
      apply NNReal.ext
      exact Dedekind.le_antisymm
        (Classical.byContradiction fun above =>
          notPositive ⟨(laneRows count weights).total.property, above⟩)
        (laneRows count weights).total.property
    rw [uniformRows_toMeasure, laneDraw_zero count _ zero]
    rfl
  · cases found

/-- A table of lanes represents its own measure: lanes embed as themselves. -/
theorem embedTable_index (table : Table (Shape.Index [count])) :
    embedTable (FirstOrder.index [count]) table =
      table.toMeasure (Space.discrete (Shape.Index [count])) := by
  cases table with
  | mk weights =>
    have same : (weights.map fun entry : Shape.Index [count] × NNTerm =>
        (entry.1, entry.2)) = weights := by
      induction weights with
      | nil => rfl
      | cons head tail induction => exact congrArg (head :: ·) induction
    change (Table.mk (weights.map fun entry => (entry.1, entry.2))).toMeasure _ = _
    exact congrArg (fun rows => (Table.mk rows).toMeasure (Space.discrete _)) same

/-! ### At the higher-order law -/

/-- A categorical table the evaluator answers at checked weights represents
the primitive's law at the related weights. -/
@[trust_claim] theorem categoricalValue_represents [NeZero count] {context : Ctx}
    (weights : context ⊢ ℝ≥0^[count]) (pure : Pure weights) (exact : Env base context)
    (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) (accepted : accepts weights pure exact = true)
    {table : Table (Shape.Index [count])}
    (found : categoricalTable? count (weights.eval base pure exact) = some table) :
    TableRepresents (.index [count]) table
      (HigherOrder.Laws.embed .prob _
        (HigherOrder.categoricalValue count (HigherOrder.meaning weights pure semantic))) := by
  refine TableRepresents.of_lawMeasure (FirstOrder.index [count]) ?_
  rw [HigherOrder.lawMeasure_eq, embedTable_index, categoricalTable?_sound _ found]
  refine (HigherOrder.categoricalValue_toGiry count _).trans ?_
  exact congrArg (laneDraw count) (ValueRelated.toAtomic (FirstOrder.tensor [count] FirstOrder.nnreal)
    (eval_value_related weights pure exact semantic inputs accepted))

/-- Wherever the evaluator tabulates the categorical draw, the table represents
the draw's law at every related input. -/
@[trust_claim] theorem categorical_represents [NeZero count] {positive : Bool} {context : Ctx}
    (weights : context ⊢ ℝ≥0^[count]) (interpretable : HigherOrder.Interpretable weights)
    (exact : Env base context) (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) {table : Table (Shape.Index [count])}
    (found : table? (Code.categorical weights positive) exact = some table) :
    TableRepresents (.index [count]) table
      (HigherOrder.Laws.embed .prob _
        (HigherOrder.categoricalValue count (HigherOrder.interpret weights interpretable semantic))) := by
  by_cases pure : Pure weights
  · cases accepted : accepts weights pure exact
    · rw [table?_categorical_of_refused weights pure exact accepted] at found
      cases found
    rw [table?_categorical weights pure exact accepted] at found
    exact categoricalValue_represents weights pure exact semantic inputs accepted found
  · change primTable? (.categorical count ‹_› positive) (.argsCons weights .argsNil) exact = some table
      at found
    simp [primTable?, pure] at found

/-- Wherever the evaluator answers a bind with the categorical call's table,
the table represents the bind's law: the call's one law is the primitive's at
the same weights. -/
@[trust_claim] theorem call_represents {context : Ctx} {left right : Grade} {first ty : Ty}
    (source : Code context left first) (continuation : Code (first :: context) right ty)
    (interpretable : HigherOrder.Interpretable (Code.bind source continuation))
    (exact : Env base context) (semantic : (HigherOrder.environment context).Carrier)
    (inputs : InputsRelated context exact semantic) {table : Table (ty.denote base)}
    (called : categoricalCall? (Code.bind source continuation) exact = some table) :
    TableRepresents ty table
      (HigherOrder.Laws.embed (Grade.join left right) (HigherOrder.space ty)
        (HigherOrder.interpret (Code.bind source continuation) interpretable semantic)) := by
  cases source with
  | ret weights =>
      have tailed : ∃ tail, Distributions.Categorical.tail? continuation = some tail := by
        cases found : Distributions.Categorical.tail? continuation with
        | some tail => exact ⟨tail, rfl⟩
        | none =>
            have missed : categoricalCall? (Code.bind (Code.ret weights) continuation) exact = none := by
              show ((Distributions.Categorical.tail? continuation).map _).bind _ = none
              rw [found]
              rfl
            rw [missed] at called
            cases called
      obtain ⟨⟨count, nonzero, rfl, rfl, rfl, same⟩, _⟩ := tailed
      obtain rfl := eq_of_heq same
      haveI := nonzero
      have found : (table? (Code.categorical weights) exact : Option _) = some table :=
        (categoricalCall?_code weights exact).symm.trans called
      have law := Distributions.Categorical.code_law weights interpretable semantic
      change TableRepresents _ table (HigherOrder.Laws.embed .prob _
        (HigherOrder.interpret (Distributions.Categorical.code count weights) interpretable semantic))
      rw [law]
      exact categorical_represents weights interpretable.1 exact semantic inputs found
  | _ =>
      exact absurd called (by
        (try cases ‹Prim›) <;> repeat' (first | (intro found; cases found; done) | cases ‹Grade›))

end RePPL.Ch.Finite
