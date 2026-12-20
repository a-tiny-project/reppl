module
import RePPL.Ch.Syntax.EvalSimp

public import Probability.Measure.Exchangeable.PitmanYor
public import RePPL.Distributions.PitmanYor.Labels
public import RePPL.Ch.Carrier.Lanes
public import RePPL.Ch.Carrier.LiteralSum
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Surface.Notation
public import Probability.Real.Nonnegative.ListSum
meta import Trust.Claim

@[expose] public section

/-! # A Pitman–Yor restaurant's seat weights, as Church code

`seatWeights (n := n)` is the Pitman–Yor predictive at `θ = 1`, `d = 1/2` on `n + 1` lanes from
the runtime list of labels: `(c_j - 1/2)/(t + 1)` at an occupied lane, `(1 + K/2)/(t + 1)` at
lane `K`, zero past it. `seatWeights_eval` reads it on every list; the rest is the rule on
valid seatings within the horizon.
-/

set_option autoImplicit false

namespace Examples.Studies.PitmanYor

open scoped RePPL

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base
open Probability.Real Probability.Real.Construction
open Probability.Linear.Rational (listSum listSum_add listSum_congr listSum_scale_right
  listSum_indicator)

/-! ### Seatings -/

/-! ### The Church code -/

variable (n : Nat)

/-- A lane of the seat draw. -/
abbrev Lane := Shape.Index [n + 1]

/-- Lane `j`'s label, a literal tensor of naturals. -/
ch def laneLabels over context {n : Nat} ⊢ ℕ^[n + 1] :=
  (fun lane : Fin (n + 1) => lane.val)

ch def lanePositions over context {n : Nat} ⊢ ℝ^[n + 1] :=
  (fun lane : Fin (n + 1) => (⟨(lane.val : Rat), rfl⟩ : RatIn .all))

ch def laneCounts {n : Nat} (seating : List ℕ) ⊢ ℝ^[n + 1] :=
  tabulate fun lane =>
    foldr (fun (label : ℕ) => fun (count : ℝ) =>
      if label == (laneLabels (n := n))[lane] then count + 1 else count) 0 seating

ch def tableCount {n : Nat} (seating : List ℕ) (counts : ℝ^[n + 1]) ⊢ ℝ :=
  ∑ lane : Fin [n + 1], if 0 < counts[lane] then 1 else 0

ch def denominator {n : Nat} (seating : List ℕ) (counts : ℝ^[n + 1]) (tables : ℝ) ⊢ ℝ>0 :=
  foldr (fun (label : ℕ) => fun (total : ℝ>0) => total + (1 : ℝ≥0)) 1 seating

ch def laneWeights {n : Nat} (seating : List ℕ) (counts : ℝ^[n + 1]) (tables : ℝ)
    (total : ℝ>0) ⊢ ℝ≥0^[n + 1] :=
  tabulate fun lane =>
    toNNReal (if 0 < counts[lane] then (counts[lane] - (1 / 2 : ℝ)) / total
      else if (lanePositions (n := n))[lane] < tables then 0
      else if tables < (lanePositions (n := n))[lane] then 0
      else (1 + (1 / 2 : ℝ) * tables) / total)

@[trust_claim] ch def seatWeights {n : Nat} (seating : List ℕ) ⊢ ℝ≥0^[n + 1] :=
  let counts := laneCounts (n := n)
  let tables := tableCount (n := n)
  let total := denominator (n := n)
  laneWeights (n := n)

theorem seatWeights_pure : Pure (seatWeights (n := n)) := rfl

/-- The weights at a seating. -/
noncomputable def weightsAt (seating : List Nat) : Lane n → NNReal :=
  (seatWeights (n := n)).eval base rfl (Surface.Derived.ListLaw.denoteEncode base .nat seating, ())

/-! ### The weights as rationals -/

/-- The lanes, in enumeration order. -/
abbrev lanes : List (Lane n) := (indexLanes (n + 1)).list

/-- Lane `j`'s count at a seating, as a rational. -/
def count (seating : List Nat) (lane : Lane n) : Rat := (seating.count lane.1.val : Rat)

/-- The lanes with a positive count, as the code counts them. -/
def occupied (seating : List Nat) : Rat :=
  listSum (lanes n) fun lane => if 0 < count n seating lane then 1 else 0

/-- The code's weight at a lane before its clamp at zero: the predictive at an occupied
lane, the new-table weight at the lane numbered by the occupied count, zero elsewhere.
When every lane is occupied, no lane takes the new-table weight. -/
def share (seating : List Nat) (lane : Lane n) : Rat :=
  if 0 < count n seating lane then (count n seating lane - 1 / 2) / ((seating.length : Rat) + 1)
  else if (lane.1.val : Rat) < occupied n seating then 0
  else if occupied n seating < (lane.1.val : Rat) then 0
  else (1 + 1 / 2 * occupied n seating) / ((seating.length : Rat) + 1)

private theorem lanePositions_eval {context : Ctx}
    (pure : Pure (lanePositions (n := n) (context := context))) (environment : Env base context)
    (lane : Lane n) :
    ((lanePositions (n := n)).eval base pure environment lane).val =
      base.rat (lane.1.val : Rat) := by
  simp only [lanePositions, phrase_eval] <;> rfl

private theorem countFold (label : Nat) (step : Nat → base.Refined .all → base.Refined .all)
    (initial : base.Refined .all)
    (stepVal : ∀ item value,
      (step item value).val = if item = label then base.add value.val (base.rat 1) else value.val)
    (initialVal : initial.val = base.rat 0) :
    ∀ seating : List Nat, (seating.foldr step initial).val = base.rat (seating.count label : Rat)
  | [] => initialVal
  | item :: rest => by
      rw [List.foldr_cons, stepVal, List.count_cons]
      by_cases same : item = label
      · subst same
        rw [ite_eq_left rfl, countFold item step initial stepVal initialVal rest,
          ite_eq_left (beq_self_eq_true item)]
        show Dedekind.add _ _ = Dedekind.selection.ofRat _
        rw [show ((rest.count item + 1 : Nat) : Rat) = (rest.count item : Rat) + 1 by
            push_cast; rfl]
        exact (Dedekind.ofRat_add _ _).symm
      · rw [ite_eq_right same, countFold label step initial stepVal initialVal rest,
          ite_eq_right (by simpa using same)]
        rfl

/-- A lane's count, read through the code's fold. -/
@[trust_claim] theorem laneCounts_eval (seating : List Nat) (lane : Lane n) :
    ((laneCounts (n := n)).eval base rfl
        (Surface.Derived.ListLaw.denoteEncode base .nat seating, ()) lane).val =
      base.rat (count n seating lane) := by
  simp only [laneCounts, phrase_eval]
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl]
  simp only [phrase_eval, Var.get, Surface.Derived.ListLaw.denoteDecode_encode]
  refine countFold lane.1.val _ _ (fun item value => ?_) rfl seating
  simp only [phrase_eval, laneLabels]
  split
  next equal =>
    have same : item = lane.1.val := Nat.eq_of_beq_eq_true equal
    rw [ite_eq_left same]
    rfl
  next differs =>
    have other : item ≠ lane.1.val := Nat.ne_of_beq_eq_false differs
    rw [ite_eq_right other]

private theorem sumFold {ι : Type} (term : ι → Rat)
    (step : ι → base.Refined .all → base.Refined .all)
    (stepVal : ∀ index total, (step index total).val = base.add (base.rat (term index)) total.val)
    (zero : base.Refined .all) (zeroVal : zero.val = base.rat 0) :
    ∀ indices : List ι, (indices.foldr step zero).val = base.rat (listSum indices term)
  | [] => zeroVal
  | index :: rest => by
      rw [List.foldr_cons, stepVal, sumFold term step stepVal zero zeroVal rest]
      exact (Dedekind.ofRat_add _ _).symm

/-- The occupied-lane count, read through the code's sum. -/
@[trust_claim] theorem tableCount_eval (seating : List Nat) (counts : Lane n → base.Refined .all)
    (same : ∀ lane, (counts lane).val = base.rat (count n seating lane)) :
    ((tableCount (n := n)).eval base rfl
        (counts, Surface.Derived.ListLaw.denoteEncode base .nat seating, ())).val =
      base.rat (occupied n seating) := by
  simp only [tableCount, phrase_eval, Base.reduce, Base.reduceAt, Reduction.apply, Shape.fold]
  refine sumFold (fun lane => if 0 < count n seating lane then 1 else 0) _ (fun lane total => ?_) _
    rfl (lanes n)
  show base.add _ total.val = _
  congr 1
  have key : base.lt (base.rat 0) (counts lane).val = decide (0 < count n seating lane) := by
    rw [same]
    exact realLt_ofRat 0 _
  split
  next positive =>
    have holds : base.lt (base.rat 0) (counts lane).val = true := positive
    rw [key] at holds
    rw [ite_eq_left (of_decide_eq_true holds)]
    rfl
  next zero =>
    have fails : base.lt (base.rat 0) (counts lane).val = false := zero
    rw [key] at fails
    rw [ite_eq_right (of_decide_eq_false fails)]
    rfl

private theorem lengthFold (step : Nat → base.Refined .positive → base.Refined .positive)
    (initial : base.Refined .positive)
    (stepVal : ∀ item value, (step item value).val = base.add value.val (base.rat 1))
    (initialVal : initial.val = base.rat 1) :
    ∀ seating : List Nat, (seating.foldr step initial).val = base.rat ((seating.length : Rat) + 1)
  | [] => by
      rw [List.foldr_nil, initialVal]
      simp [Rat.zero_add]
  | item :: rest => by
      rw [List.foldr_cons, stepVal, lengthFold step initial stepVal initialVal rest]
      refine (Dedekind.ofRat_add ((rest.length : Rat) + 1) 1).symm.trans
        (congrArg Dedekind.selection.ofRat ?_)
      rw [List.length_cons]
      push_cast
      try rfl

/-- The denominator, read through the code's fold. -/
@[trust_claim] theorem denominator_eval (tables : base.Refined .all)
    (counts : Lane n → base.Refined .all) (seating : List Nat) :
    ((denominator (n := n)).eval base rfl
        (tables, counts, Surface.Derived.ListLaw.denoteEncode base .nat seating, ())).val =
      base.rat ((seating.length : Rat) + 1) := by
  simp only [denominator]
  rw [Surface.Derived.ListLaw.eval_foldValue base rfl rfl rfl]
  simp only [phrase_eval, Var.get, Surface.Derived.ListLaw.denoteDecode_encode]
  exact lengthFold _ _ (fun _ _ => rfl) rfl seating

private theorem laneWeights_eval (seating : List Nat) (total : base.Refined .positive)
    (tables : base.Refined .all) (counts : Lane n → base.Refined .all)
    (encoded : (Ty.list .nat).denote base) (lane : Lane n)
    (totalVal : total.val = base.rat ((seating.length : Rat) + 1))
    (tablesVal : tables.val = base.rat (occupied n seating))
    (countsVal : ∀ lane, (counts lane).val = base.rat (count n seating lane)) :
    ((laneWeights (n := n)).eval base rfl (total, tables, counts, encoded, ()) lane).val =
      (NNReal.ofReal (Dedekind.selection.ofRat (share n seating lane))).toReal := by
  simp only [laneWeights, phrase_eval]
  refine congrArg (fun value => (NNReal.ofReal value).toReal) ?_
  have countLess : base.lt (base.rat 0) (counts lane).val = decide (0 < count n seating lane) := by
    rw [countsVal]
    exact realLt_ofRat 0 _
  have position :
      ((lanePositions (n := n)
              (context := [.index [n + 1], .real .positive, .real .all,
                .tensor [n + 1] (.real .all), .list .nat])).eval
            base rfl (lane, total, tables, counts, encoded, ()) lane).val =
          base.rat (lane.1.val : Rat) := lanePositions_eval n rfl _ lane
  have below : base.lt (base.rat (lane.1.val : Rat)) tables.val =
      decide ((lane.1.val : Rat) < occupied n seating) := by
    rw [tablesVal]
    exact realLt_ofRat _ _
  have above : base.lt tables.val (base.rat (lane.1.val : Rat)) =
      decide (occupied n seating < (lane.1.val : Rat)) := by
    rw [tablesVal]
    exact realLt_ofRat _ _
  unfold share
  split
  next first =>
    have holds : base.lt (base.rat 0) (counts lane).val = true := first
    rw [countLess] at holds
    rw [ite_eq_left (of_decide_eq_true holds)]
    show Dedekind.div (Dedekind.sub (counts lane).val (base.rat (1 / 2))) total.val = _
    rw [countsVal, totalVal]
    rw [Dedekind.ofRat_div, Dedekind.ofRat_sub (count n seating lane) (1 / 2)] <;> rfl
  next first =>
    have fails : base.lt (base.rat 0) (counts lane).val = false := first
    rw [countLess] at fails
    rw [ite_eq_right (of_decide_eq_false fails)]
    split
    next second =>
      have holds : base.lt ((lanePositions (n := n) (context := [.index [n + 1], .real .positive, .real .all, .tensor [n + 1] (.real .all), .list .nat])).eval base rfl (lane, total, tables, counts, encoded, ())
          lane).val tables.val = true := second
      rw [position, below] at holds
      rw [ite_eq_left (of_decide_eq_true holds)]
      rfl
    next second =>
      have fails : base.lt ((lanePositions (n := n) (context := [.index [n + 1], .real .positive, .real .all, .tensor [n + 1] (.real .all), .list .nat])).eval base rfl (lane, total, tables, counts, encoded, ())
          lane).val tables.val = false := second
      rw [position, below] at fails
      rw [ite_eq_right (of_decide_eq_false fails)]
      split
      next third =>
        have holds : base.lt tables.val ((lanePositions (n := n) (context := [.index [n + 1], .real .positive, .real .all, .tensor [n + 1] (.real .all), .list .nat])).eval base rfl
            (lane, total, tables, counts, encoded, ()) lane).val = true := third
        rw [position, above] at holds
        rw [ite_eq_left (of_decide_eq_true holds)]
        rfl
      next third =>
        have fails : base.lt tables.val ((lanePositions (n := n) (context := [.index [n + 1], .real .positive, .real .all, .tensor [n + 1] (.real .all), .list .nat])).eval base rfl
            (lane, total, tables, counts, encoded, ()) lane).val = false := third
        rw [position, above] at fails
        rw [ite_eq_right (of_decide_eq_false fails)]
        show Dedekind.div (Dedekind.add (base.rat 1) (Dedekind.mul (base.rat (1 / 2)) tables.val))
          total.val = _
        rw [tablesVal, totalVal]
        rw [Dedekind.ofRat_div, Dedekind.ofRat_add 1 (1 / 2 * occupied n seating),
          Dedekind.ofRat_mul (1 / 2) (occupied n seating)] <;> rfl

/-- The weights are the clamped rational shares, at every list. -/
@[trust_claim] theorem seatWeights_eval (seating : List Nat) (lane : Lane n) :
    weightsAt n seating lane = NNReal.ofReal (Dedekind.selection.ofRat (share n seating lane)) := by
  apply NNReal.ext
  unfold weightsAt
  simp only [seatWeights, phrase_eval]
  exact laneWeights_eval n seating _ _ _ _ lane (denominator_eval n _ _ seating)
    (tableCount_eval n seating _ (laneCounts_eval n seating)) (laneCounts_eval n seating)

/-! ### The predictive on valid seatings -/

variable {n}

private theorem listSum_lane (table : Nat) (below : table < n + 1) (term : Rat) :
    listSum (lanes n) (fun lane => if lane.1.val = table then term else 0) = term := by
  classical
  refine Eq.trans ?_ (listSum_indicator (lanes n) ((⟨table, below⟩, ()) : Lane n) (fun _ => term)
    (indexLanes (n + 1)).enumeration.nodup ((indexLanes (n + 1)).enumeration.complete _))
  apply listSum_congr
  intro lane _
  have iff : lane.1.val = table ↔ lane = ((⟨table, below⟩, ()) : Lane n) :=
    ⟨fun same => Prod.ext (Fin.ext same) rfl, fun same => by rw [same]⟩
  by_cases same : lane.1.val = table
  · rw [ite_eq_left same, ite_eq_left (iff.mp same)]
  · rw [ite_eq_right same, ite_eq_right (mt iff.mpr same)]

private theorem listSum_below (table : Nat) (within : table ≤ n + 1) :
    listSum (lanes n) (fun lane => if lane.1.val < table then 1 else 0) = (table : Rat) := by
  induction table with
  | zero =>
      rw [listSum_congr (lanes n) (right := fun _ => (0 : Rat))
          (fun lane _ => ite_eq_right (Nat.not_lt_zero _)),
        Probability.Linear.Rational.listSum_zero]
      rfl
  | succ table previous =>
      rw [listSum_congr (lanes n)
          (right := fun lane =>
            (if lane.1.val < table then 1 else 0) + (if lane.1.val = table then 1 else 0))
          (fun lane _ => by grind),
        listSum_add, previous (by omega), listSum_lane table (by omega)]
      push_cast; rfl

private theorem listSum_count (seating : List Nat) (within : ∀ label ∈ seating, label < n + 1) :
    listSum (lanes n) (fun lane => count n seating lane) = (seating.length : Rat) := by
  induction seating with
  | nil =>
      rw [listSum_congr (lanes n) (left := fun lane => count n [] lane)
          (right := fun _ => (0 : Rat))
          (fun lane _ => by simp [count]),
        Probability.Linear.Rational.listSum_zero]
      simp
  | cons label rest previous =>
      have step : ∀ lane : Lane n,
          count n (label :: rest) lane =
            count n rest lane + (if lane.1.val = label then 1 else 0) := by
        intro lane
        simp only [count, List.count_cons, beq_iff_eq]
        by_cases same : label = lane.1.val
        · rw [ite_eq_left same, ite_eq_left same.symm]; push_cast; rfl
        · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]; push_cast; rfl
      rw [listSum_congr (lanes n) (fun lane _ => step lane), listSum_add,
        previous (fun other member => within other (List.mem_cons_of_mem _ member)),
        listSum_lane label (within label List.mem_cons_self), List.length_cons]
      push_cast; rfl

variable {seating : List Nat}

private theorem count_pos_iff (valid : Valid seating) (lane : Lane n) :
    0 < count n seating lane ↔ lane.1.val < tables seating := by
  unfold count
  refine ⟨fun positive => Nat.lt_of_not_le fun beyond => ?_,
    fun below => by exact_mod_cast valid.count_pos _ below⟩
  rw [valid.count_eq_zero beyond] at positive
  exact absurd positive (by decide)

private theorem occupied_eq (valid : Valid seating) (within : tables seating ≤ n + 1) :
    occupied n seating = (tables seating : Rat) := by
  rw [← listSum_below (tables seating) within]
  apply listSum_congr
  intro lane _
  by_cases below : lane.1.val < tables seating
  · rw [ite_eq_left ((count_pos_iff valid lane).mpr below), ite_eq_left below]
  · rw [ite_eq_right (mt (count_pos_iff valid lane).mp below), ite_eq_right below]

private theorem total_pos (seating : List Nat) : (0 : Rat) < (seating.length : Rat) + 1 := by
  have := Rat.natCast_nonneg (a := seating.length); grind

private theorem div_total_nonneg (seating : List Nat) {value : Rat} (nonneg : 0 ≤ value) :
    0 ≤ value / ((seating.length : Rat) + 1) := by
  rw [Rat.div_def]; exact Rat.mul_nonneg nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (total_pos seating)))

private theorem div_total_pos (seating : List Nat) {value : Rat} (positive : 0 < value) :
    0 < value / ((seating.length : Rat) + 1) := by
  rw [Rat.div_def]; exact Rat.mul_pos positive (Rat.inv_pos.mpr (total_pos seating))

private theorem share_valid (valid : Valid seating) (fits : seating.length ≤ n) (lane : Lane n) :
    share n seating lane =
      (if lane.1.val < tables seating then
          (count n seating lane - 1 / 2) / ((seating.length : Rat) + 1)
        else 0) +
        (if lane.1.val = tables seating then
          (1 + 1 / 2 * (tables seating : Rat)) / ((seating.length : Rat) + 1)
        else 0) := by
  have occupiedEq :=
    occupied_eq valid (Nat.le_succ_of_le (Nat.le_trans valid.tables_le_length fits))
  unfold share
  rw [occupiedEq]
  by_cases below : lane.1.val < tables seating
  · rw [ite_eq_left ((count_pos_iff valid lane).mpr below), ite_eq_left below,
      ite_eq_right (Nat.ne_of_lt below), Rat.add_zero]
  · rw [ite_eq_right (mt (count_pos_iff valid lane).mp below), ite_eq_right below, Rat.zero_add]
    by_cases same : lane.1.val = tables seating
    · rw [ite_eq_left same, ite_eq_right
          (by rw [same]; exact Rat.lt_irrefl), ite_eq_right (by rw [same]; exact Rat.lt_irrefl)]
    · have strictly : (tables seating : Rat) < (lane.1.val : Rat) :=
        Rat.natCast_lt_natCast.mpr (by omega)
      rw [ite_eq_right same, ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt strictly)),
        ite_eq_left strictly]

private theorem count_ge_one (valid : Valid seating) (lane : Lane n)
    (below : lane.1.val < tables seating) : (1 : Rat) ≤ count n seating lane := by
  unfold count; exact_mod_cast valid.count_pos _ below

private theorem share_pos (valid : Valid seating) (fits : seating.length ≤ n) (lane : Lane n)
    (atMost : lane.1.val ≤ tables seating) : 0 < share n seating lane := by
  rw [share_valid valid fits]
  by_cases below : lane.1.val < tables seating
  · rw [ite_eq_left below, ite_eq_right (Nat.ne_of_lt below), Rat.add_zero]
    have := count_ge_one valid lane below
    exact div_total_pos seating (by grind)
  · rw [ite_eq_right below, ite_eq_left (by omega), Rat.zero_add]
    have := Rat.natCast_nonneg (a := tables seating)
    exact div_total_pos seating (by grind)

private theorem share_nonneg (valid : Valid seating) (fits : seating.length ≤ n) (lane : Lane n) :
    0 ≤ share n seating lane := by
  by_cases atMost : lane.1.val ≤ tables seating
  · exact Rat.le_of_lt (share_pos valid fits lane atMost)
  · rw [share_valid valid fits, ite_eq_right (by omega), ite_eq_right (by omega), Rat.add_zero]
    exact Rat.le_refl

private theorem toReal_share {value : Rat} (nonneg : 0 ≤ value) :
    (NNReal.ofReal (Dedekind.selection.ofRat value)).toReal = Dedekind.selection.ofRat value :=
  NNReal.toReal_ofReal
    (by rw [← Dedekind.ofRat_zero]; exact (Dedekind.ofRat_le_iff 0 value).mpr nonneg)

/-- An occupied lane's weight is the predictive `(c_j - 1/2)/(t + 1)`, exactly:
the code's clamp at zero is inactive there. -/
@[trust_claim] theorem seatWeights_occupied (valid : Valid seating) (lane : Lane n)
    (below : lane.1.val < tables seating) :
    (weightsAt n seating lane).toReal =
      Dedekind.selection.ofRat ((count n seating lane - 1 / 2) / ((seating.length : Rat) + 1)) := by
  have positive := (count_pos_iff valid lane).mpr below
  have counted := count_ge_one valid lane below
  have shareEq : share n seating lane =
      (count n seating lane - 1 / 2) / ((seating.length : Rat) + 1) := by
    unfold share; rw [ite_eq_left positive]
  rw [seatWeights_eval, shareEq, toReal_share (div_total_nonneg seating (by grind))]

/-- The next lane's weight is the new-table predictive `(1 + K/2)/(t + 1)`. -/
@[trust_claim] theorem seatWeights_new (valid : Valid seating) (fits : seating.length ≤ n)
    (lane : Lane n) (next : lane.1.val = tables seating) :
    (weightsAt n seating lane).toReal =
      Dedekind.selection.ofRat
        ((1 + 1 / 2 * (tables seating : Rat)) / ((seating.length : Rat) + 1)) := by
  have shareEq : share n seating lane =
      (1 + 1 / 2 * (tables seating : Rat)) / ((seating.length : Rat) + 1) := by
    rw [share_valid valid fits, ite_eq_right (by omega), ite_eq_left next, Rat.zero_add]
  have := Rat.natCast_nonneg (a := tables seating)
  rw [seatWeights_eval, shareEq, toReal_share (div_total_nonneg seating (by grind))]

/-- Every lane beyond the next has weight zero. -/
@[trust_claim] theorem seatWeights_padding (valid : Valid seating) (lane : Lane n)
    (beyond : tables seating < lane.1.val) : weightsAt n seating lane = NNReal.zero := by
  have within : tables seating ≤ n + 1 := by have := lane.1.isLt; omega
  have zero : ¬0 < count n seating lane := mt (count_pos_iff valid lane).mp (by omega)
  have strictly : occupied n seating < (lane.1.val : Rat) := by
    rw [occupied_eq valid within]; exact Rat.natCast_lt_natCast.mpr beyond
  have shareEq : share n seating lane = 0 := by
    unfold share
    rw [ite_eq_right zero, ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt strictly)),
      ite_eq_left strictly]
  rw [seatWeights_eval, shareEq, NNReal.ofReal_ofRat_of_nonnegative Rat.le_refl, NNReal.ofRat_zero]

/-- A lane has positive weight exactly when it is occupied or the next. -/
@[trust_claim] theorem seatWeights_support (valid : Valid seating) (fits : seating.length ≤ n)
    (lane : Lane n) : weightsAt n seating lane ≠ NNReal.zero ↔ lane.1.val ≤ tables seating := by
  constructor
  · intro nonzero
    apply Nat.le_of_not_lt
    exact fun beyond => nonzero (seatWeights_padding valid lane beyond)
  · intro atMost zero
    have positive := share_pos valid fits lane atMost
    have real := toReal_share (Rat.le_of_lt positive)
    rw [← seatWeights_eval, zero, NNReal.toReal_zero, ← Dedekind.ofRat_zero] at real
    have strict := (Dedekind.ofRat_lt_iff 0 (share n seating lane)).mpr positive
    rw [← real] at strict
    exact Dedekind.lt_irrefl _ strict

/-- The weights sum to one on a valid seating within the horizon. -/
@[trust_claim] theorem seatWeights_total (valid : Valid seating) (fits : seating.length ≤ n) :
    laneTotal (n + 1) (weightsAt n seating) = NNReal.one := by
  have tablesFit := Nat.le_trans valid.tables_le_length fits
  have inverse := Rat.mul_inv_cancel ((seating.length : Rat) + 1) (Rat.ne_of_gt (total_pos seating))
  have pointwise : ∀ lane : Lane n,
      share n seating lane =
        (count n seating lane + (-1 / 2) * (if lane.1.val < tables seating then 1 else 0)) *
            ((seating.length : Rat) + 1)⁻¹ +
          (if lane.1.val = tables seating then
            (1 + 1 / 2 * (tables seating : Rat)) * ((seating.length : Rat) + 1)⁻¹
          else 0) := by
    intro lane
    rw [share_valid valid fits]
    by_cases below : lane.1.val < tables seating
    · rw [ite_eq_left below, ite_eq_left below, ite_eq_right (Nat.ne_of_lt below),
        ite_eq_right (Nat.ne_of_lt below), Rat.div_def]
      grind
    · have zero : count n seating lane = 0 := by
        unfold count; rw [valid.count_eq_zero (Nat.le_of_not_lt below)]; rfl
      rw [ite_eq_right below, ite_eq_right below, zero]
      by_cases same : lane.1.val = tables seating
      · rw [ite_eq_left same, ite_eq_left same, Rat.div_def]; grind
      · rw [ite_eq_right same, ite_eq_right same]; grind
  have sum : listSum (lanes n) (share n seating) = 1 := by
    rw [listSum_congr (lanes n) (fun lane _ => pointwise lane), listSum_add, listSum_scale_right,
      listSum_add, Probability.Linear.Rational.listSum_scale_left,
      listSum_count seating
        (fun label member => by have := valid.label_lt label member; omega),
      listSum_below (tables seating) (by omega), listSum_lane (tables seating) (by omega)]
    grind
  unfold laneTotal
  rw [show (weightsAt n seating) =
      fun lane => NNReal.ofReal (Dedekind.selection.ofRat (share n seating lane))
      from funext (seatWeights_eval n seating),
    NNReal.listSum_ofReal_ofRat (lanes n) (share n seating)
      (fun lane _ => share_nonneg valid fits lane),
    sum, NNReal.ofReal_ofRat_of_nonnegative (by decide)]
  exact NNReal.ofRat_one

private theorem share_zero_pos (valid : Valid seating) (lane : Lane n) (zero : lane.1.val = 0) :
    0 < share n seating lane := by
  by_cases below : lane.1.val < tables seating
  · unfold share
    rw [ite_eq_left ((count_pos_iff valid lane).mpr below)]
    have := count_ge_one valid lane below
    exact div_total_pos seating (by grind)
  · have none : tables seating = 0 := by omega
    have occupiedEq := occupied_eq (n := n) valid (by omega)
    have notBelow : ¬(lane.1.val : Rat) < (tables seating : Rat) := by
      rw [zero, none]; exact Rat.lt_irrefl
    have notAbove : ¬(tables seating : Rat) < (lane.1.val : Rat) := by
      rw [zero, none]; exact Rat.lt_irrefl
    unfold share
    rw [ite_eq_right (mt (count_pos_iff valid lane).mp below), occupiedEq, ite_eq_right notBelow,
      ite_eq_right notAbove]
    have := Rat.natCast_nonneg (a := tables seating)
    exact div_total_pos seating (by grind)

/-- Lane zero has nonzero weight at every valid seating, at any horizon: it is
occupied once an item is seated, and it is the next table before that. -/
@[trust_claim] theorem seatWeights_zero (valid : Valid seating) (lane : Lane n)
    (zero : lane.1.val = 0) : weightsAt n seating lane ≠ NNReal.zero := by
  intro vanishes
  have positive := share_zero_pos valid lane zero
  have real := toReal_share (Rat.le_of_lt positive)
  rw [← seatWeights_eval, vanishes, NNReal.toReal_zero, ← Dedekind.ofRat_zero] at real
  have strict := (Dedekind.ofRat_lt_iff 0 (share n seating lane)).mpr positive
  rw [← real] at strict
  exact Dedekind.lt_irrefl _ strict

/-- Seating the next item at a lane of nonzero weight keeps the seating valid,
at any horizon. -/
@[trust_claim] theorem seatWeights_valid (valid : Valid seating) (lane : Lane n)
    (supported : weightsAt n seating lane ≠ NNReal.zero) : Valid (seating ++ [lane.1.val]) :=
  (valid.append
    (Nat.le_of_not_lt fun beyond => supported (seatWeights_padding valid lane beyond))).1

end Examples.Studies.PitmanYor
