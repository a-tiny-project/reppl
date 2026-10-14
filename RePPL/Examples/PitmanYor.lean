import RePPL.Ch.Semantics.Lanes
import RePPL.Ch.Semantics.LiteralSum
import Problib.Real.Nonnegative.ListSum
import Trust.Claim

/-! # A Pitman–Yor restaurant's seat weights, as Church code

`seatWeights n` is the Pitman–Yor predictive at `θ = 1`, `d = 1/2` on `n + 1` lanes from
the runtime list of labels: `(c_j - 1/2)/(t + 1)` at an occupied lane, `(1 + K/2)/(t + 1)` at
lane `K`, zero past it. `seatWeights_eval` reads it on every list; the rest is the rule on
valid seatings within the horizon.
-/

set_option autoImplicit false

namespace RePPL.Examples.PitmanYor

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Real Problib.Real.Construction
open Problib.Linear.Rational (listSum listSum_add listSum_congr listSum_scale_right
  listSum_indicator)

/-! ### Seatings -/

/-- The number of tables a seating has opened: one past its largest label. -/
def tables (seating : List Nat) : Nat :=
  seating.foldl (fun frontier label => max frontier (label + 1)) 0

/-- A valid seating: each item joins an open table or opens the next one. -/
inductive Valid : List Nat → Prop
  | nil : Valid []
  | snoc {seating : List Nat} {label : Nat} :
      Valid seating → label ≤ tables seating → Valid (seating ++ [label])

theorem tables_snoc (seating : List Nat) (label : Nat) :
    tables (seating ++ [label]) = max (tables seating) (label + 1) := by
  simp only [tables, List.foldl_append, List.foldl_cons, List.foldl_nil]

namespace Valid

variable {seating : List Nat}

/-- Every label names an open table. -/
theorem label_lt (valid : Valid seating) : ∀ label ∈ seating, label < tables seating := by
  induction valid with
  | nil => intro _ member; cases member
  | @snoc seating new _ _ previous =>
      intro label member
      rw [tables_snoc]
      rcases List.mem_append.mp member with inner | last
      · have := previous label inner; omega
      · rw [List.mem_singleton.mp last]; omega

/-- Every open table holds an item. -/
theorem count_pos (valid : Valid seating) : ∀ table < tables seating, 0 < seating.count table := by
  induction valid with
  | nil => intro _ below; simp [tables] at below
  | @snoc seating new _ bound previous =>
      intro table below
      rw [tables_snoc] at below
      rw [List.count_append, List.count_singleton]
      by_cases open_ : table < tables seating
      · have := previous table open_; omega
      · have same : new = table := by omega
        simp [same]

/-- No item sits at or beyond the table count. -/
theorem count_eq_zero (valid : Valid seating) {table : Nat} (beyond : tables seating ≤ table) :
    seating.count table = 0 :=
  List.count_eq_zero.mpr fun member => by have := valid.label_lt table member; omega

/-- A seating has at most as many tables as items. -/
theorem tables_le_length (valid : Valid seating) : tables seating ≤ seating.length := by
  induction valid with
  | nil => simp [tables]
  | @snoc seating new _ bound previous =>
      rw [tables_snoc, List.length_append, List.length_singleton]; omega

/-- Seating an item at an open table or the next one keeps the seating valid,
and opens a table exactly when the item takes the next one. -/
@[trust_claim] theorem append (valid : Valid seating) {label : Nat}
    (bound : label ≤ tables seating) :
    Valid (seating ++ [label]) ∧
      tables (seating ++ [label]) =
        if label = tables seating then tables seating + 1 else tables seating := by
  refine ⟨.snoc valid bound, ?_⟩
  rw [tables_snoc]
  split <;> omega

end Valid

/-! ### The Church code -/

variable (n : Nat)

/-- A lane of the seat draw. -/
abbrev Lane := Shape.Index [n + 1]

/-- Lane `j`'s label, a literal tensor of naturals. -/
def laneLabels {context : Ctx} : Val context (.tensor [n + 1] .nat) :=
  .literal (.tensor [n + 1] .nat) fun lane : Fin (n + 1) => lane.val

/-- Lane `j`'s number as a real, a literal tensor of rationals. -/
def lanePositions {context : Ctx} : Val context (.tensor [n + 1] .real) :=
  .literal (.tensor [n + 1] .real) fun lane : Fin (n + 1) => (lane.val : Rat)

/-- The items at each lane's table: a fold over the seating per lane. -/
def laneCounts : Val [.list .nat] (.tensor [n + 1] .real) :=
  .tabulate (.listFold
    (.lam (.lam (.ite (.natEq (.var (.tail .head)) (.tensorIndex (laneLabels n)
        (.var (.tail (.tail .head)))))
      (.realAdd (.var .head) (.real 1)) (.var .head))))
    (.real 0) (.var (.tail .head)))

/-- The occupied lanes: the lanes with a positive count. -/
def tableCount : Val [.tensor [n + 1] .real, .list .nat] .real :=
  .reduce .sum .real (.tabulate (.ite
    (.realLt (.real 0) (.tensorIndex (.var (.tail .head)) (.var .head))) (.real 1) (.real 0)))

/-- The predictive's denominator `t + θ`, at `θ = 1`: one plus the items. -/
def denominator : Val [.real, .tensor [n + 1] .real, .list .nat] .real :=
  .listFold (.lam (.lam (.realAdd (.var .head) (.real 1)))) (.real 1)
    (.var (.tail (.tail .head)))

/-- Each lane's weight from the shared counts, table count and denominator. -/
def laneWeights : Val [.real, .real, .tensor [n + 1] .real, .list .nat]
    (.tensor [n + 1] .nnreal) :=
  let count : Val [.index [n + 1], .real, .real, .tensor [n + 1] .real, .list .nat] .real :=
    .tensorIndex (.var (.tail (.tail (.tail .head)))) (.var .head)
  let tables : Val [.index [n + 1], .real, .real, .tensor [n + 1] .real, .list .nat] .real :=
    .var (.tail (.tail .head))
  let total : Val [.index [n + 1], .real, .real, .tensor [n + 1] .real, .list .nat] .real :=
    .var (.tail .head)
  let position := .tensorIndex (lanePositions n) (.var .head)
  .tabulate (.toNNReal (.ite (.realLt (.real 0) count)
    (.realDiv (.realSub count (.real (1 / 2))) total)
    (.ite (.realLt position tables) (.real 0)
      (.ite (.realLt tables position) (.real 0)
        (.realDiv (.realAdd (.real 1) (.realMul (.real (1 / 2)) tables)) total)))))

/-- The Pitman–Yor predictive at `θ = 1`, `d = 1/2` on `n + 1` lanes, from the
seating. -/
@[trust_claim] def seatWeights : Val [.list .nat] (.tensor [n + 1] .nnreal) :=
  .app (.lam (.app (.lam (.app (.lam (laneWeights n)) (denominator n))) (tableCount n)))
    (laneCounts n)

theorem seatWeights_pure : Pure (seatWeights n) := rfl

/-- The weights at a seating. -/
noncomputable def weightsAt (seating : List Nat) : Lane n → NNReal :=
  (seatWeights n).eval base (seatWeights_pure n) (seating, ())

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
  if 0 < count n seating lane then
    (count n seating lane - 1 / 2) / ((seating.length : Rat) + 1)
  else if (lane.1.val : Rat) < occupied n seating then 0
  else if occupied n seating < (lane.1.val : Rat) then 0
  else (1 + 1 / 2 * occupied n seating) / ((seating.length : Rat) + 1)

private theorem lanePositions_eval {context : Ctx} (pure : Pure (lanePositions n (context := context)))
    (environment : Env base context) (lane : Lane n) :
    (lanePositions n).eval base pure environment lane = base.realLiteral (lane.1.val : Rat) := rfl

private theorem countFold (seating : List Nat) (label : Nat) :
    seating.foldr (fun item value =>
        bif Nat.beq item label then base.realAdd value (base.realLiteral 1) else value)
      (base.realLiteral 0) = base.realLiteral (seating.count label : Rat) := by
  induction seating with
  | nil => rfl
  | cons item rest previous =>
      rw [List.foldr_cons, previous, List.count_cons]
      by_cases same : item = label
      · subst same
        rw [Nat.beq_refl, ite_eq_left (beq_self_eq_true item)]
        show Dedekind.add _ _ = Dedekind.selection.ofRat _
        rw [show ((rest.count item + 1 : Nat) : Rat) = (rest.count item : Rat) + 1 by push_cast; rfl]
        exact (Dedekind.ofRat_add _ _).symm
      · have differs : Nat.beq item label = false := by
          cases equal : Nat.beq item label
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true equal) same
        rw [differs, ite_eq_right (fun equal => same ((Nat.beq_eq_true_eq item label) ▸ equal))]
        rfl

/-- A lane's count, read through the code's fold. -/
@[trust_claim] theorem laneCounts_eval (seating : List Nat) (lane : Lane n) :
    (laneCounts n).eval base rfl (seating, ()) lane =
      base.realLiteral (count n seating lane) := by
  refine Eq.trans ?_ (countFold seating lane.1.val)
  simp only [laneCounts, Phrase.eval, Var.get]
  congr 1
  funext item value
  try simp only [Phrase.eval, Var.get]
  split
  next same => rw [show Nat.beq item lane.1.val = true from same]; rfl
  next differs => rw [show Nat.beq item lane.1.val = false from differs]; rfl

/-- The occupied-lane count, read through the code's sum. -/
@[trust_claim] theorem tableCount_eval (seating : List Nat) :
    (tableCount n).eval base rfl
        (fun lane => base.realLiteral (count n seating lane), seating, ()) =
      base.realLiteral (occupied n seating) := by
  refine Eq.trans ?_
    (realAdd_fold_ofRat (lanes n) fun lane => if 0 < count n seating lane then 1 else 0)
  change List.foldr _ _ (lanes n) = _
  congr 1
  funext lane total
  simp only [Phrase.eval, Var.get, realLt_ofRat]
  by_cases positive : 0 < count n seating lane <;>
    simp only [positive, decide_true, decide_false, ↓reduceIte] <;> rfl

/-- The denominator, read through the code's fold. -/
@[trust_claim] theorem denominator_eval (tables : base.real) (counts : Lane n → base.real)
    (seating : List Nat) :
    (denominator n).eval base rfl (tables, counts, seating, ()) =
      base.realLiteral ((seating.length : Rat) + 1) := by
  show seating.foldr (fun _ value => base.realAdd value (base.realLiteral 1))
    (base.realLiteral 1) = _
  induction seating with
  | nil =>
      show Dedekind.selection.ofRat 1 = Dedekind.selection.ofRat (((0 : Nat) : Rat) + 1)
      simp [Rat.zero_add]
  | cons label rest previous =>
      rw [List.foldr_cons, previous]
      refine (Dedekind.ofRat_add ((rest.length : Rat) + 1) 1).symm.trans
        (congrArg Dedekind.selection.ofRat ?_)
      rw [List.length_cons]
      push_cast
      try rfl

/-- The weights are the clamped rational shares, at every list. -/
@[trust_claim] theorem seatWeights_eval (seating : List Nat) (lane : Lane n) :
    weightsAt n seating lane =
      NNReal.ofReal (Dedekind.selection.ofRat (share n seating lane)) := by
  have counts : (laneCounts n).eval base rfl (seating, ()) =
      fun lane => base.realLiteral (count n seating lane) := funext (laneCounts_eval n seating)
  unfold weightsAt
  simp only [seatWeights, Phrase.eval]
  rw [counts, tableCount_eval, denominator_eval]
  simp only [laneWeights, Phrase.eval, Var.get, lanePositions_eval, realLt_ofRat]
  unfold share
  by_cases first : 0 < count n seating lane
  · simp only [first, decide_true, ↓reduceIte]
    rw [Dedekind.ofRat_div, Dedekind.ofRat_sub (count n seating lane) (1 / 2)] <;> rfl
  by_cases second : (lane.1.val : Rat) < occupied n seating
  · simp only [first, second, decide_true, decide_false, ↓reduceIte] <;> rfl
  by_cases third : occupied n seating < (lane.1.val : Rat)
  · simp only [first, second, third, decide_true, decide_false, ↓reduceIte] <;> rfl
  simp only [first, second, third, decide_false, ↓reduceIte]
  rw [Dedekind.ofRat_div, Dedekind.ofRat_add 1 (1 / 2 * occupied n seating),
    Dedekind.ofRat_mul (1 / 2) (occupied n seating)] <;> rfl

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
        (fun lane _ => ite_eq_right (Nat.not_lt_zero _)), Problib.Linear.Rational.listSum_zero]
      rfl
  | succ table previous =>
      rw [listSum_congr (lanes n) (right := fun lane =>
          (if lane.1.val < table then 1 else 0) + (if lane.1.val = table then 1 else 0))
        (fun lane _ => by grind),
        listSum_add, previous (by omega), listSum_lane table (by omega)]
      push_cast; rfl

private theorem listSum_count (seating : List Nat) (within : ∀ label ∈ seating, label < n + 1) :
    listSum (lanes n) (fun lane => count n seating lane) = (seating.length : Rat) := by
  induction seating with
  | nil =>
      rw [listSum_congr (lanes n) (left := fun lane => count n [] lane)
        (right := fun _ => (0 : Rat)) (fun lane _ => by simp [count]),
        Problib.Linear.Rational.listSum_zero]
      simp
  | cons label rest previous =>
      have step : ∀ lane : Lane n, count n (label :: rest) lane =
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
        (count n seating lane - 1 / 2) / ((seating.length : Rat) + 1) else 0) +
      (if lane.1.val = tables seating then
        (1 + 1 / 2 * (tables seating : Rat)) / ((seating.length : Rat) + 1) else 0) := by
  have occupiedEq := occupied_eq valid
    (Nat.le_succ_of_le (Nat.le_trans valid.tables_le_length fits))
  unfold share
  rw [occupiedEq]
  by_cases below : lane.1.val < tables seating
  · rw [ite_eq_left ((count_pos_iff valid lane).mpr below), ite_eq_left below,
      ite_eq_right (Nat.ne_of_lt below), Rat.add_zero]
  · rw [ite_eq_right (mt (count_pos_iff valid lane).mp below), ite_eq_right below, Rat.zero_add]
    by_cases same : lane.1.val = tables seating
    · rw [ite_eq_left same, ite_eq_right (by rw [same]; exact Rat.lt_irrefl),
        ite_eq_right (by rw [same]; exact Rat.lt_irrefl)]
    · have strictly : (tables seating : Rat) < (lane.1.val : Rat) :=
        Rat.natCast_lt_natCast.mpr (by omega)
      rw [ite_eq_right same, ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt strictly)), ite_eq_left strictly]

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
  NNReal.toReal_ofReal (by rw [← Dedekind.ofRat_zero]; exact (Dedekind.ofRat_le_iff 0 value).mpr nonneg)

/-- An occupied lane's weight is the predictive `(c_j - 1/2)/(t + 1)`, exactly:
the code's clamp at zero is inactive there. -/
@[trust_claim] theorem seatWeights_occupied (valid : Valid seating) (lane : Lane n)
    (below : lane.1.val < tables seating) :
    (weightsAt n seating lane).toReal = Dedekind.selection.ofRat
      ((count n seating lane - 1 / 2) / ((seating.length : Rat) + 1)) := by
  have positive := (count_pos_iff valid lane).mpr below
  have counted := count_ge_one valid lane below
  have shareEq : share n seating lane =
      (count n seating lane - 1 / 2) / ((seating.length : Rat) + 1) := by
    unfold share; rw [ite_eq_left positive]
  rw [seatWeights_eval, shareEq, toReal_share (div_total_nonneg seating (by grind))]

/-- The next lane's weight is the new-table predictive `(1 + K/2)/(t + 1)`. -/
@[trust_claim] theorem seatWeights_new (valid : Valid seating) (fits : seating.length ≤ n)
    (lane : Lane n) (next : lane.1.val = tables seating) :
    (weightsAt n seating lane).toReal = Dedekind.selection.ofRat
      ((1 + 1 / 2 * (tables seating : Rat)) / ((seating.length : Rat) + 1)) := by
  have shareEq : share n seating lane =
      (1 + 1 / 2 * (tables seating : Rat)) / ((seating.length : Rat) + 1) := by
    rw [share_valid valid fits, ite_eq_right (by omega), ite_eq_left next, Rat.zero_add]
  have := Rat.natCast_nonneg (a := tables seating)
  rw [seatWeights_eval, shareEq, toReal_share (div_total_nonneg seating (by grind))]

/-- Every lane beyond the next has weight zero. -/
@[trust_claim] theorem seatWeights_padding (valid : Valid seating) (lane : Lane n)
    (beyond : tables seating < lane.1.val) :
    weightsAt n seating lane = NNReal.zero := by
  have within : tables seating ≤ n + 1 := by have := lane.1.isLt; omega
  have zero : ¬0 < count n seating lane := mt (count_pos_iff valid lane).mp (by omega)
  have strictly : occupied n seating < (lane.1.val : Rat) := by
    rw [occupied_eq valid within]; exact Rat.natCast_lt_natCast.mpr beyond
  have shareEq : share n seating lane = 0 := by
    unfold share
    rw [ite_eq_right zero, ite_eq_right (Rat.not_lt.mpr (Rat.le_of_lt strictly)), ite_eq_left strictly]
  rw [seatWeights_eval, shareEq, NNReal.ofReal_ofRat_of_nonnegative Rat.le_refl, NNReal.ofRat_zero]

/-- A lane has positive weight exactly when it is occupied or the next. -/
@[trust_claim] theorem seatWeights_support (valid : Valid seating) (fits : seating.length ≤ n)
    (lane : Lane n) :
    weightsAt n seating lane ≠ NNReal.zero ↔ lane.1.val ≤ tables seating := by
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
  have inverse := Rat.mul_inv_cancel ((seating.length : Rat) + 1)
    (Rat.ne_of_gt (total_pos seating))
  have pointwise : ∀ lane : Lane n, share n seating lane =
      (count n seating lane + (-1 / 2) * (if lane.1.val < tables seating then 1 else 0)) *
          ((seating.length : Rat) + 1)⁻¹ +
        (if lane.1.val = tables seating then
          (1 + 1 / 2 * (tables seating : Rat)) * ((seating.length : Rat) + 1)⁻¹ else 0) := by
    intro lane
    rw [share_valid valid fits]
    by_cases below : lane.1.val < tables seating
    · rw [ite_eq_left below, ite_eq_left below, ite_eq_right (Nat.ne_of_lt below), ite_eq_right (Nat.ne_of_lt below),
        Rat.div_def]
      grind
    · have zero : count n seating lane = 0 := by
        unfold count; rw [valid.count_eq_zero (Nat.le_of_not_lt below)]; rfl
      rw [ite_eq_right below, ite_eq_right below, zero]
      by_cases same : lane.1.val = tables seating
      · rw [ite_eq_left same, ite_eq_left same, Rat.div_def]; grind
      · rw [ite_eq_right same, ite_eq_right same]; grind
  have sum : listSum (lanes n) (share n seating) = 1 := by
    rw [listSum_congr (lanes n) (fun lane _ => pointwise lane), listSum_add, listSum_scale_right,
      listSum_add, Problib.Linear.Rational.listSum_scale_left,
      listSum_count seating (fun label member => by have := valid.label_lt label member; omega),
      listSum_below (tables seating) (by omega), listSum_lane (tables seating) (by omega)]
    grind
  unfold laneTotal
  rw [show (weightsAt n seating) =
      fun lane => NNReal.ofReal (Dedekind.selection.ofRat (share n seating lane)) from
    funext (seatWeights_eval n seating),
    NNReal.listSum_ofReal_ofRat (lanes n) (share n seating) (fun lane _ => share_nonneg valid fits lane), sum,
    NNReal.ofReal_ofRat_of_nonnegative (by decide)]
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
  (valid.append (Nat.le_of_not_lt fun beyond =>
    supported (seatWeights_padding valid lane beyond))).1

/-- Seating the next item at a lane the weights support keeps the seating
valid, and opens a table exactly at the next lane. -/
@[trust_claim] theorem seatWeights_append (valid : Valid seating) (fits : seating.length ≤ n)
    (lane : Lane n) (supported : weightsAt n seating lane ≠ NNReal.zero) :
    Valid (seating ++ [lane.1.val]) ∧
      tables (seating ++ [lane.1.val]) =
        if lane.1.val = tables seating then tables seating + 1 else tables seating :=
  valid.append ((seatWeights_support valid fits lane).mp supported)

end RePPL.Examples.PitmanYor
