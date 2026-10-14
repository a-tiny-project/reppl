import RePPL.Ch.Syntax
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch

namespace Checked

/-- Every checked arm retains its wrapped index. -/
def wrap {n : Nat} : (Shape.Index [n] ⊕ Shape.Index [n]) ⊕ Shape.Index [n] → Shape.Index [n]
  | .inl (.inl index) | .inl (.inr index) | .inr index => index

/-- Clamp below to zero and above to the last position. -/
def clamp {n : Nat} [NeZero n] :
    (Shape.Index [n] ⊕ Shape.Index [n]) ⊕ Shape.Index [n] → Shape.Index [n]
  | .inl (.inl _) => (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, ())
  | .inl (.inr _) => (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) (by decide)⟩, ())
  | .inr index => index

end Checked

namespace Val

/-- Wrap is a Church sum elimination, independent of the arithmetic operator. -/
def wrap {context : Ctx} {n : Nat} (value : Val context (Checked n)) :
    Val context (.index [n]) :=
  .valueSumCases value
    (.valueSumCases (.var .head) (.var .head) (.var .head)) (.var .head)

/-- Clamp is a Church sum elimination with literal endpoints. -/
def clamp {context : Ctx} {n : Nat} [NeZero n] (value : Val context (Checked n)) :
    Val context (.index [n]) :=
  .valueSumCases value
    (.valueSumCases (.var .head)
      (.literal (.index [n]) (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, ()))
      (.literal (.index [n])
        (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) (by decide)⟩, ())))
    (.var .head)

@[trust_claim] theorem wrap_pure {context : Ctx} {n : Nat} {value : Val context (Checked n)}
    (pure : Pure value) : Pure (wrap value) := by
  simpa [Pure, wrap, Phrase.admitted, Checked, Ty.total] using pure

@[trust_claim] theorem clamp_pure {context : Ctx} {n : Nat} [NeZero n] {value : Val context (Checked n)}
    (pure : Pure value) : Pure (clamp value) := by
  simpa [Pure, clamp, Phrase.admitted, Checked, Ty.total] using pure

/-- The sum elimination returns the witness of the checked value. -/
@[trust_claim] theorem wrap_eval (base : Base) {context : Ctx} {n : Nat}
    (value : Val context (Checked n)) (pure : Pure value) (environment : Env base context) :
    (wrap value).eval base (wrap_pure pure) environment =
      Checked.wrap (value.eval base pure environment) := by
  simp only [wrap, Phrase.eval, Var.get]
  cases value.eval base pure environment with
  | inl outside => cases outside <;> rfl
  | inr inside => rfl

/-- The sum elimination clamps according to the side recorded in the value. -/
@[trust_claim] theorem clamp_eval (base : Base) {context : Ctx} {n : Nat} [NeZero n]
    (value : Val context (Checked n)) (pure : Pure value) (environment : Env base context) :
    (clamp value).eval base (clamp_pure pure) environment =
      Checked.clamp (value.eval base pure environment) := by
  simp only [clamp, Phrase.eval, Var.get]
  cases value.eval base pure environment with
  | inl outside => cases outside <;> rfl
  | inr inside => rfl

/-- Checked arithmetic evaluates its operands and applies the exact index map. -/
@[trust_claim] theorem indexArith_eval (base : Base) {context : Ctx} {n m : Nat} (op : IndexArith)
    (left : Val context (.index [n])) (right : Val context (.index [m]))
    (leftPure : Pure left) (rightPure : Pure right) (environment : Env base context) :
    (indexArith op left right).eval base (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) environment =
      op.eval (left.eval base leftPure environment) (right.eval base rightPure environment) := rfl

end Val

namespace IndexArith

@[trust_claim] theorem add_inside {n m : Nat} (i : Shape.Index [n]) (j : Shape.Index [m])
    (bound : i.1.val + j.1.val < n) :
    IndexArith.add.eval i j = .inr (⟨i.1.val + j.1.val, bound⟩, ()) := by
  simp only [eval, dite_eq_left bound]

@[trust_claim] theorem add_above {n m : Nat} (i : Shape.Index [n]) (j : Shape.Index [m])
    (bound : n ≤ i.1.val + j.1.val) :
    IndexArith.add.eval i j =
      .inl (.inr (⟨(i.1.val + j.1.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.1.isLt)⟩, ())) := by
  simp only [eval, dite_eq_right (Nat.not_lt.mpr bound)]

@[trust_claim] theorem sub_inside {n m : Nat} (i : Shape.Index [n]) (j : Shape.Index [m])
    (bound : j.1.val ≤ i.1.val) :
    IndexArith.sub.eval i j =
      .inr (⟨i.1.val - j.1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.1.isLt⟩, ()) := by
  simp only [eval, dite_eq_left bound]

@[trust_claim] theorem sub_below {n m : Nat} (i : Shape.Index [n]) (j : Shape.Index [m])
    (bound : i.1.val < j.1.val) :
    IndexArith.sub.eval i j = .inl (.inl
      (⟨(i.1.val + n - j.1.val % n) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.1.isLt)⟩, ())) := by
  simp only [eval, dite_eq_right (Nat.not_le.mpr bound)]

/-- Wrapping addition gives its exact natural remainder. -/
@[trust_claim] theorem wrap_add {n m : Nat} (i : Shape.Index [n]) (j : Shape.Index [m]) :
    (Checked.wrap (IndexArith.add.eval i j)).1.val = (i.1.val + j.1.val) % n := by
  simp only [eval]
  split
  · rename_i bound
    exact (Nat.mod_eq_of_lt bound).symm
  · rfl

/-- The natural formula gives the Euclidean remainder of a difference,
even when the offset spans several copies of the left extent. -/
@[trust_claim] theorem wrap_sub {n m : Nat} (i : Shape.Index [n]) (j : Shape.Index [m]) :
    (Checked.wrap (IndexArith.sub.eval i j)).1.val = (i.1.val + n - j.1.val % n) % n := by
  simp only [eval]
  split
  · rename_i inside
    have jbound : j.1.val < n := Nat.lt_of_le_of_lt inside i.1.isLt
    rw [Nat.mod_eq_of_lt jbound]
    have same : i.1.val + n - j.1.val = (i.1.val - j.1.val) + n := by omega
    rw [same, Nat.add_mod_right, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.1.isLt)]
    rfl
  · rfl

/-- Wrapping subtraction is the Euclidean integer remainder, rather than
the remainder of truncated natural subtraction. -/
@[trust_claim] theorem wrap_sub_euclidean {n m : Nat} (i : Shape.Index [n]) (j : Shape.Index [m]) :
    ((Checked.wrap (IndexArith.sub.eval i j)).1.val : Int) =
      ((i.1.val : Int) - (j.1.val : Int)) % (n : Int) := by
  rw [wrap_sub]
  have remainderBound : j.1.val % n < n := Nat.mod_lt _ (Nat.zero_lt_of_lt i.1.isLt)
  have castBound : j.1.val % n ≤ i.1.val + n := by omega
  have iBound := i.1.isLt
  have iMod : (i.1.val : Int) % (n : Int) = (i.1.val : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  calc
    (((i.1.val + n - j.1.val % n) % n : Nat) : Int) =
        ((i.1.val : Int) + (n : Int) - (j.1.val : Int) % (n : Int)) % (n : Int) := by
      rw [Int.natCast_emod, Int.natCast_sub castBound, Int.natCast_add, Int.natCast_emod]
    _ = ((i.1.val : Int) - (j.1.val : Int) % (n : Int)) % (n : Int) := by
      have same : (i.1.val : Int) + (n : Int) - (j.1.val : Int) % (n : Int) =
          ((i.1.val : Int) - (j.1.val : Int) % (n : Int)) + (n : Int) := by omega
      rw [same, Int.add_emod_right]
    _ = ((i.1.val : Int) - (j.1.val : Int)) % (n : Int) := by
      rw [Int.sub_emod (i.1.val : Int) (j.1.val : Int) (n : Int), iMod]

/-- Clamping addition selects the sum or the last position. -/
@[trust_claim] theorem clamp_add {n m : Nat} [NeZero n] (i : Shape.Index [n]) (j : Shape.Index [m]) :
    (Checked.clamp (IndexArith.add.eval i j)).1.val = min (i.1.val + j.1.val) (n - 1) := by
  simp only [eval]
  split
  · rename_i inside
    change i.1.val + j.1.val = min _ _
    exact (Nat.min_eq_left (by omega)).symm
  · rename_i above
    change n - 1 = min _ _
    exact (Nat.min_eq_right (by omega)).symm

/-- Clamping subtraction is truncated natural subtraction. -/
@[trust_claim] theorem clamp_sub {n m : Nat} [NeZero n] (i : Shape.Index [n]) (j : Shape.Index [m]) :
    (Checked.clamp (IndexArith.sub.eval i j)).1.val = i.1.val - j.1.val := by
  simp only [eval]
  split
  · rfl
  · rename_i below
    change 0 = i.1.val - j.1.val
    exact (Nat.sub_eq_zero_of_le (by omega)).symm

end IndexArith

end RePPL.Ch
