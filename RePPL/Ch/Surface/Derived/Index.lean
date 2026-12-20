module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax
import RePPL.Ch.Surface.Core
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

namespace Checked

/-- Every checked arm retains its wrapped index. -/
def _root_.RePPL.Ch.Syntax.Core.Checked.wrap {n : Nat} :
    (Syntax.Type.Shape.Index [n] ⊕ Syntax.Type.Shape.Index [n]) ⊕ Syntax.Type.Shape.Index [n] →
      Syntax.Type.Shape.Index [n]
  | .inl (.inl index) | .inl (.inr index) | .inr index => index

/-- Clamp below to zero and above to the last position. -/
def _root_.RePPL.Ch.Syntax.Core.Checked.clamp {n : Nat} [NeZero n] :
    (Syntax.Type.Shape.Index [n] ⊕ Syntax.Type.Shape.Index [n]) ⊕ Syntax.Type.Shape.Index [n] →
      Syntax.Type.Shape.Index [n]
  | .inl (.inl _) => (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, ())
  | .inl (.inr _) => (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) (by decide)⟩, ())
  | .inr index => index

end Checked

namespace Val

/-- Wrap is a Church sum elimination, independent of the arithmetic operator. -/
def _root_.RePPL.Ch.Syntax.Core.Val.wrap {context : Syntax.Core.Ctx} {n : Nat}
    (value : Syntax.Core.Val context (Syntax.Core.Checked n)) :
    Syntax.Core.Val context (.index [n]) :=
  ch% match value with
    | inl outside =>
      match outside with
      | inl below => below
      | inr above => above
    | inr inside => inside

/-- Clamp is a Church sum elimination with literal endpoints. -/
def _root_.RePPL.Ch.Syntax.Core.Val.clampIndex {context : Syntax.Core.Ctx} {n : Nat} [NeZero n]
    (value : Syntax.Core.Val context (Syntax.Core.Checked n)) :
    Syntax.Core.Val context (.index [n]) :=
  let first : Syntax.Type.Shape.Index [n] := (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, ())
  let last : Syntax.Type.Shape.Index [n] :=
    (⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) (by decide)⟩, ())
  ch% match value with
    | inl outside =>
      match outside with
      | inl _ => first
      | inr _ => last
    | inr inside => inside

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Val.wrap_pure {context : Syntax.Core.Ctx}
    {n : Nat} {value : Syntax.Core.Val context (Syntax.Core.Checked n)}
    (pure : Syntax.Core.Pure value) : Syntax.Core.Pure (Syntax.Core.Val.wrap value) := by
  simpa [Syntax.Core.Pure, Syntax.Core.Val.wrap, Syntax.Core.Phrase.admitted, Syntax.Core.Checked,
    Syntax.Type.Ty.total] using pure

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Val.clampIndex_pure {context : Syntax.Core.Ctx}
    {n : Nat} [NeZero n] {value : Syntax.Core.Val context (Syntax.Core.Checked n)}
    (pure : Syntax.Core.Pure value) : Syntax.Core.Pure (Syntax.Core.Val.clampIndex value) := by
  simpa [Syntax.Core.Pure, Syntax.Core.Val.clampIndex, Syntax.Core.Phrase.admitted,
    Syntax.Core.Checked, Syntax.Type.Ty.total] using pure

/-- The sum elimination returns the witness of the checked value. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Val.wrap_eval (base : Syntax.Core.Base)
    {context : Syntax.Core.Ctx} {n : Nat} (value : Syntax.Core.Val context (Syntax.Core.Checked n))
    (pure : Syntax.Core.Pure value) (environment : Syntax.Core.Env base context) :
    (Syntax.Core.Val.wrap value).eval base (Syntax.Core.Val.wrap_pure pure) environment =
      Syntax.Core.Checked.wrap (value.eval base pure environment) := by
  simp only [Syntax.Core.Val.wrap, phrase_eval, Syntax.Core.Var.get]
  cases value.eval base pure environment with
  | inl outside => cases outside <;> rfl
  | inr inside => rfl

/-- The sum elimination clamps according to the side recorded in the value. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Val.clampIndex_eval (base : Syntax.Core.Base)
    {context : Syntax.Core.Ctx} {n : Nat} [NeZero n]
    (value : Syntax.Core.Val context (Syntax.Core.Checked n)) (pure : Syntax.Core.Pure value)
    (environment : Syntax.Core.Env base context) :
    (Syntax.Core.Val.clampIndex value).eval base (Syntax.Core.Val.clampIndex_pure pure)
        environment = Syntax.Core.Checked.clamp (value.eval base pure environment) := by
  simp only [Syntax.Core.Val.clampIndex, phrase_eval, Syntax.Core.Var.get]
  cases value.eval base pure environment with
  | inl outside => cases outside <;> rfl
  | inr inside => rfl

/-- Checked arithmetic evaluates its operands and applies the exact index map. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Val.indexArith_eval (base : Syntax.Core.Base)
    {context : Syntax.Core.Ctx} {n m : Nat} (op : Syntax.Core.IndexArith)
    (left : Syntax.Core.Val context (.index [n])) (right : Syntax.Core.Val context (.index [m]))
    (leftPure : Syntax.Core.Pure left) (rightPure : Syntax.Core.Pure right)
    (environment : Syntax.Core.Env base context) :
    (Syntax.Core.Val.indexArith op left right).eval base
        (Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩) environment =
      op.eval (left.eval base leftPure environment) (right.eval base rightPure environment) := by
  simp only [phrase_eval]

end Val

namespace IndexArith

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.IndexArith.add_inside {n m : Nat}
    (i : Syntax.Type.Shape.Index [n]) (j : Syntax.Type.Shape.Index [m])
    (bound : i.1.val + j.1.val < n) :
    Syntax.Core.IndexArith.add.eval i j = .inr (⟨i.1.val + j.1.val, bound⟩, ()) := by
  simp only [Syntax.Core.IndexArith.eval, dite_eq_left bound]

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.IndexArith.add_above {n m : Nat}
    (i : Syntax.Type.Shape.Index [n]) (j : Syntax.Type.Shape.Index [m])
    (bound : n ≤ i.1.val + j.1.val) :
    Syntax.Core.IndexArith.add.eval i j =
      .inl (.inr (⟨(i.1.val + j.1.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.1.isLt)⟩, ())) := by
  simp only [Syntax.Core.IndexArith.eval, dite_eq_right (Nat.not_lt.mpr bound)]

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.IndexArith.sub_inside {n m : Nat}
    (i : Syntax.Type.Shape.Index [n]) (j : Syntax.Type.Shape.Index [m])
    (bound : j.1.val ≤ i.1.val) :
    Syntax.Core.IndexArith.sub.eval i j =
      .inr (⟨i.1.val - j.1.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.1.isLt⟩, ()) := by
  simp only [Syntax.Core.IndexArith.eval, dite_eq_left bound]

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.IndexArith.sub_below {n m : Nat}
    (i : Syntax.Type.Shape.Index [n]) (j : Syntax.Type.Shape.Index [m])
    (bound : i.1.val < j.1.val) :
    Syntax.Core.IndexArith.sub.eval i j =
      .inl (.inl
        (⟨(i.1.val + n - j.1.val % n) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.1.isLt)⟩, ())) := by
  simp only [Syntax.Core.IndexArith.eval, dite_eq_right (Nat.not_le.mpr bound)]

/-- Wrapping addition gives its exact natural remainder. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.IndexArith.wrap_add {n m : Nat}
    (i : Syntax.Type.Shape.Index [n]) (j : Syntax.Type.Shape.Index [m]) :
    (Syntax.Core.Checked.wrap (Syntax.Core.IndexArith.add.eval i j)).1.val =
      (i.1.val + j.1.val) % n := by
  simp only [Syntax.Core.IndexArith.eval]
  split
  · rename_i bound
    exact (Nat.mod_eq_of_lt bound).symm
  · rfl

/-- The natural formula gives the Euclidean remainder of a difference,
even when the offset spans several copies of the left extent. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.IndexArith.wrap_sub {n m : Nat}
    (i : Syntax.Type.Shape.Index [n]) (j : Syntax.Type.Shape.Index [m]) :
    (Syntax.Core.Checked.wrap (Syntax.Core.IndexArith.sub.eval i j)).1.val =
      (i.1.val + n - j.1.val % n) % n := by
  simp only [Syntax.Core.IndexArith.eval]
  split
  · rename_i inside
    have jbound : j.1.val < n := Nat.lt_of_le_of_lt inside i.1.isLt
    rw [Nat.mod_eq_of_lt jbound]
    have same : i.1.val + n - j.1.val = (i.1.val - j.1.val) + n := by omega
    rw [same, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.1.isLt)]
    rfl
  · rfl

/-- Wrapping subtraction is the Euclidean integer remainder, rather than
the remainder of truncated natural subtraction. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.IndexArith.wrap_sub_euclidean {n m : Nat}
    (i : Syntax.Type.Shape.Index [n]) (j : Syntax.Type.Shape.Index [m]) :
    ((Syntax.Core.Checked.wrap (Syntax.Core.IndexArith.sub.eval i j)).1.val : Int) =
      ((i.1.val : Int) - (j.1.val : Int)) % (n : Int) := by
  rw [Syntax.Core.IndexArith.wrap_sub]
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
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.IndexArith.clamp_add {n m : Nat} [NeZero n]
    (i : Syntax.Type.Shape.Index [n]) (j : Syntax.Type.Shape.Index [m]) :
    (Syntax.Core.Checked.clamp (Syntax.Core.IndexArith.add.eval i j)).1.val =
      min (i.1.val + j.1.val) (n - 1) := by
  simp only [Syntax.Core.IndexArith.eval]
  split
  · rename_i inside
    change i.1.val + j.1.val = min _ _
    exact (Nat.min_eq_left (by omega)).symm
  · rename_i above
    change n - 1 = min _ _
    exact (Nat.min_eq_right (by omega)).symm

/-- Clamping subtraction is truncated natural subtraction. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.IndexArith.clamp_sub {n m : Nat} [NeZero n]
    (i : Syntax.Type.Shape.Index [n]) (j : Syntax.Type.Shape.Index [m]) :
    (Syntax.Core.Checked.clamp (Syntax.Core.IndexArith.sub.eval i j)).1.val =
      i.1.val - j.1.val := by
  simp only [Syntax.Core.IndexArith.eval]
  split
  · rfl
  · rename_i below
    change 0 = i.1.val - j.1.val
    exact (Nat.sub_eq_zero_of_le (by omega)).symm

end IndexArith

end RePPL.Ch
