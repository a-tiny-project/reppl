module

public import RePPL.Ch.Exact.Table
public import RePPL.Ch.Syntax.Shape
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Table.Categorical

open Probability.Discrete

def laneRows (count : Nat) (weights : Syntax.Type.Shape.Index [count] → Term.NNTerm) :
    Table (Syntax.Type.Shape.Index [count]) :=
  ⟨(Syntax.Type.Shape.enumerate [count]).map fun lane => (lane, weights lane)⟩

def categoricalTable? (count : Nat) (weights : Syntax.Type.Shape.Index [count] → Term.NNTerm) :
    Option (Table (Syntax.Type.Shape.Index [count])) :=
  match decided : (laneRows count weights).total.positive? with
  | some true =>
      some ((laneRows count weights).divide
        ⟨(laneRows count weights).total.val, (Term.NNTerm.positive?_sound decided).mp rfl⟩)
  | some false =>
      some (laneRows count fun _ =>
        Term.NNTerm.ofRat (Syntax.Type.Shape.reciprocalCount [count])
          (Syntax.Type.Domain.holdsRat_nonneg (Syntax.Type.Shape.reciprocalCount_nonneg [count])))
  | none => none

theorem categoricalTable?_of_positive {count : Nat}
    {weights : Syntax.Type.Shape.Index [count] → Term.NNTerm}
    (decided : (laneRows count weights).total.positive? = some true) :
    categoricalTable? count weights =
      some ((laneRows count weights).divide
        ⟨(laneRows count weights).total.val, (Term.NNTerm.positive?_sound decided).mp rfl⟩) := by
  unfold categoricalTable?
  split
  · rfl
  · rename_i other
    rw [decided] at other
    cases other
  · rename_i other
    rw [decided] at other
    cases other

theorem categoricalTable?_of_not_positive {count : Nat}
    {weights : Syntax.Type.Shape.Index [count] → Term.NNTerm}
    (decided : (laneRows count weights).total.positive? = some false) :
    categoricalTable? count weights =
      some (laneRows count fun _ =>
        Term.NNTerm.ofRat (Syntax.Type.Shape.reciprocalCount [count])
          (Syntax.Type.Domain.holdsRat_nonneg
            (Syntax.Type.Shape.reciprocalCount_nonneg [count]))) := by
  unfold categoricalTable?
  split
  · rename_i other
    rw [decided] at other
    cases other
  · rfl
  · rename_i other
    rw [decided] at other
    cases other

end RePPL.Ch.Exact.Table.Categorical
