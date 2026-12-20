module

public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.PitmanYor.Runtime
public import RePPL.Ch.Meaning.Safe.FirstOrder
import RePPL.Ch.Meaning.Fold.Rule
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.UrnCollapse

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open RePPL.Distributions.PitmanYor
open Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder

abbrev seatingStrength : Val [.list (.real .all), .real .positive] (.real .all) :=
  ch% α, shape ⊢ toReal α

abbrev seatingDiscount : Val [.list (.real .all), .real .positive] (.real .all) := ch% 0

abbrev seatingStepDraw : Code [.list .nat, .list (.real .all), .real .positive] .prob .nat :=
  RePPL.Distributions.Categorical.Runtime.Call.call
    (Runtime.seatParameters seatingStrength seatingDiscount)

ch def seatingAppend (α : ℝ>0) (shape : List ℝ) (labels : List ℕ) (label : ℕ) ⊢ List ℕ :=
  labels ++ [label]

def seating : Code [.list (.real .all), .real .positive] .prob (.list .nat) :=
  let drawLabel := seatingStepDraw.rename (Renaming.weaken (.real .all))
  ch% observations ⊢ do
    let mut labels : List ℕ := []
    for _ in observations do
      let label ← drawLabel
      labels := labels ++ [label]
    return labels

abbrev seatingContext : FirstOrderContext [.list (.real .all), .real .positive] :=
  .cons (.list (.real .all)) (.cons (.real .positive) .nil)

theorem seatingMeaning : FirstOrderInterpretation seatingContext (.list .nat) seating := by
  refine ⟨Meaning.Fold.Rule.Fold.foldM_safe (Meaning.Safe.ret Meaning.Safe.listNil) ?_
    (Meaning.Safe.of_pure rfl _)⟩
  exact Meaning.Safe.bind
    (Meaning.Safe.rename _ _ (Runtime.seatCall_safe (θ := seatingStrength)
      (d := seatingDiscount) rfl rfl))
    (Meaning.Safe.ret (Meaning.Safe.of_pure rfl _))

@[safe_rule] theorem seating_safe : Meaning.Safe seating Probability.Measure.Set.univ :=
  seatingMeaning.safe

end Examples.Studies.RecursiveMemo.UrnCollapse
