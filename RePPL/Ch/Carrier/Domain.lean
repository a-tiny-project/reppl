module

public import Probability.Analysis.Sqrt
public import Probability.Real.Arithmetic
public import RePPL.Ch.Syntax.Type.Domain

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Domain

open Probability.Real.Construction

abbrev DomainReal := Dedekind.selection.Carrier

namespace Domain

@[implicit_reducible] def _root_.RePPL.Ch.Syntax.Type.Domain.Holds :
    Syntax.Type.Domain → DomainReal → Prop
  | .all, _ => True
  | .nonneg, x => Dedekind.le Dedekind.zero x
  | .positive, x => Dedekind.lt Dedekind.zero x
  | .nonzero, x => x ≠ Dedekind.zero
  | .aboveMinusOne, x => Dedekind.lt (Dedekind.selection.ofRat (-1)) x
  | .unitInterval, x => Probability.Measure.Real.unitSet x

private theorem _root_.RePPL.Ch.Syntax.Type.Domain.minusOne_lt_zero :
    Dedekind.lt (Dedekind.selection.ofRat (-1)) Dedekind.zero := by
  rw [← Dedekind.ofRat_zero]
  exact (Dedekind.ofRat_lt_iff _ _).mpr (by decide)

theorem _root_.RePPL.Ch.Syntax.Type.Domain.Holds.mono {d e : Syntax.Type.Domain} {x : DomainReal}
    (le : d ≤ e) (holds : d.Holds x) : e.Holds x := by
  cases d <;>
    cases e <;>
    first
      | exact trivial
      | exact holds
      | exact Dedekind.le_of_lt holds
      | exact Dedekind.nonzero_of_positive holds
      | exact holds.1
      | exact Dedekind.lt_of_lt_of_le Syntax.Type.Domain.minusOne_lt_zero holds
      | exact Dedekind.lt_trans Syntax.Type.Domain.minusOne_lt_zero holds
      | exact Dedekind.lt_of_lt_of_le Syntax.Type.Domain.minusOne_lt_zero holds.1
      | (exfalso; simp [LE.le, Syntax.Type.Domain.leb] at le)

theorem _root_.RePPL.Ch.Syntax.Type.Domain.holdsRat_sound {d : Syntax.Type.Domain} {q : Rat}
    (holds : d.HoldsRat q = true) : d.Holds (Dedekind.selection.ofRat q) := by
  cases d
  case all => exact trivial
  case nonneg =>
    simp only [Syntax.Type.Domain.HoldsRat, decide_eq_true_eq] at holds
    show Dedekind.le Dedekind.zero _
    rw [← Dedekind.ofRat_zero]; exact (Dedekind.ofRat_le_iff _ _).mpr holds
  case positive =>
    simp only [Syntax.Type.Domain.HoldsRat, decide_eq_true_eq] at holds
    show Dedekind.lt Dedekind.zero _
    rw [← Dedekind.ofRat_zero]; exact (Dedekind.ofRat_lt_iff _ _).mpr holds
  case nonzero =>
    simp only [Syntax.Type.Domain.HoldsRat, decide_eq_true_eq] at holds
    show _ ≠ Dedekind.zero
    rw [← Dedekind.ofRat_zero]
    exact fun same => holds (Dedekind.ofRat_injective same)
  case aboveMinusOne =>
    simp only [Syntax.Type.Domain.HoldsRat, decide_eq_true_eq] at holds
    exact (Dedekind.ofRat_lt_iff _ _).mpr holds
  case unitInterval =>
    simp only [Syntax.Type.Domain.HoldsRat, decide_eq_true_eq, Bool.and_eq_true] at holds
    show Dedekind.le Dedekind.zero _ ∧ Dedekind.le _ Dedekind.one
    rw [← Dedekind.ofRat_zero, ← Dedekind.ofRat_one]
    exact ⟨(Dedekind.ofRat_le_iff _ _).mpr holds.1, (Dedekind.ofRat_le_iff _ _).mpr holds.2⟩

noncomputable def _root_.RePPL.Ch.Syntax.Type.Domain.realSqrt (x : DomainReal) : DomainReal :=
  Probability.Real.NNReal.toReal (Probability.Analysis.sqrt (Probability.Real.NNReal.ofReal x))

theorem _root_.RePPL.Ch.Syntax.Type.Domain.addRow_sound {d e r : Syntax.Type.Domain}
    {x y : DomainReal} (row : Syntax.Type.Domain.addRow d e = some r) (left : d.Holds x)
    (right : e.Holds y) : r.Holds (Dedekind.add x y) := by
  cases d <;>
    cases e <;>
    simp only [Syntax.Type.Domain.addRow, reduceCtorEq, Option.some.injEq] at row <;>
    subst row
  all_goals first
    | exact trivial
    | exact Dedekind.add_nonnegative left right
    | exact Dedekind.add_positive left right
    | (have sum := Dedekind.add_lt_add_le left right; rwa [Dedekind.add_zero] at sum)

theorem _root_.RePPL.Ch.Syntax.Type.Domain.mulRow_sound {d e r : Syntax.Type.Domain}
    {x y : DomainReal} (row : Syntax.Type.Domain.mulRow d e = some r) (left : d.Holds x)
    (right : e.Holds y) : r.Holds (Dedekind.mul x y) := by
  cases d <;>
    cases e <;>
    simp only [Syntax.Type.Domain.mulRow, reduceCtorEq, Option.some.injEq] at row <;>
    subst row
  all_goals first
    | exact trivial
    | exact Dedekind.mul_nonnegative left right
    | exact Dedekind.mul_positive left right

theorem _root_.RePPL.Ch.Syntax.Type.Domain.divRow_nonzero {d e r : Syntax.Type.Domain}
    {y : DomainReal} (row : Syntax.Type.Domain.divRow d e = some r) (right : e.Holds y) :
    y ≠ Dedekind.zero := by
  cases d <;> cases e <;> simp only [Syntax.Type.Domain.divRow, reduceCtorEq] at row
  all_goals first | exact right | exact Dedekind.nonzero_of_positive right

theorem _root_.RePPL.Ch.Syntax.Type.Domain.divRow_sound {d e r : Syntax.Type.Domain}
    {x y : DomainReal} (row : Syntax.Type.Domain.divRow d e = some r) (left : d.Holds x)
    (right : e.Holds y) : r.Holds (Dedekind.div x y) := by
  cases d <;>
    cases e <;>
    simp only [Syntax.Type.Domain.divRow, reduceCtorEq, Option.some.injEq] at row <;>
    subst row
  all_goals first
    | exact trivial
    | exact Dedekind.div_positive left right
    | exact Dedekind.div_nonnegative left (Dedekind.le_of_lt right)

theorem _root_.RePPL.Ch.Syntax.Type.Domain.sqrtRow_nonneg {d r : Syntax.Type.Domain}
    {x : DomainReal} (row : Syntax.Type.Domain.sqrtRow d = some r) (holds : d.Holds x) :
    Dedekind.le Dedekind.zero x := by
  cases d <;> simp only [Syntax.Type.Domain.sqrtRow, reduceCtorEq] at row
  all_goals first | exact holds | exact Dedekind.le_of_lt holds

theorem _root_.RePPL.Ch.Syntax.Type.Domain.sqrtRow_sound {d r : Syntax.Type.Domain} {x : DomainReal}
    (row : Syntax.Type.Domain.sqrtRow d = some r) (holds : d.Holds x) :
    r.Holds (Syntax.Type.Domain.realSqrt x) := by
  cases d <;>
    simp only [Syntax.Type.Domain.sqrtRow, reduceCtorEq, Option.some.injEq] at row <;>
    subst row
  · exact (Probability.Analysis.sqrt (Probability.Real.NNReal.ofReal x)).property
  · have embedded : Probability.Real.NNReal.lt Probability.Real.NNReal.zero
        (Probability.Real.NNReal.ofReal x) := by
      change Dedekind.lt Dedekind.zero (Probability.Real.NNReal.toReal (Probability.Real.NNReal.ofReal x))
      rw [Probability.Real.NNReal.toReal_ofReal (Dedekind.le_of_lt holds)]
      exact holds
    exact Probability.Analysis.sqrt_positive _ embedded

end Domain

end RePPL.Ch.Carrier.Domain
