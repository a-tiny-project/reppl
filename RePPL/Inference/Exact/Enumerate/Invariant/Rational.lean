module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Enumerate.Invariant.Partition
public import RePPL.Ch.Exact.Representation.Quote

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Invariant.Rational

open Ch Ch.Syntax.Core Ch.Syntax.Type Probability.Discrete

def _root_.RePPL.Inference.Exact.Enumerate.Invariant.Rational (weight : Exact.Term.NNTerm) : Prop :=
  ∃ value : NNRat, weight = .ofNNRat value

def Literal (value : Exact.Term) : Prop := ∃ rational : Rat, value = .rat rational

theorem rational_iff (weight : Exact.Term.NNTerm) :
    Rational weight ↔ weight.rational?.isSome = true := by
  constructor
  · rintro ⟨value, rfl⟩
    rfl
  · intro found
    obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp found
    exact ⟨value, Exact.Term.NNTerm.rational?_spec found⟩

theorem rational_zero : Rational (Exact.Term.NNTerm.ofNNRat 0) := ⟨0, rfl⟩

theorem rational_one : Rational (One Exact.Core.base) := ⟨1, rfl⟩

theorem rational_add (left right : Exact.Term.NNTerm) (leftValid : Rational left)
    (rightValid : Rational right) : Rational (Sum Exact.Core.base left right) := by
  obtain ⟨left, rfl⟩ := leftValid
  obtain ⟨right, rfl⟩ := rightValid
  exact ⟨left + right, rfl⟩

theorem rational_mul (left right : Exact.Term.NNTerm) (leftValid : Rational left)
    (rightValid : Rational right) : Rational (Product Exact.Core.base left right) := by
  obtain ⟨left, rfl⟩ := leftValid
  obtain ⟨right, rfl⟩ := rightValid
  exact ⟨left * right, rfl⟩

theorem rational_width (lower upper : Exact.Core.base.Refined .unitInterval)
    (lowerValid : Literal lower.val) (upperValid : Literal upper.val) :
    Rational (Partition.Width Exact.Core.base lower upper) := by
  obtain ⟨lowerRat, lowerEqual⟩ := lowerValid
  obtain ⟨upperRat, upperEqual⟩ := upperValid
  by_cases positive : 0 ≤ upperRat - lowerRat
  · refine ⟨⟨upperRat - lowerRat, positive⟩, ?_⟩
    apply Subtype.ext
    apply Exact.Term.ext
    change (Exact.Term.positivePart (Exact.Term.difference upper.val lower.val)).expression = _
    rw [upperEqual, lowerEqual]
    change (if 0 ≤ upperRat - lowerRat then Exact.Term.Expression.rat (upperRat - lowerRat) else .rat 0) = _
    simp only [positive, ↓reduceIte]
    rfl
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    apply Exact.Term.ext
    change (Exact.Term.positivePart (Exact.Term.difference upper.val lower.val)).expression = _
    rw [upperEqual, lowerEqual]
    change (if 0 ≤ upperRat - lowerRat then Exact.Term.Expression.rat (upperRat - lowerRat) else .rat 0) = _
    simp only [positive, ↓reduceIte]
    rfl

theorem finite_lt_self (point : Exact.Core.base.Refined .all) :
    Exact.Core.base.lt point.val point.val = false := by
  change (Exact.Term.lt? point.val point.val).getD false = false
  cases found : Exact.Term.lt? point.val point.val with
  | none => rfl
  | some accepted =>
      cases accepted with
      | false => rfl
      | true =>
          have less := (Exact.Term.lt?_sound point.val point.val true found).mp rfl
          exact False.elim (less.2 (Probability.Real.Construction.Dedekind.le_refl _))

theorem finite_same_self (point : Exact.Core.base.Refined .all) :
    (realEquality Exact.Core.base).same point point = true := by
  simp only [realEquality, finite_lt_self, Bool.false_eq_true, ↓reduceIte]

theorem rational_sum {α : Type} (rows : List (α × Exact.Term.NNTerm)) (test : α → Exact.Term.NNTerm)
    (valid : ∀ row ∈ rows, Rational row.2 ∧ Rational (test row.1)) :
    Rational (rows.foldr
      (fun row total => Exact.Term.NNTerm.add (Exact.Term.NNTerm.mul row.2 (test row.1)) total)
      (Exact.Term.NNTerm.ofNNRat 0)) := by
  induction rows with
  | nil => exact rational_zero
  | cons row rest previous =>
      have head := valid row List.mem_cons_self
      exact rational_add _ _ (rational_mul _ _ head.1 head.2)
        (previous (fun current member => valid current (List.mem_cons_of_mem _ member)))

theorem expect_eval {context : Ctx} {ty : Ty} (total : ty.total = true)
    {test : Val (ty :: context) (.real .nonneg)} (pure : Syntax.Core.Pure test)
    (rows : (RuntimeTable.Entries ty).denote Exact.Core.base)
    (input : Env Exact.Core.base context) :
    (Discrete.expectCode test).eval Exact.Core.base (Discrete.expectCode_pure total pure)
        (rows, input) =
      (Read Exact.Core.base rows).foldr
        (fun row accumulated =>
          Exact.Term.NNTerm.add
            (Exact.Term.NNTerm.mul row.2 (test.eval Exact.Core.base pure (row.1, input)))
            accumulated)
        (Exact.Term.NNTerm.ofNNRat 0) := by
  refine (Universe.eval_letIn Exact.Core.base (Discrete.expectCode_pure total pure)
      (Discrete.expectFunction_pure total pure) (Discrete.expectFold_pure total) _).trans
    ?_
  refine (Surface.Derived.ListLaw.eval_foldValue Exact.Core.base (Discrete.expectStep_pure total)
      rfl (Discrete.expectRows_pure total) _).trans
    ?_
  simp only [Discrete.expectStep, phrase_eval, Var.get, BinaryOp.eval, Ty.share,
    Universe.eval_weaken]
  rfl

theorem expect_rational {context : Ctx} {ty : Ty} (total : ty.total = true)
    {test : Val (ty :: context) (.real .nonneg)} (pure : Syntax.Core.Pure test)
    (rows : (RuntimeTable.Entries ty).denote Exact.Core.base) (input : Env Exact.Core.base context)
    (valid : ∀ row ∈ Read Exact.Core.base rows,
      Rational row.2 ∧ Rational (test.eval Exact.Core.base pure (row.1, input))) :
    (Exact.Term.NNTerm.rational? ((Discrete.expectCode test).eval Exact.Core.base
        (Discrete.expectCode_pure total pure) (rows, input))).isSome = true := by
  rw [expect_eval total pure]
  exact (rational_iff _).mp (rational_sum (α := ty.denote Exact.Core.base)
    (Read Exact.Core.base rows) (fun point => test.eval Exact.Core.base pure (point, input)) valid)

end RePPL.Inference.Exact.Enumerate.Invariant.Rational
