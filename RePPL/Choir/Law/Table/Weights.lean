module

public import RePPL.Ch.Exact.Table
import RePPL.Ch.Exact.Table.Success
public import Probability.Real.Extended.Multiplication

@[expose] public section

/-! # Extended observations of a finite table

The observer may return infinity. No bound or measurable structure on the
stored values is needed to sum its values at finitely many rows.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Weights

open RePPL.Ch Probability.Real

noncomputable def weigh {α : Type} (table : Exact.Table α) (observer : α → ENNReal) : ENNReal :=
  table.weights.foldr
    (fun row rest => ENNReal.add (ENNReal.mul (ENNReal.finite row.2.denote) (observer row.1)) rest)
    ENNReal.zero

theorem weigh_zero {α : Type} (observer : α → ENNReal) :
    weigh (0 : Exact.Table α) observer = ENNReal.zero :=
  rfl

theorem weigh_dirac {α : Type} (value : α) (observer : α → ENNReal) :
    weigh (Exact.Table.dirac value) observer = observer value := by
  change ENNReal.add (ENNReal.mul (ENNReal.finite Exact.Term.NNTerm.one.denote) _) ENNReal.zero = _
  rw [Exact.Term.NNTerm.denote_one, ENNReal.add_zero]
  exact ENNReal.one_mul _

theorem weigh_add {α : Type} (first second : Exact.Table α) (observer : α → ENNReal) :
    weigh (first + second) observer =
      ENNReal.add (weigh first observer) (weigh second observer) := by
  cases first with
  | mk rows =>
      change List.foldr _ _ (rows ++ second.weights) = _
      induction rows with
      | nil => exact (ENNReal.zero_add _).symm
      | cons row rest induction =>
          rw [List.cons_append, List.foldr_cons, induction]
          exact (ENNReal.add_assoc _ _ _).symm

theorem weigh_scale {α : Type} (factor : Exact.Term.NNTerm) (table : Exact.Table α)
    (observer : α → ENNReal) :
    weigh (table.scale factor) observer =
      ENNReal.mul (ENNReal.finite factor.denote) (weigh table observer) := by
  cases table with
  | mk rows =>
      induction rows with
      | nil => exact (ENNReal.mul_zero _).symm
      | cons row rest induction =>
          change ENNReal.add
            (ENNReal.mul (ENNReal.finite (Exact.Term.NNTerm.mul factor row.2).denote) (observer row.1))
            (weigh ((Exact.Table.mk rest).scale factor) observer) = _
          rw [induction, Exact.Term.NNTerm.denote_mul, ← ENNReal.finite_mul_finite,
            ENNReal.mul_assoc, ← ENNReal.mul_add]
          rfl

theorem weigh_bind {α β : Type} (table : Exact.Table α) (kernel : α → Exact.Table β)
    (observer : β → ENNReal) :
    weigh (table.bind kernel) observer =
      weigh table (fun value => weigh (kernel value) observer) := by
  cases table with
  | mk rows =>
      induction rows with
      | nil => rfl
      | cons row rest induction =>
          change weigh ((kernel row.1).scale row.2 + (Exact.Table.mk rest).bind kernel) observer = _
          rw [weigh_add, weigh_scale, induction]
          rfl

theorem weigh_prune {α : Type} (table : Exact.Table α) (observer : α → ENNReal) :
    weigh table.prune observer = weigh table observer := by
  cases table with
  | mk rows =>
      induction rows with
      | nil => rfl
      | cons row rest induction =>
          cases null : Exact.Table.isNull row.2 with
          | true =>
              rw [Exact.Table.prune_cons_of_isNull null, induction]
              change _ = ENNReal.add (ENNReal.mul (ENNReal.finite row.2.denote) (observer row.1)) _
              rw [Exact.Table.denote_of_isNull null]
              change _ = ENNReal.add (ENNReal.mul ENNReal.zero (observer row.1)) _
              rw [ENNReal.zero_mul, ENNReal.zero_add]
              rfl
          | false =>
              rw [Exact.Table.prune_cons_of_kept null]
              change ENNReal.add _ (weigh (Exact.Table.mk rest).prune observer) = _
              rw [induction]
              rfl

/-- Pruning literal zeros is idempotent. -/
theorem prune_idempotent {α : Type} (table : Exact.Table α) : table.prune.prune = table.prune := by
  cases table with
  | mk rows =>
      induction rows with
      | nil => rfl
      | cons row rest induction =>
          cases null : Exact.Table.isNull row.2 with
          | true => rw [Exact.Table.prune_cons_of_isNull null, induction]
          | false =>
              rw [Exact.Table.prune_cons_of_kept null, Exact.Table.prune_cons_of_kept null,
                induction]

/-- A bind visits a composite of two kept rows, including nonliteral zeros. -/
theorem bind_mem_prune {α β : Type} {table : Exact.Table α} (kernel : α → Exact.Table β)
    {row : α × Exact.Term.NNTerm} {inner : β × Exact.Term.NNTerm}
    (member : row ∈ table.prune.weights) (inside : inner ∈ (kernel row.1).prune.weights) :
    (inner.1, Exact.Term.NNTerm.mul row.2 inner.2) ∈ (table.bind kernel).prune.weights := by
  have kept {γ : Type} {source : Exact.Table γ} {entry : γ × Exact.Term.NNTerm} (present : entry ∈
    source.prune.weights) : Exact.Table.isNull entry.2 = false := by
    have holds := (List.mem_filter.mp present).2
    cases null : Exact.Table.isNull entry.2 with
    | false => rfl
    | true => simp only [null, Bool.not_true] at holds; cases holds
  apply List.mem_filter.mpr
  refine ⟨Exact.Table.Success.bind_mem_row kernel (Exact.Table.mem_of_mem_prune member)
      (Exact.Table.mem_of_mem_prune inside),
    ?_⟩
  rw [Exact.Table.isNull_mul, kept member, kept inside]
  rfl

end RePPL.Choir.Law.Table.Weights
