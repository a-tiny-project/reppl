module

public import RePPL.Ch.Exact.Table.IntegralBind
meta import Trust.Claim

@[expose] public section

/-! # Tables that agree row by row

A table's weights are terms, and the smart constructors fold only rational
operands. So binding a bind is associative only up to the reals the weights
denote: `(w * a) * b` and `w * (a * b)` are different terms. A program that
sequences its pieces in another order computes a table with the same rows, in
the same order, at weights that denote the same reals. `Same` names that, and
every reading of a table this package makes, its values and its integrals,
sees no difference between two tables that are `Same`.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open Probability.Real

namespace Table

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Two tables list the same values in the same order, at weights that denote
the same reals. -/
def _root_.RePPL.Ch.Exact.Table.Same (left right : Exact.Table α) : Prop :=
  left.weights.map Prod.fst = right.weights.map Prod.fst ∧
    left.weights.map (fun row => row.2.denote) = right.weights.map (fun row => row.2.denote)

namespace Same

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.refl (table : Exact.Table α) :
    Exact.Table.Same table table :=
  ⟨rfl, rfl⟩

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.symm {left right : Exact.Table α}
    (same : Exact.Table.Same left right) : Exact.Table.Same right left :=
  ⟨same.1.symm, same.2.symm⟩

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.trans {first second third : Exact.Table α}
    (left : Exact.Table.Same first second) (right : Exact.Table.Same second third) :
    Exact.Table.Same first third :=
  ⟨left.1.trans right.1, left.2.trans right.2⟩

/-- The rows of two agreeing tables carry the same values. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.mem {left right : Exact.Table α}
    (same : Exact.Table.Same left right) {row : α × Exact.Term.NNTerm}
    (member : row ∈ left.weights) : ∃ other ∈ right.weights, other.1 = row.1 := by
  have listed : row.1 ∈ right.weights.map Prod.fst := by
    rw [← same.1]
    exact List.mem_map_of_mem member
  obtain ⟨other, inside, first⟩ := List.mem_map.mp listed
  exact ⟨other, inside, first⟩

/-- Agreeing tables integrate every integrand to the same real. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.integral {left right : Exact.Table α}
    (same : Exact.Table.Same left right) (weight : α → Exact.Term.NNTerm) :
    (left.integral weight).denote = (right.integral weight).denote := by
  obtain ⟨values, masses⟩ := same
  obtain ⟨leftRows⟩ := left
  obtain ⟨rightRows⟩ := right
  induction leftRows generalizing rightRows with
  | nil =>
      cases rightRows with
      | nil => rfl
      | cons _ _ => cases values
  | cons row rest induction =>
      cases rightRows with
      | nil => cases values
      | cons other others =>
          simp only [List.map_cons, List.cons.injEq] at values masses
          obtain ⟨value, mass⟩ := row
          obtain ⟨otherValue, otherMass⟩ := other
          simp only at values masses
          rw [Exact.Table.integral_cons, Exact.Table.integral_cons, values.1, masses.1,
            induction others values.2 masses.2]

/-- Scaling by the same factor keeps two tables agreeing. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.scale {left right : Exact.Table α}
    (same : Exact.Table.Same left right) (factor : Exact.Term.NNTerm) :
    Exact.Table.Same (left.scale factor) (right.scale factor) := by
  obtain ⟨values, masses⟩ := same
  refine ⟨?_, ?_⟩
  · simp only [Exact.Table.scale, List.map_map]
    exact values
  · simp only [Exact.Table.scale, List.map_map]
    have lifted := congrArg (List.map (NNReal.mul factor.denote)) masses
    simp only [List.map_map] at lifted
    simpa only [Function.comp_def, Exact.Term.NNTerm.denote_mul] using lifted

/-- Two factors that denote the same real scale a table alike. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.scale_factor (table : Exact.Table α)
    {first second : Exact.Term.NNTerm} (equal : first.denote = second.denote) :
    Exact.Table.Same (table.scale first) (table.scale second) := by
  refine ⟨?_, ?_⟩
  · simp only [Exact.Table.scale, List.map_map]
    rfl
  · simp only [Exact.Table.scale, List.map_map, Function.comp_def, Exact.Term.NNTerm.denote_mul,
      equal]

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.append
    {left right otherLeft otherRight : List (α × Exact.Term.NNTerm)}
    (first : Exact.Table.Same ⟨left⟩ ⟨otherLeft⟩) (second : Exact.Table.Same ⟨right⟩ ⟨otherRight⟩) :
    Exact.Table.Same ⟨left ++ right⟩ ⟨otherLeft ++ otherRight⟩ := by
  obtain ⟨values, masses⟩ := first
  obtain ⟨restValues, restMasses⟩ := second
  exact ⟨by simp only [List.map_append] at *; rw [values, restValues],
    by simp only [List.map_append] at *; rw [masses, restMasses]⟩

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.add
    {left right otherLeft otherRight : Exact.Table α} (first : Exact.Table.Same left otherLeft)
    (second : Exact.Table.Same right otherRight) :
    Exact.Table.Same (left + right) (otherLeft + otherRight) :=
  Exact.Table.Same.append (left := left.weights) (right := right.weights) first second

/-- A bind's rows are its kernels' rows, scaled, in the order of the source. -/
theorem _root_.RePPL.Ch.Exact.Table.Same.bind_cons (row : α × Exact.Term.NNTerm)
    (rest : List (α × Exact.Term.NNTerm)) (kernel : α → Exact.Table β) :
    (Exact.Table.bind ⟨row :: rest⟩ kernel).weights =
      ((kernel row.1).scale row.2).weights ++ (Exact.Table.bind ⟨rest⟩ kernel).weights :=
  rfl

/-- Agreeing sources bound to kernels that agree at their rows agree. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.bind {left right : Exact.Table α}
    (same : Exact.Table.Same left right) {kernel other : α → Exact.Table β}
    (step : ∀ row ∈ left.weights, Exact.Table.Same (kernel row.1) (other row.1)) :
    Exact.Table.Same (left.bind kernel) (right.bind other) := by
  obtain ⟨values, masses⟩ := same
  obtain ⟨leftRows⟩ := left
  obtain ⟨rightRows⟩ := right
  induction leftRows generalizing rightRows with
  | nil =>
      cases rightRows with
      | nil => exact Exact.Table.Same.refl _
      | cons _ _ => cases values
  | cons row rest induction =>
      cases rightRows with
      | nil => cases values
      | cons otherRow others =>
          simp only [List.map_cons, List.cons.injEq] at values masses
          have head : Exact.Table.Same ((kernel row.1).scale row.2)
              ((other otherRow.1).scale otherRow.2) := by
            rw [← values.1]
            exact (Exact.Table.Same.scale (step row (List.mem_cons_self ..)) row.2).trans
              (Exact.Table.Same.scale_factor _ masses.1)
          have tail := induction (fun inner member => step inner (List.mem_cons_of_mem _ member))
            others values.2 masses.2
          show Exact.Table.Same
            ⟨((kernel row.1).scale row.2).weights ++ (Exact.Table.bind ⟨rest⟩ kernel).weights⟩
            ⟨((other otherRow.1).scale otherRow.2).weights ++
                (Exact.Table.bind ⟨others⟩ other).weights⟩
          exact Exact.Table.Same.append head tail

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.scale_scale (table : Exact.Table α)
    (first second : Exact.Term.NNTerm) :
    Exact.Table.Same ((table.scale second).scale first)
      (table.scale (Exact.Term.NNTerm.mul first second)) := by
  refine ⟨?_, ?_⟩
  · simp only [Exact.Table.scale, List.map_map]
    rfl
  · simp only [Exact.Table.scale, List.map_map, Function.comp_def, Exact.Term.NNTerm.denote_mul,
      NNReal.mul_assoc]

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.scale_bind (factor : Exact.Term.NNTerm)
    (table : Exact.Table α) (kernel : α → Exact.Table β) :
    Exact.Table.Same ((table.bind kernel).scale factor) ((table.scale factor).bind kernel) := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => exact Exact.Table.Same.refl _
  | cons row rest induction =>
      show Exact.Table.Same
        ⟨(((kernel row.1).scale row.2).weights ++ (Exact.Table.bind ⟨rest⟩ kernel).weights).map
            fun entry => (entry.1, Exact.Term.NNTerm.mul factor entry.2)⟩
        ⟨((kernel row.1).scale (Exact.Term.NNTerm.mul factor row.2)).weights ++
            (Exact.Table.bind (Exact.Table.scale factor ⟨rest⟩) kernel).weights⟩
      rw [List.map_append]
      exact Exact.Table.Same.append (Exact.Table.Same.scale_scale (kernel row.1) factor row.2)
        induction

/-- A bind of concatenated rows concatenates the binds. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.bind_append
    (head tail : List (β × Exact.Term.NNTerm)) (kernel : β → Exact.Table γ) :
    (Exact.Table.bind ⟨head ++ tail⟩ kernel).weights =
      (Exact.Table.bind ⟨head⟩ kernel).weights ++ (Exact.Table.bind ⟨tail⟩ kernel).weights := by
  induction head with
  | nil => rfl
  | cons entry others inner =>
      show ((kernel entry.1).scale entry.2).weights ++
          (Exact.Table.bind ⟨others ++ tail⟩ kernel).weights =
        (((kernel entry.1).scale entry.2).weights ++ (Exact.Table.bind ⟨others⟩ kernel).weights) ++
          (Exact.Table.bind ⟨tail⟩ kernel).weights
      rw [inner, List.append_assoc]

/-- Binding is associative up to the reals the weights denote. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.bind_assoc (table : Exact.Table α)
    (first : α → Exact.Table β) (second : β → Exact.Table γ) :
    Exact.Table.Same ((table.bind first).bind second)
      (table.bind fun value => (first value).bind second) := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => exact Exact.Table.Same.refl _
  | cons row rest induction =>
      have split : ((Exact.Table.bind ⟨row :: rest⟩ first).bind second).weights =
          (((first row.1).scale row.2).bind second).weights ++
            ((Exact.Table.bind ⟨rest⟩ first).bind second).weights := by
        show (Exact.Table.bind
            ⟨((first row.1).scale row.2).weights ++ (Exact.Table.bind ⟨rest⟩ first).weights⟩
            second).weights = _
        rw [Exact.Table.Same.bind_append]
      show Exact.Table.Same ⟨((Exact.Table.bind ⟨row :: rest⟩ first).bind second).weights⟩
        ⟨(((first row.1).bind second).scale row.2).weights ++
            (Exact.Table.bind ⟨rest⟩ fun value => (first value).bind second).weights⟩
      rw [split]
      exact Exact.Table.Same.append (Exact.Table.Same.scale_bind row.2 (first row.1) second).symm
        induction

/-- Binding into point masses keeps every row. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.bind_dirac (table : Exact.Table α) :
    Exact.Table.Same (table.bind Exact.Table.dirac) table := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => exact Exact.Table.Same.refl _
  | cons row rest induction =>
      obtain ⟨values, masses⟩ := induction
      refine ⟨?_, ?_⟩
      · show (row.1 :: (Exact.Table.bind ⟨rest⟩ Exact.Table.dirac).weights.map Prod.fst) = _
        rw [values]
        rfl
      · show ((Exact.Term.NNTerm.mul row.2 Exact.Term.NNTerm.one).denote ::
            (Exact.Table.bind ⟨rest⟩ Exact.Table.dirac).weights.map
              fun entry : α × Exact.Term.NNTerm => entry.2.denote) = _
        rw [masses, Exact.Term.NNTerm.denote_mul, Exact.Term.NNTerm.denote_one, NNReal.mul_one]
        rfl

/-- A point mass bound to a kernel is that kernel's table. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Same.dirac_bind (value : α)
    (kernel : α → Exact.Table β) :
    Exact.Table.Same ((Exact.Table.dirac value).bind kernel) (kernel value) := by
  refine ⟨?_, ?_⟩
  · show (((kernel value).scale Exact.Term.NNTerm.one).weights ++ []).map Prod.fst = _
    simp only [List.append_nil, Exact.Table.scale, List.map_map]
    rfl
  · show (((kernel value).scale Exact.Term.NNTerm.one).weights ++ []).map
        (fun row : β × Exact.Term.NNTerm => row.2.denote) = _
    simp only [List.append_nil, Exact.Table.scale, List.map_map, Function.comp_def,
      Exact.Term.NNTerm.denote_mul, Exact.Term.NNTerm.denote_one, NNReal.one_mul]

end Same

end Table

end RePPL.Ch.Finite
