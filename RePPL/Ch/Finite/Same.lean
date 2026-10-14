import RePPL.Ch.Finite.Integral.Bind
import Trust.Claim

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

open Problib.Real

namespace Table

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

/-- Two tables list the same values in the same order, at weights that denote
the same reals. -/
def Same (left right : Table α) : Prop :=
  left.weights.map Prod.fst = right.weights.map Prod.fst ∧
    left.weights.map (fun row => row.2.denote) = right.weights.map (fun row => row.2.denote)

namespace Same

@[trust_claim] theorem refl (table : Table α) : Same table table := ⟨rfl, rfl⟩

@[trust_claim] theorem symm {left right : Table α} (same : Same left right) : Same right left :=
  ⟨same.1.symm, same.2.symm⟩

@[trust_claim] theorem trans {first second third : Table α} (left : Same first second)
    (right : Same second third) : Same first third :=
  ⟨left.1.trans right.1, left.2.trans right.2⟩

/-- The rows of two agreeing tables carry the same values. -/
@[trust_claim] theorem mem {left right : Table α} (same : Same left right) {row : α × NNTerm}
    (member : row ∈ left.weights) : ∃ other ∈ right.weights, other.1 = row.1 := by
  have listed : row.1 ∈ right.weights.map Prod.fst := by
    rw [← same.1]
    exact List.mem_map_of_mem member
  obtain ⟨other, inside, first⟩ := List.mem_map.mp listed
  exact ⟨other, inside, first⟩

/-- Agreeing tables integrate every integrand to the same real. -/
@[trust_claim] theorem integral {left right : Table α} (same : Same left right) (weight : α → NNTerm) :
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
          rw [integral_cons, integral_cons, values.1, masses.1,
            induction others values.2 masses.2]

/-- Scaling by the same factor keeps two tables agreeing. -/
@[trust_claim] theorem scale {left right : Table α} (same : Same left right) (factor : NNTerm) :
    Same (left.scale factor) (right.scale factor) := by
  obtain ⟨values, masses⟩ := same
  refine ⟨?_, ?_⟩
  · simp only [Table.scale, List.map_map]
    exact values
  · simp only [Table.scale, List.map_map]
    have lifted := congrArg (List.map (NNReal.mul factor.denote)) masses
    simp only [List.map_map] at lifted
    simpa only [Function.comp_def, NNTerm.denote_mul] using lifted

/-- Two factors that denote the same real scale a table alike. -/
@[trust_claim] theorem scale_factor (table : Table α) {first second : NNTerm}
    (equal : first.denote = second.denote) : Same (table.scale first) (table.scale second) := by
  refine ⟨?_, ?_⟩
  · simp only [Table.scale, List.map_map]
    rfl
  · simp only [Table.scale, List.map_map, Function.comp_def, NNTerm.denote_mul, equal]

@[trust_claim] theorem append {left right otherLeft otherRight : List (α × NNTerm)}
    (first : Same ⟨left⟩ ⟨otherLeft⟩) (second : Same ⟨right⟩ ⟨otherRight⟩) :
    Same ⟨left ++ right⟩ ⟨otherLeft ++ otherRight⟩ := by
  obtain ⟨values, masses⟩ := first
  obtain ⟨restValues, restMasses⟩ := second
  exact ⟨by simp only [List.map_append] at *; rw [values, restValues],
    by simp only [List.map_append] at *; rw [masses, restMasses]⟩

@[trust_claim] theorem add {left right otherLeft otherRight : Table α}
    (first : Same left otherLeft) (second : Same right otherRight) :
    Same (left + right) (otherLeft + otherRight) :=
  append (left := left.weights) (right := right.weights) first second

/-- A bind's rows are its kernels' rows, scaled, in the order of the source. -/
theorem bind_cons (row : α × NNTerm) (rest : List (α × NNTerm)) (kernel : α → Table β) :
    (Table.bind ⟨row :: rest⟩ kernel).weights =
      ((kernel row.1).scale row.2).weights ++ (Table.bind ⟨rest⟩ kernel).weights :=
  rfl

/-- Agreeing sources bound to kernels that agree at their rows agree. -/
@[trust_claim] theorem bind {left right : Table α} (same : Same left right) {kernel other : α → Table β}
    (step : ∀ row ∈ left.weights, Same (kernel row.1) (other row.1)) :
    Same (left.bind kernel) (right.bind other) := by
  obtain ⟨values, masses⟩ := same
  obtain ⟨leftRows⟩ := left
  obtain ⟨rightRows⟩ := right
  induction leftRows generalizing rightRows with
  | nil =>
      cases rightRows with
      | nil => exact refl _
      | cons _ _ => cases values
  | cons row rest induction =>
      cases rightRows with
      | nil => cases values
      | cons otherRow others =>
          simp only [List.map_cons, List.cons.injEq] at values masses
          have head : Same ((kernel row.1).scale row.2) ((other otherRow.1).scale otherRow.2) := by
            rw [← values.1]
            exact (scale (step row (List.mem_cons_self ..)) row.2).trans
              (scale_factor _ masses.1)
          have tail := induction (fun inner member => step inner (List.mem_cons_of_mem _ member))
            others values.2 masses.2
          show Same
            ⟨((kernel row.1).scale row.2).weights ++ (Table.bind ⟨rest⟩ kernel).weights⟩
            ⟨((other otherRow.1).scale otherRow.2).weights ++
              (Table.bind ⟨others⟩ other).weights⟩
          exact append head tail

@[trust_claim] theorem scale_scale (table : Table α) (first second : NNTerm) :
    Same ((table.scale second).scale first) (table.scale (NNTerm.mul first second)) := by
  refine ⟨?_, ?_⟩
  · simp only [Table.scale, List.map_map]
    rfl
  · simp only [Table.scale, List.map_map, Function.comp_def, NNTerm.denote_mul,
      NNReal.mul_assoc]

@[trust_claim] theorem scale_bind (factor : NNTerm) (table : Table α) (kernel : α → Table β) :
    Same ((table.bind kernel).scale factor) ((table.scale factor).bind kernel) := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => exact refl _
  | cons row rest induction =>
      show Same ⟨(((kernel row.1).scale row.2).weights ++
          (Table.bind ⟨rest⟩ kernel).weights).map
          fun entry => (entry.1, NNTerm.mul factor entry.2)⟩
        ⟨((kernel row.1).scale (NNTerm.mul factor row.2)).weights ++
          (Table.bind (Table.scale factor ⟨rest⟩) kernel).weights⟩
      rw [List.map_append]
      exact append (scale_scale (kernel row.1) factor row.2) induction

/-- A bind of concatenated rows concatenates the binds. -/
@[trust_claim] theorem bind_append (head tail : List (β × NNTerm)) (kernel : β → Table γ) :
    (Table.bind ⟨head ++ tail⟩ kernel).weights =
      (Table.bind ⟨head⟩ kernel).weights ++ (Table.bind ⟨tail⟩ kernel).weights := by
  induction head with
  | nil => rfl
  | cons entry others inner =>
      show ((kernel entry.1).scale entry.2).weights ++
          (Table.bind ⟨others ++ tail⟩ kernel).weights =
        (((kernel entry.1).scale entry.2).weights ++ (Table.bind ⟨others⟩ kernel).weights) ++
          (Table.bind ⟨tail⟩ kernel).weights
      rw [inner, List.append_assoc]

/-- Binding is associative up to the reals the weights denote. -/
@[trust_claim] theorem bind_assoc (table : Table α) (first : α → Table β) (second : β → Table γ) :
    Same ((table.bind first).bind second) (table.bind fun value => (first value).bind second) := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => exact refl _
  | cons row rest induction =>
      have split : ((Table.bind ⟨row :: rest⟩ first).bind second).weights =
          (((first row.1).scale row.2).bind second).weights ++
            ((Table.bind ⟨rest⟩ first).bind second).weights := by
        show (Table.bind ⟨((first row.1).scale row.2).weights ++
          (Table.bind ⟨rest⟩ first).weights⟩ second).weights = _
        rw [bind_append]
      show Same ⟨((Table.bind ⟨row :: rest⟩ first).bind second).weights⟩
        ⟨(((first row.1).bind second).scale row.2).weights ++
          (Table.bind ⟨rest⟩ fun value => (first value).bind second).weights⟩
      rw [split]
      exact append (scale_bind row.2 (first row.1) second).symm induction

/-- Binding into point masses keeps every row. -/
@[trust_claim] theorem bind_dirac (table : Table α) : Same (table.bind Table.dirac) table := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => exact refl _
  | cons row rest induction =>
      obtain ⟨values, masses⟩ := induction
      refine ⟨?_, ?_⟩
      · show (row.1 :: (Table.bind ⟨rest⟩ Table.dirac).weights.map Prod.fst) = _
        rw [values]
        rfl
      · show ((NNTerm.mul row.2 NNTerm.one).denote ::
          (Table.bind ⟨rest⟩ Table.dirac).weights.map
            fun entry : α × NNTerm => entry.2.denote) = _
        rw [masses, NNTerm.denote_mul, NNTerm.denote_one, NNReal.mul_one]
        rfl

/-- A point mass bound to a kernel is that kernel's table. -/
@[trust_claim] theorem dirac_bind (value : α) (kernel : α → Table β) :
    Same ((Table.dirac value).bind kernel) (kernel value) := by
  refine ⟨?_, ?_⟩
  · show (((kernel value).scale NNTerm.one).weights ++ []).map Prod.fst = _
    simp only [List.append_nil, Table.scale, List.map_map]
    rfl
  · show (((kernel value).scale NNTerm.one).weights ++ []).map
      (fun row : β × NNTerm => row.2.denote) = _
    simp only [List.append_nil, Table.scale, List.map_map, Function.comp_def,
      NNTerm.denote_mul, NNTerm.denote_one, NNReal.one_mul]

end Same

end Table

end RePPL.Ch.Finite
