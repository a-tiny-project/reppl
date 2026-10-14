import RePPL.Ch.Finite.Integral
import Trust.Claim

/-! # Integrals of sums, scalings and binds

A table's integral is a nonnegative term, and the smart constructors that build
it fold only rational operands. So two tables that carry the same mass in
differently grouped rows have integrals that are equal as reals but may differ
as terms. The laws below are therefore stated on `NNTerm.denote`: the integral
of a sum is the sum of the integrals, a scaling scales it, and the integral of
a bind integrates each row's integral against the source. They are the laws
`FiniteMeasure.integral` has over the rationals.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open Problib.Real

namespace Table

universe u v

variable {α : Type u} {β : Type v}

theorem integral_nil (weight : α → NNTerm) :
    ((Table.mk [] : Table α).integral weight).denote = NNReal.zero :=
  NNTerm.denote_zero

theorem integral_cons (value : α) (mass : NNTerm) (rest : List (α × NNTerm))
    (weight : α → NNTerm) :
    ((Table.mk ((value, mass) :: rest)).integral weight).denote =
      NNReal.add (NNReal.mul mass.denote (weight value).denote)
        ((Table.mk rest).integral weight).denote := by
  change (NNTerm.add (NNTerm.mul mass (weight value)) ((Table.mk rest).integral weight)).denote = _
  rw [NNTerm.denote_add, NNTerm.denote_mul]

theorem integral_zero (weight : α → NNTerm) :
    ((0 : Table α).integral weight).denote = NNReal.zero :=
  integral_nil weight

theorem integral_dirac (value : α) (weight : α → NNTerm) :
    ((Table.dirac value).integral weight).denote = (weight value).denote := by
  rw [show Table.dirac value = Table.mk [(value, NNTerm.one)] from rfl, integral_cons,
    integral_nil, NNTerm.denote_one, NNReal.one_mul, NNReal.add_zero]

theorem integral_append (left right : List (α × NNTerm)) (weight : α → NNTerm) :
    ((Table.mk (left ++ right)).integral weight).denote =
      NNReal.add ((Table.mk left).integral weight).denote
        ((Table.mk right).integral weight).denote := by
  induction left with
  | nil => rw [List.nil_append, integral_nil, NNReal.zero_add]
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      rw [List.cons_append, integral_cons, integral_cons, induction, NNReal.add_assoc]

theorem integral_add (left right : Table α) (weight : α → NNTerm) :
    ((left + right).integral weight).denote =
      NNReal.add (left.integral weight).denote (right.integral weight).denote :=
  integral_append left.weights right.weights weight

theorem integral_scale (factor : NNTerm) (table : Table α) (weight : α → NNTerm) :
    ((table.scale factor).integral weight).denote =
      NNReal.mul factor.denote (table.integral weight).denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => rw [show (Table.mk ([] : List (α × NNTerm))).scale factor = Table.mk [] from rfl,
      integral_nil, NNReal.mul_zero]
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      change ((Table.mk ((value, NNTerm.mul factor mass) ::
          ((Table.mk rest).scale factor).weights)).integral weight).denote = _
      rw [integral_cons, integral_cons, NNTerm.denote_mul, induction, NNReal.mul_add,
        NNReal.mul_assoc]

@[trust_claim] theorem integral_bind (table : Table α) (kernel : α → Table β) (weight : β → NNTerm) :
    ((table.bind kernel).integral weight).denote =
      (table.integral fun value => (kernel value).integral weight).denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => rw [show (Table.mk ([] : List (α × NNTerm))).bind kernel = Table.mk [] from rfl,
      integral_nil, integral_nil]
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      change ((Table.mk (((kernel value).scale mass).weights ++
          ((Table.mk rest).bind kernel).weights)).integral weight).denote = _
      rw [integral_append, integral_cons, ← induction]
      exact congrArg (fun first => NNReal.add first _) (integral_scale mass (kernel value) weight)

theorem integral_map (function : α → β) (table : Table α) (weight : β → NNTerm) :
    ((table.map function).integral weight).denote =
      (table.integral fun value => weight (function value)).denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => rfl
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      change ((Table.mk ((function value, mass) :: ((Table.mk rest).map function).weights)).integral
        weight).denote = _
      rw [integral_cons, integral_cons, induction]

/-- Integrands that agree in value at every row integrate alike. -/
@[trust_claim] theorem integral_congr (table : Table α) {left right : α → NNTerm}
    (agree : ∀ row ∈ table.weights, (left row.1).denote = (right row.1).denote) :
    (table.integral left).denote = (table.integral right).denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => rfl
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      rw [integral_cons, integral_cons, agree _ (List.Mem.head _),
        induction fun inner member => agree inner (List.Mem.tail _ member)]

end Table

end RePPL.Ch.Finite
