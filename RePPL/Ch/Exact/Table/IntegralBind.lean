module

public import RePPL.Ch.Exact.Table.Integral
meta import Trust.Claim

@[expose] public section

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

open Probability.Real

namespace Table

universe u v

variable {α : Type u} {β : Type v}

theorem _root_.RePPL.Ch.Exact.Table.integral_nil (weight : α → Exact.Term.NNTerm) :
    ((Exact.Table.mk [] : Exact.Table α).integral weight).denote = NNReal.zero :=
  Exact.Term.NNTerm.denote_zero

theorem _root_.RePPL.Ch.Exact.Table.integral_cons (value : α) (mass : Exact.Term.NNTerm)
    (rest : List (α × Exact.Term.NNTerm)) (weight : α → Exact.Term.NNTerm) :
    ((Exact.Table.mk ((value, mass) :: rest)).integral weight).denote =
      NNReal.add (NNReal.mul mass.denote (weight value).denote)
        ((Exact.Table.mk rest).integral weight).denote := by
  change (Exact.Term.NNTerm.add (Exact.Term.NNTerm.mul mass (weight value)) ((Exact.Table.mk rest).integral weight)).denote = _
  rw [Exact.Term.NNTerm.denote_add, Exact.Term.NNTerm.denote_mul]

theorem _root_.RePPL.Ch.Exact.Table.integral_zero (weight : α → Exact.Term.NNTerm) :
    ((0 : Exact.Table α).integral weight).denote = NNReal.zero :=
  Exact.Table.integral_nil weight

theorem _root_.RePPL.Ch.Exact.Table.integral_dirac (value : α) (weight : α → Exact.Term.NNTerm) :
    ((Exact.Table.dirac value).integral weight).denote = (weight value).denote := by
  rw [show Exact.Table.dirac value = Exact.Table.mk [(value, Exact.Term.NNTerm.one)] from rfl,
    Exact.Table.integral_cons, Exact.Table.integral_nil, Exact.Term.NNTerm.denote_one,
    NNReal.one_mul, NNReal.add_zero]

theorem _root_.RePPL.Ch.Exact.Table.integral_append (left right : List (α × Exact.Term.NNTerm))
    (weight : α → Exact.Term.NNTerm) :
    ((Exact.Table.mk (left ++ right)).integral weight).denote =
      NNReal.add ((Exact.Table.mk left).integral weight).denote
        ((Exact.Table.mk right).integral weight).denote := by
  induction left with
  | nil => rw [List.nil_append, Exact.Table.integral_nil, NNReal.zero_add]
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      rw [List.cons_append, Exact.Table.integral_cons, Exact.Table.integral_cons, induction,
        NNReal.add_assoc]

theorem _root_.RePPL.Ch.Exact.Table.integral_add (left right : Exact.Table α)
    (weight : α → Exact.Term.NNTerm) :
    ((left + right).integral weight).denote =
      NNReal.add (left.integral weight).denote (right.integral weight).denote :=
  Exact.Table.integral_append left.weights right.weights weight

theorem _root_.RePPL.Ch.Exact.Table.integral_scale (factor : Exact.Term.NNTerm)
    (table : Exact.Table α) (weight : α → Exact.Term.NNTerm) :
    ((table.scale factor).integral weight).denote =
      NNReal.mul factor.denote (table.integral weight).denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil =>
      rw [show (Exact.Table.mk ([] : List (α × Exact.Term.NNTerm))).scale factor = Exact.Table.mk []
          from rfl,
        Exact.Table.integral_nil, NNReal.mul_zero]
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      change ((Exact.Table.mk ((value, Exact.Term.NNTerm.mul factor mass) ::
          ((Exact.Table.mk rest).scale factor).weights)).integral weight).denote = _
      rw [Exact.Table.integral_cons, Exact.Table.integral_cons, Exact.Term.NNTerm.denote_mul,
        induction, NNReal.mul_add, NNReal.mul_assoc]

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.integral_bind (table : Exact.Table α)
    (kernel : α → Exact.Table β) (weight : β → Exact.Term.NNTerm) :
    ((table.bind kernel).integral weight).denote =
      (table.integral fun value => (kernel value).integral weight).denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil =>
      rw [show (Exact.Table.mk ([] : List (α × Exact.Term.NNTerm))).bind kernel = Exact.Table.mk []
          from rfl,
        Exact.Table.integral_nil, Exact.Table.integral_nil]
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      change ((Exact.Table.mk (((kernel value).scale mass).weights ++
          ((Exact.Table.mk rest).bind kernel).weights)).integral weight).denote = _
      rw [Exact.Table.integral_append, Exact.Table.integral_cons, ← induction]
      exact congrArg (fun first => NNReal.add first _)
        (Exact.Table.integral_scale mass (kernel value) weight)

theorem _root_.RePPL.Ch.Exact.Table.integral_map (function : α → β) (table : Exact.Table α)
    (weight : β → Exact.Term.NNTerm) :
    ((table.map function).integral weight).denote =
      (table.integral fun value => weight (function value)).denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => rfl
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      change ((Exact.Table.mk ((function value, mass) :: ((Exact.Table.mk rest).map function).weights)).integral
        weight).denote = _
      rw [Exact.Table.integral_cons, Exact.Table.integral_cons, induction]

/-- Integrands that agree in value at every row integrate alike. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.integral_congr (table : Exact.Table α)
    {left right : α → Exact.Term.NNTerm}
    (agree : ∀ row ∈ table.weights, (left row.1).denote = (right row.1).denote) :
    (table.integral left).denote = (table.integral right).denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil => rfl
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      rw [Exact.Table.integral_cons, Exact.Table.integral_cons, agree _ (List.Mem.head _),
        induction fun inner member => agree inner (List.Mem.tail _ member)]

end Table

end RePPL.Ch.Finite
