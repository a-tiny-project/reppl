module

public import RePPL.Ch.Exact.Table
meta import Trust.Claim

@[expose] public section

/-! # Integrals and regions of a table

A table's integral against exact nonnegative weights is a nonnegative term,
the sum of each row's weight times the row's value.
`lintegral_toMeasure_map_integral` states that it is the Lebesgue integral of
the table's measure, pushed forward, against any integrand that agrees with the
weights at the table's values. A region's weight is the sum of the rows a
decision places in it, and `toMeasure_map_weightWhere` states that it is the
measure of the region.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open Probability.Measure Probability.Real

namespace Table

universe u v

variable {α : Type u} {β : Type v}

/-- The integral of exact weights against a table. -/
def _root_.RePPL.Ch.Exact.Table.integral (table : Exact.Table α) (weight : α → Exact.Term.NNTerm) :
    Exact.Term.NNTerm :=
  table.weights.foldr
    (fun row rest => Exact.Term.NNTerm.add (Exact.Term.NNTerm.mul row.2 (weight row.1)) rest)
    Exact.Term.NNTerm.zero

/-- A rational table's integral against rational weights is the rational
integral, read as a term. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.integral_ofFinite
    (measure : Probability.Discrete.FiniteMeasure α) (integrand : α → Probability.Discrete.NNRat) :
    (Exact.Table.ofFinite measure).integral
        (fun value => Exact.Term.NNTerm.ofNNRat (integrand value)) =
      Exact.Term.NNTerm.ofNNRat (measure.integral integrand) := by
  cases measure with
  | mk rows =>
      induction rows with
      | nil => rfl
      | cons row rest induction =>
          obtain ⟨value, weight⟩ := row
          show Exact.Term.NNTerm.add
              (Exact.Term.NNTerm.mul (Exact.Term.NNTerm.ofNNRat weight)
                (Exact.Term.NNTerm.ofNNRat (integrand value)))
              ((Exact.Table.ofFinite ⟨rest⟩).integral fun value =>
                Exact.Term.NNTerm.ofNNRat (integrand value)) = _
          rw [induction]
          rfl

/-- The weight of the rows where a decision holds. -/
def _root_.RePPL.Ch.Exact.Table.weightWhere (table : Exact.Table α) (holds : α → Bool) :
    Exact.Term.NNTerm :=
  table.weights.foldr
    (fun row rest => if holds row.1 then Exact.Term.NNTerm.add row.2 rest else rest)
    Exact.Term.NNTerm.zero

private theorem _root_.RePPL.Ch.Exact.Table.finite_mul (left right : Exact.Term.NNTerm) :
    ENNReal.finite (Exact.Term.NNTerm.mul left right).denote =
      ENNReal.mul (ENNReal.finite left.denote) (ENNReal.finite right.denote) :=
  (congrArg ENNReal.finite (Exact.Term.NNTerm.denote_mul left right)).trans
    (ENNReal.finite_mul_finite _ _).symm

private theorem _root_.RePPL.Ch.Exact.Table.finite_zero :
    ENNReal.finite Exact.Term.NNTerm.zero.denote = ENNReal.zero :=
  congrArg ENNReal.finite Exact.Term.NNTerm.denote_zero

/-- The integral is the Lebesgue integral of the pushed-forward measure against
any integrand that agrees with the weights at the table's values, where each
value's image is a measurable point. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.lintegral_toMeasure_map_integral
    (space : Space β) (table : Exact.Table α) (function : α → β) (integrand : β → ENNReal)
    (points : ∀ row ∈ table.weights, space.Measurable (Set.singleton (function row.1)))
    (weight : α → Exact.Term.NNTerm)
    (agree : ∀ row ∈ table.weights,
      integrand (function row.1) = ENNReal.finite (weight row.1).denote) :
    lintegral ((table.map function).toMeasure space) integrand =
      ENNReal.finite (table.integral weight).denote := by
  cases table with
  | mk weights =>
      induction weights with
      | nil => exact (lintegral_zero_measure _).trans Exact.Table.finite_zero.symm
      | cons head tail induction =>
          change lintegral (Measure.add (Measure.smul (ENNReal.finite head.2.denote)
              (Measure.dirac space (function head.1)))
              ((Exact.Table.mk tail |>.map function).toMeasure space)) integrand =
            ENNReal.finite (Exact.Term.NNTerm.add (Exact.Term.NNTerm.mul head.2 (weight head.1))
              (Exact.Table.mk tail |>.integral weight)).denote
          rw [lintegral_add_measure, lintegral_smul_measure,
            lintegral_dirac_of_measurable_singleton space _ _ (points head (List.Mem.head _)),
            agree head (List.Mem.head _),
            induction (fun row member => points row (List.Mem.tail _ member))
              (fun row member => agree row (List.Mem.tail _ member)),
            Exact.Table.finite_add, Exact.Table.finite_mul]

/-- A measurable region weighs, under the pushed-forward measure, the rows a
decision places in it. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.toMeasure_map_weightWhere (space : Space β)
    (table : Exact.Table α) (function : α → β) {region : Set β}
    (measurable : space.Measurable region) (holds : α → Bool)
    (agree : ∀ row ∈ table.weights, region (function row.1) ↔ holds row.1 = true) :
    (table.map function).toMeasure space region =
      ENNReal.finite (table.weightWhere holds).denote := by
  cases table with
  | mk weights =>
      induction weights with
      | nil => exact (Measure.zero_apply _).trans Exact.Table.finite_zero.symm
      | cons head tail induction =>
          change Measure.add (Measure.smul (ENNReal.finite head.2.denote)
              (Measure.dirac space (function head.1)))
              ((Exact.Table.mk tail |>.map function).toMeasure space) region =
            ENNReal.finite (if holds head.1 then Exact.Term.NNTerm.add head.2 (Exact.Table.mk tail |>.weightWhere holds)
              else (Exact.Table.mk tail |>.weightWhere holds)).denote
          rw [Measure.add_apply_measurable _ _ measurable,
            Measure.smul_apply_measurable _ _ measurable, Measure.dirac_apply space _ measurable,
            induction (fun row member => agree row (List.Mem.tail _ member))]
          have here := agree head (List.Mem.head _)
          by_cases inside : holds head.1 = true
          · simp only [here.mpr inside, inside, ↓reduceIte, ENNReal.mul_one, Exact.Table.finite_add]
          · have outside : ¬region (function head.1) := fun member => inside (here.mp member)
            simp only [outside, inside, ↓reduceIte, ENNReal.mul_zero, ENNReal.zero_add,
              Bool.false_eq_true]

/-! ### Regrouping rows at points -/

/-- A table's rows regrouped at a list of points: each point weighs the rows
whose value it is. -/
def _root_.RePPL.Ch.Exact.Table.regroup [DecidableEq α] (table : Exact.Table α) (points : List α) :
    Exact.Table α :=
  ⟨points.map fun point => (point, table.weightWhere fun value => decide (value = point))⟩

private theorem _root_.RePPL.Ch.Exact.Table.integral_cons (row : α × Exact.Term.NNTerm)
    (rest : List (α × Exact.Term.NNTerm)) (weight : α → Exact.Term.NNTerm) :
    (Exact.Table.mk (row :: rest)).integral weight =
      Exact.Term.NNTerm.add (Exact.Term.NNTerm.mul row.2 (weight row.1))
        ((Exact.Table.mk rest).integral weight) :=
  rfl

/-- A pruning integrates every weight to the real its unpruned rows give: a
dropped row's weight names zero. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.Pruned.integral
    {out raw : List (α × Exact.Term.NNTerm)} (pruned : Exact.Table.Pruned out raw)
    (weight : α → Exact.Term.NNTerm) :
    ((Exact.Table.mk out).integral weight).denote =
      ((Exact.Table.mk raw).integral weight).denote := by
  induction pruned with
  | nil => rfl
  | keep row _ induction =>
      show (Exact.Term.NNTerm.add (Exact.Term.NNTerm.mul row.2 (weight row.1))
          ((Exact.Table.mk _).integral weight)).denote =
        (Exact.Term.NNTerm.add (Exact.Term.NNTerm.mul row.2 (weight row.1))
          ((Exact.Table.mk _).integral weight)).denote
      rw [Exact.Term.NNTerm.denote_add, Exact.Term.NNTerm.denote_add, induction]
  | drop row zero _ induction =>
      show _ = (Exact.Term.NNTerm.add (Exact.Term.NNTerm.mul row.2 (weight row.1))
          ((Exact.Table.mk _).integral weight)).denote
      rw [Exact.Term.NNTerm.denote_add, Exact.Term.NNTerm.denote_mul, zero, NNReal.zero_mul,
        NNReal.zero_add, induction]

/-- Dropping the rows of literal zero weight keeps every integral's real. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Table.integral_prune (table : Exact.Table α)
    (weight : α → Exact.Term.NNTerm) :
    (table.prune.integral weight).denote = (table.integral weight).denote :=
  (Exact.Table.Pruned.prune_pruned table).integral weight

end Table

end RePPL.Ch.Finite
