import RePPL.Ch.Finite.Table
import Trust.Claim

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

open Problib.Measure Problib.Real

namespace Table

universe u v

variable {α : Type u} {β : Type v}

/-- The integral of exact weights against a table. -/
def integral (table : Table α) (weight : α → NNTerm) : NNTerm :=
  table.weights.foldr (fun row rest => NNTerm.add (NNTerm.mul row.2 (weight row.1)) rest)
    NNTerm.zero

/-- A rational table's integral against rational weights is the rational
integral, read as a term. -/
@[trust_claim] theorem integral_ofFinite (measure : Problib.Probability.FiniteMeasure α)
    (integrand : α → Problib.Probability.NNRat) :
    (ofFinite measure).integral (fun value => NNTerm.ofNNRat (integrand value)) =
      NNTerm.ofNNRat (measure.integral integrand) := by
  cases measure with
  | mk rows =>
    induction rows with
    | nil => rfl
    | cons row rest induction =>
      obtain ⟨value, weight⟩ := row
      show NNTerm.add (NNTerm.mul (NNTerm.ofNNRat weight) (NNTerm.ofNNRat (integrand value)))
        ((ofFinite ⟨rest⟩).integral fun value => NNTerm.ofNNRat (integrand value)) = _
      rw [induction]
      rfl

/-- The weight of the rows where a decision holds. -/
def weightWhere (table : Table α) (holds : α → Bool) : NNTerm :=
  table.weights.foldr (fun row rest => if holds row.1 then NNTerm.add row.2 rest else rest)
    NNTerm.zero

private theorem finite_mul (left right : NNTerm) :
    ENNReal.finite (NNTerm.mul left right).denote =
      ENNReal.mul (ENNReal.finite left.denote) (ENNReal.finite right.denote) :=
  (congrArg ENNReal.finite (NNTerm.denote_mul left right)).trans
    (ENNReal.finite_mul_finite _ _).symm

private theorem finite_zero : ENNReal.finite NNTerm.zero.denote = ENNReal.zero :=
  congrArg ENNReal.finite NNTerm.denote_zero

/-- The integral is the Lebesgue integral of the pushed-forward measure against
any integrand that agrees with the weights at the table's values, where each
value's image is a measurable point. -/
@[trust_claim] theorem lintegral_toMeasure_map_integral (space : Space β) (table : Table α) (function : α → β)
    (integrand : β → ENNReal)
    (points : ∀ row ∈ table.weights, space.Measurable (Set.singleton (function row.1)))
    (weight : α → NNTerm)
    (agree : ∀ row ∈ table.weights,
      integrand (function row.1) = ENNReal.finite (weight row.1).denote) :
    lintegral ((table.map function).toMeasure space) integrand =
      ENNReal.finite (table.integral weight).denote := by
  cases table with
  | mk weights =>
    induction weights with
    | nil => exact (lintegral_zero_measure _).trans finite_zero.symm
    | cons head tail induction =>
      change lintegral (Measure.add (Measure.smul (ENNReal.finite head.2.denote)
          (Measure.dirac space (function head.1)))
          ((Table.mk tail |>.map function).toMeasure space)) integrand =
        ENNReal.finite (NNTerm.add (NNTerm.mul head.2 (weight head.1))
          (Table.mk tail |>.integral weight)).denote
      rw [lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac_of_measurable_singleton space _ _ (points head (List.Mem.head _)),
        agree head (List.Mem.head _),
        induction (fun row member => points row (List.Mem.tail _ member))
          (fun row member => agree row (List.Mem.tail _ member)),
        finite_add, finite_mul]

/-- A measurable region weighs, under the pushed-forward measure, the rows a
decision places in it. -/
@[trust_claim] theorem toMeasure_map_weightWhere (space : Space β) (table : Table α) (function : α → β)
    {region : Set β} (measurable : space.Measurable region) (holds : α → Bool)
    (agree : ∀ row ∈ table.weights, region (function row.1) ↔ holds row.1 = true) :
    (table.map function).toMeasure space region =
      ENNReal.finite (table.weightWhere holds).denote := by
  cases table with
  | mk weights =>
    induction weights with
    | nil => exact (Measure.zero_apply _).trans finite_zero.symm
    | cons head tail induction =>
      change Measure.add (Measure.smul (ENNReal.finite head.2.denote)
          (Measure.dirac space (function head.1)))
          ((Table.mk tail |>.map function).toMeasure space) region =
        ENNReal.finite (if holds head.1 then NNTerm.add head.2 (Table.mk tail |>.weightWhere holds)
          else (Table.mk tail |>.weightWhere holds)).denote
      rw [Measure.add_apply_measurable _ _ measurable,
        Measure.smul_apply_measurable _ _ measurable, Measure.dirac_apply space _ measurable,
        induction (fun row member => agree row (List.Mem.tail _ member))]
      have here := agree head (List.Mem.head _)
      by_cases inside : holds head.1 = true
      · simp only [here.mpr inside, inside, ↓reduceIte, ENNReal.mul_one, finite_add]
      · have outside : ¬region (function head.1) := fun member => inside (here.mp member)
        simp only [outside, inside, ↓reduceIte, ENNReal.mul_zero, ENNReal.zero_add,
          Bool.false_eq_true]

/-! ### Regrouping rows at points -/

/-- A table's rows regrouped at a list of points: each point weighs the rows
whose value it is. -/
def regroup [DecidableEq α] (table : Table α) (points : List α) : Table α :=
  ⟨points.map fun point => (point, table.weightWhere fun value => decide (value = point))⟩

/-- The real weight of the rows where a decision holds. -/
private noncomputable def rowSum (rows : List (α × NNTerm)) (holds : α → Bool) : NNReal :=
  rows.foldr (fun row rest =>
    NNReal.add (if holds row.1 then row.2.denote else NNReal.zero) rest) NNReal.zero

/-- A sum of reals over a list of points. -/
private noncomputable def pointSum (points : List α) (summand : α → NNReal) : NNReal :=
  points.foldr (fun point rest => NNReal.add (summand point) rest) NNReal.zero

private theorem rowSum_cons (row : α × NNTerm) (rest : List (α × NNTerm)) (holds : α → Bool) :
    rowSum (row :: rest) holds =
      NNReal.add (if holds row.1 then row.2.denote else NNReal.zero) (rowSum rest holds) := rfl

private theorem integral_cons (row : α × NNTerm) (rest : List (α × NNTerm))
    (weight : α → NNTerm) :
    (Table.mk (row :: rest)).integral weight =
      NNTerm.add (NNTerm.mul row.2 (weight row.1)) ((Table.mk rest).integral weight) := rfl

private theorem denote_weightWhere (rows : List (α × NNTerm)) (holds : α → Bool) :
    ((Table.mk rows).weightWhere holds).denote = rowSum rows holds := by
  induction rows with
  | nil => exact NNTerm.denote_zero
  | cons row rest induction =>
      change (if holds row.1 then NNTerm.add row.2 ((Table.mk rest).weightWhere holds)
        else (Table.mk rest).weightWhere holds).denote =
          NNReal.add (if holds row.1 then row.2.denote else NNReal.zero) (rowSum rest holds)
      cases inside : holds row.1
      · simp only [Bool.false_eq_true, ↓reduceIte, induction, NNReal.zero_add]
      · simp only [↓reduceIte, NNTerm.denote_add, induction]

private theorem pointSum_zero {points : List α} {summand : α → NNReal}
    (zero : ∀ point ∈ points, summand point = NNReal.zero) :
    pointSum points summand = NNReal.zero := by
  induction points with
  | nil => rfl
  | cons point rest induction =>
      change NNReal.add (summand point) (pointSum rest summand) = NNReal.zero
      rw [zero point (List.mem_cons_self ..),
        induction fun other member => zero other (List.mem_cons_of_mem _ member),
        NNReal.zero_add]

private theorem pointSum_add (points : List α) (left right : α → NNReal) :
    pointSum points (fun point => NNReal.add (left point) (right point)) =
      NNReal.add (pointSum points left) (pointSum points right) := by
  open Problib.Real.AC in
  induction points with
  | nil => exact (NNReal.zero_add _).symm
  | cons point rest induction =>
      change NNReal.add (NNReal.add (left point) (right point)) (pointSum rest _) =
        NNReal.add (NNReal.add (left point) (pointSum rest left))
          (NNReal.add (right point) (pointSum rest right))
      rw [induction]
      ac_rfl

/-- Over distinct points, a value's weight lands at the one point it is. -/
private theorem pointSum_single [DecidableEq α] (holds : α → Bool) (value : α)
    (weight : NNReal) {points : List α} (distinct : points.Nodup) (member : value ∈ points) :
    pointSum points (fun point => if holds point then
        (if decide (value = point) then weight else NNReal.zero) else NNReal.zero) =
      if holds value then weight else NNReal.zero := by
  induction points with
  | nil => nomatch member
  | cons point rest induction =>
      obtain ⟨fresh, restDistinct⟩ := List.nodup_cons.mp distinct
      change NNReal.add _ (pointSum rest _) = _
      by_cases same : value = point
      · subst same
        rw [pointSum_zero fun other listed => ?_, NNReal.add_zero]
        · simp only [decide_true, ↓reduceIte]
        · have different : value ≠ other := fun equal => fresh (equal ▸ listed)
          simp only [different, decide_false, Bool.false_eq_true, ↓reduceIte, ite_self]
      · rw [induction restDistinct ((List.mem_cons.mp member).resolve_left same)]
        simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte, ite_self,
          NNReal.zero_add]

/-- Regrouping a table at distinct points that hold its values keeps the
weight of every decision. -/
@[trust_claim] theorem weightWhere_regroup [DecidableEq α] (table : Table α) {points : List α}
    (distinct : points.Nodup) (cover : ∀ row ∈ table.weights, row.1 ∈ points)
    (holds : α → Bool) :
    ((table.regroup points).weightWhere holds).denote = (table.weightWhere holds).denote := by
  obtain ⟨rows⟩ := table
  have mapped : ∀ points : List α, rowSum (points.map fun point =>
      (point, (Table.mk rows).weightWhere fun value => decide (value = point))) holds =
        pointSum points fun point => if holds point then
          rowSum rows (fun value => decide (value = point)) else NNReal.zero := by
    intro points
    induction points with
    | nil => rfl
    | cons point rest induction =>
        change NNReal.add _ (rowSum (rest.map _) holds) = NNReal.add _ (pointSum rest _)
        rw [induction, denote_weightWhere]
  rw [regroup, denote_weightWhere, denote_weightWhere, mapped]
  clear mapped
  induction rows with
  | nil => exact pointSum_zero fun point _ => by cases holds point <;> rfl
  | cons row rest induction =>
      have split : ∀ point, (if holds point then
          rowSum (row :: rest) (fun value => decide (value = point)) else NNReal.zero) =
          NNReal.add (if holds point then
              (if decide (row.1 = point) then row.2.denote else NNReal.zero) else NNReal.zero)
            (if holds point then rowSum rest (fun value => decide (value = point))
              else NNReal.zero) := fun point => by
        cases holds point
        · simp only [Bool.false_eq_true, ↓reduceIte, NNReal.zero_add]
        · rfl
      simp only [split]
      rw [pointSum_add, pointSum_single holds row.1 row.2.denote distinct
          (cover row (List.mem_cons_self ..)),
        induction fun other member => cover other (List.mem_cons_of_mem _ member)]
      rfl

/-- A decision weighs nothing exactly when every row it holds at weighs
nothing. -/
@[trust_claim] theorem weightWhere_eq_zero (table : Table α) (holds : α → Bool) :
    (table.weightWhere holds).denote = NNReal.zero ↔
      ∀ row ∈ table.weights, holds row.1 = true → row.2.denote = NNReal.zero := by
  obtain ⟨rows⟩ := table
  rw [denote_weightWhere]
  induction rows with
  | nil => exact iff_of_true rfl fun _ member => nomatch member
  | cons row rest induction =>
      change NNReal.add _ (rowSum rest holds) = NNReal.zero ↔ _
      rw [NNReal.add_eq_zero_iff, induction]
      constructor
      · rintro ⟨here, later⟩ other member inside
        rcases List.mem_cons.mp member with same | tail
        · subst same
          simp only [inside, ↓reduceIte] at here
          exact here
        · exact later other tail inside
      · intro all
        refine ⟨?_, fun other member inside => all other (List.mem_cons_of_mem _ member) inside⟩
        cases inside : holds row.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          exact all row (List.mem_cons_self ..) inside

/-- Integrating against unit weights at a list of points, where a decision
holds, weighs the points as the rows of their masses. -/
@[trust_claim] theorem integral_ones (points : List α) (mass : α → NNTerm) (holds : α → Bool) :
    ((Table.mk (points.map fun point => (point, NNTerm.one))).integral fun point =>
        if holds point then mass point else NNTerm.zero).denote =
      ((Table.mk (points.map fun point => (point, mass point))).weightWhere holds).denote := by
  rw [denote_weightWhere]
  induction points with
  | nil => exact NNTerm.denote_zero
  | cons point rest induction =>
      rw [List.map_cons, List.map_cons, integral_cons, rowSum_cons, NNTerm.denote_add,
        NNTerm.denote_mul, NNTerm.denote_one, NNReal.one_mul, induction]
      show NNReal.add (if holds point then mass point else NNTerm.zero).denote _ =
        NNReal.add (if holds point then (mass point).denote else NNReal.zero) _
      cases holds point
      · simp only [Bool.false_eq_true, ↓reduceIte, NNTerm.denote_zero]
      · rfl

end Table

end RePPL.Ch.Finite
