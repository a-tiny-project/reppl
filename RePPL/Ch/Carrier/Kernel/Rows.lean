module

public import RePPL.Ch.Carrier.Kernel
public import RePPL.Ch.Syntax.Type.Position
public import Probability.Measure.Kernel.Product.Transport
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Rows of a finite product of kernels

A finite product of kernels is an iterated product measure at each input. It
splits into blocks (`finProduct_append`) and into rows (`finProduct_rows`), and
pushing every factor forward along one map pushes the product forward
coordinatewise (`finProduct_map`). A shape's product is by definition the finite
product over its row-major positions, read back as a table over its indices
(`product_flat`). Its rows give the product over the head extent of the
products over the rest of the shape (`product_cons_apply`).
-/

namespace RePPL.Ch.Carrier.Kernel.GradedKernel

open Probability.Measure Probability.Measure.Real Probability.Real
open Syntax.Type.Shape (size position unposition position_lt position_unposition
  unposition_position)

variable {carrier result : Type} {source : Space carrier} {target : Space result}
  {grade : Syntax.Type.Grade}

/-- Join a tuple over `Fin first` and a tuple over `Fin second` into one over
`Fin (second + first)`, the first tuple at the start. -/
def append (first second : Nat) (pair : (Fin first → result) × (Fin second → result)) :
    Fin (second + first) → result := fun index =>
  if early : index.val < first then pair.1 ⟨index.val, early⟩
  else pair.2 ⟨index.val - first, by have := index.isLt; omega⟩

theorem append_measurable (first second : Nat) :
    MeasurableMap
      (Space.product (Space.pi fun _ : Fin first => target) (Space.pi fun _ : Fin second => target))
      (Space.pi fun _ : Fin (second + first) => target) (append first second) := by
  refine Space.pi_measurable fun index => ?_
  by_cases early : index.val < first
  · have reads : (fun pair : (Fin first → result) × (Fin second → result) =>
          append first second pair index) = fun pair => pair.1 ⟨index.val, early⟩ := by
      funext pair
      simp only [append, early, ↓reduceDIte]
    rw [reads]
    exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : Fin first => target) _)
      (Space.first_measurable (Space.pi fun _ : Fin first => target)
        (Space.pi fun _ : Fin second => target))
  · have reads : (fun pair : (Fin first → result) × (Fin second → result) =>
          append first second pair index) =
          fun pair => pair.2 ⟨index.val - first, by have := index.isLt; omega⟩ := by
      funext pair
      simp only [append, early, ↓reduceDIte]
    rw [reads]
    exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : Fin second => target) _)
      (Space.second_measurable (Space.pi fun _ : Fin first => target)
        (Space.pi fun _ : Fin second => target))

/-- Read a tuple of `columns * rows` entries as `rows` rows of `columns`
entries, row after row. -/
def unflatten (columns rows : Nat) (flat : Fin (columns * rows) → result) :
    Fin rows → Fin columns → result :=
  fun row column => flat ⟨_, position_lt row column⟩

theorem unflatten_measurable (columns rows : Nat) :
    MeasurableMap (Space.pi fun _ : Fin (columns * rows) => target)
      (Space.pi fun _ : Fin rows => Space.pi fun _ : Fin columns => target)
      (unflatten columns rows) :=
  Space.pi_measurable fun row => Space.pi_measurable fun column =>
    Space.coordinate_measurable (fun _ : Fin (columns * rows) => target) ⟨_, position_lt row column⟩

theorem each_measurable {middle : Type} {between : Space middle} (count : Nat)
    {function : middle → result} (measurable : MeasurableMap between target function) :
    MeasurableMap (Space.pi fun _ : Fin count => between) (Space.pi fun _ : Fin count => target)
      (fun table index => function (table index)) :=
  Space.pi_measurable fun index =>
    MeasurableMap.comp measurable (Space.coordinate_measurable (fun _ : Fin count => between) index)

private theorem map_congr {α β : Type} {domain : Space α} {codomain : Space β}
    {first second : Measure domain} (lawEqual : first = second) {before after : α → β}
    (beforeMeasurable : MeasurableMap domain codomain before)
    (afterMeasurable : MeasurableMap domain codomain after)
    (equal : ∀ value, before value = after value) :
    first.map before beforeMeasurable = second.map after afterMeasurable := by
  cases lawEqual
  exact Measure.map_congr_function _ _ _ (funext equal)

theorem map_kernel_apply {middle : Type} {between : Space middle}
    (graded : GradedKernel source between grade) (function : middle → result)
    (measurable : MeasurableMap between target function) (input : carrier) :
    (graded.map function measurable).kernel input =
      (graded.kernel input).map function measurable :=
  Kernel.map_apply _ _ _ _

theorem finProduct_zero_apply (family : Fin 0 → GradedKernel source target grade)
    (input : carrier) :
    (finProduct 0 family).kernel input =
      Measure.dirac (Space.pi fun _ : Fin 0 => target) fun coordinate => coordinate.elim0 :=
  rfl

theorem finProduct_succ_apply (count : Nat) (family : Fin (count + 1) → GradedKernel source target grade)
    (input : carrier) :
    (finProduct (count + 1) family).kernel input =
      (Measure.prod ((family 0).kernel input)
          ((finProduct count fun coordinate => family coordinate.succ).kernel input)
          ((finProduct count fun coordinate => family coordinate.succ).sfinite.measure input)).map
        (fun pair => Fin.cases pair.1 pair.2) (cons_measurable target count) := by
  rw [finProduct, map_kernel_apply, pair_apply]

theorem finProduct_one_apply (family : Fin 1 → GradedKernel source target grade) (input : carrier) :
    (finProduct 1 family).kernel input =
      ((family 0).kernel input).map (fun value _ => value)
        (Space.pi_measurable fun _ => MeasurableMap.identity target) := by
  rw [finProduct_succ_apply]
  erw [Measure.prod_dirac_right _ ((family 0).sfinite.measure input)]
  rw [Measure.map_comp]
  exact map_congr rfl _ _ fun _ => funext fun index => Fin.cases rfl (fun inner => inner.elim0) index

/-- A product of `second + first` kernels is, at each input, the independent
pair of the product of the first `first` and the product of the remaining
`second`, joined. -/
@[trust_claim] theorem finProduct_append :
    (first second : Nat) → (family : Fin (second + first) → GradedKernel source target grade) →
      (input : carrier) →
      (finProduct (second + first) family).kernel input =
        (Measure.prod
            ((finProduct first fun index =>
              family ⟨index.val, by have := index.isLt; omega⟩).kernel input)
            ((finProduct second fun index =>
              family ⟨index.val + first, by have := index.isLt; omega⟩).kernel input)
            ((finProduct second fun index =>
              family ⟨index.val + first, by have := index.isLt; omega⟩).sfinite.measure input)).map
          (append first second) (append_measurable first second)
  | 0, second, family, input => by
      rw [finProduct_zero_apply, Measure.prod_dirac_left, Measure.map_comp,
        ← Measure.map_id ((finProduct (second + 0) family).kernel input)]
      refine map_congr rfl _ _ fun value => funext fun index => ?_
      simp only [append, Nat.not_lt_zero, ↓reduceDIte]
      rfl
  | first + 1, second, family, input => by
      change (finProduct (second + first + 1) family).kernel input = _
      rw [finProduct_succ_apply,
        Measure.prod_congr_right _ _
          ((((finProduct first fun index => family (⟨index.val, by
              have := index.isLt; omega⟩ : Fin (second + first)).succ).sfinite.measure input).prod
            ((finProduct second fun index => family (⟨index.val + first, by
              have := index.isLt; omega⟩ : Fin (second + first)).succ).sfinite.measure input)).map
            (append first second) (append_measurable first second))
          (finProduct_append first second (fun index => family index.succ) input),
        Measure.prod_map_right, Measure.map_comp, finProduct_succ_apply, Measure.prod_map_left,
        Measure.prod_associate, Measure.map_comp, Measure.map_comp]
      refine map_congr (Measure.prod_certificate_irrelevant _ _ _ _) _ _ fun value =>
        funext fun index => ?_
      refine Fin.cases ?_ (fun inner => ?_) index
      · show _ = append (first + 1) second (Fin.cases value.1 value.2.1, value.2.2) 0
        simp only [append]
        rfl
      · show append first second value.2 inner =
          append (first + 1) second (Fin.cases value.1 value.2.1, value.2.2) inner.succ
        simp only [append, Fin.val_succ, Nat.add_lt_add_iff_right]
        split
        · rfl
        · exact congrArg value.2.2 (Fin.ext (by simp only [Nat.add_sub_add_right]))

/-- Pushing every factor forward along one map pushes a finite product forward
coordinatewise. -/
@[trust_claim] theorem finProduct_map {middle : Type} {between : Space middle}
    (function : middle → result) (measurable : MeasurableMap between target function) :
    (count : Nat) → (family : Fin count → GradedKernel source between grade) →
      (input : carrier) →
      (finProduct count fun index => (family index).map function measurable).kernel input =
        ((finProduct count family).kernel input).map (fun table index => function (table index))
          (each_measurable count measurable)
  | 0, family, input => by
      rw [finProduct_zero_apply, finProduct_zero_apply, Measure.map_dirac]
      exact congrArg _ (funext fun index => index.elim0)
  | count + 1, family, input => by
      rw [finProduct_succ_apply, map_kernel_apply,
        Measure.prod_congr_right _ _
          (((finProduct count fun index => family index.succ).sfinite.measure input).map
            (fun table index => function (table index)) (each_measurable count measurable))
          (finProduct_map function measurable count (fun index => family index.succ) input),
        ← Measure.prod_map, Measure.map_comp, finProduct_succ_apply, Measure.map_comp]
      exact map_congr rfl _ _ fun value => funext fun index =>
        Fin.cases rfl (fun _ => rfl) index

/-- A product of `columns * rows` kernels is, at each input, the product of its
`rows` row products read in row-major order: the entry at a row and column is
the factor at `row * columns + column`. -/
@[trust_claim] theorem finProduct_rows (columns : Nat) :
    (rows : Nat) → (family : Fin (columns * rows) → GradedKernel source target grade) →
      (input : carrier) →
      (finProduct rows fun row => finProduct columns fun column =>
          family ⟨_, position_lt row column⟩).kernel input =
        ((finProduct (columns * rows) family).kernel input).map (unflatten columns rows)
          (unflatten_measurable columns rows)
  | 0, family, input => by
      change _ = ((finProduct 0 family).kernel input).map _ _
      rw [finProduct_zero_apply, finProduct_zero_apply, Measure.map_dirac]
      exact congrArg _ (funext fun row => row.elim0)
  | rows + 1, family, input => by
      change _ = ((finProduct (columns * rows + columns) family).kernel input).map _ _
      rw [finProduct_succ_apply, finProduct_append columns (columns * rows),
        Measure.map_comp]
      have head : (finProduct columns fun column =>
            family ⟨(0 : Fin (rows + 1)).val * columns + column.val, position_lt 0 column⟩).kernel
              input =
          (finProduct columns fun index => family ⟨index.val, by
            have := index.isLt; show _ < columns * rows + columns; omega⟩).kernel input :=
        finProduct_congr_at columns _ _ input input fun column =>
          congrArg (fun index => (family index).kernel input)
            (Fin.ext (by show 0 * columns + column.val = column.val; rw [Nat.zero_mul, Nat.zero_add]))
      have tail : (finProduct rows fun row => finProduct columns fun column =>
            family ⟨row.succ.val * columns + column.val, position_lt row.succ column⟩).kernel input =
          ((finProduct (columns * rows) fun index => family ⟨index.val + columns, by
              have := index.isLt; show _ < columns * rows + columns; omega⟩).kernel input).map
            (unflatten columns rows) (unflatten_measurable columns rows) :=
        (finProduct_congr_at rows _ (fun row => finProduct columns fun column =>
            family ⟨(row.val * columns + column.val) + columns, by
              have := position_lt row column; show _ < columns * rows + columns; omega⟩)
            input input fun row =>
          finProduct_congr_at columns _ _ input input fun column =>
            congrArg (fun index => (family index).kernel input)
              (Fin.ext (by
                show (row.val + 1) * columns + column.val = row.val * columns + column.val + columns
                rw [Nat.succ_mul]
                omega))).trans
          (finProduct_rows columns rows (fun index => family ⟨index.val + columns, by
            have := index.isLt; show _ < columns * rows + columns; omega⟩) input)
      rw [Measure.prod_congr_right _ _
          (((finProduct _ _).sfinite.measure input).map _ (unflatten_measurable columns rows)) tail,
        head, Measure.prod_map_right, Measure.map_comp]
      refine map_congr (Measure.prod_certificate_irrelevant _ _ _ _) _ _ fun value =>
        funext fun row => funext fun column => ?_
      refine Fin.cases ?_ (fun inner => ?_) row
      · show value.1 column = append columns (columns * rows) value ⟨0 * columns + column.val, _⟩
        simp only [append, Nat.zero_mul, Nat.zero_add, column.isLt, ↓reduceDIte]
      · show value.2 ⟨inner.val * columns + column.val, _⟩ =
          append columns (columns * rows) value ⟨(inner.val + 1) * columns + column.val, _⟩
        have late : ¬ (inner.val + 1) * columns + column.val < columns := by
          rw [Nat.succ_mul]; omega
        simp only [append, late, ↓reduceDIte]
        exact congrArg value.2 (Fin.ext (by
          show inner.val * columns + column.val = (inner.val + 1) * columns + column.val - columns
          rw [Nat.succ_mul]; omega))

/-- A product over a shape's indices of a family read at positions is the finite
product of the family, read back as a table over the indices. -/
@[trust_claim] theorem product_positions (shape : Syntax.Type.Shape)
    (family : Fin (size shape) → GradedKernel source target grade) (input : carrier) :
    (product shape fun index => family (position shape index)).kernel input =
      ((finProduct (size shape) family).kernel input).map (readPositions shape)
        (readPositions_measurable shape) := by
  rw [product_flat]
  exact congrArg (fun law => Measure.map law _ _)
    (finProduct_congr_at _ _ _ input input fun place =>
      congrArg (fun place => (family place).kernel input) (position_unposition shape place))

theorem product_nil_apply
    (family : Syntax.Type.Shape.Index [] → GradedKernel source target grade) (input : carrier) :
    (product [] family).kernel input =
      ((family ()).kernel input).map (fun value _ => value)
        (Space.pi_measurable fun _ => MeasurableMap.identity target) := by
  rw [product_flat]
  erw [finProduct_one_apply, Measure.map_comp]

private theorem rows_positions (extent : Nat) :
    (rest : Syntax.Type.Shape) →
      (family : Fin (size (extent :: rest)) → GradedKernel source target grade) →
      (input : carrier) →
      ((finProduct extent fun coordinate => product rest fun index =>
          family (position (extent :: rest) (coordinate, index))).kernel input).map
        (fun (table : Fin extent → Syntax.Type.Shape.Index rest → result)
          (index : Fin extent × Syntax.Type.Shape.Index rest) => table index.1 index.2)
        (Space.pi_measurable fun index : Fin extent × Syntax.Type.Shape.Index rest =>
          MeasurableMap.comp
            (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index rest => target) index.2)
            (Space.coordinate_measurable
              (fun _ : Fin extent => Space.pi fun _ : Syntax.Type.Shape.Index rest => target)
              index.1)) =
        ((finProduct (size (extent :: rest)) family).kernel input).map
          (readPositions (extent :: rest)) (readPositions_measurable (extent :: rest))
  | [], family, input => by
      erw [finProduct_congr_at extent _
          (fun coordinate => (family coordinate).map (fun value _ => value)
            (Space.pi_measurable fun _ => MeasurableMap.identity target)) input input
          fun coordinate => (product_nil_apply _ input).trans (map_kernel_apply _ _ _ input).symm,
        finProduct_map, Measure.map_comp]
  | next :: rest, family, input => by
      erw [finProduct_congr_at extent _
          (fun coordinate => (finProduct (size (next :: rest)) fun column =>
            family ⟨_, position_lt coordinate column⟩).map (readPositions (next :: rest))
              (readPositions_measurable (next :: rest))) input input
          fun coordinate => (product_positions (next :: rest)
            (fun column => family ⟨_, position_lt coordinate column⟩) input).trans
              (map_kernel_apply _ _ _ input).symm,
        finProduct_map, Measure.map_comp]
      refine Eq.trans (congrArg (fun law => Measure.map law _ _)
        (finProduct_rows (size (next :: rest)) extent family input)) ?_
      erw [Measure.map_comp]

theorem product_cons_apply (extent : Nat) (rest : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index (extent :: rest) → GradedKernel source target grade)
    (input : carrier) :
    (product (extent :: rest) family).kernel input =
      ((finProduct extent fun coordinate => product rest fun index =>
          family (coordinate, index)).kernel input).map
        (fun (table : Fin extent → Syntax.Type.Shape.Index rest → result)
          (index : Fin extent × Syntax.Type.Shape.Index rest) => table index.1 index.2)
        (Space.pi_measurable fun index : Fin extent × Syntax.Type.Shape.Index rest =>
          MeasurableMap.comp
            (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index rest => target) index.2)
            (Space.coordinate_measurable
              (fun _ : Fin extent => Space.pi fun _ : Syntax.Type.Shape.Index rest => target)
              index.1)) := by
  rw [product_flat, ← rows_positions extent rest]
  exact congrArg (fun law => Measure.map law _ _)
    (finProduct_congr_at extent _ _ input input fun coordinate =>
      product_congr_at rest _ _ input input fun index =>
        congrArg (fun index => (family index).kernel input)
          (unposition_position (extent :: rest) (coordinate, index)))

end RePPL.Ch.Carrier.Kernel.GradedKernel
