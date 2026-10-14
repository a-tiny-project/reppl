import RePPL.Ch.Stock.Real
import Problib.Measure.Kernel.Product.Finite
import Problib.Measure.Kernel.Product.Transport
import Trust.Claim

/-! Compound stocks follow the data's shape. Products multiply component
measures, sum tags keep their component measures, and finite lists sum the
product measure at each length. None depends on a program's support. -/

set_option autoImplicit false

namespace RePPL.Ch.Stock

open Problib.Measure

namespace MeasureData

/-- Push a stock through a measurable carrier map. -/
@[trust_claim] noncomputable def map {α β : Type} {source : Space α} {target : Space β}
    (stock : MeasureData source) (function : α → β)
    (measurable : MeasurableMap source target function) : MeasureData target :=
  ⟨stock.measure.map function measurable, stock.finite.map function measurable⟩

/-- Independent component measures on a pair. -/
@[trust_claim] noncomputable def product {α β : Type} {left : Space α} {right : Space β}
    (first : MeasureData left) (second : MeasureData right) :
    MeasureData (Space.product left right) :=
  ⟨Measure.prod first.measure second.measure second.finite, first.finite.prod second.finite⟩

/-- The tags of a sum preserve each component's mass. -/
@[trust_claim] noncomputable def sum {α β : Type} {left : Space α} {right : Space β}
    (first : MeasureData left) (second : MeasureData right) : MeasureData (Space.sum left right) :=
  let first := first.map Sum.inl (MeasurableMap.inl left right)
  let second := second.map Sum.inr (MeasurableMap.inr left right)
  ⟨Measure.add first.measure second.measure, first.finite.add second.finite⟩

/-- Finite products split at coordinate zero, with unit mass at the empty tuple. -/
@[trust_claim] noncomputable def finPower {α : Type} {space : Space α}
    (element : MeasureData space) : (extent : Nat) →
      MeasureData (Space.pi fun _ : Fin extent => space)
  | 0 => ⟨Measure.dirac _ (fun index => index.elim0),
      Measure.SFinite.ofFinite (Measure.IsFinite.dirac _ _)⟩
  | extent + 1 =>
      (element.product (finPower element extent)).map
        (fun pair => Fin.cases pair.1 pair.2) (Kernel.cons_measurable space extent)

/-- The stock product is the existing finite kernel product at any input. -/
@[trust_claim] theorem finPower_eq {α β : Type} (source : Space α) {space : Space β}
    (element : MeasureData space) : (extent : Nat) → (input : α) →
      Kernel.finProduct extent (fun _ => Kernel.const source element.measure)
        (fun _ => Kernel.IsSFinite.const source element.finite) input =
      (element.finPower extent).measure
  | 0, input => Kernel.finProduct_dirac 0 _ _ (values := fun index => index.elim0)
      (fun index => index.elim0)
  | extent + 1, input => by
      rw [Kernel.finProduct_succ_apply,
        Measure.prod_congr_right _ _ (element.finPower extent).finite
          (finPower_eq source element extent input)]
      rfl

/-- Shape products use the same leading-coordinate order as Shape.enumerate. -/
@[trust_claim] noncomputable def tensor {α : Type} {space : Space α}
    (element : MeasureData space) : (shape : Shape) →
      MeasureData (Space.pi fun _ : Shape.Index shape => space)
  | [] => element.map (fun value _ => value)
      (Space.pi_measurable fun _ => MeasurableMap.identity space)
  | [extent] => (finPower element extent).map (fun table index => table index.1)
      (Space.pi_measurable fun index =>
        Space.coordinate_measurable (fun _ : Fin extent => space) index.1)
  | extent :: next :: rest =>
      (finPower (tensor element (next :: rest)) extent).map
        (fun table index => table index.1 index.2)
        (Space.pi_measurable fun (index : Shape.Index (extent :: next :: rest)) => MeasurableMap.comp
          (Space.coordinate_measurable (fun _ : Shape.Index (next :: rest) => space) index.2)
          (Space.coordinate_measurable
            (fun _ : Fin extent => Space.pi fun _ : Shape.Index (next :: rest) => space) index.1))

/-- The product measure at one finite-list length. Cons prepends its next factor. -/
@[trust_claim] noncomputable def listLength {α : Type} {space : Space α}
    (element : MeasureData space) : Nat → MeasureData (Space.list space)
  | 0 => ⟨Measure.dirac _ [], Measure.SFinite.ofFinite (Measure.IsFinite.dirac _ [])⟩
  | length + 1 => (element.product (listLength element length)).map
      (fun pair => pair.1 :: pair.2) (ListSpace.cons_measurable space)

/-- Finite lists have the disjoint sum of their length-specific product measures. -/
@[trust_claim] noncomputable def list {α : Type} {space : Space α}
    (element : MeasureData space) : MeasureData (Space.list space) :=
  ⟨Measure.sum (fun length => (listLength element length).measure),
    Measure.SFinite.sum _ (fun length => (listLength element length).finite)⟩

/-- Only the length-zero component charges the empty list, with unit mass. -/
@[trust_claim] theorem list_nil {α : Type} {space : Space α} (element : MeasureData space) :
    element.list.measure (fun values => values = []) = Problib.Real.ENNReal.one := by
  have nilMeasurable : (Space.list space).Measurable (fun values : List α => values = []) := by
    have equal : (fun values : List α => values = []) =
        Set.preimage List.length (fun length : Nat => length = 0) := by
      funext values
      cases values <;> simp [Set.preimage]
    rw [equal]
    exact ListSpace.length_measurable space True.intro
  rw [list, Measure.sum_apply _ nilMeasurable,
    Problib.Real.ENNReal.tsum_eq_of_at_most_one_nonzero _ 0]
  · exact Measure.dirac_apply_of_mem _ _ nilMeasurable rfl
  · intro length different
    cases length with
    | zero => exact (different rfl).elim
    | succ length =>
        change ((element.product (listLength element length)).measure.map
          (fun pair => pair.1 :: pair.2) _) (fun values => values = []) = _
        rw [Measure.map_apply _ _ _ nilMeasurable]
        have empty : Set.preimage (fun pair : α × List α => pair.1 :: pair.2)
            (fun values => values = []) = Set.empty := by
          funext pair
          simp [Set.preimage, Set.empty]
        rw [empty, Measure.empty_apply]

end MeasureData
end RePPL.Ch.Stock
