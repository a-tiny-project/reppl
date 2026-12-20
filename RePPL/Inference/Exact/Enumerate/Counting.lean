module

public import RePPL.Inference.Exact.Enumerate.Discrete
public import RePPL.Ch.Carrier.Points
public import RePPL.Ch.Carrier.Stock
public import Probability.Measure.Integral.Density.Atoms
meta import Trust.Claim

@[expose] public section

/-! # The stock reference of a discrete type counts

A discrete type has a stock reference, and it gives every point unit mass: a
Dirac mass at the unit, counting at a bool, a natural, an atom or an index, and
products and tagged sums of those. Its values have an injective code and
measurable singletons, so the stock counts: every measure on the type is its
point masses against the stock. A table's weight at a point is therefore its
density against the stock, whatever form holds the table. A finite universe is
discrete, so it reaches the same bridge. -/

set_option autoImplicit false

namespace RePPL.Inference.Enumerate

open Ch Ch.Carrier Ch.Syntax.Countable Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Probability.Measure Probability.Real

namespace Discrete

/-- A discrete type's stock reference exists and gives every point unit mass. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.stock_unit :
    {ty : Ty} →
      Exact.Enumerate.Discrete ty →
      ∃ reference : Stock.Reference ty,
        Stock.infer ty = some reference ∧
          ∀ point : ty.denote base, reference.stock.measure (Set.singleton point) = ENNReal.one
  | _, .unit =>
      ⟨_, rfl, fun point => by
        cases point
        exact Measure.dirac_apply_of_mem _ () (FirstOrder.unit.singleton_measurable ()) rfl⟩
  | _, .bool => ⟨_, rfl, fun point => Stock.Discrete.discrete_singleton Enumeration.bool point⟩
  | _, .nat => ⟨_, rfl, fun point => Stock.Discrete.discrete_singleton Enumeration.nat point⟩
  | _, .atom => ⟨_, rfl, fun point => Stock.Discrete.discrete_singleton Enumeration.string point⟩
  | _, .index shape =>
      ⟨_, rfl, fun point => Stock.Discrete.discrete_singleton (Enumeration.shapeIndex shape) point⟩
  | _, .product left right => by
      obtain ⟨first, firstInfer, firstUnit⟩ := left.stock_unit
      obtain ⟨second, secondInfer, secondUnit⟩ := right.stock_unit
      refine ⟨⟨.product first.result second.result, first.stock.product second.stock⟩, by
          change Option.bind (Stock.infer _) _ = _
          rw [firstInfer]
          change Option.bind (Stock.infer _) _ = _
          rw [secondInfer]
          rfl, fun point => ?_⟩
      have same : Set.singleton point =
          Set.product (Set.singleton point.1) (Set.singleton point.2) := Set.ext fun other =>
        Prod.ext_iff
      show Measure.prod _ _ _ (Set.singleton point) = _
      rw [same,
        Measure.prod_apply_product _ _ _ (first.result.singleton_measurable _)
          (second.result.singleton_measurable _),
        firstUnit, secondUnit, ENNReal.one_mul]
  | _, @Exact.Enumerate.Discrete.sum leftType rightType left right => by
      obtain ⟨first, firstInfer, firstUnit⟩ := left.stock_unit
      obtain ⟨second, secondInfer, secondUnit⟩ := right.stock_unit
      refine ⟨⟨.sum first.result second.result, first.stock.sum second.stock⟩, by
          change Option.bind (Stock.infer _) _ = _
          rw [firstInfer]
          change Option.bind (Stock.infer _) _ = _
          rw [secondInfer]
          rfl, fun point => ?_⟩
      have single := (FirstOrder.sum first.result second.result).singleton_measurable point
      show Measure.add _ _ (Set.singleton point) = _
      rw [Measure.add_apply_measurable _ _ single]
      erw [Measure.map_apply _ _ (MeasurableMap.inl _ _) single,
        Measure.map_apply _ _ (MeasurableMap.inr _ _) single]
      cases point with
      | inl value =>
          have here : Set.preimage Sum.inl
                (Set.singleton (Sum.inl value : leftType.denote base ⊕ rightType.denote base)) =
              Set.singleton value := Set.ext fun _ => ⟨Sum.inl.inj, congrArg Sum.inl⟩
          have there : Set.preimage Sum.inr
                (Set.singleton (Sum.inl value : leftType.denote base ⊕ rightType.denote base)) =
              Set.empty := Set.ext fun _ => ⟨fun same => (by cases same), False.elim⟩
          rw [here, there, firstUnit, Measure.empty_apply, ENNReal.add_zero]
      | inr value =>
          have here : Set.preimage Sum.inr
                (Set.singleton (Sum.inr value : leftType.denote base ⊕ rightType.denote base)) =
              Set.singleton value := Set.ext fun _ => ⟨Sum.inr.inj, congrArg Sum.inr⟩
          have there : Set.preimage Sum.inl
                (Set.singleton (Sum.inr value : leftType.denote base ⊕ rightType.denote base)) =
              Set.empty := Set.ext fun _ => ⟨fun same => (by cases same), False.elim⟩
          rw [here, there, secondUnit, Measure.empty_apply, ENNReal.zero_add]

/-- A discrete type has a stock reference. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.stock_supported {ty : Ty}
    (space : Exact.Enumerate.Discrete ty) : (Stock.infer ty).isSome = true := by
  obtain ⟨_, found, _⟩ := space.stock_unit
  simp [found]

/-- The stock reference of a discrete type counts. -/
theorem _root_.RePPL.Inference.Exact.Enumerate.Discrete.stock_counts {ty : Ty}
    (space : Exact.Enumerate.Discrete ty) (supported : (Stock.infer ty).isSome = true) :
    Measure.Counts ((Stock.infer ty).get supported).stock.measure := by
  obtain ⟨reference, found, unit⟩ := space.stock_unit
  have chosen : (Stock.infer ty).get supported = reference := by simp [found]
  rw [chosen]
  exact Measure.counts_of_atoms (space.enumeration base).encode
    (fun left right same => (space.enumeration base).encode_injective left right same)
    reference.result.singleton_measurable unit

end Discrete

end RePPL.Inference.Enumerate
