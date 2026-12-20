module

public import RePPL.Choir.Law.Table.Weights
public import RePPL.Ch.Meaning.Space.Tensor
public import RePPL.Ch.Exact.Table.Algebra
public import Probability.QuasiBorel.SFinite.Weight
public import Probability.Measure.Integral.Lebesgue.Transport

@[expose] public section

/-! # Continuation observations of independent products

A stored partial function can agree with many semantic functions, so its law
need not have finite support. `Observes` compares extended tests that agree
across the value relation at the table's visited rows. Restricting that premise
to visited rows lets demand-sensitive bind compose: the reference requires a
continuation only there. Literal zeros are pruned, while every other row,
including a nonliteral zero, remains a visited row.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Product

open RePPL.Ch RePPL.Ch.Syntax.Type Probability.Real Probability.QuasiBorel

/-- Every extended test agreeing at visited rows sees the table's weights. -/
def Observes {α : Type} {space : Space SFinite.realSource} (related : α → space.Carrier → Prop)
    (table : Exact.Table α) (law : SFinite.Law space) : Prop :=
  ∀ (test : Hom space SFinite.weightSpace) (observer : α → ENNReal),
    (∀ row ∈ table.prune.weights, ∀ point, related row.1 point → test point = observer row.1) →
      SFinite.integral space (test, law) = Weights.weigh table observer

section Algebra

variable {α β : Type} {source target : Space SFinite.realSource}
  {related : α → source.Carrier → Prop} {other : β → target.Carrier → Prop}

theorem observes_return {value : α} {point : source.Carrier} (holds : related value point) :
    Observes related (Exact.Table.dirac value) (SFinite.pure source point) := by
  intro test observer agree
  rw [SFinite.integral_pure, Weights.weigh_dirac]
  exact agree (value, Exact.Term.NNTerm.one) (List.mem_cons_self ..) point holds

theorem observes_prune {table : Exact.Table α} {law : SFinite.Law source}
    (observes : Observes related table law) : Observes related table.prune law := by
  intro test observer agree
  rw [Weights.weigh_prune]
  exact observes test observer (by simpa only [Weights.prune_idempotent] using agree)

theorem observes_bind {table : Exact.Table α} {law : SFinite.Law source}
    (observes : Observes related table law) (tables : α → Exact.Table β)
    (kernel : Hom source (SFinite.object target))
    (each : ∀ row ∈ table.prune.weights, ∀ point, related row.1 point →
      Observes other (tables row.1) (kernel point)) :
    Observes other (table.bind tables) (SFinite.bind law kernel) := by
  intro test observer agree
  rw [SFinite.integral_bind, Weights.weigh_bind]
  refine observes _ _ fun row member point holds => ?_
  apply each row member point holds test observer
  intro inner inside targetPoint relatedPoint
  exact agree (inner.1, Exact.Term.NNTerm.mul row.2 inner.2)
    (Weights.bind_mem_prune tables member inside) targetPoint relatedPoint

theorem observes_mapRight {table : Exact.Table α} {law : SFinite.Law source}
    (observes : Observes related table law) (morphism : Hom source target)
    {after : α → target.Carrier → Prop}
    (preserves : ∀ value point, related value point → after value (morphism point)) :
    Observes after table (SFinite.map morphism law) := by
  intro test observer agree
  rw [SFinite.integral_apply, SFinite.map_val,
    Probability.Measure.lintegral_map _ _ morphism.toMeasurable (SFinite.weight_measurable test)]
  exact (SFinite.integral_apply (Hom.comp test morphism) law).symm.trans (observes
    (Hom.comp test morphism) observer fun row member point holds =>
      agree row member (morphism point) (preserves row.1 point holds))

end Algebra

/-- Undefined is unavailable, not zero: an observation is required on success. -/
def PartialObserves {α : Type} {space : Space SFinite.realSource}
    (related : α → space.Carrier → Prop) (table : Option (Exact.Table α))
    (law : SFinite.Law space) : Prop :=
  ∀ found, table = some found → Observes related found law

section Partial

variable {α β : Type} {source target : Space SFinite.realSource}
  {related : α → source.Carrier → Prop} {other : β → target.Carrier → Prop}

theorem observes_partial_return {value : α} {point : source.Carrier} (holds : related value point) :
    PartialObserves related (Exact.Table.Algebra.tableReturn value)
      (SFinite.pure source point) := by
  intro found defined
  cases Option.some.inj defined
  exact observes_return holds

/-- The bind asks for a continuation only at each row the reference visits. -/
theorem observes_partial_bind {table : Option (Exact.Table α)} {law : SFinite.Law source}
    (observes : PartialObserves related table law) (tables : α → Option (Exact.Table β))
    (kernel : Hom source (SFinite.object target))
    (each : ∀ value point,
      related value point → PartialObserves other (tables value) (kernel point)) :
    PartialObserves other (Exact.Table.Algebra.tableBind table tables)
      (SFinite.bind law kernel) := by
  intro found defined
  obtain ⟨sourceTable, sourceFound, bound⟩ := Option.bind_eq_some_iff.mp defined
  obtain ⟨family, familyRows, rfl⟩ := Exact.Table.Bind.bindTable?_rows _ _ bound
  refine observes_bind (observes_prune (observes sourceTable sourceFound)) family kernel ?_
  intro row member point holds
  rw [Weights.prune_idempotent] at member
  exact each row.1 point holds (family row.1) (familyRows row member)

theorem observes_partial_mapRight {table : Option (Exact.Table α)} {law : SFinite.Law source}
    (observes : PartialObserves related table law) (morphism : Hom source target)
    {after : α → target.Carrier → Prop}
    (preserves : ∀ value point, related value point → after value (morphism point)) :
    PartialObserves after table (SFinite.map morphism law) :=
  fun found defined => observes_mapRight (observes found defined) morphism preserves

theorem observes_partial_map {table : Option (Exact.Table α)} {law : SFinite.Law source}
    (observes : PartialObserves related table law) (function : α → β) (morphism : Hom source target)
    (preserves : ∀ value point, related value point → other (function value) (morphism point)) :
    PartialObserves other
      (Exact.Table.Algebra.tableBind table fun value =>
        Exact.Table.Algebra.tableReturn (function value))
      (SFinite.map morphism law) := by
  rw [← SFinite.bind_unit (SFinite.map morphism law), SFinite.bind_map]
  exact observes_partial_bind observes _ _ fun value point holds =>
    observes_partial_return (preserves value point holds)

end Partial

/-- The reference's extent product preserves continuation observations, even
when a factor is unavailable after an empty prefix. -/
theorem observes_partial_finProduct {α : Type} {space parameter : Space SFinite.realSource}
    {related : α → space.Carrier → Prop} (point : parameter.Carrier) :
    (extent : Nat) →
      (tables : Fin extent → Option (Exact.Table α)) →
      (family : Fin extent → Hom parameter (SFinite.object space)) →
      (∀ coordinate, PartialObserves related (tables coordinate) (family coordinate point)) →
      PartialObserves
        (fun (exact : Fin extent → α) (semantic : (Space.pi fun _ : Fin extent => space).Carrier) =>
          ∀ coordinate, related (exact coordinate) (semantic coordinate))
        (Shape.finProduct Exact.Table.Algebra.tableReturn Exact.Table.Algebra.tableBind extent
          tables)
        (SFinite.sequence extent family point)
  | 0, _, _, _ => by
      rw [SFinite.sequence_zero]
      exact observes_partial_return fun coordinate => coordinate.elim0
  | extent + 1, tables, family, each => by
      have tail :=
        observes_partial_finProduct point extent (fun coordinate => tables coordinate.succ)
          (fun coordinate => family coordinate.succ) fun coordinate => each coordinate.succ
      rw [SFinite.sequence_succ, SFinite.product_apply, SFinite.map_bind]
      change PartialObserves _ (Exact.Table.Algebra.tableBind (tables 0) fun head =>
        Exact.Table.Algebra.tableBind (Shape.finProduct Exact.Table.Algebra.tableReturn Exact.Table.Algebra.tableBind extent
          (fun coordinate => tables coordinate.succ))
          (fun rest => Exact.Table.Algebra.tableReturn (Probability.Fin.cons (values := fun _ => α) head rest))) _
      refine observes_partial_bind (each 0) _ _ fun head headPoint headHolds => ?_
      change PartialObserves _ _ (SFinite.map (SFinite.cons space extent)
        (SFinite.map (Space.pairLeft space
          (Space.pi fun _ : Fin extent => space) headPoint)
          (SFinite.sequence extent (fun coordinate => family coordinate.succ) point)))
      refine observes_partial_mapRight
        (related := fun (exact : Fin (extent + 1) → α) (pair : space.Carrier ×
          (Fin extent → space.Carrier)) =>
            ∀ coordinate, related (exact coordinate) (Fin.cases pair.1 pair.2 coordinate))
        (observes_partial_map tail
          (fun rest => Probability.Fin.cons (values := fun _ => α) head rest) _ ?_)
        _ fun _ _ holds => holds
      intro rest restPoint restHolds coordinate
      cases coordinate using Fin.cases with
      | zero => exact headHolds
      | succ coordinate => exact restHolds coordinate

/-- Shape products in the actual partial-table effect preserve observations
without requiring finite semantic support or total factor evaluation. -/
theorem observes_partial_product {α : Type} {space parameter : Space SFinite.realSource}
    {related : α → space.Carrier → Prop} (point : parameter.Carrier) :
    (shape : Shape) →
      (tables : Shape.Index shape → Option (Exact.Table α)) →
      (family : Shape.Index shape → Hom parameter (SFinite.object space)) →
      (∀ index, PartialObserves related (tables index) (family index point)) →
      PartialObserves
        (fun (exact : Shape.Index shape → α) (semantic : (Space.pi fun _ : Shape.Index shape =>
          space).Carrier) =>
            ∀ index, related (exact index) (semantic index))
        (Shape.product Exact.Table.Algebra.tableReturn Exact.Table.Algebra.tableBind shape tables)
        (Meaning.Space.Tensor.Laws.product .sfin shape family point)
  | [], _, family, each => by
      rw [Meaning.Space.Tensor.Laws.product_nil]
      exact observes_partial_map (each ()) (fun value _ => value)
        (Space.tuple fun _ : Unit => Hom.identity space) fun _ _ holds _ => holds
  | extent :: rest, tables, family, each => by
      rw [Meaning.Space.Tensor.Laws.product_cons]
      exact observes_partial_map
        (observes_partial_finProduct point extent _ _ fun coordinate =>
          observes_partial_product point rest (fun index => tables (coordinate, index))
            (fun index => family (coordinate, index)) fun index => each (coordinate, index))
        (fun (table : Fin extent → Shape.Index rest → α) (index : Shape.Index (extent :: rest)) =>
          table index.1 index.2)
        (Meaning.Space.Tensor.Laws.reindex extent rest space)
        fun _ _ holds (index : Shape.Index (extent :: rest)) => holds index.1 index.2

end RePPL.Choir.Law.Table.Product
