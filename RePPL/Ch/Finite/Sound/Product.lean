import RePPL.Ch.Finite.Sound.Trust
import RePPL.Ch.Finite.Sound.Law
import RePPL.Ch.HigherOrder.Tensor
import RePPL.Ch.Semantics.Interpretation
import Problib.Measure.Integral.Lebesgue.Measure
import Problib.Measure.Integral.Lebesgue.Transport
import Trust.Claim

/-! # Independent products of finite tables represent products of laws

`vmap` runs its body once per index of a shape, independently. The evaluator
builds that product in the partial-table effect, one fold over the shape.

A defined product need not have every factor defined: a factor with no rows ends
the fold at the empty table, whatever the later factors are. The agreement with
the higher-order law is therefore row-local, as it is for bind
(`product_represents`): the partial product of tables represents the product of
laws, given a witness only at each factor table that is defined. A factor table
with no rows represents the zero law, which absorbs the later factors as the
empty table does.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

open RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Probability

/-- A partial table reads an s-finite law under a row relation: wherever it is
defined, its rows keep their weights and relate to the rows of a table whose
measure the law is. -/
def ReadsLaw {α : Type} {space : Problib.QuasiBorel.Space Problib.QuasiBorel.SFinite.realSource}
    (related : α → space.Carrier → Prop) (table : Option (Table α))
    (law : Problib.QuasiBorel.SFinite.Law space) : Prop :=
  ∀ found, table = some found → ∃ semantic, RowsAgree related found semantic ∧
    law.val = semantic.toMeasure space.toMeasurable

section ReadsLaw

variable {α β : Type}
  {source target : Problib.QuasiBorel.Space Problib.QuasiBorel.SFinite.realSource}
  {related : α → source.Carrier → Prop} {other : β → target.Carrier → Prop}

theorem readsLaw_return {value : α} {point : source.Carrier} (holds : related value point) :
    ReadsLaw related (tableReturn value) (Problib.QuasiBorel.SFinite.pure source point) := by
  intro found defined
  obtain rfl : Table.dirac value = found := Option.some.inj defined
  refine ⟨Table.dirac point, .cons ⟨rfl, holds⟩ .nil, ?_⟩
  rw [Problib.QuasiBorel.SFinite.pure_val, Table.toMeasure_dirac]

theorem readsLaw_bind {table : Option (Table α)} {law : Problib.QuasiBorel.SFinite.Law source}
    (reads : ReadsLaw related table law) (continuation : α → Option (Table β))
    (kernel : Problib.QuasiBorel.Hom source (Problib.QuasiBorel.SFinite.object target))
    (each : ∀ value point, related value point → ReadsLaw other (continuation value) (kernel point)) :
    ReadsLaw other (tableBind table continuation) (Problib.QuasiBorel.SFinite.bind law kernel) := by
  intro found defined
  obtain ⟨sourceTable, sourceFound, rows⟩ := Option.bind_eq_some_iff.mp defined
  obtain ⟨family, familyRows, rfl⟩ := bindTable?_rows _ _ rows
  obtain ⟨semantic, agree, equal⟩ := reads sourceTable sourceFound
  obtain ⟨image, imageAgree, imageEqual⟩ := RowsAgree.bind agree family kernel
    fun row member point holds => each row.1 point holds (family row.1) (familyRows row member)
  exact ⟨image, imageAgree, by rw [Problib.QuasiBorel.SFinite.bind_val, equal, imageEqual]⟩

/-- A pushforward of the law reads the same partial table, with its semantic
rows pushed forward. -/
theorem readsLaw_mapRight {other : α → target.Carrier → Prop} {table : Option (Table α)}
    {law : Problib.QuasiBorel.SFinite.Law source} (reads : ReadsLaw related table law)
    (morphism : Problib.QuasiBorel.Hom source target)
    (preserves : ∀ value point, related value point → other value (morphism point)) :
    ReadsLaw other table (Problib.QuasiBorel.SFinite.map morphism law) := by
  intro found defined
  obtain ⟨semantic, agree, equal⟩ := reads found defined
  refine ⟨semantic.map morphism, ?_, ?_⟩
  · clear equal defined
    cases found
    cases semantic
    dsimp only [RowsAgree, Table.map] at agree ⊢
    induction agree with
    | nil => exact .nil
    | cons head _ ih => exact .cons ⟨head.1, preserves _ _ head.2⟩ ih
  · rw [Problib.QuasiBorel.SFinite.map_val, equal,
      Table.toMeasure_map semantic morphism morphism.toMeasurable]

/-- A pushforward of the law reads the table returned at every row's image. -/
theorem readsLaw_map {table : Option (Table α)} {law : Problib.QuasiBorel.SFinite.Law source}
    (reads : ReadsLaw related table law) (function : α → β)
    (morphism : Problib.QuasiBorel.Hom source target)
    (preserves : ∀ value point, related value point → other (function value) (morphism point)) :
    ReadsLaw other (tableBind table fun value => tableReturn (function value))
      (Problib.QuasiBorel.SFinite.map morphism law) := by
  rw [← Problib.QuasiBorel.SFinite.bind_unit (Problib.QuasiBorel.SFinite.map morphism law),
    Problib.QuasiBorel.SFinite.bind_map]
  exact readsLaw_bind reads _ _ fun value point holds => readsLaw_return (preserves value point holds)

end ReadsLaw

/-- The extent product of partial tables reads the extent product of laws,
given a reading only where each factor table is defined. -/
theorem readsLaw_finProduct {α : Type}
    {space parameter : Problib.QuasiBorel.Space Problib.QuasiBorel.SFinite.realSource}
    {related : α → space.Carrier → Prop} (point : parameter.Carrier) :
    (extent : Nat) → (tables : Fin extent → Option (Table α)) →
    (family : Fin extent →
      Problib.QuasiBorel.Hom parameter (Problib.QuasiBorel.SFinite.object space)) →
    (∀ coordinate, ReadsLaw related (tables coordinate) (family coordinate point)) →
    ReadsLaw (fun (exact : Fin extent → α)
        (semantic : (Problib.QuasiBorel.Space.pi fun _ : Fin extent => space).Carrier) =>
          ∀ coordinate, related (exact coordinate) (semantic coordinate))
      (Shape.finProduct tableReturn tableBind extent tables)
      (Problib.QuasiBorel.SFinite.sequence extent family point)
  | 0, _, _, _ => by
      rw [Problib.QuasiBorel.SFinite.sequence_zero]
      exact readsLaw_return fun coordinate => coordinate.elim0
  | extent + 1, tables, family, each => by
      have tail := readsLaw_finProduct point extent (fun coordinate => tables coordinate.succ)
        (fun coordinate => family coordinate.succ) fun coordinate => each coordinate.succ
      rw [Problib.QuasiBorel.SFinite.sequence_succ, Problib.QuasiBorel.SFinite.product_apply,
        Problib.QuasiBorel.SFinite.map_bind]
      refine readsLaw_bind (each 0) _ _ fun head headPoint headHolds => ?_
      change ReadsLaw _ _ (Problib.QuasiBorel.SFinite.map (Problib.QuasiBorel.SFinite.cons space extent)
        (Problib.QuasiBorel.SFinite.map
          (Problib.QuasiBorel.Space.pairLeft space
            (Problib.QuasiBorel.Space.pi fun _ : Fin extent => space) headPoint)
          (Problib.QuasiBorel.SFinite.sequence extent (fun coordinate => family coordinate.succ)
            point)))
      refine readsLaw_mapRight (related := fun (exact : Fin (extent + 1) → α)
          (pair : space.Carrier × (Fin extent → space.Carrier)) =>
            ∀ coordinate, related (exact coordinate) (Fin.cases pair.1 pair.2 coordinate))
        (readsLaw_map tail (fun rest => Fin.cases (motive := fun _ => α) head rest) _ ?_) _
        fun _ _ holds => holds
      intro rest restPoint restHolds coordinate
      cases coordinate using Fin.cases with
      | zero => exact headHolds
      | succ coordinate => exact restHolds coordinate

/-- The shape product of partial tables reads the shape product of laws. -/
theorem readsLaw_product {α : Type}
    {space parameter : Problib.QuasiBorel.Space Problib.QuasiBorel.SFinite.realSource}
    {related : α → space.Carrier → Prop} (point : parameter.Carrier) :
    (shape : Shape) → (tables : Shape.Index shape → Option (Table α)) →
    (family : Shape.Index shape →
      Problib.QuasiBorel.Hom parameter (Problib.QuasiBorel.SFinite.object space)) →
    (∀ index, ReadsLaw related (tables index) (family index point)) →
    ReadsLaw (fun (exact : Shape.Index shape → α)
        (semantic : (Problib.QuasiBorel.Space.pi fun _ : Shape.Index shape => space).Carrier) =>
          ∀ index, related (exact index) (semantic index))
      (Shape.product tableReturn tableBind shape tables)
      (RePPL.Ch.HigherOrder.Laws.product .sfin shape family point)
  | [], _, _, each =>
      readsLaw_map (each ()) (fun value _ => value)
        (Problib.QuasiBorel.Space.tuple fun _ : Unit => Problib.QuasiBorel.Hom.identity space)
        fun _ _ holds _ => holds
  | extent :: rest, tables, family, each =>
      readsLaw_map
        (readsLaw_finProduct point extent _ _ fun coordinate =>
          readsLaw_product point rest (fun index => tables (coordinate, index))
            (fun index => family (coordinate, index)) fun index => each (coordinate, index))
        (fun (table : Fin extent → Shape.Index rest → α) (index : Shape.Index (extent :: rest)) =>
          table index.1 index.2)
        (RePPL.Ch.HigherOrder.Laws.reindex extent rest space)
        fun _ _ holds (index : Shape.Index (extent :: rest)) => holds index.1 index.2

/-- The partial product `vmap` evaluates represents the tensor law it draws: the
product of the factor laws read as a tensor. A witness is needed only at each
factor table that is defined; an empty earlier factor ends the fold at the
empty table, and the zero law it represents absorbs the later factors. -/
@[trust_claim] theorem product_represents {parameter : Problib.QuasiBorel.Space
      Problib.QuasiBorel.SFinite.realSource}
    {shape : Shape} {result : Ty} {grade : Grade}
    (tables : Shape.Index shape → Option (Table (result.denote base)))
    (family : Shape.Index shape → Problib.QuasiBorel.Hom parameter
      (RePPL.Ch.HigherOrder.laws grade (RePPL.Ch.HigherOrder.space result)))
    (point : parameter.Carrier)
    (each : ∀ index part, tables index = some part →
      TableRepresents result part
        (RePPL.Ch.HigherOrder.Laws.embed grade (RePPL.Ch.HigherOrder.space result)
          (family index point)))
    {table : Table ((Ty.tensor shape result).denote base)}
    (defined : Shape.product tableReturn tableBind shape tables = some table) :
    TableRepresents (.tensor shape result) table
      (RePPL.Ch.HigherOrder.Laws.embed grade (RePPL.Ch.HigherOrder.space (.tensor shape result))
        (RePPL.Ch.HigherOrder.Laws.map grade (RePPL.Ch.HigherOrder.ofEntries shape result)
          (RePPL.Ch.HigherOrder.Laws.product grade shape family point))) := by
  rw [RePPL.Ch.HigherOrder.Laws.embed_map, RePPL.Ch.HigherOrder.Laws.embed_product]
  exact readsLaw_mapRight (readsLaw_product point shape tables
      (fun index => Problib.QuasiBorel.Hom.comp
        (RePPL.Ch.HigherOrder.Laws.embed grade (RePPL.Ch.HigherOrder.space result)) (family index))
      each)
    (RePPL.Ch.HigherOrder.ofEntries shape result)
    (fun _ _ holds => valueRelated_tensor.mpr holds) table defined

end RePPL.Ch.Finite
