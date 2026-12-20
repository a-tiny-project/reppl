module

public import RePPL.Ch.Meaning.FirstOrder.ProductRead
public import RePPL.Ch.Meaning.FirstOrder.MemoProduct
public import Probability.Measure.Kernel.Pi.Reads
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Probability

/-- A finite product of probability laws has the product law on its carried
entries. This bridge needs no interpretation of a whole Church program. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.FirstOrder.Reads.finProduct_isProduct
    {parameter domain : QuasiBorel.Space QuasiBorel.SFinite.realSource} {carrier : Type}
    {target : Measure.Space carrier} {read : domain.Carrier → carrier}
    (measurable : Measure.MeasurableMap domain.toMeasurable target read) (count : Nat)
    (family : Fin count → QuasiBorel.Hom parameter (Meaning.Space.Monad.laws .prob domain))
    (point : parameter.Carrier) :
    Measure.Pi.IsProduct
      ((Meaning.Space.Monad.Laws.embed .prob _
          (Meaning.Space.Tensor.Laws.finProduct .prob count family point)).val.map
        (fun tuple index => read (tuple index))
        (Meaning.FirstOrder.ProductRead.entries_measurable measurable))
      (fun index =>
        (Meaning.Space.Monad.Laws.embed .prob domain (family index point)).val.map read
          measurable) := by
  let measures := fun index =>
    (Meaning.Space.Monad.Laws.embed .prob domain (family index point)).val.map read measurable
  have probabilities : ∀ index, Measure.Measure.IsProbability (measures index) := fun index =>
    (family index point).val.property.map read measurable
  let kernels : Fin count →
      Carrier.Kernel.GradedKernel (Measure.Space.discrete Unit) target .prob := fun index =>
        ⟨Measure.Kernel.const _ (measures index),
          (Measure.Kernel.IsFinite.const _ (probabilities index).to_finite).toSFinite,
          fun _ _ => probabilities index⟩
  have bridge := Meaning.FirstOrder.ProductRead.sequence_read measurable point () count
    (fun index => QuasiBorel.Hom.comp (Meaning.Space.Monad.Laws.embed .prob domain) (family index))
    kernels (fun _ => rfl)
  rw [Meaning.Space.Laws.embed_finProduct]
  change Measure.Pi.IsProduct
    ((QuasiBorel.SFinite.sequence count _ point).val.map _ _) measures
  rw [bridge]
  exact RePPL.Ch.Meaning.FirstOrder.MemoProduct.finProduct_isProduct () count kernels

/-- The shaped product has the same carried product law, including empty
extents. Reconstruction uses this form before mapping entries to a tensor. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.FirstOrder.Reads.product_isProduct
    {parameter domain : QuasiBorel.Space QuasiBorel.SFinite.realSource} {carrier : Type}
    {target : Measure.Space carrier} {read : domain.Carrier → carrier}
    (measurable : Measure.MeasurableMap domain.toMeasurable target read) (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape →
      QuasiBorel.Hom parameter (Meaning.Space.Monad.laws .prob domain))
    (point : parameter.Carrier) :
    Measure.Pi.IsProduct
      ((Meaning.Space.Monad.Laws.embed .prob _
          (Meaning.Space.Tensor.Laws.product .prob shape family point)).val.map
        (fun tuple index => read (tuple index))
        (Meaning.FirstOrder.ProductRead.entries_measurable measurable))
      (fun index =>
        (Meaning.Space.Monad.Laws.embed .prob domain (family index point)).val.map read
          measurable) := by
  let measures := fun index =>
    (Meaning.Space.Monad.Laws.embed .prob domain (family index point)).val.map read measurable
  have probabilities : ∀ index, Measure.Measure.IsProbability (measures index) := fun index =>
    (family index point).val.property.map read measurable
  let kernels : Syntax.Type.Shape.Index shape →
      Carrier.Kernel.GradedKernel (Measure.Space.discrete Unit) target .prob := fun index =>
        ⟨Measure.Kernel.const _ (measures index),
          (Measure.Kernel.IsFinite.const _ (probabilities index).to_finite).toSFinite,
          fun _ _ => probabilities index⟩
  have bridge := Meaning.FirstOrder.ProductRead.product_entries_read measurable point () shape
    (fun index => QuasiBorel.Hom.comp (Meaning.Space.Monad.Laws.embed .prob domain) (family index))
    kernels (fun _ => rfl)
  rw [Meaning.Space.Laws.embed_product]
  change Measure.Pi.IsProduct
    ((Meaning.Space.Tensor.Laws.product .sfin shape _ point).val.map _ _) measures
  rw [bridge]
  exact RePPL.Ch.Meaning.FirstOrder.MemoProduct.product_isProduct () shape kernels

/-- A table's finitely many reads agree with a finite product whose laws match
only at representative lanes; all other lane laws are immaterial. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.FirstOrder.Reads.reads_mixed {key carrier : Type}
    {target : Measure.Space carrier}
    {table : Measure.Measure (Measure.Space.pi fun _ : key => target)}
    {body : key → Measure.Measure target} (product : Measure.Pi.IsProduct table body) {count : Nat}
    (keys : Fin count → key) (first : Fin count → Fin count)
    (firstKey : ∀ index, keys (first index) = keys index)
    (shared : ∀ left right, keys left = keys right → first left = first right)
    {lanes : Measure.Measure (Measure.Space.pi fun _ : Fin count => target)}
    {laneLaws : Fin count → Measure.Measure target}
    (independent : Measure.Pi.IsProduct lanes laneLaws)
    (agree : ∀ index, first index = index → laneLaws index = body (keys index)) :
    table.map (fun table index => table (keys index))
        (Measure.Space.pi_reindex (fun _ : key => target) keys) =
      lanes.map (fun lanes index => lanes (first index))
        (Measure.Space.pi_reindex (fun _ : Fin count => target) first) :=
  product.reads_mixed keys first firstKey shared independent agree

end RePPL.Ch.HigherOrder
