import RePPL.Ch.HigherOrder.Conservativity
import Problib.Measure.Kernel.Pi.Reads
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

private theorem atomicEnvironment_measurable {context : Ctx}
    (e : Semantics.FirstOrderContext context) :
    Measure.MeasurableMap e.space (environment context).toMeasurable (ofAtomicEnvironmentHom e) := by
  intro region measurable
  have measured : (QuasiBorel.Space.ofMeasurable Measure.Real.borel e.space).toMeasurable.Measurable
      (Measure.Set.preimage (ofAtomicEnvironmentHom e) region) :=
    (ofAtomicEnvironmentHom e).toMeasurable measurable
  rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real (context_standardBorel e)] at measured
  exact measured

/-- Pure syntax has measurable evaluation on first-order contexts. Its
quasi-Borel interpretation transports through the two carrier comparisons. -/
@[trust_claim] theorem _root_.RePPL.Ch.Semantics.ValueMeasurable.of_pure
    {context : Ctx} {ty : Ty} (e : Semantics.FirstOrderContext context)
    (o : Semantics.FirstOrder ty) (value : Val context ty) (pure : Pure value) :
    Semantics.ValueMeasurable e o value pure := by
  let interpreted := Interpretable.of_pure pure
  have equal : (fun raw => toAtomic o (interpret value interpreted (ofAtomicEnvironmentHom e raw))) =
      value.eval Semantics.base pure :=
    funext (toAtomic_interpret_ofAtomic e o value pure interpreted)
  rw [Semantics.ValueMeasurable, ← equal]
  exact Measure.MeasurableMap.comp (toAtomic_measurable o)
    (Measure.MeasurableMap.comp (interpret value interpreted).toMeasurable
      (atomicEnvironment_measurable e))

/-- A finite product of probability laws has the product law on its carried
entries. This bridge needs no interpretation of a whole Church program. -/
@[trust_claim] theorem Laws.finProduct_isProduct
    {parameter domain : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {carrier : Type} {target : Measure.Space carrier} {read : domain.Carrier → carrier}
    (measurable : Measure.MeasurableMap domain.toMeasurable target read)
    (count : Nat) (family : Fin count → QuasiBorel.Hom parameter (laws .prob domain))
    (point : parameter.Carrier) :
    Measure.Pi.IsProduct
      ((Laws.embed .prob _ (Laws.finProduct .prob count family point)).val.map
        (fun tuple index => read (tuple index)) (entries_measurable measurable))
      (fun index => (Laws.embed .prob domain (family index point)).val.map read measurable) := by
  let measures := fun index => (Laws.embed .prob domain (family index point)).val.map read measurable
  have probabilities : ∀ index, Measure.Measure.IsProbability (measures index) :=
    fun index => (family index point).val.property.map read measurable
  let kernels : Fin count → Semantics.GradedKernel (Measure.Space.discrete Unit) target .prob :=
    fun index => ⟨Measure.Kernel.const _ (measures index),
      (Measure.Kernel.IsFinite.const _ (probabilities index).to_finite).toSFinite,
      fun _ _ => probabilities index⟩
  have bridge := sequence_read measurable point () count
    (fun index => QuasiBorel.Hom.comp (Laws.embed .prob domain) (family index)) kernels
    (fun _ => rfl)
  rw [Laws.embed_finProduct]
  change Measure.Pi.IsProduct
    ((QuasiBorel.SFinite.sequence count _ point).val.map _ _) measures
  rw [bridge]
  exact RePPL.Ch.HigherOrder.finProduct_isProduct () count kernels

/-- The shaped product has the same carried product law, including empty
extents. Reconstruction uses this form before mapping entries to a tensor. -/
@[trust_claim] theorem Laws.product_isProduct
    {parameter domain : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {carrier : Type} {target : Measure.Space carrier} {read : domain.Carrier → carrier}
    (measurable : Measure.MeasurableMap domain.toMeasurable target read)
    (shape : Shape) (family : Shape.Index shape → QuasiBorel.Hom parameter (laws .prob domain))
    (point : parameter.Carrier) :
    Measure.Pi.IsProduct
      ((Laws.embed .prob _ (Laws.product .prob shape family point)).val.map
        (fun tuple index => read (tuple index)) (entries_measurable measurable))
      (fun index => (Laws.embed .prob domain (family index point)).val.map read measurable) := by
  let measures := fun index => (Laws.embed .prob domain (family index point)).val.map read measurable
  have probabilities : ∀ index, Measure.Measure.IsProbability (measures index) :=
    fun index => (family index point).val.property.map read measurable
  let kernels : Shape.Index shape → Semantics.GradedKernel (Measure.Space.discrete Unit) target .prob :=
    fun index => ⟨Measure.Kernel.const _ (measures index),
      (Measure.Kernel.IsFinite.const _ (probabilities index).to_finite).toSFinite,
      fun _ _ => probabilities index⟩
  have bridge := product_entries_read measurable point () shape
    (fun index => QuasiBorel.Hom.comp (Laws.embed .prob domain) (family index)) kernels
    (fun _ => rfl)
  rw [Laws.embed_product]
  change Measure.Pi.IsProduct
    ((Laws.product .sfin shape _ point).val.map _ _) measures
  rw [bridge]
  exact RePPL.Ch.HigherOrder.product_isProduct () shape kernels

/-- A table's finitely many reads agree with a finite product whose laws match
only at representative lanes; all other lane laws are immaterial. -/
@[trust_claim] theorem Laws.reads_mixed
    {key carrier : Type} {target : Measure.Space carrier}
    {table : Measure.Measure (Measure.Space.pi fun _ : key => target)}
    {body : key → Measure.Measure target}
    (product : Measure.Pi.IsProduct table body) {count : Nat} (keys : Fin count → key)
    (first : Fin count → Fin count) (firstKey : ∀ index, keys (first index) = keys index)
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
