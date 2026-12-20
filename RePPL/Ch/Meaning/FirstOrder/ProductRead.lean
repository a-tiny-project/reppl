module

public import RePPL.Ch.Meaning.Space.Values
public import RePPL.Ch.Meaning.Space.Tensor
public import RePPL.Ch.Carrier.Kernel.Rows
public import Probability.QuasiBorel.Measurable.StandardBorel
public import Probability.QuasiBorel.Probability.StandardBorel
public import Probability.QuasiBorel.SFinite.Probability.Normalize
public import Probability.Measure.Kernel.Product.Transport
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.FirstOrder.ProductRead

open Probability

/-- Reading each entry of a tuple through a measurable map is measurable. -/
theorem entries_measurable {ι : Type} {space : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {β : Type} {target : Measure.Space β} {read : space.Carrier → β}
    (readMeasurable : Measure.MeasurableMap (QuasiBorel.Space.toMeasurable space) target read) :
    Measure.MeasurableMap (QuasiBorel.Space.toMeasurable (QuasiBorel.Space.pi fun _ : ι => space))
      (Measure.Space.pi fun _ : ι => target) (fun tuple index => read (tuple index)) :=
  Measure.Space.pi_measurable fun index =>
    Measure.MeasurableMap.comp readMeasurable
      (QuasiBorel.Space.project (fun _ : ι => space) index).toMeasurable

/-- Reading both coordinates of a pair through measurable maps is measurable. -/
theorem pair_read_measurable {left right : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {α β : Type} {leftTarget : Measure.Space α} {rightTarget : Measure.Space β}
    {leftRead : left.Carrier → α} {rightRead : right.Carrier → β}
    (leftMeasurable : Measure.MeasurableMap (QuasiBorel.Space.toMeasurable left) leftTarget
      leftRead)
    (rightMeasurable : Measure.MeasurableMap (QuasiBorel.Space.toMeasurable right) rightTarget
      rightRead) :
    Measure.MeasurableMap (QuasiBorel.Space.toMeasurable (QuasiBorel.Space.product left right))
      (Measure.Space.product leftTarget rightTarget)
      (fun pair => (leftRead pair.1, rightRead pair.2)) :=
  Measure.Space.pair_measurable
    (Measure.MeasurableMap.comp leftMeasurable (QuasiBorel.Space.first left right).toMeasurable)
    (Measure.MeasurableMap.comp rightMeasurable (QuasiBorel.Space.second left right).toMeasurable)

/-- The independent product of two s-finite laws, read through measurable maps of
its factors, is the product measure of the two readings. -/
theorem product_read {left right : QuasiBorel.Space QuasiBorel.SFinite.realSource} {α β : Type}
    {leftTarget : Measure.Space α} {rightTarget : Measure.Space β} {leftRead : left.Carrier → α}
    {rightRead : right.Carrier → β}
    (leftMeasurable : Measure.MeasurableMap (QuasiBorel.Space.toMeasurable left) leftTarget
      leftRead)
    (rightMeasurable : Measure.MeasurableMap (QuasiBorel.Space.toMeasurable right) rightTarget
      rightRead)
    (first : QuasiBorel.SFinite.Law left) (second : QuasiBorel.SFinite.Law right)
    {firstMeasure : Measure.Measure leftTarget} {secondMeasure : Measure.Measure rightTarget}
    (secondFinite : Measure.Measure.SFinite secondMeasure)
    (firstEqual : first.val.map leftRead leftMeasurable = firstMeasure)
    (secondEqual : second.val.map rightRead rightMeasurable = secondMeasure) :
    (QuasiBorel.SFinite.product left right (first, second)).val.map
        (fun pair => (leftRead pair.1, rightRead pair.2))
        (pair_read_measurable leftMeasurable rightMeasurable) =
      Measure.Measure.prod firstMeasure secondMeasure secondFinite := by
  subst firstEqual secondEqual
  rw [QuasiBorel.SFinite.product_apply, QuasiBorel.SFinite.bind_val, Measure.Measure.map_bind,
    Measure.Measure.prod, Measure.Measure.semiproduct, Measure.Measure.bind_map]
  apply congrArg (Measure.Measure.bind first.val)
  apply Measure.Kernel.ext
  intro point
  rw [Measure.Kernel.map_apply, Measure.Kernel.precomp_apply, Measure.Kernel.attach_apply,
    Measure.Kernel.const_apply]
  change ((QuasiBorel.SFinite.strength left right (point, second)).val.map _ _) = _
  rw [QuasiBorel.SFinite.strength_val, Measure.Measure.map_comp, Measure.Measure.map_comp]
  rfl

/-- Probability's finite product of s-finite laws, read entrywise through a
measurable map, is the kernel semantics' finite product when every factor reads
as its kernel. -/
theorem sequence_read {parameter space : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {carrier β : Type} {source : Measure.Space carrier} {target : Measure.Space β}
    {grade : Syntax.Type.Grade} {read : space.Carrier → β}
    (readMeasurable : Measure.MeasurableMap (QuasiBorel.Space.toMeasurable space) target read)
    (point : parameter.Carrier) (input : carrier) :
    (count : Nat) →
      (family : Fin count → QuasiBorel.Hom parameter (QuasiBorel.SFinite.object space)) →
      (kernels : Fin count → Carrier.Kernel.GradedKernel source target grade) →
      (∀ index, (family index point).val.map read readMeasurable = (kernels index).kernel input) →
      (QuasiBorel.SFinite.sequence count family point).val.map
          (fun tuple index => read (tuple index)) (entries_measurable readMeasurable) =
        (Carrier.Kernel.GradedKernel.finProduct count kernels).kernel input
  | 0, family, kernels, _ => by
      change _ = Measure.Measure.dirac _ fun index : Fin 0 => index.elim0
      exact (Measure.Measure.map_dirac _ _ _).trans
        (congrArg (Measure.Measure.dirac _) (funext fun index => index.elim0))
  | count + 1, family, kernels, equal => by
      change (QuasiBorel.SFinite.map (QuasiBorel.SFinite.cons space count)
          (QuasiBorel.SFinite.product space (QuasiBorel.Space.pi fun _ : Fin count => space)
            (family 0 point, QuasiBorel.SFinite.sequence count (fun index => family index.succ)
              point))).val.map _ _ =
        (((kernels 0).pair (Carrier.Kernel.GradedKernel.finProduct count fun index =>
          kernels index.succ)).kernel input).map
          (fun (pair : β × (Fin count → β)) (index : Fin (count + 1)) =>
            Fin.cases (motive := fun _ => β) pair.1 pair.2 index)
          (Carrier.Kernel.GradedKernel.cons_measurable target count)
      rw [QuasiBorel.SFinite.map_val, Measure.Measure.map_comp,
        Carrier.Kernel.GradedKernel.pair_apply,
        ← product_read readMeasurable (entries_measurable readMeasurable) (family 0 point)
          (QuasiBorel.SFinite.sequence count (fun index => family index.succ) point)
          ((Carrier.Kernel.GradedKernel.finProduct count fun index =>
              kernels index.succ).sfinite.measure
            input)
          (equal 0)
          (sequence_read readMeasurable point input count (fun index => family index.succ)
            (fun index => kernels index.succ) fun index => equal index.succ),
        Measure.Measure.map_comp]
      apply Measure.Measure.map_congr_function
      funext pair index
      cases index using Fin.cases <;> rfl

/-- The shape product of s-finite laws, read entrywise through a measurable map,
is the kernel semantics' shape product when every factor reads as its kernel. -/
theorem product_entries_read {parameter space : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {carrier β : Type} {source : Measure.Space carrier} {target : Measure.Space β}
    {grade : Syntax.Type.Grade} {read : space.Carrier → β}
    (readMeasurable : Measure.MeasurableMap (QuasiBorel.Space.toMeasurable space) target read)
    (point : parameter.Carrier) (input : carrier) :
    (shape : Syntax.Type.Shape) →
      (family : Syntax.Type.Shape.Index shape →
        QuasiBorel.Hom parameter (Space.Monad.laws .sfin space)) →
      (kernels : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target grade) →
      (∀ index, (family index point).val.map read readMeasurable = (kernels index).kernel input) →
      (Space.Tensor.Laws.product .sfin shape family point).val.map
          (fun tuple index => read (tuple index)) (entries_measurable readMeasurable) =
        (Carrier.Kernel.GradedKernel.product shape kernels).kernel input
  | shape, family, kernels, equal => by
      rw [Space.Tensor.Laws.product_flat, Carrier.Kernel.GradedKernel.product_flat]
      change (QuasiBorel.SFinite.map (Space.Tensor.Laws.readPositions shape space)
          (QuasiBorel.SFinite.sequence (Syntax.Type.Shape.size shape)
            (fun place => family (Syntax.Type.Shape.unposition shape place)) point)).val.map _ _ = _
      rw [QuasiBorel.SFinite.map_val, Measure.Measure.map_comp,
        ← sequence_read readMeasurable point input (Syntax.Type.Shape.size shape) _ _
          fun place => equal (Syntax.Type.Shape.unposition shape place),
        Measure.Measure.map_comp]
      rfl

theorem map_congr_fun {α β : Type} {source : Measure.Space α} {target : Measure.Space β}
    (measure : Measure.Measure source) {first second : α → β}
    (firstMeasurable : Measure.MeasurableMap source target first)
    (secondMeasurable : Measure.MeasurableMap source target second) (same : first = second) :
    measure.map first firstMeasurable = measure.map second secondMeasurable := by
  subst same
  rfl

end RePPL.Ch.Meaning.FirstOrder.ProductRead
