module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Syntax.Notation

public import RePPL.Ch.Surface.Derived.Unroll
public import RePPL.Ch.Carrier.Space
public import RePPL.Ch.Meaning.Measurable.Substitution
public import Probability.Measure.Kernel.Site

@[expose] public section

/-! # Reading a lane and writing it

The carrier facts of the lane syntax in [Unroll](../../Surface/Derived/Unroll.lean). Reading a
lane is a pure, measurable substitution that evaluates the values at the lane
(`laneAt_pure`, `laneAt_measurable`, `laneAt_eval`), and writing a lane is a
pure, measurable value that replaces that one entry of the tensor
(`write_pure`, `write_eval`).
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Measurable.Unroll

open Probability.Measure

section Lanes

variable {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {argument ty head : Syntax.Type.Ty}
  {environment : Carrier.Space.FirstOrderContext context}

/-- Reading a lane is pure when the values and the lane are. -/
theorem laneAt_pure (environment : Carrier.Space.FirstOrderContext context)
    {values : context ⊢ argument^shape} (valuesPure : Syntax.Core.Pure values)
    {lane : Syntax.Core.Val (head :: context) (.index shape)} (lanePure : Syntax.Core.Pure lane) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (argument :: context) ty),
      Syntax.Core.Pure (Surface.Derived.Unroll.laneAt values lane boundVar)
  | _, .head => Bool.and_eq_true_iff.mpr ⟨(values.admitted_rename _).trans valuesPure, lanePure⟩
  | _, .tail boundVar => (environment.lookup boundVar).total

/-- Reading a lane is a measurable substitution when the values and the lane
are measurable. -/
theorem laneAt_measurable (argumentType : Syntax.FirstOrder argument)
    (headType : Syntax.FirstOrder head) {values : context ⊢ argument^shape}
    {valuesPure : Syntax.Core.Pure values}
    (valuesMeasurable : Space.ValueMeasurable environment (.tensor shape argumentType) values
      valuesPure)
    {lane : Syntax.Core.Val (head :: context) (.index shape)} {lanePure : Syntax.Core.Pure lane}
    (laneMeasurable : Space.ValueMeasurable
      (Carrier.Space.FirstOrderContext.cons headType environment) (.index shape) lane lanePure) :
    Substitution.MeasurableSubstitution
      (Carrier.Space.FirstOrderContext.cons argumentType environment)
      (Carrier.Space.FirstOrderContext.cons headType environment)
      (Surface.Derived.Unroll.laneAt values lane) where
  pure := laneAt_pure environment valuesPure lanePure
  measurable := fun boundVar => by
    cases boundVar with
    | head =>
        exact Space.ValueMeasurable.tensorIndex (elementType := argumentType)
          (Space.ValueMeasurable.rename valuesMeasurable
            (Carrier.Space.FirstOrderContext.cons headType environment)
            (Syntax.Binding.Renaming.weaken head))
          laneMeasurable
    | tail boundVar =>
        exact Space.ValueMeasurable.var (Carrier.Space.FirstOrderContext.cons headType environment)
          (.tail boundVar)

/-- Reading a lane evaluates the values at the lane, beneath the new head. -/
theorem laneAt_eval (values : context ⊢ argument^shape) (valuesPure : Syntax.Core.Pure values)
    (lane : Syntax.Core.Val (head :: context) (.index shape)) (lanePure : Syntax.Core.Pure lane)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (argument :: context) ty),
      Syntax.Core.Pure (Surface.Derived.Unroll.laneAt values lane boundVar))
    (headValue : head.denote Carrier.Base.base)
    (input : Syntax.Core.Env Carrier.Base.base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval Carrier.Base.base
        (Surface.Derived.Unroll.laneAt values lane) images (headValue, input) =
      (values.eval Carrier.Base.base valuesPure input
          (lane.eval Carrier.Base.base lanePure (headValue, input)),
        input) := by
  apply Syntax.Core.Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Syntax.Core.Var.get_tabulate]
  cases boundVar with
  | head =>
      change Syntax.Core.Phrase.eval Carrier.Base.base (Syntax.Core.Val.tensorIndex (values.rename (Syntax.Binding.Renaming.weaken head)) lane) _ _ = _
      simp only [phrase_eval]
      rw [Syntax.Core.Phrase.eval_rename]
      simp only [Syntax.Core.JDen.comap, Syntax.Binding.Renaming.eval_weaken]
      rfl
  | tail inner =>
      change Syntax.Core.Phrase.eval Carrier.Base.base (Syntax.Core.Val.var (.tail inner)) _ _ = _
      simp only [phrase_eval, Syntax.Core.Var.get]

/-- Writing a lane is pure at a first-order element type. -/
theorem write_pure (result : Syntax.FirstOrder ty) :
    Syntax.Core.Pure (Surface.Derived.TabulateM.write (ty := ty) (context := context) (shape := shape)) := by
  have total := result.total
  simp [Syntax.Core.Pure, Surface.Derived.TabulateM.write, Syntax.Core.Phrase.admitted,
    Syntax.Type.Ty.total, total]

/-- Writing a lane replaces that one entry of the tensor. -/
theorem write_eval (lane : Syntax.Type.Shape.Index shape)
    (pure : Syntax.Core.Pure
      (Surface.Derived.TabulateM.write (ty := ty) (context := context) (shape := shape)))
    (value : ty.denote Carrier.Base.base)
    (table : Syntax.Type.Shape.Index shape → ty.denote Carrier.Base.base)
    (input : Syntax.Core.Env Carrier.Base.base context) :
    (Surface.Derived.TabulateM.write (ty := ty) (context := context) (shape := shape)).eval
        Carrier.Base.base pure (value, lane, table, input) =
      Kernel.Site.replace table lane value := by
  funext index
  simp only [Surface.Derived.TabulateM.write, phrase_eval]
  split
  · next equal =>
      have same : index = lane := Syntax.Type.Shape.indexEqual_iff.mp equal
      subst same
      exact (Kernel.Site.replace_same table index value).symm
  · next differ =>
      have distinct : index ≠ lane := fun same =>
        Bool.false_ne_true (differ.symm.trans (Syntax.Type.Shape.indexEqual_iff.mpr same))
      exact (Kernel.Site.replace_of_ne table value distinct).symm

end Lanes

end RePPL.Ch.Meaning.Measurable.Unroll
