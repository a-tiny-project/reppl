module

public import RePPL.Inference.Marginal.Frame.Extend
public import RePPL.Ch.Meaning.Reading.LawOn
public import RePPL.Ch.Meaning.Retry.WithinKernel

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Extend.Reading

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding RePPL.Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure lawMeasure_injective)
open RePPL.Ch.Meaning.Reading.LawOn (readKernel readKernel_apply)
open RePPL.Ch.Meaning.Retry.Kernel (lawMeasure_bind_reading)
open RePPL.Ch.Meaning.Retry.WithinKernel (lawMeasure_unit)

variable {P C : Ty} (parent : Syntax.FirstOrder P) (child : Syntax.FirstOrder C)

noncomputable def parentFirst (kernel : Hom (space P) (SFinite.object (space C))) :
    Measure.Kernel parent.space (Syntax.FirstOrder.product child parent).space :=
  readKernel parent (Syntax.FirstOrder.product child parent)
    (SFinite.bindContext kernel (Hom.comp (SFinite.unit _) (Space.swap _ _)))

noncomputable def childFirst (cond : Hom (space C) (SFinite.object (space P))) :
    Measure.Kernel child.space (Syntax.FirstOrder.product child parent).space :=
  readKernel child (Syntax.FirstOrder.product child parent)
    (SFinite.bindContext cond (SFinite.unit _))

theorem beside_measurable (value : P.denote base) :
    Measure.MeasurableMap child.space (Syntax.FirstOrder.product child parent).space
      (fun drawn => (drawn, value)) :=
  Measure.Space.pair_measurable (Measure.MeasurableMap.identity _)
    (Measure.Kernel.vertical_map_measurable value)

theorem before_measurable (value : C.denote base) :
    Measure.MeasurableMap parent.space (Syntax.FirstOrder.product child parent).space
      (fun drawn => (value, drawn)) :=
  Measure.Space.pair_measurable (Measure.Kernel.vertical_map_measurable value)
    (Measure.MeasurableMap.identity _)

theorem parentFirst_apply (kernel : Hom (space P) (SFinite.object (space C)))
    (value : P.denote base) :
    parentFirst parent child kernel value =
      (lawMeasure .sfin child (kernel (Space.Comparison.ofAtomic parent value))).map
        (fun drawn => (drawn, value)) (beside_measurable parent child value) := by
  rw [parentFirst, readKernel_apply, SFinite.bindContext_apply]
  refine (lawMeasure_bind_reading child (Syntax.FirstOrder.product child parent) _ _
    (Measure.Kernel.deterministic _ (beside_measurable parent child value)) fun drawn => ?_).trans
    (Measure.Measure.bind_deterministic _ _ _)
  refine Eq.trans ?_ (lawMeasure_unit (Syntax.FirstOrder.product child parent)
    (Space.Comparison.ofAtomic child drawn, Space.Comparison.ofAtomic parent value)).symm
  show Measure.Measure.dirac _ (drawn, value) =
    Measure.Measure.dirac _
      (Space.Comparison.toAtomic child (Space.Comparison.ofAtomic child drawn),
        Space.Comparison.toAtomic parent (Space.Comparison.ofAtomic parent value))
  rw [Space.Comparison.toAtomic_ofAtomic, Space.Comparison.toAtomic_ofAtomic]

theorem childFirst_apply (cond : Hom (space C) (SFinite.object (space P)))
    (value : C.denote base) :
    childFirst parent child cond value =
      (lawMeasure .sfin parent (cond (Space.Comparison.ofAtomic child value))).map
        (fun drawn => (value, drawn)) (before_measurable parent child value) := by
  rw [childFirst, readKernel_apply, SFinite.bindContext_apply]
  refine (lawMeasure_bind_reading parent (Syntax.FirstOrder.product child parent) _ _
    (Measure.Kernel.deterministic _ (before_measurable parent child value)) fun drawn => ?_).trans
    (Measure.Measure.bind_deterministic _ _ _)
  refine Eq.trans ?_ (lawMeasure_unit (Syntax.FirstOrder.product child parent)
    (Space.Comparison.ofAtomic child value, Space.Comparison.ofAtomic parent drawn)).symm
  show Measure.Measure.dirac _ (value, drawn) =
    Measure.Measure.dirac _
      (Space.Comparison.toAtomic child (Space.Comparison.ofAtomic child value),
        Space.Comparison.toAtomic parent (Space.Comparison.ofAtomic parent drawn))
  rw [Space.Comparison.toAtomic_ofAtomic, Space.Comparison.toAtomic_ofAtomic]

theorem flips_of_reading {prior : SFinite.Law (space P)}
    {kernel : Hom (space P) (SFinite.object (space C))} {root : SFinite.Law (space C)}
    {cond : Hom (space C) (SFinite.object (space P))}
    (identity : (lawMeasure .sfin parent prior).bind (parentFirst parent child kernel) =
      (lawMeasure .sfin child root).bind (childFirst parent child cond)) :
    RePPL.Ch.Meaning.Square.Flips prior kernel root cond := by
  unfold RePPL.Ch.Meaning.Square.Flips
  apply lawMeasure_injective .sfin (Syntax.FirstOrder.product child parent)
  refine ((lawMeasure_bind_reading parent (Syntax.FirstOrder.product child parent) prior _
    (parentFirst parent child kernel) (readKernel_apply _ _ _)).trans identity).trans ?_
  exact (lawMeasure_bind_reading child (Syntax.FirstOrder.product child parent) root _
    (childFirst parent child cond) (readKernel_apply _ _ _)).symm

end RePPL.Inference.Marginal.Frame.Extend.Reading
