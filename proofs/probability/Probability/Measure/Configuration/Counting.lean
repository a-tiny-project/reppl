module

public import Probability.Measure.Configuration.Integral
public import Probability.Measure.Kernel.Measurable

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Unordered

open Probability.Real
open scoped Probability.Real.AC

universe u

variable {α : Type u} {element : Space α}

local instance (s : Space α) : Std.Associative (Measure.add (space := s)) :=
  ⟨Measure.add_assoc⟩

local instance (s : Space α) : Std.Commutative (Measure.add (space := s)) :=
  ⟨Measure.add_comm⟩

noncomputable def counting (element : Space α) : Kernel (Space.unordered element) element where
  toFun items := foldMap items (Measure.dirac element) Measure.add (Measure.zero element)
  measurable := by
    intro set measured
    have term : ENNRealMeasurable element (fun x => Measure.dirac element x set) :=
      (Kernel.deterministic id (MeasurableMap.identity element)).measurable measured
    have equal (items : Unordered α) :
        foldMap items (Measure.dirac element) Measure.add (Measure.zero element) set =
          foldMap items (fun x => Measure.dirac element x set) ENNReal.add ENNReal.zero := by
      have via := foldMap_hom Measure.add ENNReal.add items (Measure.dirac element)
        (Measure.zero element) (fun μ => μ set) (fun x y => Measure.add_apply_measurable x y measured)
      simpa only [Measure.zero_apply] using via
    simp only [equal]
    exact ENNRealMeasurable.of_unorder
      (read := fun items => foldMap items (fun x => Measure.dirac element x set)
        ENNReal.add ENNReal.zero) term.foldr_add

theorem counting_unorder (element : Space α) (xs : List α) :
    counting element (unorder xs) = Measure.listSum (xs.map (Measure.dirac element)) := by
  change xs.foldr (fun x rest => Measure.add (Measure.dirac element x) rest)
    (Measure.zero element) = _
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, ih, List.map_cons, Measure.listSum]

theorem counting_add (element : Space α) (left right : Unordered α) :
    counting element (add left right) =
      Measure.add (counting element left) (counting element right) :=
  foldMap_add Measure.add left right (Measure.dirac element) (Measure.zero element) Measure.zero_add

theorem counting_finite (element : Space α) (items : Unordered α) :
    Measure.IsFinite (counting element items) := by
  refine Quotient.inductionOn items ?_
  intro xs
  change Measure.IsFinite (counting element (unorder xs))
  rw [counting_unorder]
  induction xs with
  | nil => exact Measure.IsFinite.zero _
  | cons x xs ih => exact Measure.IsFinite.add (Measure.IsFinite.dirac _ x) ih

theorem lintegral_counting (items : Unordered α) {signal : α → ENNReal}
    (ms : ENNRealMeasurable element signal) :
    lintegral (counting element items) signal =
      foldMap items signal ENNReal.add ENNReal.zero := by
  have via := foldMap_hom Measure.add ENNReal.add items (Measure.dirac element)
    (Measure.zero element) (fun μ => lintegral μ signal) (lintegral_add_measure signal)
  simpa only [counting, lintegral_zero_measure, lintegral_dirac _ _ ms] using via

noncomputable def intensity (law : Measure (Space.unordered element)) : Measure element :=
  law.bind (counting element)

theorem intensity_apply (law : Measure (Space.unordered element)) {set : Set α}
    (measured : element.Measurable set) :
    intensity law set = lintegral law (fun items => counting element items set) :=
  Measure.bind_apply law _ measured

theorem campbell (law : Measure (Space.unordered element)) {signal : α → ENNReal}
    (ms : ENNRealMeasurable element signal) :
    lintegral law (fun items => foldMap items signal ENNReal.add ENNReal.zero) =
      lintegral (intensity law) signal := by
  rw [intensity, Measure.lintegral_bind _ _ ms]
  exact lintegral_congr law fun items => (lintegral_counting items ms).symm

end Probability.Measure.Unordered
