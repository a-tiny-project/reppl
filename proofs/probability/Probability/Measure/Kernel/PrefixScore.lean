module

public import Probability.Measure.Kernel.PrefixFold
public import Probability.Measure.Kernel.Score
import Probability.Measure.Integral.Density.Algebra
import Probability.Measure.Integral.Density.AlmostEverywhere

set_option autoImplicit false

namespace Probability.Measure.Kernel

public section

open Probability.Real

universe u v

variable {α : Type u} {β : Type v} {space : Space α}

theorem score_comp_of_frame (row : Kernel space space)
    {evidence increment next : α → ENNReal}
    (evidenceMeasurable : ENNRealMeasurable space evidence)
    (incrementMeasurable : ENNRealMeasurable space increment)
    (nextMeasurable : ENNRealMeasurable space next)
    (frame : ∀ input, (row input).AEEq evidence (fun _ => evidence input))
    (recurrence : ∀ input, (row input).AEEq next
      (fun output => ENNReal.mul (evidence output) (increment output))) :
    (score evidence evidenceMeasurable).comp
        (row.comp (score increment incrementMeasurable)) =
      row.comp (score next nextMeasurable) := by
  apply Kernel.ext
  intro input
  rw [score_comp_apply, comp_apply, comp_apply, bind_score, bind_score,
    Measure.smul_withDensity _ _ incrementMeasurable]
  apply Measure.withDensity_congr_ae
  exact ((frame input).and (recurrence input)).mono fun output holds => by
    dsimp only at holds ⊢
    rw [holds.2, holds.1]

theorem prefixFold_bind_score (ys : List β) (start : Measure space)
    (row : List β → β → Kernel space space)
    (evidence : List β → α → ENNReal)
    (increment : List β → β → α → ENNReal)
    (evidenceMeasurable : ∀ visited, ENNRealMeasurable space (evidence visited))
    (incrementMeasurable : ∀ visited y, ENNRealMeasurable space (increment visited y))
    (empty : evidence [] = fun _ => ENNReal.one)
    (frame : ∀ visited y remaining, ys = visited ++ y :: remaining →
      ∀ input, (row visited y input).AEEq (evidence visited)
        (fun _ => evidence visited input))
    (recurrence : ∀ visited y remaining, ys = visited ++ y :: remaining →
      ∀ input, (row visited y input).AEEq (evidence (visited ++ [y]))
        (fun output => ENNReal.mul (evidence visited output) (increment visited y output))) :
    start.bind (prefixFold (fun visited y =>
        (row visited y).comp (score (increment visited y) (incrementMeasurable visited y))) [] ys) =
      (start.bind (prefixFold row [] ys)).bind (score (evidence ys) (evidenceMeasurable ys)) := by
  apply prefixFold_bind_of_residual
    (residual := fun visited => score (evidence visited) (evidenceMeasurable visited))
  · rw [bind_score, empty, Measure.withDensity_one]
  · intro visited y remaining path
    exact score_comp_of_frame (row visited y) (evidenceMeasurable visited)
      (incrementMeasurable visited y) (evidenceMeasurable (visited ++ [y]))
      (frame visited y remaining path) (recurrence visited y remaining path)

end

end Probability.Measure.Kernel
