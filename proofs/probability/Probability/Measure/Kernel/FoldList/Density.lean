module

public import Probability.Measure.Kernel.FoldList
public import Probability.Measure.Integral.Density.Change
public import Probability.Measure.Integral.Density.Algebra
public import Probability.Measure.Integral.Lebesgue.Extensionality

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure

open Probability.Real

universe u v

variable {α : Type u} {β : Type v} {space : Space α}

theorem Measure.dirac_withDensity (point : α) {density : α → ENNReal}
    (densityM : ENNRealMeasurable space density) :
    (Measure.dirac space point).withDensity density =
      Measure.smul (density point) (Measure.dirac space point) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionM => ?_
  rw [lintegral_withDensity _ densityM functionM, lintegral_dirac _ _ (densityM.mul functionM),
    lintegral_smul_measure, lintegral_dirac _ _ functionM]

theorem Measure.bind_withDensity_chain (law : Measure space)
    (proposal weighted : Kernel space space) {before after : α → ENNReal}
    (beforeMeasurable : ENNRealMeasurable space before)
    (afterMeasurable : ENNRealMeasurable space after)
    (step : ∀ state, Measure.smul (before state) (weighted state) =
      (proposal state).withDensity after) :
    (law.withDensity before).bind weighted = (law.bind proposal).withDensity after := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionMeasurable => ?_
  rw [Measure.lintegral_bind _ _ functionMeasurable,
    lintegral_withDensity _ beforeMeasurable (weighted.lintegral_measurable functionMeasurable),
    lintegral_withDensity _ afterMeasurable functionMeasurable,
    Measure.lintegral_bind _ _ (afterMeasurable.mul functionMeasurable)]
  apply lintegral_congr
  intro state
  have law := congrArg (fun measure => lintegral measure function) (step state)
  rw [lintegral_smul_measure, lintegral_withDensity _ afterMeasurable functionMeasurable] at law
  exact law

theorem Measure.weighted_bind_write_chain {labels : Space β} (proposal : Measure labels)
    (weighted : Kernel labels space) (write : β → α) (writeM : MeasurableMap labels space write)
    (weight : β → ENNReal) (before : ENNReal) {after : α → ENNReal}
    (afterM : ENNRealMeasurable space after)
    (point : ∀ label, weighted label = Measure.smul (weight label) (Measure.dirac space (write label)))
    (chain : ∀ label, ENNReal.mul before (weight label) = after (write label)) :
    Measure.smul before (proposal.bind weighted) = (proposal.map write writeM).withDensity after := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionM => ?_
  rw [lintegral_smul_measure, Measure.lintegral_bind _ _ functionM,
    lintegral_withDensity _ afterM functionM,
    lintegral_map _ write writeM (afterM.mul functionM),
    ← lintegral_smul _ before (weighted.lintegral_measurable functionM)]
  apply lintegral_congr
  intro label
  rw [point, lintegral_smul_measure, lintegral_dirac _ _ functionM,
    ← ENNReal.mul_assoc, chain]

namespace Kernel

theorem foldList_withDensity_prefix (proposal weighted : β → Kernel space space)
    (density : List β → α → ENNReal)
    (measurable : ∀ visited, ENNRealMeasurable space (density visited))
    (initial weightedInitial : Measure space)
    (start : weightedInitial = initial.withDensity (density []))
    (rows : List β)
    (step : ∀ visited row remaining, rows = visited ++ row :: remaining → ∀ state,
      Measure.smul (density visited state) (weighted row state) =
        (proposal row state).withDensity (density (visited ++ [row]))) :
    weightedInitial.bind (foldList weighted rows) =
      (initial.bind (foldList proposal rows)).withDensity (density rows) := by
  have along := foldList_relate
    (relate := fun visited law draws => ∀ remaining, rows = visited ++ remaining →
      draws = law.withDensity (density visited))
    (model := proposal) (delivered := weighted)
    (modelStart := initial) (deliveredStart := weightedInitial)
    (fun _ _ => start)
    (fun visited row law draws related remaining earlier => by
      have previous : rows = visited ++ row :: remaining := by
        simpa only [List.append_assoc, List.singleton_append] using earlier
      rw [related (row :: remaining) previous]
      exact Measure.bind_withDensity_chain law (proposal row) (weighted row)
        (measurable visited) (measurable (visited ++ [row])) (step visited row remaining previous))
    rows
  exact along [] (List.append_nil rows).symm

end Kernel

end Probability.Measure
