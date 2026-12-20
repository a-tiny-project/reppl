module

public import Probability.Measure.Kernel.PrefixScore
public import Probability.Measure.Kernel.Piecewise
public import Probability.Measure.Integral.Density.AlmostEverywhere
public import Probability.Measure.Integral.Density.Algebra

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Kernel

open Probability.Real

universe u v

variable {α γ : Type u} {β : Type v} {hidden : Space α} {visible : Space γ}

theorem residual_observable_score (residual : Kernel visible hidden)
    (view : α → γ) (viewMeasurable : MeasurableMap hidden visible view)
    (supported : ∀ input, (residual input).AE (fun output => view output = input))
    (weight : γ → ENNReal) (weightMeasurable : ENNRealMeasurable visible weight) :
    residual.comp (score (fun output => weight (view output))
        (weightMeasurable.comp viewMeasurable)) =
      (score weight weightMeasurable).comp residual := by
  apply Kernel.ext
  intro input
  rw [comp_apply, bind_score, score_comp_apply, ← Measure.withDensity_const]
  apply Measure.withDensity_congr_ae
  exact (supported input).mono fun output same => congrArg weight same

theorem prefixFold_observable_scores (ys : List β)
    (residual : List β → Kernel visible hidden)
    (model : List β → β → Kernel hidden hidden)
    (delivered : List β → β → Kernel visible visible)
    (view : α → γ) (viewMeasurable : MeasurableMap hidden visible view)
    (supported : ∀ visited input, (residual visited input).AE
      (fun output => view output = input))
    (increment : List β → β → γ → ENNReal)
    (incrementMeasurable : ∀ visited y, ENNRealMeasurable visible (increment visited y))
    (modelStart : Measure hidden) (deliveredStart : Measure visible)
    (initial : modelStart = deliveredStart.bind (residual []))
    (transition : ∀ visited y remaining, ys = visited ++ y :: remaining →
      (residual visited).comp (model visited y) =
        (delivered visited y).comp (residual (visited ++ [y]))) :
    modelStart.bind (prefixFold (fun visited y =>
        (model visited y).comp (score (fun output => increment visited y (view output))
          ((incrementMeasurable visited y).comp viewMeasurable))) [] ys) =
      (deliveredStart.bind (prefixFold (fun visited y =>
        (delivered visited y).comp (score (increment visited y)
          (incrementMeasurable visited y))) [] ys)).bind (residual ys) := by
  apply prefixFold_bind_of_residual ys initial
  intro visited y remaining path
  rw [← comp_assoc, transition visited y remaining path, comp_assoc,
    residual_observable_score _ view viewMeasurable (supported _) _
      (incrementMeasurable visited y), ← comp_assoc]

theorem residual_piecewise (residual : Kernel visible hidden)
    (view : α → γ) (viewMeasurable : MeasurableMap hidden visible view)
    (supported : ∀ input, (residual input).AE (fun output => view output = input))
    (region : Set γ) (regionMeasurable : visible.Measurable region)
    (left right : Kernel hidden hidden) (leftView rightView : Kernel visible visible)
    (leftCommutes : residual.comp left = leftView.comp residual)
    (rightCommutes : residual.comp right = rightView.comp residual) :
    residual.comp (piecewise (Set.preimage view region) (viewMeasurable regionMeasurable) left right) =
      (piecewise region regionMeasurable leftView rightView).comp residual := by
  classical
  apply Kernel.ext
  intro input
  rw [comp_apply, comp_apply]
  by_cases member : region input
  · rw [piecewise_apply_of_mem _ _ _ _ _ member]
    refine Eq.trans (Measure.bind_congr_ae (right := left) _ ((supported input).mono fun output same => ?_)) ?_
    · exact piecewise_apply_of_mem _ _ _ _ _ (show region (view output) from same ▸ member)
    · exact congrArg (fun kernel => kernel input) leftCommutes
  · rw [piecewise_apply_of_not_mem _ _ _ _ _ member]
    refine Eq.trans (Measure.bind_congr_ae (right := right) _ ((supported input).mono fun output same => ?_)) ?_
    · exact piecewise_apply_of_not_mem _ _ _ _ _ (show ¬region (view output) from same ▸ member)
    · exact congrArg (fun kernel => kernel input) rightCommutes

structure ObservablePrefix (hidden : Space α) (visible : Space γ) (item : Type v) where
  model : List item → item → Kernel hidden hidden
  delivered : List item → item → Kernel visible visible
  residual : List item → Kernel visible hidden
  view : α → γ
  viewMeasurable : MeasurableMap hidden visible view
  supported : ∀ visited input, (residual visited input).AE (fun output => view output = input)
  returns : ∀ visited input,
    (residual visited input).map view viewMeasurable = Measure.dirac visible input
  transition : ∀ visited y,
    (residual visited).comp (model visited y) =
      (delivered visited y).comp (residual (visited ++ [y]))

theorem ObservablePrefix.project
    (certificate : ObservablePrefix hidden visible β) (ys : List β)
    (modelStart : Measure hidden) (deliveredStart : Measure visible)
    (initial : modelStart = deliveredStart.bind (certificate.residual [])) :
    (modelStart.bind (prefixFold certificate.model [] ys)).map
      certificate.view certificate.viewMeasurable =
      deliveredStart.bind (prefixFold certificate.delivered [] ys) := by
  rw [prefixFold_bind_of_residual ys initial
    (fun visited y _ _ => certificate.transition visited y), Measure.map_bind]
  have returns : (certificate.residual ys).map certificate.view certificate.viewMeasurable =
      deterministic (fun value => value) (MeasurableMap.identity visible) := by
    apply Kernel.ext
    intro input
    exact certificate.returns ys input
  rw [returns, Measure.bind_deterministic, Measure.map_id]

theorem ObservablePrefix.visible_scores
    (certificate : ObservablePrefix hidden visible β) (ys : List β)
    (increment : List β → β → γ → ENNReal)
    (incrementMeasurable : ∀ visited y, ENNRealMeasurable visible (increment visited y))
    (modelStart : Measure hidden) (deliveredStart : Measure visible)
    (initial : modelStart = deliveredStart.bind (certificate.residual [])) :
    (modelStart.bind (prefixFold (fun visited y =>
        (certificate.model visited y).comp (score (fun output => increment visited y (certificate.view output))
          ((incrementMeasurable visited y).comp certificate.viewMeasurable))) [] ys)).map
      certificate.view certificate.viewMeasurable =
      deliveredStart.bind (prefixFold (fun visited y =>
        (certificate.delivered visited y).comp (score (increment visited y)
          (incrementMeasurable visited y))) [] ys) := by
  rw [prefixFold_observable_scores ys certificate.residual certificate.model certificate.delivered
    certificate.view certificate.viewMeasurable certificate.supported increment incrementMeasurable
    modelStart deliveredStart initial (fun visited y _ _ => certificate.transition visited y),
    Measure.map_bind]
  have returns : (certificate.residual ys).map certificate.view certificate.viewMeasurable =
      deterministic (fun value => value) (MeasurableMap.identity visible) := by
    apply Kernel.ext
    intro input
    exact certificate.returns ys input
  rw [returns, Measure.bind_deterministic, Measure.map_id]

theorem ObservablePrefix.visible_evidence
    (certificate : ObservablePrefix hidden visible β) (ys : List β)
    (increment : List β → β → γ → ENNReal)
    (incrementMeasurable : ∀ visited y, ENNRealMeasurable visible (increment visited y))
    (evidence : List β → γ → ENNReal)
    (evidenceMeasurable : ∀ visited, ENNRealMeasurable visible (evidence visited))
    (empty : evidence [] = fun _ => ENNReal.one)
    (frame : ∀ visited y remaining, ys = visited ++ y :: remaining →
      ∀ input, (certificate.delivered visited y input).AEEq (evidence visited)
        (fun _ => evidence visited input))
    (recurrence : ∀ visited y remaining, ys = visited ++ y :: remaining →
      ∀ input, (certificate.delivered visited y input).AEEq (evidence (visited ++ [y]))
        (fun output => ENNReal.mul (evidence visited output) (increment visited y output)))
    (modelStart : Measure hidden) (deliveredStart : Measure visible)
    (initial : modelStart = deliveredStart.bind (certificate.residual [])) :
    (modelStart.bind (prefixFold (fun visited y =>
        (certificate.model visited y).comp (score (fun output => increment visited y (certificate.view output))
          ((incrementMeasurable visited y).comp certificate.viewMeasurable))) [] ys)).map
      certificate.view certificate.viewMeasurable =
      (deliveredStart.bind (prefixFold certificate.delivered [] ys)).withDensity (evidence ys) := by
  rw [certificate.visible_scores ys increment incrementMeasurable modelStart deliveredStart initial,
    prefixFold_bind_score ys deliveredStart certificate.delivered evidence increment
      evidenceMeasurable incrementMeasurable empty frame recurrence, bind_score]

theorem bounded_observable_stop
    (residual : Kernel visible hidden)
    (view : α → γ) (viewMeasurable : MeasurableMap hidden visible view)
    (supported : ∀ input, (residual input).AE (fun output => view output = input))
    (returns : ∀ input, (residual input).map view viewMeasurable = Measure.dirac visible input)
    (model : Kernel hidden hidden) (delivered : Kernel visible visible)
    (commutes : residual.comp model = delivered.comp residual)
    (stop : Set γ) (stopMeasurable : visible.Measurable stop)
    (modelStart : Measure hidden) (deliveredStart : Measure visible)
    (initial : modelStart = deliveredStart.bind residual) (bound : Nat) :
    (modelStart.bind (prefixFold (fun (_ : List Unit) (_ : Unit) =>
      piecewise (Set.preimage view stop) (viewMeasurable stopMeasurable)
        (deterministic (fun value => value) (MeasurableMap.identity hidden)) model)
      [] (List.replicate bound ()))).map view viewMeasurable =
      deliveredStart.bind (prefixFold (fun (_ : List Unit) (_ : Unit) =>
        piecewise stop stopMeasurable
          (deterministic (fun value => value) (MeasurableMap.identity visible)) delivered)
        [] (List.replicate bound ())) := by
  have identityCommutes : residual.comp
      (deterministic (fun value => value) (MeasurableMap.identity hidden)) =
      (deterministic (fun value => value) (MeasurableMap.identity visible)).comp residual := by
    apply Kernel.ext
    intro input
    rw [comp_apply, Measure.bind_deterministic, Measure.map_id, deterministic_comp_apply]
  let certificate : ObservablePrefix hidden visible Unit := {
    model := fun _ _ => piecewise (Set.preimage view stop) (viewMeasurable stopMeasurable)
      (deterministic (fun value => value) (MeasurableMap.identity hidden)) model
    delivered := fun _ _ => piecewise stop stopMeasurable
      (deterministic (fun value => value) (MeasurableMap.identity visible)) delivered
    residual := fun _ => residual
    view := view
    viewMeasurable := viewMeasurable
    supported := fun _ => supported
    returns := fun _ => returns
    transition := fun _ _ => residual_piecewise residual view viewMeasurable supported
      stop stopMeasurable _ _ _ _ identityCommutes commutes }
  exact certificate.project (List.replicate bound ()) modelStart deliveredStart initial



end Probability.Measure.Kernel
