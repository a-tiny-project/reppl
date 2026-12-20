module

public import Probability.Discrete.Finite.Normalization

@[expose] public section

namespace Probability.Discrete

universe u v w

namespace FiniteMeasure

variable {α : Type u} {β : Type v} {γ : Type w}

def Invariant (measure : FiniteMeasure α) (step : α → FinitePMF α) : Prop :=
  (measure.bind fun x => (step x).measure) ≈ₘ measure

theorem Invariant.thenSteps {measure : FiniteMeasure α} {first second : α → FinitePMF α}
    (left : measure.Invariant first) (right : measure.Invariant second) :
    measure.Invariant (fun x => (first x).bind second) := by
  intro f
  simp only [FinitePMF.bind, integral_bind]
  have atNext := left (fun x => (second x).measure.integral f)
  have atEnd := right f
  rw [integral_bind] at atNext atEnd
  exact atNext.trans atEnd

def sweep (steps : List (α → FinitePMF α)) (x : α) : FinitePMF α :=
  steps.foldl (fun p step => p.bind step) (FinitePMF.dirac x)

theorem Invariant.sweep {measure : FiniteMeasure α} (steps : List (α → FinitePMF α))
    (each : ∀ step ∈ steps, measure.Invariant step) :
    measure.Invariant (FiniteMeasure.sweep steps) := by
  suffices h : ∀ start : α → FinitePMF α, measure.Invariant start →
      measure.Invariant (fun x => steps.foldl (fun p step => p.bind step) (start x)) by
    refine h FinitePMF.dirac ?_
    exact bind_dirac_right measure
  induction steps with
  | nil => exact fun _ h => h
  | cons step rest ih =>
    intro start holds
    exact ih (fun s hs => each s (List.mem_cons_of_mem _ hs)) _
      (holds.thenSteps (each step (by simp)))

def refresh (read : α → β) (write : β → γ → α)
    (fiber : β → FiniteMeasure γ) (fallback : β → FinitePMF γ)
    (current : α) : FinitePMF α :=
  let b := read current
  (FinitePMF.normalizeD (fiber b) (fallback b)).map (write b)

theorem invariant_refresh (measure : FiniteMeasure α)
    (read : α → β) (write : β → γ → α) (recover : ∀ b c, read (write b c) = b)
    (base : FiniteMeasure β) (fiber : β → FiniteMeasure γ) (fallback : β → FinitePMF γ)
    (factor : measure ≈ₘ base.bind (fun b => (fiber b).map (write b))) :
    measure.Invariant (refresh read write fiber fallback) := by
  intro f
  rw [integral_bind, factor, factor f]
  simp only [integral_bind, integral_map, refresh, FinitePMF.map, recover]
  apply integral_congr
  intro b
  generalize h : (FinitePMF.normalizeD (fiber b) (fallback b)).measure.integral (fun c => f (write b c)) = z
  have constant := integral_mul_left (fiber b) z (fun _ => 1)
  simp only [NNRat.mul_one, integral_one] at constant
  rw [constant, NNRat.mul_comm, ← h, FinitePMF.weighted_normalizeD]

end FiniteMeasure

end Probability.Discrete
