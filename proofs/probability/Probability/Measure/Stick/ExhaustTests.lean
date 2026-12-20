module
import Probability.Real.Grind

public import Probability.Measure.Stick.Exhaust

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick.ExhaustTests

open Probability.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

local notation "C" => selection.Carrier

noncomputable def dyadic : Nat → C
  | 0 => 1
  | count + 1 => dyadic count / 2

theorem dyadic_positive (count : Nat) : 0 < dyadic count := by
  induction count with
  | zero => simp only [dyadic]; grind
  | succ count induction =>
      have positive : Construction.Dedekind.lt Construction.Dedekind.zero
          (Construction.Dedekind.div (dyadic count) (2 : C)) :=
        div_positive (by real_grind) (by real_grind)
      simpa only [dyadic, Probability.Real.Grind.lt_eq, Probability.Real.Grind.zero_eq,
        Probability.Real.Grind.div_eq] using positive

theorem dyadic_le_one (count : Nat) : dyadic count ≤ 1 := by
  induction count with
  | zero => simp only [dyadic]; grind
  | succ count induction =>
      have positive := dyadic_positive count
      simp only [dyadic]
      grind

noncomputable def summableStops (key : Nat) : C := dyadic (key + 2)

theorem summableStops_positive (key : Nat) : 0 < summableStops key :=
  dyadic_positive _

theorem summableStops_total (count : Nat) :
    Exhaustion.total summableStops count = 1 / 2 - dyadic (count + 1) := by
  induction count with
  | zero => simp only [Exhaustion.total, dyadic]; grind
  | succ count induction =>
      rw [Exhaustion.total, induction]
      simp only [summableStops, dyadic]
      grind

theorem summableStops_passing (count : Nat) :
    1 / 2 ≤ Exhaustion.passing summableStops count := by
  have lower := Exhaustion.passing_lower
    (fun key => show 0 ≤ summableStops key by have := summableStops_positive key; grind)
    (fun key => dyadic_le_one (key + 2)) count
  rw [summableStops_total] at lower
  have positive := dyadic_positive (count + 1)
  grind

theorem summable_positive_nonexhaustion :
    ¬ ∀ error : C, 0 < error → ∃ count, Exhaustion.passing summableStops count ≤ error := by
  intro vanishing
  obtain ⟨count, small⟩ := vanishing (1 / 4) (by grind)
  have lower := summableStops_passing count
  grind

example {terms : Nat → C} (nonnegative : ∀ key, 0 ≤ terms key)
    (unbounded : ∀ bound : C, ∃ count, bound ≤ Exhaustion.total terms count)
    (start : Nat) (bound : C) :
    ∃ count, bound ≤ Exhaustion.total (fun key => terms (start + key)) count :=
  Exhaustion.unbounded_tail nonnegative unbounded start bound

example (bound : C) : ∃ count, bound ≤ Exhaustion.total Exhaustion.reciprocal count :=
  Exhaustion.harmonic_unbounded bound

end Probability.Measure.Stick.ExhaustTests
