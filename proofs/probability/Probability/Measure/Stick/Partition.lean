module

public import Probability.Measure.Stick.Sticks
public import Probability.Measure.Stick.History

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Stick

open Probability.Real Probability.Measure Probability.Measure.Pi
open Probability.Measure.Exchangeable.PitmanYor

variable {α : Type} {space : Space α}

noncomputable def canonicalMass (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) (count : Nat) (seating : List Nat) : ENNReal :=
  lintegral table fun point => overHistories count fun history =>
    if canon history = seating then drawMass (weight breaks point) history else ENNReal.zero

theorem canonicalMass_eq_blockMass (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) {seating : List Nat} (valid : Valid seating) :
    canonicalMass breaks table seating.length seating = blockMass breaks table 0 (blockSizes seating) := by
  unfold canonicalMass blockMass
  rw [startAt_zero]
  apply congrArg
  funext point
  exact canon_mass (weight breaks point) valid

theorem canonicalMass_unique {table : Measure (Space.pi fun _ : Nat => space)}
    {laws : Nat → Measure space} (product : IsProduct table laws) (breaks : Break space)
    (exhausts : Exhausts (stickMoment breaks laws)) {candidate : Nat → List Nat → ENNReal}
    (solves : Solves (stickMoment breaks laws) candidate)
    (empty : ∀ start, candidate start [] = ENNReal.one)
    (bounded : ∀ start sizes, (∀ size ∈ sizes, 0 < size) →
      ENNReal.le (candidate start sizes) ENNReal.one)
    {seating : List Nat} (valid : Valid seating) :
    canonicalMass breaks table seating.length seating = candidate 0 (blockSizes seating) := by
  rw [canonicalMass_eq_blockMass breaks table valid]
  exact blockMass_unique product breaks exhausts solves empty bounded _ (blockSizes_positive valid) 0

theorem canonicalMass_invalid (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) (count : Nat)
    {seating : List Nat} (invalid : ¬Valid seating) :
    canonicalMass breaks table count seating = ENNReal.zero := by
  have zero : ∀ point : Nat → α, (overHistories count fun history =>
      if canon history = seating then drawMass (weight breaks point) history else ENNReal.zero) =
      ENNReal.zero := by
    intro point
    rw [overHistories_congr (right := fun _ => ENNReal.zero) (fun history _ => by
      have different : canon history ≠ seating := fun same => invalid (same ▸ (canon_valid history).1)
      rw [ite_eq_right different])]
    exact overHistories_zero count
  unfold canonicalMass
  simp only [zero]
  exact lintegral_zero table

theorem canonicalMass_length (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) {count : Nat}
    {seating : List Nat} (different : seating.length ≠ count) :
    canonicalMass breaks table count seating = ENNReal.zero := by
  have zero : ∀ point : Nat → α, (overHistories count fun history =>
      if canon history = seating then drawMass (weight breaks point) history else ENNReal.zero) =
      ENNReal.zero := by
    intro point
    rw [overHistories_congr (right := fun _ => ENNReal.zero) (fun history length => by
      have unequal : canon history ≠ seating := by
        intro same
        have := congrArg List.length same
        rw [canon_length, length] at this
        exact different this.symm
      rw [ite_eq_right unequal])]
    exact overHistories_zero count
  unfold canonicalMass
  simp only [zero]
  exact lintegral_zero table

theorem canonical_weighted (breaks : Break space)
    (table : Measure (Space.pi fun _ : Nat => space)) {seating : List Nat} (valid : Valid seating)
    (term : (Nat → α) → List Nat → ENNReal) :
    (lintegral table fun point => overHistories seating.length fun history =>
      if canon history = seating then
        ENNReal.mul (drawMass (weight breaks point) history) (term point (firstUse history))
      else ENNReal.zero) =
    (lintegral table fun point => atomSum (tables seating) (fun _ => true) fun atoms =>
      ENNReal.mul (drawMass (weight breaks point) (seating.map (seat atoms))) (term point atoms)) := by
  apply congrArg
  funext point
  exact overHistories_canon (weight breaks point) valid (term point)

end Probability.Measure.Stick
