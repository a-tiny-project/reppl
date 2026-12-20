module

public import Probability.Inference.Necessity.Weighting
set_option autoImplicit false

/-! Necessity for folds of scored steps.

A step's mass may depend on the state and the fold's mass still has a closed
form. On two states, a step that keeps the state with weight two at `false`
and three at `true` gives mass `(2ⁿ + 3ⁿ)/2` after `n` steps from the fair
coin (`twoState_mass`). So an exact mass goal needs no state-independent step
mass.

The mass alone does not determine the next mass. The point masses at `false`
and `true` both have mass one, and the same step gives them masses two and
three (`equal_mass_next_differs`). So a mass recursion carries the law, not
the scalar.

Proofs are finite evaluations of Dirac sums. -/

namespace Probability.Inference.Necessity.Fold

open Probability.Real Probability.Measure
open Probability.Inference.Necessity.Weighting (bools halfMass)

public section

/-- Weight two. -/
@[expose] noncomputable def two : ENNReal := ENNReal.ofRat 2 (by decide +kernel)

/-- Weight three. -/
@[expose] noncomputable def three : ENNReal := ENNReal.ofRat 3 (by decide +kernel)

/-- The step's weight: two at `false`, three at `true`. -/
@[expose] noncomputable def scale : Bool → ENNReal
  | false => two
  | true => three

/-- Keep the state and multiply its mass by its weight. -/
@[expose] noncomputable def score : Kernel bools bools where
  toFun := fun value => Measure.smul (scale value) (Measure.dirac bools value)
  measurable := fun _ _ => True.intro

/-- Mass `first` at `false` and `second` at `true`. -/
@[expose] noncomputable def law (first second : ENNReal) : Measure bools :=
  Measure.add (Measure.smul first (Measure.dirac bools false))
    (Measure.smul second (Measure.dirac bools true))

/-- `factor` multiplied by itself `count` times. -/
@[expose] noncomputable def power (factor : ENNReal) : Nat → ENNReal
  | 0 => ENNReal.one
  | count + 1 => ENNReal.mul factor (power factor count)

theorem law_mass (first second : ENNReal) :
    law first second Set.univ = ENNReal.add first second := by
  rw [law, Measure.add_apply_measurable _ _ bools.univ, Measure.smul_apply_measurable _ _ bools.univ,
    Measure.smul_apply_measurable _ _ bools.univ, Measure.dirac_apply_univ,
    Measure.dirac_apply_univ, ENNReal.mul_one, ENNReal.mul_one]

/-- One step doubles the mass at `false` and triples the mass at `true`. -/
theorem law_bind_score (first second : ENNReal) :
    (law first second).bind score = law (ENNReal.mul first two) (ENNReal.mul second three) := by
  rw [law, Measure.add_bind, Measure.smul_bind, Measure.smul_bind, Measure.dirac_bind,
    Measure.dirac_bind]
  show Measure.add (Measure.smul first (Measure.smul two (Measure.dirac bools false)))
      (Measure.smul second (Measure.smul three (Measure.dirac bools true))) = _
  rw [Measure.smul_smul, Measure.smul_smul]
  rfl

/-- `count` steps multiply the mass at `false` by `2ⁿ` and at `true` by `3ⁿ`. -/
theorem law_fold (count : Nat) (first second : ENNReal) :
    (law first second).bind (Kernel.foldList (fun _ : Unit => score) (List.replicate count ())) =
      law (ENNReal.mul first (power two count)) (ENNReal.mul second (power three count)) := by
  induction count generalizing first second with
  | zero =>
      rw [List.replicate_zero, Kernel.bind_foldList_nil]
      show law first second = law (ENNReal.mul first ENNReal.one) (ENNReal.mul second ENNReal.one)
      rw [ENNReal.mul_one, ENNReal.mul_one]
  | succ count induction =>
      rw [List.replicate_succ, Kernel.foldList_cons, ← Measure.bind_assoc, law_bind_score,
        induction, ENNReal.mul_assoc, ENNReal.mul_assoc]
      rfl

/-- The step's mass depends on the state, and the fold's mass after `count`
steps from the fair coin is `(2ⁿ + 3ⁿ)/2`. -/
theorem twoState_mass (count : Nat) :
    score false Set.univ = two ∧ score true Set.univ = three ∧
      ((law halfMass halfMass).bind
          (Kernel.foldList (fun _ : Unit => score) (List.replicate count ()))) Set.univ =
        ENNReal.mul halfMass (ENNReal.add (power two count) (power three count)) := by
  refine ⟨?_, ?_, ?_⟩
  · show Measure.smul two (Measure.dirac bools false) Set.univ = two
    rw [Measure.smul_apply_measurable _ _ bools.univ, Measure.dirac_apply_univ, ENNReal.mul_one]
  · show Measure.smul three (Measure.dirac bools true) Set.univ = three
    rw [Measure.smul_apply_measurable _ _ bools.univ, Measure.dirac_apply_univ, ENNReal.mul_one]
  · rw [law_fold, law_mass, ENNReal.mul_add]

/-- Two is not three. -/
theorem two_ne_three : two ≠ three := by
  intro same
  have bound : ENNReal.le three two := by
    rw [same]
    exact ENNReal.le_refl _
  exact absurd ((ENNReal.ofRat_le_iff _ _ _ _).mp bound) (by decide +kernel)

/-- The point masses at `false` and `true` have the same mass, and one step
gives them different masses. -/
theorem equal_mass_next_differs :
    Measure.dirac bools false Set.univ = Measure.dirac bools true Set.univ ∧
      (Measure.dirac bools false).bind score Set.univ ≠
        (Measure.dirac bools true).bind score Set.univ := by
  refine ⟨by rw [Measure.dirac_apply_univ, Measure.dirac_apply_univ], ?_⟩
  rw [Measure.dirac_bind, Measure.dirac_bind]
  show Measure.smul two (Measure.dirac bools false) Set.univ ≠
    Measure.smul three (Measure.dirac bools true) Set.univ
  rw [Measure.smul_apply_measurable _ _ bools.univ, Measure.smul_apply_measurable _ _ bools.univ,
    Measure.dirac_apply_univ, Measure.dirac_apply_univ, ENNReal.mul_one, ENNReal.mul_one]
  exact two_ne_three

end

end Probability.Inference.Necessity.Fold
