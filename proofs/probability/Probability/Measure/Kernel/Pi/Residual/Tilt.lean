module

public import Probability.Measure.Kernel.Pi.Residual
import Probability.Measure.Kernel.Pi.Recursive.Transport
import Probability.Measure.Integral.Density.Change
import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
import Probability.Measure.Integral.Lebesgue.Algebra
import Probability.Measure.Integral.Lebesgue.Measure

set_option autoImplicit false

/-!
# Weighting a recursive table at one key

Two bodies that agree at every key but one give residuals that differ only
through that key's draw. With the key fixed they are one law
(`residual_pin_congr`), so the residual above the key is one kernel
(`upper_congr`) and the table below the key's rank has one law
(`lintegral_residual_lower_congr`).

Suppose that at the key, weighting the first body's law by a function of the
drawn value gives a mass times the second body's law, where the mass depends
on the lower table, and that this holds at almost every lower table of the
first residual. Then weighting the first residual by that function of the
key's entry is weighting the second residual by the mass at its lower table
(`lintegral_residual_tilt`). A conjugate update at one key of a hierarchy is
this statement: the score of an observation moves from the key's value to the
values the key's body reads.
-/

namespace Probability.Measure.Kernel.Residual

public section

open Probability.Real

universe u v w x y

variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x} {γ : Type y}
  {source : Space α} {other : Space γ} {keySpace : Space κ} {target : Space β}
  {body : Kernel (RecSource keySpace source target) target}
  {right : Kernel (RecSource keySpace other target) target}

variable (order : WellOrder ι) (rank : κ → ι)

/-- Residuals with one key fixed agree where their bodies agree at every other
key. -/
theorem residual_pin_congr (keyed : Keyed keySpace) (selection : Randomizer body)
    (rightSelection : Randomizer right) {input : α} {rightInput : γ} (key : κ) (value : β)
    (clamp : Masked κ β)
    (equal : ∀ entry, entry ≠ key → ∀ lower,
      body (entry, lower, input) = right (entry, lower, rightInput)) :
    residual order rank keyed selection (input, pin key value clamp) =
      residual order rank keyed rightSelection (rightInput, pin key value clamp) :=
  piRec_apply_congr order rank keyed.encode keyed.injective _ _ fun entry lower => by
    by_cases same : entry = key
    · subst same
      rw [clampedBody_fixed keyed selection entry lower input (pin_same entry value clamp),
        clampedBody_fixed keyed rightSelection entry lower rightInput (pin_same entry value clamp)]
    · exact clampedBody_congr_body keyed selection rightSelection entry lower _
        (equal entry same lower)

/-- The residual above a key is one kernel for bodies that agree at every other
key. -/
theorem upper_congr (keyed : Keyed keySpace) (selection : Randomizer body)
    (rightSelection : Randomizer right) {input : α} {rightInput : γ} (key : κ)
    (clamp : Masked κ β)
    (equal : ∀ entry, entry ≠ key → ∀ lower,
      body (entry, lower, input) = right (entry, lower, rightInput))
    (point : Masked κ β × β) :
    upper order rank keyed selection input key clamp point =
      upper order rank keyed rightSelection rightInput key clamp point :=
  residual_pin_congr order rank keyed selection rightSelection key point.2
    (overlay order rank (rank key) clamp point.1) equal

/-- The table below a key's rank has one law under bodies that agree at every
other key. -/
theorem lintegral_residual_lower_congr (keyed : Keyed keySpace) (selection : Randomizer body)
    (rightSelection : Randomizer right) {input : α} {rightInput : γ} (key : κ)
    (clamp : Masked κ β)
    (equal : ∀ entry, entry ≠ key → ∀ lower,
      body (entry, lower, input) = right (entry, lower, rightInput))
    {function : Masked κ β → ENNReal}
    (measurable : ENNRealMeasurable (maskedSpace κ target) function) :
    lintegral (residual order rank keyed selection (input, clamp))
        (fun table => function (lowerTable order rank (rank key) table)) =
      lintegral (residual order rank keyed rightSelection (rightInput, clamp))
        (fun table => function (lowerTable order rank (rank key) table)) := by
  obtain ⟨witness, _⟩ := exists_agrees order rank keyed selection input clamp
  have pinnedLeft := lintegral_residual_lower order rank keyed selection input (rank key)
    (first := clamp) (second := pin key (witness key) clamp)
    (fun entry below =>
      (pin_other (fun same => order.irrefl _ (same ▸ below)) (witness key) clamp).symm)
    measurable
  have pinnedRight := lintegral_residual_lower order rank keyed rightSelection rightInput (rank key)
    (first := pin key (witness key) clamp) (second := clamp)
    (fun entry below => pin_other (fun same => order.irrefl _ (same ▸ below)) (witness key) clamp)
    measurable
  rw [pinnedLeft,
    residual_pin_congr order rank keyed selection rightSelection key (witness key) clamp equal]
  exact pinnedRight

/-- TILT. Where weighting the first body's law at a free key is a mass of the
lower table times the second body's law there, at almost every lower table,
and the bodies agree at every other key, weighting the first residual by the
key's entry is weighting the second by that mass. -/
theorem lintegral_residual_tilt (keyed : Keyed keySpace) (selection : Randomizer body)
    (rightSelection : Randomizer right) {input : α} {rightInput : γ} (clamp : Masked κ β)
    (key : κ) (free : clamp key = Sum.inl ())
    (equal : ∀ entry, entry ≠ key → ∀ lower,
      body (entry, lower, input) = right (entry, lower, rightInput))
    {weight : β → ENNReal} (weightMeasurable : ENNRealMeasurable target weight)
    {mass : Masked κ β → ENNReal} (massMeasurable : ENNRealMeasurable (maskedSpace κ target) mass)
    {valid : Masked κ β → Prop}
    (support : (residual order rank keyed selection (input, clamp)).AE
      (fun table => valid (lowerTable order rank (rank key) table)))
    (tilts : ∀ lower, valid lower → (body (key, lower, input)).withDensity weight =
      Measure.smul (mass lower) (right (key, lower, rightInput)))
    {test : (κ → β) → ENNReal}
    (measurable : ENNRealMeasurable (Space.pi fun _ : κ => target) test) :
    lintegral (residual order rank keyed selection (input, clamp))
        (fun table => ENNReal.mul (weight (table key)) (test table)) =
      lintegral (residual order rank keyed rightSelection (rightInput, clamp))
        (fun table => ENNReal.mul (mass (lowerTable order rank (rank key) table)) (test table)) := by
  let above : Masked κ β × β → ENNReal := fun point =>
    lintegral (upper order rank keyed selection input key clamp point) test
  have aboveMeasurable : ENNRealMeasurable (Space.product (maskedSpace κ target) target) above :=
    Kernel.lintegral_measurable _ measurable
  have aboveSection : ∀ lower : Masked κ β,
      ENNRealMeasurable target (fun value => above (lower, value)) := fun lower =>
    aboveMeasurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ lower)
      (MeasurableMap.identity _))
  let drawn : Kernel (maskedSpace κ target) target :=
    pullback right (fun lower => (key, lower, rightInput))
      (Space.pair_measurable (MeasurableMap.constant _ keySpace key)
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ other rightInput)))
  have drawnProbability : ∀ lower, (drawn lower).IsProbability := fun lower =>
    rightSelection.isProbability (key, lower, rightInput)
  have drawnFinite : IsSFinite drawn :=
    IsFinite.toSFinite ⟨ENNReal.one, True.intro, fun lower => by
      rw [(drawnProbability lower).univ_eq_one]
      exact ENNReal.le_refl _⟩
  let reduced : Masked κ β → ENNReal := fun lower =>
    ENNReal.mul (mass lower)
      (lintegral (right (key, lower, rightInput)) (fun value => above (lower, value)))
  have reducedMeasurable : ENNRealMeasurable (maskedSpace κ target) reduced :=
    ENNRealMeasurable.mul massMeasurable
      (Kernel.lintegral_measurable_joint drawn drawnFinite
        (function := fun lower value => above (lower, value)) aboveMeasurable)
  have lowered : MeasurableMap (Space.pi fun _ : κ => target) (maskedSpace κ target)
      (lowerTable order rank (rank key)) := lowerTable_measurable order rank (rank key)
  have leftTest : ENNRealMeasurable (Space.product target (Space.pi fun _ : κ => target))
      (fun point : β × (κ → β) => ENNReal.mul (weight point.1) (test point.2)) :=
    ENNRealMeasurable.mul (weightMeasurable.comp (Space.first_measurable _ _))
      (measurable.comp (Space.second_measurable _ _))
  have rightTest : ENNRealMeasurable (Space.product target (Space.pi fun _ : κ => target))
      (fun point : β × (κ → β) =>
        ENNReal.mul (mass (lowerTable order rank (rank key) point.2)) (test point.2)) :=
    ENNRealMeasurable.mul
      (massMeasurable.comp (MeasurableMap.comp lowered (Space.second_measurable _ _)))
      (measurable.comp (Space.second_measurable _ _))
  have lowerSame : ∀ (table : κ → β) (value : β) (seen : κ → β),
      Agrees (pin key value (overlay order rank (rank key) clamp
        (lowerTable order rank (rank key) table))) seen →
      lowerTable order rank (rank key) seen = lowerTable order rank (rank key) table := by
    intro table value seen agrees
    funext entry
    by_cases below : order.lt (rank entry) (rank key)
    · have different : entry ≠ key := fun same => order.irrefl _ (same ▸ below)
      rw [lowerTable_below below, lowerTable_below below,
        agrees entry (table entry) ((pin_other different value _).trans
          ((ite_eq_left below).trans (lowerTable_below below table)))]
    · rw [lowerTable_above below, lowerTable_above below]
  have left : lintegral (residual order rank keyed selection (input, clamp))
      (fun table => ENNReal.mul (weight (table key)) (test table)) =
      lintegral (residual order rank keyed selection (input, clamp))
        (fun table => reduced (lowerTable order rank (rank key) table)) := by
    refine (lintegral_residual_split order rank keyed selection input clamp key free leftTest).trans ?_
    refine lintegral_congr_ae (Measure.AE.mono support fun table holds => ?_)
    have inner : ∀ value, lintegral (upper order rank keyed selection input key clamp
        (lowerTable order rank (rank key) table, value))
        (fun seen => ENNReal.mul (weight value) (test seen)) =
        ENNReal.mul (weight value) (above (lowerTable order rank (rank key) table, value)) :=
      fun value => lintegral_smul _ (weight value) measurable
    refine (lintegral_congr _ inner).trans ?_
    refine (Measure.lintegral_withDensity (body (key, lowerTable order rank (rank key) table, input))
      weightMeasurable (aboveSection (lowerTable order rank (rank key) table))).symm.trans ?_
    rw [tilts _ holds]
    exact lintegral_smul_measure _ _ _
  have rightSide : lintegral (residual order rank keyed rightSelection (rightInput, clamp))
      (fun table => ENNReal.mul (mass (lowerTable order rank (rank key) table)) (test table)) =
      lintegral (residual order rank keyed rightSelection (rightInput, clamp))
        (fun table => reduced (lowerTable order rank (rank key) table)) := by
    refine (lintegral_residual_split order rank keyed rightSelection rightInput clamp key free
      rightTest).trans ?_
    refine lintegral_congr _ fun table => ?_
    have inner : ∀ value, lintegral (upper order rank keyed rightSelection rightInput key clamp
        (lowerTable order rank (rank key) table, value))
        (fun seen => ENNReal.mul (mass (lowerTable order rank (rank key) seen)) (test seen)) =
        ENNReal.mul (mass (lowerTable order rank (rank key) table))
          (above (lowerTable order rank (rank key) table, value)) := by
      intro value
      rw [← upper_congr order rank keyed selection rightSelection key clamp equal]
      refine (lintegral_residual_congr order rank keyed selection input _
        (ENNRealMeasurable.mul (massMeasurable.comp lowered) measurable)
        (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _) measurable)
        fun seen agrees => by rw [lowerSame table value seen agrees]).trans ?_
      exact lintegral_smul _ _ measurable
    refine (lintegral_congr _ inner).trans ?_
    exact lintegral_smul _ _ (aboveSection _)
  rw [left, rightSide]
  exact lintegral_residual_lower_congr order rank keyed selection rightSelection key clamp equal
    reducedMeasurable

end

end Probability.Measure.Kernel.Residual
