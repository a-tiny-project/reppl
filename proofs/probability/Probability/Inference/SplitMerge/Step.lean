module

public import Probability.Measure.Equivalence.Preserving
public import Probability.Inference.Sequential
public import Probability.Measure.Configuration.Shuffle
public import Probability.Measure.Configuration.Power
public import Probability.Inference.SplitMerge.Matter
public import Probability.Inference.SplitMerge.Kernel

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-!
# Step index and cardinality

A sequential step index counts steps, not elements. A birth step from one
iid draw stays with probability one half and otherwise inserts a fresh draw at
a uniform position. It is an exact SeqRN step with unit increment into the
even mixture of one and two draws (`birthStep_seq_rn`), so step one carries
cardinality one or two.

Step one has density one half on lengths one and two against the labelled
configuration reference (`stepOneDensity_represents`). A birth/death split/merge kernel
leaves it invariant, for any selection with a density.

A step cannot put mass where its proposal puts none. So steps that add at
most one element each keep the count within the initial bound plus the number
of steps (`bounded_births_bounded_count`). A target with unbounded
cardinality therefore needs a move that changes the count within a step.
-/

namespace Probability.Inference

open Probability.Real Probability.Measure

universe u

variable {α : Type u} {element : Space α}

public section

/-- Draw an element from the reference and insert it at a uniform position. -/
@[expose] noncomputable def birth (reference : Measure element)
    (finite : Measure.SFinite reference) :
    Kernel (Space.list element) (Space.list element) :=
  ((Kernel.attach (Kernel.const (Space.list element) reference)
      (Kernel.IsSFinite.const _ finite)).map (fun pair => (pair.2, pair.1))
      (Space.swap_measurable _ _)).comp (insertAtUniform element)

/-- The half weight of the birth step. -/
@[expose] noncomputable def half : ENNReal := ENNReal.finite (NNReal.half NNReal.one)

/-- Stay with probability one half, and otherwise give birth. -/
@[expose] noncomputable def birthStep (reference : Measure element)
    (finite : Measure.SFinite reference) :
    Kernel (Space.list element) (Space.list element) :=
  Kernel.add (Kernel.smul half (Kernel.deterministic (fun values => values)
      (MeasurableMap.identity _)))
    (Kernel.smul half (birth reference finite))

theorem lintegral_birth (reference : Measure element) (finite : Measure.SFinite reference)
    {function : List α → ENNReal}
    (functionMeasurable : ENNRealMeasurable (Space.list element) function)
    (values : List α) :
    lintegral (birth reference finite values) function =
      lintegral reference (fun value =>
        lintegral (Measure.uniformBelow (values.length + 1))
          (fun position => function (values.insertIdx position value))) := by
  have drawn : birth reference finite values =
      (reference.map (fun value => (value, values))
        (Space.pair_measurable (MeasurableMap.identity element)
          (MeasurableMap.constant element (Space.list element) values))).bind
        (insertAtUniform element) := by
    change ((reference.map (fun value => (values, value))
        (Kernel.pair_left_measurable (source := Space.list element) (target := element)
          values)).map (fun pair => (pair.2, pair.1)) (Space.swap_measurable _ _)).bind
        (insertAtUniform element) = _
    rw [Measure.map_comp _ _ _ (Kernel.pair_left_measurable (source := Space.list element)
      (target := element) values) (Space.swap_measurable _ _)]
  rw [drawn, Measure.lintegral_bind _ _ functionMeasurable,
    lintegral_map _ _ _ ((insertAtUniform element).lintegral_measurable functionMeasurable)]
  apply lintegral_congr
  intro value
  change lintegral ((Measure.uniformBelow (values.length + 1)).map
      (fun position => values.insertIdx position value)
      (MeasurableMap.from_discrete (Space.list element)
        (fun position => values.insertIdx position value))) function = _
  rw [lintegral_map _ _ _ functionMeasurable]

/-- A birth from an iid power gives the next iid power. -/
theorem birth_power (reference : Measure element) (finite : Measure.SFinite reference)
    (count : Nat) :
    (Measure.listPower reference finite count).bind (birth reference finite) =
      Measure.listPower reference finite (count + 1) := by
  apply Measure.ext_of_lintegral
  intro function functionMeasurable
  let inserted : (List α × Nat) × α → ENNReal := fun input =>
    function (input.1.1.insertIdx input.1.2 input.2)
  have insertedMeasurable : ENNRealMeasurable
      (Space.product (Space.product (Space.list element) (Space.discrete Nat)) element)
      inserted :=
    ENNRealMeasurable.comp functionMeasurable (Measure.insertIdx_measurable element)
  have innerMeasurable : ENNRealMeasurable
      (Space.product (Space.list element) (Space.discrete Nat))
      (fun pair => lintegral reference (fun value => inserted (pair, value))) :=
    Kernel.lintegral_measurable_joint (Kernel.const _ reference)
      (Kernel.IsSFinite.const _ finite) (function := fun pair value => inserted (pair, value))
      insertedMeasurable
  have swapped : ∀ values : List α,
      lintegral reference (fun value =>
        lintegral (Measure.uniformBelow (count + 1))
          (fun position => function (values.insertIdx position value))) =
      lintegral (Measure.uniformBelow (count + 1)) (fun position =>
        lintegral reference (fun value => function (values.insertIdx position value))) := by
    intro values
    have pairing : MeasurableMap (Space.product element (Space.discrete Nat))
        (Space.product (Space.product (Space.list element) (Space.discrete Nat)) element)
        (fun pair : α × Nat => ((values, pair.2), pair.1)) :=
      Space.pair_measurable
        (Space.pair_measurable (MeasurableMap.constant _ _ values)
          (Space.second_measurable _ _))
        (Space.first_measurable _ _)
    have jointMeasurable : ENNRealMeasurable
        (Space.product element (Space.discrete Nat))
        (fun pair : α × Nat => function (values.insertIdx pair.2 pair.1)) :=
      ENNRealMeasurable.comp (map := inserted) insertedMeasurable pairing
    rw [← lintegral_prod reference (Measure.uniformBelow (count + 1))
        (Measure.uniformBelowSFinite (count + 1)) jointMeasurable,
      lintegral_prod_symm reference (Measure.uniformBelow (count + 1)) finite
        (Measure.uniformBelowSFinite (count + 1)) jointMeasurable]
  have lengthNull := Measure.listPower_length_null reference finite count
  have almost : (Measure.listPower reference finite count).AEEq
      (fun values => lintegral (birth reference finite values) function)
      (fun values => lintegral (Measure.uniformBelow (count + 1)) (fun position =>
        lintegral reference (fun value => function (values.insertIdx position value)))) := by
    have sameLength : (Measure.listPower reference finite count).AE
        (fun values : List α => values.length = count) :=
      Measure.NullSet.mono lengthNull (fun {_} failure => failure)
    refine sameLength.mono ?_
    intro values length
    show lintegral (birth reference finite values) function =
      lintegral (Measure.uniformBelow (count + 1)) (fun position =>
        lintegral reference (fun value => function (values.insertIdx position value)))
    rw [lintegral_birth reference finite functionMeasurable values, length]
    exact swapped values
  rw [Measure.lintegral_bind _ _ functionMeasurable, lintegral_congr_ae almost,
    ← Measure.insertion_uniform_power reference finite count,
    lintegral_map _ _ _ functionMeasurable,
    lintegral_prod _ reference finite insertedMeasurable,
    lintegral_prod _ _ (Measure.uniformBelowSFinite (count + 1)) innerMeasurable]

/-- Step one from one iid draw: stay or give birth, with unit increment, is
an exact SeqRN step into the even mixture of one and two draws. -/
theorem birthStep_seq_rn (reference : Measure element) (finite : Measure.SFinite reference) :
    SeqRN (Measure.listPower reference finite 1)
      (Measure.add (Measure.smul half (Measure.listPower reference finite 1))
        (Measure.smul half (Measure.listPower reference finite 2)))
      (birthStep reference finite) (fun _ => NNReal.one) := by
  intro function functionMeasurable
  have unit : ∀ values : List α, (fun value => ENNReal.mul (ENNReal.finite NNReal.one)
      (function value)) = function := fun _ => funext fun value => ENNReal.one_mul _
  have step : ∀ values : List α,
      lintegral (birthStep reference finite values) function =
        ENNReal.add (ENNReal.mul half (function values))
          (ENNReal.mul half (lintegral (birth reference finite values) function)) := by
    intro values
    unfold birthStep
    rw [Kernel.add_apply, lintegral_add_measure, Kernel.smul_apply, Kernel.smul_apply,
      lintegral_smul_measure, lintegral_smul_measure,
      Kernel.deterministic_apply (fun values => values) (MeasurableMap.identity _),
      lintegral_dirac _ _ functionMeasurable]
  have dropUnit : (fun values => lintegral (birthStep reference finite values)
      (fun value => ENNReal.mul (ENNReal.finite NNReal.one) (function value))) =
      (fun values => lintegral (birthStep reference finite values) function) :=
    funext fun values => congrArg (lintegral (birthStep reference finite values)) (unit values)
  rw [dropUnit]
  have birthMeasurable : ENNRealMeasurable (Space.list element)
      (fun values => lintegral (birth reference finite values) function) :=
    (birth reference finite).lintegral_measurable functionMeasurable
  rw [lintegral_congr _ step,
    lintegral_add _ (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _) functionMeasurable)
      (ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _) birthMeasurable),
    lintegral_smul _ _ functionMeasurable, lintegral_smul _ _ birthMeasurable,
    ← Measure.lintegral_bind _ _ functionMeasurable, birth_power,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]

/-- A step whose proposal adds at most one element carries a length bound
forward by one. -/
theorem seq_rn_length_bound {source target : Measure (Space.list element)}
    {proposal : Kernel (Space.list element) (Space.list element)}
    (proposalFinite : Kernel.IsSFinite proposal)
    {increment : List α × List α → NNReal}
    (incrementMeasurable : MeasurableMap
      (Space.product (Space.list element) (Space.list element)) nonnegativeBorel increment)
    (rn : SeqRN source target proposal increment)
    (adds : ∀ values, proposal values (fun next => values.length + 1 < next.length) =
      ENNReal.zero)
    {bound : Nat} (bounded : source (fun values => bound < values.length) = ENNReal.zero) :
    target (fun values => bound + 1 < values.length) = ENNReal.zero := by
  have regionMeasurable : (Space.list element).Measurable
      (fun values : List α => bound + 1 < values.length) :=
    ListSpace.length_measurable element (set := fun length => bound + 1 < length) trivial
  apply seq_rn_absolutely_continuous proposalFinite incrementMeasurable rn regionMeasurable
  rw [Measure.bind_apply _ _ regionMeasurable]
  apply lintegral_eq_zero_of_ae_zero
  have short : source.AE (fun values : List α => ¬ bound < values.length) :=
    Measure.NullSet.mono bounded (fun {_} failure => Classical.byContradiction failure)
  refine short.mono ?_
  intro values short
  apply ENNReal.le_antisymm _ (ENNReal.zero_le _)
  rw [← adds values]
  apply Measure.mono
  intro next longer
  omega

/-- Steps that each add at most one element keep the count within the initial
bound plus the number of steps. -/
theorem bounded_births_bounded_count (laws : Nat → Measure (Space.list element))
    (proposals : Nat → Kernel (Space.list element) (Space.list element))
    (proposalsFinite : ∀ step, Kernel.IsSFinite (proposals step))
    (increments : Nat → List α × List α → NNReal)
    (incrementsMeasurable : ∀ step, MeasurableMap
      (Space.product (Space.list element) (Space.list element)) nonnegativeBorel (increments step))
    (rn : ∀ step, SeqRN (laws step) (laws (step + 1)) (proposals step) (increments step))
    (adds : ∀ step values,
      proposals step values (fun next => values.length + 1 < next.length) = ENNReal.zero)
    {initialBound : Nat}
    (bounded : laws 0 (fun values => initialBound < values.length) = ENNReal.zero)
    (step : Nat) :
    laws step (fun values => initialBound + step < values.length) = ENNReal.zero := by
  induction step with
  | zero => exact bounded
  | succ step induction =>
      exact seq_rn_length_bound (proposalsFinite step) (incrementsMeasurable step)
        (rn step) (adds step) induction

section StepOne

open Probability.Real.Construction
open Probability.Measure.Real (Carrier borel ofReal_measurable)

/-- One half on counts one and two, and zero elsewhere. -/
@[expose] noncomputable def stepOneWeight (count : Nat) : Carrier :=
  if count = 1 ∨ count = 2 then NNReal.toReal (NNReal.half NNReal.one) else Dedekind.zero

/-- The density of step one against the labelled configuration reference. -/
@[expose] noncomputable def stepOneDensity (values : List α) : Carrier :=
  stepOneWeight values.length

private theorem ofReal_half : ENNReal.ofReal (NNReal.toReal (NNReal.half NNReal.one)) = half := by
  unfold ENNReal.ofReal half
  rw [NNReal.ofReal_toReal]

theorem stepOneDensity_measurable :
    MeasurableMap (Space.list element) borel (stepOneDensity (α := α)) :=
  MeasurableMap.comp (fun _ => Space.discrete_measurable _) (ListSpace.length_measurable element)

theorem stepOneDensity_nonnegative (values : List α) :
    Dedekind.le Dedekind.zero (stepOneDensity values) := by
  unfold stepOneDensity stepOneWeight
  split
  · exact (NNReal.half NNReal.one).property
  · exact Dedekind.le_refl _

/-- The even mixture of one and two draws has density one half on lengths one
and two against the labelled configuration reference. -/
theorem stepOneDensity_represents (reference : Measure element)
    (finite : Measure.SFinite reference) :
    Measure.add (Measure.smul half (Measure.listPower reference finite 1))
        (Measure.smul half (Measure.listPower reference finite 2)) =
      (configurationReference reference finite labelled).withDensity
        (fun values => ENNReal.ofReal (stepOneDensity values)) := by
  have densityMeasurable : ENNRealMeasurable (Space.list element)
      (fun values : List α => ENNReal.ofReal (stepOneDensity values)) :=
    ENNRealMeasurable.comp (map := ENNReal.ofReal) ofReal_measurable stepOneDensity_measurable
  apply Measure.ext
  intro set setMeasurable
  have indicatorMeasurable : ENNRealMeasurable (Space.list element)
      (ennrealIndicator set fun _ => ENNReal.one) :=
    ENNRealMeasurable.indicator setMeasurable (ENNRealMeasurable.constant _ _)
  have power : ∀ count, lintegral (Measure.listPower reference finite count)
      (fun values => ENNReal.mul (ENNReal.ofReal (stepOneDensity values))
        (ennrealIndicator set (fun _ => ENNReal.one) values)) =
      ENNReal.mul (ENNReal.ofReal (stepOneWeight count))
        (Measure.listPower reference finite count set) := by
    intro count
    rw [apply_eq_lintegral_indicator (Measure.listPower reference finite count) setMeasurable,
      ← lintegral_smul _ _ indicatorMeasurable]
    apply lintegral_congr_ae
    exact Measure.NullSet.mono (Measure.listPower_length_null reference finite count)
      (fun {values} different sameLength => different (by
        show ENNReal.mul (ENNReal.ofReal (stepOneWeight values.length)) _ = _
        rw [sameLength]))
  have terms : (fun count => ENNReal.mul (ENNReal.finite (labelled count))
        (ENNReal.mul (ENNReal.ofReal (stepOneWeight count))
          (Measure.listPower reference finite count set))) =
      fun count => ENNReal.add
        (ENNReal.single 1 (ENNReal.mul half (Measure.listPower reference finite 1 set)) count)
        (ENNReal.single 2 (ENNReal.mul half (Measure.listPower reference finite 2 set)) count) := by
    funext count
    have unit : ENNReal.finite (labelled count) = ENNReal.one := rfl
    rw [unit, ENNReal.one_mul]
    unfold stepOneWeight ENNReal.single
    by_cases first : count = 1
    · subst first
      rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right (by decide), ofReal_half,
        ENNReal.add_zero]
    · by_cases second : count = 2
      · subst second
        rw [ite_eq_left (Or.inr rfl), ite_eq_right (by decide), ite_eq_left rfl, ofReal_half,
          ENNReal.zero_add]
      · rw [ite_eq_right (fun either => either.elim first second), ite_eq_right first, ite_eq_right second,
          ENNReal.ofReal_zero, ENNReal.zero_mul, ENNReal.add_zero]
  rw [Measure.add_apply_measurable _ _ setMeasurable,
    Measure.smul_apply_measurable _ _ setMeasurable,
    Measure.smul_apply_measurable _ _ setMeasurable,
    apply_eq_lintegral_indicator
      ((configurationReference reference finite labelled).withDensity
        (fun values => ENNReal.ofReal (stepOneDensity values))) setMeasurable,
    lintegral_withDensity _ densityMeasurable indicatorMeasurable]
  unfold configurationReference
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, power]
  rw [terms, ENNReal.tsum_add, ENNReal.tsum_single, ENNReal.tsum_single]

/-- A birth/death split/merge kernel leaves step one invariant, whatever the
selection, as long as it has a density. -/
example (reference : Measure element) (finite : Measure.SFinite reference)
    (births : SplitMergeSelection (Space.list element) _ _
      (Measure.prod positionCounting (Measure.listPower reference finite 1)
        (Measure.SFinite.listPower finite 1))
      (Measure.prod positionCounting (Measure.listPower reference finite 0)
        (Measure.SFinite.listPower finite 0))) :
    KernelInvariant
      (Measure.add (Measure.smul half (Measure.listPower reference finite 1))
        (Measure.smul half (Measure.listPower reference finite 2)))
      (splitMergeKernel births.kernel births.finite (patchBirth element) stepOneDensity
        births.density (fun _ => Dedekind.one) stepOneDensity_measurable births.measurable
        (MeasurableMap.constant _ borel Dedekind.one)) :=
  splitMergeKernel_invariant (selectionDensityMeasurable := births.measurable)
    (factorMeasurable := MeasurableMap.constant _ borel Dedekind.one)
    (positionCountingFinite.prod (Measure.SFinite.listPower finite 1))
    (positionCountingFinite.prod (Measure.SFinite.listPower finite 0))
    _ (stepOneDensity_represents reference finite) stepOneDensity_nonnegative births.markov
    births.represents births.nonnegative
    (patchBirth_reference_change reference finite) (fun _ _ => Dedekind.one_positive)

end StepOne

end
end Probability.Inference
