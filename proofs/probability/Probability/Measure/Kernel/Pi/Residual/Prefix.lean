module

public import Probability.Measure.Kernel.Pi.Residual
public import Probability.Measure.Kernel.FoldList
import Probability.Measure.Equivalence.Preserving
import Probability.Measure.Integral.Lebesgue.Algebra
import Probability.Measure.Integral.Lebesgue.Transport
import Probability.Measure.Integral.Density.Change

set_option autoImplicit false

namespace Probability.Measure.Kernel.Residual

public section

open Probability.Real

universe u v w x

variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x}
  {source : Space α} {keySpace : Space κ} {target : Space β}
  {body : Kernel (RecSource keySpace source target) target}

attribute [local instance] Classical.propDecidable

theorem lowerClamp_measurable (order : WellOrder ι) (rank : κ → ι) (bound : ι) :
    MeasurableMap (maskedSpace κ target) (maskedSpace κ target)
      (lowerClamp order rank bound) := by
  refine Space.pi_measurable fun key => ?_
  by_cases below : order.lt (rank key) bound
  · have equal : (fun clamp : Masked κ β => lowerClamp order rank bound clamp key) =
        fun clamp => clamp key := funext fun _ => ite_eq_left below
    rw [equal]
    exact Space.coordinate_measurable (fun _ : κ => Space.sum (Space.discrete Unit) target) key
  · have equal : (fun clamp : Masked κ β => lowerClamp order rank bound clamp key) =
        fun _ => Sum.inl () := funext fun _ => ite_eq_right below
    rw [equal]
    exact MeasurableMap.constant _ _ _

@[expose] noncomputable def pinState (key : κ) (point : (α × Masked κ β) × β) :
    α × Masked κ β :=
  (point.1.1, pin key point.2 point.1.2)

theorem pinState_measurable (key : κ) :
    MeasurableMap (Space.product (ClampSource source κ target) target)
      (ClampSource source κ target) (pinState key) := by
  apply Space.pair_measurable
  · exact MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _)
  · refine Space.pi_measurable fun other => ?_
    by_cases same : other = key
    · have equal : (fun point : (α × Masked κ β) × β => pin key point.2 point.1.2 other) =
          fun point => Sum.inr point.2 := funext fun _ => ite_eq_left same
      rw [equal]
      exact MeasurableMap.comp (MeasurableMap.inr _ _) (Space.second_measurable _ _)
    · have equal : (fun point : (α × Masked κ β) × β => pin key point.2 point.1.2 other) =
          fun point => point.1.2 other := funext fun _ => ite_eq_right same
      rw [equal]
      exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : κ => Space.sum (Space.discrete Unit) target) other)
        (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))

@[expose] noncomputable def prefixBody (order : WellOrder ι) (rank : κ → ι) (key : κ) :
    Kernel (ClampSource source κ target) target :=
  pullback body (fun point => (key, lowerClamp order rank (rank key) point.2, point.1))
    (Space.pair_measurable (MeasurableMap.constant _ _ key)
      (Space.pair_measurable
        (MeasurableMap.comp (lowerClamp_measurable order rank (rank key)) (Space.second_measurable _ _))
        (Space.first_measurable _ _)))

noncomputable def prefixBody_finite (order : WellOrder ι) (rank : κ → ι) (selection : Randomizer body)
    (key : κ) : IsSFinite (prefixBody (body := body) order rank key) :=
  IsFinite.toSFinite ⟨ENNReal.one, True.intro, fun point => by
    change ENNReal.le (body (key, lowerClamp order rank (rank key) point.2, point.1) Set.univ) _
    rw [(selection.isProbability _).univ_eq_one]
    exact ENNReal.le_refl _⟩

@[expose] noncomputable def drawPin (order : WellOrder ι) (rank : κ → ι)
    (selection : Randomizer body) (key : κ) :
    Kernel (ClampSource source κ target) (ClampSource source κ target) :=
  ((prefixBody order rank key).attach (prefixBody_finite order rank selection key)).map
    (pinState key) (pinState_measurable key)

theorem drawPin_apply (order : WellOrder ι) (rank : κ → ι)
    (selection : Randomizer body) (key : κ) (input : α) (clamp : Masked κ β) :
    drawPin order rank selection key (input, clamp) =
      (body (key, lowerClamp order rank (rank key) clamp, input)).map
        (fun value => (input, pin key value clamp))
        (Space.pair_measurable (MeasurableMap.constant _ _ input) (pin_measurable key clamp)) := by
  rw [drawPin, map_apply, attach_apply, Measure.map_comp]
  rfl

theorem residual_drawPin (order : WellOrder ι) (rank : κ → ι)
    (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (clamp : Masked κ β) (key : κ) (free : clamp key = Sum.inl ())
    (fixedBelow : ∀ other, order.lt (rank other) (rank key) → ∃ value, clamp other = Sum.inr value) :
    (drawPin order rank selection key (input, clamp)).bind (residual order rank keyed selection) =
      residual order rank keyed selection (input, clamp) := by
  rw [drawPin_apply, Measure.bind_map, residual_unfold order rank keyed selection input clamp key
    free fixedBelow]
  rfl

@[expose] def PrefixReady (order : WellOrder ι) (rank : κ → ι) :
    List κ → Masked κ β → Prop
  | [], _ => True
  | key :: keys, clamp =>
      clamp key = Sum.inl () ∧
      (∀ other, order.lt (rank other) (rank key) → ∃ value, clamp other = Sum.inr value) ∧
      ∀ value, PrefixReady order rank keys (pin key value clamp)

theorem residual_drawPrefix (order : WellOrder ι) (rank : κ → ι)
    (keyed : Keyed keySpace) (selection : Randomizer body) (keys : List κ)
    (input : α) (clamp : Masked κ β) (ready : PrefixReady order rank keys clamp) :
    ((foldList (drawPin order rank selection) keys) (input, clamp)).bind
        (residual order rank keyed selection) =
      residual order rank keyed selection (input, clamp) := by
  induction keys generalizing clamp with
  | nil => rw [foldList_nil, deterministic_apply, Measure.dirac_bind]
  | cons key keys induction =>
      rw [foldList_cons, comp_apply, Measure.bind_assoc, drawPin_apply, Measure.bind_map]
      have equal :
          ((foldList (drawPin order rank selection) keys).comp (residual order rank keyed selection)).precomp
          (fun value => (input, pin key value clamp))
          (Space.pair_measurable (MeasurableMap.constant _ _ input) (pin_measurable key clamp)) =
          pinned order rank keyed selection input key clamp := by
        apply Kernel.ext
        intro value
        exact induction (pin key value clamp) (ready.2.2 value)
      rw [equal]
      exact (residual_unfold order rank keyed selection input clamp key ready.1 ready.2.1).symm

theorem residual_map_lower (order : WellOrder ι) (rank : κ → ι)
    (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    (clamp : Masked κ β) (bound : ι)
    (fixedBelow : ∀ key, order.lt (rank key) bound → ∃ value, clamp key = Sum.inr value) :
    (residual order rank keyed selection (input, clamp)).map (lowerTable order rank bound)
        (lowerTable_measurable order rank bound) =
      Measure.dirac (maskedSpace κ target) (lowerClamp order rank bound clamp) := by
  apply Measure.ext_of_lintegral
  intro test measurable
  rw [lintegral_map _ _ _ measurable, lintegral_dirac _ _ measurable]
  have same := lintegral_residual_congr order rank keyed selection input clamp
    (measurable.comp (lowerTable_measurable order rank bound))
    (ENNRealMeasurable.constant _ (test (lowerClamp order rank bound clamp)))
    (fun table agrees => congrArg test (lowerTable_agrees order rank agrees fixedBelow))
  rw [same, lintegral_const, (residual_probability order rank keyed selection _).univ_eq_one,
    ENNReal.mul_one]

@[expose] def NaturalPrefix (size : Nat) (clamp : Masked Nat β) : Prop :=
  (∀ key, key < size → ∃ value, clamp key = Sum.inr value) ∧
    ∀ key, size ≤ key → clamp key = Sum.inl ()

theorem naturalPrefix_empty : NaturalPrefix (β := β) 0 (fun _ => Sum.inl ()) :=
  ⟨fun key below => (Nat.not_lt_zero key below).elim, fun _ _ => rfl⟩

theorem NaturalPrefix.pin {size : Nat} {clamp : Masked Nat β}
    (covered : NaturalPrefix size clamp) (value : β) :
    NaturalPrefix (size + 1) (pin size value clamp) := by
  constructor
  · intro key below
    by_cases same : key = size
    · exact ⟨value, same.symm ▸ pin_same size value clamp⟩
    · obtain ⟨shown, fixed⟩ := covered.1 key (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ below) same)
      exact ⟨shown, (pin_other same value clamp).trans fixed⟩
  · intro key above
    exact (pin_other (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self size) above))
      value clamp).trans (covered.2 key (Nat.le_trans (Nat.le_succ size) above))

theorem NaturalPrefix.ready {size : Nat} {clamp : Masked Nat β}
    (covered : NaturalPrefix size clamp) (count : Nat) :
    PrefixReady WellOrder.nat (fun key => key) (List.range' size count) clamp := by
  induction count generalizing size clamp with
  | zero => trivial
  | succ count induction =>
      change clamp size = Sum.inl () ∧ _ ∧ _
      exact ⟨covered.2 size (Nat.le_refl size), covered.1,
        fun value => induction (covered.pin value)⟩

theorem NaturalPrefix.lowerClamp {size : Nat} {clamp : Masked Nat β}
    (covered : NaturalPrefix size clamp) :
    lowerClamp WellOrder.nat (fun key => key) size clamp = clamp := by
  funext key
  by_cases below : key < size
  · exact ite_eq_left below
  · exact (ite_eq_right below).trans (covered.2 key (Nat.le_of_not_lt below)).symm

theorem residual_naturalPrefix_readback {keySpace : Space Nat}
    {body : Kernel (RecSource keySpace source target) target}
    (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    {size : Nat} {clamp : Masked Nat β} (covered : NaturalPrefix size clamp) (count : Nat) :
    (residual WellOrder.nat (fun key => key) keyed selection (input, clamp)).map
        (lowerTable WellOrder.nat (fun key => key) (size + count))
        (lowerTable_measurable WellOrder.nat (fun key => key) (size + count)) =
      ((foldList (drawPin WellOrder.nat (fun key => key) selection) (List.range' size count))
        (input, clamp)).map Prod.snd (Space.second_measurable _ _) := by
  induction count generalizing size clamp with
  | zero =>
      rw [Nat.add_zero, residual_map_lower WellOrder.nat (fun key => key) keyed selection
        input clamp size covered.1, covered.lowerClamp]
      rw [show List.range' size 0 = [] from rfl, foldList_nil, deterministic_apply,
        Measure.map_dirac]
  | succ count induction =>
      have countEqual : size + (count + 1) = (size + 1) + count := by
        rw [Nat.add_comm count 1, Nat.add_assoc]
      rw [countEqual, residual_unfold WellOrder.nat (fun key => key) keyed selection input clamp
        size (covered.2 size (Nat.le_refl size)) covered.1, Measure.map_bind]
      rw [show List.range' size (count + 1) = size :: List.range' (size + 1) count from rfl,
        foldList_cons, comp_apply, Measure.map_bind, drawPin_apply, Measure.bind_map]
      congr 1
      apply Kernel.ext
      intro value
      exact induction (covered.pin value)

theorem residual_drawNaturalPrefix {keySpace : Space Nat}
    {body : Kernel (RecSource keySpace source target) target}
    (keyed : Keyed keySpace) (selection : Randomizer body) (count : Nat) (input : α) :
    ((foldList (drawPin WellOrder.nat (fun key => key) selection) (List.range' 0 count))
        (input, fun _ => Sum.inl ())).bind
        (residual WellOrder.nat (fun key => key) keyed selection) =
      residual WellOrder.nat (fun key => key) keyed selection (input, fun _ => Sum.inl ()) :=
  residual_drawPrefix WellOrder.nat (fun key => key) keyed selection (List.range' 0 count)
    input _ (naturalPrefix_empty.ready count)

theorem residual_naturalPrefix_observe {keySpace : Space Nat}
    {body : Kernel (RecSource keySpace source target) target}
    (keyed : Keyed keySpace) (selection : Randomizer body) (input : α)
    {size : Nat} {clamp : Masked Nat β} (covered : NaturalPrefix size clamp) (count : Nat)
    (weight : Masked Nat β → ENNReal) (measurable : ENNRealMeasurable (maskedSpace Nat target) weight) :
    ((residual WellOrder.nat (fun key => key) keyed selection (input, clamp)).withDensity
        (fun table => weight (lowerTable WellOrder.nat (fun key => key) (size + count) table))).map
        (lowerTable WellOrder.nat (fun key => key) (size + count))
        (lowerTable_measurable WellOrder.nat (fun key => key) (size + count)) =
      (((foldList (drawPin WellOrder.nat (fun key => key) selection) (List.range' size count))
        (input, clamp)).map Prod.snd (Space.second_measurable _ _)).withDensity weight := by
  rw [Measure.map_withDensity _ _ _ measurable,
    residual_naturalPrefix_readback keyed selection input covered count]

end

end Probability.Measure.Kernel.Residual
