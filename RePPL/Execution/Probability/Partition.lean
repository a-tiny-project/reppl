module

public import RePPL.Execution.Probability.Outcome
public import RePPL.Execution.Probability.Status
public import Probability.Measure.Additive.Sum
public import Probability.Measure.AlmostEverywhere.Transport
public import Probability.Measure.Product

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Probability.Partition

open RePPL.Execution.Observation Probability.Measure Probability.Real

variable {Ω X : Type} {source : Space Ω} {values : Space X}

def lossRegion (observed : Ω → Outcome X) (index : Nat) : Set Ω :=
  match Status.statusAt index with
  | none => Set.empty
  | some status => Outcome.lostEvent observed status

theorem lossRegion_measurable {observed : Ω → Outcome X}
    (measurable : MeasurableMap source (Outcome.outcomeSpace values) observed) (index : Nat) :
    source.Measurable (lossRegion observed index) := by
  unfold lossRegion
  cases Status.statusAt index with
  | none => exact source.empty
  | some status => exact Outcome.lostEvent_measurable measurable status

theorem lossRegion_pairwise (observed : Ω → Outcome X) :
    Set.PairwiseDisjoint (lossRegion observed) := by
  intro first second different sample left right
  cases hf : Status.statusAt first with
  | none => simp only [lossRegion, hf, Set.empty] at left
  | some sf =>
      simp only [lossRegion, hf] at left
      cases hs : Status.statusAt second with
      | none => simp only [lossRegion, hs, Set.empty] at right
      | some ss =>
          simp only [lossRegion, hs] at right
          have same : sf = ss := Outcome.lost.inj (left.symm.trans right)
          apply different
          exact (Status.code_statusAt hf).symm.trans (same ▸ Status.code_statusAt hs)

theorem lossRegion_union (observed : Ω → Outcome X) :
    Set.iUnion (lossRegion observed) = Set.complement (Outcome.heldEvent observed) := by
  apply Set.ext
  intro sample
  constructor
  · rintro ⟨index, member⟩ held
    cases found : Status.statusAt index with
    | none => simp only [lossRegion, found, Set.empty] at member
    | some status =>
        simp only [lossRegion, found] at member
        exact Outcome.held_lost_disjoint observed status held member
  · intro outside
    cases found : observed sample with
    | held value => exact False.elim (outside ⟨value, found.symm⟩)
    | lost status =>
        refine ⟨Status.statusCode status, ?_⟩
        simp only [lossRegion, Status.statusAt_code]
        exact found

theorem lossRegion_hole (observed : Ω → Outcome X) {index : Nat}
    (missing : Status.statusAt index = none) : lossRegion observed index = Set.empty := by
  simp only [lossRegion, missing]

def joint (measure : Measure source) (x : Ω → X) (observed : Ω → Outcome X)
    (xMeasurable : MeasurableMap source values x)
    (rMeasurable : MeasurableMap source (Outcome.outcomeSpace values) observed) :
    Measure (Space.product values (Outcome.outcomeSpace values)) :=
  measure.map (fun sample => (x sample, observed sample))
    (Space.pair_measurable xMeasurable rMeasurable)

theorem joint_first (measure : Measure source) (x : Ω → X) (observed : Ω → Outcome X)
    (xMeasurable : MeasurableMap source values x)
    (rMeasurable : MeasurableMap source (Outcome.outcomeSpace values) observed) :
    (joint measure x observed xMeasurable rMeasurable).map Prod.fst
        (Space.first_measurable values (Outcome.outcomeSpace values)) =
      measure.map x xMeasurable := by
  exact Measure.map_comp measure (fun sample => (x sample, observed sample)) Prod.fst
    (Space.pair_measurable xMeasurable rMeasurable)
    (Space.first_measurable values (Outcome.outcomeSpace values))

theorem joint_observed (measure : Measure source) (x : Ω → X) (observed : Ω → Outcome X)
    (xMeasurable : MeasurableMap source values x)
    (rMeasurable : MeasurableMap source (Outcome.outcomeSpace values) observed) :
    (joint measure x observed xMeasurable rMeasurable).map Prod.snd
        (Space.second_measurable values (Outcome.outcomeSpace values)) =
      measure.map observed rMeasurable := by
  exact Measure.map_comp measure (fun sample => (x sample, observed sample)) Prod.snd
    (Space.pair_measurable xMeasurable rMeasurable)
    (Space.second_measurable values (Outcome.outcomeSpace values))

noncomputable def lostMeasure (measure : Measure source) (x : Ω → X) (observed : Ω → Outcome X)
    (xMeasurable : MeasurableMap source values x) (index : Nat) : Measure values :=
  (measure.restrict (lossRegion observed index)).map x xMeasurable

theorem held_measure_eq (measure : Measure source) (x : Ω → X) (observed : Ω → Outcome X)
    (xMeasurable : MeasurableMap source values x)
    (rMeasurable : MeasurableMap source (Outcome.outcomeSpace values) observed)
    (agreement : (measure.restrict (Outcome.heldEvent observed)).AE
      (fun sample => ∀ value, observed sample = .held value → value = x sample)) :
    Outcome.successMeasure values (measure.map observed rMeasurable) =
      (measure.restrict (Outcome.heldEvent observed)).map x xMeasurable := by
  apply Measure.ext
  intro region measurable
  have imageMeasurable : (Outcome.outcomeSpace values).Measurable (Set.image Outcome.held region) :=
    (Outcome.heldEmbedding values).image_measurable region measurable
  rw [Outcome.successMeasure_apply values _ measurable,
    Measure.map_apply measure observed rMeasurable imageMeasurable,
    Measure.map_apply _ _ _ measurable, Measure.restrict_apply _ _ (xMeasurable measurable)]
  have outside := Measure.AE.of_restrict agreement
  have equal : measure.AEEq (Set.preimage observed (Set.image Outcome.held region))
      (Set.inter (Set.preimage x region) (Outcome.heldEvent observed)) := by
    apply outside.mono
    intro sample agrees
    apply propext
    constructor
    · rintro ⟨value, member, found⟩
      have held : Outcome.heldEvent observed sample := ⟨value, found⟩
      have same := agrees held value found.symm
      exact ⟨show region (x sample) from same ▸ member, held⟩
    · rintro ⟨member, held⟩
      change region (x sample) at member
      obtain ⟨value, found⟩ := held
      have same := agrees ⟨value, found⟩ value found.symm
      exact ⟨value, same.symm ▸ member, found⟩
  simpa only [Measure.restrict_apply_univ] using congrArg (fun law : Measure source => law Set.univ)
    (Measure.restrict_congr_ae equal)

theorem sampler_success_loss_partition (measure : Measure source) (x : Ω → X)
    (observed : Ω → Outcome X) (xMeasurable : MeasurableMap source values x)
    (rMeasurable : MeasurableMap source (Outcome.outcomeSpace values) observed)
    (agreement : (measure.restrict (Outcome.heldEvent observed)).AE
      (fun sample => ∀ value, observed sample = .held value → value = x sample)) :
    Measure.add (Outcome.successMeasure values (measure.map observed rMeasurable))
        (Measure.sum (lostMeasure measure x observed xMeasurable)) = measure.map x xMeasurable := by
  rw [held_measure_eq measure x observed xMeasurable rMeasurable agreement]
  have split := measure.restrict_add_complement (Outcome.heldEvent_measurable rMeasurable)
  have lostSplit := measure.restrict_iUnion (lossRegion observed)
    (lossRegion_measurable rMeasurable) (lossRegion_pairwise observed)
  rw [lossRegion_union] at lostSplit
  have transported := congrArg (fun law : Measure source => law.map x xMeasurable) split
  rw [Measure.map_add, lostSplit, Measure.map_sum] at transported
  exact transported

theorem success_mass (measure : Measure source) (observed : Ω → Outcome X)
    (rMeasurable : MeasurableMap source (Outcome.outcomeSpace values) observed) :
    Outcome.successMeasure values (measure.map observed rMeasurable) Set.univ =
      measure (Outcome.heldEvent observed) := by
  rw [Outcome.successMeasure, Measure.comap_apply_univ,
    Measure.map_apply _ _ _ (Outcome.heldEmbedding values).range_measurable]
  rfl

theorem loss_mass (measure : Measure source) (x : Ω → X) (observed : Ω → Outcome X)
    (xMeasurable : MeasurableMap source values x)
    (rMeasurable : MeasurableMap source (Outcome.outcomeSpace values) observed) :
    Measure.sum (lostMeasure measure x observed xMeasurable) Set.univ =
      measure (Set.complement (Outcome.heldEvent observed)) := by
  have lostSplit := measure.restrict_iUnion (lossRegion observed)
    (lossRegion_measurable rMeasurable) (lossRegion_pairwise observed)
  rw [lossRegion_union] at lostSplit
  have transported := congrArg (fun law : Measure source => law.map x xMeasurable) lostSplit
  rw [Measure.map_sum] at transported
  unfold lostMeasure
  rw [← transported, Measure.map_apply _ _ _ values.univ, Set.preimage_univ,
    Measure.restrict_apply_univ]

end RePPL.Execution.Probability.Partition
