module

public import RePPL.Execution.Observation
public import Probability.Measure.Additive.Comap
public import Probability.Measure.Space.Sum
public import Probability.Measure.Additive.Dirac

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Probability.Outcome

open RePPL.Execution.Observation Probability.Measure

universe u

variable {X : Type u}

def outcomeSpace (values : Space X) : Space (Outcome X) where
  Measurable region := values.Measurable (Set.preimage Outcome.held region) ∧
    (Space.discrete Status).Measurable (Set.preimage Outcome.lost region)
  empty := ⟨values.empty, trivial⟩
  complement measurable := ⟨values.complement measurable.1, trivial⟩
  iUnion measurable := ⟨values.iUnion (fun index => (measurable index).1), trivial⟩

def heldEmbedding (values : Space X) : MeasurableEmbedding values (outcomeSpace values) where
  function := Outcome.held
  injective := fun _ _ equal => Outcome.held.inj equal
  measurable := fun measurable => measurable.1
  image_measurable := by
    intro region measurable
    constructor
    · have equal : Set.preimage Outcome.held (Set.image (Outcome.held : X → Outcome X) region) =
          region := Set.preimage_image _ (fun _ _ equal => Outcome.held.inj equal) _
      rw [equal]
      exact measurable
    · trivial

def heldEvent {Ω : Type} (observed : Ω → Outcome X) : Set Ω :=
  Set.preimage observed (Set.range Outcome.held)

def lostEvent {Ω : Type} (observed : Ω → Outcome X) (status : Status) : Set Ω :=
  fun sample => observed sample = .lost status

theorem heldEvent_measurable {Ω : Type} {source : Space Ω} {values : Space X}
    {observed : Ω → Outcome X} (measurable : MeasurableMap source (outcomeSpace values) observed) :
    source.Measurable (heldEvent observed) :=
  measurable (heldEmbedding values).range_measurable

theorem lostEvent_measurable {Ω : Type} {source : Space Ω} {values : Space X}
    {observed : Ω → Outcome X} (measurable : MeasurableMap source (outcomeSpace values) observed)
    (status : Status) : source.Measurable (lostEvent observed status) := by
  change source.Measurable (Set.preimage observed (Set.singleton (.lost status)))
  apply measurable
  constructor
  · have equal : Set.preimage (Outcome.held : X → Outcome X) (Set.singleton (.lost status)) =
        Set.empty := by
      apply Set.ext
      intro value
      constructor
      · intro equal
        cases equal
      · exact False.elim
    rw [equal]
    exact values.empty
  · trivial

theorem held_lost_disjoint {Ω : Type} (observed : Ω → Outcome X) (status : Status) :
    Set.Disjoint (heldEvent observed) (lostEvent observed status) := by
  rintro sample ⟨value, equal⟩ lost
  cases equal.trans lost

def successMeasure (values : Space X) (law : Measure (outcomeSpace values)) : Measure values :=
  law.comap (heldEmbedding values)

theorem successMeasure_apply (values : Space X) (law : Measure (outcomeSpace values))
    {region : Set X} (measurable : values.Measurable region) :
    successMeasure values law region = law (Set.image Outcome.held region) :=
  law.comap_apply (heldEmbedding values) measurable

theorem successMeasure_held_dirac (values : Space X) (value : X) :
    successMeasure values (Measure.dirac (outcomeSpace values) (.held value)) =
      Measure.dirac values value := by
  have result := Measure.comap_map (Measure.dirac values value) (heldEmbedding values)
  rw [Measure.map_dirac] at result
  exact result

theorem successMeasure_lost_dirac (values : Space X) (status : Status) :
    successMeasure values (Measure.dirac (outcomeSpace values) (.lost status)) =
      Measure.zero values := by
  apply Measure.ext
  intro region measurable
  rw [successMeasure_apply _ _ measurable, Measure.zero_apply]
  apply Measure.dirac_apply_of_not_mem (outcomeSpace values) (.lost status)
    ((heldEmbedding values).image_measurable _ measurable)
  rintro ⟨value, _, equal⟩
  cases equal

end RePPL.Execution.Probability.Outcome
