module

public import RePPL.Execution.Word
public import RePPL.Execution.Probability.Partition
public import Probability.Measure.Additive.Finite
public import Probability.Measure.Additive.Dirac
public import Probability.Measure.Pi

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Probability.State

open RePPL.Execution.Observation Probability.Measure

theorem wordStep_total (state : Word.WordState) :
    ∃ result : BitVec 64 × Word.WordState, Word.WordStep state result.1 result.2 := by
  refine ⟨⟨(state.a + state.d).rotateLeft 23 + state.a,
      ⟨state.a ^^^ (state.d ^^^ state.b), state.b ^^^ (state.c ^^^ state.a),
        (state.c ^^^ state.a) ^^^ (state.b <<< 17), (state.d ^^^ state.b).rotateLeft 45⟩⟩,
    ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

noncomputable def canonicalStep (state : Word.WordState) : BitVec 64 × Word.WordState :=
  Classical.choose (wordStep_total state)

theorem canonicalStep_spec (state : Word.WordState) :
    Word.WordStep state (canonicalStep state).1 (canonicalStep state).2 :=
  Classical.choose_spec (wordStep_total state)

theorem canonicalStep_unique {state next : Word.WordState} {word : BitVec 64}
    (step : Word.WordStep state word next) : (word, next) = canonicalStep state := by
  obtain ⟨sameWord, sameState⟩ := step.deterministic (canonicalStep_spec state)
  rw [sameWord, sameState]

abbrev AdmittedState := {state : Word.WordState // state ≠ Word.WordState.zero}

def admittedStateSpace : Space AdmittedState := Space.discrete AdmittedState

noncomputable def stateAt (initial : AdmittedState) : Nat → AdmittedState
  | 0 => initial
  | count + 1 =>
      ⟨(canonicalStep (stateAt initial count).1).2,
        (canonicalStep_spec _).nonzero (stateAt initial count).2⟩

noncomputable def stateWords (initial : AdmittedState) (count : Nat) : BitVec 64 :=
  (canonicalStep (stateAt initial count).1).1

theorem stateWords_step (initial : AdmittedState) (count : Nat) :
    Word.WordStep (stateAt initial count).1 (stateWords initial count)
      (stateAt initial (count + 1)).1 :=
  canonicalStep_spec _

noncomputable def statePrefix (initial : AdmittedState) (count : Nat) : List (BitVec 64) :=
  (List.range count).map (stateWords initial)

theorem statePrefix_length (initial : AdmittedState) (count : Nat) :
    (statePrefix initial count).length = count := by
  simp only [statePrefix, List.length_map, List.length_range]

theorem statePrefix_exists (initial : AdmittedState) (count : Nat) :
    Word.WordPrefix initial.1 (statePrefix initial count) (stateAt initial count).1 := by
  induction count with
  | zero => exact .nil
  | succ count ih =>
      have one : Word.WordPrefix (stateAt initial count).1 [stateWords initial count]
          (stateAt initial (count + 1)).1 := .cons (stateWords_step initial count) .nil
      simpa only [statePrefix, List.range_succ, List.map_append, List.map_cons,
        List.map_nil] using ih.append one

theorem statePrefix_unique (initial : AdmittedState) {count : Nat} {words : List (BitVec 64)}
    {finalState : Word.WordState} (walked : Word.WordPrefix initial.1 words finalState)
    (length : words.length = count) :
    words = statePrefix initial count ∧ finalState = (stateAt initial count).1 :=
  walked.words_unique (statePrefix_exists initial count)
    (length.trans (statePrefix_length initial count).symm)

theorem statePrefix_cursor (initial : AdmittedState) (cursor count : Nat) :
    Word.wordCursorAfter cursor (statePrefix initial count) = cursor + count := by
  rw [Word.wordCursorAfter, statePrefix_length]

theorem stateWords_measurable :
    MeasurableMap admittedStateSpace (Space.pi fun _ : Nat => Space.discrete (BitVec 64))
      stateWords :=
  MeasurableMap.from_discrete _ _

noncomputable def stateWordLaw (law : Measure admittedStateSpace) :
    Measure (Space.pi fun _ : Nat => Space.discrete (BitVec 64)) :=
  law.map stateWords stateWords_measurable

theorem stateWordLaw_probability {law : Measure admittedStateSpace}
    (probability : law.IsProbability) : (stateWordLaw law).IsProbability :=
  probability.map stateWords stateWords_measurable

theorem fixed_state_word_law (initial : AdmittedState) :
    stateWordLaw (Measure.dirac admittedStateSpace initial) =
      Measure.dirac (Space.pi fun _ : Nat => Space.discrete (BitVec 64)) (stateWords initial) :=
  Measure.map_dirac stateWords stateWords_measurable initial

theorem fixed_state_observation {X : Type} {values : Space X} (initial : AdmittedState)
    (observed : AdmittedState → Outcome X)
    (measurable : MeasurableMap admittedStateSpace (Outcome.outcomeSpace values) observed) :
    (Measure.dirac admittedStateSpace initial).map observed measurable =
      Measure.dirac (Outcome.outcomeSpace values) (observed initial) :=
  Measure.map_dirac observed measurable initial

end RePPL.Execution.Probability.State
