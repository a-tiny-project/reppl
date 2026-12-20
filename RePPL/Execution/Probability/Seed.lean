module

public import RePPL.Execution.Probability.State
public import Probability.Discrete.Finite.PMF
public import Probability.Measure.Normalization
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Probability.Seed

open RePPL.Execution.Observation Probability.Measure Probability.Discrete

variable {Seed : Type}

def unitPopulation (seeds : List Seed) : FiniteMeasure Seed := ⟨seeds.map (fun seed => (seed, 1))⟩

theorem unitPopulation_total (seeds : List Seed) :
    ((unitPopulation seeds).total : Rat) = (seeds.length : Rat) := by
  induction seeds with
  | nil => rfl
  | cons seed rest ih =>
      change (1 : Rat) + ((unitPopulation rest).total : Rat) = ((rest.length + 1 : Nat) : Rat)
      rw [ih, Rat.natCast_add, Rat.add_comm]
      rfl

theorem unitPopulation_event (seeds : List Seed) (event : Seed → Bool) :
    (((unitPopulation seeds).map event).mass true : Rat) = ((seeds.filter event).length : Rat) := by
  rw [FiniteMeasure.mass_map]
  induction seeds with
  | nil => rfl
  | cons seed rest ih =>
      cases found : event seed <;>
        simp_all [unitPopulation, FiniteMeasure.integral, integralWeights, List.filter,
          NNRat.val_add, Rat.natCast_add, Rat.add_comm]

noncomputable def uniformPopulation (seeds : List Seed) (nonempty : seeds ≠ []) : FinitePMF Seed :=
  FinitePMF.normalize (unitPopulation seeds) (by
    intro zero
    have total := unitPopulation_total seeds
    rw [zero] at total
    have lengthZero : seeds.length = 0 := by
      have castZero : (seeds.length : Rat) = 0 := total.symm
      exact Rat.natCast_inj.mp castZero
    exact nonempty (List.length_eq_zero_iff.mp lengthZero))

theorem uniformPopulation_event (seeds : List Seed) (nonempty : seeds ≠ []) (event : Seed → Bool) :
    (((uniformPopulation seeds nonempty).map event).prob true : Rat) =
      ((seeds.filter event).length : Rat) / (seeds.length : Rat) := by
  change (((FiniteMeasure.scale _ (unitPopulation seeds)).map event).mass true : Rat) = _
  rw [FiniteMeasure.mass_map, FiniteMeasure.integral_scale, NNRat.val_mul, NNRat.val_inverse,
    unitPopulation_total]
  have count := unitPopulation_event seeds event
  rw [FiniteMeasure.mass_map] at count
  rw [count, Rat.mul_comm, Rat.div_def]

theorem binary64_denominator_not_third (count : Nat) :
    (count : Rat) / (2 ^ 64 : Nat) ≠ (1 : Rat) / 3 := by
  intro equal
  have fractions : (Rat.divInt (Int.ofNat count) (Int.ofNat (2 ^ 64))) = Rat.divInt 1 3 := by
    simpa only [Rat.divInt_eq_div, Int.ofNat_eq_natCast, Rat.intCast_natCast,
      Rat.intCast_ofNat] using equal
  have cross := (Rat.divInt_eq_divInt_iff (by decide) (by decide)).mp fractions
  change (count : Int) * 3 = 1 * (2 ^ 64 : Nat) at cross
  omega

theorem unrestricted_binary_seed_not_third (seeds : List Seed) (nonempty : seeds ≠ [])
    (size : seeds.length = 2 ^ 64) (event : Seed → Bool) :
    (((uniformPopulation seeds nonempty).map event).prob true : Rat) ≠ (1 : Rat) / 3 := by
  rw [uniformPopulation_event, size]
  exact binary64_denominator_not_third _

noncomputable def admittedInitializationLaw {seeds : Space Seed} (law : Measure seeds)
    (initializer : Seed → Outcome State.AdmittedState)
    (measurable : MeasurableMap seeds (Outcome.outcomeSpace State.admittedStateSpace) initializer) :
    Measure State.admittedStateSpace :=
  Outcome.successMeasure State.admittedStateSpace (law.map initializer measurable)

theorem admittedInitializationLaw_mass {seeds : Space Seed} (law : Measure seeds)
    (initializer : Seed → Outcome State.AdmittedState)
    (measurable : MeasurableMap seeds (Outcome.outcomeSpace State.admittedStateSpace) initializer) :
    admittedInitializationLaw law initializer measurable Set.univ =
      law (Outcome.heldEvent initializer) :=
  Partition.success_mass law initializer measurable

theorem fixed_seed_admitted_words {seeds : Space Seed} (seed : Seed)
    (initializer : Seed → Outcome State.AdmittedState)
    (measurable : MeasurableMap seeds (Outcome.outcomeSpace State.admittedStateSpace) initializer)
    (state : State.AdmittedState) (observed : initializer seed = .held state) :
    State.stateWordLaw
        (admittedInitializationLaw (Measure.dirac seeds seed) initializer measurable) =
      Measure.dirac (Space.pi fun _ : Nat => Space.discrete (BitVec 64))
        (State.stateWords state) := by
  unfold admittedInitializationLaw
  rw [Measure.map_dirac, observed, Outcome.successMeasure_held_dirac, State.fixed_state_word_law]

theorem fixed_seed_refusal {seeds : Space Seed} (seed : Seed)
    (initializer : Seed → Outcome State.AdmittedState)
    (measurable : MeasurableMap seeds (Outcome.outcomeSpace State.admittedStateSpace) initializer)
    (status : Status) (observed : initializer seed = .lost status) :
    (Measure.dirac seeds seed).map initializer measurable =
        Measure.dirac (Outcome.outcomeSpace State.admittedStateSpace) (.lost status) ∧
      admittedInitializationLaw (Measure.dirac seeds seed) initializer measurable =
        Measure.zero State.admittedStateSpace := by
  constructor
  · rw [Measure.map_dirac, observed]
  · unfold admittedInitializationLaw
    rw [Measure.map_dirac, observed, Outcome.successMeasure_lost_dirac]

end RePPL.Execution.Probability.Seed

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
