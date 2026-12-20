module

public import Probability.Measure.Memo.Sparse
public import Probability.Measure.Kernel.PrefixFold

set_option autoImplicit false

namespace Probability.Measure.Memo.Sparse

public section

open Probability.Real
open Probability.Measure.Real

universe u

variable {κ α : Type u}

theorem run_hasMeasure (bias : κ → UnitInterval) (query : Query α κ)
    (cache : List (κ × Bool)) :
    ∃ measure : Measure (Space.discrete α), ∀ event, measure event = run bias cache query event := by
  classical
  induction query generalizing cache with
  | ret value =>
      exact ⟨Measure.dirac _ value, fun event => Measure.dirac_apply _ _ (Space.discrete_measurable event)⟩
  | ask key no yes noIH yesIH =>
      cases found : lookup cache key with
      | some value =>
          cases value with
          | false => simpa only [run, found] using noIH cache
          | true => simpa only [run, found] using yesIH cache
      | none =>
          obtain ⟨left, leftEq⟩ := noIH ((key, false) :: cache)
          obtain ⟨right, rightEq⟩ := yesIH ((key, true) :: cache)
          refine ⟨Measure.add
            (Measure.smul (ENNReal.ofReal (Cell.weight (bias key) false)) left)
            (Measure.smul (ENNReal.ofReal (Cell.weight (bias key) true)) right), ?_⟩
          intro event
          rw [Measure.add_apply_measurable _ _ (Space.discrete_measurable event),
            Measure.smul_apply_measurable _ _ (Space.discrete_measurable event),
            Measure.smul_apply_measurable _ _ (Space.discrete_measurable event), leftEq, rightEq]
          simp only [run, found]

@[expose] noncomputable def runMeasure (bias : κ → UnitInterval) (cache : List (κ × Bool))
    (query : Query α κ) : Measure (Space.discrete α) :=
  (run_hasMeasure bias query cache).choose

theorem runMeasure_apply (bias : κ → UnitInterval) (cache : List (κ × Bool))
    (query : Query α κ) (event : Set α) :
    runMeasure bias cache query event = run bias cache query event :=
  (run_hasMeasure bias query cache).choose_spec event

abbrev State (α κ : Type u) := List (κ × Bool) × Query α κ

@[expose] noncomputable def residual (bias : κ → UnitInterval) :
    Kernel (Space.discrete (State α κ)) (Space.discrete α) where
  toFun := fun state => runMeasure bias state.1 state.2
  measurable := fun _ => ENNRealMeasurable.from_discrete _

@[expose] noncomputable def advance (bias : κ → UnitInterval) :
    Kernel (Space.discrete (State α κ)) (Space.discrete (State α κ)) where
  toFun := fun state => match state.2 with
    | .ret _ => Measure.dirac _ state
    | .ask key no yes => match lookup state.1 key with
      | some false => Measure.dirac _ (state.1, no)
      | some true => Measure.dirac _ (state.1, yes)
      | none => Measure.add
          (Measure.smul (ENNReal.ofReal (Cell.weight (bias key) false))
            (Measure.dirac _ ((key, false) :: state.1, no)))
          (Measure.smul (ENNReal.ofReal (Cell.weight (bias key) true))
            (Measure.dirac _ ((key, true) :: state.1, yes)))
  measurable := fun _ => ENNRealMeasurable.from_discrete _

theorem advance_hit (bias : κ → UnitInterval) (cache : List (κ × Bool)) (key : κ)
    (no yes : Query α κ) (value : Bool) (hit : lookup cache key = some value) :
    advance bias (cache, .ask key no yes) =
      Measure.dirac _ (cache, if value then yes else no) := by
  cases value <;> simp only [advance, hit, Bool.false_eq_true, ↓reduceIte]

theorem advance_residual (bias : κ → UnitInterval) :
    (advance (α := α) bias).comp (residual bias) = residual bias := by
  apply Kernel.ext
  intro state
  change (advance bias state).bind (residual bias) = runMeasure bias state.1 state.2
  cases state with
  | mk cache query =>
      cases query with
      | ret value => exact Measure.dirac_bind _ _
      | ask key no yes =>
          cases found : lookup cache key with
          | some value =>
              cases value <;> apply Measure.ext <;> intro event eventMeasurable <;>
                simp only [advance, found, Measure.dirac_bind, residual, runMeasure_apply, run]
          | none =>
              apply Measure.ext
              intro event eventMeasurable
              simp only [advance, found, Measure.add_bind, Measure.smul_bind, Measure.dirac_bind,
                residual, Measure.add_apply_measurable _ _ eventMeasurable,
                Measure.smul_apply_measurable _ _ eventMeasurable, runMeasure_apply, run]

theorem residual_transition (bias : κ → UnitInterval) :
    (residual (α := α) bias).comp
        (Kernel.deterministic (fun value => value) (MeasurableMap.identity _)) =
      (advance bias).comp (residual bias) := by
  rw [advance_residual]
  apply Kernel.ext
  intro state
  exact (Measure.bind_deterministic _ _ _).trans (Measure.map_id _)

@[expose] noncomputable def recipe (bias : κ → UnitInterval) (state : State α κ)
    (rows : List Unit) : Measure (Space.discrete α) :=
  ((Measure.dirac _ state).bind
    (Kernel.prefixFold (fun _ _ => advance bias) [] rows)).bind (residual bias)

theorem recipe_eq (bias : κ → UnitInterval) (state : State α κ) (rows : List Unit) :
    runMeasure bias state.1 state.2 = recipe bias state rows := by
  have fold := Kernel.prefixFold_bind_of_residual
    (residual := fun _ => residual bias)
    (model := fun _ _ => Kernel.deterministic (fun value => value) (MeasurableMap.identity _))
    (delivered := fun _ _ => advance bias)
    rows (modelStart := runMeasure bias state.1 state.2)
    (deliveredStart := Measure.dirac _ state)
    (Measure.dirac_bind state (residual bias)).symm
    (fun _ _ _ _ => residual_transition bias)
  have identity : Kernel.prefixFold
      (fun (_ : List Unit) (_ : Unit) => Kernel.deterministic (fun value : α => value)
        (MeasurableMap.identity (Space.discrete α))) [] rows =
      Kernel.deterministic (fun value => value) (MeasurableMap.identity (Space.discrete α)) := by
    clear fold
    rw [Kernel.prefixFold_of_row]
    induction rows with
    | nil => rfl
    | cons row rows induction =>
        rw [Kernel.foldList_cons, induction]
        apply Kernel.ext
        intro value
        exact Measure.dirac_bind _ _
  rw [identity, Measure.bind_deterministic, Measure.map_id] at fold
  exact fold

theorem recipe_apply (bias : κ → UnitInterval) (state : State α κ) (rows : List Unit)
    (event : Set α) : recipe bias state rows event = run bias state.1 state.2 event := by
  rw [← recipe_eq, runMeasure_apply]

end

end Probability.Measure.Memo.Sparse
