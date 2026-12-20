module

public import Probability.Measure.Kernel.Rejection.Bounded

set_option autoImplicit false

namespace Probability.Measure.Kernel.Rejection.Necessity
open Probability.Real
universe u v
variable {alpha : Type u} {beta : Type v}
  {source : Space alpha} {target : Space beta}

/-- Zero acceptance conserves mass by retrying forever, but its least output is zero. -/
public theorem zero_acceptance (input : alpha) :
    let weight := fun _ : alpha => ENNReal.one
    let measurable := ENNRealMeasurable.constant source ENNReal.one
    let exit := Kernel.zero source target
    ENNReal.add (weight input) (exit input Set.univ) = ENNReal.one ∧
      loop (score weight measurable) exit = Kernel.zero source target ∧
      ¬Measure.IsProbability (loop (score weight measurable) exit input) := by
  dsimp only
  refine ⟨?_, loop_zero_exit _, ?_⟩
  · rw [Kernel.zero_apply, Measure.zero_apply, ENNReal.add_zero]
  · intro probability
    have mass := probability.univ_eq_one
    rw [loop_zero_exit, Kernel.zero_apply, Measure.zero_apply] at mass
    exact ENNReal.one_ne_zero mass.symm

/-- Zero exit at one input leaves the retry loop no output there, whatever the
weight and whatever the exit gives at other inputs: every rejection retains the
input, so each finite prefix exits through that input's zero measure. -/
public theorem loop_retry_zero_at (weight : alpha → ENNReal)
    (measurable : ENNRealMeasurable source weight) (exit : Kernel source target) (input : alpha)
    (zero : exit input = Measure.zero target) :
    loop (score weight measurable) exit input = Measure.zero target := by
  have each : ∀ count, ((iterate (score weight measurable) count).comp exit) input =
      Measure.zero target := by
    intro count
    apply Measure.ext
    intro region measurableRegion
    rw [comp_apply, retry_residual, Measure.smul_bind, Measure.dirac_bind, zero,
      Measure.smul_apply_measurable _ _ measurableRegion, Measure.zero_apply, ENNReal.mul_zero]
  rw [loop_apply, funext each, Measure.sum_zero]

/-- The zero-budget success measure is not normalizable, even with positive acceptance. -/
public theorem zero_budget (weight : alpha → ENNReal)
    (measurable : ENNRealMeasurable source weight) (exit : Kernel source target) (input : alpha) :
    ¬Measure.IsNormalizable (prefixApproximant (score weight measurable) exit 0 input) :=
  Measure.zero_not_normalizable target

/-- Certain rejection returns exhaustion at the initial state for every finite budget. -/
public theorem zero_acceptance_bounded (count : Nat) :
    boundedLoop (score (fun _ : alpha => ENNReal.one)
        (ENNRealMeasurable.constant source ENNReal.one)) (Kernel.zero source target) count =
      Kernel.deterministic Sum.inl (MeasurableMap.inl source target) := by
  rw [boundedLoop_zero_exit]
  apply Kernel.ext
  intro input
  rw [map_apply, retry_residual, ENNReal.pow_one, Measure.one_smul,
    Measure.map_dirac, deterministic_apply]

end Probability.Measure.Kernel.Rejection.Necessity
