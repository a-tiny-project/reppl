module

public import Probability.Measure.Kernel.Composition
public import Probability.Measure.Integral.Density.Basic
import Probability.Measure.Integral.Density.Change
import Probability.Measure.Integral.Lebesgue.Extensionality
import Probability.Measure.Integral.Lebesgue.Transport

set_option autoImplicit false

/-!
# Scoring

`score weight` keeps its input and multiplies its mass by `weight`. The premises
are a measurable space and a measurable extended-nonnegative weight, so zero and
infinity are valid and a score need not be a Markov step.
-/

namespace Probability.Measure.Kernel
open Probability.Real
universe u v
variable {alpha : Type u} {beta : Type v}
  {source : Space alpha} {target : Space beta}

/-- Likelihood reweighting (soft conditioning) on an input state: keeps the
current state `x` unchanged and multiplies its probability mass by the
nonnegative factor `weight x`, as happens when a probabilistic program observes
data with likelihood `weight x`.

Defined as `Measure.smul (weight input) (Measure.dirac source input)` for an
`ENNRealMeasurable` function `weight : α → ENNReal`. Both zero and infinite
weights are valid, so a scoring step is generally an unnormalized measure kernel
rather than a Markov kernel. -/
@[expose] public noncomputable def score (weight : alpha → ENNReal)
    (measurable : ENNRealMeasurable source weight) : Kernel source source where
  toFun := fun input => Measure.smul (weight input) (Measure.dirac source input)
  measurable := by
    intro set setMeasurable
    have product := measurable.mul
      ((Kernel.deterministic (fun input => input) (MeasurableMap.identity source)).measurable
        setMeasurable)
    have same : (fun input =>
        Measure.smul (weight input) (Measure.dirac source input) set) =
        (fun input => ENNReal.mul (weight input) (Measure.dirac source input set)) := by
      funext input
      exact Measure.smul_apply_measurable _ _ setMeasurable
    rw [same]
    exact product

@[simp] public theorem score_apply (weight : alpha → ENNReal)
    (measurable : ENNRealMeasurable source weight) (input : alpha) :
    score weight measurable input = Measure.smul (weight input) (Measure.dirac source input) := rfl

/-- A score's mass at an input is its weight there. -/
public theorem score_mass (weight : alpha → ENNReal)
    (measurable : ENNRealMeasurable source weight) (input : alpha) :
    score weight measurable input Set.univ = weight input := by
  rw [score_apply, Measure.smul_apply_measurable _ _ source.univ,
    Measure.dirac_apply_univ, ENNReal.mul_one]

/-- Scoring and then continuing scales the continuation at the retained input. -/
public theorem score_comp_apply (weight : alpha → ENNReal)
    (measurable : ENNRealMeasurable source weight) (continuation : Kernel source target)
    (input : alpha) :
    (score weight measurable).comp continuation input =
      Measure.smul (weight input) (continuation input) := by
  rw [comp_apply, score_apply, Measure.smul_bind, Measure.dirac_bind]

/-- Binding a measure with a score weights the measure. -/
public theorem bind_score (measure : Measure source) {weight : alpha → ENNReal}
    (measurable : ENNRealMeasurable source weight) :
    measure.bind (score weight measurable) = measure.withDensity weight := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun integrand integrandMeasurable => ?_
  rw [Measure.lintegral_bind _ _ integrandMeasurable,
    lintegral_withDensity _ measurable integrandMeasurable]
  apply lintegral_congr
  intro input
  rw [score_apply, lintegral_smul_measure, lintegral_dirac _ _ integrandMeasurable]

/-- Scoring by one weight and then another scores by their product. -/
public theorem score_comp_score {first second : alpha → ENNReal}
    (firstMeasurable : ENNRealMeasurable source first)
    (secondMeasurable : ENNRealMeasurable source second) :
    (score first firstMeasurable).comp (score second secondMeasurable) =
      score (fun input => ENNReal.mul (first input) (second input))
        (firstMeasurable.mul secondMeasurable) := by
  apply Kernel.ext
  intro input
  rw [score_comp_apply, score_apply, score_apply, Measure.smul_smul]

end Probability.Measure.Kernel
