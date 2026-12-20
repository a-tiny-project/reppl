module

public import Probability.Measure.Disintegration.Version
public import Probability.Measure.Disintegration.Density
import Probability.Measure.Integral.Density.Uniqueness
import Probability.Measure.Integral.Density.Algebra

set_option autoImplicit false

namespace Probability.Measure.Measure.Disintegration

open Probability.Real

universe u v

variable {alpha : Type u} {beta : Type v} {source : Space alpha} {parameter : Space beta}
  {joint : Measure (Space.product source parameter)}

/-- Any disintegration of a joint measure with a σ-finite second marginal has
probability fibers almost everywhere under that marginal.
The proof applies the conditional density identity at the universal event. -/
public theorem isProbability_ae (selection : Disintegration joint)
    (finite : SigmaFinite (secondMarginal joint)) :
    (secondMarginal joint).AE (fun input => IsProbability (selection.conditional input)) := by
  have massEquality := (selection.conditional_isDensity source.univ).eq_withDensity.symm
  rw [Set.preimage_univ, joint.restrict_univ] at massEquality
  have normalized := aeEq_of_withDensity_eq finite
    (selection.conditional.measurable source.univ)
    (ENNRealMeasurable.constant parameter ENNReal.one)
    (massEquality.trans (Measure.withDensity_one (secondMarginal joint)).symm)
  exact normalized.mono (fun _ equal => ⟨equal⟩)


end Probability.Measure.Measure.Disintegration
