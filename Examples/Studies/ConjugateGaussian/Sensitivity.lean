module
import RePPL.Inference.ADEV.Rules.MassAnswer
import RePPL.Inference.ADEV.Explain
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.ConjugateGaussian.ADEV
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.ConjugateGaussian.Sensitivity

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.Exact.Plan
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Analysis.Real
open RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual RePPL.Inference.ADEV.Dual.Admissibility RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Relation RePPL.Inference.ADEV.Explain RePPL.Inference.ADEV.Plan RePPL.Inference.ADEV.Readout RePPL.Inference.ADEV.Rules RePPL.Inference.ADEV.Rules.Integrability RePPL.Inference.ADEV.Rules.MassAnswer RePPL.Inference.ADEV.Rules.Normalize RePPL.Inference.ADEV.Rules.Phantom RePPL.Inference.ADEV.Rules.Score RePPL.Inference.ADEV.Sound RePPL.Inference.ADEV.Summary
open RePPL.Distributions.Normal
open Polar.Family.Kernel (gaussian)
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Ch.Meaning.Safe.Call (callSite)

open Examples.Studies.ConjugateGaussian.Model Examples.Studies.ConjugateGaussian.Conjugacy Examples.Studies.ConjugateGaussian.Requests
open Examples.Studies.ConjugateGaussian.ADEV

/-- Moving the prior mean moves the delivered posterior mean with the
delivered slope. The derivative is exact. -/
@[trust_claim] theorem mean_sensitivity (parameters : Conjugate.Parameters) :
    Probability.Analysis.Real.HasDerivative
      (fun mean =>
        (meanDelivered.eval
          (typedOf (RePPL.Distributions.Normal.Sensitivity.atPriorMean parameters mean), ())).val)
      (Conjugate.priorMean parameters) (slopeDelivered.eval (typedOf parameters, ())).val := by
  have exact := RePPL.Distributions.Normal.Sensitivity.sensitivity_exact parameters
  simp only [← meanDelivered_eval] at exact
  have slope : (slopeDelivered.eval (typedOf parameters, ())).val =
      div (Conjugate.likelihoodVariance parameters)
        (add (Conjugate.priorVariance parameters) (Conjugate.likelihoodVariance parameters)) := by
    simp only [slopeDelivered, ChurchValue.eval, slopeValue, priorVarianceValue,
        likelihoodVarianceValue, phrase_eval, Var.get] <;> rfl
  rw [slope]
  exact exact

/-! ### The exact sensitivity -/

/-- The prior-mean direction: only the prior mean moves. -/
noncomputable def priorMeanDirection : Tuple.denote base :=
  ((Carrier.Stock.Real.realLift zero, Carrier.Stock.Real.realLift one),
    (Carrier.Stock.Real.realLift zero, Carrier.Stock.Real.realLift zero))

/-- The posterior mean `(v₀·y + v·μ₀)/(v₀+v)` at every ambient tuple. -/
@[trust_claim] noncomputable def ambientMean (tuple : Tuple.denote base) : selection.Carrier :=
  div (add (mul tuple.2.1.val tuple.1.1.val) (mul tuple.2.2.val tuple.1.2.val))
    (add tuple.2.1.val tuple.2.2.val)

/-- The family's expectation at a valid tuple is the posterior mean, at every
reading of it. -/
@[trust_claim] theorem family_mean
    (reading : FirstOrderInterpretation typedEnvironment (.real .all) family)
    (parameters : Conjugate.Parameters) :
    HasRealIntegral (reading.kernel (typedOf parameters, ())) (fun sample => sample.val)
      (ambientMean (validOf parameters).val) := by
  rw [family_law reading parameters]
  exact HasRealIntegral.map Carrier.Stock.Real.realLift_measurable
    (Space.comap_map Subtype.val borel) (Conjugate.posterior_mean_integral parameters)

/-- The line in the prior-mean direction moves the prior mean alone. -/
@[trust_claim] theorem line_priorMean (parameters : Conjugate.Parameters) :
    euclidean.line (validOf parameters).val priorMeanDirection =
      fun step =>
        (validOf (RePPL.Distributions.Normal.Sensitivity.atPriorMean parameters
          (line (Conjugate.priorMean parameters) one step))).val := by
  funext step
  show ((Carrier.Stock.Real.realLift (line _ zero step),
        Carrier.Stock.Real.realLift (line _ one step)),
      (Carrier.Stock.Real.realLift (line _ zero step),
        Carrier.Stock.Real.realLift (line _ zero step))) = _
  simp only [line, zero_mul, add_zero]
  rfl

/-- The delivered estimator, read in the prior-mean direction at a valid tuple,
has tangent mean `v/(v₀+v)`: the slope `mean_sensitivity` states for the
delivered posterior mean. -/
@[trust_claim] theorem sensitivity_exact (parameters : Conjugate.Parameters)
    (estimator : FirstOrderInterpretation tupleEncoding.estimatorContext pair_type
      sensitivity.exhibit) :
    HasRealIntegral ((estimator).kernel (priorMeanDirection, typedOf parameters, ()))
      (fun pair => pair.2.val) (slopeDelivered.eval (typedOf parameters, ())).val := by
  have along := sensitivity.law.hasDirectionalDerivative ambientMean (fun next => by
      rw [law_target_reading_apply sensitivity (law_meaning sensitivity) next]
      exact family_mean _ (conjugateOf next)) (validOf parameters) priorMeanDirection
  have closed := hasDirectionalDerivative_line.mpr (mean_sensitivity parameters)
  have slope : sensitivity.jet.derivative (validOf parameters) priorMeanDirection =
      (slopeDelivered.eval (typedOf parameters, ())).val := by
    unfold HasDirectionalDerivative at along closed
    rw [line_priorMean] at along
    simp only [meanDelivered_eval] at closed
    exact HasDerivative.unique along closed
  obtain ⟨chosen, laws⟩ := sensitivity.realization
  have same : (chosen).kernel = (estimator).kernel := rfl
  have law : (chosen).kernel (priorMeanDirection, typedOf parameters, ()) =
      sensitivity.witness (validOf parameters) priorMeanDirection :=
    laws (validOf parameters) priorMeanDirection
  rw [← same, law, ← slope]
  exact (sensitivity.estimates (validOf parameters) priorMeanDirection).tangentMean

end Examples.Studies.ConjugateGaussian.Sensitivity
