import RePPL.Examples.Gaussian.Requests
import RePPL.Distributions.Normal.ADEV
import RePPL.Ag.Derive
import Trust.Claim

/-! The conjugate Gaussian's directional sensitivity, answered by the ADEV fold.

`sensitivity` asks the derivative of the posterior's expectation along every
line through every valid tuple, read into the family through `tupleEncoding`,
and `derive` answers it with no holes. It selects `adevPlanAt` by the request's
delivery, takes the encoding's line dual from instance search, rewrites
`family` to the posterior sampler by `family_conjugate`, cuts the sampler's
`gaussian` call at `posteriorCall`, and closes the line neighborhoods by the
shape of `ValidTuple`. The answer is continuous, so `sensitivity` is
`noncomputable`, and its estimator runs through `#run` or `#deliver`.

The posterior variance `v₀v/(v₀+v)` moves along both variance directions, so the
call cannot use the fixed-variance summary. `posteriorCall` is
`gaussianCallPositive` at the tuple's posterior argument. The argument divides
by the positive `v₀ + v`, and its variance is a positive by type, so the call
has no premise.

`sensitivity_exact` reads the delivered estimator in the prior-mean direction.
At every valid tuple its tangent has mean `v/(v₀+v)`, the slope that
`mean_sensitivity` states for the delivered posterior mean, by uniqueness of the
derivative along that line.
-/

set_option autoImplicit false

namespace RePPL.Examples.Gaussian

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous RePPL.Ag.Continuous.ADEV
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open RePPL.Distributions.Normal
open RePPL.Distributions.Normal.Polar.Family (gaussian)

/-- The posterior's argument over the typed tuple. -/
abbrev tupleArgument : [TypedTuple] ⊢ Polar.parameterType := posteriorArgument.subst tupleSite

@[trust_claim] theorem posterior_draw_site :
    posteriorGaussian.subst tupleSite = gaussian.subst (RePPL.Distributions.Normal.ADEV.callSubstitution tupleArgument) := by
  rw [posterior_site, Phrase.subst_comp, call_form_comp, closed_comp]

noncomputable def tupleEvidence :
    ValueEvidence typedEnvironment Polar.parameterOrder tupleArgument :=
  (ValueEvidence.build? _ _ tupleArgument).reconstruct (by repeat constructor)

noncomputable def tupleDualEvidence :
    ValueEvidence (dual_firstOrderContext typedEnvironment)
      (dual_firstOrder Polar.parameterOrder) (dualValue tupleArgument) :=
  (ValueEvidence.build? _ _ _).reconstruct (by repeat constructor)

/-- Two interpretations of equal programs have one kernel. -/
@[trust_claim] theorem same_kernel {first second : [TypedTuple] ⊢ Prob ℝ} (equal : first = second)
    (left : Interpretation typedEnvironment .real first)
    (right : Interpretation typedEnvironment .real second) : ⟦left⟧ = ⟦right⟧ := by
  subst equal
  exact Interpretation.unique left right

/-- The posterior sampler's call against the identity loss. The posterior
variance moves along the variance directions, so the call goes through
`gaussianCallPositive`. Every row of the argument is total, so it is admissible
everywhere. -/
@[church, trust_claim]
noncomputable def posteriorCall :
    Built typedEnvironment (.real : FirstOrder (ty% ℝ)) (posteriorGaussian.subst tupleSite)
      (Loss.identity [TypedTuple]) :=
  let positive := RePPL.Distributions.Normal.ADEV.gaussianCallPositive typedEnvironment
    tupleArgument tupleEvidence tupleDualEvidence (fun _ => True)
    (fun _ _ _ _ => by repeat' constructor)
  Built.ofRewrite (source := posteriorDrawMeaning) (target := positive.interpretation)
    (fun _ _ => trivial) (globally (pointwise (same_kernel posterior_draw_site _ _))) positive

/-- The derivative of the posterior's expectation along every line through
every valid tuple. -/
@[trust_claim] noncomputable def sensitivity : DirectionalAnswerAt tupleEncoding family := by
  derive

/-! ### The exact sensitivity -/

/-- The prior-mean direction: only the prior mean moves. -/
noncomputable def priorMeanDirection : Tuple.denote base := ((zero, one), (zero, zero))

/-- The posterior mean `(v₀·y + v·μ₀)/(v₀+v)` at every ambient tuple. -/
@[trust_claim] noncomputable def ambientMean (tuple : Tuple.denote base) : selection.Carrier :=
  div (add (mul tuple.2.1 tuple.1.1) (mul tuple.2.2 tuple.1.2)) (add tuple.2.1 tuple.2.2)

/-- The family's expectation at a valid tuple is the posterior mean. -/
@[trust_claim] theorem family_mean (parameters : Conjugate.Parameters) :
    HasRealIntegral (⟦familyMeaning⟧ (typedOf parameters, ())) (fun sample => sample)
      (ambientMean parameters.val) := by
  rw [family_law parameters]
  exact Conjugate.posterior_mean_integral parameters

/-- The line in the prior-mean direction moves the prior mean alone. -/
@[trust_claim] theorem line_priorMean (parameters : Conjugate.Parameters) :
    euclidean.line parameters.val priorMeanDirection = fun step =>
      (Sensitivity.atPriorMean parameters (line (Conjugate.priorMean parameters) one step)).val := by
  funext step
  show ((line _ zero step, line _ one step), (line _ zero step, line _ zero step)) = _
  simp only [line, zero_mul, add_zero]
  rfl

/-- The delivered estimator, read in the prior-mean direction at a valid tuple,
has tangent mean `v/(v₀+v)`: the slope `mean_sensitivity` states for the
delivered posterior mean. -/
@[trust_claim] theorem sensitivity_exact (parameters : Conjugate.Parameters)
    (estimator : Interpretation tupleEncoding.estimatorContext pair_type sensitivity.exhibit) :
    HasRealIntegral (⟦estimator⟧ (priorMeanDirection, typedOf parameters, ()))
      (fun pair => pair.2) (slopeDelivered.eval (typedOf parameters, ())) := by
  have along := sensitivity.law.hasDirectionalDerivative ambientMean
    (fun next => by
      rw [law_target_apply sensitivity familyMeaning next]
      exact family_mean next)
    parameters priorMeanDirection
  have closed := hasDirectionalDerivative_line.mpr (mean_sensitivity parameters)
  have slope : sensitivity.jet.derivative parameters priorMeanDirection =
      slopeDelivered.eval (typedOf parameters, ()) := by
    unfold HasDirectionalDerivative at along closed
    rw [line_priorMean] at along
    exact HasDerivative.unique along closed
  obtain ⟨chosen, laws⟩ := sensitivity.realization
  have same : ⟦chosen⟧ = ⟦estimator⟧ := Interpretation.unique chosen estimator
  have law : ⟦chosen⟧ (priorMeanDirection, typedOf parameters, ()) =
      sensitivity.witness parameters priorMeanDirection := laws parameters priorMeanDirection
  rw [← same, law, ← slope]
  exact (sensitivity.estimates parameters priorMeanDirection).tangentMean

end RePPL.Examples.Gaussian
