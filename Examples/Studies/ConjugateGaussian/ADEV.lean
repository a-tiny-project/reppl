module
public import RePPL.Inference.ADEV.Summary
public import RePPL.Inference.ADEV.Dual.Line
public import RePPL.Inference.ADEV.Sound
public import RePPL.Ch.Syntax.Binding.Call

public import Examples.Studies.ConjugateGaussian.Requests
public import RePPL.Inference.ADEV.Distributions.Normal
import RePPL.Inference.Derive.ADEV
meta import Trust.Claim

@[expose] public section

/-! The conjugate Gaussian's directional sensitivity, answered by the ADEV fold.

`sensitivity` asks the derivative of the posterior's expectation along every
line through every valid tuple, read into the family through `tupleEncoding`,
and `derive` answers it with no holes. It selects `adevPlanAt` by the request's
delivery, takes the encoding's line dual from instance search, rewrites
`family` to the posterior sampler by `family_conjugate`, opens the posterior to
its model at the library's registered Gaussian safety and likelihood ceiling,
cuts the sampler's `gaussian` call at `posteriorCall`, and closes the line
neighborhoods by the shape of `ValidTuple`. The answer is continuous, so `sensitivity` is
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

namespace Examples.Studies.ConjugateGaussian.ADEV

open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

open Examples.Studies.ConjugateGaussian.Model Examples.Studies.ConjugateGaussian.Conjugacy Examples.Studies.ConjugateGaussian.Requests
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Inference.ADEV.Requests.Parameters RePPL.Inference.ADEV.Dual.Line RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Plan RePPL.Inference.ADEV.Rules
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Distributions.Normal
open Polar.Family.Kernel (gaussian)

/-- The posterior's argument over the typed tuple. -/
abbrev tupleArgument : [TypedTuple] ⊢ Polar.Proposal.parameterType :=
  posteriorArgument.subst tupleSite

@[trust_claim] theorem posterior_draw_site :
    posteriorGaussian.subst tupleSite =
      (ch% gaussian tupleArgument : Code [TypedTuple] .prob (.real .all)) := by
  rw [posterior_site]
  show (gaussian.call (Assignment.cons posteriorArgument Assignment.nil)).subst tupleSite =
    gaussian.call (Assignment.cons tupleArgument Assignment.nil)
  rw [Phrase.call_subst, Assignment.subst_cons, Assignment.subst_nil]

noncomputable def tupleEvidence :
    ValueEvidence typedEnvironment Polar.Proposal.parameterOrder tupleArgument :=
  (ValueEvidence.build? _ _ tupleArgument).reconstruct (by repeat constructor)

/-- The encoding's line dual: the identity's on the means, the positive's on
each variance. -/
noncomputable instance : tupleEncoding.HasLineDual :=
  ⟨ParameterEncoding.LineDual.restrict (ParameterEncoding.LineDual.product
    (RePPL.Inference.ADEV.Sound.identityLineDual _ _)
    (ParameterEncoding.LineDual.product positiveLineDual positiveLineDual))⟩

noncomputable def tupleDualEvidence :
    ValueEvidence (dual_firstOrderContext typedEnvironment)
      (dual_firstOrder Polar.Proposal.parameterOrder) (dualValue tupleArgument) :=
  (ValueEvidence.build? _ _ _).reconstruct (by repeat constructor)

/-- The posterior sampler's call against the identity loss. The posterior
variance moves along the variance directions, so the call goes through
`gaussianCallPositive`. Every row of the argument is total, so it is admissible
everywhere. -/
@[church, trust_claim]
noncomputable def posteriorCall :
    Built typedEnvironment (.real .all : FirstOrder (ty% ℝ)) (posteriorGaussian.subst tupleSite)
      (Loss.identity [TypedTuple]) := by
  rw [posterior_draw_site]
  exact RePPL.Inference.ADEV.Distributions.Normal.gaussianCallPositive typedEnvironment tupleArgument
    tupleEvidence tupleDualEvidence (fun _ => True) (fun _ _ _ _ => by repeat' constructor)

/-- The derivative of the posterior's expectation along every line through
every valid tuple. -/
@[trust_claim] noncomputable def sensitivity : DirectionalAnswerAt tupleEncoding family := by
  derive

end Examples.Studies.ConjugateGaussian.ADEV
