module

import Trust.Testing.GuardMsgs

import RePPL.Inference.Derive
import RePPL.Inference.Derive.ADEV
import RePPL.Inference.ADEV.Expose
public import RePPL.Ch.Surface.Notation

@[expose] public section

/-! How sensitive is the posterior probability of a fault to its prior
probability `p`? Suppose an alarm rings with probability `h` given a fault and
`f` otherwise. The probability that it rings is `m = (1 - p)·f + p·h`. For `0
< p < 1` and `m > 0`, the probability of a fault given the alarm is `p·h / m`
and its derivative with respect to `p` is `h·f / m²`.

`posteriorModel` samples the fault given the alarm. `faultProbability` returns
its indicator. We ask for an estimator of the mean of this indicator and its
derivative. The example below shows which premises remain after `derive`
constructs the estimator. -/

set_option autoImplicit false

namespace Examples.Studies.AlarmDerivative

open RePPL RePPL.Ch RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Carrier.Base RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.ADEV RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.ADEV.Requests.Directional
open Probability.Discrete Probability.Real.Construction.Dedekind

ch def fault (p : ℝ) ⊢ Prob 𝔹 := do
  let draw ← uniform
  return toReal draw < p

section Model

variable (hit falseAlarm : RatIn .nonneg)

ch def priorModel (p : ℝ) ⊢ Measure 𝔹 := do
  let faulty ← fault
  score (if faulty then hit else falseAlarm)
  return faulty

ch def posteriorModel (p : ℝ) ⊢ Prob 𝔹 := promote (normalizeOk (priorModel hit falseAlarm))

/-- The posterior probability of a fault, as the mean of its indicator. -/
ch def faultProbability (p : ℝ) ⊢ Prob ℝ := do
  let faulty ← posteriorModel hit falseAlarm
  return (if faulty then 1 else 0)

end Model

/-- Priors strictly between zero and one. -/
def interior (p : base.Refined .all) : Prop := lt zero p.val ∧ lt zero (sub one p.val)

/--
error: unsolved goals
case snd
hit falseAlarm : nonneg.RatIn
⊢ Inference.ADEV.Rules.AlongRelated [ty% 𝔹, ⋯, ⋯] (fun input => ⋯.domain ⋯) fun curve dualInput =>
    Inference.ADEV.Rules.BindIntegrable ⋯ ⋯ ⋯ ⋯ ⋯ curve dualInput

case snd.snd.snd
hit falseAlarm : nonneg.RatIn
⊢ Inference.ADEV.Rules.AlongRelated [ty% ℝ] (⋯.toLossData Probability.Analysis.Real.Side.two).domain fun curve x =>
    Inference.ADEV.Rules.Phantom.PhantomAdmissible ⋯ ⋯ ⋯ ⋯ ⋯ ⋯ curve

case snd
hit falseAlarm : nonneg.RatIn
⊢ Inference.ADEV.Rules.AlongRelated [ty% ℝ] (⋯.toLossData Probability.Analysis.Real.Side.two).domain fun curve dualInput =>
    Inference.ADEV.Rules.BindIntegrable ⋯ ⋯ ⋯ ⋯ ⋯ curve dualInput

case snd
hit falseAlarm : nonneg.RatIn
⊢ Inference.ADEV.Rules.Normalize.NormalizeMass ⋯ (⋯.toLossData Probability.Analysis.Real.Side.two).domain
    Probability.Analysis.Real.Side.two

case snd
hit falseAlarm : nonneg.RatIn
⊢ Inference.ADEV.Rules.AlongRelated [ty% ℝ] (Inference.ADEV.Sound.validDomain interior) fun curve dualInput =>
    Inference.ADEV.Rules.BindIntegrable ⋯ ⋯ ⋯ ⋯ ⋯ curve dualInput

case snd
hit falseAlarm : nonneg.RatIn
⊢ ∀ (point : { point // ⋯ }), DirectionalNeighborhood Euclidean.real interior point.val
-/
#guard_msgs_reset (whitespace := lax) in
set_option pp.deepTerms.threshold 2 in
/-- `derive` uses the phantom rule for the draw of the fault and the rules for
scoring, binding and normalization. The remaining goals concern the finite
support of the laws at each bind, the position of the threshold in the unit
interval, the bounds on the normalizing constant and the existence of a
neighborhood in each direction inside the interval. -/
noncomputable example (hit falseAlarm : RatIn .nonneg) :
    DirectionalAnswer .real interior (faultProbability hit falseAlarm) := by
  derive

end Examples.Studies.AlarmDerivative
