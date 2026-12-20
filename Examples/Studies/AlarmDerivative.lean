module

import Trust.Testing.GuardMsgs

import RePPL.Inference.Derive
import RePPL.Inference.Derive.ADEV
import RePPL.Inference.ADEV.Expose
public import RePPL.Ch.Surface.Notation

@[expose] public section

/-! The alarm with a real prior, and the derivative of its posterior.

A fault has prior `p`, and an alarm rings with probability `hit` given a fault
and `falseAlarm` otherwise. `posteriorModel` is the law of the fault given the
alarm, and `faultProbability` returns its indicator, whose mean is the
posterior probability of a fault. The request asks for that mean and its
derivative in `p` at every prior strictly between zero and one.

AlarmDerivative/Derivative.lean states the posterior probability `p·h / m` and its
derivative `h·f / m²`, where `m = (1 - p)·f + p·h`.
Tests/Examples/Studies/AlarmDerivative/Derivative closes by hand what `derive` leaves
below, and shows the derived estimator's means are those two values.
-/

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
/-- The derivative request. `derive` folds the program through the phantom rule
at the fault's draw, the score and bind rules, and normalize's route, and
leaves side conditions none of which is a derivative: each bind's laws as
finitely many point masses, the draw's boundary inside the unit interval,
normalize's mass away from its clamps, and lines through the interval staying
in it. A general rule discharging these conditions through `normalize` would
allow this to become `request derivative … := derive`. -/
noncomputable example (hit falseAlarm : RatIn .nonneg) :
    DirectionalAnswer .real interior (faultProbability hit falseAlarm) := by
  derive

end Examples.Studies.AlarmDerivative
