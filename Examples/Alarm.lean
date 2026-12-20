module

public import RePPL.Inference.Exact.Sampling.RuntimeBoolean
public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.Derive.Command
public import RePPL.Ch.Surface
meta import RePPL.Inference.Derive.Command
public meta import RePPL.Inference.Exact.Enumerated

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Alarm

open RePPL.Ch RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.Exact.Blocks.ExactBlock RePPL.Inference.Exact.Requests

ch def prior : 𝕀 := 1/100

ch def hit : ℝ≥0 := 19/20

ch def falseAlarm : ℝ≥0 := 1/20

ch def flip p := do
  let u ← uniform
  return u < p

ch def model bias hitRate falseRate := do
  let fault ← flip bias
  score (if fault then hitRate else falseRate)
  return fault

ch def eventTest (fault : 𝔹) ⊢ ℝ≥0 := if fault then 1 else 0

request evidence : Mass model := derive

request faultExpectation : Integral model eventTest := derive

ch def alarm := model prior hit falseAlarm

ch def posterior := promote (normalizeOk alarm)

request parameterSampler : NormalizedSampler model := derive

request sampler : NormalizedSampler alarm := derive

end Examples.Alarm
