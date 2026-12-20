module

public import Examples.Linkage.Plans
public import RePPL.Inference.Exact.Integral.Call
meta import RePPL.Derive
meta import RePPL.Ch.Surface
import RePPL.Choir.Deliver

@[expose] public section

set_option autoImplicit false

namespace Examples.Linkage.Prior

open RePPL RePPL.Ch RePPL.Inference
open Core (ProgramRewrite)
open Weighted.Request (WeightedSampler)
open Exact (scoreResult integrateAfter atCall)
open Plans

ch def model (prior : 𝕀) ⊢ Measure (𝔹 × String × String) := do
  let same ← Examples.Linkage.flip prior
  block same

noncomputable def integrated : ProgramRewrite (scoreResult model firstSmyth) :=
  integrateAfter (atCall givenSame)

noncomputable def specialized : ProgramRewrite (scoreResult model firstSmyth) :=
  integrateAfter (atCall byDecision)

request dynamic : WeightedSampler (scoreResult model firstSmyth) := derive using integrated

request lookup : WeightedSampler (scoreResult model firstSmyth) := derive using specialized

#deliver sumNames := dynamic
#deliver pickScore := lookup

end Examples.Linkage.Prior
