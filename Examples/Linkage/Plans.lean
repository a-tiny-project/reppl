module

public import Examples.Linkage
public import RePPL.Inference.Exact.Precompute
public import RePPL.Inference.Weighted.Combinators
public import RePPL.Inference.Weighted.Observable
public import RePPL.Derive
meta import RePPL.Inference.Weighted.Combinators
meta import RePPL.Derive
import RePPL.Choir.Deliver

@[expose] public section

set_option autoImplicit false

namespace Examples.Linkage.Plans

open RePPL RePPL.Ch RePPL.Inference
open Core (ProgramRewrite)
open Weighted.Request (WeightedSampler)
open Exact (scoreResult integrateAfter precompute)
open Exact.Requests (Integral)
open Exact.Enumerated (enumeratedBlock enumeratedExpectationAt)

request sample : WeightedSampler linkage := derive

request enumerate : WeightedSampler linkage :=
  derive using enumeratedBlock

ch def firstSmyth (record : 𝔹 × String × String) ⊢ ℝ≥0 :=
  if record.2.1 == "Smyth" then 1 else 0

request givenSame : Integral block firstSmyth :=
  derive using enumeratedExpectationAt

noncomputable def integrateNames : ProgramRewrite (scoreResult linkage firstSmyth) :=
  integrateAfter givenSame

request forecast : WeightedSampler (scoreResult linkage firstSmyth) :=
  derive using integrateNames

noncomputable def byDecision : Integral block firstSmyth :=
  precompute givenSame

noncomputable def lookupWeight : ProgramRewrite (scoreResult linkage firstSmyth) :=
  integrateAfter byDecision

request cached : WeightedSampler (scoreResult linkage firstSmyth) :=
  derive using lookupWeight

#deliver sampled := sample
#deliver enumerated := enumerate
#deliver projected := forecast
#deliver precomputed := cached

end Examples.Linkage.Plans
