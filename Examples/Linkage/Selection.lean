module

public import Examples.Linkage.Comparison
public import RePPL.Choir.Deliver.Answer
public import RePPL.Choir.Exact.Weights
meta import RePPL.Derive

@[expose] public section

set_option autoImplicit false

namespace Examples.Linkage.Selection

open RePPL RePPL.Ch RePPL.Inference
open Exact.Blocks.ExactBlock (weightedBind)
open Exact.Enumerated (enumeratedBlock)
open Plans

abbrev Estimate := Weighted.Request.WeightedSampler (Exact.scoreResult linkage firstSmyth)

request draw : Estimate :=
  derive using (weightedBind (initial := sample))

request conditional : Estimate :=
  derive using (weightedBind (initial := inference))

request allNames : Estimate :=
  derive using (weightedBind (initial := enumerate))

request total : Estimate :=
  derive using enumeratedBlock

def alternatives : List (String × Estimate) := [
  ("sample", draw.executable),
  ("block", conditional.executable),
  ("all", allNames.executable),
  ("integrate", forecast.executable),
  ("lookup", cached.executable),
  ("total", total.executable)]

def reuseChoices := alternatives.filter fun (name, _) => name == "sample" || name == "lookup"

def readings := Choir.Exact.measureWeights reuseChoices

def estimateCost (count : Nat) (name : String) (stats : Ch.Exact.Moments) : Nat :=
  let setup := if name == "lookup" then 100 else 0
  setup + count * stats.calls 64

def forEstimates (count : Nat) :=
  readings.choose (estimateCost count)

def fourEstimates := Choir.winner (forEstimates 4)

def preferred := fourEstimates.2

#deliver selected := preferred

end Examples.Linkage.Selection
