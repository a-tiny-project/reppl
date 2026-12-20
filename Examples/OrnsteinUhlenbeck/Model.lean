module

public import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Normal.Polar.Family.Kernel
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Derive
public import RePPL.Weighted
import RePPL.Choir.Deliver
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.OrnsteinUhlenbeck

open RePPL RePPL.Ch
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)

ch def evolve (h : ℝ>0) (ticks : List Unit) ⊢ Prob ℝ := do
  let mut x ← gaussian (0, 1)
  for _t in ticks do
    x ← gaussian ((1 - toReal h) * x, h + h)
  return x

ch def scored (h : ℝ>0) (ticks : List Unit) ⊢ Measure ℝ := do
  let x ← evolve h ticks
  score (toNNReal x²)
  return x

request sampler : WeightedSampler scored := derive

#deliver draw := sampler.exhibit

end Examples.OrnsteinUhlenbeck
