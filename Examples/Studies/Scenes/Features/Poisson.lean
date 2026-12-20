module

public import RePPL
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Features.Poisson

open RePPL RePPL.Ch

ch def importanceRatio (rate : ℝ>0) (n : Count) : ℝ≥0 :=
  let product := n.repeat (fun (s : ℝ>0 × ℝ>0) => (s.1 + 1, s.2 * (2 * rate / s.1)))
    ((1 : ℝ>0), (1 : ℝ>0))
  toNNReal (2 * exp (-(toReal rate)) * product.2)

@[reducible] ch def births (rate : ℝ>0) ⊢ Measure Count :=
  fix ([] : Count) fun n again => do
    let stop ← bernoulli (1/2)
    if stop then
      score (importanceRatio rate n)
      return n
    else force (again (() :: n))

request sampler : WeightedSampler births := derive

#deliver weighted := sampler

@[safe_rule] theorem weighted_safe : Meaning.Safe weighted Probability.Measure.Set.univ :=
  sampler.realization.1

ch def count (rate : ℝ>0) ⊢ Measure Count := do
  let (n, w) ← weighted rate
  score w
  return n

end Examples.Studies.Scenes.Features.Poisson
