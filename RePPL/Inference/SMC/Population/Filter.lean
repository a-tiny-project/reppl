module

public import RePPL.Inference.SMC.Population.Fold
public import RePPL.Inference.SMC.Population.Bind
public import RePPL.Inference.SMC.Population.Resample

@[expose] public section

set_option autoImplicit false

/-! # A particle filter

A population for a loop's start and a weighted sampler of its step, at every
row and state beside the encoded environments, answer the loop
(`filterAt`). At each row the program resamples when the effective sample
size is below a threshold and then runs the sampler on every lane. It is the
fold (`Fold.foldAt`) of one step: the adaptive resampler, a step for the
kernel that returns its input (`Resample.whenStepAt`), before the sampler's
step (`Bind.stepAt`). No type is restricted.
-/

namespace RePPL.Inference.SMC.Population.Filter

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types
open SMC.Population.Law (weightedPopulationAt)
open Weighted.Law (extendEncoding)

variable {context : Ctx} {row state : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {count : Nat} [NeZero count] {grade : Grade}

/-- A population for a loop's start and a weighted sampler of its step answer
the loop: at each row, resample when the effective sample size is below
`threshold`, then run the sampler on every lane. -/
@[macro_inline] def filterAt {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state} {rows : Val context (.list row)}
    (threshold : Probability.Discrete.NNRat) (rowsSafe : Safe rows Measure.Set.univ)
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode state count) initial)
    (extend : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (extendEncoding row (extendEncoding state encode)) state)
      step) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode state count) (Code.foldM initial step rows) :=
  Fold.foldAt rowsSafe population
    (Step.ready (Resample.whenStepAt count threshold)
      (Bind.stepAt count (Weighted.Law.swapAt extend)))

end RePPL.Inference.SMC.Population.Filter
