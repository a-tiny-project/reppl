module

public import Probability.Inference.Generative
public import RePPL.Ch.Carrier.Threshold
public import Probability.Inference.KnowledgeCompilation.Count.NNRat
meta import Trust.Claim

@[expose] public section

namespace RePPL.Inference.Circuits.IntervalWeights

open Probability.Discrete
open RePPL.Ch RePPL.Ch.Syntax.Type.Domain
open RePPL.Ch.Carrier.Threshold

/-- An interval parameter supplies the two weights of a Boolean count. -/
def intervalWeights (probabilities : Nat → RatIn .unitInterval) :
    Probability.Inference.KnowledgeCompilation.Weights NNRat :=
  fun key => (thresholdComplement (probabilities key), thresholdValue (probabilities key))

/-- Each interval parameter has total counting weight one. -/
@[trust_claim] theorem intervalWeights_normalized (probabilities : Nat → RatIn .unitInterval)
    (key : Nat) :
    NNRat.semiring.additive.add (intervalWeights probabilities key).1
        (intervalWeights probabilities key).2 = NNRat.semiring.multiplicative.one := by
  change thresholdComplement (probabilities key) + thresholdValue (probabilities key) = 1
  exact thresholdComplement_add (probabilities key)

end RePPL.Inference.Circuits.IntervalWeights
