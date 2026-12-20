module

public import Probability.Inference.KnowledgeCompilation.Count.NNRat
public import Probability.Inference.Generative
public import RePPL.Ch.Carrier.Threshold
meta import Trust.Claim

@[expose] public section

namespace RePPL.Inference.Circuits.Weight

open Probability.Inference.KnowledgeCompilation
open Probability.Discrete
open RePPL.Ch RePPL.Ch.Syntax.Type.Domain
open RePPL.Ch.Carrier.Threshold

abbrev Probabilities := Nat → RatIn .unitInterval

def Probabilities.weights (probabilities : Probabilities) : Weights NNRat :=
  fun key => (thresholdComplement (probabilities key), thresholdValue (probabilities key))

@[trust_claim] theorem Probabilities.normalized (probabilities : Probabilities) :
    Probability.Inference.KnowledgeCompilation.Normalized probabilities.weights :=
  fun key => thresholdComplement_add (probabilities key)

end RePPL.Inference.Circuits.Weight
