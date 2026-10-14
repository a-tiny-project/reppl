import Problib.Inference.Generative
import RePPL.Ch.Finite.Threshold
import Problib.Inference.KnowledgeCompilation.Count.NNRat
import Trust.Claim

namespace RePPL.Ag.Reflection

open Problib.Probability
open RePPL.Ch
open RePPL.Ch.Finite

/-- An interval parameter supplies the two weights of a Boolean count. -/
def intervalWeights (probabilities : Nat → IntervalLiteral) :
    Problib.Inference.KnowledgeCompilation.Weights NNRat :=
  fun key => (IntervalLiteral.complement (probabilities key), (probabilities key).value)

/-- Each interval parameter has total counting weight one. -/
@[trust_claim] theorem intervalWeights_normalized (probabilities : Nat → IntervalLiteral) (key : Nat) :
    NNRat.semiring.additive.add (intervalWeights probabilities key).1
      (intervalWeights probabilities key).2 = NNRat.semiring.multiplicative.one := by
  change IntervalLiteral.complement (probabilities key) +
      (probabilities key).value = 1
  exact IntervalLiteral.complement_add (probabilities key)

end RePPL.Ag.Reflection
