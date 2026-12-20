module

public import RePPL
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.TopicModel

open RePPL RePPL.Ch
open RePPL.Inference.Marginal.Frame (Collapsed)
open RePPL.Inference.SMC.Loop RePPL.Inference.SMC.Population
open RePPL.Inference.Marginal.Distributions.DirichletCategorical
open RePPL.Inference.Marginal.Distributions.DirichletCategorical.Pick (pickDraw)

ch def model {topics vocabulary : Nat} (α : ℝ>0^[topics + 1]) (β : ℝ>0^[vocabulary + 1]) tokens := do
  mem proportions (document : ℕ) ← weightsDraw α
  mem words (topic : Fin [topics + 1]) ← weightsDraw β
  let assignment ← collect (document, word) in tokens do
    let topic ← pickDraw (proportions document)
    score (categoryLikelihood word (words topic))
    return topic
  return (assignment, words 0)

noncomputable abbrev collapsed {topics vocabulary : Nat} :
    Collapsed (model (topics) (vocabulary)) := by
  marginalize! proportions, words

noncomputable def readTables {topics vocabulary : Nat} :=
  (collapsed (topics := topics) (vocabulary := vocabulary)).withReadback (memoOnDemand _)

request sampler {topics vocabulary : Nat} :
    WeightedSampler (model (topics) (vocabulary)) := by
  apply readTables.weighted
  likelihood_weighting

request filter {topics vocabulary : Nat}
    (count : Nat) [NeZero count] (between : Resample.Policy count := Resample.adaptive count) :
    WeightedSampler (model (topics) (vocabulary)) (count := count) := by
  apply readTables.population
  apply_rule foldMPopulationAt (between := between) (extend := by likelihood_weighting)

end Examples.TopicModel
