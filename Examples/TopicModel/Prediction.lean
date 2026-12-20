module

public import Examples.TopicModel
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.TopicModel

open RePPL RePPL.Ch RePPL.Inference
open Core (ProgramRewrite)
open Exact (scoreResult)
open Marginal.Distributions.DirichletCategorical

variable {topics vocabulary : Nat}

ch def wordChance {topics vocabulary : Nat} (host word : Fin (vocabulary + 1))
    (result : List (Fin [topics + 1]) × ℝ>0^[vocabulary + 1]) ⊢ ℝ≥0 :=
  categoryLikelihood word result.2

noncomputable def integrateWords (word : Fin (vocabulary + 1)) :
    ProgramRewrite (scoreResult (model (topics) (vocabulary)) (wordChance word)) := by
  apply collapsed.predict
  absorb_entry (weightsCell vocabulary) using weightsCell_absorbs

@[safe_rule] theorem model_safe :
    Meaning.Safe (model (topics) (vocabulary)) Probability.Measure.Set.univ :=
  collapsed.sourceSafe

request forecast (word : Fin (vocabulary + 1)) :
    WeightedSampler (scoreResult (model (topics) (vocabulary)) (wordChance word)) := by
  apply (integrateWords word).answer
  · safe
  likelihood_weighting

end Examples.TopicModel
