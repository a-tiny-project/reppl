module

public import RePPL
meta import RePPL

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Registration

open RePPL RePPL.Ch RePPL.Ch.Syntax.Type
open RePPL.Ch.Data (IndexedStore IndexSplit)

abbrev Pixel (n : Nat) : Ty := ty% {fixed : Fin [n], shifted : Fin [n], lit : 𝔹}

ch def model {n : Nat} (error : 𝕀) (pixels : List (Pixel n)) ⊢ Measure 𝔹 := do
  mem texture (k : Fin [n]) ← bernoulli (1/2)
  let shifted ← bernoulli (1/2)
  for pixel in pixels do
    let key := if shifted then pixel.shifted else pixel.fixed
    let predicted := texture key
    score (if predicted == pixel.lit then toNNReal (1 - toReal error) else toNNReal error)
  return shifted

request sampler {n : Nat} : WeightedSampler (model (n)) := derive

def implement {n : Nat} (store : IndexedStore [n] .bool) :
    ProgramRewrite (model (n)) := by
  refine ⟨?out, ?law⟩
  case law =>
    unfold model
    memo_store store

request usingStore {n : Nat} (store : IndexedStore [n] .bool) :
    WeightedSampler (model (n)) :=
  derive using ((implement store).answer (answer := by likelihood_weighting))

def textureIndex : IndexSplit [256] [9] [32] := by
  apply IndexSplit.residues <;> decide

def buckets : IndexedStore [256] .bool :=
  .blocks textureIndex (.association [32] .bool)

end Examples.Studies.Scenes.Registration
