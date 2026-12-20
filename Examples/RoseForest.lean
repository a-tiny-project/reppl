module
import RePPL.Inference.Density.Template

public import RePPL.Ch.Surface
public import RePPL.Inference.Derive
public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.SMC.Prefixes
meta import Trust.Claim
meta import RePPL.Inference.Derive
meta import RePPL.Inference.SMC.Prefixes

set_option reppl.derive.production true

@[expose] public section

namespace Examples.RoseForest

open scoped RePPL

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Inference.Core.Agreement RePPL.Inference.Core.Algebra RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.SMC RePPL.Inference.Weighted.Request

ch data mutual
  Rose (α : Ty) where
    | rose : α → Forest α → Rose α
  Forest (α : Ty) where
    | done : Forest α
    | more : Rose α → Forest α → Forest α
end

open Examples.RoseForest.Rose Examples.RoseForest.Forest

ch def half : 𝕀 := 1/2

ch def prior (n : ℕ) ⊢ Prob (Unit ⊕ Rose 𝔹) :=
  attemptWithin 4 (Rose 𝔹) n fun
  | Rose s => do
    let u ← uniform
    return layer (rose (u < half) s)
  | Forest s =>
    if s == 0 then pure (layer done)
    else do
      let u ← uniform
      return (if u < half then layer done else layer (more (s - 1) (s - 1)))

ch def likelihood (wanted : 𝔹) (sample : Unit ⊕ Rose 𝔹) ⊢ ℝ≥0 :=
  match sample with
  | inl _exhausted => 0
  | inr tree => fold (Forest := ℝ≥0) tree fun
    | rose label forest =>
      (if label then (if wanted then 3/4 else 1/4) else (if wanted then 1/4 else 3/4)) * forest
    | done => 1
    | more first rest => first * rest

ch def allTrue (sample : Unit ⊕ Rose 𝔹) ⊢ 𝔹 :=
  match sample with
  | inl _exhausted => false
  | inr tree => fold (Forest := 𝔹) tree fun
    | rose label forest => if label then forest else false
    | done => true
    | more first rest => if first then rest else false

ch def model (settings : ℕ × 𝔹) ⊢ Measure 𝔹 := do
  let sample ← prior settings.1
  score (likelihood settings.2 sample)
  return (allTrue sample)

@[trust_claim] noncomputable def inference : WeightedSampler model := by
  apply_rule RePPL.Inference.Exact.Blocks.ExactBlock.weightedBind
    (initial := Prefixes.unitWeighted)
    (next := RePPL.Inference.Exact.Blocks.ExactBlock.weightedBind
      (initial := Prefixes.scoreWeightedSource)
      (next := Prefixes.unitWeighted))

end Examples.RoseForest
