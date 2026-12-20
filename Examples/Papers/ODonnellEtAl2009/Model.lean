module

public import Examples.Domains.Cognition.Grammar.PCFG
public import RePPL.Distributions.Gamma.Code
public import RePPL.Inference.Derive.Production
meta import RePPL.Ch.Surface.Notation
meta import RePPL.Inference.Derive.Production

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.ODonnellEtAl2009.Model

open RePPL

open RePPL.Ch Examples.Domains.Cognition.Grammar.PCFG
open Examples.Domains.Cognition.Grammar.PCFG.Symbol Examples.Domains.Cognition.Grammar.PCFG.Production

ch def grammar (theta : ℝ≥0^[14]) ⊢ List Production :=
  [production 0 [word 0] theta[0],
   production 0 [word 1] theta[1],
   production 1 [word 2] theta[2],
   production 1 [word 3] theta[3],
   production 1 [word 4] theta[4],
   production 2 [word 5] theta[5],
   production 2 [word 6] theta[6],
   production 2 [word 7] theta[7],
   production 3 [word 8] theta[8],
   production 4 [call 3] theta[9],
   production 5 [call 0, call 1] theta[10],
   production 6 [call 2, call 4] theta[11],
   production 6 [call 2, call 5] theta[12],
   production 7 [call 5, call 6] theta[13]]

ch def pcfg (theta : ℝ≥0^[14]) ⊢ Measure (List ℕ × List ℕ) :=
  derivation (grammar theta) 7

ch def mdpcfg (concentrations : ℝ>0^[14]) (items : List Unit) ⊢
    Measure (List (List ℕ × List ℕ)) := do
  let draws ← vmap concentrations fun (alpha : ℝ>0) => Distributions.Gamma.Code.gamma alpha 1
  let theta : ℝ≥0^[14] := ⟨(lane : Fin [14]) ↦ toNNReal draws[lane]⟩
  let mut sentences : List (List ℕ × List ℕ) := []
  for unused in items do
    let sentence ← pcfg theta
    sentences := sentence :: sentences
  return sentences

end Examples.Papers.ODonnellEtAl2009.Model
