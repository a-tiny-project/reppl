module
public meta import RePPL.Inference.Marginal.Marginalize.Linear
import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Inference.Marginal.Normal
public import RePPL.Inference.Marginal.Network.Place
import RePPL.Inference.Marginal.Marginalize.Facts
public meta import RePPL.Inference.Marginal.Marginalize.Facts

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize.Normal

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Distributions.Normal.Family (Stat)
open RePPL.Inference.Marginal.Distributions.Normal (varianceCell varianceLikelihood VObs)
open _root_.RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian gaussian_safe)
open RePPL.Inference.Marginal.Distributions.Normal.Weight (itemWeight)
open _root_.RePPL.Distributions.Prelude.Normal (normal)
open _root_.RePPL.Distributions.Normal.Likelihood (normalDensity)
open RePPL.Inference.Marginal.Distributions.Normal.Chain (normalStep normalStep_safe normalChain normalChain_flips)
open RePPL.Inference.Marginal.Frame.Call (call₁ call₂ call₃)
open RePPL.Inference.Marginal.Frame.Reading
open RePPL.Inference.Marginal.Linear (LinearAt)
open RePPL.Inference.Marginal.Frame.CallFacts (draws_call₁ draws_at₂)

open RePPL.Inference.Marginal.Normal

variable {Γ Δ : Ctx} {A₁ A₂ A₃ : Ty}

attribute [safe_rule] gaussian_safe

attribute [frame_fact]
  RePPL.Inference.Marginal.Normal.gaussian_draws RePPL.Inference.Marginal.Normal.normal_draws
  RePPL.Inference.Marginal.Normal.gaussian_chains RePPL.Inference.Marginal.Normal.normal_chains
  RePPL.Inference.Marginal.Normal.scores_item_read RePPL.Inference.Marginal.Normal.scores_read
  RePPL.Inference.Marginal.Distributions.Normal.varianceCell_absorbs
  RePPL.Inference.Marginal.Distributions.Normal.Chain.normalChain_flips

attribute [network_fact]
  RePPL.Inference.Marginal.Network.restates_row RePPL.Inference.Marginal.Network.scores_difference

end RePPL.Inference.Marginal.Marginalize.Normal
