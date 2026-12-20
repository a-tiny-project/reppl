module

public import RePPL.Inference.Density.Densities.Categorical
public import RePPL.Distributions.Categorical.Runtime.Call
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! The density of the runtime categorical against the stock reference of `ℕ`.

`runtimeCallStockCertificate` is `atomsCertificate` at the runtime categorical
`call weights`, over a list of weights of any length, registered under
`@[church]` so `derive` finds it at the draw. It is apart from
`Densities.Categorical` because importing the runtime call gives the surface
`categorical` its list reading, and the prelude's categorical keeps one. -/

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Categorical.Runtime

open Probability.Measure
open Ch Ch.Syntax.Core Ch.Syntax.Countable Ch.Carrier.Base Ch.Carrier.Space
open RePPL.Inference.Density.Densities.Categorical (atomsCertificate natStock_counts)

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The density of the runtime categorical `call weights` against the stock
reference of `ℕ`, at every encoded point: its mass at each position. The
weights are a list of any length. -/
@[church, trust_claim]
noncomputable def runtimeCallStockCertificate
    {weights : context ⊢ RePPL.Distributions.Categorical.Runtime.Code.Weights}
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment .nat
      (RePPL.Distributions.Categorical.Runtime.Call.call weights))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (Carrier.Stock.Discrete.discrete Enumeration.nat).measure) :=
  atomsCertificate id (fun _ _ same => same) _ natStock_counts

end RePPL.Inference.Density.Densities.Categorical.Runtime
