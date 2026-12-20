module

public import RePPL.Inference.Exact.Blocks.CertificateRewrite
public import RePPL.Inference.Exact.Blocks.SupportedDensity
public import RePPL.Inference.Exact.Distributions.NormalDelivery
public import RePPL.Inference.Exact.Enumerate.Call
public import RePPL.Inference.Exact.Enumerate.Compact.Sort
public import RePPL.Inference.Exact.Enumerate.Invariant.Rational
public import RePPL.Inference.Exact.Enumerate.Sharing
public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.Exact.Forms.Qualifications
public import RePPL.Inference.Exact.Integral.Call
public import RePPL.Inference.Exact.Integral.Score
public import RePPL.Inference.Exact.Inner
public import RePPL.Inference.Exact.Inner.Positive
public import RePPL.Inference.Exact.Inner.Readiness
public import RePPL.Inference.Exact.Inner.ThresholdCondition
public import RePPL.Inference.Exact.Integral.Bind
public import RePPL.Inference.Exact.Integration.Categorical.Sound
public import RePPL.Inference.Exact.MassOne
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Plan.Rewrite
public import RePPL.Inference.Exact.Precompute
public import RePPL.Inference.Exact.Reading
public import RePPL.Inference.Exact.Reported
public import RePPL.Inference.Exact.Requests
public import RePPL.Inference.Exact.Rows
public import RePPL.Inference.Exact.Rows.Certificate
public import RePPL.Inference.Exact.Rows.Enumerate
public import RePPL.Inference.Exact.Sampling.LiteralBoolean
public import RePPL.Inference.Exact.Table

/-! # Exact inference

Consider a model with finitely many outcomes. We can sum their weights to
compute the total mass (`Mass`). If this mass is positive and finite, dividing
each weight by the total gives the probabilities of the normalized model.

`ExactSampler p` asks for a sampler with the same law as a probability program
`p`. For an unnormalized measure we can ask for a `NormalizedSampler`. We
supply the total mass as an extra argument to this sampler. Its guarantee
holds when we supply the correct, finite, positive mass.

We can also ask for an integral (`Integral`) or a density (`Density`). A
closed-form identity or a table of precomputed values can save us the cost of
enumerating the outcomes at each call. -/

@[expose] public section

namespace RePPL

export Inference.Exact (scoreResult integrateAfter precompute atCall)
export Inference.Exact.Plan (ExactSampler)
export Inference.Exact.Requests (Density Mass Integral)

namespace Inference.Requests
export Exact.Requests (Density Mass Integral)
export Exact.Plan (ExactSampler)
end Inference.Requests

end RePPL
