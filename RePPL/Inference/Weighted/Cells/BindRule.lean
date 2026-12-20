module

public import RePPL.Api
import RePPL.Inference.Core.Decompose.Registry
meta import RePPL.Inference.Core.Decompose.Registry
import RePPL.Inference.Weighted.Precheck
public meta import RePPL.Inference.Weighted.Precheck
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Density.Bind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Cells.BindRule

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open RePPL.Inference.Exact.Encoded.Retained RePPL.Inference.Exact.Plan
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Encoded
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section Weighted

variable {α : Type} {parameters : Space α} {context : Ctx}
  {environment : FirstOrderContext context} {encoding : Encoding parameters environment}

/-- Sequential composition rule for `WeightedSampler (Code.bind first
continuation)`. Runs a properly weighted sampler for `first` to obtain
`(x, w₁)`, runs a properly weighted sampler for `continuation` at `x` to obtain
`(y, w₂)`, and returns `(y, w₁ · w₂)`.

Produces two subrequest obligations: `initial : WeightedSampler first` and
`next : WeightedSampler continuation` at every original parameter and every
intermediate value `x` (extending the encoding via `FirstOrder current`,
inferred by `first_order`). Works for either `Prob` or `Measure` grades on both
steps and places no first-order restriction on `result`.

Use `apply_rule weightedBind` to open the two cases, or supply either answer
by name as in `apply_rule weightedBind (next := enumeratedBlock)`. -/
@[api rules, macro_inline, trust_claim] def weightedBind {firstGrade nextGrade : Grade} {current result : Ty}
    {first : Code context firstGrade current}
    {continuation : Code (current :: context) nextGrade result}
    (currentType : FirstOrder current := by first_order)
    (initial : Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment first encoding)
    (next : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Space.product parameters currentType.space)
      (FirstOrderContext.cons currentType environment) continuation
      (Encoding.extend currentType (inner := encoding))) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment
      (Code.bind first continuation) encoding where
  exhibit := Weighted.Compose.weightedBind initial.exhibit next.exhibit
  holds := (Weighted.Law.bindAt initial
    (Weighted.Law.reencode next
      (Weighted.Law.extend_covers currentType encoding))).holds

end Weighted

attribute [decompose bind weighted
  (precheck := RePPL.Inference.Core.Decompose.Precheck.scored)] weightedBind
attribute [decompose bind weighted (rank := 900)
  (precheck := RePPL.Inference.Weighted.Precheck.scoredBeyondFirstOrder)]
  RePPL.Inference.Weighted.Law.bindAt

end RePPL.Inference.Weighted.Cells.BindRule
