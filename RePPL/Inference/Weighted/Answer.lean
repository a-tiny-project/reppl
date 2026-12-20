module
public import RePPL.Api
import RePPL.Inference.Core.RequestMetadata

public import RePPL.Inference.Exact.Tools
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Weighted.Request
public import RePPL.Inference.Density.SFiniteReference
public import RePPL.Ch.Carrier.Stock.Real
public import Probability.Inference.Population
meta import Trust.Claim

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Answer

export RePPL.Inference.Density.SFiniteReference (SFiniteReference SFiniteKernel lebesgue)

open Probability.Measure Probability.Inference
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space

variable {α : Type} {source : Space α} {context : Ctx} {current : Ty}
  {environment : FirstOrderContext context}

section Shared

variable (source environment) (currentType : FirstOrder current) (encode : α → Env base context)
  (measurable : MeasurableMap source environment.space encode)

/-- A properly weighted sampler for a target program: at every parameter,
its weighted draws are properly weighted for the target's unnormalized measure.

The delivered exhibit is a probability program returning a result and a
nonnegative weight. Its mathematical witness is a kernel of such pairs. For
each parameter, the expectation of weight times any measurable nonnegative
observable equals that observable's integral against the target measure,
including its unnormalized scale.

`environment` and `currentType` give first-order measurable carriers for the
free variables and result. `encode` measurably maps parameters from `source`
to environments, as certified by `measurable`. `familyView` reads the target's
quasi-Borel law on those carriers at the encoded parameters. The answer proves
that the target denotes a law, that its witness satisfies this weighting
relation, and that the delivered program has a safe first-order interpretation
whose kernel is that witness. These are semantic obligations, not a theorem
about the native floating-point implementation. -/
abbrev ChurchWeightedSamplerAnswer {grade : Grade} (target : Code context grade current) :=
  Core.Law.LawAnswer
    ((Weighted.Request.weightedSamplerRequest
        (churchWeightedFamily source environment currentType encode measurable)).pullback
      (familyView source environment currentType encode measurable))
    target

end Shared

namespace Encoded

variable (source environment) (currentType : FirstOrder current)

/-- Encoded `Answer` type alias behind `WeightedSampler target` (at particle
count 1): wraps `Requests.Law.weightedSamplerAt` over `Encoding source environment`,
delivering normalized `Prob` code returning `(x, w)` whose expected weighted
point mass equals `target`'s unnormalized `Measure` law at every encoded
parameter.

Discharges safe denotation of `target`, safe `Prob` denotation of the delivered
weighted code, and exact proper weighting including absolute scale and zero
mass (without requiring a first-order witness on the result type). Produced by
rules such as `importance`, `weightedBind`, and `exactBlockWeighted`, and lifted
to particle populations by `populationOfWeighted` and `smc`.

Surface users write `request s : WeightedSampler target := ...` rather than
naming `source`, `environment`, and `encoding` explicitly. -/
@[api requests]
abbrev WeightedSamplerAnswer {grade : Grade} (target : Code context grade current)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    (RePPL.Inference.Exact.Law.weightedSamplerAt (lawEncoding encoding.measurable) current)
    target

end Encoded

end RePPL.Inference.Weighted.Answer


namespace RePPL.Inference.Exact.Parameters

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Encoded (LawEncoding)

variable {X : Core.Law.QSpace} {context : Ctx} {ty : Ty} {grade : Grade}

abbrev WeightedAnswer (target : Code context grade ty) (encoding : LawEncoding X context) :=
  Core.Law.LawAnswer
    (Law.weightedSamplerAt encoding.encode ty) target

end RePPL.Inference.Exact.Parameters
