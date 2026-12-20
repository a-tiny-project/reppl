module

public import RePPL.Inference.ADEV.Reverse.Unzip
meta import Trust.Claim

@[expose] public section

/-! Unbiased reverse-mode gradient delivery (`adevReverse`) on stochastic ADEV
programs via `Unzip` and `Staged.gradientOfStaged`, plus full-derivative
promotion via `Request.unbiasedOfLine`. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Staging
open RePPL.Inference.ADEV.Reverse.Staged
open RePPL.Inference.ADEV.Reverse.Unzip

/-- Line-unbiased reverse-mode gradient answer for an unweighted stochastic
`CodeSplit` (e.g., reparameterized Gaussian ELBO) of a sound ADEV build. -/
@[trust_claim] noncomputable def adevReverse_unweighted {ty : Ty} {grade : Grade}
    {program : Code [ty] grade (ty% ℝ)}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Inference.ADEV.Plan.Built euclidean.parameter_context (.real .all) program
      (Inference.ADEV.Rules.Loss.identity [ty] (Inference.ADEV.Sound.validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      Inference.ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) built.generated)
    (unweighted : split.IsUnweighted) :
    Request.LineUnbiasedGradientAnswer euclidean valid program :=
  gradientOfStaged
    (split.toUnweightedStagedAnswer euclidean valid built neighborhood unweighted)

/-- Line-unbiased reverse-mode gradient answer for any (possibly weighted,
e.g. `score`, `categorical`, `normalize`) stochastic `CodeSplit` of a sound
ADEV build. -/
@[trust_claim] noncomputable def adevReverse {ty : Ty} {grade : Grade}
    {program : Code [ty] grade (ty% ℝ)}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Inference.ADEV.Plan.Built euclidean.parameter_context (.real .all) program
      (Inference.ADEV.Rules.Loss.identity [ty] (Inference.ADEV.Sound.validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      Inference.ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) built.generated) :
    Request.LineUnbiasedGradientAnswer euclidean valid program :=
  gradientOfStaged
    (split.toStagedAnswer euclidean valid built neighborhood)

/-- Full-derivative unbiased reverse-mode gradient answer for an unweighted
stochastic `CodeSplit` whose expectation is `Regular`. -/
@[trust_claim] noncomputable def adevReverse_unweighted_full {ty : Ty} {grade : Grade}
    {program : Code [ty] grade (ty% ℝ)}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Inference.ADEV.Plan.Built euclidean.parameter_context (.real .all) program
      (Inference.ADEV.Rules.Loss.identity [ty] (Inference.ADEV.Sound.validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      Inference.ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (regular : Request.Regular euclidean valid
      ((built.interpretation).kernel.precomp
        (Inference.ADEV.Requests.Directional.encodeParameter valid)
        (Inference.ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) built.generated)
    (unweighted : split.IsUnweighted) :
    Request.UnbiasedGradientAnswer euclidean valid program :=
  Request.unbiasedOfLine
    (adevReverse_unweighted euclidean valid built neighborhood split unweighted)
    built.interpretation regular

/-- Full-derivative unbiased reverse-mode gradient answer for any stochastic
`CodeSplit` whose expectation is `Regular`. -/
@[trust_claim] noncomputable def adevReverse_full {ty : Ty} {grade : Grade}
    {program : Code [ty] grade (ty% ℝ)}
    (euclidean : Inference.ADEV.Requests.Directional.Euclidean ty)
    (valid : ty.denote base → Prop)
    (built : Inference.ADEV.Plan.Built euclidean.parameter_context (.real .all) program
      (Inference.ADEV.Rules.Loss.identity [ty] (Inference.ADEV.Sound.validDomain valid)))
    (neighborhood : ∀ point : { point // valid point },
      Inference.ADEV.Requests.Directional.DirectionalNeighborhood euclidean valid point.val)
    (regular : Request.Regular euclidean valid
      ((built.interpretation).kernel.precomp
        (Inference.ADEV.Requests.Directional.encodeParameter valid)
        (Inference.ADEV.Requests.Directional.encodeParameter_measurable euclidean valid)))
    (split : CodeSplit euclidean.trackedCtx (trivial : Tracked (.real .all))
      (.product euclidean.reals.sumFree .unit) (.real .all) built.generated) :
    Request.UnbiasedGradientAnswer euclidean valid program :=
  Request.unbiasedOfLine
    (adevReverse euclidean valid built neighborhood split)
    built.interpretation regular

end RePPL.Inference.ADEV.Reverse
