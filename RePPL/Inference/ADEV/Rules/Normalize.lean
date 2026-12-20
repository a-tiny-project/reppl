module

public import RePPL.Inference.ADEV.Rules
import RePPL.Inference.Core.RequestMetadata
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! Normalize's mass obligation.

The normalize law divides its source's weights by a mass jet. It needs the
source's positive finite mass, and a jet that carries that mass and its
derivative along every related curve in the loss's domain. `NormalizeMass`
states these as one obligation, which the fold leaves beside the source's build.
It is tagged `@[obligation]`, so the templates that conclude it are its routes.
`derive` takes the highest one that closes, and a caller names another with
`derive using` or `apply_rule`. The route from an exact mass answer is
`NormalizeMass.ofAnswer` (`RePPL/Inference/ADEV/Rules/MassAnswer.lean`). -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Rules.Normalize

open Probability.Real
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- What the normalize law consumes beside its source's build: the source's
positive finite mass, and a pure mass jet. The jet is that mass and
its derivative along every related curve that stays in the domain near zero, at
the side. -/
@[obligation, trust_claim] structure NormalizeMass {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {code : Code context grade ty}
    (interpretation : FirstOrderInterpretation environment result code)
    (domain : Env base context → Prop) (side : Side) : Type where
  weights : Exact.Mass.UnnormalizedMass interpretation.kernel
  mass : Dual.Core.dualCtx context ⊢ Dual.Core.Jet
  pure : Pure mass
  related : AlongRelated (side := side) context domain fun curve dualInput =>
    Dual.Relation.Related side (ty% ℝ) (fun step => Carrier.Stock.Real.realLift (weights.mass (curve step)).toReal)
      (mass.eval base pure dualInput)

request_facts {
  key := ``NormalizeMass
  category := some .obligation }

end RePPL.Inference.ADEV.Rules.Normalize
