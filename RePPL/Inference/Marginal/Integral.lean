module

public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Inference.Exact.Integral.Score
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Collapsed

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Probability.QuasiBorel
open Inference.Core Inference.Exact
open Exact.Law.Continuous.Law (IntegralAnswer)

variable {Γ : Ctx} {g : Grade} {A : Ty} {model : Code Γ g A}

/-- Compute an observable's conditional mean given the residual state.
`collapsed.integrate answer` rewrites `scoreResult model test` to run
`collapsed.residual` and score the scalar from an exact integral of the
readback. This removes the final draw, including any tables it would allocate.
The integral must cover every residual state and input. -/
@[api marginalization, macro_inline, trust_claim] def integrate (collapsed : Collapsed model)
    {test : Val [A] (.real .nonneg)} {pure : Pure test}
    (answer : IntegralAnswer (Hom.identity (environment (collapsed.result :: Γ)))
      collapsed.readback (Encoded.Observable.lawIntegrand test pure)) :
    ProgramRewrite (scoreResult model test) where
  val := scoreBy collapsed.residual answer.exhibit.value
  property := Score.refines collapsed.sourceSafe pure collapsed.residualSafe
    collapsed.readbackSafe collapsed.law answer.exhibit.safe
    (Exact.Law.Continuous.Law.IntegralAnswer.integral answer collapsed.readbackSafe)

end RePPL.Inference.Marginal.Frame.Collapsed
