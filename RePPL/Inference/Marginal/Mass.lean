module

public import RePPL.Api
public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Inference.Exact.Integral.Law

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax Ch.Carrier.Space
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Probability Probability.QuasiBorel Probability.Measure
open Inference.Exact.Encoded

variable {Γ : Ctx} {α : Type} {parameters : Probability.Measure.Space α}
  {inputs : FirstOrderContext Γ} {encoding : Encoding parameters inputs}

namespace Collapsed

variable {g : Grade} {A : Ty} {source : Code Γ g A}

/-- Transfers a total-mass (`Mass` / integral-of-one) answer from a collapsed
program's `residual` back to the original `source` at any parameter encoding
`encode`, keeping the delivered pure finite nonnegative scalar unchanged
because the normalized `Prob` readback integrates to one.

Requires a completed `Collapsed source` witness and an `IntegralAnswer` for
`1` on `collapsed.exhibit.residual`, operating purely at the law level so no
first-order carrier witness is required on parameters or results.

Surface usage: applied automatically when `marginalize` precedes `derive` on a
`request z : Mass model`, or called explicitly via `collapsed.massAt residualMass`
(or `collapsed.mass`). -/
@[api marginalization, macro_inline] def massAt (collapsed : Collapsed source)
    {X : Inference.Core.Law.QSpace} {encode : Hom X (environment Γ)}
    (residual : Inference.Exact.Law.Continuous.Law.IntegralAnswer encode
      collapsed.exhibit.residual fun _ => _root_.Probability.Real.ENNReal.one) :
    Inference.Exact.Law.Continuous.Law.IntegralAnswer encode source fun _ => _root_.Probability.Real.ENNReal.one where
  exhibit := residual.exhibit
  holds := by
    obtain ⟨law, witness, denotes, satisfied, realized⟩ := residual.holds
    obtain ⟨residualSafe, rfl⟩ := denotes
    exact ⟨_, witness, Inference.Core.Law.lawDenotation source collapsed.sourceSafe,
      fun parameter =>
        ((Inference.Exact.Law.Continuous.Law.integral_one _ _).trans
          (collapsed.mass_eq _)).trans
          ((Inference.Exact.Law.Continuous.Law.integral_one _ _).symm.trans
            (satisfied parameter)), realized⟩

/-- A collapsed source has its residual's mass: `massAt`, read at an encoding. -/
@[macro_inline] def mass (collapsed : Collapsed source)
    (residual : Inference.Exact.Encoded.MassAnswer parameters inputs
      collapsed.exhibit.residual encoding) :
    Inference.Exact.Encoded.MassAnswer parameters inputs source encoding :=
  collapsed.massAt residual

end Collapsed

end RePPL.Inference.Marginal.Frame
