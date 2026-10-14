import RePPL.Ag.Templates.SMCP3
import RePPL.Ag.Templates.Importance
import RePPL.Ag.Continuous.Gaussian
import RePPL.Distributions.Normal.Density

/-! # Densities an SMCP3 move reads at Lebesgue references

`smcp3Move` takes the density of each target against a reference the caller
names. When both targets are scored Gaussian priors and the transform keeps the
latent, the references that `preserves` holds for are Lebesgue measure, and
the weight is then GenJAX's `change` weight: the new joint density over the
old one. `derive` reads each target's density through Importance's
`conditionChainDerivative` and `conditionChainValueRealizer`, and through the
pure value `Normal.Density` registers for a Gaussian call's density.

`gaussianWeight`, the Gaussian density written as a Church value, is nowhere
zero, which this file states for SMCP3's support obligation.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis
open RePPL.Ag.Continuous
open Ch Ch.Semantics

/-! ### Support of the Gaussian density -/

section Gaussian

variable {context : Ctx} {environment : FirstOrderContext context}

/-- A positive real read as a weight is nonzero. -/
theorem positiveToNNReal_ne_zero (value : base.positive) :
    base.positiveToNNReal value ≠ NNReal.zero := by
  intro zero
  have real : value.val = Problib.Real.Construction.Dedekind.zero :=
    (congrArg NNReal.toReal zero).trans NNReal.toReal_zero
  exact Problib.Real.Construction.Dedekind.lt_irrefl _ (real ▸ value.property)

/-- The Gaussian density is nowhere zero, so a density built from it meets an
SMCP3 support obligation outright. -/
theorem gaussianWeight_ne_zero (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0)
    (pure : Pure (gaussianWeight point mean variance)) (input : Env base context) :
    (gaussianWeight point mean variance).eval base pure input ≠ NNReal.zero :=
  positiveToNNReal_ne_zero _

end Gaussian

/-! ### Relabeling

`change` in GenJAX keeps the latent and swaps the target around it. As an SMCP3
move it is the transform `(x, u) ↦ (x, u)` with no auxiliary draw of interest:
the forward and backward programs are one unit draw each. Its `preserves`
premise holds by definition when both targets share a reference and both
auxiliaries share one. -/

section Relabel

variable {context : Ctx} {environment : FirstOrderContext context} {current auxiliary : Ty}

/-- The transform that keeps the lane's value and the auxiliary. -/
def keepTransform (currentType : FirstOrder current) (auxiliaryType : FirstOrder auxiliary) :
    ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product currentType auxiliaryType) :=
  ⟨.pair (.var (.tail .head)) (.var .head), ⟨_, ValueMeasurable.pair
    (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)⟩⟩

/-- Keeping the value preserves every pair of references: it is the identity on
`X × U`. This is `smcp3Move`'s `preserves` at equal references. -/
theorem keep_preserves {α : Type} {source : Space α} {encode : α → Env base context}
    (currentType : FirstOrder current) (auxiliaryType : FirstOrder auxiliary)
    (reference : Kernel source currentType.space)
    (auxiliaryReference : Kernel (Space.product source currentType.space) auxiliaryType.space)
    (parameter : α) (function : current.denote base × auxiliary.denote base → ENNReal)
    (_ : ENNRealMeasurable (Space.product currentType.space auxiliaryType.space) function) :
    lintegral (reference parameter) (fun value =>
        lintegral (auxiliaryReference (parameter, value)) (fun auxiliaryValue =>
          function ((keepTransform (environment := environment) currentType auxiliaryType).eval
            (auxiliaryValue, value, encode parameter)))) =
      lintegral (reference parameter) (fun value =>
        lintegral (auxiliaryReference (parameter, value)) (fun auxiliaryValue =>
          function (value, auxiliaryValue))) :=
  rfl

end Relabel

end RePPL.Ag.Templates
