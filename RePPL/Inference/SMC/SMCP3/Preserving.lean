module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.SMC.SMCP3
public import RePPL.Inference.Weighted.Estimators.Importance
public import RePPL.Inference.Density.Densities.Gaussian
public import RePPL.Distributions.Normal.Density

@[expose] public section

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

namespace RePPL.Inference.SMC.SMCP3.Preserving

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis
open RePPL.Inference.Density.Densities.Gaussian RePPL.Inference.Exact.Plan
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space

/-! ### Support of the Gaussian density -/

section Gaussian

variable {context : Ctx} {environment : FirstOrderContext context}

/-- A positive real widened to a weight is nonzero. -/
theorem widen_positive_ne_zero (value : base.Refined .positive) :
    UnaryOp.eval base (.widen (d := .positive) (e := .nonneg) rfl) value ≠ NNReal.zero := by
  intro zero
  have real : value.val = Probability.Real.Construction.Dedekind.zero :=
    (congrArg NNReal.toReal zero).trans NNReal.toReal_zero
  exact Probability.Real.Construction.Dedekind.lt_irrefl _ (real ▸ value.property)

/-- The Gaussian density is nowhere zero, so a density built from it meets an
SMCP3 support obligation outright. -/
theorem gaussianWeight_ne_zero (point mean : context ⊢ ℝ) (variance : context ⊢ ℝ>0)
    (pure : Pure (gaussianWeight point mean variance)) (input : Env base context) :
    (gaussianWeight point mean variance).eval base pure input ≠ NNReal.zero := by
  simp only [gaussianWeight, phrase_eval]
  exact widen_positive_ne_zero _

end Gaussian

/-! ### Relabeling

`change` in GenJAX keeps the latent and swaps the target around it. As an SMCP3
move it is the transform `(x, u) ↦ (x, u)` with no auxiliary draw of interest:
the forward and backward programs are one unit draw each. Its `preserves`
premise holds by definition when both targets share a reference and both
auxiliaries share one. -/

section Relabel

open Probability
open Probability.QuasiBorel (Hom)
open Ch.Meaning.Space.Types

/-- The value that keeps the lane's value and the auxiliary, without
first-order carrier restrictions. -/
def keepTransformVal {context : Ctx} (current auxiliary : Ty) :
    Val (auxiliary :: current :: context) (.product current auxiliary) :=
  ch% current, auxiliary ⊢ (current, auxiliary)

theorem keepTransformVal_safe {context : Ctx} (current auxiliary : Ty) :
    Ch.Meaning.Safe (keepTransformVal (context := context) current auxiliary)
      Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.pair (Ch.Meaning.Safe.var _) (Ch.Meaning.Safe.var _)

variable {context : Ctx} {environment : FirstOrderContext context} {current auxiliary : Ty}

/-- The transform that keeps the lane's value and the auxiliary. -/
def keepTransform (currentType : FirstOrder current) (auxiliaryType : FirstOrder auxiliary) :
    ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product currentType auxiliaryType) :=
  ⟨keepTransformVal current auxiliary,
    ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)⟩⟩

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
        lintegral (auxiliaryReference (parameter, value))
          (fun auxiliaryValue => function (value, auxiliaryValue))) := by
  simp only [keepTransform, keepTransformVal, ChurchValue.eval, phrase_eval, Var.get] <;> rfl

end Relabel

end RePPL.Inference.SMC.SMCP3.Preserving
