module
import RePPL.Inference.Density.Likelihood
import RePPL.Inference.Density.Kind
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Distributions.Normal
public import RePPL.Distributions.Normal.Density
public import RePPL.Inference.ADEV.Reverse.Staging
meta import Trust.Claim

@[expose] public section

/-! The Gaussian draw's staging certificate.

The generated program at a `gaussian` call draws at the primal parameters, read
from the parameter jets, and no direction moves those. So the draw is the
latent, and its law is the sampler's at the argument's primal value. The draw's
tangent `dm + (x - m) * dv / (2 * v)` is linear in the parameters' tangent
`(dm, dv)`. So the call stages wherever its argument does, and
`gaussianStaging` needs no other premise.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Distributions.Normal.Split

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open RePPL.Distributions RePPL.Distributions.Normal
open Polar Polar.Proposal Polar.Family.Kernel
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Requests.Parameters RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Reverse RePPL.Inference.ADEV.Reverse.Staging RePPL.Inference.ADEV.Rules RePPL.Inference.ADEV.Reverse.Interface

section Certificate

variable {context : Ctx}

/-- A draw at the unit weight. -/
noncomputable def drawPrimal (draw : (ty% ℝ).denote base) (_ : Normal.Typed) :
    (Ty.product (.real .all) (.real .all)).denote base :=
  (draw, Carrier.Stock.Real.realLift (selection.ofRat 1))

/-- The draw's tangent at the primal parameters `(m, v)` in the direction
`(dm, dv)`: `dm + (draw - m) * dv / (2 * v)`, beside the unit weight's zero
tangent. It is `drawJet`'s tangent with the parameters' primal fixed. -/
noncomputable def drawSlope (draw : (ty% ℝ).denote base) (parameters : Normal.Typed)
    (direction : Fiber parameterType parameters) :
    Fiber (.product (.real .all) (.real .all)) (drawPrimal draw parameters) :=
  (Carrier.Stock.Real.realLift (add direction.1.val
      (div (mul (sub draw.val parameters.1.val) direction.2.val)
        (mul (selection.ofRat 2) parameters.2.val))),
    Carrier.Stock.Real.realLift (selection.ofRat 0))

/-- The tangent's mean part is additive in the direction. -/
theorem slope_add (draw mean scale first second firstVariance secondVariance : selection.Carrier) :
    add (add first second) (div (mul (sub draw mean) (add firstVariance secondVariance)) scale) =
      add (add first (div (mul (sub draw mean) firstVariance) scale))
        (add second (div (mul (sub draw mean) secondVariance) scale)) := by
  real_grind

/-- The tangent's mean part is homogeneous in the direction. -/
theorem slope_scale (draw mean scale factor first variance : selection.Carrier) :
    add (mul factor first) (div (mul (sub draw mean) (mul factor variance)) scale) =
      mul factor (add first (div (mul (sub draw mean) variance) scale)) := by
  real_grind

/-- The draw's tangent is linear in the parameters' direction. -/
theorem drawSlope_linear (draw : (ty% ℝ).denote base) (parameters : Normal.Typed) :
    IsLinear (drawSlope draw parameters) := by
  have literal : selection.ofRat 0 = zero := ofRat_zero
  refine ⟨fun left right => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_),
    fun factor input => Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact slope_add draw.val parameters.1.val (mul (selection.ofRat 2) parameters.2.val) left.1.val
      right.1.val left.2.val right.2.val
  · show selection.ofRat 0 = add (selection.ofRat 0) (selection.ofRat 0)
    rw [literal, add_zero]
  · exact slope_scale draw.val parameters.1.val (mul (selection.ofRat 2) parameters.2.val) factor
      input.1.val input.2.val
  · show selection.ofRat 0 = mul factor (selection.ofRat 0)
    rw [literal, mul_zero]

/-- The sampler's law at primal parameters. -/
noncomputable def primalLaw :
    Kernel parameterOrder.space ((FirstOrder.real .all) : FirstOrder (ty% ℝ)).space :=
  Polar.Reading.gaussianReading.kernel.precomp (fun parameters => (parameters, ()))
    (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ()))

/-- The staged draw's reconstruction is measurable in the draw: it is the
generated return at the zipped environment. -/
theorem drawMeasurable (environment : FirstOrderContext context)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [parameterType] context)
    (measurable : MeasurableSubstitution parameterEnvironment environment substitution)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue (substitution .head)))
    {tracked : TrackedCtx context}
    (argumentStaging : ValueStaging tracked (⟨trivial, trivial⟩ : Tracked parameterType)
      (substitution .head) (measurable.pure .head) dualEvidence.pure)
    (point : Env base context) (direction : EnvFiber context point) :
    MeasurableMap ((FirstOrder.real .all) : FirstOrder (ty% ℝ)).space
      (entry_firstOrder ((FirstOrder.real .all) : FirstOrder (ty% ℝ))).space fun draw =>
        zip (Tracked.weighted trivial)
          (drawPrimal draw ((substitution .head).eval base (measurable.pure .head) point))
          (drawSlope draw _ (argumentStaging.tangent point direction)) :=
  measurable_congr
    (MeasurableMap.comp (RePPL.Inference.ADEV.Distributions.Normal.drawEvidence environment).measurable
      (Space.pair_measurable (MeasurableMap.identity _)
        (MeasurableMap.constant _ _
          ((dualValue (substitution .head)).eval base dualEvidence.pure
              (zipEnv tracked point direction),
            zipEnv tracked point direction))))
    fun draw => by
      rw [argumentStaging.dual, RePPL.Inference.ADEV.Distributions.Normal.drawReturn_eval]
      rfl

/-- The Gaussian draw stages wherever its argument does. The generated program
draws at the primal parameters, which no direction moves, and the draw's
tangent is linear in the parameters' tangent. -/
@[trust_claim] noncomputable def gaussianStaging (environment : FirstOrderContext context)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [parameterType] context)
    (measurable : MeasurableSubstitution parameterEnvironment environment substitution)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue (substitution .head)))
    {tracked : TrackedCtx context}
    (argumentStaging : ValueStaging tracked (⟨trivial, trivial⟩ : Tracked parameterType)
      (substitution .head) (measurable.pure .head) dualEvidence.pure) :
    Staging tracked (trivial : Tracked (.real .all))
      (RePPL.Inference.ADEV.Distributions.Normal.generated environment substitution dualEvidence) :=
  Staging.reparameterized argumentStaging parameterOrder (.real .all) primalLaw drawPrimal drawSlope
    drawSlope_linear
    (drawMeasurable environment substitution measurable dualEvidence argumentStaging)
    fun point direction => by
      simp only [RePPL.Inference.ADEV.Distributions.Normal.generated]
      erw [FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder parameterOrder) dualEvidence.pure
          (k := RePPL.Inference.ADEV.Distributions.Normal.drawnReading environment),
        bind_return_apply (.real .all) RePPL.Inference.ADEV.Distributions.Normal.drawReturn (RePPL.Inference.ADEV.Distributions.Normal.drawEvidence environment).pure,
        FirstOrderInterpretation.kernel_subst_apply _ Polar.Reading.gaussianReading
          (RePPL.Inference.ADEV.Distributions.Normal.primalSubstitution_measurable environment).pure
          (fun boundVar => Meaning.Safe.of_pure
            ((RePPL.Inference.ADEV.Distributions.Normal.primalSubstitution_measurable environment).pure boundVar) _), argumentStaging.dual,
        RePPL.Inference.ADEV.Distributions.Normal.primalSubstitution_eval]
      simp only [RePPL.Inference.ADEV.Distributions.Normal.drawReturn, RePPL.Inference.ADEV.Distributions.Normal.drawTangent, unitJet, phrase_eval, Var.get]
      rfl

end Certificate

end RePPL.Inference.ADEV.Distributions.Normal.Split
