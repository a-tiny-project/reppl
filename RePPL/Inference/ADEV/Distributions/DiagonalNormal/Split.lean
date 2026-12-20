module
import RePPL.Inference.Density.Likelihood
import RePPL.Inference.Density.Kind
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Distributions.DiagonalNormal
public import RePPL.Inference.ADEV.Reverse.Staging
meta import Trust.Claim

@[expose] public section

/-! The diagonal Normal draw's staging certificate.

The generated program at a `diagonalNormal` call draws at the primal
parameters, read from the parameter jets, and no direction moves those. So the
draw is the latent, and its law is the sampler's at the argument's primal value.
Lane `d`'s tangent `dμ_d + (w_d - μ_d) · dρ_d` is linear in the parameters'
tangent `(dμ, dρ)`. So the call stages wherever its argument does, and
`diagonalNormalStaging` needs no other premise.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Distributions.DiagonalNormal.Split

open RePPL.Distributions RePPL.Distributions.DiagonalNormal
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Requests.Parameters RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Reverse RePPL.Inference.ADEV.Reverse.Staging RePPL.Inference.ADEV.Rules RePPL.Inference.ADEV.Reverse.Interface

section Certificate

variable {D : Nat} {context : Ctx}

/-- A draw at the unit weight. -/
noncomputable def drawPrimal (draw : Law.Draw D) (_ : Law.Parameter D) :
    (Ty.product (ty% ℝ^[D]) (.real .all)).denote base :=
  (draw, Carrier.Stock.Real.realLift (selection.ofRat 1))

/-- Each lane's tangent at the primal parameters `(μ, ρ)` in the direction
`(dμ, dρ)`: `dμ_d + (w_d - μ_d) · dρ_d`, beside the unit weight's zero tangent.
It is `drawTangent` with the parameters' primal fixed. -/
noncomputable def drawSlope (draw : Law.Draw D) (parameters : Law.Parameter D)
    (direction : Fiber (Code.parameterType D) parameters) :
    Fiber (.product (ty% ℝ^[D]) (.real .all)) (drawPrimal draw parameters) :=
  (fun index =>
      Carrier.Stock.Real.realLift (add (direction.1 index).val
        (mul (sub (draw index).val (parameters.1 index).val) (direction.2 index).val)),
    Carrier.Stock.Real.realLift (selection.ofRat 0))

/-- A lane's tangent is additive in the direction. -/
theorem slope_add (offset first second firstScale secondScale : selection.Carrier) :
    add (add first second) (mul offset (add firstScale secondScale)) =
      add (add first (mul offset firstScale)) (add second (mul offset secondScale)) := by
  real_grind

/-- A lane's tangent is homogeneous in the direction. -/
theorem slope_scale (offset factor first scale : selection.Carrier) :
    add (mul factor first) (mul offset (mul factor scale)) =
      mul factor (add first (mul offset scale)) := by
  real_grind

/-- The draw's tangent is linear in the parameters' direction. -/
theorem drawSlope_linear (draw : Law.Draw D) (parameters : Law.Parameter D) :
    IsLinear (drawSlope draw parameters) := by
  have literal : selection.ofRat 0 = zero := ofRat_zero
  refine ⟨fun left right => Prod.ext (funext fun index => Subtype.ext ?_) (Subtype.ext ?_),
    fun factor input => Prod.ext (funext fun index => Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact slope_add (sub (draw index).val (parameters.1 index).val) (left.1 index).val
      (right.1 index).val (left.2 index).val (right.2 index).val
  · show selection.ofRat 0 = add (selection.ofRat 0) (selection.ofRat 0)
    rw [literal, add_zero]
  · exact slope_scale (sub (draw index).val (parameters.1 index).val) factor (input.1 index).val
      (input.2 index).val
  · show selection.ofRat 0 = mul factor (selection.ofRat 0)
    rw [literal, mul_zero]

/-- The sampler's law at primal parameters. -/
noncomputable def primalLaw (D : Nat) :
    Kernel (Code.parameterOrder D).space
      (FirstOrder.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])).space :=
  (Code.diagonalNormalReading D).kernel.precomp (fun parameters => (parameters, ()))
    (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ()))

/-- The staged draw's reconstruction is measurable in the draw: it is the
generated return at the zipped environment. -/
theorem drawMeasurable (environment : FirstOrderContext context)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [Code.parameterType D] context)
    (measurable : MeasurableSubstitution (Code.parameterEnvironment D) environment substitution)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (Code.parameterOrder D)) (dualValue (substitution .head)))
    {tracked : TrackedCtx context}
    (argumentStaging : ValueStaging tracked (⟨trivial, trivial⟩ : Tracked (Code.parameterType D))
      (substitution .head) (measurable.pure .head) dualEvidence.pure)
    (point : Env base context) (direction : EnvFiber context point) :
    MeasurableMap (FirstOrder.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])).space
      (entry_firstOrder (FirstOrder.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D]))).space
      fun draw =>
        zip (Tracked.weighted (trivial : Tracked (ty% ℝ^[D])))
          (drawPrimal draw ((substitution .head).eval base (measurable.pure .head) point))
          (drawSlope draw _ (argumentStaging.tangent point direction)) :=
  measurable_congr
    (MeasurableMap.comp (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawEvidence environment).measurable
      (Space.pair_measurable (MeasurableMap.identity _)
        (MeasurableMap.constant _ _
          ((dualValue (substitution .head)).eval base dualEvidence.pure
              (zipEnv tracked point direction),
            zipEnv tracked point direction))))
    fun draw => by
      rw [argumentStaging.dual]
      simp only [RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawReturn, phrase_eval, Var.get] <;> rfl

/-- The diagonal Normal draw stages wherever its argument does. The generated
program draws at the primal parameters, which no direction moves, and each
lane's tangent is linear in the parameters' tangent. -/
@[trust_claim] noncomputable def diagonalNormalStaging (environment : FirstOrderContext context)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [Code.parameterType D] context)
    (measurable : MeasurableSubstitution (Code.parameterEnvironment D) environment substitution)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (Code.parameterOrder D)) (dualValue (substitution .head)))
    {tracked : TrackedCtx context}
    (argumentStaging : ValueStaging tracked (⟨trivial, trivial⟩ : Tracked (Code.parameterType D))
      (substitution .head) (measurable.pure .head) dualEvidence.pure) :
    Staging tracked (trivial : Tracked (ty% ℝ^[D]))
      (RePPL.Inference.ADEV.Distributions.DiagonalNormal.generated environment substitution dualEvidence) :=
  Staging.reparameterized argumentStaging (Code.parameterOrder D) (.tensor [D] (.real .all))
    (primalLaw D) drawPrimal drawSlope drawSlope_linear
    (drawMeasurable environment substitution measurable dualEvidence argumentStaging)
    fun point direction => by
      simp only [RePPL.Inference.ADEV.Distributions.DiagonalNormal.generated]
      erw [FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder (Code.parameterOrder D))
          dualEvidence.pure (k := RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawnReading environment),
        bind_return_apply (.tensor [D] (.real .all)) RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawReturn (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawEvidence environment).pure,
        FirstOrderInterpretation.kernel_subst_apply _ (Code.diagonalNormalReading D)
          (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalSubstitution_measurable environment).pure
          (fun boundVar => Meaning.Safe.of_pure
            ((RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalSubstitution_measurable environment).pure boundVar) _), argumentStaging.dual]
      erw [RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalSubstitution_eval]
      simp only [RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawReturn, phrase_eval, Var.get] <;> rfl

end Certificate

end RePPL.Inference.ADEV.Distributions.DiagonalNormal.Split
