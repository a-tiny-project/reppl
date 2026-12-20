module
public import RePPL.Api
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Core
meta import Trust.Claim

import RePPL.Ch.Surface.Notation
public import RePPL.Distributions.Normal.Polar.Family.Kernel

@[expose] public section

/-! The normal law as a Church program, with its safety and its bridge to the
semantic Normal family. A Gaussian reader imports this module alone, without
the density and derivative rules the complete `RePPL.Distributions.Prelude`
brings. -/

set_option autoImplicit false

namespace RePPL.Distributions.Prelude.Normal

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Distributions.Normal

/-- `normal μ σ` draws a real from a normal distribution with mean `μ` and
standard deviation `σ : ℝ>0`. For example, `let x ← normal 0 1` draws a
standard normal variate.

The sampler uses the Marsaglia polar method with variance `σ * σ`. Positivity
of `σ` supplies the condition needed by `normal_safe` and `normal_kernel`. -/
@[api distributions]
ch def normal (μ : ℝ) (σ : ℝ>0) ⊢ Prob ℝ := Polar.Family.Kernel.gaussian (μ, σ * σ)

/-- A positive standard deviation supplies a positive variance to the safe
polar sampler. -/
@[trust_claim] theorem normal_safe : Meaning.Safe normal Probability.Measure.Set.univ := by
  change Meaning.Safe
    (Polar.Family.Kernel.gaussian.subst (RePPL.Ch.Syntax.Binding.Assignment.cons
      (.pair (.var (.tail .head)) (.binary (.mul rfl) (.var .head) (.var .head)))
      RePPL.Ch.Syntax.Binding.Assignment.nil).substitution) _
  apply Meaning.Safe.subst
  · intro ty boundVar
    cases boundVar with
    | head => exact Meaning.Safe.of_pure rfl _
    | tail impossible => nomatch impossible
  · exact Polar.Family.Kernel.gaussian_safe

@[trust_claim] theorem normal_kernel
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := ctx% [ℝ, ℝ>0])
      ⟨.real .positive, .real .all, True.intro⟩ (.real .all) normal)
    (sigma : Carrier.Base.base.Refined .positive) (mean : Carrier.Base.base.Refined .all) :
    reading.kernel (sigma, mean, ()) =
      (Normal.kernel
          (Normal.decode (mean, BinaryOp.eval Carrier.Base.base (.mul rfl) sigma sigma))).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  let argument : Val (ctx% [ℝ, ℝ>0]) Polar.Proposal.parameterType :=
    ch% mean, scale ⊢ (mean, scale * scale)
  have argumentPure : Pure argument := rfl
  let called : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := ctx% [ℝ, ℝ>0])
      ⟨.real .positive, .real .all, True.intro⟩ (.real .all)
      (Polar.Family.Kernel.gaussian.subst (Assignment.cons argument Assignment.nil).substitution) :=
    ⟨reading.safe⟩
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_congr reading called rfl]
  rw [Polar.Family.Kernel.gaussian_call_kernel argumentPure (Meaning.Safe.of_pure argumentPure _)
      called (sigma, mean, ())]
  simp only [argument, phrase_eval, Var.get]

end RePPL.Distributions.Prelude.Normal
