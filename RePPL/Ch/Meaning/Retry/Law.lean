module

public import RePPL.Ch.Meaning.Retry.Kernel
public import RePPL.Ch.Meaning.Safe.Promote
meta import Trust.Claim

/-!
# The conditional law of retry

At any environment where a probability attempt accepts positive mass, retry
has the attempt's normalized accepted law. Promotion preserves that law.
Acceptance is required only at the environment being read; it need not have a
uniform positive lower bound over environments.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder.FirstOrderInterpretation

open Probability.Measure Probability.Real

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}
  {o : Syntax.FirstOrder τ} {attempt : Syntax.Core.Code Γ .prob (.sum .unit τ)}

/-- At positive acceptance, retry has the normalized accepted law of its
attempt at the same environment. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_normalize
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (Surface.Derived.Retry.retry attempt))
    (a : Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (positive : ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)) :
    i.kernel ρ =
      Measure.normalize (Kernel.accepted a.kernel ρ)
        (Kernel.retry_exit_normalizable (Kernel.rejection a.kernel)
          (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
          (Meaning.Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) ρ
          positive) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retry i a]
  exact Kernel.loop_retry_eq_normalize (Kernel.rejection a.kernel)
    (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) ρ positive

/-- Promotion preserves retry's conditional law at positive acceptance. The
promoted reading carries its genuine global safety independently. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_retry_normalize
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o
      (.promote (Surface.Derived.Retry.retry attempt)))
    (a : Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o) attempt)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (positive : ENNReal.lt ENNReal.zero (Kernel.accepted a.kernel ρ Set.univ)) :
    i.kernel ρ =
      Measure.normalize (Kernel.accepted a.kernel ρ)
        (Kernel.retry_exit_normalizable (Kernel.rejection a.kernel)
          (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
          (Meaning.Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (o := o) a) ρ
          positive) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_apply i
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.retry a) ρ]
  exact Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_retry_normalize
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.retry a) a ρ positive

end RePPL.Ch.HigherOrder.FirstOrderInterpretation
