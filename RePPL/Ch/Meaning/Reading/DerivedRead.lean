module

public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Measurable.Condition
public import RePPL.Ch.Surface.Derived.Retry
public import Probability.Measure.Kernel.Composition.Piecewise
public import Probability.Measure.Kernel.Rejection.Attempt
public import Probability.Measure.Kernel.Rejection.Bounded
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# First-order readings of derived programs

Conditioning, the real Uniform and bounded retry are built from constructors,
so their kernels follow from the constructor readings in `FirstOrder`.

- Conditioning a source on a likelihood weights the source's kernel by the
  likelihood's density.
- The real Uniform is restricted Lebesgue volume on the unit interval.
- A bounded retry is geometric exhaustion beside the finite prefix of the
  loop's step operator: retry at the attempt's rejection mass, and exit through
  its accepted part.

The source's or attempt's reading is an argument. Nothing here reads the kernel
semantics.
-/

namespace RePPL.Ch.HigherOrder.FirstOrderInterpretation

open Probability.Measure Probability.Measure.Real Probability.Real

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}

section Retry

variable (result : Syntax.FirstOrder τ) {attempt : Syntax.Core.Code Γ .prob (.sum .unit τ)}

private theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.outcome_pure
    (evidence : Syntax.FirstOrder τ) :
    Syntax.Core.Pure (.var .head : Syntax.Core.Val (.sum .unit τ :: Γ) (.sum .unit τ)) :=
  Syntax.FirstOrder.total (.sum .unit evidence)

end Retry

end RePPL.Ch.HigherOrder.FirstOrderInterpretation
