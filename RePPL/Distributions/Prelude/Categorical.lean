module
public import RePPL.Ch.Surface
public import RePPL.Ch.Registry.Spelling
public import RePPL.Api
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core
public import RePPL.Distributions.Categorical.Call

@[expose] public section

/-! The categorical law as a Church call, with the law `derive` reads for it. A
finite model imports this module alone, without the derivative facts the
complete `RePPL.Distributions.Prelude` brings. -/

set_option autoImplicit false

namespace RePPL.Distributions.Prelude.Categorical

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-- Picks one discrete outcome out of `count` numbered categories, choosing each
category in proportion to its nonnegative weight in `weights` (for example,
selecting a stimulus class, latent mixture component, or discrete action).

Returns a probability draw over `Fin [count]` (`Code context .prob (.index [count])`)
from a static-length tensor `Val context (.tensor [count] (.real .nonneg))`.
When all weights are zero, falls back to the uniform distribution across all
`count` categories.

**Obligations.** Requires `[NeZero count]` so at least one category exists.
Delegates to `Categorical.Code.code`, with `categorical_law` holding
unconditionally for all nonnegative weights.

**Surface spelling.** `let k ← categorical 3 weights` inside a `ch def`
`do`-block (available under `open RePPL`). -/
@[api distributions, spelling] def categorical {context : Ctx} (count : Nat) [NeZero count]
    (weights : Val context (.tensor [count] (.real .nonneg))) :
    Code context .prob (.index [count]) :=
  ch% Categorical.Code.code count weights

/-- The public call uses the canonical law, with no support premise. -/
@[trust_claim] theorem categorical_law {context : Ctx} (count : Nat) [NeZero count]
    {environment : Carrier.Space.FirstOrderContext context} {weights : context ⊢ ℝ≥0^[count]}
    (evidence : Meaning.Measurable.ValueEvidence environment (.tensor [count] (.real .nonneg))
      weights)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (categorical count weights)) :
    interpretation.kernel =
      (Carrier.Lanes.laneDraw count).precomp (weights.eval Carrier.Base.base evidence.pure) (by
        intro region measurable
        apply evidence.measurable
        change (Probability.Measure.Space.pi fun _ : Shape.Index [count] => Carrier.Space.realSpace .nonneg).Measurable region

        exact measurable) :=
  Categorical.Call.call_law count evidence interpretation

end RePPL.Distributions.Prelude.Categorical
