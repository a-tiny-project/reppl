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

/-- `let k ← categorical 3 weights` chooses one of three categories with
probability proportional to its weight. If all weights are zero, each category
has probability `1/3`.

In general, `weights` is a tensor of `count` nonnegative reals, `[NeZero
count]` ensures that there is a category to select, and the type of the result
is `Fin [count]`. See `categorical_law` for the distribution. -/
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
