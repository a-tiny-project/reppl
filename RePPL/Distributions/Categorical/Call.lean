module
import RePPL.Ch.Syntax.Notation

public import RePPL.Distributions.Categorical.Law
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
meta import Trust.Claim

@[expose] public section

/-! The categorical call's first-order interpretation, read through its one law. -/

set_option autoImplicit false
namespace RePPL.Distributions.Categorical.Call
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Probability.Measure
/-- Bind the weights once, then the uniform draw and C1's decoder. -/
@[trust_claim] theorem callInterpretation {context : Ctx} (count : Nat) [NeZero count]
    {environment : FirstOrderContext context} {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (Code.code count weights) :=
  ⟨Law.code_safe (Meaning.Safe.of_pure evidence.pure Set.univ)⟩

/-- Every interpretation of the call has C1's law, including at zero total. -/
@[trust_claim] theorem call_law {context : Ctx} (count : Nat) [NeZero count]
    {environment : FirstOrderContext context} {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (Code.code count weights)) :
    interpretation.kernel = (laneDraw count).precomp (weights.eval base evidence.pure) (by
      intro region measurable
      apply evidence.measurable
      change (Space.pi fun _ : Shape.Index [count] => realSpace .nonneg).Measurable region

      exact measurable) :=
  Kernel.ext (Law.code_reading evidence.pure interpretation)

end RePPL.Distributions.Categorical.Call
