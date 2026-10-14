import RePPL.Distributions.Categorical.Call
import RePPL.Ag.Continuous.Registry
import Trust.Claim
/-! The score cuts the call before its threshold. Positive total and stable
lane support remain derivative premises; the zero-total law supplies neither. -/
set_option autoImplicit false
namespace RePPL.Distributions.Categorical.ADEV
open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag.Continuous RePPL.Ag.Continuous.ADEV
open Problib.Analysis.Real
/-- Build the derived call by its score, on the loss's certified support. -/
@[church, trust_claim] noncomputable def categoricalCall {context : Ctx}
    (count : Nat) [NeZero count] (environment : FirstOrderContext context)
    (weights : context ⊢ ℝ≥0^[count])
    (source : ValueEvidence environment (.tensor [count] .nnreal) weights)
    (dual : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (FirstOrder.tensor [count] .nnreal)) (dualValue weights))
    (total : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder FirstOrder.nnreal) (dualValue (Phrase.reduce .sum .nnreal weights)))
    {side : Side} (loss : Loss context (FirstOrder.index [count]) side)
    (support : AlongRelated (side := side) context loss.domain fun curve _ =>
      CategoricalSupport side weights source.pure curve) :
    Built environment (.index [count]) (code count weights) loss :=
  ⟨callInterpretation count source, Generated.categoricalScore weights dual total,
    Sound.categoricalScore weights source dual total loss support⟩

end RePPL.Distributions.Categorical.ADEV
