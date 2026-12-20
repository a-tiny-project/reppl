module

public import RePPL.Distributions.Categorical.Call
public import RePPL.Distributions.Prelude.Categorical
import RePPL.Inference.Density.Registry
public import RePPL.Inference.ADEV.Plan
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! The score cuts the call before its threshold. Positive total and stable
lane support remain derivative premises; the zero-total law supplies neither. -/
set_option autoImplicit false
namespace RePPL.Inference.ADEV.Distributions.Categorical
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open RePPL.Distributions RePPL.Distributions.Categorical
open RePPL.Inference.Density.Registry RePPL.Inference.Density.Kind RePPL.Inference.Density.Likelihood RePPL.Inference.Density.Range RePPL.Inference.Density.Range.Interval RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.Density.Request RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Rules.Score RePPL.Inference.ADEV.Plan RePPL.Inference.ADEV.Rules
open Probability.Analysis.Real
/-- Build the derived call by its score, on the loss's certified support. -/
@[church, trust_claim] noncomputable def categoricalCall {context : Ctx} (count : Nat)
    [NeZero count] (environment : FirstOrderContext context) (weights : context ⊢ ℝ≥0^[count])
    (pure : Pure weights)
    {side : Side} (loss : Loss context (FirstOrder.index [count]) side)
    (support : AlongRelated (side := side) context loss.domain fun curve _ =>
      CategoricalSupport side weights pure curve) :
    Built environment (.index [count]) (Code.code count weights) loss :=
  ⟨Call.callInterpretation count ⟨pure, Evidence.valueMeasurable _ _ _ _⟩,
    Generated.categoricalScore weights pure, Sound.categoricalScore weights pure loss support⟩

/-- Substitution transports a certified canonical summary, including its support. -/
@[church, trust_claim] noncomputable def categoricalSubstCall {source target : Ctx} (count : Nat)
    [NeZero count] (weights : source ⊢ ℝ≥0^[count]) (substitution : Substitution source target)
    {environment : FirstOrderContext target} {side : Side}
    {loss : Loss target (FirstOrder.index [count]) side}
    (premise : (adevBuild (Code.code count (weights.subst substitution)) environment
      (.index [count]) loss).Premise) :
    Built environment (.index [count])
      ((Prelude.Categorical.categorical count weights).subst substitution) loss :=
  (Code.code_subst substitution weights).symm ▸
    (adevBuild (Code.code count (weights.subst substitution))
      environment (.index [count]) loss).reconstruct premise

/-- Law-level categorical score summary at arbitrary QBS `context`. -/
@[trust_claim] noncomputable def categoricalCallAt {context : Ctx} (count : Nat)
    [NeZero count] (weights : context ⊢ ℝ≥0^[count]) (pure : Pure weights)
    {side : Side} (loss : LossAt context (.index [count]) side)
    (support : AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      CategoricalSupportAt side weights pure curve) :
    BuiltAt (Code.code count weights) loss :=
  ⟨RePPL.Distributions.Categorical.Law.code_safe (Ch.Meaning.Safe.of_pure pure _),
    GeneratedAt.categoricalScore weights pure,
    SoundAt.categoricalScore weights pure loss support⟩

/-- Law-level substitution transport for a canonical categorical call. -/
@[trust_claim] noncomputable def categoricalSubstCallAt {source target : Ctx} (count : Nat)
    [NeZero count] (weights : source ⊢ ℝ≥0^[count]) (substitution : Substitution source target)
    {side : Side} {loss : LossAt target (.index [count]) side}
    (built : BuiltAt (Code.code count (weights.subst substitution)) loss) :
    BuiltAt ((Prelude.Categorical.categorical count weights).subst substitution) loss :=
  (Code.code_subst substitution weights).symm ▸ built

run_meta do
  Plan.At.registerLawSummary ``RePPL.Distributions.Categorical.Code.code ``categoricalCallAt
  Plan.At.registerLawSummary ``RePPL.Distributions.Prelude.Categorical.categorical
    ``categoricalSubstCallAt

end RePPL.Inference.ADEV.Distributions.Categorical
