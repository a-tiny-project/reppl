module
import RePPL.Inference.Density.Request
import RePPL.Inference.Density.Likelihood
import RePPL.Inference.Density.Kind
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Weighted.Estimators.RatioSupport
public import RePPL.Inference.Exact.Enumerate.Dense
public import RePPL.Distributions.Categorical.Call
public import Probability.Measure.Integral.Lebesgue.Zero
public import Probability.Measure.Kernel.Composition

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Measure

open Probability.Real

variable {α β : Type} {source : Space α} {target : Space β}

theorem branch_absolutelyContinuous_bind (selector : Measure source)
    (continuation : Kernel source target) (branch : α)
    (charged : selector (Set.singleton branch) ≠ ENNReal.zero) :
    AbsolutelyContinuous (continuation branch) (selector.bind continuation) := by
  intro region measurable zero
  rw [bind_apply _ _ measurable] at zero
  have vanishing := ae_zero_of_lintegral_eq_zero (continuation.measurable measurable) zero
  by_cases positive : continuation branch region = ENNReal.zero
  · exact positive
  · exact False.elim (charged (Measure.NullSet.mono vanishing fun {point} member => by
      change point = branch at member
      rw [member]
      exact positive))

end Probability.Measure.Measure

namespace RePPL.Inference.Weighted.Estimators.BranchSupport

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space Density.Densities.Condition Density.Kind Density.Likelihood Density.Range Density.Range.Interval Exact.Requests Exact.Attempt Exact.Church Density.Request Exact.Deterministic Exact.Encoded Exact.Forms.MonteCarlo Exact.Mass Exact.Plan Exact.Presentation Exact.Tools Exact.Weighting Probability.Measure Probability.Real
open RePPL.Ch.Meaning.Safe.FirstOrder

variable {context : Ctx} {first ty : Ty} {left right : Grade}
  {environment : FirstOrderContext context} {selected : FirstOrder first} {result : FirstOrder ty}
  {selector : Code context left first} {body : Code (first :: context) right ty}

theorem bind_branch_support
    (whole : FirstOrderInterpretation environment result (.bind selector body))
    (continuation : FirstOrderInterpretation (FirstOrderContext.cons selected environment) result
      body)
    (input : Env base context) (branch : first.denote base)
    (charged : (whole.source (a := selected)).kernel input (Set.singleton branch) ≠ ENNReal.zero) :
    Measure.AbsolutelyContinuous (continuation.kernel (branch, input)) (whole.kernel input) := by
  rw [FirstOrderInterpretation.kernel_bind_apply selected whole continuation input]
  exact Measure.branch_absolutelyContinuous_bind _ _ branch charged

end RePPL.Inference.Weighted.Estimators.BranchSupport

namespace RePPL.Ch

def Syntax.Core.Code.branchMixture {context : Ctx} {selected result : Type.Ty}
    (selector : Code context .prob selected) (pick : Val (selected :: context) .bool)
    (first second : Code context .prob result) : Code context .prob result :=
  ch% do
    let choice ← selector
    if pick choice then first else second

end RePPL.Ch

namespace RePPL.Inference.Weighted.Estimators.BranchSupport

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space Density.Densities.Condition Density.Kind Density.Likelihood Density.Range Density.Range.Interval Exact.Requests Exact.Attempt Exact.Church Density.Request Exact.Deterministic Exact.Encoded Exact.Forms.MonteCarlo Exact.Mass Exact.Plan Exact.Presentation Exact.Tools Exact.Weighting Probability.Measure Probability.Real
open RePPL.Ch.Meaning.Safe.FirstOrder

variable {context : Ctx} {selected result : Ty} {environment : FirstOrderContext context}
  {selection : FirstOrder selected} {outcome : FirstOrder result}
  {selector : Code context .prob selected} {pick : Val (selected :: context) .bool}
  {first second : Code context .prob result}

theorem branchMixture_support
    (whole : FirstOrderInterpretation environment outcome
      (Code.branchMixture selector pick first second))
    (firstMeaning : FirstOrderInterpretation environment outcome first)
    (secondMeaning : FirstOrderInterpretation environment outcome second) (pure : Pure pick)
    (input : Env base context) (branch : selected.denote base)
    (charged : (whole.source (a := selection)).kernel input (Set.singleton branch) ≠ ENNReal.zero)
    (picked : pick.eval base pure (branch, input) = true) :
    Measure.AbsolutelyContinuous (firstMeaning.kernel input) (whole.kernel input) := by
  let intoBranch : Renaming context (.unit :: selected :: context) :=
    Renaming.skip .unit (Renaming.weaken selected)
  let branchEnv := FirstOrderContext.cons .unit (.cons selection environment)
  let firstExtended := firstMeaning.rename intoBranch branchEnv
  let secondExtended := secondMeaning.rename intoBranch branchEnv
  have tagPure : Pure (.ite pick (.inl .unit) (.inr .unit)) := by
    simpa only [Core.Pure, Phrase.admitted, Ty.total_step, Bool.and_true, Bool.true_and] using pure
  let body := FirstOrderInterpretation.sumCases (e := .cons selection environment) .unit .unit
    tagPure firstExtended secondExtended
  have branchLaw : body.kernel (branch, input) = firstMeaning.kernel input := by
    rw [FirstOrderInterpretation.kernel_sumCases_apply .unit .unit body firstExtended secondExtended
        tagPure]
    have tag :
        (.ite pick (.inl .unit) (.inr .unit) : Val (selected :: context) (.sum .unit .unit)).eval
              base tagPure (branch, input) = (Sum.inl () : Unit ⊕ Unit) := by
      simp only [phrase_eval]
      rw [picked]
    rw [tag]
    change firstExtended.kernel ((), branch, input) = _
    rw [FirstOrderInterpretation.kernel_rename_apply _ firstMeaning, Renaming.eval_skip,
      Renaming.eval_weaken]
  rw [← branchLaw]
  intro region measurable zero
  exact bind_branch_support whole body input branch charged measurable zero

end RePPL.Inference.Weighted.Estimators.BranchSupport

namespace RePPL.Inference.Weighted.Estimators.BranchSupport

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space Probability.Measure Probability.Real Probability.Analysis

variable (count : Nat) [NeZero count]

theorem laneDraw_charged (weights : Shape.Index [count] → NNReal) (lane : Shape.Index [count])
    (positive : weights lane ≠ NNReal.zero) :
    laneDraw count weights (Set.singleton lane) ≠ ENNReal.zero := by
  have total : laneTotal count weights ≠ NNReal.zero := by
    intro zero
    exact positive (Exact.Enumerate.Universe.weight_zero_of_total _ weights zero lane
      ((indexLanes count).enumeration.complete lane))
  change laneDraw count weights (fun other => other = lane) ≠ ENNReal.zero
  rw [laneDraw_positive count weights total,
    categorical_apply_category (indexLanes count).enumeration, categoricalShare]
  intro zero
  have divided : NNReal.div (weights lane) (laneTotal count weights) = NNReal.zero :=
    ENNReal.finite_injective zero
  have cancel := NNReal.div_mul_cancel (weights lane) total
  rw [divided, NNReal.zero_mul] at cancel
  exact positive cancel.symm

theorem call_charged {context : Ctx} {environment : FirstOrderContext context}
    {weights : Val context (.tensor [count] (.real .nonneg))}
    (evidence : ValueEvidence environment (.tensor [count] (.real .nonneg)) weights)
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (Distributions.Categorical.Code.code count weights))
    (input : Env base context) (lane : Shape.Index [count])
    (positive : weights.eval base evidence.pure input lane ≠ NNReal.zero) :
    reading.kernel input (Set.singleton lane) ≠ ENNReal.zero := by
  rw [Distributions.Categorical.Call.call_law count evidence reading]
  change laneDraw count (weights.eval base evidence.pure input) (Set.singleton lane) ≠ ENNReal.zero
  exact laneDraw_charged count _ lane positive

theorem code_charged {context : Ctx} {environment : FirstOrderContext context}
    {weights : Val context (.tensor [count] (.real .nonneg))}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (Distributions.Categorical.Code.code count weights))
    (pure : Core.Pure weights) (input : Env base context) (lane : Shape.Index [count])
    (charged : weights.eval base pure input lane ≠ NNReal.zero) :
    reading.kernel input (Set.singleton lane) ≠ ENNReal.zero := by
  rw [Distributions.Categorical.Law.code_reading pure reading input]
  exact laneDraw_charged count _ lane charged

end RePPL.Inference.Weighted.Estimators.BranchSupport
