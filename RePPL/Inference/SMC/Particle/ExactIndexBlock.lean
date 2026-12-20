module
public meta import RePPL.Inference.Core.Tactic.SiteFold
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.SMC.Particle.ConditionalExactBlock
public import RePPL.Ch.Carrier.Lanes
public import RePPL.Ch.Meaning.Reading.DerivedRead
public import RePPL.Inference.Density.Densities.Categorical
public import RePPL.Distributions.Categorical.Call

@[expose] public section

/-! An exact finite block over an index. Its Church weights are one tensor,
summed once for the mass and read by the categorical sampler. The block is the
sampler scored by that mass, so its normalization certificate does not pass
through the rational finite evaluator. -/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Particle.ExactIndexBlock

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Encoded RePPL.Distributions.Categorical.Law RePPL.Distributions.Categorical.Code
open Probability.Measure Probability.Inference Probability.Real

variable {context : Ctx} {environment : FirstOrderContext context} {count : Nat} [NeZero count]

/-- The sum of the exact block's Church weights. -/
def indexBlockMass (weights : ChurchValue environment (.tensor [count] (.real .nonneg))) :
    ChurchValue environment (.real .nonneg) where
  value := ch% sum weights.value
  evidence :=
    ⟨weights.evidence.pure,
      ValueMeasurable.reduce .sum (.real .nonneg rfl) weights.evidence.measurable⟩

/-- The free lane draws against the block's normalized weights. -/
def indexBlockSampler (weights : ChurchValue environment (.tensor [count] (.real .nonneg))) :
    Code context .prob (.index [count]) :=
  code count weights.value

/-- The exact block's measure, with one copy of its mass as the score. -/
def indexBlock (weights : ChurchValue environment (.tensor [count] (.real .nonneg))) :
    Code context .sfin (.index [count]) :=
  ch% do
    let index ← indexBlockSampler weights
    score (indexBlockMass weights).value
    return index

/-- Meaning of the categorical premise. -/
theorem indexBlockSamplerMeaning
    (weights : ChurchValue environment (.tensor [count] (.real .nonneg))) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (indexBlockSampler weights) :=
  ⟨code_safe (Meaning.Safe.of_pure weights.evidence.pure (region := _))⟩

/-- The Church sum is the categorical draw's total, on every base input. -/
theorem indexBlockMass_eval (weights : ChurchValue environment (.tensor [count] (.real .nonneg)))
    (input : Env base context) :
    (indexBlockMass weights).eval input = laneTotal count (weights.eval input) := by
  simp only [indexBlockMass, ChurchValue.eval, phrase_eval]
  change base.reduce (shape := [count]) .sum (.real .nonneg rfl) (weights.eval input) = _
  exact reduce_laneTotal count (weights.eval input)

/-- At positive Church sum, the categorical premise has the normalized lane
weights. This is a real-valued law, including weights containing `sqrt`. -/
theorem indexBlockSampler_positive
    (weights : ChurchValue environment (.tensor [count] (.real .nonneg))) (input : Env base context)
    (positive : (indexBlockMass weights).eval input ≠ NNReal.zero) :
    (indexBlockSamplerMeaning weights).kernel input =
      Probability.Analysis.categorical (indexLanes count).list (weights.eval input) := by
  exact (code_reading weights.evidence.pure (indexBlockSamplerMeaning weights) input).trans
    (laneDraw_positive count (weights.eval input) (indexBlockMass_eval weights input ▸ positive))

/-- Meaning of the scored exact block. -/
theorem indexBlockMeaning (weights : ChurchValue environment (.tensor [count] (.real .nonneg))) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.index [count])
      (indexBlock weights) :=
  Meaning.Safe.FirstOrder.FirstOrderInterpretation.bind (a := .index [count])
    (indexBlockSamplerMeaning weights)
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.bind (a := .unit)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.score
        (((indexBlockMass weights).value.admitted_rename _).trans
          (indexBlockMass weights).evidence.pure))
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret rfl))

/-- The scored block is its mass times its normalized sampler. -/
theorem indexBlock_apply (weights : ChurchValue environment (.tensor [count] (.real .nonneg)))
    (input : Env base context) :
    (indexBlockMeaning weights).kernel input =
      Measure.smul (ENNReal.finite ((indexBlockMass weights).eval input))
        ((indexBlockSamplerMeaning weights).kernel input) := by
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_condition_apply
      (indexBlockMeaning weights) (indexBlockSamplerMeaning weights)
      ((⟨Meaning.Safe.score (Meaning.Safe.of_pure
          (((indexBlockMass weights).value.admitted_rename _).trans
            (indexBlockMass weights).evidence.pure)
          _)⟩ :
          Meaning.Safe.FirstOrder.FirstOrderInterpretation _ .unit
            (.score
              ((indexBlockMass weights).value.rename (Renaming.weaken (.index [count]))))).bind
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret rfl))
      (((indexBlockMass weights).value.admitted_rename _).trans
        (indexBlockMass weights).evidence.pure)
      input).trans
    ?_
  have constant : ∀ draw,
      ((indexBlockMass weights).value.rename (Renaming.weaken (.index [count]))).eval base
          (((indexBlockMass weights).value.admitted_rename (Renaming.weaken (.index [count]))).trans
            (indexBlockMass weights).evidence.pure)
          (draw, input) = (indexBlockMass weights).eval input := by
    intro draw
    simp only [Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
    rfl
  simp only [Phrase.weaken, constant]
  exact Measure.withDensity_const _ _

/-- Every block fiber has exactly the Church sum as its total mass. -/
theorem indexBlock_total (weights : ChurchValue environment (.tensor [count] (.real .nonneg)))
    (input : Env base context) :
    (indexBlockMeaning weights).kernel input Set.univ =
      ENNReal.finite ((indexBlockMass weights).eval input) := by
  rw [indexBlock_apply]
  calc
    _ = ENNReal.mul (ENNReal.finite ((indexBlockMass weights).eval input))
        (((indexBlockSamplerMeaning weights).kernel input) Set.univ) :=
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _)
    _ = _ := by
      rw [((indexBlockSamplerMeaning weights).kernel_isProbability input).univ_eq_one,
        ENNReal.mul_one]

/-- At positive mass the categorical sampler is the block's normalization.
At zero mass the normalized request places no condition on the sampler. -/
theorem indexBlock_normalized (weights : ChurchValue environment (.tensor [count] (.real .nonneg)))
    (input : Env base context) (nonzero : (indexBlockMass weights).eval input ≠ NNReal.zero) :
    (indexBlockSamplerMeaning weights).kernel input =
      Measure.normalize ((indexBlockMeaning weights).kernel input)
        (Measure.IsNormalizable.of_finite_mass (indexBlock_total weights input) nonzero) := by
  symm
  apply Measure.normalize_eq_of_smul_eq
  rw [indexBlock_total, indexBlock_apply]

/-- The two premise answers, once for any indexed block with real Church
weights. The first is the Church sum; the second is categorical over the same
tensor. Any prior path target can use the conditional exact-block template. -/
@[macro_inline] def conditionalIndexBlock {α : Type} {source : Space α} {outer : Ctx}
    {outerEnvironment : FirstOrderContext outer} {current : Ty} {currentType : FirstOrder current}
    {encoding : Encoding source outerEnvironment} {extent : Nat} {target : outer ⊢ Measure current}
    (weights : ChurchValue (FirstOrderContext.cons currentType outerEnvironment)
      (.tensor [count] (.real .nonneg)))
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    Gibbs.Encoded.ConditionalMoveAnswer extent source outerEnvironment
      (Gibbs.extendPathProgram (extent + 1) (indexBlockSampler weights)
        (Gibbs.pathDensity outerEnvironment currentType (.index [count])
          (ConditionalExactBlock.blockStepMass (environment := outerEnvironment)
            (currentType := currentType) (nextType := .index [count])
            (indexBlockMass weights))).value)
      target (Gibbs.pathProgram target (indexBlock weights)) encoding :=
  ConditionalExactBlock.conditionalExactBlock (indexBlockMeaning weights)
    (indexBlockSamplerMeaning weights) (indexBlockMass weights) (indexBlock_total weights)
    (indexBlock_normalized weights) targetSafe

end RePPL.Inference.SMC.Particle.ExactIndexBlock
