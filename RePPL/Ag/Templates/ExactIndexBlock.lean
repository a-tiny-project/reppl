import RePPL.Ag.Templates.ConditionalExactBlock
import RePPL.Ch.Semantics.Lanes
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ag.Continuous.Categorical

/-! An exact finite block over an index. Its Church weights are one tensor,
summed once for the mass and read by the categorical sampler. The block is the
sampler scored by that mass, so its normalization certificate does not pass
through the rational finite evaluator. -/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous RePPL.Distributions.Categorical
open Problib.Measure Problib.Inference Problib.Real

variable {context : Ctx} {environment : FirstOrderContext context}
  {count : Nat} [NeZero count]

/-- The sum of the exact block's Church weights. -/
def indexBlockMass (weights : ChurchValue environment (.tensor [count] .nnreal)) :
    ChurchValue environment .nnreal where
  value := .reduce .sum .nnreal weights.value
  evidence := ⟨weights.evidence.pure,
    ValueMeasurable.reduce .sum .nnreal weights.evidence.measurable⟩

/-- The free lane draws against the block's normalized weights. -/
def indexBlockSampler (weights : ChurchValue environment (.tensor [count] .nnreal)) :
    Code context .prob (.index [count]) :=
  Code.categorical weights.value

/-- The exact block's measure, with one copy of its mass as the score. -/
def indexBlock (weights : ChurchValue environment (.tensor [count] .nnreal)) :
    Code context .sfin (.index [count]) :=
  Code.condition (indexBlockSampler weights)
    ((indexBlockMass weights).value.rename (Renaming.weaken (.index [count])))

/-- Meaning of the categorical premise. -/
noncomputable def indexBlockSamplerMeaning
    (weights : ChurchValue environment (.tensor [count] .nnreal)) :
    Interpretation environment (.index [count]) (indexBlockSampler weights) :=
  Interpretation.categorical count environment weights.value weights.evidence.measurable

/-- The Church sum is the categorical draw's total, on every base input. -/
theorem indexBlockMass_eval
    (weights : ChurchValue environment (.tensor [count] .nnreal))
    (input : Env base context) :
    (indexBlockMass weights).eval input =
      laneTotal count (weights.eval input) := by
  change base.reduce (shape := [count]) .sum .nnreal (weights.eval input) = _
  exact reduce_laneTotal count (weights.eval input)

/-- At positive Church sum, the categorical premise has the normalized lane
weights. This is a real-valued law, including weights containing `sqrt`. -/
theorem indexBlockSampler_positive
    (weights : ChurchValue environment (.tensor [count] .nnreal))
    (input : Env base context)
    (positive : (indexBlockMass weights).eval input ≠ NNReal.zero) :
    ⟦indexBlockSamplerMeaning weights⟧ input =
      Problib.Analysis.categorical (indexLanes count).list (weights.eval input) := by
  change laneDraw count (weights.eval input) = _
  exact laneDraw_positive count (weights.eval input)
    (indexBlockMass_eval weights input ▸ positive)

/-- Meaning of the scored exact block. -/
noncomputable def indexBlockMeaning
    (weights : ChurchValue environment (.tensor [count] .nnreal)) :
    Interpretation environment (.index [count]) (indexBlock weights) :=
  (indexBlockSamplerMeaning weights).condition
    ((indexBlockMass weights).value.rename (Renaming.weaken (.index [count])))
    (ValueMeasurable.rename (indexBlockMass weights).evidence.measurable
      (FirstOrderContext.cons (.index [count]) environment)
      (Renaming.weaken (.index [count])))

/-- The scored block is its mass times its normalized sampler. -/
theorem indexBlock_apply
    (weights : ChurchValue environment (.tensor [count] .nnreal))
    (input : Env base context) :
    ⟦indexBlockMeaning weights⟧ input =
      Measure.smul (ENNReal.finite ((indexBlockMass weights).eval input))
        (⟦indexBlockSamplerMeaning weights⟧ input) := by
  unfold indexBlockMeaning
  rw [Interpretation.condition_apply (indexBlockSamplerMeaning weights)
    ((indexBlockMass weights).value.rename (Renaming.weaken (.index [count])))
    (ValueMeasurable.rename (indexBlockMass weights).evidence.measurable
      (FirstOrderContext.cons (.index [count]) environment)
      (Renaming.weaken (.index [count]))) input]
  have constant : ∀ draw, ((indexBlockMass weights).value.rename
      (Renaming.weaken (.index [count]))).eval base
      (((indexBlockMass weights).value.admitted_rename
        (Renaming.weaken (.index [count]))).trans
        (indexBlockMass weights).evidence.pure) (draw, input) =
      (indexBlockMass weights).eval input := by
    intro draw
    simp only [Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
    rfl
  simp only [constant]
  exact Measure.withDensity_const _ _

/-- Every block fiber has exactly the Church sum as its total mass. -/
theorem indexBlock_total
    (weights : ChurchValue environment (.tensor [count] .nnreal))
    (input : Env base context) :
    ⟦indexBlockMeaning weights⟧ input Set.univ =
      ENNReal.finite ((indexBlockMass weights).eval input) := by
  rw [indexBlock_apply]
  calc
    _ = ENNReal.mul (ENNReal.finite ((indexBlockMass weights).eval input))
        ((⟦indexBlockSamplerMeaning weights⟧ input) Set.univ) :=
      Measure.smul_apply_measurable _ _ (Space.discrete_measurable _)
    _ = _ := by
      rw [(Interpretation.probability (indexBlockSamplerMeaning weights) input).univ_eq_one,
        ENNReal.mul_one]

/-- At positive mass the categorical sampler is the block's normalization.
At zero mass the normalized request places no condition on the sampler. -/
theorem indexBlock_normalized
    (weights : ChurchValue environment (.tensor [count] .nnreal))
    (input : Env base context)
    (nonzero : (indexBlockMass weights).eval input ≠ NNReal.zero) :
    ⟦indexBlockSamplerMeaning weights⟧ input =
      Measure.normalize (⟦indexBlockMeaning weights⟧ input)
        (Measure.IsNormalizable.of_finite_mass (indexBlock_total weights input) nonzero) := by
  symm
  apply Measure.normalize_eq_of_smul_eq
  rw [indexBlock_total, indexBlock_apply]

/-- The total premise at the interpretation selected by a template call. -/
theorem indexBlock_total_chosen
    (weights : ChurchValue environment (.tensor [count] .nnreal))
    (input : Env base context) :
    ⟦chosen ⟨indexBlockMeaning weights⟩⟧ input Set.univ =
      ENNReal.finite ((indexBlockMass weights).eval input) := by
  rw [chosen_intro (indexBlockMeaning weights)]
  exact indexBlock_total weights input

/-- The normalized-sampler premise at the interpretations selected by a
template call. -/
theorem indexBlock_normalized_chosen
    (weights : ChurchValue environment (.tensor [count] .nnreal))
    (input : Env base context)
    (nonzero : (indexBlockMass weights).eval input ≠ NNReal.zero) :
    ⟦chosen ⟨indexBlockSamplerMeaning weights⟩⟧ input =
      Measure.normalize (⟦chosen ⟨indexBlockMeaning weights⟩⟧ input)
        (Measure.IsNormalizable.of_finite_mass
          (indexBlock_total_chosen weights input) nonzero) := by
  have blockEq : ⟦chosen ⟨indexBlockMeaning weights⟩⟧ input =
      ⟦indexBlockMeaning weights⟧ input :=
    congrArg (fun kernel => kernel input) (chosen_intro (indexBlockMeaning weights))
  have samplerEq : ⟦chosen ⟨indexBlockSamplerMeaning weights⟩⟧ input =
      ⟦indexBlockSamplerMeaning weights⟧ input :=
    congrArg (fun kernel => kernel input) (chosen_intro (indexBlockSamplerMeaning weights))
  calc
    _ = ⟦indexBlockSamplerMeaning weights⟧ input := samplerEq
    _ = Measure.normalize (⟦indexBlockMeaning weights⟧ input)
          (Measure.IsNormalizable.of_finite_mass (indexBlock_total weights input)
            nonzero) := indexBlock_normalized weights input nonzero
    _ = _ := Measure.normalize_congr blockEq.symm _ _

/-- The two premise answers, once for any indexed block with real Church
weights. The first is the Church sum; the second is categorical over the same
tensor. Any prior path target can use the conditional exact-block template. -/
@[macro_inline] def conditionalIndexBlock
    {α : Type} {source : Space α} {outer : Ctx}
    {outerEnvironment : FirstOrderContext outer}
    {current : Ty} {currentType : FirstOrder current}
    {encoding : Encoding source outerEnvironment}
    {extent : Nat} {target : outer ⊢ Measure current}
    (targetMeaning : Nonempty (Interpretation outerEnvironment currentType target))
    (weights : ChurchValue (FirstOrderContext.cons currentType outerEnvironment)
      (.tensor [count] .nnreal)) :
    Encoded.ConditionalMoveAnswer extent source outerEnvironment currentType
      (.product currentType (.index [count]))
      (extendPathProgram (extent + 1) (indexBlockSampler weights)
        (pathDensity outerEnvironment currentType (.index [count])
          (blockStepMass (environment := outerEnvironment) (currentType := currentType)
            (nextType := .index [count]) (indexBlockMass weights))).value)
      target (pathProgram target (indexBlock weights)) encoding :=
  conditionalExactBlock targetMeaning ⟨indexBlockMeaning weights⟩
    ⟨indexBlockSamplerMeaning weights⟩ (indexBlockMass weights)
    (indexBlock_total_chosen weights) (indexBlock_normalized_chosen weights)

end RePPL.Ag.Templates
