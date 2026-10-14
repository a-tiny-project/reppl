import RePPL.Ag.Continuous.Registry
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ch.Semantics.Lanes
import RePPL.Distributions.Categorical.Call
import Trust.Claim

/-! The density of the categorical draw against counting measure.

`Code.categorical weights` draws a lane of `[count]`. Its law is discrete, so
its density is against counting measure on the lanes, `laneCounting`, and the
density at a lane is the mass the draw puts on it, `laneMass`: the lane's
share `w_i / Σ w` at positive total, and `1 / count` at total zero.

* `categorical_isDensity` is the library fact: a categorical law over a list
  has its shares as its density against one unit of mass at each listed
  category.
* `categoricalCertificate` is the density of `Code.categorical weights` at every
  encoded point, registered under `@[church]` so `derive` finds it at the draw.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Real.Construction
open Problib.Analysis Problib.Inference
open Ch Ch.Semantics
open RePPL.Distributions.Categorical

/-- A categorical law has its shares as its density against one unit of mass
at each listed category. -/
@[trust_claim] theorem categorical_isDensity {ι : Type} (categories : List ι) (weights : ι → NNReal) :
    Measure.IsDensity (categorical categories weights)
      (Measure.listSum (categories.map (Measure.dirac (Space.discrete ι))))
      (categoricalShare categories weights) := by
  apply Measure.ext
  intro set setMeasurable
  rw [categorical_apply, Measure.withDensity_apply _ _ setMeasurable,
    ← lintegral_indicator _ set setMeasurable, lintegral_listSum, List.map_map]
  apply congrArg ENNReal.additiveLaws.listSum
  apply List.map_congr_left
  intro category _
  show _ = lintegral (Measure.dirac _ category) _
  rw [lintegral_dirac _ _
    (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
  by_cases member : set category
  · rw [Measure.dirac_apply_of_mem _ _ setMeasurable member, ENNReal.mul_one,
      ennrealIndicator_of_mem member]
  · rw [Measure.dirac_apply_of_not_mem _ _ setMeasurable member, ENNReal.mul_zero,
      ennrealIndicator_of_not_mem member]

variable (count : Nat) [NeZero count]

/-- Counting measure on the lanes: one unit of mass at each lane. -/
@[trust_claim] noncomputable def laneCounting : Measure (Space.discrete (Shape.Index [count])) :=
  Measure.listSum ((indexLanes count).list.map (Measure.dirac _))

/-- The draw has its lane masses as its density against counting measure. -/
@[trust_claim] theorem laneDraw_isDensity (weights : Shape.Index [count] → NNReal) :
    Measure.IsDensity (laneDraw count weights) (laneCounting count) (laneMass count weights) := by
  rw [laneDraw_categorical]
  exact categorical_isDensity _ _

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The lane masses read at every encoded point are jointly measurable: each
lane's mass is the draw's kernel at one lane, and the lanes are countable. -/
@[trust_claim] theorem laneMass_measurable {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source (Space.discrete (Shape.Index [count])))
      (fun pair => laneMass count (weights.eval base evidence.pure (encode pair.1)) pair.2) := by
  have sections : ∀ lane, ENNRealMeasurable source
      (fun input => laneMass count (weights.eval base evidence.pure (encode input)) lane) := by
    intro lane
    have equal :
        (fun input => laneMass count (weights.eval base evidence.pure (encode input)) lane) =
        fun input => (laneDraw count).precomp _ (MeasurableMap.comp evidence.measurable measurable)
          input (fun other => other = lane) := by
      funext input
      rw [Kernel.precomp_apply]
      exact laneMass_eq count _ lane
    rw [equal]
    exact Kernel.measurable _ (Space.discrete_measurable _)
  have uncurried : MeasurableMap (Space.product (Space.discrete (Shape.Index [count])) source)
      ennrealBorel (fun pair =>
        laneMass count (weights.eval base evidence.pure (encode pair.2)) pair.1) :=
    MeasurableMap.uncurry_of_countable_first
    (source := source) (target := ennrealBorel) (indexLanes count).position
    (indexLanes count).position_injective
    (function := fun lane input =>
      laneMass count (weights.eval base evidence.pure (encode input)) lane)
    fun lane => (sections lane).measurableMap
  exact ENNRealMeasurable.comp
    (map := fun pair : Shape.Index [count] × α =>
      laneMass count (weights.eval base evidence.pure (encode pair.2)) pair.1)
    (before := fun pair : α × Shape.Index [count] => (pair.2, pair.1))
    (ENNRealMeasurable.of_measurableMap uncurried)
    (Space.pair_measurable (Space.second_measurable _ _) (Space.first_measurable _ _))

/-- The lane masses of the draw at every encoded point. -/
@[trust_claim] noncomputable def categoricalDensity {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights)
    (encode : α → Env base context) : α → Shape.Index [count] → ENNReal :=
  fun parameter => laneMass count (weights.eval base evidence.pure (encode parameter))

/-- The density of `Code.categorical weights` against counting measure on the
lanes, at every encoded point: each lane's share of the weights, and `1 / count`
at total weight zero. -/
@[church, trust_claim]
noncomputable def categoricalCertificate {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights)
    (interpretation : Interpretation environment (.index [count]) (Code.categorical weights))
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source (laneCounting count)) where
  density := categoricalDensity count evidence encode
  density_measurable := laneMass_measurable count evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.meaning.kernel (encode parameter)) (laneCounting count) _
    rw [interpretation.unique
      (Interpretation.categorical count environment weights evidence.measurable),
      Interpretation.categorical, Meaning.categorical_apply]
    exact laneDraw_isDensity count _

/-- The derived call's density uses its one law and the existing lane masses,
including the uniform fallback at zero total. -/
@[church, trust_claim] noncomputable def categoricalCallCertificate {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights)
    (interpretation : Interpretation environment (.index [count]) (code count weights))
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source (laneCounting count)) where
  density := categoricalDensity count evidence encode
  density_measurable := laneMass_measurable count evidence encode measurable
  reconstruct parameter := by
    rw [call_law count evidence interpretation, Kernel.precomp_apply, Kernel.precomp_apply]
    exact laneDraw_isDensity count _

attribute [church] callInterpretation call_law
attribute [spelling] RePPL.Distributions.Categorical.code

/-! ### Realizer -/

/-- The weights the draw reads, as Church: the weights at positive total, and
one per lane at total zero. -/
@[trust_claim] def laneWeightsValue {context : Ctx} (weights : context ⊢ ℝ≥0^[count]) :
    context ⊢ ℝ≥0^[count] :=
  .ite (.realLt (.real 0) (.nnrealToReal (.reduce .sum .nnreal weights))) weights
    (.tabulate (.nnrat 1))

/-- A lane's share of the weights the draw reads, as Church. The lane is the
head of the context. -/
@[trust_claim] def laneShareValue {context : Ctx} (weights : context ⊢ ℝ≥0^[count]) :
    (context, Fin [count]) ⊢ ℝ≥0 :=
  let read := (laneWeightsValue count weights).rename (Renaming.weaken (.index [count]))
  .toNNReal (.realDiv (.nnrealToReal (.tensorIndex read (.var .head)))
    (.nnrealToReal (.reduce .sum .nnreal read)))

/-- The weights the draw reads are measurable in the environment. -/
@[trust_claim] def laneWeightsEvidence {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights) :
    ValueEvidence environment (.tensor [count] .nnreal) (laneWeightsValue count weights) :=
  ⟨_, ValueMeasurable.ite
    (ValueMeasurable.realLt (ValueMeasurable.real _ _)
      (ValueMeasurable.nnrealToReal
        (ValueMeasurable.reduce (elementType := .nnreal) .sum .nnreal evidence.measurable)))
    evidence.measurable (ValueMeasurable.tabulate (ValueMeasurable.nnrat _ _))⟩

/-- A lane's share as a delivered Church value over the lane and the
environment. -/
@[trust_claim] def laneShare {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights) :
    ChurchValue (FirstOrderContext.cons (.index [count]) environment) .nnreal :=
  ⟨laneShareValue count weights,
    ⟨_, ValueMeasurable.toNNReal (ValueMeasurable.realDiv
      (ValueMeasurable.nnrealToReal (ValueMeasurable.tensorIndex
        (ValueMeasurable.rename (laneWeightsEvidence count evidence).measurable
          (FirstOrderContext.cons (.index [count]) environment) (Renaming.weaken (.index [count])))
        (ValueMeasurable.var _ .head)))
      (ValueMeasurable.nnrealToReal (ValueMeasurable.reduce (elementType := .nnreal) .sum .nnreal
        (ValueMeasurable.rename (laneWeightsEvidence count evidence).measurable
          (FirstOrderContext.cons (.index [count]) environment)
          (Renaming.weaken (.index [count]))))))⟩⟩

/-- The weights Church reads are the weights the draw reads. -/
@[trust_claim] theorem laneWeightsValue_eval {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights)
    (input : Env base context) :
    (laneWeightsValue count weights).eval base (laneWeightsEvidence count evidence).pure input =
      laneWeights count (weights.eval base evidence.pure input) := by
  unfold laneWeights
  by_cases zero : laneTotal count (weights.eval base evidence.pure input) = NNReal.zero
  · rw [ite_eq_left zero]
    simp only [laneWeightsValue, Phrase.eval, BinaryOp.eval, UnaryOp.eval]
    rw [reduce_laneTotal, laneTotal_test_zero count _ zero]
    rfl
  · rw [ite_eq_right zero]
    simp only [laneWeightsValue, Phrase.eval, BinaryOp.eval, UnaryOp.eval]
    rw [reduce_laneTotal, laneTotal_test_positive count _ zero]

/-- A lane's share, as Church reads it, is the draw's mass at the lane. -/
@[trust_claim] theorem laneShare_eval {weights : context ⊢ ℝ≥0^[count]}
    (evidence : ValueEvidence environment (.tensor [count] .nnreal) weights)
    (lane : Shape.Index [count]) (input : Env base context) :
    ENNReal.finite ((laneShare count evidence).eval (lane, input)) =
      laneMass count (weights.eval base evidence.pure input) lane := by
  have read : ∀ pure, ((laneWeightsValue count weights).rename
      (Renaming.weaken (.index [count]))).eval base pure (lane, input) =
        laneWeights count (weights.eval base evidence.pure input) := by
    intro pure
    rw [Phrase.eval_rename]
    refine Eq.trans ?_ (laneWeightsValue_eval count evidence input)
    change (laneWeightsValue count weights).eval base (laneWeightsEvidence count evidence).pure
      (Renaming.eval base (Renaming.weaken (.index [count])) (lane, input)) = _
    rw [Renaming.eval_weaken]
  unfold ChurchValue.eval laneShare laneShareValue
  simp only [Phrase.eval, BinaryOp.eval, UnaryOp.eval]
  rw [read, reduce_laneTotal]
  let lw := laneWeights count (weights.eval base evidence.pure input)
  show ENNReal.finite (NNReal.ofReal (Dedekind.div (lw lane).toReal (laneTotal count lw).toReal)) =
    ENNReal.finite (NNReal.div (lw lane) (laneTotal count lw))
  apply congrArg ENNReal.finite
  apply NNReal.ext
  rw [NNReal.toReal_div]
  exact NNReal.toReal_ofReal
    (Dedekind.div_nonnegative (lw lane).property (laneTotal count lw).property)

/-- The density of the categorical draw as a Church value over the lane: the
lane's share of the weights the draw reads. -/
@[church, macro_inline, trust_claim]
def categoricalValueRealizer {weights : context ⊢ ℝ≥0^[count]}
    {evidence : ValueEvidence environment (.tensor [count] .nnreal) weights}
    {encode : α → Env base context} :
    Realizer (churchDensityFamily environment (.index [count]) encode)
      (categoricalDensity count evidence encode) :=
  ⟨laneShare count evidence, fun parameter lane =>
    laneShare_eval count evidence lane (encode parameter)⟩

/-- The density of the categorical draw as Church code returning that value. -/
@[church, macro_inline, trust_claim]
def categoricalRealizer {weights : context ⊢ ℝ≥0^[count]}
    {evidence : ValueEvidence environment (.tensor [count] .nnreal) weights}
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment (.index [count]) encode)
      (categoricalDensity count evidence encode) :=
  densityValueRealizer (categoricalValueRealizer count)

end RePPL.Ag.Continuous
