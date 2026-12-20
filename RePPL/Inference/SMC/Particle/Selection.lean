module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Distributions.Categorical.Call

public import RePPL.Ch.Meaning.Measurable.WeightQuotient
public import RePPL.Inference.SMC.Particle.Gibbs
public import RePPL.Inference.Weighted.Estimators.Estimate
public import Probability.Inference.Population.SelectionPaired
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! The law of a resampled particle.

`Code.select count population` runs a population program and draws one lane
by weight, uniformly at total weight zero. Its law `S` has no closed form, but
a forward population paired with its conditional law (`csmc`) gives `S` two
estimators, both from the identity `P(particles, k) = C(rest, k | x) · γ(x) / Ẑ`
of a resampled population:

* `strictSelectionReciprocal`: run the forward population, select lane `k`,
  and weigh `x_k` by `Ẑ / γ(x_k)`. The weighted draw is properly weighted for
  the reference restricted to where `S`'s density is positive
  (`selected_reciprocal_properlyWeighted`). The weight changes only the
  draw's second coordinate, so the drawn point follows `S`
  (`selectionReciprocal_marginal`). `selectionReciprocal` forgets that law.
* `selectionDensity`: at a point `x`, run the conditional program pinned there
  and return `γ(x) / Ẑ_c`. Its mean is `S`'s density at `x`
  (`selected_density_unbiased`).

Both read `S` through its density `x ↦ γ(x) · E_{C(x)}[1/Ẑ]` against the
target's reference (`selected_density`), which holds only when the total
weight is positive almost surely (`selected_eq_positive`). Without it the
estimate fails (`selection_positive_necessary`), so both templates take that
premise. Neither is registered: no goal fixes the forward program they pair
with.
-/

set_option autoImplicit false

namespace RePPL.Ch

open RePPL.Inference.Weighted.Estimate RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded RePPL.Inference.Core RePPL.Inference.SMC.Particle.Gibbs RePPL.Inference.SMC.Particle.Lanes

variable {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} (count : Nat)

/-- The lane's value with the population's mean weight. The context is the
lane, then the population. -/
def Syntax.Core.Code.selectedPair : (context, populationTy count ty, Fin [count]) ⊢ ty × ℝ≥0 :=
  ch% population, lane ⊢
    ((population[lane]).1, ((meanWeightValue count).rename (Binding.Renaming.weaken (.index [count]))))

/-- The reciprocal weight `Ẑ / γ(x)` at the selected value `x`, with `1 / γ(x)`
as `Code.weightQuotient` of `1` over `γ(x)`. It returns `0` at `γ(x) = 0`, and the
template claims nothing there: the selected value is drawn by weight, so the
lanes where `γ` vanishes are selected with probability zero. -/
def Syntax.Core.Code.reciprocalWeight (density : (context, ty) ⊢ ℝ≥0) :
    (context, ty × ℝ≥0, ty) ⊢ ty × ℝ≥0 :=
  let densityAt := density.rename
    (Binding.Renaming.lift (Binding.Renaming.weaken (Type.Ty.product ty (.real .nonneg))))
  let one : (context, ty × ℝ≥0, ty) ⊢ ℝ≥0 := ch% 1
  let reciprocal := Syntax.Core.Code.weightQuotient one Binding.Renaming.id densityAt
  ch% weighted, point ⊢ (point, weighted.2 * reciprocal)

variable [NeZero count]

/-- Draw a lane of the population at the head by weight, uniformly at total
weight zero, and return its value with the mean weight. -/
def Syntax.Core.Code.selectDraw : (context, populationTy count ty) ⊢ Prob (ty × ℝ≥0) :=
  ch% do
    let selected ← Distributions.Categorical.Code.code count (weightsValue count)
    return Syntax.Core.Code.selectedPair count

/-- Run a population program and select a lane by weight, with the mean
weight. -/
def Syntax.Core.Code.selectWeighted (population : context ⊢ Prob (populationTy count ty)) :
    context ⊢ Prob (ty × ℝ≥0) :=
  ch% do
    let sampled ← population
    Syntax.Core.Code.selectDraw count

/-- Run a population program and return the value of a lane selected by
weight. -/
def Syntax.Core.Code.select (population : context ⊢ Prob (populationTy count ty)) :
    context ⊢ Prob ty :=
  ch% do
    let selected ← Syntax.Core.Code.selectWeighted count population
    return selected.1

/-- The selected value weighted by `Ẑ / γ(x)`. -/
def Syntax.Core.Code.selectionReciprocal (population : context ⊢ Prob (populationTy count ty))
    (density : (context, ty) ⊢ ℝ≥0) : context ⊢ Prob (ty × ℝ≥0) :=
  ch% do
    let selected ← Syntax.Core.Code.selectWeighted count population
    let point := selected.1
    return Syntax.Core.Code.reciprocalWeight density

/-- The estimate `γ(x) / Ẑ_c`, with `1 / Ẑ_c` as `Code.weightQuotient`.
It returns `0` at `Ẑ_c = 0`, where the conditional run's lanes all weigh
zero: `0` is the zero law's answer there, so no claim is lost. -/
def Syntax.Core.Code.estimateValue (extent : Nat) (density : (context, ty) ⊢ ℝ≥0) :
    (context, ty, markedTy extent ty, populationTy (extent + 1) ty) ⊢ ℝ≥0 :=
  let densityAt := density.rename (Binding.Renaming.comp
    (Binding.Renaming.weaken (markedTy extent ty))
    (Binding.Renaming.weaken (populationTy (extent + 1) ty)))
  let one : (context, ty, markedTy extent ty, populationTy (extent + 1) ty) ⊢ ℝ≥0 := ch% 1
  let reciprocal :=
    Syntax.Core.Code.weightQuotient one Binding.Renaming.id (meanWeightValue (extent + 1))
  ch% densityAt * reciprocal

/-- The estimate `γ(x) / Ẑ_c` from a conditional program pinned at `x`. -/
def Syntax.Core.Code.selectionEstimate (extent : Nat)
    (conditional : Code (ty :: context) .prob (markedTy extent ty))
    (density : (context, ty) ⊢ ℝ≥0) : (context, ty) ⊢ Prob ℝ≥0 :=
  ch% do
    let marked ← conditional
    let population := marked.1
    return Syntax.Core.Code.estimateValue extent density

def Syntax.Core.Code.selectedDensityWeight (density : (context, ty) ⊢ ℝ≥0) :
    (context, ty × ℝ≥0, ty) ⊢ ty × ℝ≥0 :=
  let densityAt := density.rename
    (Binding.Renaming.lift (Binding.Renaming.weaken (Type.Ty.product ty (.real .nonneg))))
  let one : (context, ty × ℝ≥0, ty) ⊢ ℝ≥0 := ch% 1
  let denominator : (context, ty × ℝ≥0, ty) ⊢ ℝ≥0 := ch% weighted, point ⊢ weighted.2
  let reciprocal := Syntax.Core.Code.weightQuotient one Binding.Renaming.id denominator
  ch% weighted, point ⊢ (point, densityAt * reciprocal)

def Syntax.Core.Code.selectionPaired (population : context ⊢ Prob (populationTy count ty))
    (density : (context, ty) ⊢ ℝ≥0) : context ⊢ Prob (ty × ℝ≥0) :=
  ch% do
    let selected ← Syntax.Core.Code.selectWeighted count population
    let point := selected.1
    return Syntax.Core.Code.selectedDensityWeight density

end RePPL.Ch

namespace RePPL.Inference.SMC.Particle.Selection

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference Probability.Analysis
open RePPL.Inference.Weighted.Estimate RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Measurable.WeightQuotient Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-! ### Interpretations -/

section Interpretations

variable {context : Ctx} {ty : Ty} (count : Nat) [NeZero count]
  (environment : FirstOrderContext context) (result : FirstOrder ty)

/-- The selected lane's value with the mean weight, as a measurable value. -/
noncomputable def selectedPairEvidence :
    ValueEvidence
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count result) environment))
      (.product result (.real .nonneg)) (Code.selectedPair count) :=
  let laneEnvironment := FirstOrderContext.cons (.index [count])
    (FirstOrderContext.cons (populationType count result) environment)
  ⟨_,
    ValueMeasurable.pair
      (ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
        (ValueMeasurable.tensorIndex (elementType := .product result (.real .nonneg))
          (ValueMeasurable.var laneEnvironment (.tail .head))
          (ValueMeasurable.var laneEnvironment .head)))
      (ValueMeasurable.rename (meanWeightEvidence count environment result).measurable
        laneEnvironment (Renaming.weaken (.index [count])))⟩

/-- The draw by weight's reading. -/
theorem selectDrawFirstOrder :
    FirstOrderInterpretation (FirstOrderContext.cons (populationType count result) environment)
      (.product result (.real .nonneg)) (Code.selectDraw count) :=
  (Distributions.Categorical.Call.callInterpretation count
      (weightsEvidence count environment result)).bind
    (FirstOrderInterpretation.ret (selectedPairEvidence count environment result).pure)

/-- The draw by weight reads the lane the Church lane draw picks at the
weights, with the mean weight. -/
theorem selectDraw_apply (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) :
    (selectDrawFirstOrder count environment result).kernel (draws, input) =
      (laneDraw count fun lane => (draws lane).2).map
        (fun lane => ((draws lane).1, meanWeight (churchLanes count) draws))
        (show MeasurableMap (Space.discrete (Shape.Index [count]))
          (Space.product result.space nonnegativeBorel) _
          from fun _ => Space.discrete_measurable _) := by
  have raw : (selectDrawFirstOrder count environment result).kernel (draws, input) =
      (laneDraw count fun lane => (draws lane).2).map
        (fun lane => ((draws lane).1, meanWeight (churchLanes count) draws))
        (show MeasurableMap (Space.discrete (Shape.Index [count]))
          (FirstOrder.product result (.real .nonneg)).space _
          from fun _ => Space.discrete_measurable _) := by
    refine (FirstOrderInterpretation.kernel_bind_ret (.index [count])
        (selectedPairEvidence count environment result).pure
        (selectDrawFirstOrder count environment result)
        (FirstOrderInterpretation.ret (selectedPairEvidence count environment result).pure)
        (draws, input)
        (MeasurableMap.comp (selectedPairEvidence count environment result).measurable
          (section_pair_measurable
            (environment := FirstOrderContext.cons (populationType count result) environment)
            (FirstOrder.index [count]).space (draws, input)))).trans
      ?_
    rw [Distributions.Categorical.Law.code_reading (weightsEvidence count environment result).pure]
    refine map_congr_fun _ _ _ _
      (congrArg _ (by simp only [weightsValue, phrase_eval, Var.get] <;> rfl)) fun lane => ?_
    simp only [Code.selectedPair, phrase_eval, Var.get]
    change ((draws lane).1, ((meanWeightValue count).rename (Renaming.weaken (.index [count]))).eval
        base ((Phrase.admitted_rename _ _).trans (meanWeightEvidence count environment result).pure)
        (lane, draws, input)) = _
    rw [Phrase.eval_rename]
    simp only [JDen.comap]
    rw [Renaming.eval_weaken,
      meanWeight_eval count (meanWeightEvidence count environment result).pure]
  exact raw

/-- Run a population program and select a lane by weight. -/
theorem selectWeightedFirstOrder {population : context ⊢ Prob (populationTy count ty)}
    (populationMeaning : FirstOrderInterpretation environment (populationType count result)
      population) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Code.selectWeighted count population) :=
  populationMeaning.bind (selectDrawFirstOrder count environment result)

/-- The selected value's reading. -/
theorem selectFirstOrder {population : context ⊢ Prob (populationTy count ty)}
    (populationMeaning : FirstOrderInterpretation environment (populationType count result)
      population) : FirstOrderInterpretation environment result (Code.select count population) :=
  let value : ValueEvidence (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      result (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head)⟩
  (selectWeightedFirstOrder count environment result populationMeaning).bind
    (FirstOrderInterpretation.ret value.pure)

/-- The reciprocal weight at the selected value, as a measurable value. -/
noncomputable def reciprocalWeightEvidence
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    ValueEvidence
      (FirstOrderContext.cons result
        (FirstOrderContext.cons (.product result (.real .nonneg)) environment))
      (.product result (.real .nonneg)) (Code.reciprocalWeight density.value) :=
  let inner := FirstOrderContext.cons result
    (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
  ⟨_,
    ValueMeasurable.pair (ValueMeasurable.var inner .head)
      (ValueMeasurable.binary (resultType := FirstOrder.real .nonneg)
        (.mul (d := .nonneg) (e := .nonneg) rfl)
        (ValueMeasurable.snd (leftType := result) (rightType := (.real .nonneg))
          (ValueMeasurable.var inner (.tail .head)))
        (weightQuotient_measurable (ValueMeasurable.literal inner (.real .nonneg) ⟨1,
              by decide⟩) Renaming.id
          (ValueMeasurable.rename density.evidence.measurable inner
            (Renaming.lift (Renaming.weaken (Ty.product ty (.real .nonneg)))))))⟩

/-- Read the selected value from a draw, then weigh it by `Ẑ / γ(x)`. -/
theorem reciprocalTailFirstOrder
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.product result (.real .nonneg))
      (.bind (.ret (.fst (.var .head))) (.ret (Code.reciprocalWeight density.value))) :=
  let value : ValueEvidence (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      result (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head)⟩
  (FirstOrderInterpretation.ret (o := result) value.pure).bind
    (FirstOrderInterpretation.ret (reciprocalWeightEvidence environment result density).pure)

/-- The reciprocal sampler's reading. -/
theorem selectionReciprocalFirstOrder {population : context ⊢ Prob (populationTy count ty)}
    (populationMeaning : FirstOrderInterpretation environment (populationType count result)
      population)
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Code.selectionReciprocal count population density.value) :=
  (selectWeightedFirstOrder count environment result populationMeaning).bind
    (reciprocalTailFirstOrder environment result density)

/-- The tail reads the draw's value and weighs it by `Ẑ / γ(x)`. -/
theorem reciprocalTail_apply
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context) (draw : ty.denote base × NNReal) :
    (reciprocalTailFirstOrder environment result density).kernel (draw, input) =
      Measure.dirac (FirstOrder.product result (.real .nonneg)).space
        (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (density.eval (draw.1, input)))) := by
  let value : ValueEvidence (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      result (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head)⟩
  refine (FirstOrderInterpretation.kernel_ret_bind result value.pure
      (reciprocalTailFirstOrder environment result density)
      (FirstOrderInterpretation.ret (reciprocalWeightEvidence environment result density).pure)
      (draw, input)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_ret_eval
      (reciprocalWeightEvidence environment result density).pure _ _).trans
    (congrArg _ ?_)
  have densityPure : Pure
      (density.value.rename (Renaming.lift (Renaming.weaken (Ty.product ty (.real .nonneg))))) :=
    (Phrase.admitted_rename _ _).trans density.evidence.pure
  simp only [Code.reciprocalWeight, phrase_eval, Var.get]
  change (draw.1, NNReal.mul draw.2 ((Code.weightQuotient ((.rat .nonneg ⟨1, rfl⟩)) Renaming.id
      (density.value.rename (Renaming.lift (Renaming.weaken (Ty.product ty (.real .nonneg)))))).eval base
        (Code.weightQuotient_pure rfl densityPure) (draw.1, draw, input))) = _
  rw [Code.weightQuotient_eval _ _ _ _ rfl densityPure, Renaming.eval_id]
  erw [weightQuotient_value]
  rw [show Phrase.eval base
        ((.rat .nonneg ⟨1, rfl⟩) : Val (ty :: Ty.product ty (.real .nonneg) :: context)
          (.real .nonneg))
        rfl (draw.1, draw, input) = NNReal.one by simp only [phrase_eval]; exact NNReal.ofRat_one,
    NNReal.one_mul, Phrase.eval_rename]
  simp only [JDen.comap]
  rw [Renaming.eval_lift, Renaming.eval_weaken]
  rfl

noncomputable def selectedDensityWeightEvidence
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    ValueEvidence
      (FirstOrderContext.cons result
        (FirstOrderContext.cons (.product result (.real .nonneg)) environment))
      (.product result (.real .nonneg)) (Code.selectedDensityWeight density.value) :=
  let inner := FirstOrderContext.cons result
    (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
  ⟨_,
    ValueMeasurable.pair (ValueMeasurable.var inner .head)
      (ValueMeasurable.binary (resultType := FirstOrder.real .nonneg)
        (.mul (d := .nonneg) (e := .nonneg) rfl)
        (ValueMeasurable.rename density.evidence.measurable inner
          (Renaming.lift (Renaming.weaken (Ty.product ty (.real .nonneg)))))
        (weightQuotient_measurable (ValueMeasurable.literal inner (.real .nonneg) ⟨1,
              by decide⟩) Renaming.id
          (ValueMeasurable.snd (leftType := result) (rightType := (.real .nonneg))
            (ValueMeasurable.var inner (.tail .head)))))⟩

theorem selectedDensityTailFirstOrder
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.product result (.real .nonneg))
      (.bind (.ret (.fst (.var .head))) (.ret (Code.selectedDensityWeight density.value))) :=
  let value : ValueEvidence (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      result (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head)⟩
  (FirstOrderInterpretation.ret (o := result) value.pure).bind
    (FirstOrderInterpretation.ret (selectedDensityWeightEvidence environment result density).pure)

theorem selectionPairedFirstOrder {population : context ⊢ Prob (populationTy count ty)}
    (populationMeaning : FirstOrderInterpretation environment (populationType count result)
      population)
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (Code.selectionPaired count population density.value) :=
  (selectWeightedFirstOrder count environment result populationMeaning).bind
    (selectedDensityTailFirstOrder environment result density)

theorem selectedDensityTail_apply
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context) (draw : ty.denote base × NNReal) :
    (selectedDensityTailFirstOrder environment result density).kernel (draw, input) =
      Measure.dirac (FirstOrder.product result (.real .nonneg)).space
        (draw.1, NNReal.mul (density.eval (draw.1, input)) (NNReal.div NNReal.one draw.2)) := by
  let value : ValueEvidence (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      result (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head)⟩
  refine (FirstOrderInterpretation.kernel_ret_bind result value.pure
      (selectedDensityTailFirstOrder environment result density)
      (FirstOrderInterpretation.ret (selectedDensityWeightEvidence environment result density).pure)
      (draw, input)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_ret_eval
      (selectedDensityWeightEvidence environment result density).pure _ _).trans
    (congrArg _ ?_)
  have weightPure : Pure (.snd (.var (.tail .head)) : Val
    (ty :: Ty.product ty (.real .nonneg) :: context) (.real .nonneg)) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, result.total]
  simp only [Code.selectedDensityWeight, phrase_eval, Var.get]
  change (draw.1, NNReal.mul
    ((density.value.rename (Renaming.lift (Renaming.weaken (Ty.product ty (.real .nonneg))))).eval base
      ((Phrase.admitted_rename _ _).trans density.evidence.pure) (draw.1, draw, input))
    ((Code.weightQuotient ((.rat .nonneg ⟨1, rfl⟩)) Renaming.id (.snd (.var (.tail .head)))).eval base
      (Code.weightQuotient_pure rfl weightPure) (draw.1, draw, input))) = _
  rw [Code.weightQuotient_eval _ _ _ _ rfl weightPure, Renaming.eval_id]
  erw [weightQuotient_value]
  rw [show Phrase.eval base
        ((.rat .nonneg ⟨1, rfl⟩) : Val (ty :: Ty.product ty (.real .nonneg) :: context)
          (.real .nonneg))
        rfl (draw.1, draw, input) = NNReal.one by simp only [phrase_eval]; exact NNReal.ofRat_one,
    NNReal.one_mul, Phrase.eval_rename]
  simp only [JDen.comap]
  rw [Renaming.eval_lift, Renaming.eval_weaken]
  simp only [phrase_eval, Var.get]
  rfl

end Interpretations

section Estimate

variable {context : Ctx} {ty : Ty} (extent : Nat) (environment : FirstOrderContext context)
  (result : FirstOrder ty)

/-- The estimate value, as a measurable value. -/
noncomputable def estimateValueEvidence
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    ValueEvidence
      (FirstOrderContext.cons (populationType (extent + 1) result)
        (FirstOrderContext.cons (Lanes.markedType extent result)
          (FirstOrderContext.cons result environment)))
      (.real .nonneg) (Code.estimateValue extent density.value) :=
  let marked := FirstOrderContext.cons (Lanes.markedType extent result)
    (FirstOrderContext.cons result environment)
  let inner := FirstOrderContext.cons (populationType (extent + 1) result) marked
  ⟨_,
    ValueMeasurable.binary (resultType := FirstOrder.real .nonneg)
      (.mul (d := .nonneg) (e := .nonneg) rfl)
      (ValueMeasurable.rename density.evidence.measurable inner
        (Renaming.comp (Renaming.weaken (Lanes.markedTy extent ty))
          (Renaming.weaken (populationTy (extent + 1) ty))))
      (weightQuotient_measurable (ValueMeasurable.literal inner (.real .nonneg) ⟨1,
            by decide⟩) Renaming.id (meanWeightEvidence (extent + 1) marked result).measurable)⟩

/-- Read the conditional run's population, then return the estimate. -/
theorem estimateTailFirstOrder
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (Lanes.markedType extent result)
        (FirstOrderContext.cons result environment))
      (.real .nonneg)
      (.bind (.ret (.fst (.var .head))) (.ret (Code.estimateValue extent density.value))) :=
  let value : ValueEvidence
      (FirstOrderContext.cons (Lanes.markedType extent result)
        (FirstOrderContext.cons result environment))
      (populationType (extent + 1) result) (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := populationType (extent + 1) result)
        (rightType := .index [extent + 1]) (ValueMeasurable.var _ .head)⟩
  (FirstOrderInterpretation.ret (o := populationType (extent + 1) result) value.pure).bind
    (FirstOrderInterpretation.ret (estimateValueEvidence extent environment result density).pure)

/-- The density estimate's reading. -/
theorem selectionEstimateFirstOrder
    {conditional : Code (ty :: context) .prob (Lanes.markedTy extent ty)}
    (conditionalMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (Lanes.markedType extent result) conditional)
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg)) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.selectionEstimate extent conditional density.value) :=
  conditionalMeaning.bind (estimateTailFirstOrder extent environment result density)

/-- The tail returns `γ(x)` times the reciprocal of the run's mean weight. -/
theorem estimateTail_apply
    (density : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg))
    (input : Env base context) (point : ty.denote base)
    (marked : (Lanes.markedTy extent ty).denote base) :
    (estimateTailFirstOrder extent environment result density).kernel (marked, point, input) =
      Measure.dirac (FirstOrder.real .nonneg).space
        (NNReal.mul (density.eval (point, input))
          (NNReal.div NNReal.one (meanWeight (churchLanes (extent + 1)) marked.1))) := by
  let value : ValueEvidence
      (FirstOrderContext.cons (Lanes.markedType extent result)
        (FirstOrderContext.cons result environment))
      (populationType (extent + 1) result) (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := populationType (extent + 1) result)
        (rightType := .index [extent + 1]) (ValueMeasurable.var _ .head)⟩
  refine (FirstOrderInterpretation.kernel_ret_bind (populationType (extent + 1) result) value.pure
      (estimateTailFirstOrder extent environment result density)
      (FirstOrderInterpretation.ret (estimateValueEvidence extent environment result density).pure)
      (marked, point, input)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_ret_eval
      (estimateValueEvidence extent environment result density).pure _ _).trans
    (congrArg _ ?_)
  have environmentValue : Renaming.eval base
        (Renaming.comp (Renaming.weaken (Lanes.markedTy extent ty))
          (Renaming.weaken (populationTy (extent + 1) ty)))
        ((marked.1, marked, point, input) : Env base
          (populationTy (extent + 1) ty :: Lanes.markedTy extent ty :: ty :: context)) =
      (point, input) := by
    apply Env.ext
    intro selected boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar <;> rfl
  simp only [Code.estimateValue, phrase_eval, Var.get]
  change NNReal.mul ((density.value.rename (Renaming.comp (Renaming.weaken (Lanes.markedTy extent ty))
      (Renaming.weaken (populationTy (extent + 1) ty)))).eval base
        ((Phrase.admitted_rename _ _).trans density.evidence.pure) (marked.1, marked, point, input))
      ((Code.weightQuotient ((.rat .nonneg ⟨1, rfl⟩)) Renaming.id (meanWeightValue (extent + 1))).eval base
        (Code.weightQuotient_pure rfl (meanWeightEvidence (extent + 1)
          (FirstOrderContext.cons (Lanes.markedType extent result)
            (FirstOrderContext.cons result environment)) result).pure)
        (marked.1, marked, point, input)) = _
  rw [Code.weightQuotient_eval _ _ _ _ rfl
      (meanWeightEvidence (extent + 1)
        (FirstOrderContext.cons (Lanes.markedType extent result)
          (FirstOrderContext.cons result environment))
        result).pure,
    Renaming.eval_id]
  erw [weightQuotient_value]
  rw [show Phrase.eval base
        ((.rat .nonneg ⟨1, rfl⟩) : Val
          (populationTy (extent + 1) ty :: Lanes.markedTy extent ty :: ty :: context)
          (.real .nonneg))
        rfl (marked.1, marked, point, input) = NNReal.one by
      simp only [phrase_eval]; exact NNReal.ofRat_one,
    NNReal.one_mul, meanWeight_eval, Phrase.eval_rename]
  simp only [JDen.comap]
  rw [environmentValue]
  rfl

end Estimate

/-! ### Laws on `Fin` lanes -/

section Laws

variable {context : Ctx} (extent : Nat) (environment : FirstOrderContext context) {current : Ty}
  (currentType : FirstOrder current)

/-- On `Fin` lanes, the draw by weight is Probability's `selection` at the uniform
fallback. -/
theorem selectDraw_fin (input : Env base context)
    (draws : Shape.Index [extent + 1] → current.denote base × NNReal) :
    (selectDrawFirstOrder (extent + 1) environment currentType).kernel (draws, input) =
      selection (Lanes.fin (extent + 1)) currentType.space
        (Lanes.uniformFallback extent currentType.space)
        (Lanes.uniformFallback_markov extent currentType.space) (Lanes.tableFin draws) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [selectDraw_apply (extent + 1) environment currentType input draws]
  refine (lintegral_map _ _ _ measurable).trans ?_
  rw [lintegral_selection _ _ _ _ _ measurable, Lanes.laneLaw_church,
    lintegral_map _ _ _
      (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _)),
    Lanes.meanWeight_fin]
  rfl

/-- A population program followed by the draw by weight, read on `Fin` lanes. -/
theorem selectWeighted_fin {population : context ⊢ Prob (populationTy (extent + 1) current)}
    (populationMeaning : FirstOrderInterpretation environment
      (populationType (extent + 1) currentType) population)
    (input : Env base context) :
    (selectWeightedFirstOrder (extent + 1) environment currentType populationMeaning).kernel input =
      (Lanes.finPopulation (populationMeaning.kernel input)).bind (selection
        (Lanes.fin (extent + 1)) currentType.space (Lanes.uniformFallback extent currentType.space)
        (Lanes.uniformFallback_markov extent currentType.space)) := by
  refine (FirstOrderInterpretation.kernel_bind populationMeaning
      (selectDrawFirstOrder (extent + 1) environment currentType) input).trans
    ?_
  rw [Lanes.finPopulation, Measure.bind_map]
  exact congrArg _
    (Kernel.ext fun draws => selectDraw_fin extent environment currentType input draws)

/-- `Code.select`'s law is the value of Probability's selection from the population
read on `Fin` lanes. -/
@[trust_claim] theorem select_law {population : context ⊢ Prob (populationTy (extent + 1) current)}
    (populationMeaning : FirstOrderInterpretation environment
      (populationType (extent + 1) currentType) population)
    (input : Env base context) :
    (selectFirstOrder (extent + 1) environment currentType populationMeaning).kernel input =
      ((Lanes.finPopulation (populationMeaning.kernel input)).bind (selection
          (Lanes.fin (extent + 1)) currentType.space
          (Lanes.uniformFallback extent currentType.space)
          (Lanes.uniformFallback_markov extent currentType.space))).map
        Prod.fst (draw_value_measurable currentType.space) := by
  let value : ValueEvidence
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment) currentType
      (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := currentType) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head)⟩
  refine (FirstOrderInterpretation.kernel_bind_ret (.product currentType (.real .nonneg)) value.pure
      (selectFirstOrder (extent + 1) environment currentType populationMeaning)
      (FirstOrderInterpretation.ret value.pure) input
      (MeasurableMap.comp value.measurable
        (section_pair_measurable (environment := environment)
          (FirstOrder.product currentType (.real .nonneg)).space input))).trans
    ?_
  rw [← selectWeighted_fin extent environment currentType populationMeaning input]
  simp only [phrase_eval, Var.get] <;> rfl

/-- The reciprocal sampler's law: the selected value with `Ẑ / γ(x)`. -/
theorem selectionReciprocal_fin {population : context ⊢ Prob (populationTy (extent + 1) current)}
    (populationMeaning : FirstOrderInterpretation environment
      (populationType (extent + 1) currentType) population)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (input : Env base context) :
    (selectionReciprocalFirstOrder (extent + 1) environment currentType populationMeaning
          density).kernel
        input =
      ((Lanes.finPopulation (populationMeaning.kernel input)).bind (selection
          (Lanes.fin (extent + 1)) currentType.space
          (Lanes.uniformFallback extent currentType.space)
          (Lanes.uniformFallback_markov extent currentType.space))).map
        (fun draw =>
          (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (density.eval (draw.1, input)))))
        (density_weight_measurable (weight_inverse_measurable
          (density_value_measurable environment currentType density input))) := by
  have tail : sectionAt ((reciprocalTailFirstOrder environment currentType density).kernel) input =
      Kernel.deterministic
        (fun draw =>
          (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (density.eval (draw.1, input)))))
        (density_weight_measurable (weight_inverse_measurable
          (density_value_measurable environment currentType density input))) :=
    Kernel.ext fun draw =>
      (reciprocalTail_apply environment currentType density input draw).trans
        (Kernel.deterministic_apply
          (fun draw =>
            (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (density.eval (draw.1, input)))))
          (density_weight_measurable (weight_inverse_measurable
            (density_value_measurable environment currentType density input)))
          draw).symm
  refine (FirstOrderInterpretation.kernel_bind
      (selectWeightedFirstOrder (extent + 1) environment currentType populationMeaning)
      (reciprocalTailFirstOrder environment currentType density) input).trans
    ?_
  refine (congrArg (Measure.bind _) tail).trans ?_
  refine (Measure.bind_deterministic _ _ _).trans ?_
  rw [selectWeighted_fin extent environment currentType populationMeaning input] <;> rfl

theorem selectionPaired_fin {population : context ⊢ Prob (populationTy (extent + 1) current)}
    (populationMeaning : FirstOrderInterpretation environment
      (populationType (extent + 1) currentType) population)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (input : Env base context) :
    (selectionPairedFirstOrder (extent + 1) environment currentType populationMeaning
          density).kernel
        input =
      ((Lanes.finPopulation (populationMeaning.kernel input)).bind (selection
          (Lanes.fin (extent + 1)) currentType.space
          (Lanes.uniformFallback extent currentType.space)
          (Lanes.uniformFallback_markov extent currentType.space))).map
        (fun draw =>
          (draw.1, NNReal.mul (density.eval (draw.1, input)) (NNReal.div NNReal.one draw.2)))
        (Space.pair_measurable (Space.first_measurable _ _)
          (weight_mul_measurable
            (MeasurableMap.comp (density_value_measurable environment currentType density input)
              (Space.first_measurable _ _))
            (weight_inverse_measurable (Space.second_measurable _ _)))) := by
  let weight := fun draw : current.denote base × NNReal =>
    (draw.1, NNReal.mul (density.eval (draw.1, input)) (NNReal.div NNReal.one draw.2))
  have weightMeasurable : MeasurableMap (Space.product currentType.space nonnegativeBorel)
      (Space.product currentType.space nonnegativeBorel) weight :=
    Space.pair_measurable (Space.first_measurable _ _)
      (weight_mul_measurable
        (MeasurableMap.comp (density_value_measurable environment currentType density input)
          (Space.first_measurable _ _))
        (weight_inverse_measurable (Space.second_measurable _ _)))
  have tail : sectionAt ((selectedDensityTailFirstOrder environment currentType density).kernel)
        input = Kernel.deterministic weight weightMeasurable := Kernel.ext fun draw =>
    (selectedDensityTail_apply environment currentType density input draw).trans
      (Kernel.deterministic_apply weight weightMeasurable draw).symm
  refine (FirstOrderInterpretation.kernel_bind
      (selectWeightedFirstOrder (extent + 1) environment currentType populationMeaning)
      (selectedDensityTailFirstOrder environment currentType density) input).trans
    ?_
  refine (congrArg (Measure.bind _) tail).trans ?_
  refine (Measure.bind_deterministic _ weight weightMeasurable).trans ?_
  rw [selectWeighted_fin extent environment currentType populationMeaning input] <;> rfl

theorem selectionEstimate_fin
    {conditional : Code (current :: context) .prob (Lanes.markedTy extent current)}
    (conditionalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      (Lanes.markedType extent currentType) conditional)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (input : Env base context) (point : current.denote base) :
    ((selectionEstimateFirstOrder extent environment currentType conditionalMeaning density).kernel
        (point, input)) =
      (Lanes.finConditional extent environment conditionalMeaning.kernel input point).map
        (fun marked =>
          NNReal.mul (density.eval (point, input))
            (NNReal.div NNReal.one (meanWeight (Lanes.fin (extent + 1)) marked.1)))
        (MeasurableMap.comp
          (selectedEstimate_measurable (Lanes.fin (extent + 1)) currentType.space
            (density_value_measurable environment currentType density input))
          (Kernel.pair_left_measurable point)) := by
  let value := fun marked : (Fin (extent + 1) → current.denote base × NNReal) × Fin (extent + 1) =>
    NNReal.mul (density.eval (point, input))
      (NNReal.div NNReal.one (meanWeight (Lanes.fin (extent + 1)) marked.1))
  have valueMeasurable : MeasurableMap (markedSpace (Fin (extent + 1)) currentType.space)
      nonnegativeBorel value :=
    MeasurableMap.comp
      (selectedEstimate_measurable (Lanes.fin (extent + 1)) currentType.space
        (density_value_measurable environment currentType density input))
      (Kernel.pair_left_measurable point)
  rw [Lanes.finConditional, Kernel.map_apply _ _ (Lanes.markedFin_measurable extent _),
    sectionAt_apply (environment := environment),
    Measure.map_comp _ _ _ (Lanes.markedFin_measurable extent _) valueMeasurable]
  refine (FirstOrderInterpretation.kernel_bind conditionalMeaning
      (estimateTailFirstOrder extent environment currentType density) (point, input)).trans
    ?_
  refine (congrArg (Measure.bind (conditionalMeaning.kernel (point, input)))
      (Kernel.ext fun marked => ?_)).trans
    (Measure.bind_deterministic _ _
      (MeasurableMap.comp valueMeasurable (Lanes.markedFin_measurable extent _)))
  rw [Kernel.precomp_apply,
    estimateTail_apply extent environment currentType density input point marked]
  rw [Kernel.deterministic_apply, Lanes.meanWeight_fin]
  rfl

/-- The estimate's mean at a point is the conditional run's mean of
`γ(x) / Ẑ_c`. -/
theorem selectionEstimate_mean
    {conditional : Code (current :: context) .prob (Lanes.markedTy extent current)}
    (conditionalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      (Lanes.markedType extent currentType) conditional)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (input : Env base context) (point : current.denote base) :
    lintegral
        (((selectionEstimateFirstOrder extent environment currentType conditionalMeaning
            density).kernel
          (point, input)))
        (fun weight => ENNReal.finite weight) =
      lintegral (Lanes.finConditional extent environment (conditionalMeaning).kernel input point)
        (fun marked =>
          ENNReal.finite (NNReal.mul (density.eval (point, input))
            (NNReal.div NNReal.one (meanWeight (Lanes.fin (extent + 1)) marked.1)))) := by
  rw [selectionEstimate_fin extent environment currentType conditionalMeaning density input point]
  exact lintegral_map _ _ _ (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel))

end Laws

/-! ### The selected law's density -/

section Density

variable {α : Type} {source : Space α} {context : Ctx} (extent : Nat)
  (environment : FirstOrderContext context) {current : Ty} (currentType : FirstOrder current)

/-- At almost surely positive total weight, `Code.select`'s law has density
`x ↦ γ(x) · E_{C(x)}[1/Ẑ]` against the target's reference, from the forward
population's conditional law. -/
@[trust_claim] theorem select_isDensity
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {conditional : Code (current :: context) .prob (Lanes.markedTy extent current)}
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (conditionalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      (Lanes.markedType extent currentType) conditional)
    (input : Env base context) {target reference : Measure currentType.space}
    {density : current.denote base → NNReal}
    (densityMeasurable : MeasurableMap currentType.space nonnegativeBorel density)
    (law : ConditionalLaw (Lanes.fin (extent + 1))
      (Lanes.finPopulation (forwardMeaning.kernel input)) target
      (Lanes.finConditional extent environment (conditionalMeaning).kernel input))
    (isDensity : Measure.IsDensity target reference fun point => ENNReal.finite (density point))
    (positive : (Lanes.finPopulation (forwardMeaning.kernel input)).AE fun draws =>
      totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    Measure.IsDensity
      ((selectFirstOrder (extent + 1) environment currentType forwardMeaning).kernel input)
      reference
      (selectedDensity (Lanes.fin (extent + 1))
        (Lanes.finConditional extent environment (conditionalMeaning).kernel input) fun point =>
          ENNReal.finite (density point)) := by
  rw [select_law extent environment currentType forwardMeaning input,
    selected_eq_positive _ _ _ positive]
  exact selected_density law (finite_weight_measurable densityMeasurable) isDensity

/-- The selected law's density is jointly measurable in the parameter and the
point. -/
theorem selectedDensity_joint {encode : α → Env base context}
    (measurable : MeasurableMap source environment.space encode)
    {conditional : Code (current :: context) .prob (Lanes.markedTy extent current)}
    (conditionalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      (Lanes.markedType extent currentType) conditional)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg)) :
    ENNRealMeasurable (Space.product source currentType.space) fun pair =>
      selectedDensity (Lanes.fin (extent + 1))
        (Lanes.finConditional extent environment (conditionalMeaning).kernel (encode pair.1))
        (fun point => ENNReal.finite (density.eval (point, encode pair.1))) pair.2 := by
  have reads : MeasurableMap (Space.product source currentType.space)
      (Space.product currentType.space environment.space) fun pair => (pair.2, encode pair.1) :=
    Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp measurable (Space.first_measurable _ _))
  exact ENNRealMeasurable.mul
    (finite_weight_measurable ((MeasurableMap.comp density.evidence.measurable reads)))
    (Kernel.lintegral_measurable
      (((conditionalMeaning).kernel.precomp _ reads).map (Lanes.markedFin extent)
        (Lanes.markedFin_measurable extent _))
      (inverseMeanWeight_measurable _ _))

end Density

/-! ### Templates -/

section Templates

variable {α : Type} {source : Space α} {context : Ctx} {current : Ty}
  {environment : FirstOrderContext context} {currentType : FirstOrder current}
  {encoding : Encoding source environment} {extent : Nat}

/-- The reciprocal sampler's drawn point follows `Code.select`'s law: its weight
changes only the draw's second coordinate. -/
@[trust_claim] theorem selectionReciprocal_marginal
    {population : context ⊢ Prob (populationTy (extent + 1) current)}
    (populationMeaning : FirstOrderInterpretation environment
      (populationType (extent + 1) currentType) population)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (input : Env base context) :
    ((selectionReciprocalFirstOrder (extent + 1) environment currentType populationMeaning
            density).kernel
          input).map
        Prod.fst (Space.first_measurable currentType.space nonnegativeBorel) =
      (selectFirstOrder (extent + 1) environment currentType populationMeaning).kernel input := by
  rw [selectionReciprocal_fin extent environment currentType populationMeaning density input,
    select_law extent environment currentType populationMeaning input]
  exact map_first_reweight _
    (weight_inverse_measurable (density_value_measurable environment currentType density input))

/-- `strictSelectionReciprocal`: run the forward population, select a lane by
weight, and weigh its value `x` by `Ẑ / γ(x)`. The weighted draw is properly
weighted for the reference restricted to where `Code.select`'s density is
positive (`selected_reciprocal_properlyWeighted`), that density is finite
almost everywhere because it is a density of a probability
(`finite_ae_of_density`), and the drawn point follows `Code.select`'s law
(`selectionReciprocal_marginal`). The premises are the forward population's
conditional law, the target's density against the reference, and almost surely
positive total weight. -/
@[macro_inline, trust_claim] def strictSelectionReciprocal
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (density : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target reference
      encoding)
    (positive :
      ∀ (meaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
        forward)
        parameter,
        (Lanes.finPopulation (meaning.kernel (encoding.encode parameter))).AE fun draws =>
          totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    ChurchStrictReciprocalAnswer source environment currentType (Code.select (extent + 1) forward)
      reference encoding where
  exhibit := Code.selectionReciprocal (extent + 1) forward density.exhibit.value
  holds := by
    obtain ⟨targetLaw, targetDenotes, conditionalMeaning, laws⟩ :=
      Gibbs.conditional_fin (currentType := currentType) conditional forwardMeaning
    have sameDensity : density.target = targetLaw :=
      (Core.Law.churchLawSubject context .sfin current).functional density.denotation targetDenotes
    have densityHeld := (Core.Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [sameDensity] at densityHeld
    obtain ⟨_, isDensity⟩ := densityHeld
    have densityRealized := density.realization
    generalize familyView source environment currentType encoding.encode encoding.measurable
      targetLaw = targetKernel at laws isDensity
    have densityMeasurable : ∀ parameter,
        MeasurableMap currentType.space nonnegativeBorel fun point =>
          density.exhibit.eval (point, encoding.encode parameter) := fun parameter =>
            density_value_measurable environment currentType density.exhibit
              (encoding.encode parameter)
    have densityAt : ∀ parameter,
        Measure.IsDensity (targetKernel parameter) (reference parameter) fun point =>
          ENNReal.finite
            (density.exhibit.eval (point, encoding.encode parameter)) := fun parameter => by
      have reads : density.witness parameter =
          fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)) :=
        funext fun point => (densityRealized parameter point).symm
      rw [← reads]
      exact isDensity parameter
    have lawAt : ∀ parameter,
        ConditionalLaw (Lanes.fin (extent + 1))
          (Lanes.finPopulation (forwardMeaning.kernel (encoding.encode parameter)))
          (targetKernel parameter)
          (Lanes.finConditional extent environment (conditionalMeaning).kernel
            (encoding.encode parameter)) := laws
    have selectedAt := fun parameter =>
      select_isDensity extent environment currentType forwardMeaning conditionalMeaning
        (encoding.encode parameter) (densityMeasurable parameter) (lawAt parameter)
        (densityAt parameter) (positive forwardMeaning parameter)
    apply law_view_of (selectFirstOrder (extent + 1) environment currentType forwardMeaning)
    refine ⟨
      ((selectionReciprocalFirstOrder (extent + 1) environment currentType forwardMeaning
          density.exhibit).kernel).precomp
        encoding.encode encoding.measurable,
      ⟨⟨fun parameter point =>
            selectedDensity (Lanes.fin (extent + 1))
              (Lanes.finConditional extent environment (conditionalMeaning).kernel
                (encoding.encode parameter))
              (fun point =>
                ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)))
              point,
          ⟨selectedDensity_joint extent environment currentType encoding.measurable
              conditionalMeaning density.exhibit,
            selectedAt⟩,
          fun parameter => ⟨?_, ?_⟩⟩,
        fun parameter => ?_⟩,
      ⟨selectionReciprocalFirstOrder (extent + 1) environment currentType forwardMeaning
          density.exhibit,
        rfl⟩⟩
    · refine Measure.finite_ae_of_density
        (selectedDensity_measurable _ _ (finite_weight_measurable (densityMeasurable parameter)))
        (selectedAt parameter) ?_
      rw [((selectFirstOrder (extent + 1) environment currentType
            forwardMeaning).kernel_isProbability
          (encoding.encode parameter)).univ_eq_one]
      exact True.intro
    · rw [Kernel.precomp_apply, selectionReciprocal_fin]
      exact selected_reciprocal_properlyWeighted (lawAt parameter)
        (Lanes.finConditional_markov extent (environment := environment)
          (currentType := currentType) conditionalMeaning (encoding.encode parameter))
        ((forwardMeaning.kernel_isProbability (encoding.encode parameter)).map _
          (Lanes.tableFin_measurable (extent + 1)))
        (Lanes.uniformFallback extent currentType.space)
        (Lanes.uniformFallback_markov extent currentType.space) (densityMeasurable parameter)
        (densityAt parameter)
    · rw [Kernel.precomp_apply, Kernel.precomp_apply]
      exact selectionReciprocal_marginal (extent := extent) (environment := environment)
        (currentType := currentType) forwardMeaning density.exhibit (encoding.encode parameter)

/-- `selectionReciprocal`: `strictSelectionReciprocal`, forgetting the drawn
point's law. The premises are the same. -/
@[macro_inline, trust_claim] def selectionReciprocal
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (density : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target reference
      encoding)
    (positive :
      ∀ (meaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
        forward)
        parameter,
        (Lanes.finPopulation (meaning.kernel (encoding.encode parameter))).AE fun draws =>
          totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    ChurchReciprocalAnswer source environment currentType .prob (Code.select (extent + 1) forward)
      reference encoding where
  exhibit := Code.selectionReciprocal (extent + 1) forward density.exhibit.value
  holds := (strictSelectionReciprocal conditional forwardMeaning density positive).weak.holds

/-- `selectionDensity`: at a point `x`, run the conditional program pinned
there and return `γ(x) / Ẑ_c`. Its mean is `Code.select`'s density at `x`
(`selected_density_unbiased`). The premises are `selectionReciprocal`'s. -/
@[macro_inline, trust_claim] def selectionDensity
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (density : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target reference
      encoding)
    (positive :
      ∀ (meaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
        forward)
        parameter,
        (Lanes.finPopulation (meaning.kernel (encoding.encode parameter))).AE fun draws =>
          totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    ChurchDensityEstimateAnswer source environment currentType .prob
      (Code.select (extent + 1) forward) reference encoding where
  exhibit := Code.selectionEstimate extent conditional.exhibit density.exhibit.value
  holds := by
    obtain ⟨targetLaw, targetDenotes, conditionalMeaning, laws⟩ :=
      Gibbs.conditional_fin (currentType := currentType) conditional forwardMeaning
    have sameDensity : density.target = targetLaw :=
      (Core.Law.churchLawSubject context .sfin current).functional density.denotation targetDenotes
    have densityHeld := (Core.Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [sameDensity] at densityHeld
    obtain ⟨_, isDensity⟩ := densityHeld
    have densityRealized := density.realization
    generalize familyView source environment currentType encoding.encode encoding.measurable
      targetLaw = targetKernel at laws isDensity
    have densityMeasurable : ∀ parameter,
        MeasurableMap currentType.space nonnegativeBorel fun point =>
          density.exhibit.eval (point, encoding.encode parameter) := fun parameter =>
            density_value_measurable environment currentType density.exhibit
              (encoding.encode parameter)
    have densityAt : ∀ parameter,
        Measure.IsDensity (targetKernel parameter) (reference parameter) fun point =>
          ENNReal.finite
            (density.exhibit.eval (point, encoding.encode parameter)) := fun parameter => by
      have reads : density.witness parameter =
          fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)) :=
        funext fun point => (densityRealized parameter point).symm
      rw [← reads]
      exact isDensity parameter
    have lawAt : ∀ parameter,
        ConditionalLaw (Lanes.fin (extent + 1))
          (Lanes.finPopulation (forwardMeaning.kernel (encoding.encode parameter)))
          (targetKernel parameter)
          (Lanes.finConditional extent environment (conditionalMeaning).kernel
            (encoding.encode parameter)) := laws
    let estimate :=
      selectionEstimateFirstOrder extent environment currentType conditionalMeaning density.exhibit
    apply law_view_of (selectFirstOrder (extent + 1) environment currentType forwardMeaning)
    refine ⟨
      (estimate.kernel).precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable,
      ⟨fun parameter point =>
          selectedDensity (Lanes.fin (extent + 1))
            (Lanes.finConditional extent environment (conditionalMeaning).kernel
              (encoding.encode parameter))
            (fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)))
            point,
        ⟨selectedDensity_joint extent environment currentType encoding.measurable conditionalMeaning
            density.exhibit,
          fun parameter =>
            select_isDensity extent environment currentType forwardMeaning conditionalMeaning
              (encoding.encode parameter) (densityMeasurable parameter) (lawAt parameter)
              (densityAt parameter) (positive forwardMeaning parameter)⟩,
        ⟨fun pair => ?_, fun pair => ?_⟩⟩,
      ⟨estimate, rfl⟩⟩
    · rw [Kernel.precomp_apply]
      exact estimate.kernel_isProbability _
    · obtain ⟨parameter, point⟩ := pair
      have unbiased :=
        (selected_density_unbiased (lawAt parameter)
          (Lanes.finConditional_markov extent (environment := environment)
            (currentType := currentType) conditionalMeaning (encoding.encode parameter))
          (Lanes.finConditionalFinite extent environment conditionalMeaning.kernel_isSFinite
            (encoding.encode parameter))
          (densityMeasurable parameter) (densityAt parameter)).2
      rw [Kernel.precomp_apply]
      refine (selectionEstimate_mean extent environment currentType conditionalMeaning
          density.exhibit (encoding.encode parameter) point).trans
        ?_
      refine Eq.trans ?_ (unbiased.mean_eq point)
      rw [readEstimate_apply]
      exact (lintegral_map _ _ _
        (finite_weight_measurable (MeasurableMap.identity nonnegativeBorel))).symm

@[macro_inline, trust_claim] def selectionPaired
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Gibbs.Encoded.ChurchConditionalAnswer extent source environment forward target
      encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward)
    (density : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin target reference
      encoding)
    (positive :
      ∀ (meaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
        forward)
        parameter,
        (Lanes.finPopulation (meaning.kernel (encoding.encode parameter))).AE fun draws =>
          totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    ChurchPairedAnswer source environment currentType (Code.select (extent + 1) forward) reference
      encoding where
  exhibit :=
    (Code.selectionPaired (extent + 1) forward density.exhibit.value,
      Code.selectionEstimate extent conditional.exhibit density.exhibit.value)
  holds := by
    obtain ⟨targetLaw, targetDenotes, conditionalMeaning, laws⟩ :=
      Gibbs.conditional_fin (currentType := currentType) conditional forwardMeaning
    have sameDensity : density.target = targetLaw :=
      (Core.Law.churchLawSubject context .sfin current).functional density.denotation targetDenotes
    have densityHeld := (Core.Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [sameDensity] at densityHeld
    obtain ⟨_, isDensity⟩ := densityHeld
    have densityRealized := density.realization
    generalize familyView source environment currentType encoding.encode encoding.measurable
      targetLaw = targetKernel at laws isDensity
    have densityMeasurable : ∀ parameter,
        MeasurableMap currentType.space nonnegativeBorel fun point =>
          density.exhibit.eval (point, encoding.encode parameter) := fun parameter =>
            density_value_measurable environment currentType density.exhibit
              (encoding.encode parameter)
    have densityAt : ∀ parameter,
        Measure.IsDensity (targetKernel parameter) (reference parameter) fun point =>
          ENNReal.finite
            (density.exhibit.eval (point, encoding.encode parameter)) := fun parameter => by
      have reads : density.witness parameter =
          fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)) :=
        funext fun point => (densityRealized parameter point).symm
      rw [← reads]
      exact isDensity parameter
    have lawAt : ∀ parameter,
        ConditionalLaw (Lanes.fin (extent + 1))
          (Lanes.finPopulation (forwardMeaning.kernel (encoding.encode parameter)))
          (targetKernel parameter)
          (Lanes.finConditional extent environment (conditionalMeaning).kernel
            (encoding.encode parameter)) := laws
    let estimated := selectionDensity conditional forwardMeaning density positive
    obtain ⟨proposalLaw, estimator, proposalDenotes, ⟨q, densityQ, unbiased⟩,
      estimateRealized⟩ := estimated.holds
    let sampler :=
      selectionPairedFirstOrder (extent + 1) environment currentType forwardMeaning density.exhibit
    let estimatorFinite := Kernel.IsSFinite.ofMarkov unbiased.probability
    refine ⟨proposalLaw, ((sampler.kernel).precomp encoding.encode encoding.measurable, estimator),
      proposalDenotes, ⟨q, densityQ, estimatorFinite, unbiased, ?_⟩, ⟨sampler, rfl⟩,
      estimateRealized⟩
    intro parameter
    have estimatorAt : estimator.precomp (fun point => (parameter, point))
          (Kernel.pair_left_measurable parameter) =
        readEstimate
          (Lanes.finConditional extent environment conditionalMeaning.kernel
            (encoding.encode parameter))
          (Lanes.finConditionalFinite extent environment conditionalMeaning.kernel_isSFinite
            (encoding.encode parameter))
          (fun pair =>
            NNReal.mul (density.exhibit.eval (pair.1, encoding.encode parameter))
              (NNReal.div NNReal.one (meanWeight (Lanes.fin (extent + 1)) pair.2.1)))
          (selectedEstimate_measurable (Lanes.fin (extent + 1)) currentType.space
            (densityMeasurable parameter)) := by
      obtain ⟨estimateMeaning, estimateLaw⟩ := estimateRealized
      apply Kernel.ext
      intro point
      rw [Kernel.precomp_apply, ← estimateLaw, Kernel.precomp_apply, readEstimate_apply]
      exact selectionEstimate_fin extent environment currentType conditionalMeaning density.exhibit
        (encoding.encode parameter) point
      exact (Encoding.extend currentType (inner := encoding)).measurable
    have paired := selected_paired (lawAt parameter)
      (Lanes.finConditional_markov extent (environment := environment) (currentType := currentType)
        conditionalMeaning (encoding.encode parameter))
      (Lanes.finConditionalFinite extent environment conditionalMeaning.kernel_isSFinite
        (encoding.encode parameter))
      (Lanes.uniformFallback extent currentType.space)
      (Lanes.uniformFallback_markov extent currentType.space) (densityMeasurable parameter)
      (densityAt parameter) (positive forwardMeaning parameter)
    change (selectionPairedFirstOrder (extent + 1) environment
      currentType forwardMeaning density.exhibit).kernel (encoding.encode parameter) = _
    rw [selectionPaired_fin extent environment currentType forwardMeaning density.exhibit
        (encoding.encode parameter)]
    exact paired.joint.trans (extendedTarget_congr_estimator
      (Kernel.IsSFinite.ofMarkov paired.unbiased.probability)
      (estimatorFinite.precomp _ (Kernel.pair_left_measurable parameter)) estimatorAt.symm Prod.snd)

end Templates

end RePPL.Inference.SMC.Particle.Selection

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
