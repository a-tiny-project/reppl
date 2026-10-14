import RePPL.Ag.Templates.ParticleGibbs
import RePPL.Ag.Templates.Estimate
import Problib.Inference.Population.SelectionDensity
import Trust.Claim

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

open RePPL.Ag.Continuous RePPL.Ag.Templates

variable {context : Ctx} {ty : Ty} (count : Nat)

/-- The lane's value with the population's mean weight. The context is the
lane, then the population. -/
def Code.selectedPair : (context, populationTy count ty, Fin [count]) ⊢ ty × ℝ≥0 :=
  .pair (.fst (.tensorIndex (.var (.tail .head)) (.var .head)))
    ((meanWeightValue count).rename (Renaming.weaken (.index [count])))

/-- The reciprocal weight `Ẑ / γ(x)` at the selected value `x`, reading `t / 0`
as zero. The context is the selected value, then the draw with the mean
weight. -/
def Code.reciprocalWeight (density : (context, ty) ⊢ ℝ≥0) :
    (context, ty × ℝ≥0, ty) ⊢ ty × ℝ≥0 :=
  .pair (.var .head)
    (.nnrealMul (.snd (.var (.tail .head)))
      (.toNNReal (.realDiv (.nnrealToReal (.nnrat 1))
        (.nnrealToReal (density.rename (Renaming.lift (Renaming.weaken (Ty.product ty .nnreal))))))))

variable [NeZero count]

/-- Draw a lane of the population at the head by weight, uniformly at total
weight zero, and return its value with the mean weight. -/
def Code.selectDraw : (context, populationTy count ty) ⊢ Prob (ty × ℝ≥0) :=
  .bind (Code.categorical (weightsValue count)) (.ret (Code.selectedPair count))

/-- Run a population program and select a lane by weight, with the mean
weight. -/
def Code.selectWeighted (population : context ⊢ Prob (populationTy count ty)) :
    context ⊢ Prob (ty × ℝ≥0) :=
  .bind population (Code.selectDraw count)

/-- Run a population program and return the value of a lane selected by
weight. -/
def Code.select (population : context ⊢ Prob (populationTy count ty)) : context ⊢ Prob ty :=
  .bind (Code.selectWeighted count population) (.ret (.fst (.var .head)))

/-- The selected value weighted by `Ẑ / γ(x)`. -/
def Code.selectionReciprocal (population : context ⊢ Prob (populationTy count ty))
    (density : (context, ty) ⊢ ℝ≥0) : context ⊢ Prob (ty × ℝ≥0) :=
  .bind (Code.selectWeighted count population)
    (.bind (.ret (.fst (.var .head))) (.ret (Code.reciprocalWeight density)))

/-- The estimate `γ(x) / Ẑ_c`, reading `t / 0` as zero. The context is the
conditional run's population, its marked population, the point, then the
parameters. -/
def Code.estimateValue (extent : Nat) (density : (context, ty) ⊢ ℝ≥0) :
    (context, ty, markedTy extent ty, populationTy (extent + 1) ty) ⊢ ℝ≥0 :=
  .nnrealMul
    (density.rename (Renaming.comp (Renaming.weaken (markedTy extent ty))
      (Renaming.weaken (populationTy (extent + 1) ty))))
    (.toNNReal (.realDiv (.nnrealToReal (.nnrat 1))
      (.nnrealToReal (meanWeightValue (extent + 1)))))

/-- The estimate `γ(x) / Ẑ_c` from a conditional program pinned at `x`. -/
def Code.selectionEstimate (extent : Nat)
    (conditional : Code (ty :: context) .prob (markedTy extent ty))
    (density : (context, ty) ⊢ ℝ≥0) : (context, ty) ⊢ Prob ℝ≥0 :=
  .bind conditional
    (.bind (.ret (.fst (.var .head))) (.ret (Code.estimateValue extent density)))

end RePPL.Ch

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference Problib.Analysis
open RePPL.Ag.Continuous
open Ch Ch.Semantics

/-! ### Interpretations -/

section Interpretations

variable {context : Ctx} {ty : Ty} (count : Nat) [NeZero count]
  (environment : FirstOrderContext context) (result : FirstOrder ty)

/-- The selected lane's value with the mean weight, as a measurable value. -/
noncomputable def selectedPairEvidence :
    ValueEvidence (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count result) environment))
      (.product result .nnreal) (Code.selectedPair count) :=
  let laneEnvironment := FirstOrderContext.cons (.index [count])
    (FirstOrderContext.cons (populationType count result) environment)
  ⟨_, ValueMeasurable.pair
    (ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
      (ValueMeasurable.tensorIndex (elementType := .product result .nnreal)
        (ValueMeasurable.var laneEnvironment (.tail .head))
        (ValueMeasurable.var laneEnvironment .head)))
    (ValueMeasurable.rename (meanWeightEvidence count environment result).measurable
      laneEnvironment (Renaming.weaken (.index [count])))⟩

/-- The draw by weight's interpretation. -/
noncomputable def selectDrawInterpretation :
    Interpretation (FirstOrderContext.cons (populationType count result) environment)
      (.product result .nnreal) (Code.selectDraw count) :=
  (Interpretation.categorical count _ _ (weightsEvidence count environment result).measurable).bind
    (Interpretation.ret _ (selectedPairEvidence count environment result).measurable)

/-- The draw by weight reads the lane the Church lane draw picks at the
weights, with the mean weight. -/
theorem selectDraw_apply (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) :
    ⟦selectDrawInterpretation count environment result⟧ (draws, input) =
      (laneDraw count fun lane => (draws lane).2).map
        (fun lane => ((draws lane).1, meanWeight (churchLanes count) draws))
        (show MeasurableMap (Space.discrete (Shape.Index [count]))
          (Space.product result.space weightSpace) _ from
          fun _ => Space.discrete_measurable _) := by
  refine (Interpretation.bind_ret_apply _ _
    (selectedPairEvidence count environment result).measurable _).trans ?_
  refine map_congr_fun _ _ _ _ rfl fun lane => ?_
  change ((draws lane).1, ((meanWeightValue count).rename (Renaming.weaken (.index [count]))).eval
      base ((Phrase.admitted_rename _ _).trans (meanWeightEvidence count environment result).pure)
      (lane, draws, input)) = _
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [Renaming.eval_weaken, meanWeight_eval count (meanWeightEvidence count environment result).pure]

/-- Run a population program and select a lane by weight. -/
noncomputable def selectWeightedInterpretation {population : context ⊢ Prob (populationTy count ty)}
    (populationMeaning : Interpretation environment (populationType count result) population) :
    Interpretation environment (.product result .nnreal) (Code.selectWeighted count population) :=
  populationMeaning.bind (selectDrawInterpretation count environment result)

/-- The selected value's interpretation. -/
noncomputable def selectInterpretation {population : context ⊢ Prob (populationTy count ty)}
    (populationMeaning : Interpretation environment (populationType count result) population) :
    Interpretation environment result (Code.select count population) :=
  (selectWeightedInterpretation count environment result populationMeaning).bind
    (Interpretation.ret _ (ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
      (ValueMeasurable.var (FirstOrderContext.cons (.product result .nnreal) environment) .head)))

/-- The reciprocal weight at the selected value, as a measurable value. -/
noncomputable def reciprocalWeightEvidence
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal) :
    ValueEvidence (FirstOrderContext.cons result
        (FirstOrderContext.cons (.product result .nnreal) environment))
      (.product result .nnreal) (Code.reciprocalWeight density.value) :=
  let inner := FirstOrderContext.cons result
    (FirstOrderContext.cons (.product result .nnreal) environment)
  ⟨_, ValueMeasurable.pair (ValueMeasurable.var inner .head)
    (ValueMeasurable.nnrealMul
      (ValueMeasurable.snd (leftType := result) (rightType := .nnreal)
        (ValueMeasurable.var inner (.tail .head)))
      (ValueMeasurable.toNNReal (ValueMeasurable.realDiv
        (ValueMeasurable.nnrealToReal (ValueMeasurable.nnrat inner 1))
        (ValueMeasurable.nnrealToReal (ValueMeasurable.rename density.evidence.measurable inner
          (Renaming.lift (Renaming.weaken (Ty.product ty .nnreal))))))))⟩

/-- Read the selected value from a draw, then weigh it by `Ẑ / γ(x)`. -/
noncomputable def reciprocalTailInterpretation
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal) :
    Interpretation (FirstOrderContext.cons (.product result .nnreal) environment)
      (.product result .nnreal)
      (.bind (.ret (.fst (.var .head))) (.ret (Code.reciprocalWeight density.value))) :=
  (Interpretation.ret _ (ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
      (ValueMeasurable.var (FirstOrderContext.cons (.product result .nnreal) environment) .head))).bind
    (Interpretation.ret _ (reciprocalWeightEvidence environment result density).measurable)

/-- The reciprocal sampler's interpretation. -/
noncomputable def selectionReciprocalInterpretation
    {population : context ⊢ Prob (populationTy count ty)}
    (populationMeaning : Interpretation environment (populationType count result) population)
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal) :
    Interpretation environment (.product result .nnreal)
      (Code.selectionReciprocal count population density.value) :=
  (selectWeightedInterpretation count environment result populationMeaning).bind
    (reciprocalTailInterpretation environment result density)

/-- The tail reads the draw's value and weighs it by `Ẑ / γ(x)`. -/
theorem reciprocalTail_apply
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal)
    (input : Env base context) (draw : ty.denote base × NNReal) :
    ⟦reciprocalTailInterpretation environment result density⟧ (draw, input) =
      Measure.dirac (Space.product result.space weightSpace)
        (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one (density.eval (draw.1, input)))) := by
  refine (Meaning.ret_bind_apply _ ?_ _ _).trans ?_
  · exact ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
      (ValueMeasurable.var (FirstOrderContext.cons (.product result .nnreal) environment) .head)
  refine (Kernel.deterministic_apply _
    (reciprocalWeightEvidence environment result density).measurable _).trans (congrArg _ ?_)
  change (draw.1, NNReal.mul draw.2 (importanceWeightValue (base.nnrealLiteral 1)
      ((density.value.rename (Renaming.lift (Renaming.weaken (Ty.product ty .nnreal)))).eval base
        ((Phrase.admitted_rename _ _).trans density.evidence.pure) (draw.1, draw, input)))) = _
  rw [importanceWeightValue_one, Phrase.eval_rename]
  simp only [JDen.comap]
  rw [Renaming.eval_lift, Renaming.eval_weaken]
  rfl

end Interpretations

section Estimate

variable {context : Ctx} {ty : Ty} (extent : Nat) (environment : FirstOrderContext context)
  (result : FirstOrder ty)

/-- The estimate value, as a measurable value. -/
noncomputable def estimateValueEvidence
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal) :
    ValueEvidence (FirstOrderContext.cons (populationType (extent + 1) result)
        (FirstOrderContext.cons (markedType extent result)
          (FirstOrderContext.cons result environment))) .nnreal
      (Code.estimateValue extent density.value) :=
  let marked := FirstOrderContext.cons (markedType extent result)
    (FirstOrderContext.cons result environment)
  let inner := FirstOrderContext.cons (populationType (extent + 1) result) marked
  ⟨_, ValueMeasurable.nnrealMul
    (ValueMeasurable.rename density.evidence.measurable inner
      (Renaming.comp (Renaming.weaken (markedTy extent ty))
        (Renaming.weaken (populationTy (extent + 1) ty))))
    (ValueMeasurable.toNNReal (ValueMeasurable.realDiv
      (ValueMeasurable.nnrealToReal (ValueMeasurable.nnrat inner 1))
      (ValueMeasurable.nnrealToReal (meanWeightEvidence (extent + 1) marked result).measurable)))⟩

/-- Read the conditional run's population, then return the estimate. -/
noncomputable def estimateTailInterpretation
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal) :
    Interpretation (FirstOrderContext.cons (markedType extent result)
        (FirstOrderContext.cons result environment)) .nnreal
      (.bind (.ret (.fst (.var .head))) (.ret (Code.estimateValue extent density.value))) :=
  (Interpretation.ret _ (ValueMeasurable.fst (leftType := populationType (extent + 1) result)
      (rightType := .index [extent + 1]) (ValueMeasurable.var _ .head))).bind
    (Interpretation.ret _ (estimateValueEvidence extent environment result density).measurable)

/-- The density estimate's interpretation. -/
noncomputable def selectionEstimateInterpretation
    {conditional : Code (ty :: context) .prob (markedTy extent ty)}
    (conditionalMeaning : Interpretation (FirstOrderContext.cons result environment)
      (markedType extent result) conditional)
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal) :
    Interpretation (FirstOrderContext.cons result environment) .nnreal
      (Code.selectionEstimate extent conditional density.value) :=
  conditionalMeaning.bind (estimateTailInterpretation extent environment result density)

/-- The tail returns `γ(x)` times the reciprocal of the run's mean weight. -/
theorem estimateTail_apply
    (density : ChurchValue (FirstOrderContext.cons result environment) .nnreal)
    (input : Env base context) (point : ty.denote base)
    (marked : (markedTy extent ty).denote base) :
    ⟦estimateTailInterpretation extent environment result density⟧ (marked, point, input) =
      Measure.dirac weightSpace (NNReal.mul (density.eval (point, input))
        (NNReal.div NNReal.one (meanWeight (churchLanes (extent + 1)) marked.1))) := by
  refine (Meaning.ret_bind_apply _ ?_ _ _).trans ?_
  · exact ValueMeasurable.fst (leftType := populationType (extent + 1) result)
      (rightType := .index [extent + 1]) (ValueMeasurable.var _ .head)
  refine (Kernel.deterministic_apply _
    (estimateValueEvidence extent environment result density).measurable _).trans
    (congrArg _ ?_)
  have environmentValue : Renaming.eval base
      (Renaming.comp (Renaming.weaken (markedTy extent ty))
        (Renaming.weaken (populationTy (extent + 1) ty)))
      ((marked.1, marked, point, input) :
        Env base (populationTy (extent + 1) ty :: markedTy extent ty :: ty :: context)) =
        (point, input) := by
    apply Env.ext
    intro selected boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar <;> rfl
  change NNReal.mul ((density.value.rename (Renaming.comp (Renaming.weaken (markedTy extent ty))
      (Renaming.weaken (populationTy (extent + 1) ty)))).eval base
        ((Phrase.admitted_rename _ _).trans density.evidence.pure) (marked.1, marked, point, input))
      (importanceWeightValue (base.nnrealLiteral 1) ((meanWeightValue (extent + 1)).eval base
        (meanWeightEvidence (extent + 1) (FirstOrderContext.cons (markedType extent result)
          (FirstOrderContext.cons result environment)) result).pure
        (marked.1, marked, point, input))) = _
  rw [importanceWeightValue_one, meanWeight_eval, Phrase.eval_rename]
  simp only [JDen.comap]
  rw [environmentValue]
  rfl

end Estimate

/-! ### Laws on `Fin` lanes -/

section Laws

variable {context : Ctx} (extent : Nat) (environment : FirstOrderContext context) {current : Ty}
  (currentType : FirstOrder current)

/-- On `Fin` lanes, the draw by weight is Problib's `selection` at the uniform
fallback. -/
theorem selectDraw_fin (input : Env base context)
    (draws : Shape.Index [extent + 1] → current.denote base × NNReal) :
    ⟦selectDrawInterpretation (extent + 1) environment currentType⟧ (draws, input) =
      selection (Lanes.fin (extent + 1)) currentType.space (uniformFallback extent currentType.space)
        (uniformFallback_markov extent currentType.space) (tableFin draws) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [selectDraw_apply]
  refine (lintegral_map _ _ _ measurable).trans ?_
  rw [lintegral_selection _ _ _ _ _ measurable, laneLaw_church,
    lintegral_map _ _ _ (ENNRealMeasurable.of_measurableMap
      (MeasurableMap.from_discrete ennrealBorel _)),
    meanWeight_fin]
  rfl

/-- A population program followed by the draw by weight, read on `Fin` lanes. -/
theorem selectWeighted_fin {population : context ⊢ Prob (populationTy (extent + 1) current)}
    (populationMeaning : Interpretation environment (populationType (extent + 1) currentType)
      population) (input : Env base context) :
    ⟦selectWeightedInterpretation (extent + 1) environment currentType populationMeaning⟧ input =
      (finPopulation (⟦populationMeaning⟧ input)).bind
        (selection (Lanes.fin (extent + 1)) currentType.space
          (uniformFallback extent currentType.space)
          (uniformFallback_markov extent currentType.space)) := by
  refine (Meaning.bind_apply _ _ input).trans ?_
  rw [finPopulation, Measure.bind_map]
  exact congrArg _ (Kernel.ext fun draws =>
    selectDraw_fin extent environment currentType input draws)

/-- `Code.select`'s law is the value of Problib's selection from the population
read on `Fin` lanes. -/
@[trust_claim] theorem select_law {population : context ⊢ Prob (populationTy (extent + 1) current)}
    (populationMeaning : Interpretation environment (populationType (extent + 1) currentType)
      population) (input : Env base context) :
    ⟦selectInterpretation (extent + 1) environment currentType populationMeaning⟧ input =
      ((finPopulation (⟦populationMeaning⟧ input)).bind
        (selection (Lanes.fin (extent + 1)) currentType.space
          (uniformFallback extent currentType.space)
          (uniformFallback_markov extent currentType.space))).map Prod.fst
        (draw_value_measurable currentType.space) := by
  refine (Interpretation.bind_ret_apply _ _ ?_ input).trans ?_
  · exact ValueMeasurable.fst (leftType := currentType) (rightType := .nnreal)
      (ValueMeasurable.var (FirstOrderContext.cons (.product currentType .nnreal) environment) .head)
  rw [selectWeighted_fin]
  rfl

/-- The reciprocal sampler's law: the selected value with `Ẑ / γ(x)`. -/
theorem selectionReciprocal_fin
    {population : context ⊢ Prob (populationTy (extent + 1) current)}
    (populationMeaning : Interpretation environment (populationType (extent + 1) currentType)
      population)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (input : Env base context) :
    ⟦selectionReciprocalInterpretation (extent + 1) environment currentType populationMeaning
        density⟧ input =
      ((finPopulation (⟦populationMeaning⟧ input)).bind
        (selection (Lanes.fin (extent + 1)) currentType.space
          (uniformFallback extent currentType.space)
          (uniformFallback_markov extent currentType.space))).map
        (fun draw => (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one
          (density.eval (draw.1, input)))))
        (density_weight_measurable (weight_inverse_measurable
          (density_value_measurable environment currentType density input))) := by
  have tail : sectionAt ⟦reciprocalTailInterpretation environment currentType density⟧ input =
      Kernel.deterministic (fun draw => (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one
          (density.eval (draw.1, input)))))
        (density_weight_measurable (weight_inverse_measurable
          (density_value_measurable environment currentType density input))) :=
    Kernel.ext fun draw => (sectionAt_apply _ input draw).trans
      ((reciprocalTail_apply environment currentType density input draw).trans
        (Kernel.deterministic_apply (fun draw => (draw.1, NNReal.mul draw.2 (NNReal.div NNReal.one
          (density.eval (draw.1, input)))))
          (density_weight_measurable (weight_inverse_measurable
            (density_value_measurable environment currentType density input))) draw).symm)
  refine (Meaning.bind_apply _ _ input).trans ?_
  show (⟦selectWeightedInterpretation (extent + 1) environment currentType populationMeaning⟧
      input).bind (sectionAt ⟦reciprocalTailInterpretation environment currentType density⟧ input) = _
  rw [tail]
  refine (Measure.bind_deterministic _ _ _).trans ?_
  rw [selectWeighted_fin]
  rfl

/-- The estimate's mean at a point is the conditional run's mean of
`γ(x) / Ẑ_c`. -/
theorem selectionEstimate_mean {conditional : Code (current :: context) .prob (markedTy extent current)}
    (conditionalMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (markedType extent currentType) conditional)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (input : Env base context) (point : current.denote base) :
    lintegral (⟦selectionEstimateInterpretation extent environment currentType conditionalMeaning
        density⟧ (point, input)) (fun weight => ENNReal.finite weight) =
      lintegral (finConditional extent environment ⟦conditionalMeaning⟧ input point)
        (fun marked => ENNReal.finite (NNReal.mul (density.eval (point, input))
          (NNReal.div NNReal.one (meanWeight (Lanes.fin (extent + 1)) marked.1)))) := by
  have weightMeasurable := finite_weight_measurable (MeasurableMap.identity weightSpace)
  have estimateMeasurable : ENNRealMeasurable (markedSpace (Fin (extent + 1)) currentType.space)
      (fun marked => ENNReal.finite (NNReal.mul (density.eval (point, input))
        (NNReal.div NNReal.one (meanWeight (Lanes.fin (extent + 1)) marked.1)))) :=
    finite_weight_measurable (weight_mul_measurable
      (MeasurableMap.constant _ _ (density.eval (point, input)))
      (weight_inverse_measurable (MeasurableMap.comp (meanWeight_measurable _ _)
        (Space.first_measurable _ _))))
  have bound : ⟦selectionEstimateInterpretation extent environment currentType conditionalMeaning
      density⟧ (point, input) = (⟦conditionalMeaning⟧ (point, input)).bind
        (sectionAt ⟦estimateTailInterpretation extent environment currentType density⟧
          (point, input)) :=
    Meaning.bind_apply _ _ _
  rw [bound]
  refine (Measure.lintegral_bind _ _ weightMeasurable).trans ?_
  change _ = lintegral ((⟦conditionalMeaning⟧ (point, input)).map (markedFin extent)
    (markedFin_measurable extent _)) _
  refine Eq.trans ?_ (lintegral_map _ _ _ estimateMeasurable).symm
  refine lintegral_congr _ fun marked => ?_
  rw [sectionAt_apply, estimateTail_apply, lintegral_dirac _ _ weightMeasurable, meanWeight_fin]
  rfl

end Laws

/-! ### The selected law's density -/

section Density

variable {α : Type} {source : Space α} {context : Ctx} (extent : Nat)
  (environment : FirstOrderContext context) {current : Ty} (currentType : FirstOrder current)

/-- At almost surely positive total weight, `Code.select`'s law has density
`x ↦ γ(x) · E_{C(x)}[1/Ẑ]` against the target's reference, from the forward
population's conditional law. -/
@[trust_claim] theorem select_isDensity {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {conditional : Code (current :: context) .prob (markedTy extent current)}
    (forwardMeaning : Interpretation environment (populationType (extent + 1) currentType)
      forward)
    (conditionalMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (markedType extent currentType) conditional)
    (input : Env base context) {target reference : Measure currentType.space}
    {density : current.denote base → NNReal}
    (densityMeasurable : MeasurableMap currentType.space weightSpace density)
    (law : ConditionalLaw (Lanes.fin (extent + 1)) (finPopulation (⟦forwardMeaning⟧ input)) target
      (finConditional extent environment ⟦conditionalMeaning⟧ input))
    (isDensity : Measure.IsDensity target reference fun point => ENNReal.finite (density point))
    (positive : (finPopulation (⟦forwardMeaning⟧ input)).AE fun draws =>
      totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    Measure.IsDensity (⟦selectInterpretation (extent + 1) environment currentType forwardMeaning⟧
        input) reference
      (selectedDensity (Lanes.fin (extent + 1))
        (finConditional extent environment ⟦conditionalMeaning⟧ input)
        fun point => ENNReal.finite (density point)) := by
  rw [select_law, selected_eq_positive _ _ _ positive]
  exact selected_density law (finite_weight_measurable densityMeasurable) isDensity

/-- The selected law's density is jointly measurable in the parameter and the
point. -/
theorem selectedDensity_joint {encode : α → Env base context}
    (measurable : MeasurableMap source environment.space encode)
    {conditional : Code (current :: context) .prob (markedTy extent current)}
    (conditionalMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (markedType extent currentType) conditional)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal) :
    ENNRealMeasurable (Space.product source currentType.space) fun pair =>
      selectedDensity (Lanes.fin (extent + 1))
        (finConditional extent environment ⟦conditionalMeaning⟧ (encode pair.1))
        (fun point => ENNReal.finite (density.eval (point, encode pair.1))) pair.2 := by
  have reads : MeasurableMap (Space.product source currentType.space)
      (Space.product currentType.space environment.space) fun pair => (pair.2, encode pair.1) :=
    Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp measurable (Space.first_measurable _ _))
  exact ENNRealMeasurable.mul
    (finite_weight_measurable (MeasurableMap.comp density.evidence.measurable reads))
    (Kernel.lintegral_measurable ((⟦conditionalMeaning⟧.precomp _ reads).map (markedFin extent)
      (markedFin_measurable extent _)) (inverseMeanWeight_measurable _ _))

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
    (populationMeaning : Interpretation environment (populationType (extent + 1) currentType)
      population)
    (density : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (input : Env base context) :
    (⟦selectionReciprocalInterpretation (extent + 1) environment currentType populationMeaning
        density⟧ input).map Prod.fst (Space.first_measurable currentType.space weightSpace) =
      ⟦selectInterpretation (extent + 1) environment currentType populationMeaning⟧ input := by
  rw [selectionReciprocal_fin, select_law]
  exact map_first_reweight _ (weight_inverse_measurable
    (density_value_measurable environment currentType density input))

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
    (conditional : Encoded.ChurchConditionalAnswer extent source environment currentType forward
      target encoding)
    (forwardMeaning : Nonempty (Interpretation environment
      (populationType (extent + 1) currentType) forward))
    (density : Encoded.ChurchDensityAnswer source environment currentType .sfin target reference
      encoding)
    (positive : ∀ (meaning : Interpretation environment (populationType (extent + 1) currentType)
        forward) parameter,
      (finPopulation (⟦meaning⟧ (encoding.encode parameter))).AE fun draws =>
        totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    ChurchStrictReciprocalAnswer source environment currentType (Code.select (extent + 1) forward)
      reference encoding where
  exhibit := Code.selectionReciprocal (extent + 1) forward density.exhibit.value
  ledger := conditional.ledger.append density.ledger
  holds := by
    obtain ⟨forwardMeaning⟩ := forwardMeaning
    obtain ⟨targetLaw, conditionalKernel, targetDenotes,
      ⟨population, ⟨forwardFamily, forwardDenotes, forwardView⟩, laws⟩,
      ⟨conditionalMeaning, realized⟩⟩ := conditional.holds
    have populationLaw :
        ⟦forwardMeaning⟧.precomp encoding.encode encoding.measurable = population :=
      (sem_familyView forwardDenotes forwardMeaning).symm.trans forwardView
    have sameDensity : density.target = targetLaw :=
      (churchLawSubject context .sfin current).functional density.denotation targetDenotes
    have densityHeld := (Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [sameDensity] at densityHeld
    obtain ⟨_, isDensity⟩ := densityHeld
    have densityRealized := density.realization
    generalize familyView source environment currentType encoding.encode encoding.measurable
      targetLaw = targetKernel at laws isDensity
    have densityMeasurable : ∀ parameter, MeasurableMap currentType.space weightSpace
        fun point => density.exhibit.eval (point, encoding.encode parameter) := fun parameter =>
      density_value_measurable environment currentType density.exhibit (encoding.encode parameter)
    have densityAt : ∀ parameter, Measure.IsDensity (targetKernel parameter) (reference parameter)
        fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)) :=
      fun parameter => by
        have reads : density.witness parameter =
            fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)) :=
          funext fun point => (densityRealized parameter point).symm
        rw [← reads]
        exact isDensity parameter
    have lawAt : ∀ parameter, ConditionalLaw (Lanes.fin (extent + 1))
        (finPopulation (⟦forwardMeaning⟧ (encoding.encode parameter))) (targetKernel parameter)
        (finConditional extent environment ⟦conditionalMeaning⟧ (encoding.encode parameter)) :=
      fun parameter => by
        have law := laws parameter
        rw [← populationLaw, ← realized parameter] at law
        exact law
    have selectedAt := fun parameter => select_isDensity extent environment currentType
      forwardMeaning conditionalMeaning (encoding.encode parameter) (densityMeasurable parameter)
      (lawAt parameter) (densityAt parameter) (positive forwardMeaning parameter)
    apply law_holds_of (selectInterpretation (extent + 1) environment currentType forwardMeaning)
    refine ⟨
      ⟦selectionReciprocalInterpretation (extent + 1) environment currentType forwardMeaning
        density.exhibit⟧.precomp encoding.encode encoding.measurable,
      ⟨⟨fun parameter point => selectedDensity (Lanes.fin (extent + 1))
          (finConditional extent environment ⟦conditionalMeaning⟧ (encoding.encode parameter))
          (fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)))
          point,
        ⟨selectedDensity_joint extent environment currentType encoding.measurable
          conditionalMeaning density.exhibit, selectedAt⟩,
        fun parameter => ⟨?_, ?_⟩⟩, fun parameter => ?_⟩,
      ⟨selectionReciprocalInterpretation (extent + 1) environment currentType forwardMeaning
        density.exhibit, rfl⟩⟩
    · refine Measure.finite_ae_of_density (selectedDensity_measurable _ _
        (finite_weight_measurable (densityMeasurable parameter))) (selectedAt parameter) ?_
      rw [((selectInterpretation (extent + 1) environment currentType forwardMeaning).probability
        (encoding.encode parameter)).univ_eq_one]
      exact True.intro
    · rw [Kernel.precomp_apply, selectionReciprocal_fin]
      exact selected_reciprocal_properlyWeighted (lawAt parameter)
        (finConditional_markov extent (environment := environment) (currentType := currentType)
          conditionalMeaning (encoding.encode parameter))
        ((forwardMeaning.probability (encoding.encode parameter)).map _ _)
        (uniformFallback extent currentType.space) (uniformFallback_markov extent currentType.space)
        (densityMeasurable parameter) (densityAt parameter)
    · rw [Kernel.precomp_apply, Kernel.precomp_apply]
      exact selectionReciprocal_marginal (extent := extent) (environment := environment)
        (currentType := currentType) forwardMeaning density.exhibit (encoding.encode parameter)

/-- `selectionReciprocal`: `strictSelectionReciprocal`, forgetting the drawn
point's law. The premises are the same. -/
@[macro_inline, trust_claim] def selectionReciprocal
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Encoded.ChurchConditionalAnswer extent source environment currentType forward
      target encoding)
    (forwardMeaning : Nonempty (Interpretation environment
      (populationType (extent + 1) currentType) forward))
    (density : Encoded.ChurchDensityAnswer source environment currentType .sfin target reference
      encoding)
    (positive : ∀ (meaning : Interpretation environment (populationType (extent + 1) currentType)
        forward) parameter,
      (finPopulation (⟦meaning⟧ (encoding.encode parameter))).AE fun draws =>
        totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    ChurchReciprocalAnswer source environment currentType .prob (Code.select (extent + 1) forward)
      reference encoding where
  exhibit := Code.selectionReciprocal (extent + 1) forward density.exhibit.value
  ledger := conditional.ledger.append density.ledger
  holds := (strictSelectionReciprocal conditional forwardMeaning density positive).weak.holds

/-- `selectionDensity`: at a point `x`, run the conditional program pinned
there and return `γ(x) / Ẑ_c`. Its mean is `Code.select`'s density at `x`
(`selected_density_unbiased`). The premises are `selectionReciprocal`'s. -/
@[macro_inline, trust_claim] def selectionDensity
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    {target : context ⊢ Measure current} {reference : Kernel source currentType.space}
    (conditional : Encoded.ChurchConditionalAnswer extent source environment currentType forward
      target encoding)
    (forwardMeaning : Nonempty (Interpretation environment
      (populationType (extent + 1) currentType) forward))
    (density : Encoded.ChurchDensityAnswer source environment currentType .sfin target reference
      encoding)
    (positive : ∀ (meaning : Interpretation environment (populationType (extent + 1) currentType)
        forward) parameter,
      (finPopulation (⟦meaning⟧ (encoding.encode parameter))).AE fun draws =>
        totalWeight (Lanes.fin (extent + 1)) draws ≠ NNReal.zero) :
    ChurchDensityEstimateAnswer source environment currentType .prob
      (Code.select (extent + 1) forward) reference encoding where
  exhibit := Code.selectionEstimate extent conditional.exhibit density.exhibit.value
  ledger := conditional.ledger.append density.ledger
  holds := by
    obtain ⟨forwardMeaning⟩ := forwardMeaning
    obtain ⟨targetLaw, conditionalKernel, targetDenotes,
      ⟨population, ⟨forwardFamily, forwardDenotes, forwardView⟩, laws⟩,
      ⟨conditionalMeaning, realized⟩⟩ := conditional.holds
    have populationLaw :
        ⟦forwardMeaning⟧.precomp encoding.encode encoding.measurable = population :=
      (sem_familyView forwardDenotes forwardMeaning).symm.trans forwardView
    have sameDensity : density.target = targetLaw :=
      (churchLawSubject context .sfin current).functional density.denotation targetDenotes
    have densityHeld := (Request.pullback_sat _ _ _ _).mp density.satisfaction
    rw [sameDensity] at densityHeld
    obtain ⟨_, isDensity⟩ := densityHeld
    have densityRealized := density.realization
    generalize familyView source environment currentType encoding.encode encoding.measurable
      targetLaw = targetKernel at laws isDensity
    have densityMeasurable : ∀ parameter, MeasurableMap currentType.space weightSpace
        fun point => density.exhibit.eval (point, encoding.encode parameter) := fun parameter =>
      density_value_measurable environment currentType density.exhibit (encoding.encode parameter)
    have densityAt : ∀ parameter, Measure.IsDensity (targetKernel parameter) (reference parameter)
        fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)) :=
      fun parameter => by
        have reads : density.witness parameter =
            fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)) :=
          funext fun point => (densityRealized parameter point).symm
        rw [← reads]
        exact isDensity parameter
    have lawAt : ∀ parameter, ConditionalLaw (Lanes.fin (extent + 1))
        (finPopulation (⟦forwardMeaning⟧ (encoding.encode parameter))) (targetKernel parameter)
        (finConditional extent environment ⟦conditionalMeaning⟧ (encoding.encode parameter)) :=
      fun parameter => by
        have law := laws parameter
        rw [← populationLaw, ← realized parameter] at law
        exact law
    let estimate := selectionEstimateInterpretation extent environment currentType
      conditionalMeaning density.exhibit
    apply law_holds_of (selectInterpretation (extent + 1) environment currentType forwardMeaning)
    refine ⟨
      ⟦estimate⟧.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable,
      ⟨fun parameter point => selectedDensity (Lanes.fin (extent + 1))
          (finConditional extent environment ⟦conditionalMeaning⟧ (encoding.encode parameter))
          (fun point => ENNReal.finite (density.exhibit.eval (point, encoding.encode parameter)))
          point,
        ⟨selectedDensity_joint extent environment currentType encoding.measurable
          conditionalMeaning density.exhibit, fun parameter => select_isDensity extent environment
            currentType forwardMeaning conditionalMeaning (encoding.encode parameter)
            (densityMeasurable parameter) (lawAt parameter) (densityAt parameter)
            (positive forwardMeaning parameter)⟩,
        ⟨fun pair => ?_, fun pair => ?_⟩⟩,
      ⟨estimate, rfl⟩⟩
    · rw [Kernel.precomp_apply]
      exact estimate.probability _
    · obtain ⟨parameter, point⟩ := pair
      have unbiased := (selected_density_unbiased (lawAt parameter)
        (finConditional_markov extent (environment := environment) (currentType := currentType)
          conditionalMeaning (encoding.encode parameter))
        (finConditionalFinite extent environment conditionalMeaning.meaning.sfinite
          (encoding.encode parameter))
        (densityMeasurable parameter) (densityAt parameter)).2
      rw [Kernel.precomp_apply]
      refine (selectionEstimate_mean extent environment currentType conditionalMeaning
        density.exhibit (encoding.encode parameter) point).trans ?_
      refine Eq.trans ?_ (unbiased.mean_eq point)
      rw [readEstimate_apply]
      exact (lintegral_map _ _ _
        (finite_weight_measurable (MeasurableMap.identity weightSpace))).symm

end Templates

end RePPL.Ag.Templates
