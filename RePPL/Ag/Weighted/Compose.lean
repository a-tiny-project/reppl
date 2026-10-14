import RePPL.Ag.Continuous.Weighting
import RePPL.Ch.Semantics.Conditioning
import Trust.Claim

/-! Composition of properly weighted Church programs.

A weighted bind draws from each child and multiplies the two returned weights.
Its interpretation is Problib's `reweight` followed by measure bind, so the
existing proper weighting algebra proves the law of the actual delivered
program. The continuation reads the first value and the original context. Both
source interpretations and both children's proper weighting remains explicit. -/

set_option autoImplicit false

namespace RePPL.Ag.Weighted

open Ch Ch.Semantics Continuous Problib.Measure Problib.Real Problib.Inference

variable {context : Ctx} {current result : Ty}

/-- Keep the next value and multiply its weight by the incoming weight. -/
def multiplyWeights : (context, current × ℝ≥0, result × ℝ≥0) ⊢ result × ℝ≥0 :=
  .pair (.fst (.var .head))
    (.nnrealMul (.snd (.var (.tail .head))) (.snd (.var .head)))

private theorem multiplyWeights_pure (currentType : FirstOrder current)
    (resultType : FirstOrder result) :
    Pure (multiplyWeights (context := context) (current := current) (result := result)) := by
  change Phrase.admitted _ = true
  simp [multiplyWeights, Phrase.admitted, Ty.total, currentType.total, resultType.total]

private theorem multiplyWeights_measurable (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result) :
    ValueMeasurable
      (FirstOrderContext.cons (.product resultType .nnreal)
        (FirstOrderContext.cons (.product currentType .nnreal) environment))
      (.product resultType .nnreal) multiplyWeights
      (multiplyWeights_pure currentType resultType) :=
  ValueMeasurable.pair
    (ValueMeasurable.fst (leftType := resultType) (rightType := .nnreal) (ValueMeasurable.var _ .head))
    (ValueMeasurable.nnrealMul
      (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal)
        (ValueMeasurable.var _ (.tail .head)))
      (ValueMeasurable.snd (leftType := resultType) (ValueMeasurable.var _ .head)))

/-- Continue at the incoming value, retaining its weight until the next return. -/
def reweightCode (next : (context, current) ⊢ Prob (result × ℝ≥0)) :
    (context, current × ℝ≥0) ⊢ Prob (result × ℝ≥0) :=
  .bind (next.subst valueSubstitution) (.ret multiplyWeights)

/-- Ordinary dependent bind of two weighted programs. -/
def weightedBind (first : context ⊢ Prob (current × ℝ≥0))
    (next : (context, current) ⊢ Prob (result × ℝ≥0)) :
    context ⊢ Prob (result × ℝ≥0) :=
  .bind first (reweightCode next)

noncomputable def reweightCodeInterpretation
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result)
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (nextMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (.product resultType .nnreal) next) :
    Interpretation (FirstOrderContext.cons (.product currentType .nnreal) environment)
      (.product resultType .nnreal) (reweightCode next) :=
  (nextMeaning.subst _ valueSubstitution (valueSubstitution_measurable environment currentType)).bind
    (Interpretation.ret _ (multiplyWeights_measurable environment currentType resultType))

/-- Admitted child programs compose into an admitted weighted bind. -/
@[trust_claim] theorem weightedBind_runnable
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)}
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (firstRuns : Runnable first) (nextRuns : Runnable next) :
    Runnable (weightedBind first next) :=
  Runnable.bind _ _ firstRuns (Runnable.bind _ _
    (HigherOrder.Supported.subst nextRuns valueSubstitution
      (HigherOrder.SubstitutionSupported.of_pure (valueSubstitution_pure environment currentType)))
    (Runnable.ret _ (multiplyWeights_pure currentType resultType)))

/-- The interpretation is derived from the same two programs that execute. -/
noncomputable def weightedBindInterpretation
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)}
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (nextMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (.product resultType .nnreal) next) :
    Interpretation environment (.product resultType .nnreal) (weightedBind first next) :=
  firstMeaning.bind (reweightCodeInterpretation environment currentType resultType nextMeaning)

/-- The executable continuation denotes the general measure reweighting kernel. -/
@[trust_claim] theorem reweightCode_apply
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result)
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (nextMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (.product resultType .nnreal) next) (input : Env base context) :
    sectionAt ⟦reweightCodeInterpretation environment currentType resultType nextMeaning⟧ input =
      reweight (sectionAt ⟦nextMeaning⟧ input)
        (sectionAtFinite nextMeaning.meaning.sfinite input) := by
  apply Kernel.ext
  intro draw
  rw [sectionAt_apply, reweightCodeInterpretation, Interpretation.bind_ret_apply, reweight_apply]
  refine map_congr_fun _ _ _ _ ?_ (fun _ => rfl)
  rw [Interpretation.subst_apply, valueSubstitution_eval, sectionAt_apply]

/-- At each original context the actual weighted bind has Problib's bind law. -/
@[trust_claim] theorem weightedBind_apply
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)}
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (nextMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (.product resultType .nnreal) next) (input : Env base context) :
    ⟦weightedBindInterpretation environment currentType resultType firstMeaning nextMeaning⟧ input =
      (⟦firstMeaning⟧ input).bind (reweight (sectionAt ⟦nextMeaning⟧ input)
        (sectionAtFinite nextMeaning.meaning.sfinite input)) := by
  change (firstMeaning.meaning.bind
    (reweightCodeInterpretation environment currentType resultType nextMeaning).meaning).kernel
      input = _
  rw [Meaning.bind_apply]
  exact congrArg (fun step => (⟦firstMeaning⟧ input).bind step)
    (reweightCode_apply environment currentType resultType nextMeaning input)

/-- Child proper weighting derives proper weighting of a bind stated on
measures: the first sampler is properly weighted for `target`, and the next one
for `fibers` at every drawn value. The target carries no finiteness premise;
the delivered next sampler's own s-finiteness is what the algebra uses. -/
@[trust_claim] theorem weightedBind_properlyWeighted_at
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)}
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (nextMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (.product resultType .nnreal) next)
    (input : Env base context) (target : Measure currentType.space)
    (fibers : Kernel currentType.space resultType.space)
    (firstLaw : Problib.Inference.ProperlyWeighted target (⟦firstMeaning⟧ input))
    (nextLaw : ∀ value, Problib.Inference.ProperlyWeighted
      (fibers value) (⟦nextMeaning⟧ (value, input))) :
    Problib.Inference.ProperlyWeighted (target.bind fibers)
      (⟦weightedBindInterpretation environment currentType resultType firstMeaning nextMeaning⟧
        input) := by
  have same : barycenterKernel (sectionAt ⟦nextMeaning⟧ input) = fibers :=
    Kernel.ext fun value => (nextLaw value).change
  have composed := weighted_bind
    (fun value => nextMeaning.probability (value, input))
    (sectionAtFinite nextMeaning.meaning.sfinite input) firstLaw
  change Problib.Inference.ProperlyWeighted
    (target.bind (barycenterKernel (sectionAt ⟦nextMeaning⟧ input)))
    ((⟦firstMeaning⟧ input).bind (reweight (sectionAt ⟦nextMeaning⟧ input)
      (sectionAtFinite nextMeaning.meaning.sfinite input))) at composed
  rw [same] at composed
  rw [weightedBind_apply]
  exact composed

/-- Child proper weighting derives proper weighting of the original source bind.
Only continuation fibers at the current input are required. -/
@[trust_claim] theorem weightedBind_properlyWeighted
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result) {firstGrade nextGrade : Grade}
    {source : Code context firstGrade current}
    {continuation : Code (current :: context) nextGrade result}
    {first : context ⊢ Prob (current × ℝ≥0)}
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (sourceMeaning : Interpretation environment currentType source)
    (continuationMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      resultType continuation)
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (nextMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (.product resultType .nnreal) next)
    (input : Env base context)
    (firstLaw : Problib.Inference.ProperlyWeighted (⟦sourceMeaning⟧ input) (⟦firstMeaning⟧ input))
    (nextLaw : ∀ value, Problib.Inference.ProperlyWeighted
      (⟦continuationMeaning⟧ (value, input)) (⟦nextMeaning⟧ (value, input))) :
    Problib.Inference.ProperlyWeighted (⟦sourceMeaning.bind continuationMeaning⟧ input)
      (⟦weightedBindInterpretation environment currentType resultType firstMeaning nextMeaning⟧
        input) :=
  (Meaning.bind_apply sourceMeaning.meaning continuationMeaning.meaning input).symm ▸
    weightedBind_properlyWeighted_at environment currentType resultType firstMeaning nextMeaning
      input (⟦sourceMeaning⟧ input) (sectionAt ⟦continuationMeaning⟧ input) firstLaw nextLaw

/-- Change a weighted draw's value while retaining its weight. -/
def mapWeightedValue (mapping : (context, current) ⊢ result) :
    (context, current × ℝ≥0) ⊢ result × ℝ≥0 :=
  .pair (mapping.subst valueSubstitution) (.snd (.var .head))

/-- A pure map of an executed weighted program, with captured context. -/
def weightedMap (first : context ⊢ Prob (current × ℝ≥0))
    (mapping : (context, current) ⊢ result) : context ⊢ Prob (result × ℝ≥0) :=
  .bind first (.ret (mapWeightedValue mapping))

private def mapWeightedValueEvidence (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType) :
    ValueEvidence (FirstOrderContext.cons (.product currentType .nnreal) environment)
      (.product resultType .nnreal) (mapWeightedValue mapping.value) :=
  ⟨_, ValueMeasurable.pair
    (ValueMeasurable.subst mapping.evidence.measurable valueSubstitution
      (valueSubstitution_measurable environment currentType).pure
      (valueSubstitution_measurable environment currentType).measurable)
    (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal) (ValueMeasurable.var _ .head))⟩

/-- A pure result map keeps an admitted weighted program admitted. -/
@[trust_claim] theorem weightedMap_runnable
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result) {first : context ⊢ Prob (current × ℝ≥0)}
    (firstRuns : Runnable first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType) :
    Runnable (weightedMap first mapping.value) :=
  Runnable.bind _ _ firstRuns (Runnable.ret _
    (mapWeightedValueEvidence environment currentType resultType mapping).pure)

noncomputable def weightedMapInterpretation
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result) {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType) :
    Interpretation environment (.product resultType .nnreal) (weightedMap first mapping.value) :=
  firstMeaning.bind (Interpretation.ret _
    (mapWeightedValueEvidence environment currentType resultType mapping).measurable)

theorem mappingAt_measurable (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (input : Env base context) :
    MeasurableMap currentType.space resultType.space (fun value => mapping.eval (value, input)) :=
  MeasurableMap.comp mapping.evidence.measurable
    (Space.pair_measurable (MeasurableMap.identity currentType.space)
      (MeasurableMap.constant currentType.space environment.space input))

/-- The mapped executable changes only the draw's value, retaining its weight. -/
@[trust_claim] theorem weightedMap_apply
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result) {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (input : Env base context) :
    ⟦weightedMapInterpretation environment currentType resultType firstMeaning mapping⟧ input =
      (⟦firstMeaning⟧ input).map (fun draw => (mapping.eval (draw.1, input), draw.2))
        (value_map_measurable
          (mappingAt_measurable environment currentType resultType mapping input)) := by
  rw [weightedMapInterpretation, Interpretation.bind_ret_apply]
  apply map_congr_fun _ _ _ _ rfl
  intro draw
  change ((mapping.value.subst valueSubstitution).eval base _ (draw, input), draw.2) = _
  rw [eval_subst_pure mapping.evidence.pure valueSubstitution
    (valueSubstitution_measurable environment currentType).pure, valueSubstitution_eval]
  rfl
  all_goals exact (mapWeightedValueEvidence environment currentType resultType mapping).measurable

/-- A pure result map preserves proper weighting stated on measures: the mapped
sampler is properly weighted for the target's image under the map. -/
@[trust_claim] theorem weightedMap_properlyWeighted_at
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result) {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (input : Env base context) (target : Measure currentType.space)
    (law : Problib.Inference.ProperlyWeighted target (⟦firstMeaning⟧ input)) :
    Problib.Inference.ProperlyWeighted
      (target.map (fun value => mapping.eval (value, input))
        (mappingAt_measurable environment currentType resultType mapping input))
      (⟦weightedMapInterpretation environment currentType resultType firstMeaning mapping⟧ input) := by
  rw [weightedMap_apply]
  exact weighted_map (mappingAt_measurable environment currentType resultType mapping input) law

/-- A pure result map preserves proper weighting for the original mapped source.
In particular, a continuation can retain its outer context in a result pair. -/
@[trust_claim] theorem weightedMap_properlyWeighted
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result) {grade : Grade} {source : Code context grade current}
    {first : context ⊢ Prob (current × ℝ≥0)}
    (sourceMeaning : Interpretation environment currentType source)
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (input : Env base context)
    (law : Problib.Inference.ProperlyWeighted (⟦sourceMeaning⟧ input) (⟦firstMeaning⟧ input)) :
    Problib.Inference.ProperlyWeighted
      (⟦sourceMeaning.bind (Interpretation.ret mapping.value mapping.evidence.measurable)⟧ input)
      (⟦weightedMapInterpretation environment currentType resultType firstMeaning mapping⟧ input) := by
  rw [Interpretation.bind_ret_apply]
  exact weightedMap_properlyWeighted_at environment currentType resultType firstMeaning mapping
    input (⟦sourceMeaning⟧ input) law

end RePPL.Ag.Weighted
