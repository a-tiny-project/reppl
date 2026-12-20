module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Tools
public import RePPL.Ch.Meaning.Space.Renaming
meta import Trust.Claim

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Compose

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Measurable.Substitution Exact.Plan Exact.Weighting Probability.Measure Probability.Real Probability.Inference

variable {context : Ctx} {current result : Ty}

def multiplyWeights : (context, current × ℝ≥0, result × ℝ≥0) ⊢ result × ℝ≥0 :=
  ch% first, next ⊢ (next.1, first.2 * next.2)

theorem multiplyWeights_pure (currentType : FirstOrder current) (resultType : FirstOrder result) :
    Pure (multiplyWeights (context := context) (current := current) (result := result)) := by
  change Phrase.admitted _ = true
  simp [multiplyWeights, Phrase.admitted, Ty.total, currentType.total, resultType.total]

theorem multiplyWeights_measurable (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result) :
    ValueMeasurable
      (FirstOrderContext.cons (.product resultType (.real .nonneg))
        (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
      (.product resultType (.real .nonneg)) multiplyWeights
      (multiplyWeights_pure currentType resultType) :=
  ValueMeasurable.pair
    (ValueMeasurable.fst (leftType := resultType) (rightType := (.real .nonneg))
      (ValueMeasurable.var _ .head))
    (ValueMeasurable.binary (resultType := .real .nonneg) (.mul rfl)
      (ValueMeasurable.snd (leftType := currentType) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ (.tail .head)))
      (ValueMeasurable.snd (leftType := resultType) (ValueMeasurable.var _ .head)))

def reweightCode (next : (context, current) ⊢ Prob (result × ℝ≥0)) :
    (context, current × ℝ≥0) ⊢ Prob (result × ℝ≥0) :=
  ch% do
    let draw ← next.subst valueSubstitution
    pure multiplyWeights

/-- Compose two weighted samplers as λCh probability code. First draw
`(x, w)` from `first`, then run `next` with `x` added to the original environment
to draw `(y, v)`, and return `(y, w * v)`. The continuation receives the first
value but not its weight. This definition constructs the program. Proper
weighting of the result requires the component guarantees stated by
`weightedBind_properlyWeighted`. -/
def weightedBind (first : context ⊢ Prob (current × ℝ≥0))
    (next : (context, current) ⊢ Prob (result × ℝ≥0)) : context ⊢ Prob (result × ℝ≥0) :=
  ch% do
    let draw ← first
    reweightCode next

@[trust_claim] theorem weightedBind_runnable (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)} {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (firstRuns : Runnable first) (nextRuns : Runnable next) : Runnable (weightedBind first next) :=
  Runnable.bind _ _ firstRuns
    (Runnable.bind _ _
      (Support.Supported.subst nextRuns valueSubstitution
        (Support.SubstitutionSupported.of_pure (valueSubstitution_pure environment currentType)))
      (Runnable.ret _ (multiplyWeights_pure currentType resultType)))

@[trust_claim] theorem reweightCodeFirstOrder (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (nextMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product resultType (.real .nonneg)) next) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product resultType (.real .nonneg)) (reweightCode next) :=
  (nextMeaning.subst (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      valueSubstitution valueSubstitution_safe).bind
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
      (multiplyWeights_pure currentType resultType))

@[trust_claim] theorem weightedBindFirstOrder (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)} {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (nextMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product resultType (.real .nonneg)) next) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product resultType (.real .nonneg)) (weightedBind first next) :=
  firstMeaning.bind (reweightCodeFirstOrder environment currentType resultType nextMeaning)

@[trust_claim] theorem reweightCode_delivers (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (nextMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product resultType (.real .nonneg)) next)
    (input : Env base context) :
    sectionAt ((reweightCodeFirstOrder environment currentType resultType nextMeaning).kernel)
        input =
      reweight (sectionAt (nextMeaning.kernel) input)
        (sectionAtFinite (nextMeaning.kernel_isSFinite) input) := by
  apply Kernel.ext
  intro draw
  change (reweightCodeFirstOrder environment currentType resultType nextMeaning).kernel
    (draw, input) = _
  rw [reweight_apply, sectionAt_apply]
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret
      (.product resultType (.real .nonneg)) (multiplyWeights_pure currentType resultType)
      (reweightCodeFirstOrder environment currentType resultType nextMeaning)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
        (multiplyWeights_pure currentType resultType))
      (draw, input)
      (MeasurableMap.comp (multiplyWeights_measurable environment currentType resultType)
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)))).trans
    ?_
  refine map_congr_fun _ _ _ _ ?_
    (fun _ => by simp only [multiplyWeights, phrase_eval, Var.get] <;> rfl)
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply _ nextMeaning
      (valueSubstitution_pure environment currentType) valueSubstitution_safe (draw, input)).trans
    ?_
  rw [valueSubstitution_eval]

/-- The kernel of the composed λCh program is the measure obtained by
running the first weighted sampler and then the continuation while multiplying
their weights. `firstMeaning` and `nextMeaning` supply safe first-order
interpretations, and `input` fixes the original environment.
`sectionAt` holds that environment fixed while varying the first draw's value.
`reweight` runs this continuation kernel at a pair `(x, w)` and changes each
returned `(y, v)` to `(y, w * v)`. Measure `bind` integrates these conditional
measures against the first sampler's law. The required s-finiteness of the
continuation comes from its interpretation. No proper-weighting assumption is
needed for this equality of program meanings. -/
@[trust_claim] theorem weightedBind_delivers (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)} {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (nextMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product resultType (.real .nonneg)) next)
    (input : Env base context) :
    ((weightedBindFirstOrder environment currentType resultType firstMeaning nextMeaning).kernel)
        input =
      ((firstMeaning.kernel) input).bind (reweight (sectionAt (nextMeaning.kernel) input)
        (sectionAtFinite (nextMeaning.kernel_isSFinite) input)) := by
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply
      (.product currentType (.real .nonneg))
      (weightedBindFirstOrder environment currentType resultType firstMeaning nextMeaning)
      (reweightCodeFirstOrder environment currentType resultType nextMeaning) input).trans
    ?_
  change (firstMeaning.kernel input).bind _ = (firstMeaning.kernel input).bind _
  apply congrArg (fun step => (firstMeaning.kernel input).bind step)
  apply Kernel.ext
  intro draw
  exact congrArg (fun kernel => kernel draw)
    (reweightCode_delivers environment currentType resultType nextMeaning input)

/-- At a fixed environment, composing properly weighted samplers and
multiplying their weights gives a properly weighted sampler for the composite
target. `target` is the first target measure, and `fibers x` is the continuation
target after value `x`. `firstLaw` certifies the first sampler for `target`,
and `nextLaw` certifies the next sampler for `fibers x` at every `x`.

The supplied first-order interpretations give both programs safe measurable
kernels. `target.bind fibers` integrates the continuation target against the
first target. The conclusion says the composed program is a probability law
of `(Y, W)` whose expected weighted point mass is that composite measure.
Thus every nonnegative measurable test function has the required weighted
expectation. No normalization or positive-mass premise is imposed. -/
@[trust_claim] theorem weightedBind_properlyWeighted_at
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result) {first : context ⊢ Prob (current × ℝ≥0)}
    {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (nextMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product resultType (.real .nonneg)) next)
    (input : Env base context) (target : Measure currentType.space)
    (fibers : Kernel currentType.space resultType.space)
    (firstLaw : Probability.Inference.ProperlyWeighted target ((firstMeaning.kernel) input))
    (nextLaw : ∀ value,
      Probability.Inference.ProperlyWeighted (fibers value) ((nextMeaning.kernel) (value, input))) :
    Probability.Inference.ProperlyWeighted (target.bind fibers)
      (((weightedBindFirstOrder environment currentType resultType firstMeaning nextMeaning).kernel)
        input) := by
  have same : barycenterKernel (sectionAt (nextMeaning.kernel) input) = fibers :=
    Kernel.ext fun value => (nextLaw value).change
  have composed := weighted_bind (fun value => (nextLaw value).probability)
    (sectionAtFinite (nextMeaning.kernel_isSFinite) input) firstLaw
  change Probability.Inference.ProperlyWeighted
    (target.bind (barycenterKernel (sectionAt (nextMeaning.kernel) input)))
    (((firstMeaning.kernel) input).bind (reweight (sectionAt (nextMeaning.kernel) input)
      (sectionAtFinite (nextMeaning.kernel_isSFinite) input))) at composed
  rw [same] at composed
  rw [weightedBind_delivers environment currentType resultType firstMeaning nextMeaning]
  exact composed

/-- Weighted sampling is preserved by sequential composition of source
programs. `sourceMeaning` and `continuationMeaning` interpret the two source
programs, while `firstMeaning` and `nextMeaning` interpret their weighted
samplers. All four are safe first-order interpretations.

At the fixed `input`, `firstLaw` requires proper weighting for the first source,
and `nextLaw` requires it for the continuation at every possible intermediate
value. The resulting `weightedBind` program returns the continuation's value
with the product of both weights. It is properly weighted for the source bind:
reweighting its probability law by the returned weight recovers the measure of
running `source` followed by `continuation`. The source effects may differ, and their bind combines them through the
language's grading rules. -/
@[trust_claim] theorem weightedBind_properlyWeighted (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    {firstGrade nextGrade : Grade} {source : Code context firstGrade current}
    {continuation : Code (current :: context) nextGrade result}
    {first : context ⊢ Prob (current × ℝ≥0)} {next : (context, current) ⊢ Prob (result × ℝ≥0)}
    (sourceMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType
      source)
    (continuationMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) resultType continuation)
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (nextMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product resultType (.real .nonneg)) next)
    (input : Env base context)
    (firstLaw : Probability.Inference.ProperlyWeighted (sourceMeaning.kernel input)
      ((firstMeaning.kernel) input))
    (nextLaw : ∀ value,
      Probability.Inference.ProperlyWeighted (continuationMeaning.kernel (value, input))
        ((nextMeaning.kernel) (value, input))) :
    Probability.Inference.ProperlyWeighted ((sourceMeaning.bind continuationMeaning).kernel input)
      (((weightedBindFirstOrder environment currentType resultType firstMeaning nextMeaning).kernel)
        input) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind sourceMeaning continuationMeaning
      input]
  exact weightedBind_properlyWeighted_at environment currentType resultType firstMeaning
    nextMeaning input _ _ firstLaw nextLaw

def mapWeightedValue (mapping : (context, current) ⊢ result) :
    (context, current × ℝ≥0) ⊢ result × ℝ≥0 :=
  ch% draw ⊢ (mapping.subst valueSubstitution, draw.2)

def weightedMap (first : context ⊢ Prob (current × ℝ≥0)) (mapping : (context, current) ⊢ result) :
    context ⊢ Prob (result × ℝ≥0) :=
  ch% do
    let draw ← first
    pure (mapWeightedValue mapping)

def mapWeightedValueEvidence (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType) :
    ValueEvidence (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product resultType (.real .nonneg)) (mapWeightedValue mapping.value) :=
  ⟨_,
    ValueMeasurable.pair
      (ValueMeasurable.subst mapping.evidence.measurable valueSubstitution
        (valueSubstitution_measurable environment currentType).pure
        (valueSubstitution_measurable environment currentType).measurable)
      (ValueMeasurable.snd (leftType := currentType) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head))⟩

@[trust_claim] theorem weightedMap_runnable (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)} (firstRuns : Runnable first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType) :
    Runnable (weightedMap first mapping.value) :=
  Runnable.bind _ _ firstRuns
    (Runnable.ret _ (mapWeightedValueEvidence environment currentType resultType mapping).pure)

theorem mappingAt_measurable (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (input : Env base context) :
    MeasurableMap currentType.space resultType.space (fun value => mapping.eval (value, input)) :=
  MeasurableMap.comp mapping.evidence.measurable
    (Space.pair_measurable (MeasurableMap.identity currentType.space)
      (MeasurableMap.constant currentType.space environment.space input))

@[trust_claim] theorem mapWeightedValue_safe {mapping : (context, current) ⊢ result}
    (mappingSafe : Meaning.Safe mapping Set.univ) :
    Meaning.Safe (mapWeightedValue mapping) Set.univ :=
  Meaning.Safe.pair
    (Meaning.Safe.subst mapping valueSubstitution valueSubstitution_safe mappingSafe)
    (Meaning.Safe.projectSecond (Meaning.Safe.var _))

@[trust_claim] theorem weightedMapFirstOrder (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (mappingSafe : Meaning.Safe mapping.value Set.univ) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product resultType (.real .nonneg)) (weightedMap first mapping.value) :=
  firstMeaning.bind ⟨Meaning.Safe.ret (mapWeightedValue_safe mappingSafe)⟩

@[trust_claim] theorem weightedMap_delivers (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result)
    {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (mappingSafe : Meaning.Safe mapping.value Set.univ) (input : Env base context) :
    ((weightedMapFirstOrder environment currentType resultType firstMeaning mapping
          mappingSafe).kernel)
        input =
      ((firstMeaning.kernel) input).map (fun draw => (mapping.eval (draw.1, input), draw.2))
        (value_map_measurable
          (mappingAt_measurable environment currentType resultType mapping input)) := by
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret
      (.product currentType (.real .nonneg))
      (mapWeightedValueEvidence environment currentType resultType mapping).pure
      (weightedMapFirstOrder environment currentType resultType firstMeaning mapping mappingSafe)
      (⟨Meaning.Safe.ret (mapWeightedValue_safe mappingSafe)⟩ :
        Meaning.Safe.FirstOrder.FirstOrderInterpretation
          (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
          (.product resultType (.real .nonneg)) (.ret (mapWeightedValue mapping.value)))
      input
      (MeasurableMap.comp
        (mapWeightedValueEvidence environment currentType resultType mapping).measurable
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)))).trans
    ?_
  apply map_congr_fun _ _ _ _ rfl
  intro draw
  simp only [mapWeightedValue, phrase_eval, Var.get]
  change ((mapping.value.subst valueSubstitution).eval base _ (draw, input), draw.2) = _
  rw [eval_subst_pure mapping.evidence.pure valueSubstitution
      (valueSubstitution_measurable environment currentType).pure,
    valueSubstitution_eval]
  rfl

@[trust_claim] theorem weightedMap_properlyWeighted_at
    (environment : FirstOrderContext context) (currentType : FirstOrder current)
    (resultType : FirstOrder result) {first : context ⊢ Prob (current × ℝ≥0)}
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (mappingSafe : Meaning.Safe mapping.value Set.univ)
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (input : Env base context) (target : Measure currentType.space)
    (law : Probability.Inference.ProperlyWeighted target ((firstMeaning.kernel) input)) :
    Probability.Inference.ProperlyWeighted
      (target.map (fun value => mapping.eval (value, input))
        (mappingAt_measurable environment currentType resultType mapping input))
      (((weightedMapFirstOrder environment currentType resultType firstMeaning mapping
          mappingSafe).kernel)
        input) := by
  rw [weightedMap_delivers environment currentType resultType firstMeaning mapping mappingSafe
      input]
  exact weighted_map (mappingAt_measurable environment currentType resultType mapping input) law

@[trust_claim] theorem weightedMap_properlyWeighted (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (resultType : FirstOrder result) {grade : Grade}
    {source : Code context grade current} {first : context ⊢ Prob (current × ℝ≥0)}
    (sourceMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType
      source)
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (mappingSafe : Meaning.Safe mapping.value Set.univ) (input : Env base context)
    (law : Probability.Inference.ProperlyWeighted (sourceMeaning.kernel input)
      ((firstMeaning.kernel) input)) :
    Probability.Inference.ProperlyWeighted
      ((sourceMeaning.bind (⟨Meaning.Safe.ret mappingSafe⟩ :
          Meaning.Safe.FirstOrder.FirstOrderInterpretation
            (FirstOrderContext.cons currentType environment) resultType
            (.ret mapping.value))).kernel
        input)
      (((weightedMapFirstOrder environment currentType resultType firstMeaning mapping
          mappingSafe).kernel)
        input) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret currentType
      mapping.evidence.pure _ ⟨Meaning.Safe.ret mappingSafe⟩ input
      (mappingAt_measurable environment currentType resultType mapping input)]
  exact weightedMap_properlyWeighted_at environment currentType resultType mapping
    mappingSafe firstMeaning input _ law

end RePPL.Inference.Weighted.Compose
