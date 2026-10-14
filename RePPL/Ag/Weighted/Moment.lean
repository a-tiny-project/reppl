import RePPL.Ag.Weighted.Compose
import RePPL.Ag.Weighted.Finite
import RePPL.Ag.Templates.ExactBlock
import RePPL.Ag.Templates.Importance
import RePPL.Ag.Templates.Prefixes
import Problib.Inference.SecondMoment
import Trust.Claim

/-! The second-moment measure of one delivered weighted sampler, as a request.

A weighted sampler delivers draws `(x, w)`. Its second-moment measure `σ`
integrates a reading `g` as `E[w² g(x)]`, so the variance of the weighted
reading `w f(x)` is `σ(f²)` minus the square of its mean. Two samplers
properly weighted for one target can have different `σ`. The request
therefore names the delivered weighted program itself as its source: an
answer about one sampler says nothing about another sampler for the same
model.

`secondMomentRequest` asks for Problib's `secondMomentKernel` of the source's
kernel. Its canonical exhibit, `momentCode`, runs the sampler once, scores the
squared weight, and returns the value. It is a measure program and not a
sampler of `σ` normalized. Any ordinary integral request on it computes `σ(g)`.

The certificates below compute `σ` for the programs the weighted templates
deliver: unit-weight and exact samplers, deterministic importance, the
importance template's body under a deterministic density, an exact block, a
pure map, a weighted bind, and a weighted bind followed by a deterministic
factor. Each is stated about an answer at that delivered program, so it reads
the program the user runs.
-/

set_option autoImplicit false

namespace RePPL.Ag.Weighted

open Ch Ch.Semantics Continuous Problib.Measure Problib.Real Problib.Inference
open Problib.Probability (NNRat)

/-! ### The request -/

/-- The second-moment measure of a weighted kernel, delivered through any
interface on kernels of values. The relation reads only the weighted kernel,
so finiteness of `σ` is a separate claim. -/
@[implicit_reducible, trust_claim] def secondMomentRequest {α β : Type} {input : Space α}
    {output : Space β} (delivery : Interface (Kernel input output)) :
    Request (Kernel input (Space.product output weightSpace)) :=
  request delivery fun weighted moment => secondMomentKernel weighted = moment

variable {α : Type} {source : Space α} {context : Ctx} {ty current : Ty}
  {environment : FirstOrderContext context} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}

/-- A second-moment answer about one delivered weighted Church program. The
subject is the weighted program, at probability grade. The delivery is a
measure program in the same context returning the value. -/
abbrev ChurchSecondMomentAnswer (source : Space α) (environment : FirstOrderContext context)
    (resultType : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (sampler : context ⊢ Prob (ty × ℝ≥0)) :=
  Answer (churchLawSubject context .prob (.product ty .nnreal))
    ((secondMomentRequest (churchFamily source environment resultType .sfin encode measurable)).pullback
      (familyView source environment (.product resultType .nnreal) encode measurable))
    sampler

/-- The second-moment kernel a second-moment answer names. -/
noncomputable abbrev momentLaw {resultType : FirstOrder ty} {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable sampler) :
    Kernel source resultType.space :=
  moment.witness

/-- Every second-moment answer at a sampler has, at each parameter, the
second-moment measure of that sampler's law. The interpretation is any one. -/
@[trust_claim] theorem moment_witness_apply {resultType : FirstOrder ty}
    {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable sampler)
    (samplerMeaning : Interpretation environment (.product resultType .nnreal) sampler)
    (parameter : α) :
    momentLaw moment parameter = secondMoment (⟦samplerMeaning⟧ (encode parameter)) := by
  have satisfies : secondMomentKernel
      (familyView source environment (.product resultType .nnreal) encode measurable moment.target) =
        moment.witness := moment.satisfaction
  have target := law_target_apply moment samplerMeaning parameter
  rw [momentLaw, ← satisfies, secondMomentKernel_apply, target]

/-! ### The squared-score program -/

/-- The squared weight of the draw at the head of the context. -/
def squaredWeight : (context, ty × ℝ≥0) ⊢ ℝ≥0 :=
  .nnrealMul (.snd (.var .head)) (.snd (.var .head))

/-- Run the sampler once, score its squared weight, and return its value. -/
def momentCode (sampler : context ⊢ Prob (ty × ℝ≥0)) : context ⊢ Measure ty :=
  .bind sampler (.bind (.score squaredWeight) (.ret (.fst (.var (.tail .head)))))

private theorem squaredWeight_pure (resultType : FirstOrder ty) :
    Pure (squaredWeight (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp [squaredWeight, Phrase.admitted, Ty.total, resultType.total]

private theorem squaredWeight_measurable (environment : FirstOrderContext context)
    (resultType : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons (.product resultType .nnreal) environment) .nnreal
      squaredWeight (squaredWeight_pure resultType) :=
  ValueMeasurable.nnrealMul
    (ValueMeasurable.snd (leftType := resultType) (rightType := .nnreal)
      (ValueMeasurable.var _ .head))
    (ValueMeasurable.snd (leftType := resultType) (rightType := .nnreal)
      (ValueMeasurable.var _ .head))

private theorem momentReturn_measurable (environment : FirstOrderContext context)
    (resultType : FirstOrder ty) :
    ValueMeasurable
      (FirstOrderContext.cons .unit (FirstOrderContext.cons (.product resultType .nnreal) environment))
      resultType (.fst (.var (.tail .head))) (by
        change Phrase.admitted _ = true
        simp [Phrase.admitted, Ty.total, resultType.total]) :=
  ValueMeasurable.fst (leftType := resultType) (rightType := .nnreal)
    (ValueMeasurable.var _ (.tail .head))

/-- The squared-score program's interpretation, built from the sampler's. -/
noncomputable def momentInterpretation {resultType : FirstOrder ty}
    {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (samplerMeaning : Interpretation environment (.product resultType .nnreal) sampler) :
    Interpretation environment resultType (momentCode sampler) :=
  samplerMeaning.bind ((Interpretation.score squaredWeight
    (squaredWeight_measurable environment resultType)).bind
      (Interpretation.ret _ (momentReturn_measurable environment resultType)))

/-- The squared-score program denotes the sampler's second-moment measure. -/
@[trust_claim] theorem momentCode_denotes {resultType : FirstOrder ty}
    {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (samplerMeaning : Interpretation environment (.product resultType .nnreal) sampler)
    (input : Env base context) :
    ⟦momentInterpretation samplerMeaning⟧ input = secondMoment (⟦samplerMeaning⟧ input) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionMeasurable => ?_
  rw [lintegral_secondMoment _ functionMeasurable]
  change lintegral ((samplerMeaning.meaning.bind _).kernel input) function = _
  rw [Meaning.bind_apply, Measure.lintegral_bind _ _ functionMeasurable]
  apply lintegral_congr
  intro draw
  change lintegral (((Interpretation.score squaredWeight
    (squaredWeight_measurable environment resultType)).bind
      (Interpretation.ret _ (momentReturn_measurable environment resultType))).meaning.kernel
        (draw, input)) function = _
  rw [Interpretation.score_ret_apply, lintegral_smul_measure,
    lintegral_dirac _ _ functionMeasurable]
  exact congrArg (fun weight => ENNReal.mul weight (function draw.1))
    (ENNReal.finite_mul_finite draw.2 draw.2).symm

/-- The canonical answer: the squared-score program of an interpreted sampler. -/
@[trust_claim] def momentAnswer {resultType : FirstOrder ty} (sampler : context ⊢ Prob (ty × ℝ≥0))
    (interpreted : Nonempty (Interpretation environment (.product resultType .nnreal) sampler)) :
    ChurchSecondMomentAnswer source environment resultType encode measurable sampler where
  exhibit := momentCode sampler
  ledger := .nil
  holds := by
    obtain ⟨samplerMeaning⟩ := interpreted
    apply law_holds_of samplerMeaning
    refine ⟨⟦momentInterpretation (resultType := resultType) samplerMeaning⟧.precomp encode measurable,
      ?_, ⟨momentInterpretation (resultType := resultType) samplerMeaning, rfl⟩⟩
    apply Kernel.ext
    intro parameter
    rw [secondMomentKernel_apply, Kernel.precomp_apply, Kernel.precomp_apply,
      momentCode_denotes (resultType := resultType) samplerMeaning (encode parameter)]

/-- The second-moment answer beside a weighted sampler answer, about the
program that answer delivers. -/
@[trust_claim] def momentOf {grade : Grade} {resultType : FirstOrder ty}
    {target : Code context grade ty}
    (sampler : Answer (churchLawSubject context grade ty)
      ((weightedSamplerRequest
        (churchFamily source environment (.product resultType .nnreal) .prob encode
          measurable)).pullback (familyView source environment resultType encode measurable))
      target) :
    ChurchSecondMomentAnswer source environment resultType encode measurable sampler.exhibit :=
  momentAnswer sampler.exhibit (by
    obtain ⟨samplerMeaning, -⟩ := sampler.realization
    exact ⟨samplerMeaning⟩)

/-- The answer beside a sampler has the second-moment measure of the
sampler's own weighted law. -/
@[trust_claim] theorem momentOf_witness {grade : Grade} {resultType : FirstOrder ty}
    {target : Code context grade ty}
    (sampler : Answer (churchLawSubject context grade ty)
      ((weightedSamplerRequest
        (churchFamily source environment (.product resultType .nnreal) .prob encode
          measurable)).pullback (familyView source environment resultType encode measurable))
      target) :
    momentLaw (momentOf sampler) =
      secondMomentKernel (sampler.witness : Kernel source (Space.product resultType.space weightSpace)) := by
  obtain ⟨samplerMeaning, law⟩ := sampler.realization
  apply Kernel.ext
  intro parameter
  rw [moment_witness_apply (momentOf sampler) samplerMeaning, secondMomentKernel_apply, ← law,
    Kernel.precomp_apply]

/-- A weighted answer's delivered program is properly weighted for its target
under every interpretation of that program. -/
@[trust_claim] theorem answer_properlyWeighted_at {grade : Grade} {resultType : FirstOrder ty}
    {target : Code context grade ty}
    (sampler : Answer (churchLawSubject context grade ty)
      ((weightedSamplerRequest
        (churchFamily source environment (.product resultType .nnreal) .prob encode
          measurable)).pullback (familyView source environment resultType encode measurable))
      target)
    (samplerMeaning : Interpretation environment (.product resultType .nnreal) sampler.exhibit)
    (parameter : α) :
    ProperlyWeighted
      (familyView source environment resultType encode measurable sampler.target parameter)
      (⟦samplerMeaning⟧ (encode parameter)) := by
  have satisfies := (Request.pullback_sat _ _ _ _).mp sampler.satisfaction parameter
  rwa [churchFamily_realizes_apply (measurable := measurable) sampler.realization samplerMeaning
    parameter] at satisfies

/-! ### Constant weights -/

private theorem constantPair_measurable {β : Type} (space : Space β) (weight : NNReal) :
    MeasurableMap space (Space.product space weightSpace) (fun value => (value, weight)) :=
  Space.pair_measurable (MeasurableMap.identity space)
    (MeasurableMap.constant space weightSpace weight)

/-- Draws properly weighted for a target and all carrying one weight have
moment measure that weight times the target. At weight zero both sides vanish,
whatever the draw's law. -/
@[trust_claim] theorem secondMoment_of_constantWeight {β : Type} {space : Space β}
    {target sampler : Measure space} (weight : NNReal)
    (properlyWeighted : ProperlyWeighted target
      (sampler.map (fun value => (value, weight)) (constantPair_measurable space weight))) :
    secondMoment (sampler.map (fun value => (value, weight)) (constantPair_measurable space weight)) =
      Measure.smul (ENNReal.finite weight) target := by
  rw [← properlyWeighted.change]
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionMeasurable => ?_
  rw [lintegral_secondMoment _ functionMeasurable, lintegral_smul_measure,
    lintegral_barycenter _ functionMeasurable,
    lintegral_map _ _ _ ((drawWeight_measurable space).mul (drawWeight_measurable space)
      |>.mul (functionMeasurable.comp (draw_value_measurable space))),
    lintegral_map _ _ _ ((drawWeight_measurable space).mul
      (functionMeasurable.comp (draw_value_measurable space)))]
  change lintegral sampler (fun value => ENNReal.mul
      (ENNReal.mul (ENNReal.finite weight) (ENNReal.finite weight)) (function value)) =
    ENNReal.mul (ENNReal.finite weight)
      (lintegral sampler (fun value => ENNReal.mul (ENNReal.finite weight) (function value)))
  rw [← lintegral_smul sampler _
      ((ENNRealMeasurable.constant space (ENNReal.finite weight)).mul functionMeasurable)]
  apply lintegral_congr
  intro value
  exact ENNReal.mul_assoc _ _ _

/-! ### Certificates for delivered programs -/

/-- The unit-weight program has the law it draws from as its moment measure.
It is the exhibit of `liftWeighted` and `unitWeighted`. -/
@[trust_claim] theorem unitWeight_moment {resultType : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : Interpretation environment resultType proposal)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (weightedProgram proposal (.nnrat 1)))
    (parameter : α) :
    momentLaw moment parameter = ⟦proposalMeaning⟧ (encode parameter) := by
  let unit : ChurchValue (FirstOrderContext.cons resultType environment) .nnreal :=
    ⟨.nnrat 1, ⟨rfl, ValueMeasurable.nnrat _ 1⟩⟩
  rw [moment_witness_apply moment (weightedInterpretation proposalMeaning unit), weighted_apply,
    secondMoment_importance _ (density_value_measurable environment resultType unit (encode parameter))]
  have literal : base.nnrealLiteral 1 = NNReal.one := NNReal.ofRat_one
  have one : ENNReal.finite (NNReal.mul (base.nnrealLiteral 1) (base.nnrealLiteral 1)) =
      ENNReal.one := by
    rw [literal, NNReal.mul_one]
    all_goals rfl
  change Measure.withDensity _ (fun _ => ENNReal.finite
    (NNReal.mul (base.nnrealLiteral 1) (base.nnrealLiteral 1))) = _
  rw [one, Measure.withDensity_one]

/-- Deterministic importance: a draw paired with density code read at it has
the proposal reweighted by the squared density as its moment measure. -/
@[trust_claim] theorem importance_moment {resultType : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : Interpretation environment resultType proposal)
    (density : ChurchValue (FirstOrderContext.cons resultType environment) .nnreal)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (weightedProgram proposal density.value))
    (parameter : α) :
    momentLaw moment parameter = (⟦proposalMeaning⟧ (encode parameter)).withDensity
      (fun point => ENNReal.finite (NNReal.mul (density.eval (point, encode parameter))
        (density.eval (point, encode parameter)))) := by
  rw [moment_witness_apply moment (weightedInterpretation proposalMeaning density), weighted_apply]
  exact secondMoment_importance _
    (density_value_measurable environment resultType density (encode parameter))

/-- Where the density is the target's density against the proposal, the
moment measure is the target reweighted once more by the density. -/
@[trust_claim] theorem importance_moment_target {resultType : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : Interpretation environment resultType proposal)
    (density : ChurchValue (FirstOrderContext.cons resultType environment) .nnreal)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (weightedProgram proposal density.value))
    {target : Kernel source resultType.space} (parameter : α)
    (exact : target parameter = (⟦proposalMeaning⟧ (encode parameter)).withDensity
      (fun point => ENNReal.finite (density.eval (point, encode parameter)))) :
    momentLaw moment parameter = (target parameter).withDensity
      (fun point => ENNReal.finite (density.eval (point, encode parameter))) := by
  rw [moment_witness_apply moment (weightedInterpretation proposalMeaning density), weighted_apply]
  exact secondMoment_importance_target
    (density_value_measurable environment resultType density (encode parameter)) exact

/-- The importance template's body, where its density code is deterministic
at the parameter, has the deterministic-importance moment measure. A random
unbiased density estimate has a larger one in general. -/
@[trust_claim] theorem importanceStep_moment {resultType : FirstOrder ty}
    {sampler : context ⊢ Prob ty} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : Interpretation environment resultType sampler)
    (densityMeaning : Interpretation (FirstOrderContext.cons resultType environment) .nnreal density)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (Code.importanceStep sampler density))
    (parameter : α) {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point, ⟦densityMeaning⟧ (point, encode parameter) =
      Measure.dirac weightSpace (weight point))
    (weightMeasurable : MeasurableMap resultType.space weightSpace weight) :
    momentLaw moment parameter = (⟦samplerMeaning⟧ (encode parameter)).withDensity
      (fun point => ENNReal.finite (NNReal.mul (weight point) (weight point))) := by
  rw [moment_witness_apply moment
      (Interpretation.importanceStep environment resultType samplerMeaning densityMeaning),
    Interpretation.importanceStep_law samplerMeaning densityMeaning densityLaw weightMeasurable]
  exact secondMoment_importance _ weightMeasurable

/-- A closed program's exact sampler has its mass times the program's measure
as its moment measure, including at mass zero. -/
@[trust_claim] theorem exactSampler_moment {grade : Grade} {resultType : FirstOrder ty}
    {program : Code [] grade ty} (sampler : ExactSampler program)
    (decoder : Interpretation FirstOrderContext.nil resultType sampler.code)
    (moment : ChurchSecondMomentAnswer (Space.discrete Unit) FirstOrderContext.nil resultType
      closedInput closedInput_measurable sampler.weightedCode) :
    momentLaw moment () = Measure.smul (ENNReal.finite sampler.table.total.denote)
      (Finite.embedTable resultType sampler.table) := by
  rw [moment_witness_apply moment (sampler.interpretation resultType decoder)]
  have properlyWeighted := sampler.properlyWeighted resultType decoder
    (target := Finite.embedTable resultType sampler.table) rfl
  change ProperlyWeighted _ (⟦sampler.interpretation resultType decoder⟧ ()) at properlyWeighted
  change secondMoment (⟦sampler.interpretation resultType decoder⟧ ()) = _
  have law : ⟦sampler.interpretation resultType decoder⟧ () =
      (⟦decoder⟧ ()).map (fun value => (value, sampler.table.total.denote))
        (constantPair_measurable resultType.space _) := by
    rw [ExactSampler.interpretation, Interpretation.bind_ret_apply]
    exact Measure.map_congr_function _ _ _ (funext fun value => Prod.ext rfl (sampler.massEval value))
  rw [law] at properlyWeighted ⊢
  exact secondMoment_of_constantWeight _ properlyWeighted

/-- A pure map of a weighted program pushes its moment measure forward. -/
@[trust_claim] theorem weightedMap_moment {currentType : FirstOrder current}
    {resultType : FirstOrder ty} {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (weightedMap first mapping.value))
    (parameter : α) :
    momentLaw moment parameter = (secondMoment (⟦firstMeaning⟧ (encode parameter))).map
      (fun value => mapping.eval (value, encode parameter))
      (MeasurableMap.comp mapping.evidence.measurable
        (section_pair_measurable (environment := environment) currentType.space
          (encode parameter))) := by
  rw [moment_witness_apply moment
      (weightedMapInterpretation environment currentType resultType firstMeaning mapping),
    weightedMap_apply]
  exact secondMoment_weighted_map (map := fun value => mapping.eval (value, encode parameter)) _
    (MeasurableMap.comp mapping.evidence.measurable
      (section_pair_measurable (environment := environment) currentType.space (encode parameter)))

/-- A weighted bind has the bind of its children's moment measures. The
continuation reads the first value and the context, never the first weight. -/
@[trust_claim] theorem weightedBind_moment {currentType : FirstOrder current}
    {resultType : FirstOrder ty} {first : context ⊢ Prob (current × ℝ≥0)}
    {next : (context, current) ⊢ Prob (ty × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (nextMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (.product resultType .nnreal) next)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (weightedBind first next))
    (parameter : α) :
    momentLaw moment parameter = (secondMoment (⟦firstMeaning⟧ (encode parameter))).bind
      (secondMomentKernel (sectionAt ⟦nextMeaning⟧ (encode parameter))) := by
  rw [moment_witness_apply moment
      (weightedBindInterpretation environment currentType resultType firstMeaning nextMeaning),
    weightedBind_apply]
  exact secondMoment_weighted_bind (firstMeaning.probability _)
    (fun value => by
      rw [sectionAt_apply]
      exact nextMeaning.probability _)
    _

/-- The continuation that keeps the value and multiplies the weight by a
deterministic factor: the importance program at the Dirac proposal. -/
abbrev factorStep (factor : (context, current, current) ⊢ ℝ≥0) :
    (context, current) ⊢ Prob (current × ℝ≥0) :=
  weightedProgram (.ret (.var .head)) factor

/-- The factor continuation's interpretation. -/
noncomputable def factorStepInterpretation {currentType : FirstOrder current}
    (factor : ChurchValue
      (FirstOrderContext.cons currentType (FirstOrderContext.cons currentType environment)) .nnreal) :
    Interpretation (FirstOrderContext.cons currentType environment) (.product currentType .nnreal)
      (factorStep factor.value) :=
  weightedInterpretation (Interpretation.ret (.var .head) (ValueMeasurable.var _ .head)) factor

private theorem diagonal_measurable {currentType : FirstOrder current}
    (factor : ChurchValue
      (FirstOrderContext.cons currentType (FirstOrderContext.cons currentType environment)) .nnreal)
    (input : Env base context) :
    MeasurableMap currentType.space weightSpace
      (fun value => factor.eval (value, value, input)) :=
  MeasurableMap.comp factor.evidence.measurable
    (Space.pair_measurable (MeasurableMap.identity currentType.space)
      (section_pair_measurable currentType.space input))

/-- A weighted bind into a deterministic weight factor reweights the moment
measure by the factor's square: a factor `r(x)` on the weight is `r(x)²` on
`σ`, not `r(x)`. -/
@[trust_claim] theorem weightFactor_moment {currentType : FirstOrder current}
    {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (factor : ChurchValue
      (FirstOrderContext.cons currentType (FirstOrderContext.cons currentType environment)) .nnreal)
    (moment : ChurchSecondMomentAnswer source environment currentType encode measurable
      (weightedBind first (factorStep factor.value)))
    (parameter : α) :
    momentLaw moment parameter = (secondMoment (⟦firstMeaning⟧ (encode parameter))).withDensity
      (fun value => ENNReal.finite (NNReal.mul (factor.eval (value, value, encode parameter))
        (factor.eval (value, value, encode parameter)))) := by
  rw [weightedBind_moment (currentType := currentType) (resultType := currentType) firstMeaning
    (factorStepInterpretation (environment := environment) (currentType := currentType) factor)
    moment parameter]
  have diagonal : MeasurableMap currentType.space weightSpace
      (fun value => factor.eval (value, value, encode parameter)) :=
    diagonal_measurable (environment := environment) factor (encode parameter)
  have squareMeasurable : ENNRealMeasurable currentType.space (fun value => ENNReal.finite
      (NNReal.mul (factor.eval (value, value, encode parameter))
        (factor.eval (value, value, encode parameter)))) :=
    finite_weight_measurable (weight_mul_measurable diagonal diagonal)
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionMeasurable => ?_
  rw [Measure.lintegral_bind _ _ functionMeasurable,
    lintegral_withDensity _ squareMeasurable functionMeasurable]
  apply lintegral_congr
  intro value
  have integrandMeasurable := ((drawWeight_measurable currentType.space).mul
    (drawWeight_measurable currentType.space)).mul
      (functionMeasurable.comp (draw_value_measurable currentType.space))
  rw [secondMomentKernel_apply, sectionAt_apply, factorStepInterpretation, weighted_apply,
    lintegral_secondMoment _ functionMeasurable]
  refine (lintegral_map _ _ _ integrandMeasurable).trans ?_
  change lintegral (Kernel.deterministic _
    (ValueMeasurable.var (FirstOrderContext.cons currentType environment) .head)
    (value, encode parameter)) _ = _
  rw [Kernel.deterministic_apply]
  refine (lintegral_dirac _ _ (integrandMeasurable.comp
    (weighted_pair_measurable (FirstOrderContext.cons currentType environment) currentType factor
      (value, encode parameter)))).trans ?_
  exact congrArg (fun weight => ENNReal.mul weight (function value))
    (ENNReal.finite_mul_finite (factor.eval (value, value, encode parameter))
      (factor.eval (value, value, encode parameter)))

/-- A constant factor `c` on every weight scales the moment measure by `c²`. -/
@[trust_claim] theorem constantFactor_moment {currentType : FirstOrder current}
    {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Interpretation environment (.product currentType .nnreal) first)
    (factor : NNRat)
    (moment : ChurchSecondMomentAnswer source environment currentType encode measurable
      (weightedBind first (factorStep (.nnrat factor))))
    (parameter : α) :
    momentLaw moment parameter =
      Measure.smul (ENNReal.finite (NNReal.mul (base.nnrealLiteral factor) (base.nnrealLiteral factor)))
        (secondMoment (⟦firstMeaning⟧ (encode parameter))) := by
  rw [weightFactor_moment firstMeaning ⟨.nnrat factor, ⟨rfl, ValueMeasurable.nnrat _ factor⟩⟩
    moment parameter]
  change Measure.withDensity _ (fun _ => ENNReal.finite
    (NNReal.mul (base.nnrealLiteral factor) (base.nnrealLiteral factor))) = _
  exact Measure.withDensity_const _ _

end RePPL.Ag.Weighted

namespace RePPL.Ag.Templates

open Ch Ch.Semantics Continuous Problib.Measure Problib.Real Problib.Inference
open RePPL.Ag.Weighted

variable {α : Type} {parameters : Space α} {context : Ctx}
    {environment : FirstOrderContext context} {encoding : Encoding parameters environment}

/-- The exact-block template's delivered program has the block's mass times
the block's measure as its moment measure. At a context where the mass is
zero both sides vanish, whichever fallback the sampler draws. -/
@[trust_claim] theorem exactBlock_moment {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    (block : Code context grade ty)
    (interpreted : Nonempty (Interpretation environment result block))
    (mass : Encoded.ChurchIntegralAnswer parameters environment result grade block
      (fun _ => ENNReal.one) encoding)
    (sampler : Answer (churchLawSubject (.nnreal :: context) grade ty)
      ((normalizedRequest (Encoded.churchFamily (Space.product parameters FirstOrder.nnreal.space)
        (FirstOrderContext.cons .nnreal environment) result .prob
          (Encoding.extend .nnreal (inner := encoding)))).pullback
        (familyView (Space.product parameters FirstOrder.nnreal.space)
          (FirstOrderContext.cons .nnreal environment) result
          (Encoding.extend .nnreal (inner := encoding)).encode
          (Encoding.extend .nnreal (inner := encoding)).measurable))
      (block.weaken .nnreal))
    (moment : ChurchSecondMomentAnswer parameters environment result encoding.encode
      encoding.measurable (exactBlock block interpreted mass sampler).exhibit)
    (parameter : α) :
    momentLaw moment parameter =
      Measure.smul (ENNReal.finite (mass.exhibit.eval (encoding.encode parameter)))
        (familyView parameters environment result encoding.encode encoding.measurable
          (exactBlock block interpreted mass sampler).target parameter) := by
  obtain ⟨samplerMeaning, -⟩ := sampler.realization
  let delivered := blockInterpretation mass.exhibit samplerMeaning
  have properlyWeighted :=
    answer_properlyWeighted_at (exactBlock block interpreted mass sampler) delivered parameter
  rw [moment_witness_apply moment delivered parameter]
  rw [blockInterpretation_apply] at properlyWeighted ⊢
  exact secondMoment_of_constantWeight _ properlyWeighted

end RePPL.Ag.Templates
