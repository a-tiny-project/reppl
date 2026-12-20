module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Weighted.Compose
public import RePPL.Inference.Weighted.Request
public import RePPL.Inference.Exact.Measurable
public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.Weighted.Estimators.Importance
public import RePPL.Inference.Weighted.Unit
public import Probability.Inference.SecondMoment
public import RePPL.Ch.Meaning.FirstOrder.Weight
public import Probability.QuasiBorel.SFinite.Weight
meta import Trust.Claim

@[expose] public section

/-! The second-moment measure of one delivered weighted sampler, as a request.

A weighted sampler delivers draws `(x, w)`. Its second-moment measure `σ`
integrates a reading `g` as `E[w² g(x)]`, so the variance of the weighted
reading `w f(x)` is `σ(f²)` minus the square of its mean. Two samplers
properly weighted for one target can have different `σ`. The request
therefore names the delivered weighted program itself as its source: an
answer about one sampler says nothing about another sampler for the same
model.

`secondMomentRequest` asks for Probability's `secondMomentKernel` of the source's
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

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Moment

open Ch Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space Exact.Church Exact.Plan Exact.Requests Exact.Weighting Exact.Tools Exact.Encoded Probability.Measure Probability.Real Probability.Inference
open Probability.Discrete (NNRat)

/-! ### The request -/

/-- The second-moment measure of a weighted kernel, delivered through any
interface on kernels of values. The relation reads only the weighted kernel,
so finiteness of `σ` is a separate claim. -/
@[implicit_reducible, trust_claim] def secondMomentRequest {α β : Type} {input : Space α}
    {output : Space β} (delivery : Core.Request.Interface (Kernel input output)) :
    Core.Request (Kernel input (Space.product output nonnegativeBorel)) :=
  Core.Request.request delivery fun weighted moment => secondMomentKernel weighted = moment

request_facts {
  key := ``secondMomentRequest
  category := some .exact }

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
  Core.Law.LawAnswer
    ((secondMomentRequest
        (Exact.Church.churchFamily source environment resultType .sfin encode measurable)).pullback
      (familyView source environment (.product resultType (.real .nonneg)) encode measurable))
    sampler

/-- The second-moment kernel a second-moment answer names. -/
noncomputable abbrev momentLaw {resultType : FirstOrder ty} {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable sampler) :
    Kernel source resultType.space :=
  moment.witness

/-- The second-moment answer's law at a parameter is the second-moment measure
of the sampler's kernel there, at every safe reading of the sampler. -/
@[trust_claim] theorem moment_witness_reading_apply {resultType : FirstOrder ty}
    {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable sampler)
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product resultType (.real .nonneg)) sampler)
    (parameter : α) :
    momentLaw moment parameter = secondMoment ((samplerMeaning.kernel) (encode parameter)) := by
  have satisfies : secondMomentKernel ((familyView source environment
        (.product resultType (.real .nonneg)) encode measurable moment.target)) = moment.witness :=
    moment.satisfaction
  rw [momentLaw, ← satisfies, secondMomentKernel_apply, law_target_reading moment samplerMeaning]
  rfl

/-! ### The squared-score program -/

/-- The squared weight of the draw at the head of the context. -/
def squaredWeight : (context, ty × ℝ≥0) ⊢ ℝ≥0 := ch% draw ⊢ draw.2 * draw.2

/-- Run the sampler once, score its squared weight, and return its value. -/
def momentCode (sampler : context ⊢ Prob (ty × ℝ≥0)) : context ⊢ Measure ty :=
  ch% do
    let draw ← sampler
    score squaredWeight
    pure draw.1

theorem squaredWeight_pure (resultType : FirstOrder ty) :
    Pure (squaredWeight (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp [squaredWeight, Phrase.admitted, Ty.total, resultType.total]

theorem momentReturn_pure (resultType : FirstOrder ty) :
    Pure
      (.fst (.var (.tail .head)) : Val (.unit :: .product ty (.real .nonneg) :: context) ty) := by
  change Phrase.admitted _ = true
  simp [Phrase.admitted, Ty.total, resultType.total]

/-- The squared score and the return after a draw. Both are pure and use none
of the deleted constructs, so they are safe everywhere. -/
@[trust_claim] theorem momentRest {resultType : FirstOrder ty} :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.product resultType (.real .nonneg)) environment) resultType
      (.bind (.score squaredWeight) (.ret (.fst (.var (.tail .head))))) :=
  (Meaning.Safe.FirstOrder.FirstOrderInterpretation.score (squaredWeight_pure resultType)).bind
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
      (momentReturn_pure (context := context) resultType))

/-- The squared-score program is safe everywhere when its sampler is. The
squared weight and the returned value are pure, so it asks no measurability. -/
@[trust_claim] theorem momentCodeFirstOrder {resultType : FirstOrder ty}
    {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product resultType (.real .nonneg)) sampler) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment resultType (momentCode sampler) :=
  samplerMeaning.bind (momentRest (environment := environment) (resultType := resultType))

/-- The squared-score program read from its sampler's reading has the
sampler's second-moment measure. -/
@[trust_claim] theorem momentCode_delivers {resultType : FirstOrder ty}
    {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product resultType (.real .nonneg)) sampler)
    (input : Env base context) :
    (momentCodeFirstOrder samplerMeaning).kernel input =
      secondMoment ((samplerMeaning.kernel) input) := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionMeasurable => ?_
  rw [lintegral_secondMoment _ functionMeasurable]
  have weightMap : MeasurableMap (Space.product resultType.space (realSpace .nonneg))
      (Space.product resultType.space nonnegativeBorel)
      (fun draw : ty.denote base × base.Refined .nonneg => (draw.1, draw.2)) := by
    change MeasurableMap (Space.product resultType.space (realSpace .nonneg))
      (Space.product resultType.space nonnegativeBorel) (fun draw => draw)

    exact MeasurableMap.identity _
  have integrand : ENNRealMeasurable (Space.product resultType.space nonnegativeBorel) (fun draw =>
    ENNReal.mul (ENNReal.mul (drawWeight draw) (drawWeight draw)) (function draw.1)) :=
    ENNRealMeasurable.mul
      (ENNRealMeasurable.mul (drawWeight_measurable _) (drawWeight_measurable _))
      (functionMeasurable.comp (Space.first_measurable _ _))
  refine Eq.trans ?_ (lintegral_map (samplerMeaning.kernel input) _ weightMap integrand).symm
  refine (congrArg (fun law => lintegral law function)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply
        (.product resultType (.real .nonneg)) (momentCodeFirstOrder samplerMeaning)
        (momentRest (environment := environment) (resultType := resultType)) input)).trans
    ?_
  rw [Measure.lintegral_bind _ _ functionMeasurable]
  apply lintegral_congr
  intro draw
  rw [Kernel.precomp_apply]
  refine (congrArg (fun law => lintegral law function)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit
        (momentRest (environment := environment) (resultType := resultType))
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
          (momentReturn_pure (context := context) resultType))
        (draw, input))).trans
    ?_
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_score_apply _
      (squaredWeight_pure resultType),
    Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval (momentReturn_pure resultType),
    lintegral_smul_measure, lintegral_dirac _ _ functionMeasurable]
  simp only [squaredWeight, phrase_eval, Var.get]
  exact congrArg (fun weight => ENNReal.mul weight (function draw.1))
    (ENNReal.finite_mul_finite draw.2 draw.2).symm

/-- The canonical answer: the squared-score program of a sampler safe
everywhere. -/
@[trust_claim] def momentAnswer {resultType : FirstOrder ty} (sampler : context ⊢ Prob (ty × ℝ≥0))
    (safe : Meaning.Safe sampler Set.univ) :
    ChurchSecondMomentAnswer source environment resultType encode measurable sampler where
  exhibit := momentCode sampler
  holds := by
    have samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
        (.product resultType (.real .nonneg)) sampler := ⟨safe⟩
    refine law_view_of samplerMeaning ?_
    refine ⟨(momentCodeFirstOrder (resultType := resultType) samplerMeaning).kernel.precomp encode
        measurable,
      ?_, churchFamily_of (momentCodeFirstOrder (resultType := resultType) samplerMeaning)⟩
    apply Kernel.ext
    intro parameter
    change secondMoment (samplerMeaning.kernel (encode parameter)) =
      (momentCodeFirstOrder (resultType := resultType) samplerMeaning).kernel (encode parameter)
    exact (momentCode_delivers (resultType := resultType) samplerMeaning (encode parameter)).symm

/-- The second-moment answer beside a weighted sampler answer, about the
program that answer delivers. -/
@[trust_claim] def momentOf {grade : Grade} {resultType : FirstOrder ty}
    {target : Code context grade ty}
    (sampler : Core.Law.LawAnswer
      ((Weighted.Request.weightedSamplerRequest
          (churchWeightedFamily source environment resultType encode measurable)).pullback
        (familyView source environment resultType encode measurable))
      target) :
    ChurchSecondMomentAnswer source environment resultType encode measurable sampler.exhibit :=
  momentAnswer sampler.exhibit (by
    obtain ⟨samplerMeaning, -⟩ := sampler.realization
    exact samplerMeaning.safe)

/-- The answer beside a sampler has the second-moment measure of the
sampler's own weighted law. -/
@[trust_claim] theorem momentOf_witness {grade : Grade} {resultType : FirstOrder ty}
    {target : Code context grade ty}
    (sampler : Core.Law.LawAnswer
      ((Weighted.Request.weightedSamplerRequest
          (churchWeightedFamily source environment resultType encode measurable)).pullback
        (familyView source environment resultType encode measurable))
      target) :
    momentLaw (momentOf sampler) =
      secondMomentKernel
        (sampler.witness : Kernel source (Space.product resultType.space nonnegativeBorel)) := by
  obtain ⟨samplerMeaning, law⟩ := sampler.realization
  apply Kernel.ext
  intro parameter
  rw [moment_witness_reading_apply (momentOf sampler) samplerMeaning, secondMomentKernel_apply,
    ← law, Kernel.precomp_apply]

/-- A weighted sampler answer's draws are properly weighted for its target at
every parameter, at any safe reading of its exhibit. -/
@[trust_claim] theorem answer_properlyWeighted_reading_at {grade : Grade}
    {resultType : FirstOrder ty} {target : Code context grade ty}
    (sampler : Core.Law.LawAnswer
      ((Weighted.Request.weightedSamplerRequest
          (churchWeightedFamily source environment resultType encode measurable)).pullback
        (familyView source environment resultType encode measurable))
      target)
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product resultType (.real .nonneg)) sampler.exhibit)
    (parameter : α) :
    ProperlyWeighted
      (familyView source environment resultType encode measurable sampler.target parameter)
      ((samplerMeaning.kernel) (encode parameter)) := by
  have satisfies := (Core.Request.pullback_sat _ _ _ _).mp sampler.satisfaction parameter
  obtain ⟨chosen, law⟩ := sampler.realization
  rw [← law, Kernel.precomp_apply] at satisfies
  exact satisfies

/-! ### Constant weights -/

/-- Draws properly weighted for a target and all carrying one weight have
moment measure that weight times the target. At weight zero both sides vanish,
whatever the draw's law. -/
@[trust_claim] theorem secondMoment_of_constantWeight {β : Type} {space : Space β}
    {target sampler : Measure space} (weight : NNReal)
    (properlyWeighted : ProperlyWeighted target
      (sampler.map (fun value => (value, weight))
        (Exact.Measurable.constantPair_measurable space weight))) :
    secondMoment (sampler.map (fun value => (value, weight))
        (Exact.Measurable.constantPair_measurable space weight)) =
      Measure.smul (ENNReal.finite weight) target := by
  rw [← properlyWeighted.change]
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionMeasurable => ?_
  rw [lintegral_secondMoment _ functionMeasurable, lintegral_smul_measure,
    lintegral_barycenter _ functionMeasurable,
    lintegral_map _ _ _
      ((drawWeight_measurable space).mul (drawWeight_measurable space) |>.mul
        (functionMeasurable.comp (draw_value_measurable space))),
    lintegral_map _ _ _
      ((drawWeight_measurable space).mul (functionMeasurable.comp (draw_value_measurable space)))]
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

/-- The unit-weight program has the law it draws from as its moment measure,
at any safe reading of the law. -/
@[trust_claim] theorem unitWeight_moment {resultType : FirstOrder ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment resultType
      proposal)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (weightedProgram proposal ((.rat .nonneg ⟨1, rfl⟩))))
    (parameter : α) : momentLaw moment parameter = proposalMeaning.kernel (encode parameter) := by
  let unit : ChurchValue (FirstOrderContext.cons resultType environment) (.real .nonneg) :=
    ⟨(.rat .nonneg ⟨1, rfl⟩), ⟨rfl, ValueMeasurable.literal _ (.real .nonneg) ⟨1, by decide⟩⟩⟩
  rw [moment_witness_reading_apply moment
      (weightedProgramFirstOrder proposalMeaning unit (Meaning.Safe.literal (.real .nonneg) _))
      parameter,
    weightedProgram_delivers proposalMeaning unit (Meaning.Safe.literal (.real .nonneg) _),
    secondMoment_importance _
      (density_value_measurable environment resultType unit (encode parameter))]
  have literal : NNReal.ofRat 1 (by decide) = NNReal.one := NNReal.ofRat_one
  have one : ENNReal.finite (NNReal.mul (NNReal.ofRat 1 (by decide)) (NNReal.ofRat 1 (by decide))) =
      ENNReal.one := by
    rw [literal, NNReal.mul_one]
    all_goals rfl
  simp only [unit, ChurchValue.eval, phrase_eval]
  change Measure.withDensity _ (fun _ => ENNReal.finite
    (NNReal.mul (NNReal.ofRat 1 (by decide)) (NNReal.ofRat 1 (by decide)))) = _
  rw [one, Measure.withDensity_one]

/-- Deterministic importance at safe readings: the proposal reweighted by the
squared density. -/
@[trust_claim] theorem importance_moment {resultType : FirstOrder ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment resultType
      proposal)
    (density : ChurchValue (FirstOrderContext.cons resultType environment) (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (weightedProgram proposal density.value))
    (parameter : α) :
    momentLaw moment parameter =
      (proposalMeaning.kernel (encode parameter)).withDensity (fun point =>
        ENNReal.finite (NNReal.mul (density.eval (point, encode parameter))
          (density.eval (point, encode parameter)))) := by
  rw [moment_witness_reading_apply moment
      (weightedProgramFirstOrder proposalMeaning density densitySafe) parameter,
    weightedProgram_delivers proposalMeaning density densitySafe]
  exact secondMoment_importance _
    (density_value_measurable environment resultType density (encode parameter))

/-- Where the density is the target's density against the proposal, the
moment measure is the target reweighted once more by the density, at safe
readings. -/
@[trust_claim] theorem importance_moment_target {resultType : FirstOrder ty}
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment resultType
      proposal)
    (density : ChurchValue (FirstOrderContext.cons resultType environment) (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (weightedProgram proposal density.value))
    {target : Kernel source resultType.space} (parameter : α)
    (exact : target parameter =
      (proposalMeaning.kernel (encode parameter)).withDensity
        (fun point => ENNReal.finite (density.eval (point, encode parameter)))) :
    momentLaw moment parameter =
      (target parameter).withDensity
        (fun point => ENNReal.finite (density.eval (point, encode parameter))) := by
  rw [moment_witness_reading_apply moment
      (weightedProgramFirstOrder proposalMeaning density densitySafe) parameter,
    weightedProgram_delivers proposalMeaning density densitySafe]
  exact secondMoment_importance_target
    (density_value_measurable environment resultType density (encode parameter)) exact

/-- The importance template's body, where its density code is deterministic
at the parameter, has the deterministic-importance moment measure. A random
unbiased density estimate has a larger one in general. -/
@[trust_claim] theorem importanceStep_moment {resultType : FirstOrder ty}
    {sampler : context ⊢ Prob ty} {density : (context, ty) ⊢ Prob ℝ≥0}
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment resultType
      sampler)
    (densityMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons resultType environment) (.real .nonneg) density)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (Code.importanceStep sampler density))
    (parameter : α) {weight : ty.denote base → NNReal}
    (densityLaw : ∀ point,
      (densityMeaning).kernel (point, encode parameter) =
        Measure.dirac (realSpace .nonneg) (weight point))
    (weightMeasurable : MeasurableMap resultType.space nonnegativeBorel weight) :
    momentLaw moment parameter =
      ((samplerMeaning).kernel (encode parameter)).withDensity
        (fun point => ENNReal.finite (NNReal.mul (weight point) (weight point))) := by
  rw [moment_witness_reading_apply moment
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.importanceStep environment resultType
        samplerMeaning densityMeaning),
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.importanceStep_law samplerMeaning
      densityMeaning densityLaw weightMeasurable]
  exact secondMoment_importance _ weightMeasurable

/-- A pure map of a weighted program pushes its moment measure forward, at
safe readings. -/
@[trust_claim] theorem weightedMap_moment {currentType : FirstOrder current}
    {resultType : FirstOrder ty} {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (mapping : ChurchValue (FirstOrderContext.cons currentType environment) resultType)
    (mappingSafe : Meaning.Safe mapping.value Set.univ)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (Weighted.Compose.weightedMap first mapping.value))
    (parameter : α) :
    momentLaw moment parameter =
      (secondMoment ((firstMeaning.kernel) (encode parameter))).map
        (fun value => mapping.eval (value, encode parameter))
        (MeasurableMap.comp mapping.evidence.measurable
          (section_pair_measurable (environment := environment) currentType.space
            (encode parameter))) := by
  rw [moment_witness_reading_apply moment
      (Weighted.Compose.weightedMapFirstOrder environment currentType resultType firstMeaning
        mapping mappingSafe)
      parameter,
    Weighted.Compose.weightedMap_delivers environment currentType resultType firstMeaning mapping
      mappingSafe]
  exact secondMoment_weighted_map (map := fun value => mapping.eval (value, encode parameter)) _
    (MeasurableMap.comp mapping.evidence.measurable
      (section_pair_measurable (environment := environment) currentType.space (encode parameter)))

/-- A weighted bind has the bind of its children's moment measures, at safe
readings. -/
@[trust_claim] theorem weightedBind_moment {currentType : FirstOrder current}
    {resultType : FirstOrder ty} {first : context ⊢ Prob (current × ℝ≥0)}
    {next : (context, current) ⊢ Prob (ty × ℝ≥0)}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (nextMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product resultType (.real .nonneg)) next)
    (moment : ChurchSecondMomentAnswer source environment resultType encode measurable
      (Weighted.Compose.weightedBind first next))
    (parameter : α) :
    momentLaw moment parameter =
      (secondMoment ((firstMeaning.kernel) (encode parameter))).bind
        (secondMomentKernel (sectionAt (nextMeaning.kernel) (encode parameter))) := by
  rw [moment_witness_reading_apply moment
      (Weighted.Compose.weightedBindFirstOrder environment currentType resultType firstMeaning
        nextMeaning)
      parameter,
    Weighted.Compose.weightedBind_delivers environment currentType resultType firstMeaning
      nextMeaning]
  exact secondMoment_weighted_bind (firstMeaning.kernel_isProbability _) (fun value => by
      rw [sectionAt_apply]
      exact nextMeaning.kernel_isProbability _) _

/-- The continuation that keeps the value and multiplies the weight by a
deterministic factor: the importance program at the Dirac proposal. -/
abbrev factorStep (factor : (context, current, current) ⊢ ℝ≥0) :
    (context, current) ⊢ Prob (current × ℝ≥0) :=
  weightedProgram (ch% value ⊢ pure value) factor

/-- The factor continuation is safe everywhere when its factor is. -/
theorem factorStepInterpretation {currentType : FirstOrder current}
    (factor : ChurchValue
      (FirstOrderContext.cons currentType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (factorSafe : Meaning.Safe factor.value Set.univ) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product currentType (.real .nonneg))
      (factorStep factor.value) :=
  weightedProgramFirstOrder (result := currentType)
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (o := currentType)
      (by change current.total = true; exact currentType.total))
    factor factorSafe

private theorem diagonal_measurable {currentType : FirstOrder current}
    (factor : ChurchValue
      (FirstOrderContext.cons currentType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (input : Env base context) :
    MeasurableMap currentType.space nonnegativeBorel
      (fun value => factor.eval (value, value, input)) :=
  (MeasurableMap.comp factor.evidence.measurable
    (Space.pair_measurable (MeasurableMap.identity currentType.space)
      (section_pair_measurable (environment := environment) currentType.space input)))

/-- A weighted bind into a deterministic weight factor reweights the moment
measure by the factor's square, at safe readings. -/
@[trust_claim] theorem weightFactor_moment {currentType : FirstOrder current}
    {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (factor : ChurchValue
      (FirstOrderContext.cons currentType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (factorSafe : Meaning.Safe factor.value Set.univ)
    (moment : ChurchSecondMomentAnswer source environment currentType encode measurable
      (Weighted.Compose.weightedBind first (factorStep factor.value)))
    (parameter : α) :
    momentLaw moment parameter =
      (secondMoment ((firstMeaning.kernel) (encode parameter))).withDensity (fun value =>
        ENNReal.finite (NNReal.mul (factor.eval (value, value, encode parameter))
          (factor.eval (value, value, encode parameter)))) := by
  rw [weightedBind_moment (currentType := currentType) (resultType := currentType) firstMeaning
      (factorStepInterpretation (environment := environment) (currentType := currentType) factor
        factorSafe)
      moment parameter]
  have diagonal : MeasurableMap currentType.space nonnegativeBorel
      (fun value => factor.eval (value, value, encode parameter)) :=
    diagonal_measurable (environment := environment) factor (encode parameter)
  have squareMeasurable : ENNRealMeasurable currentType.space (fun value =>
    ENNReal.finite (NNReal.mul (factor.eval (value, value, encode parameter))
      (factor.eval (value, value, encode parameter)))) :=
    finite_weight_measurable (weight_mul_measurable diagonal diagonal)
  refine (Measure.eq_iff_lintegral _ _).mpr fun function functionMeasurable => ?_
  rw [Measure.lintegral_bind _ _ functionMeasurable,
    lintegral_withDensity _ squareMeasurable functionMeasurable]
  apply lintegral_congr
  intro value
  have integrandMeasurable :=
    ((drawWeight_measurable currentType.space).mul (drawWeight_measurable currentType.space)).mul
      (functionMeasurable.comp (draw_value_measurable currentType.space))
  rw [secondMomentKernel_apply, sectionAt_apply,
    weightedProgram_delivers
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
        (by change current.total = true; exact currentType.total))
      factor factorSafe,
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval
      (by change current.total = true; exact currentType.total),
    lintegral_secondMoment _ functionMeasurable]
  refine (lintegral_map _ _ _ integrandMeasurable).trans ?_
  refine (lintegral_dirac _ _
      (integrandMeasurable.comp (weighted_pair_measurable
        (FirstOrderContext.cons currentType environment) currentType factor
        (value, encode parameter)))).trans
    ?_
  simp only [phrase_eval, Var.get]
  exact congrArg (fun weight => ENNReal.mul weight (function value))
    (ENNReal.finite_mul_finite (factor.eval (value, value, encode parameter))
      (factor.eval (value, value, encode parameter)))

/-- A constant factor `c` on every weight scales the moment measure by `c²`,
at safe readings. -/
@[trust_claim] theorem constantFactor_moment {currentType : FirstOrder current}
    {first : context ⊢ Prob (current × ℝ≥0)}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product currentType (.real .nonneg)) first)
    (factor : NNRat)
    (moment : ChurchSecondMomentAnswer source environment currentType encode measurable
      (Weighted.Compose.weightedBind first
        (factorStep
          (.rat .nonneg (⟨factor.val, decide_eq_true factor.nonnegative⟩ : RatIn .nonneg)))))
    (parameter : α) :
    momentLaw moment parameter =
      Measure.smul
        (ENNReal.finite (NNReal.mul
          (LiteralForm.denote base (place := .top) (.real .nonneg)
            (⟨factor.val, decide_eq_true factor.nonnegative⟩ : RatIn .nonneg))
          (LiteralForm.denote base (place := .top) (.real .nonneg)
            (⟨factor.val, decide_eq_true factor.nonnegative⟩ : RatIn .nonneg))))
        (secondMoment ((firstMeaning.kernel) (encode parameter))) := by
  rw [weightFactor_moment (currentType := currentType) firstMeaning
      ⟨.rat .nonneg (⟨factor.val, decide_eq_true factor.nonnegative⟩ : RatIn .nonneg),
        ⟨rfl, ValueMeasurable.literal _ (.real .nonneg) _⟩⟩
      (Meaning.Safe.literal (.real .nonneg) _) moment parameter]
  simp only [ChurchValue.eval, phrase_eval]
  exact Measure.withDensity_const _ _

end RePPL.Inference.Weighted.Moment

namespace RePPL.Inference.Weighted.Moment

open Ch Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space Exact.Church Exact.Plan Exact.Requests Exact.Weighting Exact.Tools Exact.Encoded Probability.Measure Probability.Real Probability.Inference
open RePPL.Inference.Exact.Measurable

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {encoding : Encoding parameters environment}

/-- The exact-block template's delivered program has the block's mass times
the block's measure as its moment measure. At a context where the mass is
zero both sides vanish, whichever fallback the sampler draws. -/
@[trust_claim] theorem exactBlock_moment {grade : Grade} {ty : Ty} {result : FirstOrder ty}
    (block : Code context grade ty)
    (mass : Exact.Encoded.MassAnswer parameters environment block encoding)
    (sampler : Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer parameters environment block
      encoding)
    (moment : ChurchSecondMomentAnswer parameters environment result encoding.encode
      encoding.measurable (Exact.Blocks.ExactBlock.exactBlock block mass sampler result).exhibit)
    (parameter : α) :
    momentLaw moment parameter =
      Measure.smul (ENNReal.finite ((mass.exhibit.toChurchValue environment).eval (encoding.encode parameter)))
        (familyView parameters environment result encoding.encode encoding.measurable
          (Exact.Blocks.ExactBlock.exactBlock block mass sampler result).target parameter) := by
  obtain ⟨samplerMeaning, -⟩ :=
    (Exact.Blocks.ExactBlock.Law.toKernel result sampler).realization
  have delivered := Exact.Blocks.ExactBlock.blockCodeFirstOrder (environment := environment)
    (result := result) (mass.exhibit.toChurchValue environment) samplerMeaning
  have properlyWeighted := answer_properlyWeighted_reading_at
    (Weighted.Law.toKernel result (Exact.Blocks.ExactBlock.exactBlock block mass sampler result))
    delivered parameter
  rw [Weighted.Law.toKernel_target] at properlyWeighted
  have weighted : (delivered.kernel) (encoding.encode parameter) =
      (samplerMeaning.kernel
          ((mass.exhibit.toChurchValue environment).eval (encoding.encode parameter), encoding.encode parameter)).map
        (fun value => (value, (mass.exhibit.toChurchValue environment).eval (encoding.encode parameter)))
        (constantPair_measurable result.space _) := by
    exact Exact.Blocks.ExactBlock.blockCode_delivers (mass.exhibit.toChurchValue environment) samplerMeaning
      (encoding.encode parameter)
  change ProperlyWeighted _ ((delivered.kernel)
    (encoding.encode parameter)) at properlyWeighted
  rw [moment_witness_reading_apply moment delivered parameter]
  change secondMoment ((delivered.kernel)
    (encoding.encode parameter)) = _
  rw [weighted] at properlyWeighted ⊢
  exact secondMoment_of_constantWeight _ properlyWeighted

end RePPL.Inference.Weighted.Moment

namespace RePPL.Inference.Weighted.Moment

open Probability Probability.QuasiBorel Probability.Real
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

section LawQBS

variable {context : Ctx} {ty : Ty}

/-- Quasi-Borel morphism sending a weighted draw `(x, w)` to `w² · δ_x`. -/
noncomputable def weightedSquare (targetSpace : QuasiBorel.Space QuasiBorel.SFinite.realSource) :
    Hom (QuasiBorel.Space.product targetSpace (space (.real .nonneg)))
      (QuasiBorel.SFinite.object targetSpace) :=
  Hom.comp (QuasiBorel.SFinite.weightedPoint targetSpace)
    (QuasiBorel.Space.pair
      (Hom.comp QuasiBorel.SFinite.weightMul
        (QuasiBorel.Space.pair
          (Hom.comp finiteWeight
            (QuasiBorel.Space.second targetSpace (space (.real .nonneg))))
          (Hom.comp finiteWeight
            (QuasiBorel.Space.second targetSpace (space (.real .nonneg))))))
      (QuasiBorel.Space.first targetSpace (space (.real .nonneg))))

/-- The second-moment s-finite law of a weighted law on an arbitrary QBS space:
integrates `g` as `E[w² g(x)]`. -/
noncomputable def secondMomentLaw (targetSpace : QuasiBorel.Space QuasiBorel.SFinite.realSource)
    (weighted : QuasiBorel.SFinite.Law
      (QuasiBorel.Space.product targetSpace (space (.real .nonneg)))) :
    QuasiBorel.SFinite.Law targetSpace :=
  QuasiBorel.SFinite.bind weighted (weightedSquare targetSpace)

/-- Law-level second-moment request over any QBS encoding and arbitrary result
type `ty` (zero `FirstOrder` premises). -/
noncomputable abbrev secondMomentAt {X : Core.Law.QSpace}
    (encode : Hom X (environment context)) (ty : Ty) :
    Core.Request (Core.Law.LawFamily (environment context)
      (space (.product ty (.real .nonneg)))) :=
  Core.Request.request (Exact.Law.lawInterfaceAt context .sfin ty)
    fun sampler moment =>
      ∀ x, secondMomentLaw (space ty) (sampler (encode x)) = moment (encode x)

/-- `squaredWeight` is safe everywhere at any QBS context and result type `ty`. -/
@[trust_claim] theorem squaredWeight_safe :
    Safe (squaredWeight (context := context) (ty := ty)) Measure.Set.univ :=
  Safe.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
    (Safe.projectSecond (Safe.var .head)) (Safe.projectSecond (Safe.var .head))

/-- `momentCode` is safe everywhere whenever its sampler is, at any QBS context
and result type `ty` (zero `FirstOrder` premises). -/
@[trust_claim] theorem momentCode_safe {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (samplerSafe : Safe sampler Measure.Set.univ) :
    Safe (momentCode sampler) Measure.Set.univ :=
  Safe.Meaning.bind_safe _ _ samplerSafe
    (Safe.Meaning.bind_safe _ _ (Safe.score squaredWeight_safe)
      (Safe.ret (Safe.projectFirst (Safe.var (.tail .head)))))

/-- In QBS semantics, `momentCode sampler` delivers `secondMomentLaw` of
`sampler`'s law at every environment. -/
@[trust_claim] theorem momentCode_law {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (samplerSafe : Safe sampler Measure.Set.univ)
    (safe : Safe (momentCode sampler) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Laws.embed .sfin (space ty) (Safe.Meaning.meaning (momentCode sampler) safe input) =
      secondMomentLaw (space ty)
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (Safe.Meaning.meaning sampler samplerSafe input)) := by
  have tailSafe : Safe (.bind (.score (squaredWeight (context := context) (ty := ty)))
      (.ret (.projectFirst (.var (.tail .head))))) Measure.Set.univ :=
    Safe.Meaning.bind_safe _ _ (Safe.score squaredWeight_safe)
      (Safe.ret (Safe.projectFirst (Safe.var (.tail .head))))
  unfold momentCode secondMomentLaw
  erw [Safe.Meaning.bind_embed_everywhere sampler _ safe samplerSafe tailSafe input]
  refine congrArg (SFinite.bind _) (Hom.ext fun draw => ?_)
  erw [Safe.Meaning.bind_embed_everywhere (.score squaredWeight)
      (.ret (.projectFirst (.var (.tail .head)))) tailSafe (Safe.score squaredWeight_safe)
      (Safe.ret (Safe.projectFirst (Safe.var (.tail .head)))) (draw, input),
    Safe.Rules.score_apply squaredWeight (Safe.score squaredWeight_safe) squaredWeight_safe
      (draw, input),
    Ch.Meaning.Space.Primitive.scoreValue_apply, SFinite.bind_map, SFinite.score_bind]
  have hSq : Safe.Meaning.meaning squaredWeight squaredWeight_safe (draw, input) =
      NNReal.mul draw.2 draw.2 := by
    unfold squaredWeight
    rw [Safe.Values.binary_apply (.mul (d := .nonneg) (e := .nonneg) rfl) _ _ squaredWeight_safe
        (Safe.projectSecond (Safe.var .head)) (Safe.projectSecond (Safe.var .head)) (draw, input),
      Safe.Rules.projectSecond_apply _ _ (Safe.var .head) (draw, input),
      Safe.Values.var_apply (context := .product ty (.real .nonneg) :: context) .head
        (Safe.var .head) (draw, input)]
    rfl
  rw [hSq]
  let headVar : Val (.unit :: .product ty (.real .nonneg) :: context) (.product ty (.real .nonneg)) :=
    .var (.tail .head)
  let retVal : Val (.unit :: .product ty (.real .nonneg) :: context) ty := .projectFirst headVar
  change SFinite.scale (space ty)
      (ENNReal.finite (NNReal.mul draw.2 draw.2),
        Laws.embed .prob (space ty)
          (Safe.Meaning.meaning (.ret retVal)
            (Safe.ret (Safe.projectFirst (Safe.var (.tail .head)))) ((), draw, input))) =
    SFinite.scale (space ty)
      (ENNReal.mul (ENNReal.finite draw.2) (ENNReal.finite draw.2), SFinite.pure (space ty) draw.1)
  rw [ENNReal.finite_mul_finite,
    Safe.Rules.ret_everywhere_of retVal (Safe.ret (Safe.projectFirst (Safe.var (.tail .head))))
      (Safe.projectFirst (Safe.var (.tail .head))) ((), draw, input),
    Ch.Meaning.Space.Laws.embed_unit,
    Safe.Rules.projectFirst_apply headVar (Safe.projectFirst (Safe.var (.tail .head)))
      (Safe.var (.tail .head)) ((), draw, input),
    Safe.Values.var_apply (context := .unit :: .product ty (.real .nonneg) :: context)
      (.tail .head) (Safe.var (.tail .head)) ((), draw, input)]
  rfl

/-- Canonical law-level second-moment answer at arbitrary QBS encoding and
result type `ty`. -/
@[trust_claim] def momentAnswerAt {X : Core.Law.QSpace}
    (encode : Hom X (environment context)) (sampler : context ⊢ Prob (ty × ℝ≥0))
    (samplerSafe : Safe sampler Measure.Set.univ) :
    Core.Law.LawAnswer (secondMomentAt encode ty) sampler where
  exhibit := momentCode sampler
  holds :=
    ⟨_, _, Core.Law.lawDenotation sampler samplerSafe,
      fun x => (momentCode_law samplerSafe (momentCode_safe samplerSafe) (encode x)).symm,
      ⟨momentCode_safe samplerSafe, rfl⟩⟩

/-- Law-level second-moment answer beside any law-level weighted sampler answer. -/
@[trust_claim] def momentOfAt {X : Core.Law.QSpace} {grade : Grade}
    {encode : Hom X (environment context)} {target : Code context grade ty}
    (sampler : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty) target) :
    Core.Law.LawAnswer (secondMomentAt encode ty) sampler.exhibit :=
  momentAnswerAt encode sampler.exhibit (by
    obtain ⟨samplerSafe, _⟩ := sampler.realization
    exact samplerSafe)

/-- Read the law-level second-moment witness as a QBS law family. -/
noncomputable def momentLawAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {sampler : context ⊢ Prob (ty × ℝ≥0)}
    (moment : Core.Law.LawAnswer (secondMomentAt encode ty) sampler) :
    Core.Law.LawFamily (environment context) (space ty) :=
  moment.witness

/-- The second-moment law of an exact-block sampler equals the block's mass
scaling the block's law, at any QBS encoding and result type `ty`. -/
@[trust_claim] theorem exactBlock_momentAt {X : Core.Law.QSpace} {grade : Grade}
    {encode : Hom X (environment context)} (block : Code context grade ty)
    (mass : Exact.Law.Continuous.Law.IntegralAnswer encode block (fun _ => ENNReal.one))
    (sampler : Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode ty)
      (block.weaken (.real .nonneg)))
    (x : X.Carrier) :
    let delivered := Exact.Blocks.ExactBlock.exactBlockAt block mass sampler
    let moment := momentOfAt delivered
    momentLawAt moment (encode x) =
      SFinite.scale (space ty)
        (ENNReal.finite (mass.exhibit.eval (encode x)), delivered.target (encode x)) := by
  intro delivered moment
  let massScalar : Exact.Law.Continuous.Law.Scalar context := mass.exhibit
  obtain ⟨_, _, ⟨blockSafe, rfl⟩, massSat, massReal⟩ := mass.holds
  obtain ⟨_, _, ⟨weakSafe, rfl⟩, samplerSat, ⟨samplerSafe, rfl⟩⟩ := sampler.holds
  have exhibitSafe := Exact.Blocks.ExactBlock.blockCode_safe massScalar.safe samplerSafe
  have hMom := moment.satisfaction x
  obtain ⟨mSafe, mReal⟩ := moment.realization
  have hTarget : delivered.target (encode x) =
      Laws.embed grade (space ty) (Safe.Meaning.meaning block blockSafe (encode x)) := by
    obtain ⟨bSafe', bDen⟩ := (Core.Law.sem_churchLaw_iff block delivered.target).mp delivered.denotation
    rw [bDen]
    rfl
  have hDelivSat : SFinite.bind
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (Safe.Meaning.meaning delivered.exhibit exhibitSafe (encode x)))
        (SFinite.weightedLane (space ty)) =
      delivered.target (encode x) := by
    obtain ⟨sSafe', sEq⟩ := delivered.realization
    have hSat := delivered.satisfaction x
    rw [sEq] at hSat
    exact hSat
  have hMomAt : momentLawAt moment (encode x) =
      secondMomentLaw (space ty)
        (Laws.embed .prob (space (.product ty (.real .nonneg)))
          (Safe.Meaning.meaning delivered.exhibit exhibitSafe (encode x))) := by
    unfold momentLawAt
    rw [← hMom]
    obtain ⟨eSafe', eDen⟩ :=
      (Core.Law.sem_churchLaw_iff delivered.exhibit moment.target).mp moment.denotation
    rw [eDen]
    rfl
  rw [hMomAt, ← hDelivSat]
  let input := encode x
  let total := massScalar.eval input
  have pairSafe : Safe (Phrase.pair (Phrase.var .head) (Phrase.var (.tail .head)) :
      Val (ty :: (.real .nonneg) :: context) (.product ty (.real .nonneg))) Measure.Set.univ :=
    Safe.pair (Safe.var .head) (Safe.var (.tail .head))
  have innerSafe : Safe (.bind sampler.exhibit
      (.ret (.pair (.var .head) (.var (.tail .head))))) Measure.Set.univ :=
    Safe.Meaning.bind_safe _ _ samplerSafe (Safe.ret pairSafe)
  have hCode : Laws.embed .prob (space (.product ty (.real .nonneg)))
        (Safe.Meaning.meaning delivered.exhibit exhibitSafe input) =
      SFinite.bind
        (Laws.embed .prob (space ty)
          (Safe.Meaning.meaning sampler.exhibit samplerSafe (total, input)))
        (Hom.comp (SFinite.unit (space (.product ty (.real .nonneg))))
          (QuasiBorel.Space.pair (Hom.identity (space ty))
            (Hom.constant (space ty) (space (.real .nonneg)) total))) := by
    change Laws.embed .prob (space (.product ty (.real .nonneg)))
        (Safe.Meaning.meaning (Exact.Blocks.ExactBlock.blockCode massScalar.value sampler.exhibit)
          exhibitSafe input) = _
    unfold Exact.Blocks.ExactBlock.blockCode
    erw [Safe.Meaning.bind_embed_everywhere (.ret massScalar.value) _ exhibitSafe
        (Safe.ret massScalar.safe) innerSafe input,
      Safe.Rules.ret_everywhere_of massScalar.value (Safe.ret massScalar.safe)
        massScalar.safe input,
      Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
    change Laws.embed .prob (space (.product ty (.real .nonneg)))
        (Safe.Meaning.meaning (.bind sampler.exhibit
            (.ret (.pair (.var .head) (.var (.tail .head)))))
          innerSafe (total, input)) = _
    erw [Safe.Meaning.bind_embed_everywhere sampler.exhibit _ innerSafe samplerSafe
        (Safe.ret pairSafe) (total, input)]
    refine congrArg (SFinite.bind _) (Hom.ext fun value => ?_)
    change Laws.embed .prob (space (.product ty (.real .nonneg)))
        (Safe.Meaning.meaning (.ret (.pair (.var .head) (.var (.tail .head))))
          (Safe.ret pairSafe) (value, total, input)) =
      SFinite.pure (space (.product ty (.real .nonneg))) (value, total)
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret pairSafe) pairSafe (value, total, input),
      Ch.Meaning.Space.Laws.embed_unit,
      Safe.Rules.pair_apply _ _ pairSafe (Safe.var .head) (Safe.var (.tail .head))
        (value, total, input),
      Safe.Values.var_apply (context := ty :: .real .nonneg :: context) .head (Safe.var .head)
        (value, total, input),
      Safe.Values.var_apply (context := ty :: .real .nonneg :: context) (.tail .head)
        (Safe.var (.tail .head)) (value, total, input)]
    rfl
  unfold secondMomentLaw
  rw [hCode, SFinite.bind_assoc, SFinite.bind_assoc,
    ← SFinite.weight_const (ENNReal.finite total) (SFinite.bind _ _), SFinite.weight_bind]
  refine congrArg (SFinite.bind _) (Hom.ext fun value => ?_)
  change SFinite.bind (SFinite.pure _ (value, total)) (weightedSquare (space ty)) =
    SFinite.weight (Hom.constant (space ty) SFinite.weightSpace (ENNReal.finite total))
      (SFinite.bind (SFinite.pure _ (value, total)) (SFinite.weightedLane (space ty)))
  rw [SFinite.weight_const, SFinite.pure_bind, SFinite.pure_bind]
  change SFinite.scale (space ty)
      (ENNReal.mul (ENNReal.finite total) (ENNReal.finite total), SFinite.pure (space ty) value) =
    SFinite.scale (space ty)
      (ENNReal.finite total, SFinite.scale (space ty)
        (ENNReal.finite total, SFinite.pure (space ty) value))
  rw [SFinite.scale_scale]

end LawQBS

end RePPL.Inference.Weighted.Moment
