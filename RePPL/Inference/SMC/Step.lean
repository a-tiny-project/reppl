module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Weighted.Estimators.Step
public import RePPL.Inference.SMC.Forms.Population
public import RePPL.Inference.MCMC.Invariant.Kernel
public import RePPL.Inference.MCMC.Request
public import Probability.Inference.Sequential
meta import Trust.Claim

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimators.Step

open Probability.Measure Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Rewrite.Spine
open RePPL.Inference.Exact.Plan RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Encoded
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

section Instances

variable {context : Ctx} {aux current next : Ty}

/-- Rejuvenation, on regions. -/
@[trust_claim] theorem rejuvenate_lawRefines (move : (context, current) ⊢ Prob current) :
    Meaning.Rewrite.LawRefines
      (Weighted.Compose.reweightCode (smcStepCode (.bind move (.ret Code.unitDraw))
        (.ret (.literal (.real .nonneg) ⟨1, by decide⟩)) (.var .head)))
      (rejuvenateLane move) := by
  show Meaning.Rewrite.LawRefines
    (.bind
      (smcStepCode (.bind (move.subst valueSubstitution) (.ret Code.unitDraw))
        (.ret (.literal (.real .nonneg) ⟨1,
            by decide⟩)) (.var .head))
      (.ret Weighted.Compose.multiplyWeights))
    _
  refine (Meaning.Rewrite.bind_source_lawRefines _
      ((smcStepCode_unit_lawRefines _ _ _).trans (Meaning.Rewrite.bind_congr_lawRefines _
        (Meaning.Rewrite.ret_bind_lawRefines (project_lawRefines _) _)))).trans
    ?_
  refine (Meaning.Rewrite.bind_assoc_lawRefines _ _ _).trans (Meaning.Rewrite.bind_congr_lawRefines
    _
    ((Meaning.Rewrite.ret_bind_lawRefines (project_lawRefines _) _).trans
      (Meaning.Rewrite.ret_congr_lawRefines fun region safe => ?_)))
  show ∃ rewrittenSafe,
    _ = Meaning.Safe.meaningOn
        (Val.pair (Val.fst (Val.pair (Val.var .head) (Val.literal (.real .nonneg) ⟨1,
                by decide⟩)))
          (Val.mul rfl (Val.snd (Val.var (.tail .head)))
            (Val.snd (Val.pair (Val.var .head) (Val.literal (.real .nonneg) ⟨1, by decide⟩)))) :
          Val (current :: Ty.product current (.real .nonneg) :: context)
            (Ty.product current (.real .nonneg)))
        region safe
  have pairSafe : Meaning.Safe
      (Val.pair (Val.fst (Val.pair (Val.var .head) (Val.literal (.real .nonneg) ⟨1,
              by decide⟩)))
        (Val.mul rfl (Val.snd (Val.var (.tail .head)))
          (Val.snd (Val.pair (Val.var .head) (Val.literal (.real .nonneg) ⟨1, by decide⟩)))) :
        Val (current :: Ty.product current (.real .nonneg) :: context)
          (Ty.product current (.real .nonneg)))
      region := safe
  have weightSafe := pairSafe.pair_second
  have unitSafe := weightSafe.binary_right.projectSecond_child
  have laneSafe := Meaning.Safe.projectSecond (Meaning.Safe.var (.tail .head)) (region := region)
  refine ⟨Meaning.Safe.pair (Meaning.Safe.var _) laneSafe,
    Probability.QuasiBorel.Hom.ext fun input => ?_⟩
  refine (Meaning.Safe.pairOn_apply _ _ _ (Meaning.Safe.var _) laneSafe input).trans
    (Eq.trans ?_ (Meaning.Safe.pairOn_apply _ _ pairSafe pairSafe.pair_first weightSafe input).symm)
  have firstSafe := pairSafe.pair_first.projectFirst_child
  refine congr (congrArg Prod.mk ?_) ?_
  · exact ((Meaning.Safe.projectFirstOn_apply _ pairSafe.pair_first firstSafe input).trans (congrArg
      Prod.fst
      (Meaning.Safe.pairOn_apply _ _ _ firstSafe.pair_first firstSafe.pair_second input))).symm
  · refine Eq.trans ?_
      (Meaning.Safe.binaryOn_apply _ _ _ weightSafe weightSafe.binary_left weightSafe.binary_right
        input).symm
    rw [Meaning.Safe.projectSecondOn_apply _ weightSafe.binary_right unitSafe input,
      Meaning.Safe.pairOn_apply _ _ unitSafe unitSafe.pair_first unitSafe.pair_second input,
      Meaning.Safe.literalOn_apply]
    show _ = NNReal.mul _ (NNReal.ofRat 1 (by decide))
    rw [show NNReal.ofRat 1 (by decide) = NNReal.one from NNReal.ofRat_one, NNReal.mul_one]

end Instances

section Laws

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {aux current next : Ty} {auxType : FirstOrder aux} {currentType : FirstOrder current}
  {nextType : FirstOrder next}


/-- An SMC step over the current value gives `propagate`'s law to the sampler it
refines to. -/
@[trust_claim] theorem smcStepCode_law {encode : α → Env base context}
    {first : α → Measure currentType.space} {second : α → Measure nextType.space}
    {draw : (context, current) ⊢ Prob (Ty.product aux (.real .nonneg))}
    {numerator : (context, current, aux) ⊢ Prob ℝ≥0} {transform : (context, current, aux) ⊢ next}
    {sampler : (context, current) ⊢ Prob (Ty.product next (.real .nonneg))}
    (refines : Meaning.Rewrite.KernelRefines (smcStepCode draw numerator transform) sampler)
    (facts : LaneSMCStepFacts environment currentType auxType nextType encode first second draw
      numerator transform) :
    ∃ samplerMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
        (.product nextType (.real .nonneg)) sampler,
      ∀ parameter,
        (first parameter).bind
            (barycenterKernel (sectionAt (samplerMeaning.kernel) (encode parameter))) =
          second parameter := by
  obtain ⟨drawMeaning, numeratorMeaning, pure, transformMeasurable, mean, unbiased, moves⟩ :=
    facts
  have smcStepReading :=
    smcStepCodeFirstOrder auxType drawMeaning numeratorMeaning transformMeasurable
  obtain ⟨samplerMeaning, agrees⟩ := refines smcStepReading
  refine ⟨samplerMeaning, fun parameter => ?_⟩
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [Measure.lintegral_bind _ _ measurable, ← moves parameter function measurable]
  apply lintegral_congr
  intro value
  rw [barycenterKernel_apply, sectionAt_apply]
  rw [agrees]
  exact smcStepCode_reading_mean auxType smcStepReading drawMeaning numeratorMeaning
    transformMeasurable (unbiased parameter value) measurable

/-- A weighted sampler whose barycenters carry one target to the next moves a
population there, through any lane its reweighted code refines to. The
premises are the sampler's reading, the law in bind form, and the refinement;
Probability's `empirical_propagate` is the step. -/
@[trust_claim] theorem propagate_lane_law {count : Nat} [NeZero count]
    {encode : α → Env base context}
    {first : α → Measure currentType.space} {second : α → Measure nextType.space}
    {sampler : (context, current) ⊢ Prob (Ty.product next (.real .nonneg))}
    {lane : (context, current × ℝ≥0) ⊢ Prob (Ty.product next (.real .nonneg))}
    (refines : Meaning.Rewrite.KernelRefines
      (Weighted.Compose.reweightCode sampler) lane)
    (law : ∃ samplerMeaning : FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) (.product nextType (.real .nonneg)) sampler,
      ∀ parameter,
        (first parameter).bind
            (barycenterKernel (sectionAt (samplerMeaning.kernel) (encode parameter))) =
          second parameter) :
    ∃ step : FirstOrderInterpretation (FirstOrderContext.cons (populationType count currentType)
        environment) (populationType count nextType) (laneProgram count lane),
      ∀ parameter,
        StepInvariant (churchLanes count) (churchLanes count) (first parameter) (second parameter)
          (sectionAt step.kernel (encode parameter)) := by
  obtain ⟨samplerMeaning, moves⟩ := law
  have reweightReading :=
    Weighted.Compose.reweightCodeFirstOrder environment currentType nextType samplerMeaning
  obtain ⟨laneMeaning, agrees⟩ := refines reweightReading
  have step := laneProgramFirstOrder environment currentType nextType count laneMeaning
  refine ⟨step, fun parameter => ?_⟩
  have reweighted : (sectionAt laneMeaning.kernel (encode parameter)) =
      reweight (sectionAt (samplerMeaning.kernel) (encode parameter))
        (sectionAtFinite (samplerMeaning.kernel_isSFinite) (encode parameter)) := by
    rw [← Weighted.Compose.reweightCode_delivers environment currentType nextType
        samplerMeaning]
    apply Kernel.ext
    intro point
    change laneMeaning.kernel (point, encode parameter) = reweightReading.kernel (point, encode parameter)
    rw [agrees]
  have marginals := laneMarginals_congr
    (lane_marginals_reading environment currentType nextType count step laneMeaning
      (encode parameter))
    reweighted
  have moved := empirical_propagate (lanes := churchLanes count) (source := first parameter)
    (lane_markov environment currentType nextType count laneMeaning (encode parameter)) marginals
  rw [moves parameter] at moved
  exact moved

/-- An SMC step over the current value moves a population, through any lane its
reweighted code refines to: `smcStepCode_law`'s sampler, moved by
`propagate_lane_law`. -/
@[trust_claim] theorem smcStepLane_law {count : Nat} [NeZero count] {encode : α → Env base context}
    {first : α → Measure currentType.space} {second : α → Measure nextType.space}
    {draw : (context, current) ⊢ Prob (Ty.product aux (.real .nonneg))}
    {numerator : (context, current, aux) ⊢ Prob ℝ≥0} {transform : (context, current, aux) ⊢ next}
    {lane : (context, current × ℝ≥0) ⊢ Prob (Ty.product next (.real .nonneg))}
    (refines : Meaning.Rewrite.KernelRefines
      (Weighted.Compose.reweightCode (smcStepCode draw numerator transform)) lane)
    (facts : LaneSMCStepFacts environment currentType auxType nextType encode first second draw
      numerator transform) :
    ∃ step : FirstOrderInterpretation (FirstOrderContext.cons (populationType count currentType)
        environment) (populationType count nextType) (laneProgram count lane),
      ∀ parameter,
        StepInvariant (churchLanes count) (churchLanes count) (first parameter) (second parameter)
          (sectionAt step.kernel (encode parameter)) :=
  propagate_lane_law (environment := environment) (currentType := currentType)
    (nextType := nextType) refines
    (smcStepCode_law (Meaning.Rewrite.LawRefines.refl _).kernelRefines facts)


/-- `propagate`'s law in bind form gives the facts of its SMC step, whose
numerator is one: the SMC step equation is the law integrated. -/
@[trust_claim] theorem propagate_facts {encode : α → Env base context}
    {first : α → Measure currentType.space} {second : α → Measure nextType.space}
    {sampler : (context, current) ⊢ Prob (Ty.product next (.real .nonneg))}
    (law : ∃ samplerMeaning : FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) (.product nextType (.real .nonneg)) sampler,
      ∀ parameter,
        (first parameter).bind
            (barycenterKernel (sectionAt (samplerMeaning.kernel) (encode parameter))) =
          second parameter) :
    LaneSMCStepFacts environment currentType nextType nextType encode first second sampler
      (.ret (.literal (.real .nonneg) ⟨1, by decide⟩)) (.var .head) := by
  obtain ⟨samplerMeaning, moves⟩ := law
  refine ⟨samplerMeaning, FirstOrderInterpretation.ret rfl, nextType.total,
    ValueMeasurable.var _ .head, fun _ _ _ => ENNReal.one,
    fun parameter value =>
      one_unbiased_reading (FirstOrderContext.cons currentType environment) nextType
        (value, encode parameter),
    fun parameter function measurable => ?_⟩
  refine Eq.trans ?_ (congrArg (fun measure => lintegral measure function) (moves parameter))
  rw [Measure.lintegral_bind _ _ measurable]
  apply lintegral_congr
  intro value
  rw [barycenterKernel_apply, sectionAt_apply]
  apply lintegral_congr
  intro point
  simp only [phrase_eval, Var.get]
  exact ENNReal.one_mul _

/-- A move at unit weight, read from the move's reading, is its own barycenter. -/
@[trust_claim] theorem unitStep_reading_barycenter {move : context ⊢ Prob current}
    (moveMeaning : FirstOrderInterpretation environment currentType move)
    (input : Env base context) :
    barycenter (((Estimate.unitStepFirstOrder moveMeaning).kernel) input) =
      moveMeaning.kernel input := by
  rw [Estimate.unitStep_delivers moveMeaning]
  exact congrArg (fun kernel : Kernel environment.space currentType.space => kernel input)
    (barycenterKernel_unitWeight moveMeaning.kernel)

/-- An invariant kernel gives the facts of its SMC step at unit weight: the move
is its own barycenter, and the target bound through it is the target. -/
@[trust_claim] theorem rejuvenate_facts {encoding : Encoding source environment}
    {target : context ⊢ Measure current}
    (kernel : MCMC.Request.Encoded.InvariantAnswer source environment target encoding) :
    ∃ meaning : FirstOrderInterpretation environment currentType target,
      LaneSMCStepFacts environment currentType currentType currentType encoding.encode
        (fun parameter => meaning.kernel (encoding.encode parameter))
        (fun parameter => meaning.kernel (encoding.encode parameter))
        (.bind (MCMC.Invariant.Kernel.ofLaw (e := environment) (o := currentType)
          (encode := encoding.encode) (measurable := encoding.measurable) kernel).exhibit
          (.ret Code.unitDraw)) (.ret (.literal (.real .nonneg) ⟨1, by decide⟩)) (.var .head) := by
  obtain ⟨meaning, moveKernel, ⟨_, invariant⟩, ⟨moveMeaning, moveLaw⟩⟩ :=
    law_view (MCMC.Invariant.Kernel.ofLaw (e := environment) (o := currentType)
      (encode := encoding.encode) (measurable := encoding.measurable) kernel)
  have stepReading := Estimate.unitStepFirstOrder moveMeaning
  refine ⟨meaning, stepReading, FirstOrderInterpretation.ret rfl, currentType.total,
    ValueMeasurable.var _ .head, fun _ _ _ => ENNReal.one,
    fun parameter value =>
      one_unbiased_reading (FirstOrderContext.cons currentType environment) currentType
        (value, encoding.encode parameter),
    fun parameter function measurable => ?_⟩
  have invariantAt : KernelInvariant (meaning.kernel (encoding.encode parameter))
      (sectionAt moveMeaning.kernel (encoding.encode parameter)) := by
    rw [moveLaw]
    have held := invariant parameter
    rw [Kernel.precomp_apply] at held
    exact held
  refine Eq.trans ?_ (congrArg (fun measure => lintegral measure function) invariantAt)
  rw [Measure.lintegral_bind _ _ measurable]
  apply lintegral_congr
  intro value
  rw [unitStep_reading_barycenter moveMeaning, sectionAt_apply]
  apply lintegral_congr
  intro point
  simp only [phrase_eval, Var.get]
  exact ENNReal.one_mul _


end Laws

end RePPL.Inference.Weighted.Estimators.Step
