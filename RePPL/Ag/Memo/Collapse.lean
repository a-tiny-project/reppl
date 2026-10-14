import RePPL.Ag.Law
import RePPL.Ag.Continuous.Law
import RePPL.Ch.HigherOrder.MemoReconstruct
import Problib.QuasiBorel.SFinite.Weighting

set_option autoImplicit false

/-! A finite scored memo block, after an allocation drawn without its table,
answers requests through its collapsed allocation. Two answers about one key's
scored law are the block's holes: its mass (`IntegralAnswer` of the constant
one) and a posterior program whose law the scored law is its mass times
(`posteriorRequest`). An answer about the collapsed allocation answers the
request pulled back along the source's assignment view (`memCollapse`), or
the same request when the source returns only the assignment
(`memCollapseAssignment`). A weighted sampler of the collapsed allocation
followed by posterior draws is a weighted sampler of the source
(`memReconstruct`).

That the source's law is the block's after the allocation is each template's
premise. Moving an allocation ahead of the table's reads is not proved here. -/

namespace RePPL.Ag.Templates

open Problib Problib.QuasiBorel
open Ch Ch.HigherOrder

/-- Probability code delivering a law family: the code's law is the family. -/
noncomputable def lawInterface (context : Ctx) (result : Ty) :
    Interface (LawFamily (environment context) (space result)) where
  Exhibit := Code context .prob result
  realizes code law := ∃ h : Interpretable code,
    law = Hom.comp (Laws.embed .prob (space result)) (interpret code h)

/-- Request a posterior: a probability law the target's law is its own mass
times, at every input. On a zero-mass input the posterior is unconstrained. -/
noncomputable def posteriorRequest (context : Ctx) (result : Ty) :
    Request (LawFamily (environment context) (space result)) :=
  request (lawInterface context result) fun target posterior => ∀ input,
    target input = SFinite.scale (space result) (SFinite.mass (space result) (target input), posterior input)

/-- Request a weighted sampler: draws with finite weights whose weighted law is
the target's law at every input. This is proper weighting at count one. -/
noncomputable def weightedSamplerRequest (context : Ctx) (result : Ty) :
    Request (LawFamily (environment context) (space result)) :=
  request (lawInterface context (.product result .nnreal)) fun target sampler => ∀ input,
    SFinite.bind (sampler input) (SFinite.weightedLane (space result)) = target input

/-- The assignment view of a law of assignments and entries. -/
noncomputable def assignmentView {context : Ctx} {n : Nat} {result : Ty}
    (law : LawFamily (environment context) (space (.product (Assignment n) (.tensor [n] result)))) :
    LawFamily (environment context) (space (Assignment n)) :=
  Hom.comp (SFinite.map (Space.first _ _)) law

variable {context : Ctx} {n : Nat} {result : Ty} {b : MemoBlock context n result}
  (ready : b.Ready) {allocation : Code context .sfin (Assignment n)}
  (allocationI : Interpretable allocation)
  (mass : Continuous.Law.IntegralAnswer (Hom.identity _) b.localScored fun _ => Real.ENNReal.one)
  (posterior : Answer (churchLawSubject (.nat :: Assignment n :: context) .sfin result)
    (posteriorRequest (.nat :: Assignment n :: context) result) b.localScored)

/-- The block after the allocation, as a law. -/
noncomputable abbrev jointLaw :
    LawFamily (environment context) (space (.product (Assignment n) (.tensor [n] result))) :=
  Hom.comp (Laws.embed .sfin _) (interpret (b.joint allocation) ⟨allocationI, MemoBlock.source_interpretable ready⟩)

/-- The collapsed allocation, scoring the delivered masses. -/
abbrev collapsedSource : Code context .sfin (Assignment n) :=
  MemoBlock.collapsed allocation mass.exhibit.value

/-- The delivered mass and posterior factor the block's scored law at every key. -/
theorem factorizes (posteriorI : Interpretable posterior.exhibit) :
    b.Factorizes ready mass.exhibit.value (Interpretable.of_pure mass.exhibit.executable)
      posterior.exhibit posteriorI := by
  intro assignment outer key _
  obtain ⟨_, realized⟩ := posterior.realization
  have satisfied := posterior.satisfaction (key, (assignment, outer))
  rw [posterior.target_of (lawDenotation _ (MemoBlock.localScored_interpretable ready)), realized] at satisfied
  exact satisfied.trans (congrArg (fun weight => SFinite.scale _ (weight, _))
    (mass.mass (MemoBlock.localScored_interpretable ready) (key, (assignment, outer))).symm)

/-- A pure mass and a posterior whose product is the block's scored law at
every key deliver the block's mass and posterior. -/
@[trust_claim] noncomputable def scoredAnswers {massValue : Val (.nat :: Assignment n :: context) .nnreal}
    (massPure : Pure massValue) {posteriorCode : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posteriorCode)
    (scored : ∀ input, Laws.embed .sfin (space result)
        (interpret b.localScored (MemoBlock.localScored_interpretable ready) input) =
      SFinite.scale (space result) (Real.ENNReal.finite (interpret massValue (Interpretable.of_pure massPure) input),
        Laws.embed .prob (space result) (interpret posteriorCode posteriorI input))) :
    Continuous.Law.IntegralAnswer (Hom.identity _) b.localScored (fun _ => Real.ENNReal.one) ×
      Answer (churchLawSubject (.nat :: Assignment n :: context) .sfin result)
        (posteriorRequest (.nat :: Assignment n :: context) result) b.localScored :=
  have massAt : ∀ input, SFinite.mass (space result) (Laws.embed .sfin (space result)
      (interpret b.localScored (MemoBlock.localScored_interpretable ready) input)) =
        Real.ENNReal.finite (interpret massValue (Interpretable.of_pure massPure) input) := fun input => by
    rw [scored input, SFinite.mass_scale, SFinite.mass_apply]
    exact congrArg (Real.ENNReal.mul _) (SFinite.ofProbability_univ _) |>.trans (Real.ENNReal.mul_one _)
  (Continuous.Law.integralAnswer (MemoBlock.localScored_interpretable ready)
      (fun input => (Continuous.Law.integral_one (Hom.comp (Laws.embed .sfin (space result))
        (interpret b.localScored (MemoBlock.localScored_interpretable ready))) input).trans (massAt input))
      ⟨⟨massValue, massPure⟩, fun _ => rfl⟩,
    { exhibit := posteriorCode
      ledger := .nil
      holds := ⟨Hom.comp (Laws.embed .sfin (space result))
          (interpret b.localScored (MemoBlock.localScored_interpretable ready)),
        Hom.comp (Laws.embed .prob (space result)) (interpret posteriorCode posteriorI),
        lawDenotation _ (MemoBlock.localScored_interpretable ready),
        fun input => (scored input).trans (congrArg (fun weight => SFinite.scale (space result)
          (weight, Laws.embed .prob (space result) (interpret posteriorCode posteriorI input))) (massAt input).symm),
        ⟨posteriorI, rfl⟩⟩ })

/-- The block's assignment view after the allocation is the collapsed allocation. -/
theorem collapsed_view (posteriorI : Interpretable posterior.exhibit) :
    assignmentView (jointLaw ready allocationI) =
      Hom.comp (Laws.embed .sfin _) (interpret (collapsedSource (allocation := allocation) mass)
        ⟨allocationI, MemoBlock.collapsedBlock_interpretable (Interpretable.of_pure mass.exhibit.executable)⟩) :=
  MemoBlock.memo_joint_marginal ready allocationI _ posteriorI (factorizes ready mass posterior posteriorI)

theorem collapsedSource_interpretable (allocationI : Interpretable allocation) :
    Interpretable (collapsedSource (allocation := allocation) mass) :=
  ⟨allocationI, MemoBlock.collapsedBlock_interpretable (Interpretable.of_pure mass.exhibit.executable)⟩

/-- An answer about the collapsed allocation answers the request pulled back
along the assignment view about a source whose law is the block's after the
allocation. The exhibit and ledger are the answer's. -/
@[macro_inline, trust_claim] def memCollapse
    {request : Request (LawFamily (environment context) (space (Assignment n)))}
    {source : Code context .sfin (.product (Assignment n) (.tensor [n] result))}
    (commutes : Sem (churchLawSubject context .sfin _) source (jointLaw ready allocationI))
    (answer : Answer (churchLawSubject context .sfin (Assignment n)) request
      (collapsedSource (allocation := allocation) mass)) :
    Answer (churchLawSubject context .sfin (.product (Assignment n) (.tensor [n] result)))
      (request.pullback assignmentView) source where
  exhibit := answer.exhibit
  ledger := answer.ledger.append (mass.ledger.append posterior.ledger)
  holds := by
    obtain ⟨posteriorI, _⟩ := posterior.realization
    refine ⟨_, answer.witness, commutes, ?_, answer.realization⟩
    have satisfied := answer.satisfaction
    rw [answer.target_of (lawDenotation _ (collapsedSource_interpretable (mass := mass) (allocationI := allocationI))), ← collapsed_view ready allocationI mass posterior posteriorI] at satisfied
    exact satisfied

/-- An answer about the collapsed allocation answers the same request about a
source that returns only the assignment, when its law is the block's
assignment view after the allocation. -/
@[macro_inline, trust_claim] def memCollapseAssignment
    {request : Request (LawFamily (environment context) (space (Assignment n)))}
    {source : Code context .sfin (Assignment n)}
    (commutes : Sem (churchLawSubject context .sfin _) source (assignmentView (jointLaw ready allocationI)))
    (answer : Answer (churchLawSubject context .sfin (Assignment n)) request
      (collapsedSource (allocation := allocation) mass)) :
    Answer (churchLawSubject context .sfin (Assignment n)) request source where
  exhibit := answer.exhibit
  ledger := answer.ledger.append (mass.ledger.append posterior.ledger)
  holds := by
    obtain ⟨posteriorI, _⟩ := posterior.realization
    refine ⟨_, answer.witness, commutes, ?_, answer.realization⟩
    have satisfied := answer.satisfaction
    rw [answer.target_of (lawDenotation _ (collapsedSource_interpretable (mass := mass) (allocationI := allocationI))), ← collapsed_view ready allocationI mass posterior posteriorI] at satisfied
    exact satisfied

/-- Draw from a weighted sampler of assignments, then posterior entries at the
drawn assignment's keys, keeping the weight. -/
def reconstructSampler (sampler : Code context .prob (.product (Assignment n) .nnreal))
    (draw : Code (.nat :: Assignment n :: context) .prob result) :
    Code context .prob (.product (.product (Assignment n) (.tensor [n] result)) .nnreal) :=
  Phrase.bind (left := .prob) (right := .prob) sampler
    (Phrase.bind (left := .prob) (right := .prob) (.ret (.projectFirst (.var .head)))
      (Phrase.bind (left := .prob) (right := .prob)
        ((MemoBlock.reconstructFinite draw).rename (Renaming.lift (Renaming.weaken _)))
        (.ret (.pair (.var .head) (.projectSecond (.var (.tail (.tail .head))))))))

/-- Binding a law against weighted points of one weight scales the law. -/
theorem bind_weightedLane {space : QSpace} (law : SFinite.Law space) (weight : SFinite.finiteWeightSpace.Carrier) :
    SFinite.bind law (Hom.comp (SFinite.weightedLane space)
        (Space.pair (Hom.identity space) (Hom.constant space _ weight))) =
      SFinite.scale space (Real.ENNReal.finite weight, law) := by
  apply SFinite.Law.ext
  rw [SFinite.scale_val, SFinite.bind_val]
  apply Measure.Measure.ext
  intro set measurable
  rw [Measure.Measure.smul_apply_measurable _ _ @measurable, Measure.Measure.bind_apply _ _ @measurable]
  conv => rhs; rw [← SFinite.bind_unit law]
  rw [SFinite.bind_val, Measure.Measure.bind_apply _ _ @measurable,
    ← Measure.lintegral_smul _ _ ((SFinite.toKernel (SFinite.unit space)).measurable @measurable)]
  apply congrArg (Measure.lintegral law.val)
  funext point
  change (SFinite.weightedPoint space (Real.ENNReal.finite weight, point)).val set = _
  rw [SFinite.weightedPoint_val, Measure.Measure.smul_apply_measurable _ _ @measurable]
  rfl

/-- A weighted sampler of the collapsed allocation, followed by the delivered
posterior's draws at the drawn keys, is a weighted sampler of a source whose
law is the block's after the allocation. -/
@[trust_claim] noncomputable def memReconstruct
    {source : Code context .sfin (.product (Assignment n) (.tensor [n] result))}
    (commutes : Sem (churchLawSubject context .sfin _) source (jointLaw ready allocationI))
    (answer : Answer (churchLawSubject context .sfin (Assignment n))
      (weightedSamplerRequest context (Assignment n)) (collapsedSource (allocation := allocation) mass)) :
    Answer (churchLawSubject context .sfin (.product (Assignment n) (.tensor [n] result)))
      (weightedSamplerRequest context _) source where
  exhibit := reconstructSampler answer.exhibit posterior.exhibit
  ledger := answer.ledger.append (mass.ledger.append posterior.ledger)
  holds := by
    obtain ⟨posteriorI, _⟩ := posterior.realization
    obtain ⟨samplerI, sampled⟩ := answer.realization
    have massI := Interpretable.of_pure mass.exhibit.executable
    have blockI := MemoBlock.reconstructFinite_interpretable ready.firstOrder posteriorI
    have referenceI := MemoBlock.reconstructBlock_interpretable ready posteriorI
    have satisfied := answer.satisfaction
    rw [answer.target_of (lawDenotation _ (collapsedSource_interpretable (mass := mass) (allocationI := allocationI))),
      sampled] at satisfied
    have samplerReady : Interpretable (reconstructSampler answer.exhibit posterior.exhibit) := by
      unfold reconstructSampler
      refine ⟨samplerI, True.intro, blockI.rename _, ?_⟩
      exact ⟨True.intro, True.intro⟩
    refine ⟨_, _, commutes, fun input => ?_, ⟨samplerReady, rfl⟩⟩
    have joint := congrArg (fun law => Laws.embed .sfin _ (law input))
      (MemoBlock.memo_joint_reconstruct ready allocationI massI posteriorI
        (factorizes ready mass posterior posteriorI))
    have reconstructed := interpret_bind_embed (left := .sfin) (right := .sfin)
      (MemoBlock.collapsed allocation mass.exhibit.value) (.lift (MemoBlock.reconstructBlock posterior.exhibit))
      ⟨⟨allocationI, MemoBlock.collapsedBlock_interpretable massI⟩, referenceI⟩ input
    have drawn := interpret_bind_embed (left := .prob) (right := .prob) answer.exhibit _ samplerReady input
    refine Eq.trans ?_ (joint.trans reconstructed).symm
    refine (congrArg (fun law => SFinite.bind law (SFinite.weightedLane _)) drawn).trans
      (Eq.trans ?_ (congrArg (fun law => SFinite.bind law _) (satisfied input)))
    rw [SFinite.bind_assoc, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun lane => ?_
    have inner := interpret_bind_embed (left := .prob) (right := .prob) _ _ samplerReady.2 (lane, input)
    have read := interpret_bind_embed (left := .prob) (right := .prob) _ _ samplerReady.2.2
      (lane.1, (lane, input))
    change SFinite.bind (Laws.embed .prob _ (interpret _ samplerReady.2 (lane, input))) (SFinite.weightedLane _) =
      SFinite.bind (SFinite.scale _ (Real.ENNReal.finite lane.2, SFinite.pure _ lane.1)) _
    refine (congrArg (fun law => SFinite.bind law (SFinite.weightedLane _)) inner).trans ?_
    rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind]
    change SFinite.bind (Laws.embed .prob _ (interpret _ samplerReady.2.2 (lane.1, (lane, input))))
      (SFinite.weightedLane _) = _
    refine (congrArg (fun law => SFinite.bind law (SFinite.weightedLane _)) read).trans ?_
    rw [SFinite.bind_assoc, interpret_rename_at _ blockI
      (target := Assignment n :: .product (Assignment n) .nnreal :: context) _ _ (lane.1, (lane, input)) (lane.1, input)
      (renamed_agreement (Renaming.weaken _) (lane, input) input (fun _ => rfl) lane.1),
      MemoBlock.reconstructFinite_law ready.firstOrder posteriorI,
      ← SFinite.scale_bind, SFinite.pure_bind, ← bind_weightedLane]
    refine SFinite.bind_congr rfl fun entries => ?_
    change SFinite.bind (Laws.embed .prob _ (Laws.unit .prob _ (entries, lane.2))) (SFinite.weightedLane _) = _
    rw [Laws.embed_unit, SFinite.pure_bind]
    rfl

end RePPL.Ag.Templates
