module

public import RePPL.Inference.SMC.Statistic.Readings
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Core.Agreement
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Statistic.Capability

open Probability Probability.Measure
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Surface.Derived.Fold Inference.Exact.Plan Inference.SMC.Forms.Population RePPL.Inference.SMC.Statistic.Producer

variable {context : Ctx} {row path carriedStat stat choice label report mark : Ty}
  {count capacity : Nat} [NeZero count] {environment : FirstOrderContext context}
  {rowType : FirstOrder row} {pathType : FirstOrder path} {carriedStatType : FirstOrder carriedStat}
  {statType : FirstOrder stat} {choiceType : FirstOrder choice} {labelType : FirstOrder label}
  {reportType : FirstOrder report} {markType : FirstOrder mark}
  {source : Contract.Source context row path label}
  {terms : Contract.Terms context row path carriedStat choice label}
  {rows : Val context (.list row)} {rowsP : Pure rows}
  {lanes : Genealogy.Lanes count context row stat choice report}
  {recording : Genealogy.Recording capacity context row stat choice mark}
  {witness : Contract.Witness source terms rows rowsP environment rowType pathType carriedStatType
    choiceType labelType}
  {reading : lanes.Reading environment rowType statType choiceType reportType}
  (sim : Simulation witness reading recording markType)
  (laws : History.Laws recording.access source rows rowsP)
  (coreI : FirstOrderInterpretation environment (Genealogy.Lanes.coreType count statType reportType)
    (lanes.core rows))

noncomputable def storedFamily :
    Core.Request.Interface (Kernel environment.space
      (populationType count (.product carriedStatType pathType)).space) where
  Exhibit := Code context .prob (Genealogy.StoredState count capacity stat report mark)
  realizes program carried :=
    ∃ meaning : FirstOrderInterpretation environment
        (Genealogy.Lanes.storedType count capacity statType reportType markType) program,
      ∀ ρ,
        (meaning.kernel ρ).map Prod.fst (Space.first_measurable _ _) = coreI.kernel ρ ∧
          (meaning.kernel ρ).map
              (sim.carriedOf laws
                (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ)
              (sim.carriedOf_measurable laws _ ρ) = carried ρ

noncomputable abbrev StoredHistoryAnswer
    (target : Code context .prob (populationTy count (.product carriedStat path))) :=
  Core.Answer
    (Core.Law.churchLawSubject context .prob (populationTy count (.product carriedStat path)))
    ((sampleRequest (storedFamily sim laws coreI)).pullback (familyView environment.space
      environment (populationType count (.product carriedStatType pathType)) (fun ρ => ρ)
      (MeasurableMap.identity _)))
    target

@[macro_inline, trust_claim] def suppliedStoredHistory
    {target : Code context .prob (populationTy count (.product carriedStat path))}
    (targetI : FirstOrderInterpretation environment
      (populationType count (.product carriedStatType pathType)) target)
    (program : Code context .prob (Genealogy.StoredState count capacity stat report mark))
    (meaning : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType) program)
    (forgets : ∀ ρ, (meaning.kernel ρ).map Prod.fst (Space.first_measurable _ _) = coreI.kernel ρ)
    (carried : ∀ ρ,
      (meaning.kernel ρ).map
          (sim.carriedOf laws
            (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ)
          (sim.carriedOf_measurable laws _ ρ) = targetI.kernel ρ) :
    StoredHistoryAnswer sim laws coreI target where
  exhibit := program
  holds := by
    refine ⟨_, targetI.kernel, Core.Law.lawDenotation target targetI.safe, ?_, meaning, ?_⟩
    · change targetI.kernel = familyView _ _ _ _ _ _ ∧ _
      rw [familyView_meaning environment.space environment
          (populationType count (.product carriedStatType pathType)) (fun ρ => ρ)
          (MeasurableMap.identity _) targetI,
        Kernel.precomp_id]
      exact ⟨rfl, targetI.kernel_isProbability⟩
    · exact fun ρ => ⟨forgets ρ, carried ρ⟩

@[macro_inline, trust_claim] def storedHistory (recordingReading : recording.Reading)
    (samplerI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product carriedStatType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product carriedStatType pathType) (.real .nonneg)) (terms.laneSampler source))
    (deliveredI : FirstOrderInterpretation environment
      (populationType count (.product carriedStatType pathType))
      (Code.foldM (.ret (carriedStart source terms count))
        (Prefixes.prefixPopulationStep (terms.laneSampler source)) rows)) :
    StoredHistoryAnswer sim laws coreI
      (Code.foldM (.ret (carriedStart source terms count))
        (Prefixes.prefixPopulationStep (terms.laneSampler source)) rows) :=
  suppliedStoredHistory sim laws coreI deliveredI (lanes.stored recording rows)
    (reading.storedReading markType recordingReading rowsP)
    (reading.stored_forgets markType recordingReading rowsP _ coreI)
    (sim.stored_carried laws recordingReading samplerI _ deliveredI)

namespace StoredHistoryAnswer

variable {sim laws coreI}
  {target : Code context .prob (populationTy count (.product carriedStat path))}

@[trust_claim] theorem readouts (answer : StoredHistoryAnswer sim laws coreI target)
    (meaning : FirstOrderInterpretation environment
      (Genealogy.Lanes.storedType count capacity statType reportType markType) answer.exhibit)
    (targetI : FirstOrderInterpretation environment
      (populationType count (.product carriedStatType pathType)) target)
    (ρ : Env base context) :
    (meaning.kernel ρ).map Prod.fst (Space.first_measurable _ _) = coreI.kernel ρ ∧
      (meaning.kernel ρ).map
          (sim.carriedOf laws
            (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ρ)
          (sim.carriedOf_measurable laws _ ρ) = targetI.kernel ρ := by
  obtain ⟨chosen, reads⟩ := answer.realization
  have satisfied := answer.satisfaction.1
  rw [answer.target_of (Core.Law.lawDenotation target targetI.safe),
    familyView_meaning environment.space environment
      (populationType count (.product carriedStatType pathType)) (fun ρ => ρ)
      (MeasurableMap.identity _) targetI,
    Kernel.precomp_id] at satisfied
  exact satisfied ▸ reads ρ

end StoredHistoryAnswer

inductive StoredHistoryReport
    (target : Code context .prob (populationTy count (.product carriedStat path))) :
    (Σ scope : Ctx, Σ result, Code scope .prob result) → Type where
  | certified (answer : StoredHistoryAnswer sim laws coreI target) :
      StoredHistoryReport target ⟨context, _, answer.exhibit⟩
  | missingCertificate (delivered : Σ scope : Ctx, Σ result, Code scope .prob result) :
      StoredHistoryReport target delivered

@[macro_inline] def StoredHistoryReport.hasCertificate
    {target : Code context .prob (populationTy count (.product carriedStat path))}
    {delivered : Σ scope : Ctx, Σ result, Code scope .prob result} :
    StoredHistoryReport sim laws coreI target delivered → Bool
  | .certified _ => true
  | .missingCertificate _ => false

@[macro_inline] def reportStoredHistory
    {target : Code context .prob (populationTy count (.product carriedStat path))}
    (delivered : Σ scope : Ctx, Σ result, Code scope .prob result)
    (certificate : Option {answer : StoredHistoryAnswer sim laws coreI target //
      (⟨context, _, answer.exhibit⟩ : Σ scope : Ctx, Σ result, Code scope .prob result) = delivered}) :
    StoredHistoryReport sim laws coreI target delivered :=
  match certificate with
  | none => .missingCertificate delivered
  | some ⟨answer, same⟩ => same ▸ .certified answer

end RePPL.Inference.SMC.Statistic.Capability
