module

public import RePPL.Inference.SMC.Statistic.Bridge
public import RePPL.Inference.SMC.Statistic.Producer

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.Statistic

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Meaning.Fold.Rule RePPL.Ch.Meaning.Space RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Inference.SMC.Forms.Population RePPL.Inference.Core
open RePPL.Ch.Carrier.Space.FirstOrderContext (cons)
open Probability Probability.Measure

namespace Witness

variable {context : Ctx} {row path stat choice label : Ty} {environment : FirstOrderContext context}
  {rowType : FirstOrder row} {pathType : FirstOrder path} {statType : FirstOrder stat}
  {choiceType : FirstOrder choice} {labelType : FirstOrder label}
  {source : SMC.Statistic.Contract.Source context row path label}
  {terms : SMC.Statistic.Contract.Terms context row path stat choice label}
  {rows : Val context (.list row)} {rowsP : Pure rows}
  (witness : SMC.Statistic.Contract.Witness source terms rows rowsP environment rowType pathType
    statType choiceType labelType)

include witness

theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.proposeAt_reading :
    FirstOrderInterpretation
      (FirstOrderContext.cons (.product statType pathType)
        (FirstOrderContext.cons rowType environment))
      choiceType (terms.propose.call SMC.Statistic.Contract.Terms.proposeSite) :=
  witness.proposeI.call _ _ witness.proposeSite_safe

theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.samplerReading :
    FirstOrderInterpretation
      (FirstOrderContext.cons (.product statType pathType)
        (FirstOrderContext.cons rowType environment))
      (.product (.product statType pathType) (.real .nonneg)) (terms.laneSampler source) :=
  witness.proposeAt_reading.bind (FirstOrderInterpretation.ret (by
    have nextP := witness.next_pure
    have weightP := witness.laneWeight_pure
    unfold Core.Pure at nextP weightP ⊢
    simp only [Phrase.admitted, nextP, weightP, Bool.and_self]))

theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.laneReading :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType
        (FirstOrderContext.cons (.product statType pathType) environment))
      (.product statType pathType) (terms.lane source) :=
  (witness.proposeAt_reading.lift.bind
      ((FirstOrderInterpretation.score witness.laneWeight_pure).bind (FirstOrderInterpretation.ret
        ((Phrase.admitted_rename _ _).trans witness.next_pure)).lift)).rename
    Laws.swap _

theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.liftedReading :
    FirstOrderInterpretation environment (.product statType pathType) (terms.lifted source rows) :=
  ⟨Fold.foldM_safe
      (FirstOrderInterpretation.ret (e := environment) (o := .product statType pathType)
        witness.startPair_pure).lift.safe
      witness.laneReading.safe (Safe.of_pure rowsP _)⟩

theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.imageReading :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
      (.product statType pathType) (terms.guardedImage source) :=
  witness.guarded_interpretation.bind (FirstOrderInterpretation.ret witness.imageValue_pure).lift

theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.restrictedReading :
    FirstOrderInterpretation environment pathType (terms.restricted source rows) :=
  ⟨Fold.foldM_safe
      (FirstOrderInterpretation.ret (e := environment) (o := pathType) witness.initialP).lift.safe
      witness.guarded_interpretation.safe (Safe.of_pure rowsP _)⟩

theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.filterReading :
    FirstOrderInterpretation environment pathType (source.filter rows) :=
  ⟨Fold.foldM_safe
      (FirstOrderInterpretation.ret (e := environment) (o := pathType) witness.initialP).lift.safe
      witness.step_interpretation.safe (Safe.of_pure rowsP _)⟩

theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.deliveredReading {count : Nat}
    [NeZero count] :
    FirstOrderInterpretation environment (populationType count (.product statType pathType))
      (Code.foldM (.ret (SMC.Statistic.Producer.carriedStart source terms count))
        (SMC.Prefixes.prefixPopulationStep (terms.laneSampler source)) rows) :=
  ⟨Fold.foldM_safe
      (FirstOrderInterpretation.ret (e := environment)
        (o := populationType count (.product statType pathType))
        (SMC.Statistic.Producer.carriedStart_pure witness)).safe
      (SMC.Prefixes.prefixPopulationStep_firstOrder (environment := environment)
        (rowType := rowType) (stateType := .product statType pathType) (count := count)
        witness.samplerReading).safe
      (Safe.of_pure rowsP _)⟩

end Witness

namespace Lanes.Reading

variable {context : Ctx} {row stat choice report mark : Ty} {count capacity : Nat} [NeZero count]
  {lanes : SMC.Statistic.Genealogy.Lanes count context row stat choice report}
  {environment : FirstOrderContext context} {rowType : FirstOrder row} {statType : FirstOrder stat}
  {choiceType : FirstOrder choice} {reportType : FirstOrder report}
  (reading : lanes.Reading environment rowType statType choiceType reportType)

include reading

theorem _root_.RePPL.Inference.SMC.Statistic.Genealogy.Lanes.Reading.coreReading
    {items : Val context (.list row)} (itemsP : Pure items) :
    FirstOrderInterpretation environment
      (SMC.Statistic.Genealogy.Lanes.coreType count statType reportType) (lanes.core items) := by
  have startP := reading.startP
  have unitP := reading.unitP
  have initialP : Pure (lanes.initial (count := count)) := by
    unfold Core.Pure at startP unitP ⊢
    simp only [SMC.Statistic.Genealogy.Lanes.initial, Phrase.admitted, Phrase.weaken,
      Phrase.admitted_rename, startP, unitP, Ty.total, Bool.and_self]
  exact ⟨Fold.foldM_safe
      (FirstOrderInterpretation.ret (e := environment)
        (o := SMC.Statistic.Genealogy.Lanes.coreType count statType reportType) initialP).safe
      reading.coreStep_meaning.safe (Safe.of_pure itemsP _)⟩

theorem _root_.RePPL.Inference.SMC.Statistic.Genealogy.Lanes.Reading.storedReading
    (markType : FirstOrder mark)
    {recording : SMC.Statistic.Genealogy.Recording capacity context row stat choice mark}
    (recordingReading : recording.Reading) {items : Val context (.list row)} (itemsP : Pure items) :
    FirstOrderInterpretation environment
      (SMC.Statistic.Genealogy.Lanes.storedType count capacity statType reportType markType)
      (lanes.stored recording items) :=
  ⟨Fold.foldM_safe
      (FirstOrderInterpretation.ret (e := environment)
        (o := SMC.Statistic.Genealogy.Lanes.storedType count capacity statType reportType markType)
        (SMC.Statistic.Producer.storedInitial_pure (reading := reading) recordingReading)).safe
      (reading.storedStep_meaning markType recordingReading).safe (Safe.of_pure itemsP _)⟩

end Lanes.Reading

end RePPL.Inference.SMC.Statistic
