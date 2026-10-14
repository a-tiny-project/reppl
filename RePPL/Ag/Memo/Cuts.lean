import RePPL.Ag.Derive
import RePPL.Ag.Memo.ReadView
import Trust.Claim

set_option autoImplicit false

/-! # The memo cuts

`Templates.foldSeparate` answers a request about a fold source from an answer
about its separated target, and `Templates.tableReadView` answers one about the
separated target from an answer about its read view's program. `cut_with`
computes each view from the source by `rfl` on its recognizer, `separate?` or
`singleRead?`, and runs `derive` on each interpretation the cut reads. What
`derive` cannot discharge stays open under its binder's name, and the answer
about the target is the caller's.
-/

namespace RePPL.Ag.Templates

open Problib.QuasiBorel
open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ag.Memo

variable {context : Ctx} {table choice value element state observed : Ty}
  {request : Request (LawFamily (environment context) (space observed))}
  {block : Code context .prob table} {initial : Code (table :: context) .sfin state}
  {choose : Code (element :: state :: table :: context) .sfin choice}
  {read : Val (choice :: element :: state :: table :: context) value}
  {weight : Val (value :: choice :: element :: state :: table :: context) .nnreal}
  {update : Val (.unit :: value :: choice :: element :: state :: table :: context) state}
  {ys : Val (table :: context) (.list element)} {observe : Val (state :: table :: context) observed}

/-- The view `separate?` derives, with its derivation. `cut_with` computes it
from the source by `rfl`, so a caller never restates it. -/
abbrev SeparatedView (initial : Code (table :: context) .sfin state)
    (choose : Code (element :: state :: table :: context) .sfin choice)
    (update : Val (.unit :: value :: choice :: element :: state :: table :: context) state)
    (ys : Val (table :: context) (.list element)) :=
  {parts : Separated context choice element state // separate? initial choose update ys = .ok parts}

/-- The readiness a separation reads, from its parts' interpretations. -/
theorem SeparatedView.ready {parts : SeparatedView initial choose update ys}
    (blockI : Interpretable block) (startI : Interpretable parts.1.start)
    (chooseI : Interpretable parts.1.recorder.choose) (updateI : Interpretable parts.1.recorder.update)
    (listI : Interpretable parts.1.list) (observeI : Interpretable observe)
    (readI : Interpretable read) (weightI : Interpretable weight) :
    TableReady block parts.1.start parts.1.recorder (weight.subst (valueImages read)) observe parts.1.list :=
  { block := blockI, start := startI, recorder := ⟨chooseI, updateI⟩
    weight := weightI.subst _ (valueImages_interpretable readI), observe := observeI, ys := listI }

/-- An answer about the separated target, which draws the table after the
fold, answers the same request about the fold source. `parts` is computed from
the source: its `rfl` closes when `separate?` accepts the source, and otherwise
the binder stays open with the refusal. `derive` discharges each
interpretation it can; one it cannot stays open under its name. -/
@[macro_inline, trust_claim] def foldSeparate
    (parts : SeparatedView initial choose update ys := by exact ⟨_, rfl⟩)
    (blockI : Interpretable block := by derive) (startI : Interpretable parts.1.start := by derive)
    (chooseI : Interpretable parts.1.recorder.choose := by derive)
    (updateI : Interpretable parts.1.recorder.update := by derive)
    (listI : Interpretable parts.1.list := by derive) (observeI : Interpretable observe := by derive)
    (readI : Interpretable read := by derive) (weightI : Interpretable weight := by derive)
    (answer : Answer (churchLawSubject context .sfin observed) request
      (tableTarget block parts.1.start parts.1.recorder (weight.subst (valueImages read)) observe
        parts.1.list)) :
    Answer (churchLawSubject context .sfin observed) request
      (foldSource block initial (foldStep choose read weight update) ys observe) where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := answer.holds.elim fun target held => held.elim fun witness held =>
    let ready := SeparatedView.ready blockI startI chooseI updateI listI observeI readI weightI
    ⟨target, witness,
      ⟨foldSource_interpretable parts.2 ready readI weightI, held.1.elim fun _ denotes =>
        denotes.trans (congrArg (Hom.comp _) (Hom.ext fun input =>
          (interpret_foldSource_separate parts.2 ready readI weightI _ input).symm))⟩,
      held.2⟩

@[trust_claim] theorem foldSeparate_exhibit (parts : SeparatedView initial choose update ys)
    (blockI : Interpretable block) (startI : Interpretable parts.1.start)
    (chooseI : Interpretable parts.1.recorder.choose) (updateI : Interpretable parts.1.recorder.update)
    (listI : Interpretable parts.1.list) (observeI : Interpretable observe)
    (readI : Interpretable read) (weightI : Interpretable weight)
    (answer : Answer (churchLawSubject context .sfin observed) request
      (tableTarget block parts.1.start parts.1.recorder (weight.subst (valueImages read)) observe
        parts.1.list)) :
    (foldSeparate parts blockI startI chooseI updateI listI observeI readI weightI answer).exhibit =
      answer.exhibit := rfl

@[trust_claim] theorem foldSeparate_ledger (parts : SeparatedView initial choose update ys)
    (blockI : Interpretable block) (startI : Interpretable parts.1.start)
    (chooseI : Interpretable parts.1.recorder.choose) (updateI : Interpretable parts.1.recorder.update)
    (listI : Interpretable parts.1.list) (observeI : Interpretable observe)
    (readI : Interpretable read) (weightI : Interpretable weight)
    (answer : Answer (churchLawSubject context .sfin observed) request
      (tableTarget block parts.1.start parts.1.recorder (weight.subst (valueImages read)) observe
        parts.1.list)) :
    (foldSeparate parts blockI startI chooseI updateI listI observeI readI weightI answer).ledger =
      answer.ledger := rfl

end RePPL.Ag.Templates

namespace RePPL.Ag.Templates

open Problib.QuasiBorel
open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ag.Memo

variable {context : Ctx} {element state choice key value observed : Ty}
  {request : Request (LawFamily (environment context) (space observed))}
  {block : Code context .prob (.arrow key value)} {start : Code context .sfin state}
  {r : Recorder context element state choice}
  {at_ : Val (choice :: element :: state :: .arrow key value :: context) key}
  {weight : Val (value :: choice :: element :: state :: .arrow key value :: context) .nnreal}
  {observe : Val (state :: .arrow key value :: context) observed} {ys : Val context (.list element)}

/-- The view `singleRead?` derives, with its derivation. `cut_with` computes
it from the step by `rfl`. -/
abbrev SingleReadView (at_ : Val (choice :: element :: state :: .arrow key value :: context) key)
    (weight : Val (value :: choice :: element :: state :: .arrow key value :: context) .nnreal) :=
  {parts : SingleRead context element state choice key value // singleRead? at_ weight = .ok parts}

/-- The readiness the read view's law reads, from its parts' interpretations. -/
theorem SingleReadView.ready (blockI : Interpretable block) (startI : Interpretable start)
    (chooseI : Interpretable r.choose) (updateI : Interpretable r.update) (observeI : Interpretable observe)
    (listI : Interpretable ys) (atI : Interpretable at_) (weightI : Interpretable weight) :
    TableReady block start r (weight.subst (valueImages (tableRead at_))) observe ys :=
  { block := blockI, start := startI, recorder := ⟨chooseI, updateI⟩
    weight := weightI.subst _ (valueImages_interpretable (tableRead_interpretable atI))
    observe := observeI, ys := listI }

/-- An answer about the read view's program, whose atoms are the separated
fold's record, answers the same request about the separated target. `parts` is
computed from the step: its `rfl` closes when `singleRead?` accepts the step,
and otherwise the binder stays open with the refusal. `derive` discharges each
interpretation it can; one it cannot stays open under its name. -/
@[macro_inline, trust_claim] def tableReadView (parts : SingleReadView at_ weight := by exact ⟨_, rfl⟩)
    (blockI : Interpretable block := by derive) (startI : Interpretable start := by derive)
    (chooseI : Interpretable r.choose := by derive) (updateI : Interpretable r.update := by derive)
    (observeI : Interpretable observe := by derive) (listI : Interpretable ys := by derive)
    (atI : Interpretable at_ := by derive) (weightI : Interpretable weight := by derive)
    (belowI : Interpretable parts.1.below := by derive) (scoredI : Interpretable parts.1.scored := by derive)
    (answer : Answer (churchLawSubject context .sfin observed) request
      (parts.1.reads.view.program (foldM (Recorder.traceInitial start) r.traceStep ys) block
        (observe.subst (StepReads.observeAt (element := element) (choice := choice))))) :
    Answer (churchLawSubject context .sfin observed) request
      (tableTarget block start r (weight.subst (valueImages (tableRead at_))) observe ys) where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := answer.holds.elim fun target held => held.elim fun witness held =>
    let ready := SingleReadView.ready blockI startI chooseI updateI observeI listI atI weightI
    ⟨target, witness,
      ⟨ready.target, held.1.elim fun _ denotes =>
        denotes.trans (congrArg (Hom.comp _) (Hom.ext fun input =>
          (interpret_tableTarget_view parts.2 ready atI weightI ⟨belowI, scoredI⟩ input).symm))⟩,
      held.2⟩

@[trust_claim] theorem tableReadView_exhibit (parts : SingleReadView at_ weight)
    (blockI : Interpretable block) (startI : Interpretable start) (chooseI : Interpretable r.choose)
    (updateI : Interpretable r.update) (observeI : Interpretable observe) (listI : Interpretable ys)
    (atI : Interpretable at_) (weightI : Interpretable weight) (belowI : Interpretable parts.1.below)
    (scoredI : Interpretable parts.1.scored)
    (answer : Answer (churchLawSubject context .sfin observed) request
      (parts.1.reads.view.program (foldM (Recorder.traceInitial start) r.traceStep ys) block
        (observe.subst (StepReads.observeAt (element := element) (choice := choice))))) :
    (tableReadView parts blockI startI chooseI updateI observeI listI atI weightI belowI scoredI
      answer).exhibit = answer.exhibit := rfl

@[trust_claim] theorem tableReadView_ledger (parts : SingleReadView at_ weight)
    (blockI : Interpretable block) (startI : Interpretable start) (chooseI : Interpretable r.choose)
    (updateI : Interpretable r.update) (observeI : Interpretable observe) (listI : Interpretable ys)
    (atI : Interpretable at_) (weightI : Interpretable weight) (belowI : Interpretable parts.1.below)
    (scoredI : Interpretable parts.1.scored)
    (answer : Answer (churchLawSubject context .sfin observed) request
      (parts.1.reads.view.program (foldM (Recorder.traceInitial start) r.traceStep ys) block
        (observe.subst (StepReads.observeAt (element := element) (choice := choice))))) :
    (tableReadView parts blockI startI chooseI updateI observeI listI atI weightI belowI scoredI
      answer).ledger = answer.ledger := rfl

end RePPL.Ag.Templates
