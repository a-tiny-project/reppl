module

public import RePPL.Inference.MCMC.Labels
public import RePPL.Ch.Meaning.Fold.Slot

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Slot

section Keep

open Probability Probability.QuasiBorel
open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open RePPL.Ch.Meaning.FirstOrder.List (decode encode decode_encode encode_decode)
open RePPL.Ch.Meaning.Fold.Hoist (Drawn)
open RePPL.Ch.Meaning.Fold.Conditional (Others conditionalThen)
open RePPL.Ch.Meaning.Fold.Appends (Rows)
open RePPL.Ch.Meaning.Fold.Slot (Starts Turns Tells conditionalThen_view)
open RePPL.Inference.MCMC.Labels (keepFrom keepFrom_safe keepFrom_apply keep_front keep_later)

variable {context : Ctx} {left right : Grade} {element item tables state : Ty}
  {front middle later : Val context (.list element)}

theorem keptThen (view : (space state).Carrier → List (space item).Carrier)
    {sourceGrade finishGrade : Grade} {result : Ty} {source : Code context sourceGrade tables}
    {initial : Code (tables :: context) (Grade.join left right) state}
    {draw : Code (element :: context) left item}
    {body : Code (item :: element :: state :: tables :: context) right state}
    {finish : Code (state :: tables :: context) finishGrade result}
    {back : Val (result :: context) (.list item)}
    (sourceSafe : Safe source Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) (finishSafe : Safe finish Measure.Set.univ)
    (backSafe : Safe back Measure.Set.univ) (starts : Starts view initial initialSafe)
    (turns : Turns view (.tail (.tail .head)) .head body bodySafe)
    (tells : Tells view finish finishSafe back backSafe)
    (keepSafe : Safe (keepFrom back front middle later) Measure.Set.univ)
    (safe : Safe (conditionalThen source initial draw body middle finish) Measure.Set.univ)
    (input : (environment context).Carrier) (value : (space (Others element item)).Carrier)
    (rows : Rows front later frontSafe laterSafe input value) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed
        (Grade.join sourceGrade (Grade.join (Grade.join left right) finishGrade)) (space result)
        (meaning (conditionalThen source initial draw body middle finish) safe (value, input)))
      fun point => meaning (keepFrom back front middle later) keepSafe (point, input) = value := by
  obtain ⟨frontRows, laterRows⟩ := rows
  apply SFinite.concentrated_mono
    (conditionalThen_view view sourceSafe initialSafe drawSafe bodySafe middleSafe finishSafe
      backSafe starts turns tells safe value input)
  intro point found
  obtain ⟨between, middleRows, labelled⟩ := found
  rw [keepFrom_apply backSafe frontSafe middleSafe laterSafe keepSafe point input, labelled,
    ← frontRows, ← laterRows, ← middleRows]
  have firstSame :=
    (congrArg (encode (element := Drawn element item))
      (keep_front (decode value.1) between (decode value.2))).trans (encode_decode value.1)
  have secondSame :=
    (congrArg (encode (element := Drawn element item))
      (keep_later (decode value.1) between (decode value.2))).trans (encode_decode value.2)
  exact congr (congrArg Prod.mk firstSame) secondSame

end Keep

section Rule

open Probability Probability.QuasiBorel Probability.Measure
open RePPL
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Syntax Ch.Carrier.Space Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open RePPL.Ch.Meaning.Fold.Writes (Skip)
open RePPL.Ch.Meaning.Fold.Conditional (Others others_safe conditional conditionalThen)
open RePPL.Ch.Meaning.Fold.Appends (Appends Reads Rows others_rows)
open RePPL.Ch.Meaning.Fold.Slot (Starts Turns Tells starts_nil turns_appends tells_unit
  tells_reads)
open RePPL.Ch.Surface.Derived.Fold (unit)
open RePPL.Inference.MCMC.Invariant.Law (invariantAt)
open RePPL.Inference.Weighted.Law (extendEncoding)
open RePPL.Inference.MCMC.Plate (invariantSiteThen withoutReturn conditionalWithReturn fold_safe
  returning_safe)
open RePPL.Inference.MCMC.Labels (keepFrom keepFrom_safe)

variable {context : Ctx} {X : Core.Law.QSpace.{0}} {encode : Hom X (environment context)}
  {element item tables state : Ty}

@[macro_inline] def invariantSlotThen {sourceGrade finishGrade : Grade} {result : Ty}
    {source : Code context sourceGrade tables}
    {initial : Code (tables :: context) .sfin state}
    {draw : Code (element :: context) .prob item}
    {body : Code (item :: element :: state :: tables :: context) .sfin state}
    {front middle later : Val context (.list element)}
    {drawn : Code (element :: state :: tables :: context) .prob item}
    {inside : Code (element :: tables :: context) .prob item}
    {rows : Val (tables :: context) (.list element)}
    {finish : Code (state :: tables :: context) finishGrade result}
    {back : Val (result :: context) (.list item)}
    (view : (space state).Carrier → List (space item).Carrier)
    (readsState : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (sourceSafe : Safe source Measure.Set.univ := by safe)
    (initialSafe : Safe initial Measure.Set.univ := by safe)
    (drawSafe : Safe draw Measure.Set.univ := by safe)
    (bodySafe : Safe body Measure.Set.univ := by safe)
    (frontSafe : Safe front Measure.Set.univ := by safe)
    (middleSafe : Safe middle Measure.Set.univ := by safe)
    (laterSafe : Safe later Measure.Set.univ := by safe)
    (finishSafe : Safe finish Measure.Set.univ := by safe)
    (backSafe : Safe back Measure.Set.univ := by safe)
    (rowsSafe : Safe rows Measure.Set.univ := by safe)
    (splits : ∀ (table : (space tables).Carrier) (input : (Space.Types.environment context).Carrier),
      FirstOrder.List.decode (meaning rows rowsSafe (table, input)) =
        FirstOrder.List.decode (meaning front frontSafe input) ++
            FirstOrder.List.decode (meaning middle middleSafe input) ++
          FirstOrder.List.decode (meaning later laterSafe input))
    (starts : Starts view initial initialSafe)
    (turns : Turns view (.tail (.tail .head)) .head body bodySafe)
    (tells : Tells view finish finishSafe back backSafe)
    (safe : Safe
      (Phrase.bind source
        (Phrase.bind (Code.foldM initial (Phrase.bind drawn body) rows) finish))
      Measure.Set.univ :=
        Safe.bind sourceSafe
          (Safe.bind (fold_safe readsState readsTables initialSafe drawSafe bodySafe rowsSafe)
            finishSafe))
    (next : Core.Law.LawAnswer
      (invariantAt (extendEncoding (Others element item) encode) result)
      (conditionalThen (left := .prob) (right := .sfin) source initial draw body middle finish)) :
    Core.Law.LawAnswer (invariantAt encode result)
      (Phrase.bind source
        (Phrase.bind (Code.foldM initial (Phrase.bind drawn body) rows) finish)) :=
  invariantSiteThen readsState readsTables (keepFrom back front middle later)
    sourceSafe initialSafe drawSafe bodySafe frontSafe middleSafe laterSafe finishSafe
    (keepFrom_safe backSafe frontSafe middleSafe laterSafe) rowsSafe splits safe next
    (Rows front later frontSafe laterSafe)
    (fun input => others_rows (right := .sfin) drawSafe frontSafe laterSafe
      (others_safe drawSafe frontSafe laterSafe) input)
    (fun conditionalSafe input value rows =>
      keptThen (left := .prob) (right := .sfin) view sourceSafe initialSafe drawSafe bodySafe
        frontSafe middleSafe laterSafe finishSafe backSafe starts turns tells
        (keepFrom_safe backSafe frontSafe middleSafe laterSafe) conditionalSafe input value rows)

@[macro_inline] def invariantSlot {sourceGrade : Grade}
    {source : Code context sourceGrade tables}
    {initial : Code (tables :: context) .sfin state}
    {draw : Code (element :: context) .prob item}
    {body : Code (item :: element :: state :: tables :: context) .sfin state}
    {front middle later : Val context (.list element)}
    {drawn : Code (element :: state :: tables :: context) .prob item}
    {inside : Code (element :: tables :: context) .prob item}
    {rows : Val (tables :: context) (.list element)}
    (view : (space state).Carrier → List (space item).Carrier)
    (labels : Val (state :: context) (.list item))
    (readsState : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (sourceSafe : Safe source Measure.Set.univ := by safe)
    (initialSafe : Safe initial Measure.Set.univ := by safe)
    (drawSafe : Safe draw Measure.Set.univ := by safe)
    (bodySafe : Safe body Measure.Set.univ := by safe)
    (frontSafe : Safe front Measure.Set.univ := by safe)
    (middleSafe : Safe middle Measure.Set.univ := by safe)
    (laterSafe : Safe later Measure.Set.univ := by safe)
    (labelsSafe : Safe labels Measure.Set.univ := by safe)
    (rowsSafe : Safe rows Measure.Set.univ := by safe)
    (splits : ∀ (table : (space tables).Carrier) (input : (Space.Types.environment context).Carrier),
      FirstOrder.List.decode (meaning rows rowsSafe (table, input)) =
        FirstOrder.List.decode (meaning front frontSafe input) ++
            FirstOrder.List.decode (meaning middle middleSafe input) ++
          FirstOrder.List.decode (meaning later laterSafe input))
    (starts : Starts view initial initialSafe)
    (turns : Turns view (.tail (.tail .head)) .head body bodySafe)
    (shows : ∀ (point : (space state).Carrier)
      (input : (Space.Types.environment context).Carrier),
      FirstOrder.List.decode (meaning labels labelsSafe (point, input)) = view point)
    (safe : Safe (Phrase.bind source (Code.foldM initial (Phrase.bind drawn body) rows))
      Measure.Set.univ :=
        Safe.bind sourceSafe
          (fold_safe readsState readsTables initialSafe drawSafe bodySafe rowsSafe))
    (next : Core.Law.LawAnswer
      (invariantAt (extendEncoding (Others element item) encode) state)
      (conditional (left := .prob) (right := .sfin) source initial draw body middle)) :
    Core.Law.LawAnswer (invariantAt encode state)
      (Phrase.bind source (Code.foldM initial (Phrase.bind drawn body) rows)) :=
  withoutReturn sourceSafe
    (fold_safe readsState readsTables initialSafe drawSafe bodySafe rowsSafe) safe
    (invariantSlotThen (finish := unit (grade := .sfin) (.var .head)) (back := labels) view
      readsState readsTables sourceSafe initialSafe drawSafe bodySafe frontSafe
      middleSafe laterSafe (Ch.Meaning.Fold.Rule.Fold.unit_safe (Safe.var _)) labelsSafe rowsSafe
      splits starts turns
      (tells_unit (finishGrade := .sfin) view (Safe.var _) labelsSafe
        (Ch.Meaning.Fold.Rule.Fold.unit_safe (Safe.var _))
        (fun held table input =>
          (congrArg
            (fun told : (space state).Carrier =>
              FirstOrder.List.decode (meaning labels labelsSafe (told, input)))
            ((Safe.Values.var_apply (context := state :: tables :: context) Var.head (Safe.var _)
              (held, table, input)).trans rfl)).trans (shows held input)))
      (returning_safe readsState readsTables sourceSafe initialSafe drawSafe bodySafe rowsSafe)
      (conditionalWithReturn sourceSafe initialSafe drawSafe bodySafe middleSafe next))

/-- **One block of sites of a plate that collects its labels.** A plate whose
turn draws a label and appends exactly that label has an invariant kernel for
the sites `middle` from one for its conditional program: `invariantSlot` at
the state that is the list of labels. The rows are any list that is `front`,
`middle` and `later` in order, and the bind before the plate has any grade. -/
@[macro_inline] def invariantLabels {sourceGrade : Grade}
    {source : Code context sourceGrade tables}
    {draw : Code (element :: context) .prob item}
    {body : Code (item :: element :: .list item :: tables :: context) .sfin (.list item)}
    {front middle later : Val context (.list element)}
    {drawn : Code (element :: .list item :: tables :: context) .prob item}
    {inside : Code (element :: tables :: context) .prob item}
    {rows : Val (tables :: context) (.list element)}
    (readsState : PartialRenaming.renameOption drawn
      ((Skip.drop (.list item)).lift element).reading = some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (sourceSafe : Safe source Measure.Set.univ := by safe)
    (drawSafe : Safe draw Measure.Set.univ := by safe)
    (bodySafe : Safe body Measure.Set.univ := by safe)
    (frontSafe : Safe front Measure.Set.univ := by safe)
    (middleSafe : Safe middle Measure.Set.univ := by safe)
    (laterSafe : Safe later Measure.Set.univ := by safe)
    (rowsSafe : Safe rows Measure.Set.univ := by safe)
    (splits : ∀ (table : (space tables).Carrier) (input : (Space.Types.environment context).Carrier),
      FirstOrder.List.decode (meaning rows rowsSafe (table, input)) =
        FirstOrder.List.decode (meaning front frontSafe input) ++
            FirstOrder.List.decode (meaning middle middleSafe input) ++
          FirstOrder.List.decode (meaning later laterSafe input))
    (bodyAppends : Appends (.tail (.tail .head)) .head body bodySafe)
    (safe : Safe
      (Phrase.bind source
        (Code.foldM (unit (grade := .sfin) .listNil) (Phrase.bind drawn body) rows))
      Measure.Set.univ :=
        Safe.bind sourceSafe
          (fold_safe readsState readsTables (Ch.Meaning.Fold.Rule.Fold.unit_safe Safe.listNil)
            drawSafe bodySafe rowsSafe))
    (next : Core.Law.LawAnswer
      (invariantAt (extendEncoding (Others element item) encode) (.list item))
      (conditional (left := .prob) (right := .sfin) source (unit (grade := .sfin) .listNil) draw
        body middle)) :
    Core.Law.LawAnswer (invariantAt encode (.list item))
      (Phrase.bind source
        (Code.foldM (unit (grade := .sfin) .listNil) (Phrase.bind drawn body) rows)) :=
  invariantSlot
    (FirstOrder.List.decode : (space (.list item)).Carrier → List (space item).Carrier)
    (Phrase.var .head) readsState readsTables sourceSafe
    (Ch.Meaning.Fold.Rule.Fold.unit_safe Safe.listNil) drawSafe bodySafe frontSafe middleSafe
    laterSafe (Safe.var _) rowsSafe splits (starts_nil _) (turns_appends bodyAppends)
    (fun point input =>
      congrArg FirstOrder.List.decode
        ((Safe.Values.var_apply (context := .list item :: context) Var.head (Safe.var _)
          (point, input)).trans rfl))
    safe next

/-- **One block of sites of a plate that collects its labels and returns more
than them.** `invariantLabels` for a model that goes on after its loop. The
continuation's result must tell the labels through a value `back` (`Reads`):
`invariantSlotThen` at the state that is the list of labels. -/
@[macro_inline] def invariantLabelsThen {sourceGrade finishGrade : Grade} {result : Ty}
    {source : Code context sourceGrade tables}
    {draw : Code (element :: context) .prob item}
    {body : Code (item :: element :: .list item :: tables :: context) .sfin (.list item)}
    {front middle later : Val context (.list element)}
    {drawn : Code (element :: .list item :: tables :: context) .prob item}
    {inside : Code (element :: tables :: context) .prob item}
    {rows : Val (tables :: context) (.list element)}
    {finish : Code (.list item :: tables :: context) finishGrade result}
    {back : Val (result :: context) (.list item)}
    (readsState : PartialRenaming.renameOption drawn
      ((Skip.drop (.list item)).lift element).reading = some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (sourceSafe : Safe source Measure.Set.univ := by safe)
    (drawSafe : Safe draw Measure.Set.univ := by safe)
    (bodySafe : Safe body Measure.Set.univ := by safe)
    (frontSafe : Safe front Measure.Set.univ := by safe)
    (middleSafe : Safe middle Measure.Set.univ := by safe)
    (laterSafe : Safe later Measure.Set.univ := by safe)
    (finishSafe : Safe finish Measure.Set.univ := by safe)
    (backSafe : Safe back Measure.Set.univ := by safe)
    (rowsSafe : Safe rows Measure.Set.univ := by safe)
    (splits : ∀ (table : (space tables).Carrier) (input : (Space.Types.environment context).Carrier),
      FirstOrder.List.decode (meaning rows rowsSafe (table, input)) =
        FirstOrder.List.decode (meaning front frontSafe input) ++
            FirstOrder.List.decode (meaning middle middleSafe input) ++
          FirstOrder.List.decode (meaning later laterSafe input))
    (bodyAppends : Appends (.tail (.tail .head)) .head body bodySafe)
    (reads : Reads finish finishSafe back backSafe)
    (safe : Safe
      (Phrase.bind source
        (Phrase.bind
          (Code.foldM (unit (grade := .sfin) .listNil) (Phrase.bind drawn body) rows) finish))
      Measure.Set.univ :=
        Safe.bind sourceSafe
          (Safe.bind
            (fold_safe readsState readsTables (Ch.Meaning.Fold.Rule.Fold.unit_safe Safe.listNil)
              drawSafe bodySafe rowsSafe)
            finishSafe))
    (next : Core.Law.LawAnswer
      (invariantAt (extendEncoding (Others element item) encode) result)
      (conditionalThen (left := .prob) (right := .sfin) source (unit (grade := .sfin) .listNil)
        draw body middle finish)) :
    Core.Law.LawAnswer (invariantAt encode result)
      (Phrase.bind source
        (Phrase.bind
          (Code.foldM (unit (grade := .sfin) .listNil) (Phrase.bind drawn body) rows) finish)) :=
  invariantSlotThen
    (FirstOrder.List.decode : (space (.list item)).Carrier → List (space item).Carrier)
    readsState readsTables sourceSafe
    (Ch.Meaning.Fold.Rule.Fold.unit_safe Safe.listNil) drawSafe bodySafe frontSafe middleSafe
    laterSafe finishSafe backSafe rowsSafe splits (starts_nil _) (turns_appends bodyAppends)
    (tells_reads reads) safe next

end Rule

end RePPL.Inference.MCMC.Slot
