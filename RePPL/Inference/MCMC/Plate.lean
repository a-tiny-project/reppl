module

public import RePPL.Inference.MCMC.Invariant.Bind
public import RePPL.Ch.Meaning.Fold.Conditional
public import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Plate

open Probability Probability.QuasiBorel Probability.Measure
open RePPL
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Syntax Ch.Carrier.Space Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open RePPL.Ch.Meaning.Fold.Writes (Skip)
open RePPL.Ch.Surface.Derived.Fold (unit)
open RePPL.Ch.Meaning.Fold.Conditional (Others others others_safe conditional conditional_safe
  conditionalThen conditionalThen_safe presentedThen presentedThen_safe foldM_conditionalThen
  drawn_safe bind_bind_unit_embed conditionalThen_unit_embed)
open RePPL.Inference.MCMC.Invariant.Law (invariantAt)
open RePPL.Inference.Weighted.Law (extendEncoding)
open RePPL.Inference.MCMC.Invariant.Bind (withinOn)

variable {context : Ctx} {X : Core.Law.QSpace.{0}} {encode : Hom X (environment context)}
  {element item state tables : Ty}

section Returning

variable {sourceGrade : Grade} {source : Code context sourceGrade tables}
  {initial : Code (tables :: context) .sfin state} {draw : Code (element :: context) .prob item}
  {body : Code (item :: element :: state :: tables :: context) .sfin state}
  {drawn : Code (element :: state :: tables :: context) .prob item}
  {inside : Code (element :: tables :: context) .prob item}
  {rows : Val (tables :: context) (.list element)}

theorem fold_safe
    (readsState : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (rowsSafe : Safe rows Measure.Set.univ) :
    Safe (Code.foldM initial (Phrase.bind drawn body) rows) Measure.Set.univ :=
  Ch.Meaning.Fold.Rule.Fold.foldM_safe initialSafe
    (Safe.bind (drawn_safe readsState readsTables drawSafe) bodySafe) rowsSafe

theorem returning_safe
    (readsState : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (sourceSafe : Safe source Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ) :
    Safe
      (Phrase.bind source
        (Phrase.bind (Code.foldM initial (Phrase.bind drawn body) rows)
          (unit (grade := .sfin) (.var .head))))
      Measure.Set.univ :=
  Safe.bind sourceSafe
    (Safe.bind (fold_safe readsState readsTables initialSafe drawSafe bodySafe rowsSafe)
      (Ch.Meaning.Fold.Rule.Fold.unit_safe (Safe.var _)))

@[macro_inline] def withoutReturn {grade : Grade} {first second : Ty}
    {opening : Code context grade first} {code : Code (first :: context) .sfin second}
    (openingSafe : Safe opening Measure.Set.univ) (codeSafe : Safe code Measure.Set.univ)
    (safe : Safe (Phrase.bind opening code) Measure.Set.univ)
    (answer : Core.Law.LawAnswer (invariantAt encode second)
      (Phrase.bind opening (Phrase.bind code (unit (grade := .sfin) (.var .head))))) :
    Core.Law.LawAnswer (invariantAt encode second)
      (Phrase.bind opening code) :=
  Inference.Core.Answer.ofLawRefines
    (Ch.Meaning.Rewrite.LawRefines.of_meaning_eq safe
      (Safe.bind openingSafe
        (Safe.bind codeSafe (Ch.Meaning.Fold.Rule.Fold.unit_safe (Safe.var _))))
      (Hom.ext fun input =>
        Laws.embed_injective _ _
          (bind_bind_unit_embed (unitGrade := .sfin) opening code openingSafe codeSafe safe
            (Safe.bind openingSafe
              (Safe.bind codeSafe (Ch.Meaning.Fold.Rule.Fold.unit_safe (Safe.var _))))
            input)))
    safe answer

@[macro_inline] def conditionalWithReturn {Y : Core.Law.QSpace.{0}}
    {outer : Hom Y (environment (Others element item :: context))}
    {middle : Val context (.list element)}
    (sourceSafe : Safe source Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ)
    (next : Core.Law.LawAnswer (invariantAt outer state)
      (conditional (left := .prob) (right := .sfin) source initial draw body middle)) :
    Core.Law.LawAnswer (invariantAt outer state)
      (conditionalThen (left := .prob) (right := .sfin) source initial draw body middle
        (unit (grade := .sfin) (.var .head))) :=
  Inference.Core.Answer.ofLawRefines
    (Ch.Meaning.Rewrite.LawRefines.of_meaning_eq
      (conditionalThen_safe (left := .prob) (right := .sfin) sourceSafe initialSafe drawSafe
        bodySafe middleSafe (Ch.Meaning.Fold.Rule.Fold.unit_safe (Safe.var _)))
      (conditional_safe (left := .prob) (right := .sfin) sourceSafe initialSafe drawSafe
        bodySafe middleSafe)
      (Hom.ext fun point =>
        (Laws.embed_injective _ _
          (conditionalThen_unit_embed (left := .prob) (right := .sfin) (unitGrade := .sfin)
            sourceSafe initialSafe drawSafe bodySafe middleSafe
            (conditional_safe (left := .prob) (right := .sfin) sourceSafe initialSafe
              drawSafe bodySafe middleSafe)
            (conditionalThen_safe (left := .prob) (right := .sfin) sourceSafe initialSafe
              drawSafe bodySafe middleSafe
              (Ch.Meaning.Fold.Rule.Fold.unit_safe (Safe.var _)))
            point.1 point.2)).symm))
    (conditionalThen_safe (left := .prob) (right := .sfin) sourceSafe initialSafe drawSafe
      bodySafe middleSafe (Ch.Meaning.Fold.Rule.Fold.unit_safe (Safe.var _)))
    next

end Returning

/-- **One block of sites of a plate under a bind and before a continuation.**
A fold whose turn begins with a draw that reads neither the state nor the
bound value, followed by a continuation that reads the state and the bound
value, has an invariant kernel for the sites `middle` from one for its
conditional program, given a value `keep` that recovers the other sites' draws
from the continuation's result. The rows are any list that is `front`,
`middle` and `later` in order (`splits`). The bind and the continuation have
any grade. The model and its presentation have grades that agree at each grade
of the bind and not at a variable one, so the rule is defined by cases on it. -/
@[macro_inline] def invariantSiteThen {sourceGrade finishGrade : Grade} {result : Ty}
    {source : Code context sourceGrade tables}
    {initial : Code (tables :: context) .sfin state} {draw : Code (element :: context) .prob item}
    {body : Code (item :: element :: state :: tables :: context) .sfin state}
    {front middle later : Val context (.list element)}
    {drawn : Code (element :: state :: tables :: context) .prob item}
    {inside : Code (element :: tables :: context) .prob item}
    {rows : Val (tables :: context) (.list element)}
    {finish : Code (state :: tables :: context) finishGrade result}
    (readsState : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (keep : Val (result :: context) (Others element item))
    (sourceSafe : Safe source Measure.Set.univ := by safe)
    (initialSafe : Safe initial Measure.Set.univ := by safe)
    (drawSafe : Safe draw Measure.Set.univ := by safe)
    (bodySafe : Safe body Measure.Set.univ := by safe)
    (frontSafe : Safe front Measure.Set.univ := by safe)
    (middleSafe : Safe middle Measure.Set.univ := by safe)
    (laterSafe : Safe later Measure.Set.univ := by safe)
    (finishSafe : Safe finish Measure.Set.univ := by safe)
    (keepSafe : Safe keep Measure.Set.univ := by safe)
    (rowsSafe : Safe rows Measure.Set.univ := by safe)
    (splits : ∀ (table : (space tables).Carrier) (input : (Space.Types.environment context).Carrier),
      FirstOrder.List.decode (meaning rows rowsSafe (table, input)) =
        FirstOrder.List.decode (meaning front frontSafe input) ++
            FirstOrder.List.decode (meaning middle middleSafe input) ++
          FirstOrder.List.decode (meaning later laterSafe input))
    (safe : Safe
      (Phrase.bind source
        (Phrase.bind (Code.foldM initial (Phrase.bind drawn body) rows) finish))
      Measure.Set.univ :=
        Safe.bind sourceSafe
          (Safe.bind (fold_safe readsState readsTables initialSafe drawSafe bodySafe rowsSafe)
            finishSafe))
    (next : Core.Law.LawAnswer
      (invariantAt (extendEncoding (Others element item) encode) result)
      (conditionalThen (left := .prob) (right := .sfin) source initial draw body middle finish))
    (holds : (Space.Types.environment context).Carrier →
      (space (Others element item)).Carrier → Prop)
    (reached : ∀ input : (Space.Types.environment context).Carrier,
      SFinite.Concentrated
        (Laws.embed .sfin (space (Others element item))
          (meaning (others (left := .prob) (right := .sfin) draw front later)
            (others_safe drawSafe frontSafe laterSafe) input))
        (holds input))
    (kept : ∀ (conditionalSafe :
        Safe
          (conditionalThen (left := .prob) (right := .sfin) source initial draw body middle finish)
          Measure.Set.univ)
      (input : (Space.Types.environment context).Carrier)
      (value : (space (Others element item)).Carrier), holds input value →
      SFinite.Concentrated
        (Laws.embed (Grade.join sourceGrade .sfin) (space result)
          (meaning
            (conditionalThen (left := .prob) (right := .sfin) source initial draw body middle
              finish)
            conditionalSafe (value, input)))
        fun point => meaning keep keepSafe (point, input) = value) :
    Core.Law.LawAnswer (invariantAt encode result)
      (Phrase.bind source
        (Phrase.bind (Code.foldM initial (Phrase.bind drawn body) rows) finish)) := by
  cases sourceGrade
  all_goals
    exact Inference.Core.Answer.ofLawRefines
        (Ch.Meaning.Rewrite.LawRefines.of_meaning_eq safe
          (presentedThen_safe (left := .prob) (right := .sfin) sourceSafe initialSafe drawSafe
            bodySafe frontSafe middleSafe laterSafe finishSafe)
          (Hom.ext fun input =>
            (Laws.embed_injective _ _
              (foldM_conditionalThen readsState readsTables sourceSafe initialSafe drawSafe
                bodySafe frontSafe middleSafe laterSafe finishSafe rowsSafe splits safe
                input)).symm))
        safe
        (withinOn (others_safe drawSafe frontSafe laterSafe) keep keepSafe next
          holds reached kept)

/-- **One block of sites of a plate under a bind.** `invariantSiteThen` at the
continuation that returns the state: a model that ends at its fold has the law
of the same model followed by `return state` (`withoutReturn`), and its
conditional program the law of the one that ends so
(`conditionalWithReturn`). The kernel is the one `next` exhibits, kept
within the other sites' draws. -/
@[macro_inline] def invariantSite {sourceGrade : Grade} {source : Code context sourceGrade tables}
    {initial : Code (tables :: context) .sfin state} {draw : Code (element :: context) .prob item}
    {body : Code (item :: element :: state :: tables :: context) .sfin state}
    {front middle later : Val context (.list element)}
    {drawn : Code (element :: state :: tables :: context) .prob item}
    {inside : Code (element :: tables :: context) .prob item}
    {rows : Val (tables :: context) (.list element)}
    (readsState : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (keep : Val (state :: context) (Others element item))
    (sourceSafe : Safe source Measure.Set.univ := by safe)
    (initialSafe : Safe initial Measure.Set.univ := by safe)
    (drawSafe : Safe draw Measure.Set.univ := by safe)
    (bodySafe : Safe body Measure.Set.univ := by safe)
    (frontSafe : Safe front Measure.Set.univ := by safe)
    (middleSafe : Safe middle Measure.Set.univ := by safe)
    (laterSafe : Safe later Measure.Set.univ := by safe)
    (keepSafe : Safe keep Measure.Set.univ := by safe)
    (rowsSafe : Safe rows Measure.Set.univ := by safe)
    (splits : ∀ (table : (space tables).Carrier) (input : (Space.Types.environment context).Carrier),
      FirstOrder.List.decode (meaning rows rowsSafe (table, input)) =
        FirstOrder.List.decode (meaning front frontSafe input) ++
            FirstOrder.List.decode (meaning middle middleSafe input) ++
          FirstOrder.List.decode (meaning later laterSafe input))
    (safe : Safe (Phrase.bind source (Code.foldM initial (Phrase.bind drawn body) rows))
      Measure.Set.univ :=
        Safe.bind sourceSafe
          (fold_safe readsState readsTables initialSafe drawSafe bodySafe rowsSafe))
    (next : Core.Law.LawAnswer
      (invariantAt (extendEncoding (Others element item) encode) state)
      (conditional (left := .prob) (right := .sfin) source initial draw body middle))
    (holds : (Space.Types.environment context).Carrier →
      (space (Others element item)).Carrier → Prop)
    (reached : ∀ input : (Space.Types.environment context).Carrier,
      SFinite.Concentrated
        (Laws.embed .sfin (space (Others element item))
          (meaning (others (left := .prob) (right := .sfin) draw front later)
            (others_safe drawSafe frontSafe laterSafe) input))
        (holds input))
    (kept : ∀ (conditionalSafe :
        Safe (conditional (left := .prob) (right := .sfin) source initial draw body middle)
          Measure.Set.univ)
      (input : (Space.Types.environment context).Carrier)
      (value : (space (Others element item)).Carrier), holds input value →
      SFinite.Concentrated
        (Laws.embed (Grade.join sourceGrade .sfin) (space state)
          (meaning (conditional (left := .prob) (right := .sfin) source initial draw body middle)
            conditionalSafe (value, input)))
        fun point => meaning keep keepSafe (point, input) = value) :
    Core.Law.LawAnswer (invariantAt encode state)
      (Phrase.bind source (Code.foldM initial (Phrase.bind drawn body) rows)) :=
  withoutReturn sourceSafe
    (fold_safe readsState readsTables initialSafe drawSafe bodySafe rowsSafe) safe
    (invariantSiteThen (finish := unit (grade := .sfin) (.var .head)) readsState readsTables
      keep sourceSafe initialSafe drawSafe bodySafe frontSafe middleSafe laterSafe
      (Ch.Meaning.Fold.Rule.Fold.unit_safe (Safe.var _)) keepSafe rowsSafe splits
      (returning_safe readsState readsTables sourceSafe initialSafe drawSafe bodySafe rowsSafe)
      (conditionalWithReturn sourceSafe initialSafe drawSafe bodySafe middleSafe next)
      holds reached
      (fun conditionalSafe input value held _ first second agree =>
        have same :=
          conditionalThen_unit_embed (left := .prob) (right := .sfin) (unitGrade := .sfin)
            sourceSafe initialSafe drawSafe bodySafe middleSafe
            (conditional_safe (left := .prob) (right := .sfin) sourceSafe initialSafe drawSafe
              bodySafe middleSafe)
            conditionalSafe value input
        ((congrArg (fun law : SFinite.Law (space state) => SFinite.bind law first) same).trans
          (kept
            (conditional_safe (left := .prob) (right := .sfin) sourceSafe initialSafe drawSafe
              bodySafe middleSafe)
            input value held first second agree)).trans
          (congrArg (fun law : SFinite.Law (space state) => SFinite.bind law second) same).symm))

end RePPL.Inference.MCMC.Plate
