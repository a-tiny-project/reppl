module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Conditional
public import RePPL.Ch.Meaning.Rewrite

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Last

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Surface.Derived.Fold (seq unit)
open RePPL.Ch.Meaning.FirstOrder.Fold (append kernel)
open RePPL.Ch.Meaning.Fold.Split (plate plate_safe plate_embed listLog)
open RePPL.Ch.Meaning.Fold.Writes (Skip)
open RePPL.Ch.Meaning.Fold.Hoist (Drawn record record_safe record_embed record_step recorded
  replay replay_safe replay_embed replayKernel hoisted hoisted_safe foldM_hoist_frame)
open RePPL.Ch.Meaning.Fold.Conditional (Record Others decode_gather under inner inner_safe
  inner_embed conditional conditional_safe conditionalThen conditionalThen_safe past)
open RePPL.Ch.Meaning.Fold.Laws.Fold (append_safe append_apply)

section Entry

variable {base : Ctx} {effectGrade restGrade : Grade} {element item state mark : Ty}

def onEntry : Substitution (item :: element :: base) (Drawn element item :: base)
  | _, .head => .projectSecond (.var .head)
  | _, .tail .head => .projectFirst (.var .head)
  | _, .tail (.tail boundVar) => .var (.tail boundVar)

theorem onEntry_safe :
    ∀ {ty : Ty} (boundVar : Var (item :: element :: base) ty),
      Safe (onEntry (base := base) (element := element) (item := item) boundVar)
        Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

def onKept :
    Substitution (mark :: item :: element :: state :: base)
      (mark :: Drawn element item :: state :: base)
  | _, .head => .var .head
  | _, .tail .head => .projectSecond (.var (.tail .head))
  | _, .tail (.tail .head) => .projectFirst (.var (.tail .head))
  | _, .tail (.tail (.tail boundVar)) => .var (.tail (.tail boundVar))

theorem onKept_safe :
    ∀ {ty : Ty} (boundVar : Var (mark :: item :: element :: state :: base) ty),
      Safe
        (onKept (base := base) (element := element) (item := item) (state := state)
          (mark := mark) boundVar)
        Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => Safe.projectSecond (Safe.var _)
  | _, .tail (.tail .head) => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail (.tail _)) => Safe.var _

def effectAt (effectIn : Code (item :: element :: base) effectGrade mark) :
    Code (Drawn element item :: base) effectGrade mark :=
  effectIn.subst onEntry

def restAt (rest : Code (mark :: item :: element :: state :: base) restGrade state) :
    Code (mark :: Drawn element item :: state :: base) restGrade state :=
  rest.subst onKept

variable {effectIn : Code (item :: element :: base) effectGrade mark}
  {rest : Code (mark :: item :: element :: state :: base) restGrade state}
  {initial : Code base (Grade.join effectGrade restGrade) state}

theorem effectAt_safe (effectSafe : Safe effectIn Measure.Set.univ) :
    Safe (effectAt effectIn) Measure.Set.univ :=
  Safe.subst effectIn onEntry onEntry_safe effectSafe

theorem restAt_safe (restSafe : Safe rest Measure.Set.univ) :
    Safe (restAt rest) Measure.Set.univ :=
  Safe.subst rest onKept onKept_safe restSafe

theorem effectAt_apply (effectSafe : Safe effectIn Measure.Set.univ)
    (safe : Safe (effectAt effectIn) Measure.Set.univ)
    (entry : (space (Drawn element item)).Carrier) (input : (environment base).Carrier) :
    meaning (effectAt effectIn) safe (entry, input) =
      meaning effectIn effectSafe (entry.2, entry.1, input) :=
  subst_at effectIn effectSafe onEntry onEntry_safe safe (entry, input) (entry.2, entry.1, input)
    fun boundVar => by
      cases boundVar with
      | head =>
          exact (Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans
            (congrArg Prod.snd (Safe.Values.var_apply _ _ _))
      | tail boundVar =>
          cases boundVar with
          | head =>
              exact (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
                (congrArg Prod.fst (Safe.Values.var_apply _ _ _))
          | tail boundVar => exact Safe.Values.var_apply _ _ _

theorem restAt_apply (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (restAt rest) Measure.Set.univ) (result : (space mark).Carrier)
    (entry : (space (Drawn element item)).Carrier) (point : (space state).Carrier)
    (input : (environment base).Carrier) :
    meaning (restAt rest) safe (result, entry, point, input) =
      meaning rest restSafe (result, entry.2, entry.1, point, input) :=
  subst_at rest restSafe onKept onKept_safe safe (result, entry, point, input)
    (result, entry.2, entry.1, point, input) fun boundVar => by
      cases boundVar with
      | head => exact Safe.Values.var_apply _ _ _
      | tail boundVar =>
          cases boundVar with
          | head =>
              exact (Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans
                (congrArg Prod.snd (Safe.Values.var_apply _ _ _))
          | tail boundVar =>
              cases boundVar with
              | head =>
                  exact (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
                    (congrArg Prod.fst (Safe.Values.var_apply _ _ _))
              | tail boundVar => exact Safe.Values.var_apply _ _ _

theorem replay_hoist (initialSafe : Safe initial Measure.Set.univ)
    (effectSafe : Safe effectIn Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (bodySafe : Safe
      (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame) rest)
      Measure.Set.univ)
    (log : (space (Record element item)).Carrier) (input : (environment base).Carrier) :
    SFinite.bind
        (Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
          (meaning initial initialSafe input))
        (kernel
          (replayKernel
            (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame)
              rest)
            bodySafe input)
          (FirstOrder.List.decode log)) =
      SFinite.bind
        (kernel
          (Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn))
            (record_safe (effectAt_safe effectSafe)) input)
          (FirstOrder.List.decode log) (FirstOrder.List.encode []))
        (Laws.Fold.afterKernel (replay (left := effectGrade) initial (restAt rest))
          (replay_safe initialSafe (restAt_safe restSafe)) input) := by
  have framedSafe :
      Safe (effectIn.rename (((Skip.drop state).lift element).lift item).frame)
        Measure.Set.univ := Safe.rename _ _ effectSafe
  have atSafe : Safe (effectAt effectIn) Measure.Set.univ := effectAt_safe effectSafe
  have restAtSafe : Safe (restAt rest) Measure.Set.univ := restAt_safe restSafe
  have recordSafe : Safe (record (right := restGrade) (effectAt effectIn)) Measure.Set.univ :=
    record_safe atSafe
  have replaySafe : Safe (replay (left := effectGrade) initial (restAt rest)) Measure.Set.univ :=
    replay_safe initialSafe restAtSafe
  have initialOver : Safe (initial.weaken (Record element item)) Measure.Set.univ :=
    Safe.rename _ _ initialSafe
  have effectOver :
      Safe ((effectAt effectIn).rename (Renaming.lift (Renaming.weaken (Record element item))))
        Measure.Set.univ := Safe.rename _ _ atSafe
  have restOver :
      Safe
        ((restAt rest).rename
          (Renaming.lift
            (Renaming.lift (Renaming.lift (Renaming.weaken (Record element item))))))
        Measure.Set.univ := Safe.rename _ _ restAtSafe
  have turnSafe :
      Safe
        (((effectAt effectIn).rename
          (Renaming.lift (Renaming.weaken (Record element item)))).rename
            ((Skip.drop state).lift (Drawn element item)).frame)
        Measure.Set.univ := Safe.rename _ _ effectOver
  have stepSafe :
      Safe
        (Phrase.bind
          (((effectAt effectIn).rename
            (Renaming.lift (Renaming.weaken (Record element item)))).rename
              ((Skip.drop state).lift (Drawn element item)).frame)
          ((restAt rest).rename
            (Renaming.lift
              (Renaming.lift (Renaming.lift (Renaming.weaken (Record element item)))))))
        Measure.Set.univ := Safe.bind turnSafe restOver
  have rowsSafe :
      Safe (Phrase.var Var.head : Val (Record element item :: base) (Record element item))
        Measure.Set.univ := Safe.var _
  have foldSafe :
      Safe
        (Code.foldM (initial.weaken (Record element item))
          (Phrase.bind
            (((effectAt effectIn).rename
              (Renaming.lift (Renaming.weaken (Record element item)))).rename
                ((Skip.drop state).lift (Drawn element item)).frame)
            ((restAt rest).rename
              (Renaming.lift
                (Renaming.lift (Renaming.lift (Renaming.weaken (Record element item)))))))
          (Phrase.var Var.head : Val (Record element item :: base) (Record element item)))
        Measure.Set.univ := Rule.Fold.foldM_safe initialOver stepSafe rowsSafe
  have recordOver :
      Safe
        (record (right := restGrade)
          ((effectAt effectIn).rename (Renaming.lift (Renaming.weaken (Record element item)))))
        Measure.Set.univ := record_safe effectOver
  have replayOver :
      Safe
        (replay (left := effectGrade) (initial.weaken (Record element item))
          ((restAt rest).rename
            (Renaming.lift
              (Renaming.lift (Renaming.lift (Renaming.weaken (Record element item)))))))
        Measure.Set.univ := replay_safe initialOver restOver
  have weakened : meaning (initial.weaken (Record element item)) initialOver (log, input) =
      meaning initial initialSafe input :=
    rename_at initial initialSafe (Renaming.weaken _) initialOver (log, input) input
      fun _ => rfl
  have steps : Rule.Fold.stepKernel _ stepSafe (log, input) =
      replayKernel
        (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame) rest)
        bodySafe input := by
    funext entry
    refine Hom.ext fun point => ?_
    show Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
        (meaning _ stepSafe (entry, point, log, input)) =
      Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
        (meaning
          (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame)
            rest)
          bodySafe (entry.2, entry.1, point, input))
    refine (bind_embed_everywhere _ _ stepSafe turnSafe restOver
      (entry, point, log, input)).trans ?_
    refine Eq.trans ?_ (bind_embed_everywhere _ _ bodySafe framedSafe restSafe
      (entry.2, entry.1, point, input)).symm
    have effects :
        meaning
            (((effectAt effectIn).rename
              (Renaming.lift (Renaming.weaken (Record element item)))).rename
                ((Skip.drop state).lift (Drawn element item)).frame)
            turnSafe (entry, point, log, input) =
          meaning (effectIn.rename (((Skip.drop state).lift element).lift item).frame)
            framedSafe (entry.2, entry.1, point, input) :=
      ((rename_at _ effectOver ((Skip.drop state).lift (Drawn element item)).frame turnSafe
          (entry, point, log, input) (entry, log, input) fun boundVar => by
            cases boundVar <;> rfl).trans
        ((rename_at (effectAt effectIn) atSafe
            (Renaming.lift (Renaming.weaken (Record element item))) effectOver
            (entry, log, input) (entry, input) fun boundVar => by
              cases boundVar <;> rfl).trans
          (effectAt_apply effectSafe atSafe entry input))).trans
        (rename_at effectIn effectSafe (((Skip.drop state).lift element).lift item).frame
          framedSafe (entry.2, entry.1, point, input) (entry.2, entry.1, input)
          fun boundVar => by
            cases boundVar with
            | head => rfl
            | tail boundVar => cases boundVar <;> rfl).symm
    refine SFinite.bind_congr
      (congrArg (Space.Monad.Laws.embed effectGrade (space mark)) effects) fun result => ?_
    show Space.Monad.Laws.embed restGrade (space state)
        (meaning
          ((restAt rest).rename
            (Renaming.lift
              (Renaming.lift (Renaming.lift (Renaming.weaken (Record element item))))))
          restOver (result, entry, point, log, input)) =
      Space.Monad.Laws.embed restGrade (space state)
        (meaning rest restSafe (result, entry.2, entry.1, point, input))
    exact congrArg (Space.Monad.Laws.embed restGrade (space state))
      ((rename_at (restAt rest) restAtSafe _ restOver (result, entry, point, log, input)
          (result, entry, point, input) fun boundVar => by
            cases boundVar with
            | head => rfl
            | tail boundVar =>
                cases boundVar with
                | head => rfl
                | tail boundVar => cases boundVar <;> rfl).trans
        (restAt_apply restSafe restAtSafe result entry point input))
  have folded :
      Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
          (meaning _ foldSafe (log, input)) =
        SFinite.bind
          (Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
            (meaning initial initialSafe input))
          (kernel
            (replayKernel
              (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame)
                rest)
              bodySafe input)
            (FirstOrder.List.decode log)) := by
    refine (Rule.foldM_embed _ _ _ foldSafe initialOver stepSafe rowsSafe (log, input)).trans ?_
    rw [weakened, Safe.Values.var_apply]
    show SFinite.bind _
      (kernel (Rule.Fold.stepKernel _ stepSafe (log, input)) (FirstOrder.List.decode log)) = _
    rw [steps]
  have recordSteps :
      Rule.Fold.stepKernel
          (record (right := restGrade)
            ((effectAt effectIn).rename
              (Renaming.lift (Renaming.weaken (Record element item)))))
          recordOver (log, input) =
        Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn)) recordSafe
          input := by
    funext value
    refine Hom.ext fun held => ?_
    show Space.Monad.Laws.embed (Grade.join effectGrade restGrade)
        (space (Record (Drawn element item) mark))
        (meaning _ recordOver (value, held, log, input)) =
      Space.Monad.Laws.embed (Grade.join effectGrade restGrade)
        (space (Record (Drawn element item) mark)) (meaning _ recordSafe (value, held, input))
    rw [record_embed effectOver recordOver value held (log, input),
      record_embed atSafe recordSafe value held input,
      rename_at (effectAt effectIn) atSafe _ effectOver (value, log, input) (value, input)
        fun boundVar => by cases boundVar <;> rfl]
  have replays :
      replayKernel
          ((restAt rest).rename
            (Renaming.lift
              (Renaming.lift (Renaming.lift (Renaming.weaken (Record element item))))))
          restOver (log, input) =
        replayKernel (restAt rest) restAtSafe input := by
    funext kept
    refine Hom.ext fun point => ?_
    show Space.Monad.Laws.embed restGrade (space state)
        (meaning
          ((restAt rest).rename
            (Renaming.lift
              (Renaming.lift (Renaming.lift (Renaming.weaken (Record element item))))))
          restOver (kept.2, kept.1, point, log, input)) =
      Space.Monad.Laws.embed restGrade (space state)
        (meaning (restAt rest) restAtSafe (kept.2, kept.1, point, input))
    exact congrArg (Space.Monad.Laws.embed restGrade (space state))
      (rename_at (restAt rest) restAtSafe _ restOver (kept.2, kept.1, point, log, input)
        (kept.2, kept.1, point, input) fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail boundVar =>
              cases boundVar with
              | head => rfl
              | tail boundVar => cases boundVar <;> rfl)
  refine folded.symm.trans ?_
  refine (congrArg (Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state))
    (foldM_hoist_frame (initial := initial.weaken (Record element item))
      (draw := (effectAt effectIn).rename
        (Renaming.lift (Renaming.weaken (Record element item))))
      (body := (restAt rest).rename
        (Renaming.lift
          (Renaming.lift (Renaming.lift (Renaming.weaken (Record element item))))))
      (rows := (Phrase.var Var.head : Val (Record element item :: base) (Record element item)))
      initialOver effectOver restOver rowsSafe foldSafe (log, input))).trans ?_
  refine (Rule.Fold.seq_embed _ _ _ (plate_safe recordOver rowsSafe) replayOver
    (log, input)).trans ?_
  rw [plate_embed recordOver rowsSafe, recordSteps, Safe.Values.var_apply]
  refine SFinite.bind_congr rfl fun kept => ?_
  show Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
      (meaning
        (replay (left := effectGrade) (initial.weaken (Record element item))
          ((restAt rest).rename
            (Renaming.lift
              (Renaming.lift (Renaming.lift (Renaming.weaken (Record element item)))))))
        replayOver (kept, log, input)) =
    Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
      (meaning (replay (left := effectGrade) initial (restAt rest)) replaySafe (kept, input))
  rw [replay_embed initialOver restOver replayOver kept (log, input),
    replay_embed initialSafe restAtSafe replaySafe kept input, weakened, replays]

end Entry

variable {context : Ctx} {sourceGrade effectGrade restGrade : Grade}
  {element item state tables mark : Ty}

def overHeld :
    Renaming (Drawn element item :: tables :: context)
      (Drawn element item :: tables :: Others element item :: context) :=
  Renaming.lift (Renaming.lift (Renaming.weaken (Others element item)))

def frontHeld : Val (tables :: Others element item :: context) (Record element item) :=
  ch% held, tables ⊢ held.1

def laterHeld : Val (tables :: Others element item :: context) (Record element item) :=
  ch% held, tables ⊢ held.2

def heldEffects (effectIn : Code (item :: element :: tables :: context) effectGrade mark)
    (rows : Val (tables :: Others element item :: context) (Record element item)) :
    Code (tables :: Others element item :: context) (Grade.join effectGrade restGrade)
      (Record (Drawn element item) mark) :=
  plate (record (right := restGrade) ((effectAt effectIn).rename overHeld)) rows

def blockDraws (draw : Code (element :: context) .prob item)
    (middle : Val context (.list element)) :
    Code (tables :: Others element item :: context) (Grade.join effectGrade restGrade)
      (Record element item) :=
  (plate (record (right := Grade.join effectGrade restGrade) draw) middle).rename under

def overDraws :
    Renaming (Drawn element item :: tables :: context)
      (Drawn element item :: Record element item :: Record (Drawn element item) mark ::
        Record (Drawn element item) mark :: tables :: Others element item :: context)
  | _, .head => .head
  | _, .tail .head => .tail (.tail (.tail (.tail .head)))
  | _, .tail (.tail boundVar) => .tail (.tail (.tail (.tail (.tail (.tail boundVar)))))

def placeLast :
    Renaming (Record (Drawn element item) mark :: tables :: context)
      (Record (Drawn element item) mark :: Record (Drawn element item) mark ::
        Record element item :: Record (Drawn element item) mark ::
          Record (Drawn element item) mark :: tables :: Others element item :: context)
  | _, .head => .head
  | _, .tail .head => .tail (.tail (.tail (.tail (.tail .head))))
  | _, .tail (.tail boundVar) =>
      .tail (.tail (.tail (.tail (.tail (.tail (.tail boundVar))))))

def joinedLast :
    Val
      (Record (Drawn element item) mark :: Record element item ::
        Record (Drawn element item) mark :: Record (Drawn element item) mark :: context)
      (Record (Drawn element item) mark) :=
  ch% front, later, draws, middle ⊢ append (append front middle) later

theorem joinedLast_safe :
    Safe (joinedLast (context := context) (element := element) (item := item) (mark := mark))
      Measure.Set.univ :=
  append_safe (append_safe (Safe.var _) (Safe.var _)) (Safe.var _)

theorem joinedLast_apply (input : (environment context).Carrier)
    (before behind effects : (space (Record (Drawn element item) mark)).Carrier)
    (between : (space (Record element item)).Carrier) :
    meaning (joinedLast (context := context) (element := element) (item := item) (mark := mark))
        joinedLast_safe (effects, between, behind, before, input) =
      (listLog (Drawn (Drawn element item) mark)).gather ((before, behind), effects) := by
  refine (append_apply joinedLast_safe (append_safe (Safe.var _) (Safe.var _)) (Safe.var _)
    _).trans ?_
  rw [append_apply _ (Safe.var _) (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply,
    Safe.Values.var_apply]
  refine Eq.trans ?_ (show Split.join (Split.join (before, effects), behind) =
    (listLog (Drawn (Drawn element item) mark)).gather ((before, behind), effects) from rfl)
  rw [Split.join_apply, Split.join_apply]
  rfl

def afterDraws (initial : Code (tables :: context) (Grade.join effectGrade restGrade) state)
    (effectIn : Code (item :: element :: tables :: context) effectGrade mark)
    (rest : Code (mark :: item :: element :: state :: tables :: context) restGrade state) :
    Code
      (Record element item :: Record (Drawn element item) mark ::
        Record (Drawn element item) mark :: tables :: Others element item :: context)
      (Grade.join effectGrade restGrade) state :=
  seq
    (plate (record (right := restGrade) ((effectAt effectIn).rename overDraws))
      (Phrase.var Var.head :
        Val
          (Record element item :: Record (Drawn element item) mark ::
            Record (Drawn element item) mark :: tables :: Others element item :: context)
          (Record element item)))
    (seq
      (unit
        (joinedLast (context := tables :: Others element item :: context) (element := element)
          (item := item) (mark := mark)))
      ((replay (left := effectGrade) initial (restAt rest)).rename placeLast))

def innerLast (initial : Code (tables :: context) (Grade.join effectGrade restGrade) state)
    (draw : Code (element :: context) .prob item)
    (effectIn : Code (item :: element :: tables :: context) effectGrade mark)
    (rest : Code (mark :: item :: element :: state :: tables :: context) restGrade state)
    (middle : Val context (.list element)) :
    Code (tables :: Others element item :: context) (Grade.join effectGrade restGrade) state :=
  seq (heldEffects (restGrade := restGrade) effectIn frontHeld)
    (seq
      ((heldEffects (restGrade := restGrade) effectIn laterHeld).weaken
        (Record (Drawn element item) mark))
      (seq
        (((blockDraws (effectGrade := effectGrade) (restGrade := restGrade) (tables := tables)
          draw middle).weaken (Record (Drawn element item) mark)).weaken
            (Record (Drawn element item) mark))
        (afterDraws initial effectIn rest)))

def conditionalLast (source : Code context sourceGrade tables)
    (initial : Code (tables :: context) (Grade.join effectGrade restGrade) state)
    (draw : Code (element :: context) .prob item)
    (effectIn : Code (item :: element :: tables :: context) effectGrade mark)
    (rest : Code (mark :: item :: element :: state :: tables :: context) restGrade state)
    (middle : Val context (.list element)) :
    Code (Others element item :: context)
      (Grade.join sourceGrade (Grade.join effectGrade restGrade)) state :=
  ch% held ⊢ do
    let tables ← source
    innerLast initial draw effectIn rest middle

variable {finishGrade : Grade} {result : Ty}

def conditionalLastThen (source : Code context sourceGrade tables)
    (initial : Code (tables :: context) (Grade.join effectGrade restGrade) state)
    (draw : Code (element :: context) .prob item)
    (effectIn : Code (item :: element :: tables :: context) effectGrade mark)
    (rest : Code (mark :: item :: element :: state :: tables :: context) restGrade state)
    (middle : Val context (.list element))
    (finish : Code (state :: tables :: context) finishGrade result) :
    Code (Others element item :: context)
      (Grade.join sourceGrade (Grade.join (Grade.join effectGrade restGrade) finishGrade))
      result :=
  ch% held ⊢ do
    let tables ← source
    let final ← innerLast initial draw effectIn rest middle
    finish.rename past

variable {source : Code context sourceGrade tables}
  {initial : Code (tables :: context) (Grade.join effectGrade restGrade) state}
  {draw : Code (element :: context) .prob item}
  {effectIn : Code (item :: element :: tables :: context) effectGrade mark}
  {rest : Code (mark :: item :: element :: state :: tables :: context) restGrade state}
  {middle : Val context (.list element)}
  {finish : Code (state :: tables :: context) finishGrade result}

theorem heldEffects_safe (effectSafe : Safe effectIn Measure.Set.univ)
    {rows : Val (tables :: Others element item :: context) (Record element item)}
    (rowsSafe : Safe rows Measure.Set.univ) :
    Safe (heldEffects (restGrade := restGrade) effectIn rows) Measure.Set.univ :=
  plate_safe (record_safe (Safe.rename _ _ (effectAt_safe effectSafe))) rowsSafe

theorem blockDraws_safe (drawSafe : Safe draw Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ) :
    Safe
      (blockDraws (effectGrade := effectGrade) (restGrade := restGrade) (tables := tables) draw
        middle)
      Measure.Set.univ :=
  Safe.rename _ _ (plate_safe (record_safe drawSafe) middleSafe)

theorem afterDraws_safe (initialSafe : Safe initial Measure.Set.univ)
    (effectSafe : Safe effectIn Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ) :
    Safe (afterDraws initial effectIn rest) Measure.Set.univ :=
  Rule.Fold.seq_safe
    (plate_safe (record_safe (Safe.rename _ _ (effectAt_safe effectSafe))) (Safe.var _))
    (Rule.Fold.seq_safe (Rule.Fold.unit_safe joinedLast_safe)
      (Safe.rename _ _ (replay_safe initialSafe (restAt_safe restSafe))))

theorem innerLast_safe (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (effectSafe : Safe effectIn Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ) :
    Safe (innerLast initial draw effectIn rest middle) Measure.Set.univ :=
  Rule.Fold.seq_safe (heldEffects_safe effectSafe (Safe.projectFirst (Safe.var _)))
    (Rule.Fold.seq_safe
      (Safe.rename _ _ (heldEffects_safe effectSafe (Safe.projectSecond (Safe.var _))))
      (Rule.Fold.seq_safe
        (Safe.rename _ _ (Safe.rename _ _ (blockDraws_safe drawSafe middleSafe)))
        (afterDraws_safe initialSafe effectSafe restSafe)))

theorem conditionalLast_safe (sourceSafe : Safe source Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (effectSafe : Safe effectIn Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ) :
    Safe (conditionalLast source initial draw effectIn rest middle) Measure.Set.univ :=
  Safe.bind (Safe.rename _ _ sourceSafe)
    (innerLast_safe initialSafe drawSafe effectSafe restSafe middleSafe)

theorem conditionalLastThen_safe (sourceSafe : Safe source Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (effectSafe : Safe effectIn Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ) (finishSafe : Safe finish Measure.Set.univ) :
    Safe (conditionalLastThen source initial draw effectIn rest middle finish)
      Measure.Set.univ :=
  Safe.bind (Safe.rename _ _ sourceSafe)
    (Safe.bind (innerLast_safe initialSafe drawSafe effectSafe restSafe middleSafe)
      (Safe.rename _ _ finishSafe))

theorem heldEffects_embed (effectSafe : Safe effectIn Measure.Set.univ)
    {rows : Val (tables :: Others element item :: context) (Record element item)}
    (rowsSafe : Safe rows Measure.Set.univ)
    (safe : Safe (heldEffects (restGrade := restGrade) effectIn rows) Measure.Set.univ)
    (table : (space tables).Carrier) (pair : (space (Others element item)).Carrier)
    (input : (environment context).Carrier) {log : (space (Record element item)).Carrier}
    (same : meaning rows rowsSafe (table, pair, input) = log) :
    Space.Monad.Laws.embed (Grade.join effectGrade restGrade)
        (space (Record (Drawn element item) mark))
        (meaning (heldEffects (restGrade := restGrade) effectIn rows) safe
          (table, pair, input)) =
      kernel
        (Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn))
          (record_safe (effectAt_safe effectSafe)) (table, input))
        (FirstOrder.List.decode log) (FirstOrder.List.encode []) := by
  subst same
  have atSafe : Safe (effectAt effectIn) Measure.Set.univ := effectAt_safe effectSafe
  have heldSafe : Safe ((effectAt effectIn).rename overHeld) Measure.Set.univ :=
    Safe.rename _ _ atSafe
  have recordSafe : Safe (record (right := restGrade) (effectAt effectIn)) Measure.Set.univ :=
    record_safe atSafe
  have recordHeld :
      Safe (record (right := restGrade) ((effectAt effectIn).rename overHeld))
        Measure.Set.univ := record_safe heldSafe
  have steps :
      Rule.Fold.stepKernel (record (right := restGrade) ((effectAt effectIn).rename overHeld))
          recordHeld (table, pair, input) =
        Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn)) recordSafe
          (table, input) := by
    funext value
    refine Hom.ext fun held => ?_
    show Space.Monad.Laws.embed (Grade.join effectGrade restGrade)
        (space (Record (Drawn element item) mark))
        (meaning (record (right := restGrade) ((effectAt effectIn).rename overHeld)) recordHeld
          (value, held, table, pair, input)) =
      Space.Monad.Laws.embed (Grade.join effectGrade restGrade)
        (space (Record (Drawn element item) mark))
        (meaning (record (right := restGrade) (effectAt effectIn)) recordSafe
          (value, held, table, input))
    rw [record_embed heldSafe recordHeld value held (table, pair, input),
      record_embed atSafe recordSafe value held (table, input),
      rename_at (effectAt effectIn) atSafe overHeld heldSafe (value, table, pair, input)
        (value, table, input) fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail boundVar => cases boundVar <;> rfl]
  refine (plate_embed recordHeld rowsSafe safe (table, pair, input)).trans ?_
  rw [steps]

theorem blockDraws_embed (drawSafe : Safe draw Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ)
    (safe : Safe
      (blockDraws (effectGrade := effectGrade) (restGrade := restGrade) (tables := tables) draw
        middle)
      Measure.Set.univ)
    (table : (space tables).Carrier) (pair : (space (Others element item)).Carrier)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space (Record element item))
        (meaning
          (blockDraws (effectGrade := effectGrade) (restGrade := restGrade) (tables := tables)
            draw middle)
          safe (table, pair, input)) =
      kernel
        (Rule.Fold.stepKernel (record (right := Grade.join effectGrade restGrade) draw)
          (record_safe drawSafe) input)
        (FirstOrder.List.decode (meaning middle middleSafe input)) (FirstOrder.List.encode []) :=
  (congrArg
    (Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space (Record element item)))
    (rename_at _ (plate_safe (record_safe drawSafe) middleSafe) under safe (table, pair, input)
      input fun _ => rfl)).trans
    (plate_embed (record_safe drawSafe) middleSafe (plate_safe (record_safe drawSafe) middleSafe)
      input)

theorem afterDraws_embed (initialSafe : Safe initial Measure.Set.univ)
    (effectSafe : Safe effectIn Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (afterDraws initial effectIn rest) Measure.Set.univ)
    (between : (space (Record element item)).Carrier)
    (before behind : (space (Record (Drawn element item) mark)).Carrier)
    (table : (space tables).Carrier) (pair : (space (Others element item)).Carrier)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
        (meaning (afterDraws initial effectIn rest) safe
          (between, behind, before, table, pair, input)) =
      SFinite.bind
        (kernel
          (Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn))
            (record_safe (effectAt_safe effectSafe)) (table, input))
          (FirstOrder.List.decode between) (FirstOrder.List.encode []))
        (Hom.comp
          (Laws.Fold.afterKernel (replay (left := effectGrade) initial (restAt rest))
            (replay_safe initialSafe (restAt_safe restSafe)) (table, input))
          (Hom.comp (listLog (Drawn (Drawn element item) mark)).gather
            (Space.pair
              (Hom.constant (space (Record (Drawn element item) mark))
                (space (Others (Drawn element item) mark)) (before, behind))
              (Hom.identity (space (Record (Drawn element item) mark)))))) := by
  have atSafe : Safe (effectAt effectIn) Measure.Set.univ := effectAt_safe effectSafe
  have deepSafe :
      Safe
        ((effectAt effectIn).rename
          (overDraws (context := context) (element := element) (item := item) (tables := tables)
            (mark := mark)))
        Measure.Set.univ := Safe.rename _ _ atSafe
  have recordSafe : Safe (record (right := restGrade) (effectAt effectIn)) Measure.Set.univ :=
    record_safe atSafe
  have recordDeep :
      Safe
        (record (right := restGrade)
          ((effectAt effectIn).rename
            (overDraws (context := context) (element := element) (item := item)
              (tables := tables) (mark := mark))))
        Measure.Set.univ := record_safe deepSafe
  have rowsSafe :
      Safe
        (Phrase.var Var.head :
          Val
            (Record element item :: Record (Drawn element item) mark ::
              Record (Drawn element item) mark :: tables :: Others element item :: context)
            (Record element item))
        Measure.Set.univ := Safe.var _
  have replaySafe : Safe (replay (left := effectGrade) initial (restAt rest)) Measure.Set.univ :=
    replay_safe initialSafe (restAt_safe restSafe)
  have placedSafe :
      Safe ((replay (left := effectGrade) initial (restAt rest)).rename placeLast)
        Measure.Set.univ := Safe.rename _ _ replaySafe
  have joinSafe :
      Safe
        (unit (grade := Grade.join effectGrade restGrade)
          (joinedLast (context := tables :: Others element item :: context) (element := element)
            (item := item) (mark := mark)))
        Measure.Set.univ := Rule.Fold.unit_safe joinedLast_safe
  have endSafe := Rule.Fold.seq_safe joinSafe placedSafe
  have steps :
      Rule.Fold.stepKernel
          (record (right := restGrade)
            ((effectAt effectIn).rename
              (overDraws (context := context) (element := element) (item := item)
                (tables := tables) (mark := mark))))
          recordDeep (between, behind, before, table, pair, input) =
        Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn)) recordSafe
          (table, input) := by
    funext value
    refine Hom.ext fun log => ?_
    show Space.Monad.Laws.embed (Grade.join effectGrade restGrade)
        (space (Record (Drawn element item) mark))
        (meaning _ recordDeep (value, log, between, behind, before, table, pair, input)) =
      Space.Monad.Laws.embed (Grade.join effectGrade restGrade)
        (space (Record (Drawn element item) mark))
        (meaning _ recordSafe (value, log, table, input))
    rw [record_embed deepSafe recordDeep value log (between, behind, before, table, pair, input),
      record_embed atSafe recordSafe value log (table, input),
      rename_at (effectAt effectIn) atSafe overDraws deepSafe
        (value, between, behind, before, table, pair, input) (value, table, input)
        fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail boundVar => cases boundVar <;> rfl]
  refine (Rule.Fold.seq_embed _ _ safe (plate_safe recordDeep rowsSafe) endSafe
    (between, behind, before, table, pair, input)).trans ?_
  rw [plate_embed recordDeep rowsSafe, steps, Safe.Values.var_apply]
  refine SFinite.bind_congr rfl fun effects => ?_
  refine (Rule.Fold.seq_embed _ _ endSafe joinSafe placedSafe
    (effects, between, behind, before, table, pair, input)).trans ?_
  rw [Rule.Fold.unit_embed _ joinSafe joinedLast_safe]
  refine (SFinite.pure_bind _ _).trans ?_
  rw [joinedLast_apply]
  show Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
      (meaning ((replay (left := effectGrade) initial (restAt rest)).rename placeLast) placedSafe
        ((listLog (Drawn (Drawn element item) mark)).gather ((before, behind), effects), effects,
          between, behind, before, table, pair, input)) =
    Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
      (meaning (replay (left := effectGrade) initial (restAt rest)) replaySafe
        ((listLog (Drawn (Drawn element item) mark)).gather ((before, behind), effects), table,
          input))
  exact congrArg _ (rename_at _ replaySafe placeLast placedSafe _ _ fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail boundVar => cases boundVar <;> rfl)

noncomputable def afterDrawsKernel
    (safe : Safe (afterDraws initial effectIn rest) Measure.Set.univ)
    (point : (environment (tables :: Others element item :: context)).Carrier) :
    Hom
      (Space.product (space (Record element item)) (space (Others (Drawn element item) mark)))
      (SFinite.object (space state)) :=
  Hom.comp
    (Hom.comp (Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state))
      (meaning (afterDraws initial effectIn rest) safe))
    (Space.pair
      (Space.first (space (Record element item)) (space (Others (Drawn element item) mark)))
      (Space.pair
        (Hom.comp
          (Space.second (space (Record (Drawn element item) mark))
            (space (Record (Drawn element item) mark)))
          (Space.second (space (Record element item))
            (space (Others (Drawn element item) mark))))
        (Space.pair
          (Hom.comp
            (Space.first (space (Record (Drawn element item) mark))
              (space (Record (Drawn element item) mark)))
            (Space.second (space (Record element item))
              (space (Others (Drawn element item) mark))))
          (Hom.constant _ _ point))))

theorem innerLast_embed (drawSafe : Safe draw Measure.Set.univ)
    (effectSafe : Safe effectIn Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (afterSafe : Safe (afterDraws initial effectIn rest) Measure.Set.univ)
    (safe : Safe (innerLast initial draw effectIn rest middle) Measure.Set.univ)
    (table : (space tables).Carrier) (pair : (space (Others element item)).Carrier)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
        (meaning (innerLast initial draw effectIn rest middle) safe (table, pair, input)) =
      SFinite.bind
        (SFinite.bind
          (kernel
            (Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn))
              (record_safe (effectAt_safe effectSafe)) (table, input))
            (FirstOrder.List.decode pair.1) (FirstOrder.List.encode []))
          (SFinite.bindContext
            (Hom.constant (space (Record (Drawn element item) mark))
              (SFinite.object (space (Record (Drawn element item) mark)))
              (kernel
                (Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn))
                  (record_safe (effectAt_safe effectSafe)) (table, input))
                (FirstOrder.List.decode pair.2) (FirstOrder.List.encode [])))
            (SFinite.unit
              (Space.product (space (Record (Drawn element item) mark))
                (space (Record (Drawn element item) mark))))))
        (SFinite.bindContext
          (Hom.constant (space (Others (Drawn element item) mark))
            (SFinite.object (space (Record element item)))
            (kernel
              (Rule.Fold.stepKernel (record (right := Grade.join effectGrade restGrade) draw)
                (record_safe drawSafe) input)
              (FirstOrder.List.decode (meaning middle middleSafe input))
              (FirstOrder.List.encode [])))
          (Hom.comp (afterDrawsKernel afterSafe (table, pair, input))
            (Space.swap (space (Others (Drawn element item) mark))
              (space (Record element item))))) := by
  have frontSafe :
      Safe (frontHeld (context := context) (element := element) (item := item)
        (tables := tables)) Measure.Set.univ := Safe.projectFirst (Safe.var _)
  have laterSafe :
      Safe (laterHeld (context := context) (element := element) (item := item)
        (tables := tables)) Measure.Set.univ := Safe.projectSecond (Safe.var _)
  have frontSame : meaning frontHeld frontSafe (table, pair, input) = pair.1 :=
    (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
      (congrArg Prod.fst (Safe.Values.var_apply _ _ _))
  have laterSame : meaning laterHeld laterSafe (table, pair, input) = pair.2 :=
    (Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans
      (congrArg Prod.snd (Safe.Values.var_apply _ _ _))
  have frontEffects :
      Safe (heldEffects (restGrade := restGrade) effectIn frontHeld) Measure.Set.univ :=
    heldEffects_safe effectSafe frontSafe
  have laterEffects :
      Safe (heldEffects (restGrade := restGrade) effectIn laterHeld) Measure.Set.univ :=
    heldEffects_safe effectSafe laterSafe
  have laterWeak :
      Safe
        ((heldEffects (restGrade := restGrade) effectIn laterHeld).weaken
          (Record (Drawn element item) mark))
        Measure.Set.univ := Safe.rename _ _ laterEffects
  have drawsSafe :
      Safe
        (blockDraws (effectGrade := effectGrade) (restGrade := restGrade) (tables := tables)
          draw middle)
        Measure.Set.univ := blockDraws_safe drawSafe middleSafe
  have drawsWeak :
      Safe
        ((blockDraws (effectGrade := effectGrade) (restGrade := restGrade) (tables := tables)
          draw middle).weaken (Record (Drawn element item) mark))
        Measure.Set.univ := Safe.rename _ _ drawsSafe
  have drawsMoved :
      Safe
        (((blockDraws (effectGrade := effectGrade) (restGrade := restGrade) (tables := tables)
          draw middle).weaken (Record (Drawn element item) mark)).weaken
            (Record (Drawn element item) mark))
        Measure.Set.univ := Safe.rename _ _ drawsWeak
  have tailSafe := Rule.Fold.seq_safe drawsMoved afterSafe
  have middleTail := Rule.Fold.seq_safe laterWeak tailSafe
  have frontLaw :=
    heldEffects_embed effectSafe frontSafe frontEffects table pair input frontSame
  have laterLaw := fun before : (space (Record (Drawn element item) mark)).Carrier =>
    (congrArg
      (Space.Monad.Laws.embed (Grade.join effectGrade restGrade)
        (space (Record (Drawn element item) mark)))
      (rename_at _ laterEffects (Renaming.weaken _) laterWeak (before, table, pair, input)
        (table, pair, input) fun _ => rfl)).trans
      (heldEffects_embed effectSafe laterSafe laterEffects table pair input laterSame)
  refine (Rule.Fold.seq_embed _ _ safe frontEffects middleTail (table, pair, input)).trans ?_
  refine Eq.trans ?_ (SFinite.bind_assoc _ _ _).symm
  refine SFinite.bind_congr frontLaw fun before => ?_
  show _ = SFinite.bind (SFinite.bindContext (Hom.constant _ _ _) (SFinite.unit _) before) _
  rw [Collect.bindContext_constant, SFinite.bind_assoc]
  refine (Rule.Fold.seq_embed _ _ middleTail laterWeak tailSafe
    (before, table, pair, input)).trans ?_
  refine SFinite.bind_congr (laterLaw before) fun behind => ?_
  show _ = SFinite.bind (Space.curry (SFinite.unit _) before behind) _
  rw [Collect.curry_unit, SFinite.pure_bind]
  refine Eq.trans ?_
    (Collect.bindContext_constant (A := space (Record element item))
      (B := space (Others (Drawn element item) mark))
      (kernel
        (Rule.Fold.stepKernel (record (right := Grade.join effectGrade restGrade) draw)
          (record_safe drawSafe) input)
        (FirstOrder.List.decode (meaning middle middleSafe input)) (FirstOrder.List.encode []))
      (Hom.comp (afterDrawsKernel afterSafe (table, pair, input))
        (Space.swap (space (Others (Drawn element item) mark)) (space (Record element item))))
      ((before, behind) : (space (Others (Drawn element item) mark)).Carrier)).symm
  refine (Rule.Fold.seq_embed _ _ tailSafe drawsMoved afterSafe
    (behind, before, table, pair, input)).trans ?_
  refine SFinite.bind_congr ?_ fun _ => rfl
  exact (congrArg
    (Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space (Record element item)))
    ((rename_at _ drawsWeak (Renaming.weaken _) drawsMoved (behind, before, table, pair, input)
        (before, table, pair, input) fun _ => rfl).trans
      (rename_at _ drawsSafe (Renaming.weaken _) drawsWeak (before, table, pair, input)
        (table, pair, input) fun _ => rfl))).trans
    (blockDraws_embed drawSafe middleSafe drawsSafe table pair input)

theorem replay_last (initialSafe : Safe initial Measure.Set.univ)
    (effectSafe : Safe effectIn Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (bodySafe : Safe
      (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame) rest)
      Measure.Set.univ)
    (afterSafe : Safe (afterDraws initial effectIn rest) Measure.Set.univ)
    (table : (space tables).Carrier) (pair : (space (Others element item)).Carrier)
    (input : (environment context).Carrier) (between : (space (Record element item)).Carrier) :
    Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
        (meaning
          (replay (left := .prob) (right := Grade.join effectGrade restGrade) initial
            (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame)
              rest))
          (replay_safe (left := .prob) (right := Grade.join effectGrade restGrade) initialSafe
            bodySafe)
          ((listLog (Drawn element item)).gather (pair, between), table, input)) =
      SFinite.bind
        (SFinite.bind
          (kernel
            (Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn))
              (record_safe (effectAt_safe effectSafe)) (table, input))
            (FirstOrder.List.decode pair.1) (FirstOrder.List.encode []))
          (SFinite.bindContext
            (Hom.constant (space (Record (Drawn element item) mark))
              (SFinite.object (space (Record (Drawn element item) mark)))
              (kernel
                (Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn))
                  (record_safe (effectAt_safe effectSafe)) (table, input))
                (FirstOrder.List.decode pair.2) (FirstOrder.List.encode [])))
            (SFinite.unit
              (Space.product (space (Record (Drawn element item) mark))
                (space (Record (Drawn element item) mark))))))
        (Space.curry (afterDrawsKernel afterSafe (table, pair, input)) between) := by
  have atSafe : Safe (effectAt effectIn) Measure.Set.univ := effectAt_safe effectSafe
  have recordSafe : Safe (record (right := restGrade) (effectAt effectIn)) Measure.Set.univ :=
    record_safe atSafe
  have steps :
      Rule.Fold.stepKernel (record (right := restGrade) (effectAt effectIn)) recordSafe
          (table, input) =
        fun entry =>
          (listLog (Drawn (Drawn element item) mark)).step
            (recorded (effectAt effectIn) atSafe (table, input) entry) :=
    funext fun entry => record_step atSafe recordSafe (table, input) entry
  refine (replay_embed (left := .prob) (right := Grade.join effectGrade restGrade) initialSafe
    bodySafe
    (replay_safe (left := .prob) (right := Grade.join effectGrade restGrade) initialSafe bodySafe)
    _ (table, input)).trans ?_
  refine (replay_hoist initialSafe effectSafe restSafe bodySafe
    ((listLog (Drawn element item)).gather (pair, between)) (table, input)).trans ?_
  rw [decode_gather, List.append_assoc, steps]
  refine (congrArg
    (fun law => SFinite.bind law
      (Laws.Fold.afterKernel (replay (left := effectGrade) initial (restAt rest))
        (replay_safe initialSafe (restAt_safe restSafe)) (table, input)))
    ((listLog (Drawn (Drawn element item) mark)).plate_split
      (fun entry => recorded (effectAt effectIn) atSafe (table, input) entry)
      (FirstOrder.List.decode pair.1) (FirstOrder.List.decode between)
      (FirstOrder.List.decode pair.2))).trans ?_
  rw [SFinite.bind_assoc, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun before => ?_
  show SFinite.bind ((listLog (Drawn (Drawn element item) mark)).gatherAfter _ _ before) _ =
    SFinite.bind (SFinite.bindContext (Hom.constant _ _ _) (SFinite.unit _) before) _
  rw [Collect.Log.gatherAfter_apply, Collect.bindContext_constant, SFinite.bind_assoc,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun behind => ?_
  show SFinite.bind ((listLog (Drawn (Drawn element item) mark)).gatherMiddle _ before behind)
      _ =
    SFinite.bind (Space.curry (SFinite.unit _) before behind) _
  rw [Collect.Log.gatherMiddle_apply, Collect.curry_unit, SFinite.pure_bind, SFinite.bind_assoc]
  have afterLaw :=
    afterDraws_embed initialSafe effectSafe restSafe afterSafe between before behind table pair
      input
  rw [steps] at afterLaw
  refine Eq.trans ?_ afterLaw.symm
  refine SFinite.bind_congr rfl fun effects => ?_
  show SFinite.bind
      ((listLog (Drawn (Drawn element item) mark)).gatherLast before behind effects) _ = _
  rw [Collect.Log.gatherLast_apply]
  exact SFinite.pure_bind _ _

theorem inner_last {effect : Code (item :: element :: state :: tables :: context) effectGrade mark}
    (reads : PartialRenaming.renameOption effect
      (((Skip.drop state).lift element).lift item).reading = some effectIn)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (effectSafe : Safe effectIn Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ)
    (safe : Safe
      (inner (left := .prob) (right := Grade.join effectGrade restGrade) initial draw
        (Phrase.bind effect rest) middle)
      Measure.Set.univ)
    (lastSafe : Safe (innerLast initial draw effectIn rest middle) Measure.Set.univ)
    (table : (space tables).Carrier) (pair : (space (Others element item)).Carrier)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
        (meaning
          (inner (left := .prob) (right := Grade.join effectGrade restGrade) initial draw
            (Phrase.bind effect rest) middle)
          safe (table, pair, input)) =
      Space.Monad.Laws.embed (Grade.join effectGrade restGrade) (space state)
        (meaning (innerLast initial draw effectIn rest middle) lastSafe (table, pair, input)) := by
  have same : effectIn.rename (((Skip.drop state).lift element).lift item).frame = effect :=
    PartialRenaming.rename_of_renameOption effect _ _
      (fun boundVar image =>
        (((Skip.drop state).lift element).lift item).sound boundVar image) reads
  subst same
  have bodySafe :
      Safe
        (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame) rest)
        Measure.Set.univ := Safe.bind (Safe.rename _ _ effectSafe) restSafe
  have afterSafe : Safe (afterDraws initial effectIn rest) Measure.Set.univ :=
    afterDraws_safe initialSafe effectSafe restSafe
  refine (inner_embed (left := .prob) (right := Grade.join effectGrade restGrade) initialSafe
    drawSafe bodySafe middleSafe safe table pair input).trans ?_
  refine Eq.trans ?_ (innerLast_embed drawSafe effectSafe middleSafe afterSafe lastSafe table
    pair input).symm
  refine Eq.trans ?_ (SFinite.bind_comm _ _ (afterDrawsKernel afterSafe (table, pair, input)))
  refine SFinite.bind_congr rfl fun between => ?_
  refine Eq.trans ?_ (Collect.bindContext_constant _ _ between).symm
  exact replay_last initialSafe effectSafe restSafe bodySafe afterSafe table pair input between

theorem conditional_last
    {effect : Code (item :: element :: state :: tables :: context) effectGrade mark}
    (reads : PartialRenaming.renameOption effect
      (((Skip.drop state).lift element).lift item).reading = some effectIn)
    (sourceSafe : Safe source Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (effectSafe : Safe effectIn Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (safe : Safe
      (conditional (left := .prob) (right := Grade.join effectGrade restGrade) source initial
        draw (Phrase.bind effect rest) middle)
      Measure.Set.univ)
    (lastSafe : Safe (conditionalLast source initial draw effectIn rest middle)
      Measure.Set.univ) :
    meaning (conditionalLast source initial draw effectIn rest middle) lastSafe =
      meaning
        (conditional (left := .prob) (right := Grade.join effectGrade restGrade) source initial
          draw (Phrase.bind effect rest) middle)
        safe := by
  have same : effectIn.rename (((Skip.drop state).lift element).lift item).frame = effect :=
    PartialRenaming.rename_of_renameOption effect _ _
      (fun boundVar image =>
        (((Skip.drop state).lift element).lift item).sound boundVar image) reads
  subst same
  have weakSafe : Safe (source.weaken (Others element item)) Measure.Set.univ :=
    Safe.rename _ _ sourceSafe
  have innerLastSafe : Safe (innerLast initial draw effectIn rest middle) Measure.Set.univ :=
    innerLast_safe initialSafe drawSafe effectSafe restSafe middleSafe
  have innerSafe :
      Safe
        (inner (left := .prob) (right := Grade.join effectGrade restGrade) initial draw
          (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame)
            rest)
          middle)
        Measure.Set.univ :=
    inner_safe (left := .prob) (right := Grade.join effectGrade restGrade) initialSafe drawSafe
      (Safe.bind (Safe.rename _ _ effectSafe) restSafe) middleSafe
  refine Hom.ext fun point => ?_
  refine Space.Monad.Laws.embed_injective
    (Grade.join sourceGrade (Grade.join effectGrade restGrade)) (space state) ?_
  refine (bind_embed_everywhere (source.weaken (Others element item))
    (innerLast initial draw effectIn rest middle) lastSafe weakSafe innerLastSafe point).trans ?_
  refine Eq.trans ?_ (bind_embed_everywhere (source.weaken (Others element item))
    (inner (left := .prob) (right := Grade.join effectGrade restGrade) initial draw
      (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame) rest)
      middle)
    safe weakSafe innerSafe point).symm
  refine SFinite.bind_congr rfl fun table => ?_
  exact (inner_last reads initialSafe drawSafe effectSafe restSafe middleSafe innerSafe
    innerLastSafe table point.1 point.2).symm

theorem conditionalLast_refines
    {effect : Code (item :: element :: state :: tables :: context) effectGrade mark}
    (reads : PartialRenaming.renameOption effect
      (((Skip.drop state).lift element).lift item).reading = some effectIn)
    (sourceSafe : Safe source Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (effectSafe : Safe effectIn Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ) :
    Rewrite.LawRefines
      (conditional (left := .prob) (right := Grade.join effectGrade restGrade) source initial
        draw (Phrase.bind effect rest) middle)
      (conditionalLast (effectGrade := effectGrade) (restGrade := restGrade) source initial draw
        effectIn rest middle) := by
  have same : effectIn.rename (((Skip.drop state).lift element).lift item).frame = effect :=
    PartialRenaming.rename_of_renameOption effect _ _
      (fun boundVar image =>
        (((Skip.drop state).lift element).lift item).sound boundVar image) reads
  have effectFramed : Safe effect Measure.Set.univ := same ▸ Safe.rename _ _ effectSafe
  have safe :
      Safe
        (conditional (left := .prob) (right := Grade.join effectGrade restGrade) source initial
          draw (Phrase.bind effect rest) middle)
        Measure.Set.univ :=
    conditional_safe (left := .prob) (right := Grade.join effectGrade restGrade) sourceSafe
      initialSafe drawSafe (Safe.bind effectFramed restSafe) middleSafe
  exact Rewrite.LawRefines.of_meaning_eq safe
    (conditionalLast_safe sourceSafe initialSafe drawSafe effectSafe restSafe middleSafe)
    (conditional_last reads sourceSafe initialSafe drawSafe effectSafe restSafe middleSafe safe
      (conditionalLast_safe sourceSafe initialSafe drawSafe effectSafe restSafe middleSafe))

theorem conditionalThen_last
    {effect : Code (item :: element :: state :: tables :: context) effectGrade mark}
    (reads : PartialRenaming.renameOption effect
      (((Skip.drop state).lift element).lift item).reading = some effectIn)
    (sourceSafe : Safe source Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (effectSafe : Safe effectIn Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (finishSafe : Safe finish Measure.Set.univ)
    (safe : Safe
      (conditionalThen (left := .prob) (right := Grade.join effectGrade restGrade) source
        initial draw (Phrase.bind effect rest) middle finish)
      Measure.Set.univ)
    (lastSafe : Safe (conditionalLastThen source initial draw effectIn rest middle finish)
      Measure.Set.univ) :
    meaning (conditionalLastThen source initial draw effectIn rest middle finish) lastSafe =
      meaning
        (conditionalThen (left := .prob) (right := Grade.join effectGrade restGrade) source
          initial draw (Phrase.bind effect rest) middle finish)
        safe := by
  have same : effectIn.rename (((Skip.drop state).lift element).lift item).frame = effect :=
    PartialRenaming.rename_of_renameOption effect _ _
      (fun boundVar image =>
        (((Skip.drop state).lift element).lift item).sound boundVar image) reads
  subst same
  have weakSafe : Safe (source.weaken (Others element item)) Measure.Set.univ :=
    Safe.rename _ _ sourceSafe
  have innerLastSafe : Safe (innerLast initial draw effectIn rest middle) Measure.Set.univ :=
    innerLast_safe initialSafe drawSafe effectSafe restSafe middleSafe
  have innerSafe :
      Safe
        (inner (left := .prob) (right := Grade.join effectGrade restGrade) initial draw
          (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame)
            rest)
          middle)
        Measure.Set.univ :=
    inner_safe (left := .prob) (right := Grade.join effectGrade restGrade) initialSafe drawSafe
      (Safe.bind (Safe.rename _ _ effectSafe) restSafe) middleSafe
  have pastSafe : Safe (finish.rename (past (element := element) (item := item)))
      Measure.Set.univ := Safe.rename _ _ finishSafe
  have lastRest :
      Safe
        (Phrase.bind (innerLast initial draw effectIn rest middle)
          (finish.rename (past (element := element) (item := item))))
        Measure.Set.univ := Safe.bind innerLastSafe pastSafe
  have plainRest :
      Safe
        (Phrase.bind
          (inner (left := .prob) (right := Grade.join effectGrade restGrade) initial draw
            (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame)
              rest)
            middle)
          (finish.rename (past (element := element) (item := item))))
        Measure.Set.univ := Safe.bind innerSafe pastSafe
  refine Hom.ext fun point => ?_
  refine Space.Monad.Laws.embed_injective
    (Grade.join sourceGrade (Grade.join (Grade.join effectGrade restGrade) finishGrade))
    (space result) ?_
  refine (bind_embed_everywhere (source.weaken (Others element item))
    (Phrase.bind (innerLast initial draw effectIn rest middle)
      (finish.rename (past (element := element) (item := item))))
    lastSafe weakSafe lastRest point).trans ?_
  refine Eq.trans ?_ (bind_embed_everywhere (source.weaken (Others element item))
    (Phrase.bind
      (inner (left := .prob) (right := Grade.join effectGrade restGrade) initial draw
        (Phrase.bind (effectIn.rename (((Skip.drop state).lift element).lift item).frame) rest)
        middle)
      (finish.rename (past (element := element) (item := item))))
    safe weakSafe plainRest point).symm
  refine SFinite.bind_congr rfl fun table => ?_
  show Space.Monad.Laws.embed (Grade.join (Grade.join effectGrade restGrade) finishGrade)
      (space result) (meaning _ lastRest (table, point)) =
    Space.Monad.Laws.embed (Grade.join (Grade.join effectGrade restGrade) finishGrade)
      (space result) (meaning _ plainRest (table, point))
  refine (bind_embed_everywhere _ _ lastRest innerLastSafe pastSafe (table, point)).trans ?_
  refine Eq.trans ?_ (bind_embed_everywhere _ _ plainRest innerSafe pastSafe
    (table, point)).symm
  exact congrArg (fun law => SFinite.bind law _)
    (inner_last reads initialSafe drawSafe effectSafe restSafe middleSafe innerSafe
      innerLastSafe table point.1 point.2).symm

theorem conditionalLastThen_refines
    {effect : Code (item :: element :: state :: tables :: context) effectGrade mark}
    (reads : PartialRenaming.renameOption effect
      (((Skip.drop state).lift element).lift item).reading = some effectIn)
    (sourceSafe : Safe source Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (effectSafe : Safe effectIn Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (finishSafe : Safe finish Measure.Set.univ) :
    Rewrite.LawRefines
      (conditionalThen (left := .prob) (right := Grade.join effectGrade restGrade) source
        initial draw (Phrase.bind effect rest) middle finish)
      (conditionalLastThen (effectGrade := effectGrade) (restGrade := restGrade) source initial
        draw effectIn rest middle finish) := by
  have same : effectIn.rename (((Skip.drop state).lift element).lift item).frame = effect :=
    PartialRenaming.rename_of_renameOption effect _ _
      (fun boundVar image =>
        (((Skip.drop state).lift element).lift item).sound boundVar image) reads
  have effectFramed : Safe effect Measure.Set.univ := same ▸ Safe.rename _ _ effectSafe
  have safe :
      Safe
        (conditionalThen (left := .prob) (right := Grade.join effectGrade restGrade) source
          initial draw (Phrase.bind effect rest) middle finish)
        Measure.Set.univ :=
    conditionalThen_safe (left := .prob) (right := Grade.join effectGrade restGrade) sourceSafe
      initialSafe drawSafe (Safe.bind effectFramed restSafe) middleSafe finishSafe
  exact Rewrite.LawRefines.of_meaning_eq safe
    (conditionalLastThen_safe sourceSafe initialSafe drawSafe effectSafe restSafe middleSafe
      finishSafe)
    (conditionalThen_last reads sourceSafe initialSafe drawSafe effectSafe restSafe middleSafe
      finishSafe safe
      (conditionalLastThen_safe sourceSafe initialSafe drawSafe effectSafe restSafe middleSafe
        finishSafe))

end RePPL.Ch.Meaning.Fold.Last
