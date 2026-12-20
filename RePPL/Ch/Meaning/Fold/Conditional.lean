module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Hoist
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Conditional

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Surface.Derived.Fold (seq unit)
open RePPL.Ch.Meaning.FirstOrder.Fold (append kernel)
open RePPL.Ch.Meaning.Fold.Split (plate plate_safe plate_embed plate_weaken_embed listLog)
open RePPL.Ch.Meaning.Fold.Writes (Skip)
open RePPL.Ch.Meaning.Fold.Hoist (Drawn record record_safe record_embed replay replay_safe sited
  sited_safe foldM_sited)
open RePPL.Ch.Meaning.Fold.Laws.Fold (append_safe append_apply)

variable {context : Ctx} {sourceGrade left right : Grade} {element item state tables : Ty}

abbrev Record (element item : Ty) : Ty := .list (Drawn element item)

abbrev Others (element item : Ty) : Ty := .product (Record element item) (Record element item)

def both : Val (Record element item :: Record element item :: context) (Others element item) :=
  ch% front, later ⊢ (front, later)

theorem both_safe :
    Safe (both (context := context) (element := element) (item := item)) Measure.Set.univ :=
  Safe.pair (Safe.var _) (Safe.var _)

def others (draw : Code (element :: context) left item) (front later : Val context (.list element)) :
    Code context (Grade.join left right) (Others element item) :=
  let step := record (right := right) draw
  let drawFront := plate step front
  let drawLater := plate step later
  ch% do
    let before ← drawFront
    let after ← drawLater
    unit (grade := Grade.join left right) (both before after)

def joined :
    Val (Record element item :: tables :: Others element item :: context) (Record element item) :=
  ch% held, tables, middle ⊢ append (append held.1 middle) held.2

theorem joined_safe :
    Safe (joined (context := context) (element := element) (item := item) (tables := tables))
      Measure.Set.univ :=
  append_safe (append_safe (Safe.projectFirst (Safe.var _)) (Safe.var _))
    (Safe.projectSecond (Safe.var _))

def under : Renaming context (tables :: Others element item :: context) :=
  fun {_} boundVar => .tail (.tail boundVar)

def place : Renaming (Record element item :: tables :: context)
    (Record element item :: Record element item :: tables :: Others element item :: context)
  | _, .head => .head
  | _, .tail .head => .tail (.tail .head)
  | _, .tail (.tail boundVar) => .tail (.tail (.tail (.tail boundVar)))

def inner (initial : Code (tables :: context) (Grade.join left right) state)
    (draw : Code (element :: context) left item)
    (body : Code (item :: element :: state :: tables :: context) right state)
    (middle : Val context (.list element)) :
    Code (tables :: Others element item :: context) (Grade.join left right) state :=
  seq ((plate (record (right := right) draw) middle).rename under)
    (seq (unit joined) ((replay (left := left) initial body).rename place))

def conditional (source : Code context sourceGrade tables)
    (initial : Code (tables :: context) (Grade.join left right) state)
    (draw : Code (element :: context) left item)
    (body : Code (item :: element :: state :: tables :: context) right state)
    (middle : Val context (.list element)) :
    Code (Others element item :: context) (Grade.join sourceGrade (Grade.join left right)) state :=
  ch% held ⊢ do
    let tables ← source
    inner initial draw body middle

variable {source : Code context sourceGrade tables}
  {initial : Code (tables :: context) (Grade.join left right) state}
  {draw : Code (element :: context) left item}
  {body : Code (item :: element :: state :: tables :: context) right state}
  {front middle later : Val context (.list element)}

theorem others_safe (drawSafe : Safe draw Measure.Set.univ) (frontSafe : Safe front Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) :
    Safe (others (right := right) draw front later) Measure.Set.univ :=
  Rule.Fold.seq_safe (plate_safe (record_safe drawSafe) frontSafe)
    (Rule.Fold.seq_safe (Safe.rename _ _ (plate_safe (record_safe drawSafe) laterSafe))
      (Rule.Fold.unit_safe both_safe))

theorem inner_safe (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ) :
    Safe (inner (left := left) initial draw body middle) Measure.Set.univ :=
  Rule.Fold.seq_safe (Safe.rename _ _ (plate_safe (record_safe drawSafe) middleSafe))
    (Rule.Fold.seq_safe (Rule.Fold.unit_safe joined_safe)
      (Safe.rename _ _ (replay_safe initialSafe bodySafe)))

@[safe_rule] theorem conditional_safe (sourceSafe : Safe source Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ) :
    Safe (conditional source initial draw body middle) Measure.Set.univ :=
  Safe.bind (Safe.rename _ _ sourceSafe) (inner_safe initialSafe drawSafe bodySafe middleSafe)

theorem others_embed (drawSafe : Safe draw Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (laterSafe : Safe later Measure.Set.univ)
    (safe : Safe (others (right := right) draw front later) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join left right) (space (Others element item))
        (meaning (others (right := right) draw front later) safe input) =
      SFinite.bind
        (kernel (Rule.Fold.stepKernel (record (right := right) draw) (record_safe drawSafe) input)
          (FirstOrder.List.decode (meaning front frontSafe input)) (FirstOrder.List.encode []))
        (SFinite.bindContext
          (Hom.constant (space (Record element item)) (SFinite.object (space (Record element item)))
            (kernel
              (Rule.Fold.stepKernel (record (right := right) draw) (record_safe drawSafe) input)
              (FirstOrder.List.decode (meaning later laterSafe input)) (FirstOrder.List.encode [])))
          (SFinite.unit
            (Space.product (space (Record element item)) (space (Record element item))))) := by
  have recordSafe : Safe (record (right := right) draw) Measure.Set.univ := record_safe drawSafe
  have laterWeak : Safe ((plate (record (right := right) draw) later).weaken (Record element item))
      Measure.Set.univ := Safe.rename _ _ (plate_safe recordSafe laterSafe)
  have pairSafe : Safe (unit (grade := Grade.join left right)
      (both (context := context) (element := element) (item := item))) Measure.Set.univ :=
    Rule.Fold.unit_safe both_safe
  have tailSafe := Rule.Fold.seq_safe laterWeak pairSafe
  refine (Rule.Fold.seq_embed _ _ safe (plate_safe recordSafe frontSafe) tailSafe input).trans ?_
  rw [plate_embed recordSafe frontSafe]
  refine SFinite.bind_congr rfl fun before => ?_
  refine Eq.trans ?_ (Collect.bindContext_constant _ _ before).symm
  refine (Rule.Fold.seq_embed _ _ tailSafe laterWeak pairSafe (before, input)).trans ?_
  rw [plate_weaken_embed recordSafe laterSafe]
  refine SFinite.bind_congr rfl fun behind => ?_
  refine Eq.trans ?_ (Collect.curry_unit before behind).symm
  refine (Rule.Fold.unit_embed both pairSafe both_safe (behind, before, input)).trans ?_
  refine congrArg (SFinite.pure _) ?_
  have paired : Safe
      (Phrase.pair (.var (.tail .head)) (.var .head) :
        Val (Record element item :: Record element item :: context)
          (.product (Record element item) (Record element item)))
      Measure.Set.univ := Safe.pair (Safe.var _) (Safe.var _)
  show meaning (Phrase.pair (.var (.tail .head)) (.var .head)) paired (behind, before, input) =
    (before, behind)
  rw [Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply,
    Safe.Values.var_apply]
  rfl

theorem joined_apply (input : (environment context).Carrier) (table : (space tables).Carrier)
    (pair : (space (Others element item)).Carrier)
    (between : (space (Record element item)).Carrier) :
    meaning (joined (context := context) (element := element) (item := item) (tables := tables))
        joined_safe (between, table, pair, input) =
      (listLog (Drawn element item)).gather (pair, between) := by
  refine (append_apply joined_safe (append_safe (Safe.projectFirst (Safe.var _)) (Safe.var _))
    (Safe.projectSecond (Safe.var _)) _).trans ?_
  rw [append_apply _ (Safe.projectFirst (Safe.var _)) (Safe.var _),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  refine Eq.trans ?_ (show Split.join (Split.join (pair.1, between), pair.2) =
    (listLog (Drawn element item)).gather (pair, between) from rfl)
  rw [Split.join_apply, Split.join_apply]
  rfl

theorem decode_gather (pair : (space (Others element item)).Carrier)
    (between : (space (Record element item)).Carrier) :
    FirstOrder.List.decode ((listLog (Drawn element item)).gather (pair, between)) =
      FirstOrder.List.decode pair.1 ++ FirstOrder.List.decode between ++
        FirstOrder.List.decode pair.2 := by
  show FirstOrder.List.decode (Split.join (Split.join (pair.1, between), pair.2)) = _
  rw [Split.join_apply, Split.join_apply, FirstOrder.List.decode_encode,
    FirstOrder.List.decode_encode]

theorem inner_embed (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ)
    (safe : Safe (inner (left := left) initial draw body middle) Measure.Set.univ)
    (table : (space tables).Carrier) (pair : (space (Others element item)).Carrier)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join left right) (space state)
        (meaning (inner (left := left) initial draw body middle) safe (table, pair, input)) =
      SFinite.bind
        (kernel (Rule.Fold.stepKernel (record (right := right) draw) (record_safe drawSafe) input)
          (FirstOrder.List.decode (meaning middle middleSafe input)) (FirstOrder.List.encode []))
        (Hom.comp
          (Laws.Fold.afterKernel (replay (left := left) initial body)
            (replay_safe initialSafe bodySafe) (table, input))
          (Hom.comp (listLog (Drawn element item)).gather
            (Space.pair (Hom.constant _ _ pair) (Hom.identity (space (Record element item)))))) := by
  have recordSafe : Safe (record (right := right) draw) Measure.Set.univ := record_safe drawSafe
  have plateSafe := plate_safe recordSafe middleSafe
  have movedSafe : Safe ((plate (record (right := right) draw) middle).rename
      (under (tables := tables) (element := element) (item := item))) Measure.Set.univ :=
    Safe.rename _ _ plateSafe
  have replaySafe : Safe (replay (left := left) initial body) Measure.Set.univ :=
    replay_safe initialSafe bodySafe
  have placedSafe : Safe ((replay (left := left) initial body).rename place) Measure.Set.univ :=
    Safe.rename _ _ replaySafe
  have joinSafe : Safe (unit (grade := Grade.join left right)
      (joined (context := context) (element := element) (item := item) (tables := tables)))
      Measure.Set.univ := Rule.Fold.unit_safe joined_safe
  have tailSafe := Rule.Fold.seq_safe joinSafe placedSafe
  refine (Rule.Fold.seq_embed _ _ safe movedSafe tailSafe (table, pair, input)).trans ?_
  have moved : Space.Monad.Laws.embed (Grade.join left right) (space (Record element item))
      (meaning ((plate (record (right := right) draw) middle).rename under) movedSafe
        (table, pair, input)) =
      kernel (Rule.Fold.stepKernel (record (right := right) draw) recordSafe input)
        (FirstOrder.List.decode (meaning middle middleSafe input)) (FirstOrder.List.encode []) :=
    (congrArg (Space.Monad.Laws.embed (Grade.join left right) (space (Record element item)))
      (rename_at _ plateSafe under movedSafe (table, pair, input) input fun _ => rfl)).trans
      (plate_embed recordSafe middleSafe plateSafe input)
  rw [moved]
  refine SFinite.bind_congr rfl fun between => ?_
  refine (Rule.Fold.seq_embed _ _ tailSafe joinSafe placedSafe (between, table, pair, input)).trans
    ?_
  rw [Rule.Fold.unit_embed _ joinSafe joined_safe]
  refine (SFinite.pure_bind _ _).trans ?_
  rw [joined_apply]
  show Space.Monad.Laws.embed (Grade.join left right) (space state)
      (meaning ((replay (left := left) initial body).rename place) placedSafe
        ((listLog (Drawn element item)).gather (pair, between), between, table, pair, input)) =
    Space.Monad.Laws.embed (Grade.join left right) (space state)
      (meaning (replay (left := left) initial body) replaySafe
        ((listLog (Drawn element item)).gather (pair, between), table, input))
  exact congrArg _ (rename_at _ replaySafe place placedSafe _ _ fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail boundVar => cases boundVar <;> rfl)

theorem weaken_apply {ty : Ty} {value : Val context ty} (valueSafe : Safe value Measure.Set.univ)
    (weakSafe : Safe (value.weaken tables) Measure.Set.univ) (table : (space tables).Carrier)
    (input : (environment context).Carrier) :
    meaning (value.weaken tables) weakSafe (table, input) = meaning value valueSafe input :=
  rename_at value valueSafe (Renaming.weaken tables) weakSafe (table, input) input fun _ => rfl

/-- Three lists appended under a binder are split into the three. -/
theorem append_splits (frontSafe : Safe front Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ) (laterSafe : Safe later Measure.Set.univ)
    (rowsSafe : Safe
      (append (front.weaken tables) (append (middle.weaken tables) (later.weaken tables)))
      Measure.Set.univ)
    (table : (space tables).Carrier) (input : (environment context).Carrier) :
    FirstOrder.List.decode
        (meaning
          (append (front.weaken tables) (append (middle.weaken tables) (later.weaken tables)))
          rowsSafe (table, input)) =
      FirstOrder.List.decode (meaning front frontSafe input) ++
          FirstOrder.List.decode (meaning middle middleSafe input) ++
        FirstOrder.List.decode (meaning later laterSafe input) := by
  have frontWeak : Safe (front.weaken tables) Measure.Set.univ := Safe.rename _ _ frontSafe
  have middleWeak : Safe (middle.weaken tables) Measure.Set.univ := Safe.rename _ _ middleSafe
  have laterWeak : Safe (later.weaken tables) Measure.Set.univ := Safe.rename _ _ laterSafe
  rw [append_apply rowsSafe frontWeak (append_safe middleWeak laterWeak) (table, input),
    FirstOrder.List.decode_encode,
    append_apply (append_safe middleWeak laterWeak) middleWeak laterWeak (table, input),
    FirstOrder.List.decode_encode, weaken_apply frontSafe frontWeak table input,
    weaken_apply middleSafe middleWeak table input, weaken_apply laterSafe laterWeak table input]
  exact (List.append_assoc _ _ _).symm

theorem drawn_safe {drawn : Code (element :: state :: tables :: context) left item}
    {inside : Code (element :: tables :: context) left item}
    (readsState : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (drawSafe : Safe draw Measure.Set.univ) : Safe drawn Measure.Set.univ := by
  have insideSame : draw.rename ((Skip.drop tables).lift element).frame = inside :=
    PartialRenaming.rename_of_renameOption inside _ _
      (fun boundVar image => ((Skip.drop tables).lift element).sound boundVar image) readsTables
  subst insideSame
  have drawnSame : (draw.rename ((Skip.drop tables).lift element).frame).rename
      ((Skip.drop state).lift element).frame = drawn :=
    PartialRenaming.rename_of_renameOption drawn _ _
      (fun boundVar image => ((Skip.drop state).lift element).sound boundVar image) readsState
  have insideSafe : Safe (draw.rename ((Skip.drop tables).lift element).frame) Measure.Set.univ :=
    Safe.rename _ _ drawSafe
  exact drawnSame ▸ Safe.rename _ _ insideSafe

/-- **A fold at one value of the bind, with the sites of a block conditioned on
the rest.** The rows are any list that is `front`, `middle` and `later` in
order. The fold is the draws of the front and later rows, then the middle
rows' draws and the rest of every turn over all the draws. -/
theorem foldM_others {drawn : Code (element :: state :: tables :: context) left item}
    {inside : Code (element :: tables :: context) left item}
    {rows : Val (tables :: context) (.list element)}
    (readsState : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) (rowsSafe : Safe rows Measure.Set.univ)
    (splits : ∀ (table : (space tables).Carrier) (input : (environment context).Carrier),
      FirstOrder.List.decode (meaning rows rowsSafe (table, input)) =
        FirstOrder.List.decode (meaning front frontSafe input) ++
            FirstOrder.List.decode (meaning middle middleSafe input) ++
          FirstOrder.List.decode (meaning later laterSafe input))
    (safe : Safe (Code.foldM initial (Phrase.bind drawn body) rows) Measure.Set.univ)
    (exchangedSafe : Safe
      (Phrase.bind ((others (right := right) draw front later).weaken tables)
        ((inner (left := left) initial draw body middle).rename Space.Laws.swap))
      Measure.Set.univ)
    (table : (space tables).Carrier) (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join left right) (space state)
        (meaning (Code.foldM initial (Phrase.bind drawn body) rows) safe (table, input)) =
      Space.Monad.Laws.embed (Grade.join (Grade.join left right) (Grade.join left right))
        (space state)
        (meaning
          (Phrase.bind ((others (right := right) draw front later).weaken tables)
            ((inner (left := left) initial draw body middle).rename Space.Laws.swap))
          exchangedSafe (table, input)) := by
  have insideSame : draw.rename ((Skip.drop tables).lift element).frame = inside :=
    PartialRenaming.rename_of_renameOption inside _ _
      (fun boundVar image => ((Skip.drop tables).lift element).sound boundVar image) readsTables
  subst insideSame
  have insideSafe : Safe (draw.rename ((Skip.drop tables).lift element).frame) Measure.Set.univ :=
    Safe.rename _ _ drawSafe
  have drawnSame : (draw.rename ((Skip.drop tables).lift element).frame).rename
      ((Skip.drop state).lift element).frame = drawn :=
    PartialRenaming.rename_of_renameOption drawn _ _
      (fun boundVar image => ((Skip.drop state).lift element).sound boundVar image) readsState
  have drawnSafe : Safe drawn Measure.Set.univ := drawnSame ▸ Safe.rename _ _ insideSafe
  have frontWeak : Safe (front.weaken tables) Measure.Set.univ := Safe.rename _ _ frontSafe
  have middleWeak : Safe (middle.weaken tables) Measure.Set.univ := Safe.rename _ _ middleSafe
  have laterWeak : Safe (later.weaken tables) Measure.Set.univ := Safe.rename _ _ laterSafe
  have foldSafe : Safe
      (Code.foldM initial (Phrase.bind drawn body)
        (append (front.weaken tables) (append (middle.weaken tables) (later.weaken tables))))
      Measure.Set.univ :=
    Rule.Fold.foldM_safe initialSafe (Safe.bind drawnSafe bodySafe)
      (append_safe frontWeak (append_safe middleWeak laterWeak))
  have recordSafe : Safe (record (right := right) draw) Measure.Set.univ := record_safe drawSafe
  have recordInside : Safe
      (record (right := right) (draw.rename ((Skip.drop tables).lift element).frame))
      Measure.Set.univ := record_safe insideSafe
  have othersSafe : Safe (others (right := right) draw front later) Measure.Set.univ :=
    others_safe drawSafe frontSafe laterSafe
  have innerSafe : Safe (inner (left := left) initial draw body middle) Measure.Set.univ :=
    inner_safe initialSafe drawSafe bodySafe middleSafe
  have replaySafe : Safe (replay (left := left) initial body) Measure.Set.univ :=
    replay_safe initialSafe bodySafe
  have othersWeak : Safe ((others (right := right) draw front later).weaken tables)
      Measure.Set.univ := Safe.rename _ _ othersSafe
  have innerSwapped : Safe ((inner (left := left) initial draw body middle).rename Space.Laws.swap)
      Measure.Set.univ := Safe.rename _ _ innerSafe
  have frontSame : meaning (front.weaken tables) frontWeak (table, input) =
      meaning front frontSafe input := weaken_apply frontSafe frontWeak table input
  have middleSame : meaning (middle.weaken tables) middleWeak (table, input) =
      meaning middle middleSafe input := weaken_apply middleSafe middleWeak table input
  have laterSame : meaning (later.weaken tables) laterWeak (table, input) =
      meaning later laterSafe input := weaken_apply laterSafe laterWeak table input
  have rowsSame : meaning rows rowsSafe (table, input) =
      meaning (append (front.weaken tables) (append (middle.weaken tables) (later.weaken tables)))
        (append_safe frontWeak (append_safe middleWeak laterWeak)) (table, input) := by
    refine (FirstOrder.List.encode_decode _).symm.trans ?_
    refine Eq.trans ?_ (FirstOrder.List.encode_decode _)
    exact congrArg (FirstOrder.List.encode (element := element))
      ((splits table input).trans
        (append_splits frontSafe middleSafe laterSafe
          (append_safe frontWeak (append_safe middleWeak laterWeak)) table input).symm)
  refine (congrArg (Space.Monad.Laws.embed (Grade.join left right) (space state))
    (Laws.foldM_congr safe foldSafe initialSafe (Safe.bind drawnSafe bodySafe) rowsSafe
      initialSafe (Safe.bind drawnSafe bodySafe)
      (append_safe frontWeak (append_safe middleWeak laterWeak)) (table, input) rfl
      (fun _ => rfl) rowsSame)).trans ?_
  rw [foldM_sited readsState initialSafe insideSafe bodySafe frontWeak middleWeak laterWeak foldSafe
    (table, input)]
  refine (Rule.Fold.seq_embed _ _ _
    (Split.split_safe recordInside frontWeak middleWeak laterWeak) replaySafe (table, input)).trans
    ?_
  rw [Split.split_embed recordInside frontWeak middleWeak laterWeak (table, input)]
  refine Eq.trans ?_ (Safe.Meaning.bind_embed_everywhere _ _ exchangedSafe
    othersWeak innerSwapped (table, input)).symm
  have othersLaw : Space.Monad.Laws.embed (Grade.join left right) (space (Others element item))
      (meaning ((others (right := right) draw front later).weaken tables) othersWeak
        (table, input)) =
      SFinite.bind
        (kernel (Rule.Fold.stepKernel (record (right := right) draw) recordSafe input)
          (FirstOrder.List.decode (meaning front frontSafe input)) (FirstOrder.List.encode []))
        (SFinite.bindContext
          (Hom.constant (space (Record element item)) (SFinite.object (space (Record element item)))
            (kernel (Rule.Fold.stepKernel (record (right := right) draw) recordSafe input)
              (FirstOrder.List.decode (meaning later laterSafe input)) (FirstOrder.List.encode [])))
          (SFinite.unit
            (Space.product (space (Record element item)) (space (Record element item))))) :=
    (congrArg (Space.Monad.Laws.embed (Grade.join left right) (space (Others element item)))
      (rename_at (others (right := right) draw front later) othersSafe (Renaming.weaken tables)
        othersWeak (table, input) input fun _ => rfl)).trans
      (others_embed drawSafe frontSafe laterSafe othersSafe input)
  rw [othersLaw]
  have steps : Rule.Fold.stepKernel
      (record (right := right) (draw.rename ((Skip.drop tables).lift element).frame)) recordInside
      (table, input) = Rule.Fold.stepKernel (record (right := right) draw) recordSafe input := by
    funext value
    refine Hom.ext fun log => ?_
    show Space.Monad.Laws.embed (Grade.join left right) (space (Record element item))
        (meaning _ recordInside (value, log, table, input)) =
      Space.Monad.Laws.embed (Grade.join left right) (space (Record element item))
        (meaning _ recordSafe (value, log, input))
    rw [record_embed insideSafe recordInside value log (table, input),
      record_embed drawSafe recordSafe value log input,
      rename_at draw drawSafe _ insideSafe (value, table, input) (value, input) fun boundVar => by
        cases boundVar <;> rfl]
  rw [steps, frontSame, middleSame, laterSame, SFinite.bind_assoc, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun before => ?_
  show SFinite.bind ((listLog (Drawn element item)).gatherAfter _ _ before) _ =
    SFinite.bind (SFinite.bindContext (Hom.constant _ _ _) (SFinite.unit _) before) _
  rw [Collect.Log.gatherAfter_apply, Collect.bindContext_constant, SFinite.bind_assoc,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun behind => ?_
  show SFinite.bind ((listLog (Drawn element item)).gatherMiddle _ before behind) _ =
    SFinite.bind (Space.curry (SFinite.unit _) before behind) _
  rw [Collect.Log.gatherMiddle_apply, Collect.curry_unit, SFinite.pure_bind, SFinite.bind_assoc]
  refine Eq.trans ?_ ((congrArg (Space.Monad.Laws.embed (Grade.join left right) (space state))
    (rename_at (inner (left := left) initial draw body middle) innerSafe Space.Laws.swap
      innerSwapped ((before, behind), table, input) (table, (before, behind), input)
      fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => cases boundVar <;> rfl)).trans
    (inner_embed initialSafe drawSafe bodySafe middleSafe innerSafe table (before, behind)
      input)).symm
  refine SFinite.bind_congr rfl fun between => ?_
  show SFinite.bind ((listLog (Drawn element item)).gatherLast before behind between) _ = _
  rw [Collect.Log.gatherLast_apply]
  exact SFinite.pure_bind _ _


def past : Renaming (state :: tables :: context)
    (state :: tables :: Others element item :: context)
  | _, .head => .head
  | _, .tail .head => .tail .head
  | _, .tail (.tail boundVar) => .tail (.tail (.tail boundVar))

variable {finishGrade : Grade} {result : Ty}

/-- `conditional`, then a continuation that reads the fold's state and the
bound value. -/
def conditionalThen (source : Code context sourceGrade tables)
    (initial : Code (tables :: context) (Grade.join left right) state)
    (draw : Code (element :: context) left item)
    (body : Code (item :: element :: state :: tables :: context) right state)
    (middle : Val context (.list element))
    (finish : Code (state :: tables :: context) finishGrade result) :
    Code (Others element item :: context)
      (Grade.join sourceGrade (Grade.join (Grade.join left right) finishGrade)) result :=
  ch% held ⊢ do
    let tables ← source
    let final ← inner initial draw body middle
    finish.rename past

def presentedThen (source : Code context sourceGrade tables)
    (initial : Code (tables :: context) (Grade.join left right) state)
    (draw : Code (element :: context) left item)
    (body : Code (item :: element :: state :: tables :: context) right state)
    (front middle later : Val context (.list element))
    (finish : Code (state :: tables :: context) finishGrade result) :
    Code context
      (Grade.join (Grade.join left right)
        (Grade.join sourceGrade (Grade.join (Grade.join left right) finishGrade))) result :=
  ch% do
    let held ← others (right := right) draw front later
    conditionalThen source initial draw body middle finish

variable {finish : Code (state :: tables :: context) finishGrade result}

theorem conditionalThen_safe (sourceSafe : Safe source Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (finishSafe : Safe finish Measure.Set.univ) :
    Safe (conditionalThen source initial draw body middle finish) Measure.Set.univ :=
  Safe.bind (Safe.rename _ _ sourceSafe)
    (Safe.bind (inner_safe initialSafe drawSafe bodySafe middleSafe) (Safe.rename _ _ finishSafe))

theorem presentedThen_safe (sourceSafe : Safe source Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (frontSafe : Safe front Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ) (laterSafe : Safe later Measure.Set.univ)
    (finishSafe : Safe finish Measure.Set.univ) :
    Safe (presentedThen source initial draw body front middle later finish) Measure.Set.univ :=
  Safe.bind (others_safe drawSafe frontSafe laterSafe)
    (conditionalThen_safe sourceSafe initialSafe drawSafe bodySafe middleSafe finishSafe)

/-- **A fold under a bind and before a continuation, with the sites of a block
conditioned on the rest.** The fold has a continuation after it that reads
the state and the bound value, as a model that returns more than its state
has. The continuation stays last: the others' draws pass the
bind, and nothing passes the continuation. -/
theorem foldM_conditionalThen {drawn : Code (element :: state :: tables :: context) left item}
    {inside : Code (element :: tables :: context) left item}
    {rows : Val (tables :: context) (.list element)}
    (readsState : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some inside)
    (readsTables : PartialRenaming.renameOption inside ((Skip.drop tables).lift element).reading =
      some draw)
    (sourceSafe : Safe source Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) (finishSafe : Safe finish Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (splits : ∀ (table : (space tables).Carrier) (input : (environment context).Carrier),
      FirstOrder.List.decode (meaning rows rowsSafe (table, input)) =
        FirstOrder.List.decode (meaning front frontSafe input) ++
            FirstOrder.List.decode (meaning middle middleSafe input) ++
          FirstOrder.List.decode (meaning later laterSafe input))
    (safe : Safe
      (Phrase.bind source
        (Phrase.bind (Code.foldM initial (Phrase.bind drawn body) rows) finish))
      Measure.Set.univ)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed
        (Grade.join sourceGrade (Grade.join (Grade.join left right) finishGrade)) (space result)
        (meaning
          (Phrase.bind source
            (Phrase.bind (Code.foldM initial (Phrase.bind drawn body) rows) finish))
          safe input) =
      Space.Monad.Laws.embed
        (Grade.join (Grade.join left right)
          (Grade.join sourceGrade (Grade.join (Grade.join left right) finishGrade)))
        (space result)
        (meaning (presentedThen source initial draw body front middle later finish)
          (presentedThen_safe sourceSafe initialSafe drawSafe bodySafe frontSafe middleSafe
            laterSafe finishSafe)
          input) := by
  have drawnSafe : Safe drawn Measure.Set.univ := drawn_safe readsState readsTables drawSafe
  have rowsFoldSafe : Safe (Code.foldM initial (Phrase.bind drawn body) rows) Measure.Set.univ :=
    Rule.Fold.foldM_safe initialSafe (Safe.bind drawnSafe bodySafe) rowsSafe
  have thenSafe : Safe (Phrase.bind (Code.foldM initial (Phrase.bind drawn body) rows) finish)
      Measure.Set.univ := Safe.bind rowsFoldSafe finishSafe
  have othersSafe : Safe (others (right := right) draw front later) Measure.Set.univ :=
    others_safe drawSafe frontSafe laterSafe
  have innerSafe : Safe (inner (left := left) initial draw body middle) Measure.Set.univ :=
    inner_safe initialSafe drawSafe bodySafe middleSafe
  have othersWeak : Safe ((others (right := right) draw front later).weaken tables)
      Measure.Set.univ := Safe.rename _ _ othersSafe
  have innerSwapped : Safe ((inner (left := left) initial draw body middle).rename Space.Laws.swap)
      Measure.Set.univ := Safe.rename _ _ innerSafe
  have pastSafe : Safe (finish.rename (past (element := element) (item := item)))
      Measure.Set.univ := Safe.rename _ _ finishSafe
  have restSafe : Safe
      (Phrase.bind (inner (left := left) initial draw body middle)
        (finish.rename (past (element := element) (item := item))))
      Measure.Set.univ := Safe.bind innerSafe pastSafe
  have restSwapped : Safe
      ((Phrase.bind (inner (left := left) initial draw body middle)
        (finish.rename (past (element := element) (item := item)))).rename Space.Laws.swap)
      Measure.Set.univ := Safe.rename _ _ restSafe
  have exchangedSafe : Safe
      (Phrase.bind source
        (Phrase.bind ((others (right := right) draw front later).weaken tables)
          ((Phrase.bind (inner (left := left) initial draw body middle)
            (finish.rename (past (element := element) (item := item)))).rename Space.Laws.swap)))
      Measure.Set.univ := Safe.bind sourceSafe (Safe.bind othersWeak restSwapped)
  have exchanged :
      Space.Monad.Laws.embed
          (Grade.join (Grade.join left right)
            (Grade.join sourceGrade (Grade.join (Grade.join left right) finishGrade)))
          (space result)
          (meaning (presentedThen source initial draw body front middle later finish)
            (presentedThen_safe sourceSafe initialSafe drawSafe bodySafe frontSafe middleSafe
              laterSafe finishSafe)
            input) =
        Space.Monad.Laws.embed
          (Grade.join sourceGrade
            (Grade.join (Grade.join left right) (Grade.join (Grade.join left right) finishGrade)))
          (space result)
          (meaning
            (Phrase.bind source
              (Phrase.bind ((others (right := right) draw front later).weaken tables)
                ((Phrase.bind (inner (left := left) initial draw body middle)
                  (finish.rename (past (element := element) (item := item)))).rename
                    Space.Laws.swap)))
            exchangedSafe input) :=
    (congrArg
      (fun hom => Space.Monad.Laws.embed
        (Grade.join (Grade.join left right)
          (Grade.join sourceGrade (Grade.join (Grade.join left right) finishGrade)))
        (space result) (hom input))
      (Safe.Equations.bind_exchange (others (right := right) draw front later) source
        (Phrase.bind (inner (left := left) initial draw body middle)
          (finish.rename (past (element := element) (item := item))))
        (presentedThen_safe sourceSafe initialSafe drawSafe bodySafe frontSafe middleSafe laterSafe
          finishSafe)
        othersSafe sourceSafe restSafe)).trans (Space.Laws.embed_transport _ _ input)
  refine (Safe.Meaning.bind_embed_everywhere source _ safe sourceSafe thenSafe input).trans ?_
  refine Eq.trans ?_ (exchanged.trans (Safe.Meaning.bind_embed_everywhere source _ exchangedSafe
    sourceSafe (Safe.bind othersWeak restSwapped) input)).symm
  refine SFinite.bind_congr rfl fun table => ?_
  show Space.Monad.Laws.embed (Grade.join (Grade.join left right) finishGrade) (space result)
      (meaning _ thenSafe (table, input)) =
    Space.Monad.Laws.embed
      (Grade.join (Grade.join left right) (Grade.join (Grade.join left right) finishGrade))
      (space result) (meaning _ (Safe.bind othersWeak restSwapped) (table, input))
  refine (Safe.Meaning.bind_embed_everywhere _ _ thenSafe rowsFoldSafe finishSafe
    (table, input)).trans ?_
  refine Eq.trans ?_ (Safe.Meaning.bind_embed_everywhere _ _ (Safe.bind othersWeak restSwapped)
    othersWeak restSwapped (table, input)).symm
  rw [foldM_others readsState readsTables initialSafe drawSafe bodySafe frontSafe middleSafe
      laterSafe rowsSafe splits rowsFoldSafe (Safe.bind othersWeak innerSwapped) table input,
    Safe.Meaning.bind_embed_everywhere _ _ (Safe.bind othersWeak innerSwapped) othersWeak
      innerSwapped (table, input),
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun pair => ?_
  have innerSame : meaning ((inner (left := left) initial draw body middle).rename Space.Laws.swap)
      innerSwapped (pair, table, input) =
      meaning (inner (left := left) initial draw body middle) innerSafe (table, pair, input) :=
    rename_at (inner (left := left) initial draw body middle) innerSafe Space.Laws.swap
      innerSwapped (pair, table, input) (table, pair, input) fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => cases boundVar <;> rfl
  have restSame : meaning
      ((Phrase.bind (inner (left := left) initial draw body middle)
        (finish.rename (past (element := element) (item := item)))).rename Space.Laws.swap)
      restSwapped (pair, table, input) =
      meaning
        (Phrase.bind (inner (left := left) initial draw body middle)
          (finish.rename (past (element := element) (item := item))))
        restSafe (table, pair, input) :=
    rename_at _ restSafe Space.Laws.swap restSwapped (pair, table, input) (table, pair, input)
      fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => cases boundVar <;> rfl
  show SFinite.bind
      (Space.Monad.Laws.embed (Grade.join left right) (space state)
        (meaning ((inner (left := left) initial draw body middle).rename Space.Laws.swap)
          innerSwapped (pair, table, input))) _ =
    Space.Monad.Laws.embed (Grade.join (Grade.join left right) finishGrade) (space result)
      (meaning
        ((Phrase.bind (inner (left := left) initial draw body middle)
          (finish.rename (past (element := element) (item := item)))).rename Space.Laws.swap)
        restSwapped (pair, table, input))
  rw [innerSame, restSame]
  refine Eq.trans ?_ (Safe.Meaning.bind_embed_everywhere _ _ restSafe innerSafe pastSafe
    (table, pair, input)).symm
  refine SFinite.bind_congr rfl fun final => ?_
  show Space.Monad.Laws.embed finishGrade (space result)
      (meaning finish finishSafe (final, table, input)) =
    Space.Monad.Laws.embed finishGrade (space result)
      (meaning (finish.rename (past (element := element) (item := item))) pastSafe
        (final, table, pair, input))
  exact congrArg _ (rename_at finish finishSafe past pastSafe (final, table, pair, input)
    (final, table, input) fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar => cases boundVar <;> rfl).symm

section Returning

variable {target : Ctx} {grade codeGrade unitGrade : Grade} {first second : Ty}

theorem bind_unit_embed (code : Code target grade first) (codeSafe : Safe code Measure.Set.univ)
    (safe : Safe (Phrase.bind code (unit (grade := unitGrade) (.var .head))) Measure.Set.univ)
    (input : (environment target).Carrier) :
    Space.Monad.Laws.embed (Grade.join grade unitGrade) (space first)
        (meaning (Phrase.bind code (unit (grade := unitGrade) (.var .head))) safe input) =
      Space.Monad.Laws.embed grade (space first) (meaning code codeSafe input) := by
  have unitSafe : Safe (unit (grade := unitGrade) (.var .head : Val (first :: target) first))
      Measure.Set.univ := Rule.Fold.unit_safe (Safe.var _)
  refine (Safe.Meaning.bind_embed_everywhere code _ safe codeSafe unitSafe input).trans ?_
  refine (SFinite.bind_congr (right := SFinite.unit (space first)) rfl fun value => ?_).trans
    (SFinite.bind_unit _)
  show Space.Monad.Laws.embed unitGrade (space first)
      (meaning (unit (grade := unitGrade) (.var .head : Val (first :: target) first)) unitSafe
        (value, input)) =
    SFinite.pure (space first) value
  rw [Rule.Fold.unit_embed _ unitSafe (Safe.var _) (value, input)]
  exact congrArg (SFinite.pure (space first))
    ((Safe.Values.var_apply (context := first :: target) Var.head (Safe.var _)
      (value, input)).trans rfl)

theorem bind_bind_unit_embed (opening : Code target grade first)
    (code : Code (first :: target) codeGrade second)
    (openingSafe : Safe opening Measure.Set.univ) (codeSafe : Safe code Measure.Set.univ)
    (safe : Safe (Phrase.bind opening code) Measure.Set.univ)
    (unitSafe : Safe
      (Phrase.bind opening (Phrase.bind code (unit (grade := unitGrade) (.var .head))))
      Measure.Set.univ)
    (input : (environment target).Carrier) :
    Space.Monad.Laws.embed (Grade.join grade (Grade.join codeGrade unitGrade)) (space second)
        (meaning (Phrase.bind opening (Phrase.bind code (unit (grade := unitGrade) (.var .head))))
          unitSafe input) =
      Space.Monad.Laws.embed (Grade.join grade codeGrade) (space second)
        (meaning (Phrase.bind opening code) safe input) := by
  have restSafe : Safe (Phrase.bind code (unit (grade := unitGrade) (.var .head)))
      Measure.Set.univ := Safe.bind codeSafe (Rule.Fold.unit_safe (Safe.var _))
  refine (Safe.Meaning.bind_embed_everywhere opening _ unitSafe openingSafe restSafe input).trans
    ?_
  refine Eq.trans ?_
    (Safe.Meaning.bind_embed_everywhere opening _ safe openingSafe codeSafe input).symm
  exact SFinite.bind_congr rfl fun value => bind_unit_embed code codeSafe restSafe (value, input)

end Returning

theorem conditionalThen_unit_embed {unitGrade : Grade} (sourceSafe : Safe source Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (safe : Safe (conditional source initial draw body middle) Measure.Set.univ)
    (thenSafe : Safe
      (conditionalThen source initial draw body middle (unit (grade := unitGrade) (.var .head)))
      Measure.Set.univ)
    (pair : (space (Others element item)).Carrier) (input : (environment context).Carrier) :
    Space.Monad.Laws.embed
        (Grade.join sourceGrade (Grade.join (Grade.join left right) unitGrade)) (space state)
        (meaning
          (conditionalThen source initial draw body middle
            (unit (grade := unitGrade) (.var .head)))
          thenSafe (pair, input)) =
      Space.Monad.Laws.embed (Grade.join sourceGrade (Grade.join left right)) (space state)
        (meaning (conditional source initial draw body middle) safe (pair, input)) := by
  have weakSafe : Safe (source.weaken (Others element item)) Measure.Set.univ :=
    Safe.rename _ _ sourceSafe
  have innerSafe : Safe (inner (left := left) initial draw body middle) Measure.Set.univ :=
    inner_safe initialSafe drawSafe bodySafe middleSafe
  have unitSafe : Safe
      (unit (grade := unitGrade) (.var .head : Val (state :: tables :: context) state))
      Measure.Set.univ := Rule.Fold.unit_safe (Safe.var _)
  have pastSafe : Safe
      ((unit (grade := unitGrade) (.var .head : Val (state :: tables :: context) state)).rename
        (past (element := element) (item := item)))
      Measure.Set.univ := Safe.rename _ _ unitSafe
  have restSafe : Safe
      (Phrase.bind (inner (left := left) initial draw body middle)
        ((unit (grade := unitGrade) (.var .head : Val (state :: tables :: context) state)).rename
          (past (element := element) (item := item))))
      Measure.Set.univ := Safe.bind innerSafe pastSafe
  have opened : Space.Monad.Laws.embed
      (Grade.join sourceGrade (Grade.join (Grade.join left right) unitGrade)) (space state)
      (meaning
        (conditionalThen source initial draw body middle
          (unit (grade := unitGrade) (.var .head)))
        thenSafe (pair, input)) = _ :=
    Safe.Meaning.bind_embed_everywhere (source.weaken (Others element item))
      (Phrase.bind (inner (left := left) initial draw body middle)
        ((unit (grade := unitGrade) (.var .head : Val (state :: tables :: context) state)).rename
          (past (element := element) (item := item))))
      thenSafe weakSafe restSafe (pair, input)
  have plain : Space.Monad.Laws.embed (Grade.join sourceGrade (Grade.join left right))
      (space state) (meaning (conditional source initial draw body middle) safe (pair, input)) =
      _ :=
    Safe.Meaning.bind_embed_everywhere (source.weaken (Others element item))
      (inner (left := left) initial draw body middle) safe weakSafe innerSafe (pair, input)
  rw [opened, plain]
  refine SFinite.bind_congr rfl fun table => ?_
  show Space.Monad.Laws.embed (Grade.join (Grade.join left right) unitGrade) (space state)
      (meaning
        (Phrase.bind (inner (left := left) initial draw body middle)
          ((unit (grade := unitGrade)
            (.var .head : Val (state :: tables :: context) state)).rename
            (past (element := element) (item := item))))
        restSafe (table, pair, input)) =
    Space.Monad.Laws.embed (Grade.join left right) (space state)
      (meaning (inner (left := left) initial draw body middle) innerSafe (table, pair, input))
  rw [Safe.Meaning.bind_embed_everywhere _ _ restSafe innerSafe pastSafe (table, pair, input)]
  refine (SFinite.bind_congr (right := SFinite.unit (space state)) rfl fun final => ?_).trans
    (SFinite.bind_unit _)
  show Space.Monad.Laws.embed unitGrade (space state)
      (meaning
        ((unit (grade := unitGrade) (.var .head : Val (state :: tables :: context) state)).rename
          (past (element := element) (item := item)))
        pastSafe (final, table, pair, input)) =
    SFinite.pure (space state) final
  rw [rename_at
      (unit (grade := unitGrade) (.var .head : Val (state :: tables :: context) state)) unitSafe
      past pastSafe (final, table, pair, input) (final, table, input)
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => cases boundVar <;> rfl),
    Rule.Fold.unit_embed _ unitSafe (Safe.var _) (final, table, input)]
  exact congrArg (SFinite.pure (space state))
    ((Safe.Values.var_apply (context := state :: tables :: context) Var.head (Safe.var _)
      (final, table, input)).trans rfl)

end RePPL.Ch.Meaning.Fold.Conditional
