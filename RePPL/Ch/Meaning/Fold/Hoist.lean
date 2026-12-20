module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Writes

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Hoist

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Surface.Derived.Fold (seq unit)
open RePPL.Ch.Meaning.FirstOrder.Fold (append kernel kernel_append kernel_cons_apply mapSubst)
open RePPL.Ch.Meaning.Fold.Split (plate plate_safe listLog)
open RePPL.Ch.Meaning.Fold.Writes (Skip)
open RePPL.Ch.Meaning.Fold.Laws.Fold (append_safe append_apply mapSubst_safe)

variable {context : Ctx} {left right : Grade} {element item state : Ty}

abbrev Drawn (element item : Ty) : Ty := .product element item

def entry : Val (item :: element :: .list (Drawn element item) :: context)
    (.list (Drawn element item)) := ch% log, x, sample ⊢ append log [(x, sample)]

theorem entry_safe :
    Safe (entry (context := context) (element := element) (item := item)) Measure.Set.univ :=
  append_safe (Safe.var _) (Safe.listCons (Safe.pair (Safe.var _) (Safe.var _)) Safe.listNil)

def record (draw : Code (element :: context) left item) :
    Code (element :: .list (Drawn element item) :: context) (Grade.join left right)
      (.list (Drawn element item)) :=
  let sample := draw.rename ((Skip.drop (.list (Drawn element item))).lift element).frame
  ch% do
    let drawn ← sample
    unit (grade := right) entry

def label : Val (Drawn element item :: state :: context) item := ch% drawn ⊢ drawn.2

def row : Val (Drawn element item :: context) element := ch% drawn ⊢ drawn.1

def given (body : Code (item :: element :: state :: context) right state) :
    Code (Drawn element item :: state :: context) (Grade.join left right) state :=
  let continueWithRow := body.subst (Substitution.lift (mapSubst (state := state) row))
  ch% do
    let drawn ← unit (grade := left) label
    continueWithRow

def replay (initial : Code context (Grade.join left right) state)
    (body : Code (item :: element :: state :: context) right state) :
    Code (.list (Drawn element item) :: context) (Grade.join left right) state :=
  let step := (given (left := left) body).rename
    (Renaming.lift (Renaming.lift (Renaming.weaken (.list (Drawn element item)))))
  ch% log ⊢ Code.foldM initial step log

def hoisted (initial : Code context (Grade.join left right) state)
    (draw : Code (element :: context) left item)
    (body : Code (item :: element :: state :: context) right state)
    (rows : Val context (.list element)) : Code context (Grade.join left right) state :=
  seq (plate (record (right := right) draw) rows) (replay (left := left) initial body)

variable {initial : Code context (Grade.join left right) state}
  {draw : Code (element :: context) left item}
  {body : Code (item :: element :: state :: context) right state}
  {rows : Val context (.list element)}

theorem record_safe (drawSafe : Safe draw Measure.Set.univ) :
    Safe (record (right := right) draw) Measure.Set.univ :=
  Safe.bind (Safe.rename _ _ drawSafe) (Rule.Fold.unit_safe entry_safe)

theorem images {ty : Ty} (boundVar : Var (item :: element :: state :: context) ty) :
    Safe (Substitution.lift (mapSubst (state := state)
      (row (context := context) (element := element) (item := item))) boundVar)
      Measure.Set.univ := by
  cases boundVar with
  | head => exact Safe.var _
  | tail boundVar =>
      exact Safe.rename _ _ (mapSubst_safe (Safe.projectFirst (Safe.var _)) boundVar)

theorem given_safe (bodySafe : Safe body Measure.Set.univ) :
    Safe (given (left := left) body) Measure.Set.univ :=
  Safe.bind (Rule.Fold.unit_safe (Safe.projectSecond (Safe.var _)))
    (Safe.subst body _ images bodySafe)

theorem replay_safe (initialSafe : Safe initial Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) :
    Safe (replay (left := left) initial body) Measure.Set.univ :=
  Rule.Fold.foldM_safe (Safe.rename _ _ initialSafe)
    (Safe.rename _ _ (given_safe bodySafe)) (Safe.var _)

theorem hoisted_safe (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ) :
    Safe (hoisted initial draw body rows) Measure.Set.univ :=
  Rule.Fold.seq_safe (plate_safe (record_safe drawSafe) rowsSafe)
    (replay_safe initialSafe bodySafe)

noncomputable def rest (body : Code (item :: element :: state :: context) right state)
    (bodySafe : Safe body Measure.Set.univ) (input : (environment context).Carrier)
    (value : (space element).Carrier) :
    Hom (Space.product (space item) (space state)) (SFinite.object (space state)) :=
  Hom.comp
    (Hom.comp (Space.Monad.Laws.embed right (space state)) (meaning body bodySafe))
    (Space.pair (Space.first _ _)
      (Space.pair (Hom.constant _ _ value)
        (Space.pair (Space.second _ _) (Hom.constant _ _ input))))

noncomputable def replayKernel (body : Code (item :: element :: state :: context) right state)
    (bodySafe : Safe body Measure.Set.univ) (input : (environment context).Carrier)
    (drawn : (space element).Carrier × (space item).Carrier) :
    Hom (space state) (SFinite.object (space state)) :=
  Space.curry (rest body bodySafe input drawn.1) drawn.2

theorem record_embed (drawSafe : Safe draw Measure.Set.univ)
    (safe : Safe (record (right := right) draw) Measure.Set.univ)
    (value : (space element).Carrier) (log : (space (.list (Drawn element item))).Carrier)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join left right) (space (.list (Drawn element item)))
        (meaning (record (right := right) draw) safe (value, log, input)) =
      SFinite.bind (Space.Monad.Laws.embed left (space item) (meaning draw drawSafe (value, input)))
        (Hom.comp ((listLog (Drawn element item)).writeAt log)
          (Space.pair (Hom.constant _ _ value) (Hom.identity (space item)))) := by
  have renamed : Safe (draw.rename ((Skip.drop (.list (Drawn element item))).lift element).frame)
      Measure.Set.univ := Safe.rename _ _ drawSafe
  have unitSafe : Safe (unit (grade := right)
      (entry (context := context) (element := element) (item := item))) Measure.Set.univ :=
    Rule.Fold.unit_safe entry_safe
  refine (bind_embed_everywhere _ _ safe renamed unitSafe (value, log, input)).trans ?_
  rw [rename_at draw drawSafe _ renamed (value, log, input) (value, input) fun boundVar => by
    cases boundVar <;> rfl]
  refine SFinite.bind_congr rfl fun drawn => ?_
  show Space.Monad.Laws.embed right (space (.list (Drawn element item)))
      (meaning (unit (grade := right) entry) unitSafe (drawn, value, log, input)) =
    SFinite.pure _ (Split.write (log, (value, drawn)))
  rw [Rule.Fold.unit_embed _ unitSafe entry_safe, Split.write_apply]
  refine congrArg (SFinite.pure _) ?_
  refine (append_apply entry_safe (Safe.var _)
    (Safe.listCons (Safe.pair (Safe.var _) (Safe.var _)) Safe.listNil) _).trans ?_
  rw [Safe.Values.var_apply,
    Safe.Rules.listCons_apply _ _ _ (Safe.pair (Safe.var _) (Safe.var _)) Safe.listNil,
    FirstOrder.List.decode_encode, Safe.Rules.listNil_apply, FirstOrder.List.decode_encode,
    Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply,
    Safe.Values.var_apply]
  rfl

theorem given_embed (bodySafe : Safe body Measure.Set.univ)
    (safe : Safe (given (left := left) body) Measure.Set.univ)
    (drawn : (space element).Carrier × (space item).Carrier) (point : (space state).Carrier)
    (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join left right) (space state)
        (meaning (given (left := left) body) safe (drawn, point, input)) =
      replayKernel body bodySafe input drawn point := by
  have labelSafe : Safe (label (context := context) (element := element) (item := item)
      (state := state)) Measure.Set.univ := Safe.projectSecond (Safe.var _)
  have rowSafe : Safe (row (context := context) (element := element) (item := item))
      Measure.Set.univ := Safe.projectFirst (Safe.var _)
  have substituted := Safe.subst body _ images bodySafe
  refine (bind_embed_everywhere _ _ safe (Rule.Fold.unit_safe labelSafe) substituted
    (drawn, point, input)).trans ?_
  rw [Rule.Fold.unit_embed _ _ labelSafe]
  refine (SFinite.pure_bind _ _).trans ?_
  have labelled : meaning (label (context := context) (element := element) (item := item)
      (state := state)) labelSafe (drawn, point, input) = drawn.2 :=
    (Safe.Rules.projectSecond_apply _ _ (Safe.var _) _).trans
      (congrArg Prod.snd (Safe.Values.var_apply _ _ _))
  rw [labelled]
  show Space.Monad.Laws.embed right (space state) (meaning (body.subst _) substituted
      (drawn.2, drawn, point, input)) =
    Space.Monad.Laws.embed right (space state)
      (meaning body bodySafe (drawn.2, drawn.1, point, input))
  refine congrArg _ (subst_at body bodySafe _ images substituted _ _ fun boundVar => ?_)
  cases boundVar with
  | head => exact Safe.Values.var_apply _ _ _
  | tail boundVar =>
      refine (rename_at _ (mapSubst_safe rowSafe boundVar) (Renaming.weaken item) _
        (drawn.2, drawn, point, input) (drawn, point, input) fun _ => rfl).trans ?_
      cases boundVar with
      | head =>
          refine (rename_at row rowSafe (Renaming.lift (Renaming.weaken state))
            (Safe.rename _ _ rowSafe) (drawn, point, input) (drawn, input) fun inner => by
              cases inner <;> rfl).trans ?_
          exact (Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
            (congrArg Prod.fst (Safe.Values.var_apply _ _ _))
      | tail boundVar => exact Safe.Values.var_apply _ _ _

theorem replay_embed (initialSafe : Safe initial Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (safe : Safe (replay (left := left) initial body) Measure.Set.univ)
    (log : (space (.list (Drawn element item))).Carrier) (input : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join left right) (space state)
        (meaning (replay (left := left) initial body) safe (log, input)) =
      SFinite.bind
        (Space.Monad.Laws.embed (Grade.join left right) (space state)
          (meaning initial initialSafe input))
        (kernel (replayKernel body bodySafe input) (FirstOrder.List.decode log)) := by
  have givenSafe : Safe (given (left := left) body) Measure.Set.univ := given_safe bodySafe
  have renamedGiven : Safe ((given (left := left) body).rename
      (Renaming.lift (Renaming.lift (Renaming.weaken (.list (Drawn element item))))))
      Measure.Set.univ := Safe.rename _ _ givenSafe
  have renamedInitial : Safe (initial.weaken (.list (Drawn element item))) Measure.Set.univ :=
    Safe.rename _ _ initialSafe
  refine (Rule.foldM_embed _ _ _ safe renamedInitial renamedGiven (Safe.var _) (log, input)).trans
    ?_
  have weakened : meaning (initial.weaken (.list (Drawn element item))) renamedInitial
      (log, input) = meaning initial initialSafe input :=
    rename_at initial initialSafe (Renaming.weaken _) renamedInitial (log, input) input
      fun _ => rfl
  rw [weakened, Safe.Values.var_apply]
  have steps : Rule.Fold.stepKernel _ renamedGiven (log, input) =
      replayKernel body bodySafe input := by
    funext drawn
    refine Hom.ext fun point => ?_
    show Space.Monad.Laws.embed (Grade.join left right) (space state)
      (meaning _ renamedGiven (drawn, point, log, input)) = _
    rw [rename_at (given (left := left) body) givenSafe _ renamedGiven (drawn, point, log, input)
      (drawn, point, input) fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => cases boundVar <;> rfl]
    exact given_embed bodySafe givenSafe drawn point input
  show SFinite.bind _
    (kernel (Rule.Fold.stepKernel _ renamedGiven (log, input)) (FirstOrder.List.decode log)) = _
  rw [steps]

theorem foldM_hoist_frame (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (safe : Safe
      (Code.foldM initial
        (Phrase.bind (draw.rename ((Skip.drop state).lift element).frame) body) rows)
      Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning
        (Code.foldM initial
          (Phrase.bind (draw.rename ((Skip.drop state).lift element).frame) body) rows)
        safe input =
      meaning (hoisted initial draw body rows)
        (hoisted_safe initialSafe drawSafe bodySafe rowsSafe) input := by
  have renamed : Safe (draw.rename ((Skip.drop state).lift element).frame) Measure.Set.univ :=
    Safe.rename _ _ drawSafe
  have stepSafe : Safe (Phrase.bind (draw.rename ((Skip.drop state).lift element).frame) body)
      Measure.Set.univ := Safe.bind renamed bodySafe
  have recordSafe : Safe (record (right := right) draw) Measure.Set.univ := record_safe drawSafe
  have replaySafe : Safe (replay (left := left) initial body) Measure.Set.univ :=
    replay_safe initialSafe bodySafe
  have emptySafe : Safe (unit (grade := Grade.join left right)
      (.listNil : Val context (.list (Drawn element item)))) Measure.Set.univ :=
    Rule.Fold.unit_safe Safe.listNil
  refine Eq.trans ?_ (Laws.foldM_fusion (unit .listNil) (record (right := right) draw)
    (replay (left := left) initial body) _ rows emptySafe recordSafe replaySafe stepSafe rowsSafe
    input fun value _ log => ?_).symm
  · refine Space.Monad.Laws.embed_injective _ _ ?_
    refine (Rule.foldM_embed initial _ rows safe initialSafe stepSafe rowsSafe input).trans ?_
    refine Eq.trans ?_ (Rule.foldM_embed _ _ rows _ (Rule.Fold.seq_safe emptySafe replaySafe)
      stepSafe rowsSafe input).symm
    refine congrArg (fun law => SFinite.bind law _) ?_
    refine Eq.trans ?_ (Rule.Fold.seq_embed _ _ _ emptySafe replaySafe input).symm
    rw [Rule.Fold.unit_embed _ emptySafe Safe.listNil, Safe.Rules.listNil_apply]
    refine Eq.trans ?_ (SFinite.pure_bind _ _).symm
    show _ = Space.Monad.Laws.embed (Grade.join left right) (space state)
      (meaning (replay (left := left) initial body) replaySafe (FirstOrder.List.encode [], input))
    rw [replay_embed initialSafe bodySafe, FirstOrder.List.decode_encode]
    exact (SFinite.bind_unit _).symm
  · rw [record_embed drawSafe recordSafe value log input, SFinite.bind_assoc,
      replay_embed initialSafe bodySafe replaySafe log input]
    have before : ∀ drawn,
        (Hom.comp
          (SFinite.extend (Laws.Fold.afterKernel (replay (left := left) initial body) replaySafe
            input))
          (Hom.comp ((listLog (Drawn element item)).writeAt log)
            (Space.pair (Hom.constant _ _ value) (Hom.identity (space item))))) drawn =
        (SFinite.bindContext
          (Hom.constant (space item) (SFinite.object (space state))
            (SFinite.bind
              (Space.Monad.Laws.embed (Grade.join left right) (space state)
                (meaning initial initialSafe input))
              (kernel (replayKernel body bodySafe input) (FirstOrder.List.decode log))))
          (rest body bodySafe input value)) drawn := fun drawn => by
      refine Eq.trans ?_ (SFinite.bindContext_apply _ _ drawn).symm
      refine (SFinite.pure_bind (Split.write (log, (value, drawn))) _).trans ?_
      show Space.Monad.Laws.embed (Grade.join left right) (space state)
        (meaning (replay (left := left) initial body) replaySafe
          (Split.write (log, (value, drawn)), input)) = _
      rw [replay_embed initialSafe bodySafe, Split.write_apply, FirstOrder.List.decode_encode]
      refine Eq.trans ?_ (SFinite.bind_assoc _ _ _).symm
      refine SFinite.bind_congr rfl fun point => ?_
      refine (kernel_append _ _ _ point).trans ?_
      refine SFinite.bind_congr rfl fun later => ?_
      refine (kernel_cons_apply _ _ _ later).trans ?_
      exact SFinite.bind_unit _
    have after : ∀ point,
        Rule.Fold.stepKernel
          (Phrase.bind (draw.rename ((Skip.drop state).lift element).frame) body) stepSafe input
          value point =
        (SFinite.bindContext
          (Hom.constant (space state) (SFinite.object (space item))
            (Space.Monad.Laws.embed left (space item) (meaning draw drawSafe (value, input))))
          (Hom.comp (rest body bodySafe input value) (Space.swap (space state) (space item))))
          point := fun point => by
      refine Eq.trans ?_ (SFinite.bindContext_apply _ _ point).symm
      show Space.Monad.Laws.embed (Grade.join left right) (space state)
        (meaning _ stepSafe (value, point, input)) = _
      refine (bind_embed_everywhere _ _ stepSafe renamed bodySafe (value, point, input)).trans ?_
      rw [rename_at draw drawSafe _ renamed (value, point, input) (value, input) fun boundVar => by
        cases boundVar <;> rfl]
      exact SFinite.bind_congr rfl fun _ => rfl
    refine (SFinite.bind_congr rfl before).trans ?_
    refine Eq.trans ?_ (SFinite.bind_congr rfl after).symm
    exact SFinite.bind_comm _ _ (rest body bodySafe input value)

theorem foldM_hoist {drawn : Code (element :: state :: context) left item}
    (reads : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some draw)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (rowsSafe : Safe rows Measure.Set.univ)
    (safe : Safe (Code.foldM initial (Phrase.bind drawn body) rows) Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (Code.foldM initial (Phrase.bind drawn body) rows) safe input =
      meaning (hoisted initial draw body rows)
        (hoisted_safe initialSafe drawSafe bodySafe rowsSafe) input := by
  have same : draw.rename ((Skip.drop state).lift element).frame = drawn :=
    PartialRenaming.rename_of_renameOption drawn _ _
      (fun boundVar image => ((Skip.drop state).lift element).sound boundVar image) reads
  subst same
  exact foldM_hoist_frame initialSafe drawSafe bodySafe rowsSafe safe input

/-- What one turn of `record draw` writes: the draw at the row, paired with the
row. -/
noncomputable def recorded (draw : Code (element :: context) left item)
    (drawSafe : Safe draw Measure.Set.univ) (input : (environment context).Carrier)
    (value : (space element).Carrier) : SFinite.Law (space (Drawn element item)) :=
  SFinite.bind (Space.Monad.Laws.embed left (space item) (meaning draw drawSafe (value, input)))
    (Hom.comp (SFinite.unit (space (Drawn element item)))
      (Space.pair (Hom.constant _ _ value) (Hom.identity (space item))))

theorem record_step (drawSafe : Safe draw Measure.Set.univ)
    (safe : Safe (record (right := right) draw) Measure.Set.univ)
    (input : (environment context).Carrier) (value : (space element).Carrier) :
    Rule.Fold.stepKernel (record (right := right) draw) safe input value =
      (listLog (Drawn element item)).step (recorded draw drawSafe input value) := by
  refine Hom.ext fun log => ?_
  show Space.Monad.Laws.embed (Grade.join left right) (space (.list (Drawn element item)))
    (meaning (record (right := right) draw) safe (value, log, input)) = _
  rw [record_embed drawSafe safe value log input, Collect.Log.step_apply]
  refine Eq.trans ?_ (SFinite.bind_assoc _ _ _).symm
  refine SFinite.bind_congr rfl fun drawn => ?_
  show (listLog (Drawn element item)).writeAt log (value, drawn) =
    SFinite.bind (SFinite.pure (space (Drawn element item)) (value, drawn))
      ((listLog (Drawn element item)).writeAt log)
  exact (SFinite.pure_bind _ _).symm

theorem record_collects (drawSafe : Safe draw Measure.Set.univ)
    (safe : Safe (record (right := right) draw) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Split.Collects (record (right := right) draw) safe input :=
  ⟨recorded draw drawSafe input, fun value => record_step drawSafe safe input value⟩

def sited (initial : Code context (Grade.join left right) state)
    (draw : Code (element :: context) left item)
    (body : Code (item :: element :: state :: context) right state)
    (front middle later : Val context (.list element)) :
    Code context (Grade.join left right) state :=
  seq (Split.split (record (right := right) draw) front middle later)
    (replay (left := left) initial body)

variable {front middle later : Val context (.list element)}

theorem sited_safe (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) :
    Safe (sited initial draw body front middle later) Measure.Set.univ :=
  Rule.Fold.seq_safe (Split.split_safe (record_safe drawSafe) frontSafe middleSafe laterSafe)
    (replay_safe initialSafe bodySafe)

theorem foldM_sited {drawn : Code (element :: state :: context) left item}
    (reads : PartialRenaming.renameOption drawn ((Skip.drop state).lift element).reading =
      some draw)
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (frontSafe : Safe front Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ) (laterSafe : Safe later Measure.Set.univ)
    (safe : Safe (Code.foldM initial (Phrase.bind drawn body)
      (append front (append middle later))) Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (Code.foldM initial (Phrase.bind drawn body) (append front (append middle later)))
        safe input =
      meaning (sited initial draw body front middle later)
        (sited_safe initialSafe drawSafe bodySafe frontSafe middleSafe laterSafe) input := by
  have rowsSafe : Safe (append front (append middle later)) Measure.Set.univ :=
    append_safe frontSafe (append_safe middleSafe laterSafe)
  refine (foldM_hoist reads initialSafe drawSafe bodySafe rowsSafe safe input).trans ?_
  refine Space.Monad.Laws.embed_injective _ _ ?_
  refine (Rule.Fold.seq_embed _ _ _ (plate_safe (record_safe drawSafe) rowsSafe)
    (replay_safe initialSafe bodySafe) input).trans ?_
  refine Eq.trans ?_ (Rule.Fold.seq_embed _ _ _
    (Split.split_safe (record_safe drawSafe) frontSafe middleSafe laterSafe)
    (replay_safe initialSafe bodySafe) input).symm
  exact congrArg
    (fun law => SFinite.bind
      (Space.Monad.Laws.embed (Grade.join left right) (space (.list (Drawn element item))) law) _)
    (Split.foldM_split (record_safe drawSafe) frontSafe middleSafe laterSafe input
      (record_collects drawSafe _ input))

end RePPL.Ch.Meaning.Fold.Hoist
