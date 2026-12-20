module

public import RePPL.Ch.Meaning.Fold.Appends
public import RePPL.Ch.Meaning.Fold.Lands

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Slot

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Surface.Derived.Fold (seq unit)
open RePPL.Ch.Meaning.FirstOrder.Fold (append kernel kernel_cons_apply)
open RePPL.Ch.Meaning.FirstOrder.List (decode encode decode_encode)
open RePPL.Ch.Meaning.Fold.Split (listLog)
open RePPL.Ch.Meaning.Fold.Hoist (Drawn record record_safe replay replay_safe replay_embed
  replayKernel)
open RePPL.Ch.Meaning.Fold.Conditional (Record Others others others_embed inner inner_safe
  inner_embed conditionalThen past decode_gather)
open RePPL.Ch.Meaning.Fold.Concentrated (recorded_rows)
open RePPL.Ch.Meaning.Fold.Laws.Fold (append_safe append_apply)
open RePPL.Ch.Meaning.Fold.Appends (Appends Reads)
open RePPL.Ch.Meaning.Fold.Lands (Lands lands_mono lands_unit lands_bind)

universe a b

section Judgment

variable {target : Ctx} {item state : Ty}

def Starts {grade : Grade} (view : (space state).Carrier → List (space item).Carrier)
    (code : Code target grade state) (safe : Safe code Measure.Set.univ) : Prop :=
  Lands (fun _ start => view start = []) code safe

def Turns {grade : Grade} (view : (space state).Carrier → List (space item).Carrier)
    (held : Var target state) (label : Var target item) (code : Code target grade state)
    (safe : Safe code Measure.Set.univ) : Prop :=
  Lands (fun input result => view result = view (lookup held input) ++ [lookup label input]) code
    safe

theorem turns_bind {left right : Grade} {first : Ty}
    (view : (space state).Carrier → List (space item).Carrier) (held : Var target state)
    (label : Var target item) {drawn : Code target left first}
    {body : Code (first :: target) right state} (drawnSafe : Safe drawn Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (bodyTurns : Turns view (.tail held) (.tail label) body bodySafe)
    (safe : Safe (Phrase.bind drawn body) Measure.Set.univ) :
    Turns view held label (Phrase.bind drawn body) safe :=
  lands_bind
    (goal := fun input result => view result = view (lookup held input) ++ [lookup label input])
    drawnSafe bodySafe bodyTurns safe

theorem decode_nil (safe : Safe (.listNil : Val target (.list item)) Measure.Set.univ)
    (input : (environment target).Carrier) :
    decode (meaning (.listNil : Val target (.list item)) safe input) = [] :=
  (congrArg decode (Safe.Rules.listNil_apply safe input)).trans (decode_encode _)

theorem starts_nil {grade : Grade}
    (safe : Safe (unit (grade := grade) (.listNil : Val target (.list item))) Measure.Set.univ) :
    Starts (decode : (space (.list item)).Carrier → List (space item).Carrier)
      (unit (grade := grade) (.listNil : Val target (.list item))) safe :=
  lands_unit
    (goal := fun _ (start : (space (.list item)).Carrier) =>
      (decode start : List (space item).Carrier) = [])
    Safe.listNil safe fun input => decode_nil (target := target) (item := item) Safe.listNil input

theorem turns_appends {grade : Grade} {log : Var target (.list item)} {label : Var target item}
    {code : Code target grade (.list item)} {safe : Safe code Measure.Set.univ}
    (appends : Appends log label code safe) :
    Turns (decode : (space (.list item)).Carrier → List (space item).Carrier) log label code
      safe := by
  refine lands_mono appends ?_
  intro input result same
  have shaped : result = encode (decode (lookup log input) ++ [lookup label input]) := same
  exact (congrArg decode shaped).trans (decode_encode _)

section First

variable {other : Ty}

noncomputable def firstList (point : (space (.product (.list item) other)).Carrier) :
    List (space item).Carrier :=
  decode point.1

theorem starts_first {grade : Grade} {second : Val target other}
    (secondSafe : Safe second Measure.Set.univ)
    (safe : Safe
      (unit (grade := grade) (Phrase.pair (.listNil : Val target (.list item)) second))
      Measure.Set.univ) :
    Starts (firstList (item := item) (other := other))
      (unit (grade := grade) (Phrase.pair (.listNil : Val target (.list item)) second)) safe :=
  lands_unit
    (goal := fun _ (start : (space (.product (.list item) other)).Carrier) =>
      firstList (item := item) (other := other) start = [])
    (Safe.pair Safe.listNil secondSafe) safe fun input =>
    (congrArg (firstList (item := item) (other := other))
      (Safe.Rules.pair_apply _ _ (Safe.pair Safe.listNil secondSafe) Safe.listNil secondSafe
        input)).trans
      (decode_nil (target := target) (item := item) Safe.listNil input)

theorem turns_first {grade : Grade} (held : Var target (.product (.list item) other))
    (label : Var target item) {second : Val target other}
    (secondSafe : Safe second Measure.Set.univ)
    (safe : Safe
      (unit (grade := grade)
        (Phrase.pair
          (append (Phrase.projectFirst (.var held)) (.listCons (.var label) .listNil)) second))
      Measure.Set.univ) :
    Turns (firstList (item := item) (other := other)) held
      label
      (unit (grade := grade)
        (Phrase.pair
          (append (Phrase.projectFirst (.var held)) (.listCons (.var label) .listNil)) second))
      safe := by
  have beforeSafe : Safe (Phrase.projectFirst (.var held) : Val target (.list item))
      Measure.Set.univ := Safe.projectFirst (Safe.var _)
  have cellSafe : Safe (Phrase.listCons (.var label) .listNil : Val target (.list item))
      Measure.Set.univ := Safe.listCons (Safe.var _) Safe.listNil
  have firstSafe : Safe
      (append (Phrase.projectFirst (.var held)) (.listCons (.var label) .listNil) :
        Val target (.list item))
      Measure.Set.univ := append_safe beforeSafe cellSafe
  refine lands_unit
    (goal := fun input (result : (space (.product (.list item) other)).Carrier) =>
      firstList (item := item) (other := other) result =
        firstList (item := item) (other := other) (lookup held input) ++ [lookup label input])
    (Safe.pair firstSafe secondSafe) safe fun input => ?_
  have cell : decode
      (meaning (Phrase.listCons (.var label) .listNil : Val target (.list item)) cellSafe input) =
      [lookup label input] :=
    (congrArg decode
      (Safe.Rules.listCons_apply _ _ cellSafe (Safe.var _) Safe.listNil input)).trans
      ((decode_encode _).trans
        (congr (congrArg List.cons (Safe.Values.var_apply label (Safe.var _) input))
          (decode_nil (target := target) (item := item) Safe.listNil input)))
  have before : decode
      (meaning (Phrase.projectFirst (.var held) : Val target (.list item)) beforeSafe input) =
      decode (lookup held input).1 :=
    congrArg decode
      ((Safe.Rules.projectFirst_apply _ beforeSafe (Safe.var _) input).trans
        (congrArg Prod.fst (Safe.Values.var_apply held (Safe.var _) input)))
  have written : decode
      (meaning
        (append (Phrase.projectFirst (.var held)) (.listCons (.var label) .listNil) :
          Val target (.list item))
        firstSafe input) =
      decode (lookup held input).1 ++ [lookup label input] :=
    (congrArg decode (append_apply firstSafe beforeSafe cellSafe input)).trans
      ((decode_encode _).trans (congr (congrArg List.append before) cell))
  exact (congrArg (firstList (item := item) (other := other))
    (Safe.Rules.pair_apply _ _ (Safe.pair firstSafe secondSafe) firstSafe secondSafe input)).trans
    written

end First

end Judgment

theorem kernel_extends {S : Space.{0, 0} SFinite.realSource} {α : Type a} {β : Type b}
    (view : S.Carrier → List β) (label : α → β) (step : α → Hom S (SFinite.object S))
    (items : List α)
    (each : ∀ item, item ∈ items → ∀ point,
      SFinite.Concentrated (step item point) fun result => view result = view point ++ [label item])
    (start : S.Carrier) :
    SFinite.Concentrated (kernel step items start)
      fun final => view final = view start ++ items.map label := by
  induction items generalizing start with
  | nil =>
      show SFinite.Concentrated (SFinite.pure S start) _
      apply SFinite.concentrated_pure
      exact (List.append_nil _).symm
  | cons item items holds =>
      rw [kernel_cons_apply]
      apply SFinite.concentrated_bind_on
      apply SFinite.concentrated_mono (each item (List.mem_cons_self ..) start)
      intro point here
      have extended : view point = view start ++ [label item] := here
      apply SFinite.concentrated_mono
        (holds (fun other inside => each other (List.mem_cons_of_mem _ inside)) point)
      intro final reached
      have all : view final = view point ++ items.map label := reached
      exact all.trans
        ((congrArg (fun before => before ++ items.map label) extended).trans
          (List.append_assoc ..))

variable {context : Ctx} {left right : Grade} {element item tables state : Ty}

theorem replay_view (view : (space state).Carrier → List (space item).Carrier)
    {initial : Code context (Grade.join left right) state}
    {body : Code (item :: element :: state :: context) right state}
    (initialSafe : Safe initial Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (starts : Starts view initial initialSafe)
    (turns : Turns view (.tail (.tail .head)) .head body bodySafe)
    (safe : Safe (replay (left := left) initial body) Measure.Set.univ)
    (log : (space (Record element item)).Carrier) (input : (environment context).Carrier) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed (Grade.join left right) (space state)
        (meaning (replay (left := left) initial body) safe (log, input)))
      fun final => view final = (decode log).map
        (Prod.snd : (space element).Carrier × (space item).Carrier → (space item).Carrier) := by
  have steps : ∀ (entry : (space element).Carrier × (space item).Carrier)
      (point : (space state).Carrier),
      SFinite.Concentrated (replayKernel body bodySafe input entry point)
        fun result => view result = view point ++ [entry.2] :=
    fun entry point => turns (entry.2, entry.1, point, input)
  rw [replay_embed initialSafe bodySafe safe log input]
  apply SFinite.concentrated_bind_on
  apply SFinite.concentrated_mono (starts input)
  intro start blank
  have nothing : view start = [] := blank
  apply SFinite.concentrated_mono
    (kernel_extends view
      (Prod.snd : (space element).Carrier × (space item).Carrier → (space item).Carrier)
      (replayKernel body bodySafe input) (decode log) (fun entry _ point => steps entry point)
      start)
  intro final same
  have shaped : view final = view start ++ (decode log).map
      (Prod.snd : (space element).Carrier × (space item).Carrier → (space item).Carrier) := same
  rw [nothing] at shaped
  exact shaped

theorem inner_view (view : (space state).Carrier → List (space item).Carrier)
    {initial : Code (tables :: context) (Grade.join left right) state}
    {draw : Code (element :: context) left item}
    {body : Code (item :: element :: state :: tables :: context) right state}
    {middle : Val context (.list element)}
    (initialSafe : Safe initial Measure.Set.univ) (drawSafe : Safe draw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (middleSafe : Safe middle Measure.Set.univ)
    (starts : Starts view initial initialSafe)
    (turns : Turns view (.tail (.tail .head)) .head body bodySafe)
    (safe : Safe (inner (left := left) initial draw body middle) Measure.Set.univ)
    (table : (space tables).Carrier) (pair : (space (Others element item)).Carrier)
    (input : (environment context).Carrier) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed (Grade.join left right) (space state)
        (meaning (inner (left := left) initial draw body middle) safe (table, pair, input)))
      fun final => ∃ between : List (space (Drawn element item)).Carrier,
        between.map
            (Prod.fst : (space element).Carrier × (space item).Carrier → (space element).Carrier) =
            decode (meaning middle middleSafe input) ∧
          view final = (decode pair.1 ++ between ++ decode pair.2).map
            (Prod.snd : (space element).Carrier × (space item).Carrier → (space item).Carrier) := by
  have replaySafe : Safe (replay (left := left) initial body) Measure.Set.univ :=
    replay_safe initialSafe bodySafe
  rw [inner_embed initialSafe drawSafe bodySafe middleSafe safe table pair input]
  apply SFinite.concentrated_bind_on
  apply SFinite.concentrated_mono (recorded_rows (right := right) drawSafe middleSafe input)
  intro between rows
  show SFinite.Concentrated
    (Space.Monad.Laws.embed (Grade.join left right) (space state)
      (meaning (replay (left := left) initial body) replaySafe
        ((listLog (Drawn element item)).gather (pair, between), table, input))) _
  apply SFinite.concentrated_mono
    (replay_view view initialSafe bodySafe starts turns replaySafe _ (table, input))
  intro final same
  refine ⟨decode between, rows, same.trans ?_⟩
  rw [decode_gather]

section Tells

variable {result : Ty} {finishGrade : Grade}

def Tells (view : (space state).Carrier → List (space item).Carrier)
    (finish : Code (state :: tables :: context) finishGrade result)
    (finishSafe : Safe finish Measure.Set.univ) (back : Val (result :: context) (.list item))
    (backSafe : Safe back Measure.Set.univ) : Prop :=
  Lands
    (fun (point : (environment (state :: tables :: context)).Carrier) told =>
      decode (meaning back backSafe (told, point.2.2)) = view point.1)
    finish finishSafe

theorem tells_unit (view : (space state).Carrier → List (space item).Carrier)
    {value : Val (state :: tables :: context) result} {back : Val (result :: context) (.list item)}
    (valueSafe : Safe value Measure.Set.univ) (backSafe : Safe back Measure.Set.univ)
    (safe : Safe (unit (grade := finishGrade) value) Measure.Set.univ)
    (same : ∀ (held : (space state).Carrier) (table : (space tables).Carrier)
      (input : (environment context).Carrier),
      decode (meaning back backSafe (meaning value valueSafe (held, table, input), input)) =
        view held) :
    Tells view (unit (grade := finishGrade) value) safe back backSafe :=
  lands_unit
    (goal := fun (point : (environment (state :: tables :: context)).Carrier) told =>
      decode (meaning back backSafe (told, point.2.2)) = view point.1)
    valueSafe safe fun point => same point.1 point.2.1 point.2.2

theorem tells_reads {finish : Code (.list item :: tables :: context) finishGrade result}
    {finishSafe : Safe finish Measure.Set.univ} {back : Val (result :: context) (.list item)}
    {backSafe : Safe back Measure.Set.univ} (reads : Reads finish finishSafe back backSafe) :
    Tells (decode : (space (.list item)).Carrier → List (space item).Carrier) finish finishSafe
      back backSafe := by
  refine lands_mono reads ?_
  intro point told same
  have read : meaning back backSafe (told, point.2.2) = point.1 := same
  exact congrArg decode read

end Tells

theorem conditionalThen_view (view : (space state).Carrier → List (space item).Carrier)
    {sourceGrade finishGrade : Grade} {result : Ty} {source : Code context sourceGrade tables}
    {initial : Code (tables :: context) (Grade.join left right) state}
    {draw : Code (element :: context) left item}
    {body : Code (item :: element :: state :: tables :: context) right state}
    {middle : Val context (.list element)}
    {finish : Code (state :: tables :: context) finishGrade result}
    {back : Val (result :: context) (.list item)}
    (sourceSafe : Safe source Measure.Set.univ) (initialSafe : Safe initial Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (middleSafe : Safe middle Measure.Set.univ) (finishSafe : Safe finish Measure.Set.univ)
    (backSafe : Safe back Measure.Set.univ) (starts : Starts view initial initialSafe)
    (turns : Turns view (.tail (.tail .head)) .head body bodySafe)
    (tells : Tells view finish finishSafe back backSafe)
    (safe : Safe (conditionalThen source initial draw body middle finish) Measure.Set.univ)
    (pair : (space (Others element item)).Carrier) (input : (environment context).Carrier) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed
        (Grade.join sourceGrade (Grade.join (Grade.join left right) finishGrade)) (space result)
        (meaning (conditionalThen source initial draw body middle finish) safe (pair, input)))
      fun point => ∃ between : List (space (Drawn element item)).Carrier,
        between.map
            (Prod.fst : (space element).Carrier × (space item).Carrier → (space element).Carrier) =
            decode (meaning middle middleSafe input) ∧
          decode (meaning back backSafe (point, input)) =
            (decode pair.1 ++ between ++ decode pair.2).map
              (Prod.snd : (space element).Carrier × (space item).Carrier →
                (space item).Carrier) := by
  have weakSafe : Safe (source.weaken (Others element item)) Measure.Set.univ :=
    Safe.rename _ _ sourceSafe
  have innerSafe : Safe (inner (left := left) initial draw body middle) Measure.Set.univ :=
    inner_safe initialSafe drawSafe bodySafe middleSafe
  have pastSafe : Safe (finish.rename (past (element := element) (item := item)))
      Measure.Set.univ := Safe.rename _ _ finishSafe
  have restSafe : Safe
      (Phrase.bind (inner (left := left) initial draw body middle)
        (finish.rename (past (element := element) (item := item))))
      Measure.Set.univ := Safe.bind innerSafe pastSafe
  have opened : Space.Monad.Laws.embed
      (Grade.join sourceGrade (Grade.join (Grade.join left right) finishGrade)) (space result)
      (meaning (conditionalThen source initial draw body middle finish) safe (pair, input)) = _ :=
    Safe.Meaning.bind_embed_everywhere (source.weaken (Others element item))
      (Phrase.bind (inner (left := left) initial draw body middle)
        (finish.rename (past (element := element) (item := item))))
      safe weakSafe restSafe (pair, input)
  rw [opened]
  apply SFinite.concentrated_bind
  intro table
  show SFinite.Concentrated
    (Space.Monad.Laws.embed (Grade.join (Grade.join left right) finishGrade) (space result)
      (meaning
        (Phrase.bind (inner (left := left) initial draw body middle)
          (finish.rename (past (element := element) (item := item))))
        restSafe (table, pair, input))) _
  rw [Safe.Meaning.bind_embed_everywhere _ _ restSafe innerSafe pastSafe (table, pair, input)]
  apply SFinite.concentrated_bind_on
  apply SFinite.concentrated_mono
    (inner_view view initialSafe drawSafe bodySafe middleSafe starts turns innerSafe table pair
      input)
  intro final found
  obtain ⟨between, rows, labelled⟩ := found
  have pastSame : meaning (finish.rename (past (element := element) (item := item))) pastSafe
      (final, table, pair, input) = meaning finish finishSafe (final, table, input) :=
    rename_at finish finishSafe past pastSafe (final, table, pair, input) (final, table, input)
      fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => cases boundVar <;> rfl
  show SFinite.Concentrated
    (Space.Monad.Laws.embed finishGrade (space result)
      (meaning (finish.rename (past (element := element) (item := item))) pastSafe
        (final, table, pair, input))) _
  rw [pastSame]
  apply SFinite.concentrated_mono (tells (final, table, input))
  intro point same
  have told : decode (meaning back backSafe (point, input)) = view final := same
  exact ⟨between, rows, told.trans labelled⟩

end RePPL.Ch.Meaning.Fold.Slot
