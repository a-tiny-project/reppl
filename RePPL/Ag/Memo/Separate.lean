import RePPL.Ag.Law
import RePPL.Ch.Finite.Rename
import RePPL.Ch.HigherOrder.MemoChain.Fold
import Trust.Claim

set_option autoImplicit false

/-! # Reading a fold source as a table separation

`foldSource` is a fold as a program writes it: a block draws a table, a fold
runs a step once per element of a runtime list, and the result observes the
final state with the table. The step (`foldStep`) chooses, reads a pure value
`read` that may mention the table, scores a weight of that value, and returns
an update.

`separate?` reads such a source as the parts of
`RePPL.Ch.HigherOrder.interpret_table_fold_separate`, or refuses with the
reason. The fold's start, its list, its choice and its update must not mention
the table, and the update must not mention the read value. Each check is a
partial renaming that drops the table's variable (`Finite.renameOption`), so a
part that reads the table, directly or through a helper's body, is refused at
that part. `interpret_foldSource_separate` proves that a source `separate?`
accepts has the law of the target, which runs the trace fold first, then draws
the table and scores the trace once. The cut `Templates.foldSeparate`
([Cuts](Cuts.lean)) answers a request about the source by an answer about the
target. `foldSource`
and `foldStep` are reducible, so the template matches a program written with
`Phrase.bind` and `foldM` directly, and through reducible helpers.

Termination is not checked here. A step that calls a recursive procedure needs
its own interpretability, which `TableReady` asks for. The finite list does not
supply it.
-/

namespace RePPL.Ag.Memo

open Problib Problib.QuasiBorel
open RePPL.Ch RePPL.Ch.HigherOrder

variable {context : Ctx} {table choice value element state observed : Ty}

/-! ### The source as written -/

/-- One step as written: choose, read a value, score its weight, and return
the update. -/
abbrev foldStep (choose : Code (element :: state :: table :: context) .sfin choice)
    (read : Val (choice :: element :: state :: table :: context) value)
    (weight : Val (value :: choice :: element :: state :: table :: context) .nnreal)
    (update : Val (.unit :: value :: choice :: element :: state :: table :: context) state) :
    Code (element :: state :: table :: context) .sfin state :=
  Phrase.bind (left := .sfin) (right := .sfin) choose
    (Phrase.bind (left := .prob) (right := .sfin) (.ret read)
      (Phrase.bind (left := .sfin) (right := .sfin) (.score weight) (.lift (.ret update))))

/-- Draw the table, fold over the list, and return the final state's
observation with the table. The return closes the fold's bind at `prob`, as
`ch def` writes a block that returns after a loop. -/
abbrev foldSource (block : Code context .prob table) (initial : Code (table :: context) .sfin state)
    (step : Code (element :: state :: table :: context) .sfin state)
    (ys : Val (table :: context) (.list element)) (observe : Val (state :: table :: context) observed) :
    Code context .sfin observed :=
  Phrase.bind (left := .prob) (right := .sfin) block
    (Phrase.bind (left := .sfin) (right := .prob) (foldM initial step ys) (.ret observe))

/-- The parts of a fold source: the block, the initial code, the step's choice,
read, weight and update, the list, and the observation. -/
structure FoldParts (context : Ctx) (table choice value element state observed : Ty) where
  block : Code context .prob table
  initial : Code (table :: context) .sfin state
  choose : Code (element :: state :: table :: context) .sfin choice
  read : Val (choice :: element :: state :: table :: context) value
  weight : Val (value :: choice :: element :: state :: table :: context) .nnreal
  update : Val (.unit :: value :: choice :: element :: state :: table :: context) state
  ys : Val (table :: context) (.list element)
  observe : Val (state :: table :: context) observed

/-- The parts of `source` read as a fold source. Its value is written
`⟨⟨_, _, _, _, _, _, _, _⟩, rfl⟩`: elaborating `rfl` runs the same unification
`cut_with Templates.foldSeparate` runs against `foldSource`, so a program's parts
are read from the program as the cut reads them, and a statement about them
names no part by hand. -/
abbrev SourceParts (source : Code context .sfin observed) :=
  {parts : FoldParts context table choice value element state observed //
    foldSource parts.block parts.initial (foldStep parts.choose parts.read parts.weight parts.update)
      parts.ys parts.observe = source}

/-- The weight at the value the read gives. -/
def valueImages (read : Val (choice :: element :: state :: table :: context) value) :
    Ch.Substitution (value :: choice :: element :: state :: table :: context)
      (choice :: element :: state :: table :: context)
  | _, .head => read
  | _, .tail boundVar => .var boundVar

theorem valueImages_interpretable {read : Val (choice :: element :: state :: table :: context) value}
    (readI : Interpretable read) : SubstitutionInterpretable (valueImages read) := by
  intro _ boundVar
  cases boundVar with
  | head => exact readI
  | tail _ => trivial

/-! ### Separation or refusal -/

/-- The parts of a separation: the fold's start and list, and the recorder,
none of which mentions the table. -/
structure Separated (context : Ctx) (choice element state : Ty) where
  start : Code context .sfin state
  list : Val context (.list element)
  recorder : Recorder context element state choice

/-- The table beneath the step's element and state has no image. -/
def chooseDrop : Finite.PartialRenaming (element :: state :: table :: context) (element :: state :: context) :=
  Finite.PartialRenaming.lift (Finite.PartialRenaming.lift Finite.dropping)

/-- The score's unit and the read value have no image. -/
def readDrop :
    Finite.PartialRenaming (.unit :: value :: choice :: element :: state :: table :: context)
      (choice :: element :: state :: table :: context)
  | _, .head => none
  | _, .tail .head => none
  | _, .tail (.tail boundVar) => some boundVar

/-- The update beneath the unit and the read value. -/
def readBack : Renaming (choice :: element :: state :: table :: context)
    (.unit :: value :: choice :: element :: state :: table :: context) :=
  fun boundVar => .tail (.tail boundVar)

@[trust_claim] def startRefusal : String :=
  "fold separation: the fold's initial code reads the table, which the target draws after the fold"

@[trust_claim] def listRefusal : String :=
  "fold separation: the fold's list reads the table"

@[trust_claim] def chooseRefusal : String :=
  "fold separation: the step's choice reads the table"

@[trust_claim] def storeRefusal : String :=
  "fold separation: the update stores the read value, so a later choice reads the table through the state"

@[trust_claim] def updateRefusal : String :=
  "fold separation: the update reads the table"

/-- Read a fold source's parts beneath the table, or refuse at the first part
that mentions it. -/
def separate? (initial : Code (table :: context) .sfin state)
    (choose : Code (element :: state :: table :: context) .sfin choice)
    (update : Val (.unit :: value :: choice :: element :: state :: table :: context) state)
    (ys : Val (table :: context) (.list element)) :
    Except String (Separated context choice element state) :=
  match Finite.dropHead? initial with
  | none => .error startRefusal
  | some start =>
      match Finite.dropHead? ys with
      | none => .error listRefusal
      | some list =>
          match Finite.renameOption choose chooseDrop with
          | none => .error chooseRefusal
          | some chosen =>
              match Finite.renameOption update readDrop with
              | none => .error storeRefusal
              | some stored =>
                  match Finite.renameOption stored (Finite.PartialRenaming.lift chooseDrop) with
                  | none => .error updateRefusal
                  | some updated => .ok ⟨start, list, ⟨chosen, updated⟩⟩

theorem lift_inverse {source target : Ctx} {bound : Ty}
    {reading : Finite.PartialRenaming source target} {back : Renaming target source}
    (inverse : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
      reading boundVar = some image → back image = boundVar) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty) (image : Var (bound :: target) ty),
      reading.lift boundVar = some image → back.lift image = boundVar
  | _, .head, _, defined => by
      cases defined
      rfl
  | _, .tail boundVar, image, defined => by
      change Var.tail <$> reading boundVar = some image at defined
      revert defined
      cases found : reading boundVar with
      | none => intro defined; cases defined
      | some outer =>
          intro defined
          cases defined
          exact congrArg Var.tail (inverse boundVar outer found)

theorem dropping_inverse {source : Ctx} {bound : Ty} :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty) (image : Var source ty),
      Finite.dropping boundVar = some image → Renaming.weaken bound image = boundVar
  | _, .head, _, defined => by cases defined
  | _, .tail _, _, defined => by
      cases defined
      rfl

theorem chooseDrop_inverse :
    ∀ {ty : Ty} (boundVar : Var (element :: state :: table :: context) ty) (image : Var _ ty),
      chooseDrop boundVar = some image →
        Renaming.lift (Renaming.lift (Renaming.weaken table)) image = boundVar :=
  lift_inverse (lift_inverse dropping_inverse)

theorem readDrop_inverse :
    ∀ {ty : Ty} (boundVar : Var (.unit :: value :: choice :: element :: state :: table :: context) ty)
      (image : Var _ ty), readDrop boundVar = some image → readBack image = boundVar
  | _, .head, _, defined => by cases defined
  | _, .tail .head, _, defined => by cases defined
  | _, .tail (.tail _), _, defined => by
      cases defined
      rfl

/-- An accepted source's parts are the separation's parts beneath the table. -/
theorem separate?_ok {initial : Code (table :: context) .sfin state}
    {choose : Code (element :: state :: table :: context) .sfin choice}
    {update : Val (.unit :: value :: choice :: element :: state :: table :: context) state}
    {ys : Val (table :: context) (.list element)} {parts : Separated context choice element state}
    (separated : separate? initial choose update ys = .ok parts) :
    initial = parts.start.rename (Renaming.weaken table) ∧
      ys = parts.list.rename (Renaming.weaken table) ∧
      choose = (parts.recorder.under table).choose ∧
      update = (parts.recorder.under table).update.rename readBack := by
  unfold separate? at separated
  split at separated
  · cases separated
  rename_i start hs
  split at separated
  · cases separated
  rename_i list hl
  split at separated
  · cases separated
  rename_i chosen hc
  split at separated
  · cases separated
  rename_i stored hr
  split at separated
  · cases separated
  rename_i updated hu
  cases separated
  refine ⟨(Finite.weaken_of_dropHead? hs).symm, (Finite.weaken_of_dropHead? hl).symm,
    (Finite.rename_of_renameOption choose _ _ chooseDrop_inverse hc).symm, ?_⟩
  rw [← Finite.rename_of_renameOption update _ _ readDrop_inverse hr,
    ← Finite.rename_of_renameOption stored _ _ (lift_inverse chooseDrop_inverse) hu]
  rfl

/-! ### The law -/

section Law

variable {block : Code context .prob table} {initial : Code (table :: context) .sfin state}
  {choose : Code (element :: state :: table :: context) .sfin choice}
  {read : Val (choice :: element :: state :: table :: context) value}
  {weight : Val (value :: choice :: element :: state :: table :: context) .nnreal}
  {update : Val (.unit :: value :: choice :: element :: state :: table :: context) state}
  {ys : Val (table :: context) (.list element)} {observe : Val (state :: table :: context) observed}
  {parts : Separated context choice element state}

/-- The step as written has the law of the separation's step, at every point. -/
theorem foldStep_apply (r : Recorder context element state choice)
    (ready : (tableStep r (weight.subst (valueImages read))).Ready)
    (readI : Interpretable read) (weightI : Interpretable weight)
    (stepI : Interpretable (foldStep (r.under table).choose read weight
      ((r.under table).update.rename readBack)))
    (point : (environment (element :: state :: table :: context)).Carrier) :
    interpret (foldStep (r.under table).choose read weight ((r.under table).update.rename readBack))
        stepI point =
      interpret (tableStep r (weight.subst (valueImages read))).step ready.step point := by
  refine (interpret_bind_sfin_apply _ _ stepI point).trans
    (Eq.trans ?_ (interpret_bind_sfin_apply _ _ ready.step point).symm)
  refine SFinite.bind_congr rfl fun choiceValue => ?_
  show interpret (Phrase.bind (left := .prob) (right := .sfin) (.ret read)
      (Phrase.bind (left := .sfin) (right := .sfin) (.score weight)
        (.lift (.ret ((r.under table).update.rename readBack))))) stepI.2 (choiceValue, point) =
    interpret (tableStep r (weight.subst (valueImages read))).scored ready.scored (choiceValue, point)
  refine (interpret_bind_embed (left := .prob) (right := .sfin) (.ret read) _ stepI.2
    (choiceValue, point)).trans ?_
  rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind]
  show interpret (Phrase.bind (left := .sfin) (right := .sfin) (.score weight)
      (.lift (.ret ((r.under table).update.rename readBack)))) stepI.2.2
      (interpret read stepI.2.1 (choiceValue, point), choiceValue, point) = _
  rw [interpret_bind_sfin_apply _ _ stepI.2.2,
    show interpret (tableStep r (weight.subst (valueImages read))).scored ready.scored
      (choiceValue, point) = _ from interpret_bind_sfin_apply _ _ ready.scored (choiceValue, point)]
  refine SFinite.bind_congr (congrArg scoreValue.toFun
    (interpret_subst_at weight weightI (valueImages read) (valueImages_interpretable readI)
      ready.weight (choiceValue, point) _ fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail _ => rfl).symm) fun unitValue => ?_
  show interpret (Phrase.lift (Phrase.ret ((r.under table).update.rename readBack))) stepI.2.2.2
      (unitValue, interpret read stepI.2.1 (choiceValue, point), choiceValue, point) =
    interpret (Phrase.lift (Phrase.ret ((r.under table).update.weaken .unit))) ready.scored.2
      (unitValue, choiceValue, point)
  rw [interpret_lift_ret_at]
  refine Eq.trans ?_ (interpret_lift_ret_at ((r.under table).update.weaken .unit) ready.scored.2
    (unitValue, choiceValue, point)).symm
  exact congrArg (SFinite.pure _)
    ((interpret_rename_at (r.under table).update ready.update readBack _ _ (choiceValue, point)
      fun _ => rfl).trans
    (interpret_rename_at (r.under table).update ready.update (Renaming.weaken .unit) _ _
      (choiceValue, point) fun _ => rfl).symm)

theorem foldStep_interpretable (chooseI : Interpretable choose) (readI : Interpretable read)
    (weightI : Interpretable weight) (updateI : Interpretable update) :
    Interpretable (foldStep choose read weight update) :=
  ⟨chooseI, readI, weightI, updateI⟩

theorem foldSource_interpretable (separated : separate? initial choose update ys = .ok parts)
    (ready : TableReady block parts.start parts.recorder (weight.subst (valueImages read)) observe
      parts.list)
    (readI : Interpretable read) (weightI : Interpretable weight) :
    Interpretable (foldSource block initial (foldStep choose read weight update) ys observe) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := separate?_ok separated
  exact ⟨ready.block, Fold.foldM_interpretable (ready.start.rename _)
    (foldStep_interpretable ready.step.choose readI weightI (ready.step.update.rename _))
    (ready.ys.rename _), ready.observe⟩

/-- A fold source that `separate?` accepts has the law of the separation's
target: the trace fold, then the table, then one score of the trace. -/
@[trust_claim] theorem interpret_foldSource_separate
    (separated : separate? initial choose update ys = .ok parts)
    (ready : TableReady block parts.start parts.recorder (weight.subst (valueImages read)) observe
      parts.list)
    (readI : Interpretable read) (weightI : Interpretable weight)
    (sourceI : Interpretable (foldSource block initial (foldStep choose read weight update) ys observe))
    (input : (environment context).Carrier) :
    interpret (foldSource block initial (foldStep choose read weight update) ys observe) sourceI input =
      interpret (tableTarget block parts.start parts.recorder (weight.subst (valueImages read)) observe
        parts.list) ready.target input := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := separate?_ok separated
  refine Eq.trans ?_ (interpret_table_fold_separate ready input)
  refine (interpret_bind_embed (left := .prob) (right := .sfin) block _ sourceI input).trans
    ((SFinite.bind_congr rfl fun tab => ?_).trans
      (interpret_bind_embed (left := .prob) (right := .sfin) block _ ready.source input).symm)
  show interpret (Phrase.bind (left := .sfin) (right := .prob) (foldM _ _ _) _) sourceI.2 (tab, input) =
    interpret (Phrase.bind (left := .sfin) (right := .sfin) (foldM _ _ _) _) ready.source.2 (tab, input)
  refine (interpret_bind_embed (left := .sfin) (right := .prob) _ _ sourceI.2 (tab, input)).trans
    (Eq.trans ?_ (interpret_bind_sfin_apply _ _ ready.source.2 (tab, input)).symm)
  change SFinite.bind (interpret (foldM _ _ _) sourceI.2.1 (tab, input)) _ = _
  refine SFinite.bind_congr
    (interpret_foldM_congr (ready.start.rename _)
      (foldStep_interpretable ready.step.choose readI weightI (ready.step.update.rename _))
      (ready.ys.rename _) (ready.start.rename _) ready.step.step (ready.ys.rename _) _ _ (tab, input) rfl
      (foldStep_apply parts.recorder ready.step readI weightI _) rfl)
    fun final => ?_
  simp only [Hom.comp_apply]
  rw [interpret_ret_apply, Laws.embed_unit, interpret_lift_ret_at]

end Law

end RePPL.Ag.Memo
