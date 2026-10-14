import RePPL.Ch.HigherOrder.Fold.Score
import RePPL.Ch.HigherOrder.MemoChain.Cache

set_option autoImplicit false

/-!
# A table drawn before a fold

A table block `T` is drawn once, before a fold over a runtime list. Each step
draws a choice and scores a weight that may read the table, and its update
does not read the table. The fold is the R1 shape: allocation, then reads.

`interpret_table_fold_separate` moves the block past the fold. The separated
program runs the trace fold, which never sees the table, then draws the
block, then scores the product of the recorded weights against it. The block
is any probability code over the context. It may correlate its entries or
hold an inner table, and a memo table (`interpret_memo_fold_separate`) is one
instance. `interpret_fold_separate_block` states lane B's form, in which the
weight reads the table only through a pure read at the choice's key.

None of these rules names a program. Each quantifies over the block, the
start, the recorder, the weight, the observation and the list.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

namespace Recorder

variable {context : Ctx} {element state choice : Ty}

/-- The recorder beneath a table drawn before the fold. It never reads the
table. -/
def under (r : Recorder context element state choice) (table : Ty) :
    Recorder (table :: context) element state choice where
  choose := r.choose.rename (Renaming.lift (Renaming.lift (Renaming.weaken table)))
  update := r.update.rename (Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken table))))

theorem Ready.under {r : Recorder context element state choice} (ready : r.Ready) (table : Ty) :
    (r.under table).Ready :=
  ⟨ready.choose.rename _, ready.update.rename _⟩

/-- Beneath a table, the trace fold's steps read nothing of the table. -/
theorem rest_under {r : Recorder context element state choice} (ready : r.Ready) {table : Ty}
    (tab : (space table).Carrier) (input : (environment context).Carrier) :
    ∀ (values : List (space element).Carrier) (traced : (space (Traced element state choice)).Carrier),
      Fold.rest (r.under table).traceStep (ready.under table).traceStep (tab, input) values traced =
        Fold.rest r.traceStep ready.traceStep input values traced
  | [], _ => rfl
  | y :: ys, traced => by
      rw [traceRest_cons (ready.under table) (tab, input) y ys traced,
        traceRest_cons ready input y ys traced]
      refine SFinite.bind_congr ?_ fun choiceValue => ?_
      · exact interpret_rename_at r.choose ready.choose
          (Renaming.lift (Renaming.lift (Renaming.weaken table))) (ready.under table).choose
          (y, traced.1, tab, input)
          (y, traced.1, input) fun boundVar => by
            cases boundVar with
            | head => rfl
            | tail boundVar => cases boundVar <;> rfl
      · show Fold.rest (r.under table).traceStep (ready.under table).traceStep (tab, input) ys
            (recorded (ready.under table) (tab, input) y traced.1 traced.2 choiceValue) =
          Fold.rest r.traceStep ready.traceStep input ys
            (recorded ready input y traced.1 traced.2 choiceValue)
        rw [rest_under ready tab input ys]
        refine congrArg (Fold.rest r.traceStep ready.traceStep input ys) (Prod.ext ?_ rfl)
        exact interpret_rename_at r.update ready.update
          (Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken table))))
          (ready.under table).update (choiceValue, y, traced.1, tab, input)
          (choiceValue, y, traced.1, input) fun boundVar => by
            cases boundVar with
            | head => rfl
            | tail boundVar =>
                cases boundVar with
                | head => rfl
                | tail boundVar => cases boundVar <;> rfl

/-- Beneath a table, the trace fold has the law of the trace fold without it. -/
theorem trace_under {r : Recorder context element state choice} (ready : r.Ready) {table : Ty}
    {start : Code context .sfin state} {ys : Val context (.list element)}
    (startI : Interpretable start) (ysI : Interpretable ys)
    (underI : Interpretable (foldM (traceInitial (start.weaken table)) (r.under table).traceStep
      (ys.weaken table)))
    (plainI : Interpretable (foldM (traceInitial start) r.traceStep ys))
    (tab : (space table).Carrier) (input : (environment context).Carrier) :
    interpret (foldM (traceInitial (start.weaken table)) (r.under table).traceStep (ys.weaken table))
        underI (tab, input) =
      interpret (foldM (traceInitial start) r.traceStep ys) plainI input := by
  have startAt : interpret (start.weaken table) (startI.rename _) (tab, input) =
      interpret start startI input :=
    interpret_rename_at start startI (Renaming.weaken table) _ _ _ fun _ => rfl
  have ysAt : interpret (ys.weaken table) (ysI.rename _) (tab, input) = interpret ys ysI input :=
    interpret_rename_at ys ysI (Renaming.weaken table) _ _ _ fun _ => rfl
  rw [interpret_foldM_sfin (traceInitial (start.weaken table)) (r.under table).traceStep (ys.weaken table)
      (traceInitial_interpretable (startI.rename _)) (ready.under table).traceStep (ysI.rename _) underI,
    interpret_foldM_sfin (traceInitial start) r.traceStep ys (traceInitial_interpretable startI)
      ready.traceStep ysI plainI,
    traceInitial_apply (context := table :: context) (initial := start.weaken table) (tab, input) (startI.rename _)
      (traceInitial_interpretable (startI.rename _)),
    traceInitial_apply input startI (traceInitial_interpretable startI), startAt, ysAt]
  exact SFinite.bind_congr rfl fun point => rest_under ready tab input _ point

end Recorder

section Table

variable {context : Ctx} {table element state choice observed : Ty}

/-- The step beneath the table: the recorder never reads it, the weight may. -/
def tableStep (r : Recorder context element state choice)
    (weight : Val (choice :: element :: state :: table :: context) .nnreal) :
    ScoreThenReturn (table :: context) element state choice where
  toRecorder := r.under table
  weight := weight

/-- The observation reads the state from the traced pair, beneath the score
and the table. -/
def observeImages :
    Ch.Substitution (state :: table :: context)
      (.unit :: table :: Traced element state choice :: context)
  | _, .head => .projectFirst (.var (.tail (.tail .head)))
  | _, .tail .head => .var (.tail .head)
  | _, .tail (.tail boundVar) => .var (.tail (.tail (.tail boundVar)))

/-- Draw the table, fold over the list, observe the final state with the
table. -/
def tableSource (block : Code context .prob table) (start : Code context .sfin state)
    (r : Recorder context element state choice)
    (weight : Val (choice :: element :: state :: table :: context) .nnreal)
    (observe : Val (state :: table :: context) observed) (ys : Val context (.list element)) :
    Code context .sfin observed :=
  Phrase.bind (left := .prob) (right := .sfin) block
    (Phrase.bind (left := .sfin) (right := .sfin)
      (foldM (start.weaken table) (tableStep r weight).step (ys.weaken table))
      (.lift (.ret observe)))

/-- After the table, score the record's product weight against it and
observe. -/
def tableScore (r : Recorder context element state choice)
    (weight : Val (choice :: element :: state :: table :: context) .nnreal)
    (observe : Val (state :: table :: context) observed) :
    Code (table :: Traced element state choice :: context) .sfin observed :=
  Phrase.bind (left := .sfin) (right := .sfin) (.score ((tableStep r weight).traceWeight.rename Laws.swap))
    (.lift (.ret (observe.subst observeImages)))

/-- Run the trace fold without the table, then draw the table, score, and
observe. -/
def tableTarget (block : Code context .prob table) (start : Code context .sfin state)
    (r : Recorder context element state choice)
    (weight : Val (choice :: element :: state :: table :: context) .nnreal)
    (observe : Val (state :: table :: context) observed) (ys : Val context (.list element)) :
    Code context .sfin observed :=
  Phrase.bind (left := .sfin) (right := .sfin) (foldM (Recorder.traceInitial start) r.traceStep ys)
    (Phrase.bind (left := .prob) (right := .sfin) (block.weaken _) (tableScore r weight observe))

theorem observeImages_interpretable :
    SubstitutionInterpretable (observeImages (context := context) (table := table)
      (element := element) (state := state) (choice := choice)) := by
  intro _ boundVar
  cases boundVar with
  | head => trivial
  | tail boundVar => cases boundVar <;> trivial

/-- The parts a table separation reads are interpretable. -/
structure TableReady (block : Code context .prob table) (start : Code context .sfin state)
    (r : Recorder context element state choice)
    (weight : Val (choice :: element :: state :: table :: context) .nnreal)
    (observe : Val (state :: table :: context) observed) (ys : Val context (.list element)) :
    Prop where
  block : Interpretable block
  start : Interpretable start
  recorder : r.Ready
  weight : Interpretable weight
  observe : Interpretable observe
  ys : Interpretable ys

variable {block : Code context .prob table} {start : Code context .sfin state}
  {r : Recorder context element state choice}
  {weight : Val (choice :: element :: state :: table :: context) .nnreal}
  {observe : Val (state :: table :: context) observed} {ys : Val context (.list element)}

theorem TableReady.step (ready : TableReady block start r weight observe ys) :
    (tableStep r weight).Ready :=
  { toReady := ready.recorder.under table, weight := ready.weight }

theorem TableReady.score (ready : TableReady block start r weight observe ys) :
    Interpretable (tableScore r weight observe) :=
  ⟨ready.step.traceWeight.rename _, ready.observe.subst _ observeImages_interpretable⟩

theorem TableReady.source (ready : TableReady block start r weight observe ys) :
    Interpretable (tableSource block start r weight observe ys) :=
  ⟨ready.block, Fold.foldM_interpretable (ready.start.rename _) ready.step.step (ready.ys.rename _),
    ready.observe⟩

theorem TableReady.target (ready : TableReady block start r weight observe ys) :
    Interpretable (tableTarget block start r weight observe ys) :=
  ⟨Fold.foldM_interpretable (Recorder.traceInitial_interpretable ready.start)
      ready.recorder.traceStep ready.ys,
    ready.block.rename _, ready.score⟩

/-- The table's score at a drawn table and a traced state. -/
theorem tableScore_apply (ready : TableReady block start r weight observe ys)
    (tab : (space table).Carrier) (traced : (space (Traced element state choice)).Carrier)
    (input : (environment context).Carrier) :
    interpret (tableScore r weight observe) ready.score (tab, traced, input) =
      ScoreThenReturn.scoreThen
        (ScoreThenReturn.recordWeight ready.step (tab, input) traced.2)
        (SFinite.pure _ (interpret observe ready.observe (traced.1, tab, input))) := by
  rw [show interpret (tableScore r weight observe) ready.score (tab, traced, input) = _ from
    interpret_bind_sfin_apply _ (.lift (.ret (observe.subst observeImages))) ready.score
      (tab, traced, input)]
  refine SFinite.bind_congr (congrArg scoreValue.toFun ?_) fun unitValue => ?_
  · refine (interpret_rename_at (tableStep r weight).traceWeight ready.step.traceWeight Laws.swap _
      (tab, traced, input) (traced, tab, input) (Laws.swap_agreement tab traced input)).trans ?_
    exact ScoreThenReturn.interpret_traceWeight ready.step (tab, input) traced
  · show interpret (Phrase.lift (Phrase.ret (observe.subst observeImages))) ready.score.2
        (unitValue, tab, traced, input) = _
    refine (interpret_lift_ret_at _ _ _).trans (congrArg (SFinite.pure _) ?_)
    exact interpret_subst_at observe ready.observe observeImages observeImages_interpretable _ _ _
      fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => cases boundVar <;> rfl

/-- A block drawn before a fold whose steps score and then return moves past
the fold: the trace fold runs first, then the block, then one score of the
recorded weights against the block. -/
@[trust_claim] theorem interpret_table_fold_separate
    (ready : TableReady block start r weight observe ys)
    (input : (environment context).Carrier) :
    interpret (tableSource block start r weight observe ys) ready.source input =
      interpret (tableTarget block start r weight observe ys) ready.target input := by
  have traceI : Interpretable (foldM (Recorder.traceInitial start) r.traceStep ys) := ready.target.1
  have sourceAt : interpret (tableSource block start r weight observe ys) ready.source input =
      SFinite.bind (SFinite.ofProbability (interpret block ready.block input))
        (Hom.comp (Hom.comp (Laws.embed .sfin _)
            (interpret (Phrase.bind (left := .sfin) (right := .sfin)
                (foldM (start.weaken table) (tableStep r weight).step (ys.weaken table))
                (.lift (.ret observe))) ready.source.2))
          (Space.pair (Hom.identity _) (Hom.constant _ _ input))) :=
    interpret_bind_embed (left := .prob) (right := .sfin) block _ ready.source input
  have targetAt : interpret (tableTarget block start r weight observe ys) ready.target input =
      SFinite.bind (interpret (foldM (Recorder.traceInitial start) r.traceStep ys) traceI input)
        (Hom.comp (interpret (Phrase.bind (left := .prob) (right := .sfin) (block.weaken _)
            (tableScore r weight observe)) ready.target.2)
          (Space.pair (Hom.identity _) (Hom.constant _ _ input))) :=
    interpret_bind_sfin_apply _ _ ready.target input
  rw [sourceAt, targetAt]
  refine Laws.bind_exchange _ _
    (Hom.comp (interpret (tableScore r weight observe) ready.score)
      (Space.pair (Space.first _ _) (Space.pair (Space.second _ _)
        (Hom.constant _ (environment context) input))))
    _ _ (fun tab => ?_) (fun traced => ?_)
  · -- Beneath a drawn table: separate the fold, then read its trace without the table.
    have underI : Interpretable (foldM (Recorder.traceInitial (start.weaken table))
        (r.under table).traceStep (ys.weaken table)) :=
      Fold.foldM_interpretable (Recorder.traceInitial_interpretable (ready.start.rename _))
        ready.step.toReady.traceStep (ready.ys.rename _)
    have separatedI : Interpretable
        ((tableStep r weight).separated (start.weaken table) (ys.weaken table)) :=
      ⟨underI, ready.step.finish⟩
    have separatedAt := ScoreThenReturn.interpret_foldM_separate (tableStep r weight) ready.step
      (start.weaken table) (ys.weaken table) (ready.start.rename _) (ready.ys.rename _)
      ready.source.2.1 separatedI (tab, input)
    have traceAt := Recorder.trace_under ready.recorder ready.start ready.ys underI traceI tab input
    refine (interpret_bind_sfin_apply _ _ ready.source.2 (tab, input)).trans ?_
    rw [separatedAt,
      show interpret ((tableStep r weight).separated (start.weaken table) (ys.weaken table))
          separatedI (tab, input) =
        SFinite.bind (interpret (foldM (Recorder.traceInitial (start.weaken table))
            (r.under table).traceStep (ys.weaken table)) underI (tab, input))
          (Hom.comp (interpret (tableStep r weight).finish ready.step.finish)
            (Space.pair (Hom.identity _) (Hom.constant _ _ (tab, input)))) from
        interpret_bind_sfin_apply _ _ separatedI (tab, input),
      traceAt, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun traced => ?_
    show SFinite.bind (interpret (tableStep r weight).finish ready.step.finish (traced, tab, input))
        (Hom.comp (interpret (Phrase.lift (Phrase.ret observe)) ready.source.2.2)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (tab, input)))) =
      interpret (tableScore r weight observe) ready.score (tab, traced, input)
    rw [ScoreThenReturn.finish_apply ready.step (tab, input) traced, tableScore_apply ready tab traced,
      ScoreThenReturn.scoreThen, ScoreThenReturn.scoreThen, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun _ => ?_
    show SFinite.bind (SFinite.pure _ traced.1)
        (Hom.comp (interpret (Phrase.lift (Phrase.ret observe)) ready.source.2.2)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (tab, input)))) =
      SFinite.pure _ (interpret observe ready.observe (traced.1, tab, input))
    rw [SFinite.pure_bind]
    exact interpret_lift_ret_at observe ready.source.2.2 (traced.1, tab, input)
  · -- Beneath a traced state: the weakened block draws the table.
    refine (interpret_bind_embed (left := .prob) (right := .sfin) (block.weaken _)
      (tableScore r weight observe) ready.target.2 (traced, input)).trans ?_
    exact SFinite.bind_congr (congrArg SFinite.ofProbability
      (interpret_rename_at block ready.block (Renaming.weaken _) _ _ _ fun _ => rfl))
      fun _ => rfl

end Table

/-! ### Lane B's form: a pure read at the choice's key -/

section Block

variable {context : Ctx} {table key aux value element state observed : Ty}

/-- The read sees the choice's key and the table beneath the step's binders. -/
def keyImages :
    Ch.Substitution (key :: table :: context)
      (.product key aux :: element :: state :: table :: context)
  | _, .head => .projectFirst (.var .head)
  | _, .tail .head => .var (.tail (.tail (.tail .head)))
  | _, .tail (.tail boundVar) => .var (.tail (.tail (.tail (.tail boundVar))))

/-- The read value and the step's parts beneath the table. The read sees the
choice's key and the table, and the weight sees the read value. -/
def readImages (rd : Val (key :: table :: context) value) :
    Ch.Substitution (value :: .product key aux :: element :: state :: context)
      (.product key aux :: element :: state :: table :: context)
  | _, .head => rd.subst keyImages
  | _, .tail boundVar =>
      .var (Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken table))) boundVar)

/-- The weight at the value the read gives. -/
def blockWeight (rd : Val (key :: table :: context) value)
    (w : Val (value :: .product key aux :: element :: state :: context) .nnreal) :
    Val (.product key aux :: element :: state :: table :: context) .nnreal :=
  w.subst (readImages rd)

theorem readImages_interpretable {rd : Val (key :: table :: context) value}
    (rdI : Interpretable rd) :
    SubstitutionInterpretable (readImages (aux := aux) (element := element) (state := state) rd) := by
  intro _ boundVar
  match boundVar with
  | .head =>
      refine rdI.subst _ fun boundVar => ?_
      cases boundVar with
      | head => trivial
      | tail boundVar => cases boundVar <;> trivial
  | .tail _ => trivial

theorem blockWeight_interpretable {rd : Val (key :: table :: context) value}
    {w : Val (value :: .product key aux :: element :: state :: context) .nnreal}
    (rdI : Interpretable rd) (wI : Interpretable w) :
    Interpretable (blockWeight rd w) :=
  wI.subst _ (readImages_interpretable rdI)

/-- Lane B's table-block separation: a block drawn before the fold, read
through a pure `rd` at each choice's key, moves past the fold. -/
@[trust_claim] theorem interpret_fold_separate_block (block : Code context .prob table)
    (rd : Val (key :: table :: context) value) (start : Code context .sfin state)
    (choose : Code (element :: state :: context) .sfin (.product key aux))
    (w : Val (value :: .product key aux :: element :: state :: context) .nnreal)
    (u : Val (.product key aux :: element :: state :: context) state)
    (observe : Val (state :: table :: context) observed) (ys : Val context (.list element))
    (ready : TableReady block start ⟨choose, u⟩ (blockWeight rd w) observe ys)
    (input : (environment context).Carrier) :
    interpret (tableSource block start ⟨choose, u⟩ (blockWeight rd w) observe ys) ready.source input =
      interpret (tableTarget block start ⟨choose, u⟩ (blockWeight rd w) observe ys) ready.target
        input :=
  interpret_table_fold_separate ready input

/-- The memo instance: a memo table drawn before the fold, read at each
choice's key. -/
@[trust_claim] theorem interpret_memo_fold_separate (keyed : Key key)
    (body : Code (key :: context) .prob value) (start : Code context .sfin state)
    (choose : Code (element :: state :: context) .sfin (.product key aux))
    (w : Val (value :: .product key aux :: element :: state :: context) .nnreal)
    (u : Val (.product key aux :: element :: state :: context) state)
    (observe : Val (state :: .arrow key value :: context) observed)
    (ys : Val context (.list element))
    (ready : TableReady (Phrase.mem keyed body) start ⟨choose, u⟩
      (blockWeight (.app (.var (.tail .head)) (.var .head)) w) observe ys)
    (input : (environment context).Carrier) :
    interpret (tableSource (Phrase.mem keyed body) start ⟨choose, u⟩
        (blockWeight (.app (.var (.tail .head)) (.var .head)) w) observe ys) ready.source input =
      interpret (tableTarget (Phrase.mem keyed body) start ⟨choose, u⟩
        (blockWeight (.app (.var (.tail .head)) (.var .head)) w) observe ys) ready.target input :=
  interpret_table_fold_separate ready input

end Block

/-! ### Host lists

A fold over a runtime list that holds host values is the host-list chain
`chainCode` that `MemoChain` runs, when the step at each value is the host
step at that value. -/

section Host

variable {context : Ctx} {element state : Ty} {input : Type}

theorem rest_chainCode (step : Code (element :: state :: context) .sfin state)
    (stepI : Interpretable step) (value : input → Val context element)
    (hostStep : input → Code (state :: context) .sfin state) (point : (environment context).Carrier) :
    ∀ (inputs : List input) (valuesI : ∀ y ∈ inputs.map value, Interpretable y)
      (hostI : ∀ y ∈ inputs, Interpretable (hostStep y))
      (_ : ∀ y (member : y ∈ inputs) state,
        interpret step stepI (interpret (value y) (valuesI _ (List.mem_map_of_mem member)) point,
          state, point) = interpret (hostStep y) (hostI y member) (state, point))
      (initial : Code context .sfin state) (initialI : Interpretable initial)
      (chainI : Interpretable (chainCode hostStep inputs initial)),
      interpret (chainCode hostStep inputs initial) chainI point =
        SFinite.bind (interpret initial initialI point)
          (Fold.rest step stepI point
            (interpret (Fold.ofList (inputs.map value)) (Fold.ofList_interpretable valuesI) point)) := by
  intro inputs valuesI hostI stepEq initial initialI chainI
  -- The chain carries the context beside the state; the fold's kernel does not.
  let atPoint : Hom (space state) (SFinite.object (environment (state :: context))) :=
    Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (Hom.constant _ _ point))
  let dropPoint : Hom (environment (state :: context)) (SFinite.object (space state)) :=
    Hom.comp (SFinite.unit _) (Space.first _ _)
  have fused := Fold.kernel_fusion atPoint
    (fun y : {y : input // y ∈ inputs} => chainStep (hostStep y.1) (hostI y.1 y.2))
    (fun y : {y : input // y ∈ inputs} => Fold.stepKernel step stepI point
      (interpret (value y.1) (valuesI _ (List.mem_map_of_mem y.2)) point))
    inputs.attach fun y _ s => by
      refine Eq.trans ?_ (SFinite.pure_bind (domain := environment (state :: context)) (s, point) _).symm
      refine Eq.trans ?_ ((SFinite.bind_unit _).symm.trans (chainStep_apply _ _ _ _)).symm
      show SFinite.bind (Laws.embed .sfin (space state) (interpret step stepI
        (interpret (value y.1) (valuesI _ (List.mem_map_of_mem y.2)) point, s, point))) atPoint = _
      rw [stepEq y.1 y.2 s]
      exact SFinite.bind_congr rfl fun _ => rfl
  have listed : Fold.rest step stepI point
      (interpret (Fold.ofList (inputs.map value)) (Fold.ofList_interpretable valuesI) point) =
        Fold.kernel (fun y : {y : input // y ∈ inputs} => Fold.stepKernel step stepI point
          (interpret (value y.1) (valuesI _ (List.mem_map_of_mem y.2)) point)) inputs.attach :=
    (congrArg (Fold.rest step stepI point) (Fold.interpret_ofList_map value point inputs valuesI)).trans
      (Fold.kernel_map _ _ _)
  refine (SFinite.bind_unit _).symm.trans ?_
  refine (SFinite.bind_congr (right := Hom.comp dropPoint
    (Space.pair (Hom.identity _) (Hom.constant _ _ point))) rfl fun _ => rfl).trans ?_
  refine (chainCode_kernel hostStep dropPoint point inputs hostI initial initialI chainI).trans ?_
  refine SFinite.bind_congr rfl fun s => ?_
  refine Eq.trans ?_ (congrArg (fun kernel => kernel s) listed).symm
  show SFinite.bind (chainKernel hostStep inputs hostI (s, point)) dropPoint = _
  rw [chainKernel_attach]
  refine (congrArg (SFinite.bind · dropPoint)
    ((SFinite.pure_bind (domain := environment (state :: context)) (s, point) _).symm.trans (fused s).symm)).trans ?_
  rw [SFinite.bind_assoc]
  exact (SFinite.bind_congr (right := SFinite.unit _) rfl fun _ => SFinite.pure_bind _ _).trans
    (SFinite.bind_unit _)

/-- A fold over host values is the host-list chain of the host steps. -/
@[trust_claim] theorem interpret_foldM_ofList (initial : Code context .sfin state)
    (step : Code (element :: state :: context) .sfin state) (value : input → Val context element)
    (hostStep : input → Code (state :: context) .sfin state) (inputs : List input)
    (initialI : Interpretable initial) (stepI : Interpretable step)
    (valuesI : ∀ y ∈ inputs.map value, Interpretable y)
    (hostI : ∀ y ∈ inputs, Interpretable (hostStep y)) (point : (environment context).Carrier)
    (stepEq : ∀ y (member : y ∈ inputs) state,
      interpret step stepI (interpret (value y) (valuesI _ (List.mem_map_of_mem member)) point,
        state, point) = interpret (hostStep y) (hostI y member) (state, point))
    (interpretable : Interpretable (foldM initial step (Fold.ofList (inputs.map value))))
    (chainI : Interpretable (chainCode hostStep inputs initial)) :
    interpret (foldM initial step (Fold.ofList (inputs.map value))) interpretable point =
      interpret (chainCode hostStep inputs initial) chainI point :=
  (interpret_foldM_sfin initial step _ initialI stepI (Fold.ofList_interpretable valuesI)
    interpretable point).trans
    (rest_chainCode step stepI value hostStep point inputs valuesI hostI stepEq initial initialI
      chainI).symm

end Host

end RePPL.Ch.HigherOrder
