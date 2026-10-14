import RePPL.Ch.HigherOrder.MemoChain.Fold
import Trust.Claim

set_option autoImplicit false

/-!
# Read views over runtime score sites

A read view writes a score as a product over a runtime list of atoms. An atom
reads a table at a finite list of keys, which the allocation and the atom fix,
and scores a likelihood of the table's values there. The list keeps the keys'
order and repeats, so an atom may read one key twice or two keys together.

The view's program draws the allocation, then the table, scores the product of
every atom's likelihood at the table's values at its keys, and observes
(`ReadView.program`). At a drawn allocation and table its law is that score
followed by the observation (`ReadView.scoreObserve_apply`), and the score is
the product over the atoms the allocation lists (`ReadView.interpret_weight`).

A table separated past a fold (`tableTarget`) is a view's program when each
step's weight is a likelihood of the table's values at keys the step's choice,
element and state give (`read_view_sound`). The atoms are the fold's record, a
runtime list, so neither program depends on the list's length.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

section Lists

variable {context : Ctx} {key value site : Ty}

/-- A table's values at a list of keys, in the keys' order and with their
repeats. -/
def readList (table : Val context (.arrow key value)) (keys : Val context (.list key)) :
    Val context (.list value) :=
  .listFold (.lam (.lam (.listCons (.app ((table.weaken _).weaken _) (.var (.tail .head)))
    (.var .head)))) .listNil keys

/-- The product of a factor over a list, in the list's order. -/
def listProduct (items : Val context (.list site)) (factor : Val (site :: context) .nnreal) :
    Val context .nnreal :=
  .listFold (.lam (.lam (.nnrealMul (factor.weaken _) (.var .head)))) (.nnrat 1) items

theorem readList_interpretable {table : Val context (.arrow key value)}
    {keys : Val context (.list key)} (tableI : Interpretable table) (keysI : Interpretable keys) :
    Interpretable (readList table keys) :=
  ⟨⟨⟨(tableI.rename _).rename _, trivial⟩, trivial⟩, trivial, keysI⟩

theorem listProduct_interpretable {items : Val context (.list site)}
    {factor : Val (site :: context) .nnreal} (itemsI : Interpretable items)
    (factorI : Interpretable factor) : Interpretable (listProduct items factor) :=
  ⟨⟨factorI.rename _, trivial⟩, trivial, itemsI⟩

/-- The read list reads the table at each key. -/
@[trust_claim] theorem interpret_readList (table : Val context (.arrow key value))
    (keys : Val context (.list key)) (tableI : Interpretable table) (keysI : Interpretable keys)
    (interpretable : Interpretable (readList table keys)) (input : (environment context).Carrier) :
    interpret (readList table keys) interpretable input =
      (interpret keys keysI input).map (interpret table tableI input) := by
  have entries : ∀ (point : (space key).Carrier) (rest : (space (.list value)).Carrier),
      interpret (Phrase.lam (Phrase.lam (Phrase.listCons
          (Phrase.app ((table.weaken key).weaken (.list value)) (Phrase.var (Var.tail Var.head)))
          (Phrase.var Var.head)))) interpretable.1 input point rest =
        interpret table tableI input point :: rest :=
    fun point rest => congrArg (fun read : (space (.arrow key value)).Carrier => read point :: rest)
      ((interpret_rename_at (table.weaken key) (tableI.rename _) (Renaming.weaken _)
        ((tableI.rename _).rename _) (rest, (point, input)) (point, input) fun _ => rfl).trans
        (interpret_rename_at table tableI (Renaming.weaken _) _ (point, input) input fun _ => rfl))
  refine (interpret_listFold _ _ keys interpretable input).trans ?_
  rw [show interpret keys interpretable.2.2 input = interpret keys keysI input from rfl]
  refine (congrArg (fun step => List.foldr step [] (interpret keys keysI input))
    (funext fun point => funext fun rest => entries point rest)).trans ?_
  generalize interpret keys keysI input = list
  induction list with
  | nil => rfl
  | cons head tail induction => exact congrArg (_ :: ·) induction

/-- The product reads as the product of the factor's readings at the items. -/
@[trust_claim] theorem interpret_listProduct (items : Val context (.list site))
    (factor : Val (site :: context) .nnreal) (itemsI : Interpretable items)
    (factorI : Interpretable factor) (interpretable : Interpretable (listProduct items factor))
    (input : (environment context).Carrier) :
    interpret (listProduct items factor) interpretable input =
      (interpret items itemsI input).foldr
        (fun item total => Semantics.base.nnrealMul (interpret factor factorI (item, input)) total)
        (Semantics.base.nnrealLiteral 1) := by
  have entries : ∀ (item : (space site).Carrier) (total : (space .nnreal).Carrier),
      interpret (Phrase.lam (Phrase.lam (Phrase.nnrealMul (factor.weaken .nnreal) (Phrase.var Var.head))))
          interpretable.1 input item total =
        Semantics.base.nnrealMul (interpret factor factorI (item, input)) total :=
    fun item total => congrArg (Semantics.base.nnrealMul · total)
      (interpret_rename_at factor factorI (Renaming.weaken _) _ (total, (item, input)) (item, input)
        fun _ => rfl)
  refine (interpret_listFold _ _ items interpretable input).trans ?_
  exact congrArg (fun step => List.foldr step (Semantics.base.nnrealLiteral 1)
    (interpret items itemsI input)) (funext fun item => funext fun total => entries item total)

end Lists

/-- A score written as a product over a runtime list of atoms. `sites` lists
the atoms an allocation gives, `reads` the keys an atom reads, in order and with
repeats, and `likelihood` scores the table's values at those keys. None of them
reads the table. -/
structure ReadView (context : Ctx) (alloc site key value : Ty) where
  sites : Val (alloc :: context) (.list site)
  reads : Val (site :: alloc :: context) (.list key)
  likelihood : Val (.list value :: site :: alloc :: context) .nnreal

namespace ReadView

variable {context : Ctx} {alloc site key value observed : Ty}
  (view : ReadView context alloc site key value)

/-- The likelihood at an atom beneath the table: the values it reads are the
table's at the atom's keys. -/
def atomImages :
    Ch.Substitution (.list value :: site :: alloc :: context)
      (site :: .arrow key value :: alloc :: context)
  | _, .head => readList (.var (.tail .head)) (view.reads.rename (Renaming.lift (Renaming.weaken _)))
  | _, .tail .head => .var .head
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

/-- The view's score beneath the table: the product over the allocation's
atoms. -/
def weight : Val (.arrow key value :: alloc :: context) .nnreal :=
  listProduct (view.sites.weaken _) (view.likelihood.subst view.atomImages)

/-- Beneath the allocation and the table: score the atoms, then observe. -/
def scoreObserve (observe : Val (.arrow key value :: alloc :: context) observed) :
    Code (.arrow key value :: alloc :: context) .sfin observed :=
  Phrase.bind (left := .sfin) (right := .sfin) (.score view.weight) (.lift (.ret (observe.weaken .unit)))

/-- Draw the allocation, then the table, score the atoms against the table,
and observe. -/
def program (allocation : Code context .sfin alloc) (block : Code context .prob (.arrow key value))
    (observe : Val (.arrow key value :: alloc :: context) observed) : Code context .sfin observed :=
  Phrase.bind (left := .sfin) (right := .sfin) allocation
    (Phrase.bind (left := .prob) (right := .sfin) (block.weaken alloc) (view.scoreObserve observe))

/-- The parts of a view are interpretable. -/
structure Ready : Prop where
  sites : Interpretable view.sites
  reads : Interpretable view.reads
  likelihood : Interpretable view.likelihood

variable {view}

theorem atomImages_interpretable (ready : view.Ready) :
    SubstitutionInterpretable view.atomImages := by
  intro _ boundVar
  cases boundVar with
  | head => exact readList_interpretable trivial (ready.reads.rename _)
  | tail boundVar => cases boundVar <;> trivial

theorem Ready.weight (ready : view.Ready) : Interpretable view.weight :=
  listProduct_interpretable (ready.sites.rename _)
    (ready.likelihood.subst _ (atomImages_interpretable ready))

theorem Ready.scoreObserve (ready : view.Ready)
    {observe : Val (.arrow key value :: alloc :: context) observed} (observeI : Interpretable observe) :
    Interpretable (view.scoreObserve observe) :=
  ⟨ready.weight, observeI.rename _⟩

theorem Ready.program (ready : view.Ready) {allocation : Code context .sfin alloc}
    {block : Code context .prob (.arrow key value)}
    {observe : Val (.arrow key value :: alloc :: context) observed}
    (allocationI : Interpretable allocation) (blockI : Interpretable block)
    (observeI : Interpretable observe) :
    Interpretable (view.program allocation block observe) :=
  ⟨allocationI, blockI.rename _, ready.scoreObserve observeI⟩

variable (ready : view.Ready)

/-- An atom's likelihood at the table's values at its keys. -/
noncomputable def atomWeight (tab : (space (.arrow key value)).Carrier) (z : (space alloc).Carrier)
    (input : (environment context).Carrier) (atom : (space site).Carrier) : (space .nnreal).Carrier :=
  interpret view.likelihood ready.likelihood
    ((interpret view.reads ready.reads (atom, z, input)).map tab, atom, z, input)

/-- The view's score: the product over the allocation's atoms of each one's
likelihood at the table's values at its keys. -/
@[trust_claim] theorem interpret_weight (tab : (space (.arrow key value)).Carrier)
    (z : (space alloc).Carrier) (input : (environment context).Carrier) :
    interpret view.weight ready.weight (tab, z, input) =
      (interpret view.sites ready.sites (z, input)).foldr
        (fun atom total => Semantics.base.nnrealMul (atomWeight ready tab z input atom) total)
        (Semantics.base.nnrealLiteral 1) := by
  have factorI := ready.likelihood.subst _ (atomImages_interpretable ready)
  refine (interpret_listProduct _ _ (ready.sites.rename _) factorI ready.weight (tab, z, input)).trans ?_
  rw [interpret_rename_at view.sites ready.sites (Renaming.weaken _) _ (tab, z, input) (z, input)
    fun _ => rfl]
  refine congrArg (fun step => List.foldr step (Semantics.base.nnrealLiteral 1)
    (interpret view.sites ready.sites (z, input))) (funext fun atom => funext fun total => ?_)
  refine congrArg (Semantics.base.nnrealMul · total) ?_
  refine interpret_subst_at view.likelihood ready.likelihood view.atomImages
    (atomImages_interpretable ready) factorI _ _ fun boundVar => ?_
  cases boundVar with
  | head =>
      refine (interpret_readList (.var (.tail .head)) _ (by trivial) (ready.reads.rename _) _ _).trans ?_
      exact congrArg (List.map tab)
        (interpret_rename_at view.reads ready.reads _ _ _ (atom, z, input) fun boundVar => by
          cases boundVar <;> rfl)
  | tail boundVar => cases boundVar <;> rfl

/-- At a drawn allocation and table, the view scores the atoms and then
observes. -/
@[trust_claim] theorem scoreObserve_apply {observe : Val (.arrow key value :: alloc :: context) observed}
    (observeI : Interpretable observe) (tab : (space (.arrow key value)).Carrier)
    (z : (space alloc).Carrier) (input : (environment context).Carrier) :
    interpret (view.scoreObserve observe) (ready.scoreObserve observeI) (tab, z, input) =
      ScoreThenReturn.scoreThen
        ((interpret view.sites ready.sites (z, input)).foldr
          (fun atom total => Semantics.base.nnrealMul (atomWeight ready tab z input atom) total)
          (Semantics.base.nnrealLiteral 1))
        (SFinite.pure _ (interpret observe observeI (tab, z, input))) := by
  rw [show interpret (view.scoreObserve observe) (ready.scoreObserve observeI) (tab, z, input) = _ from
    interpret_bind_sfin_apply _ (.lift (.ret (observe.weaken .unit))) (ready.scoreObserve observeI)
      (tab, z, input)]
  refine SFinite.bind_congr (congrArg scoreValue.toFun (interpret_weight ready tab z input))
    fun unitValue => ?_
  show interpret (Phrase.lift (Phrase.ret (observe.weaken .unit))) (ready.scoreObserve observeI).2
      (unitValue, tab, z, input) = _
  refine (interpret_lift_ret_at _ _ _).trans (congrArg (SFinite.pure _) ?_)
  exact interpret_rename_at observe observeI (Renaming.weaken _) _ _ _ fun _ => rfl

end ReadView

/-! ### The view of a table separated past a fold -/

/-- A fold step's reads: the keys a step reads, from its choice, element and
state, and the likelihood of the table's values at them. -/
structure StepReads (context : Ctx) (element state choice key value : Ty) where
  keys : Val (choice :: element :: state :: context) (.list key)
  likelihood : Val (.list value :: choice :: element :: state :: context) .nnreal

namespace StepReads

variable {context : Ctx} {element state choice key value observed : Ty}
  (reads : StepReads context element state choice key value)

/-- The keys beneath the table. -/
def keysBelow : Renaming (choice :: element :: state :: context)
    (choice :: element :: state :: .arrow key value :: context) :=
  Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken _)))

/-- The likelihood beneath the table reads the table at the step's keys. -/
def stepImages :
    Ch.Substitution (.list value :: choice :: element :: state :: context)
      (choice :: element :: state :: .arrow key value :: context)
  | _, .head => readList (.var (.tail (.tail (.tail .head)))) (reads.keys.rename keysBelow)
  | _, .tail .head => .var .head
  | _, .tail (.tail .head) => .var (.tail .head)
  | _, .tail (.tail (.tail .head)) => .var (.tail (.tail .head))
  | _, .tail (.tail (.tail (.tail boundVar))) => .var (.tail (.tail (.tail (.tail boundVar))))

/-- The step's weight beneath the table: the likelihood at the table's values
at the step's keys. -/
def weight : Val (choice :: element :: state :: .arrow key value :: context) .nnreal :=
  reads.likelihood.subst reads.stepImages

/-- A record entry's choice, element and state. -/
def entryImages :
    Ch.Substitution (choice :: element :: state :: context)
      (Entry element state choice :: Traced element state choice :: context)
  | _, .head => .projectSecond (.projectSecond (.var .head))
  | _, .tail .head => .projectFirst (.var .head)
  | _, .tail (.tail .head) => .projectFirst (.projectSecond (.var .head))
  | _, .tail (.tail (.tail boundVar)) => .var (.tail (.tail boundVar))

/-- The likelihood's values above a record entry. -/
def likelihoodImages :
    Ch.Substitution (.list value :: choice :: element :: state :: context)
      (.list value :: Entry element state choice :: Traced element state choice :: context)
  | _, .head => .var .head
  | _, .tail boundVar => (entryImages boundVar).weaken _

/-- The record's view: one atom per step, reading the step's keys. -/
def view : ReadView context (Traced element state choice) (Entry element state choice) key value where
  sites := .projectSecond (.var .head)
  reads := reads.keys.subst entryImages
  likelihood := reads.likelihood.subst likelihoodImages

/-- The observation of the separated fold, read from the traced state. -/
def observeAt :
    Ch.Substitution (state :: .arrow key value :: context)
      (.arrow key value :: Traced element state choice :: context) :=
  -- Nested, so that the matcher reduces at a variable beneath the table.
  fun {_} boundVar => match boundVar with
    | .head => .projectFirst (.var (.tail .head))
    | .tail rest => match rest with
      | .head => .var .head
      | .tail boundVar => .var (.tail (.tail boundVar))

/-- The parts of a step's reads are interpretable. -/
structure Ready : Prop where
  keys : Interpretable reads.keys
  likelihood : Interpretable reads.likelihood

variable {reads}

theorem entryImages_interpretable :
    SubstitutionInterpretable (entryImages (context := context) (element := element) (state := state)
      (choice := choice)) := by
  intro _ boundVar
  cases boundVar with
  | head => trivial
  | tail boundVar =>
      cases boundVar with
      | head => trivial
      | tail boundVar => cases boundVar <;> trivial

theorem stepImages_interpretable (ready : reads.Ready) : SubstitutionInterpretable reads.stepImages := by
  intro _ boundVar
  cases boundVar with
  | head => exact readList_interpretable trivial (ready.keys.rename _)
  | tail boundVar =>
      cases boundVar with
      | head => trivial
      | tail boundVar =>
          cases boundVar with
          | head => trivial
          | tail boundVar => cases boundVar <;> trivial

theorem likelihoodImages_interpretable :
    SubstitutionInterpretable (likelihoodImages (context := context) (element := element) (state := state)
      (choice := choice) (value := value)) := by
  intro _ boundVar
  cases boundVar with
  | head => trivial
  | tail boundVar => exact (entryImages_interpretable boundVar).rename _

theorem observeAt_interpretable :
    SubstitutionInterpretable (observeAt (context := context) (element := element) (state := state)
      (choice := choice) (key := key) (value := value)) := by
  intro _ boundVar
  cases boundVar with
  | head => trivial
  | tail boundVar => cases boundVar <;> trivial

theorem Ready.weight (ready : reads.Ready) : Interpretable reads.weight :=
  ready.likelihood.subst _ (stepImages_interpretable ready)

theorem Ready.view (ready : reads.Ready) : reads.view.Ready :=
  { sites := trivial, reads := ready.keys.subst _ entryImages_interpretable
    likelihood := ready.likelihood.subst _ likelihoodImages_interpretable }

variable (ready : reads.Ready)

/-- The step's likelihood at the table's values at its keys. -/
noncomputable def stepWeight (tab : (space (.arrow key value)).Carrier)
    (input : (environment context).Carrier) (entry : (space (Entry element state choice)).Carrier) :
    (space .nnreal).Carrier :=
  interpret reads.likelihood ready.likelihood
    ((interpret reads.keys ready.keys (entry.2.2, entry.1, entry.2.1, input)).map tab,
      entry.2.2, entry.1, entry.2.1, input)

theorem interpret_weight (tab : (space (.arrow key value)).Carrier)
    (input : (environment context).Carrier) (entry : (space (Entry element state choice)).Carrier) :
    interpret reads.weight ready.weight (entry.2.2, entry.1, entry.2.1, tab, input) =
      stepWeight ready tab input entry := by
  refine interpret_subst_at reads.likelihood ready.likelihood reads.stepImages
    (stepImages_interpretable ready) ready.weight _ _ fun boundVar => ?_
  cases boundVar with
  | head =>
      refine (interpret_readList (.var (.tail (.tail (.tail .head)))) _ (by trivial) (ready.keys.rename _) _ _).trans ?_
      exact congrArg (List.map tab)
        (interpret_rename_at reads.keys ready.keys keysBelow _ _ _ fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail boundVar =>
              cases boundVar with
              | head => rfl
              | tail boundVar => cases boundVar <;> rfl)
  | tail boundVar =>
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          cases boundVar with
          | head => rfl
          | tail boundVar => cases boundVar <;> rfl

theorem view_atomWeight (tab : (space (.arrow key value)).Carrier)
    (traced : (space (Traced element state choice)).Carrier) (input : (environment context).Carrier)
    (entry : (space (Entry element state choice)).Carrier) :
    ReadView.atomWeight ready.view tab traced input entry = stepWeight ready tab input entry := by
  have keysAt : interpret reads.view.reads ready.view.reads (entry, traced, input) =
      interpret reads.keys ready.keys (entry.2.2, entry.1, entry.2.1, input) :=
    interpret_subst_at reads.keys ready.keys entryImages entryImages_interpretable _ _ _ fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          cases boundVar with
          | head => rfl
          | tail boundVar => cases boundVar <;> rfl
  unfold ReadView.atomWeight stepWeight
  rw [keysAt]
  refine interpret_subst_at reads.likelihood ready.likelihood likelihoodImages
    likelihoodImages_interpretable ready.view.likelihood _ _ fun boundVar => ?_
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      refine (interpret_rename_at _ (entryImages_interpretable boundVar) (Renaming.weaken _) _
        (_, entry, traced, input) (entry, traced, input) fun _ => rfl).trans ?_
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          cases boundVar with
          | head => rfl
          | tail boundVar => cases boundVar <;> rfl

end StepReads

section Sound

variable {context : Ctx} {element state choice key value observed : Ty}
  {block : Code context .prob (.arrow key value)} {start : Code context .sfin state}
  {r : Recorder context element state choice} {reads : StepReads context element state choice key value}
  {observe : Val (state :: .arrow key value :: context) observed} {ys : Val context (.list element)}

/-- A table separated past a fold whose steps read the table at key lists is
the program of the record's read view: the trace fold allocates the atoms, the
table is drawn once, and each step's likelihood is scored at the table's values
at its keys. -/
@[trust_claim] theorem read_view_sound (readsReady : reads.Ready)
    (ready : TableReady block start r reads.weight observe ys) (input : (environment context).Carrier) :
    interpret (tableTarget block start r reads.weight observe ys) ready.target input =
      interpret (reads.view.program (foldM (Recorder.traceInitial start) r.traceStep ys) block
          (observe.subst (StepReads.observeAt (element := element) (choice := choice))))
        (readsReady.view.program ready.target.1 ready.block
          (ready.observe.subst _ (StepReads.observeAt_interpretable (element := element) (choice := choice)))) input := by
  have observeI := ready.observe.subst _ (StepReads.observeAt_interpretable (element := element) (choice := choice))
  refine (interpret_bind_sfin_apply _ _ ready.target input).trans
    ((SFinite.bind_congr rfl fun traced => ?_).trans (interpret_bind_sfin_apply _ _ _ input).symm)
  refine (interpret_bind_embed (left := .prob) (right := .sfin) (block.weaken _)
    (tableScore r reads.weight observe) ready.target.2 (traced, input)).trans
    ((SFinite.bind_congr rfl fun tab => ?_).trans
      (interpret_bind_embed (left := .prob) (right := .sfin) (block.weaken _)
        (reads.view.scoreObserve (observe.subst (StepReads.observeAt (element := element) (choice := choice))))
        (readsReady.view.program ready.target.1 ready.block observeI).2 (traced, input)).symm)
  show interpret (tableScore r reads.weight observe) ready.score (tab, traced, input) =
    interpret (reads.view.scoreObserve (observe.subst (StepReads.observeAt (element := element) (choice := choice))))
      (readsReady.view.scoreObserve observeI) (tab, traced, input)
  rw [tableScore_apply ready tab traced input, ReadView.scoreObserve_apply readsReady.view observeI]
  congr 2
  · refine congrArg (fun step => List.foldr step (Semantics.base.nnrealLiteral 1) traced.2)
      (funext fun entry => funext fun total => congrArg (Semantics.base.nnrealMul · total) ?_)
    exact (StepReads.interpret_weight readsReady tab input entry).trans
      (StepReads.view_atomWeight readsReady tab traced input entry).symm
  · exact (interpret_subst_at observe ready.observe (StepReads.observeAt (element := element) (choice := choice))
      (StepReads.observeAt_interpretable (element := element) (choice := choice)) observeI _ _ fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail boundVar => cases boundVar <;> rfl).symm

end Sound

/-! ### One read per step -/

namespace StepReads

variable {context : Ctx} {element state choice key value : Ty}

/-- A step that reads the table at one key: the likelihood is the weight at
the one value read. -/
def single (at_ : Val (choice :: element :: state :: context) key)
    (weight : Val (value :: choice :: element :: state :: context) .nnreal) :
    StepReads context element state choice key value where
  keys := .listCons at_ .listNil
  likelihood := listProduct (.var .head) (weight.rename (Renaming.lift (Renaming.weaken _)))

variable {at_ : Val (choice :: element :: state :: context) key}
  {weight : Val (value :: choice :: element :: state :: context) .nnreal}

theorem single_ready (atI : Interpretable at_) (weightI : Interpretable weight) :
    (single at_ weight).Ready :=
  { keys := ⟨atI, trivial⟩, likelihood := listProduct_interpretable trivial (weightI.rename _) }

/-- One read's likelihood is the weight at the table's value at the key. -/
theorem single_stepWeight (atI : Interpretable at_) (weightI : Interpretable weight)
    (tab : (space (.arrow key value)).Carrier) (input : (environment context).Carrier)
    (entry : (space (Entry element state choice)).Carrier) :
    stepWeight (single_ready atI weightI) tab input entry =
      interpret weight weightI
        (tab (interpret at_ atI (entry.2.2, entry.1, entry.2.1, input)), entry.2.2, entry.1, entry.2.1,
          input) := by
  unfold stepWeight
  refine (interpret_listProduct (.var .head) _ (by trivial) (weightI.rename _) _ _).trans ?_
  show Semantics.base.nnrealMul _ (Semantics.base.nnrealLiteral 1) = _
  rw [show Semantics.base.nnrealLiteral 1 = Problib.Real.NNReal.one from Problib.Real.NNReal.ofRat_one,
    show Semantics.base.nnrealMul = Problib.Real.NNReal.mul from rfl, Problib.Real.NNReal.mul_one]
  exact interpret_rename_at weight weightI _ (weightI.rename _) _ _ fun boundVar => by
    cases boundVar <;> rfl

end StepReads

section Congruence

variable {context : Ctx} {table element state choice observed : Ty}
  {block : Code context .prob table} {start : Code context .sfin state}
  {r : Recorder context element state choice}
  {first second : Val (choice :: element :: state :: table :: context) .nnreal}
  {observe : Val (state :: table :: context) observed} {ys : Val context (.list element)}

/-- Step weights that agree at every point give the separated targets one law. -/
theorem tableTarget_congr (firstReady : TableReady block start r first observe ys)
    (secondReady : TableReady block start r second observe ys)
    (agree : ∀ point, interpret first firstReady.weight point = interpret second secondReady.weight point)
    (input : (environment context).Carrier) :
    interpret (tableTarget block start r first observe ys) firstReady.target input =
      interpret (tableTarget block start r second observe ys) secondReady.target input := by
  refine (interpret_bind_sfin_apply _ _ firstReady.target input).trans
    ((SFinite.bind_congr rfl fun traced => ?_).trans
      (interpret_bind_sfin_apply _ _ secondReady.target input).symm)
  refine (interpret_bind_embed (left := .prob) (right := .sfin) (block.weaken _) _ firstReady.target.2
    (traced, input)).trans ((SFinite.bind_congr rfl fun tab => ?_).trans
      (interpret_bind_embed (left := .prob) (right := .sfin) (block.weaken _) _ secondReady.target.2
        (traced, input)).symm)
  show interpret (tableScore r first observe) firstReady.score (tab, traced, input) =
    interpret (tableScore r second observe) secondReady.score (tab, traced, input)
  rw [tableScore_apply firstReady tab traced input, tableScore_apply secondReady tab traced input]
  refine congrArg (fun weight => ScoreThenReturn.scoreThen weight _) ?_
  exact congrArg (fun step => List.foldr step (Semantics.base.nnrealLiteral 1) traced.2)
    (funext fun entry => funext fun total => congrArg (Semantics.base.nnrealMul · total) (agree _))

end Congruence

end RePPL.Ch.HigherOrder
