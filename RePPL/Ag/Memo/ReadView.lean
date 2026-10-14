import RePPL.Ag.Memo.Separate
import RePPL.Ch.HigherOrder.MemoCollapse.ReadView
import Trust.Claim

set_option autoImplicit false

/-!
# Reading a separated fold's reads

A fold step separated past its table reads the table once, at a key its
choice, element and state give, and scores a weight of the value read.
`singleRead?` reads that step as its read view, the key and the weight beneath
the table, or refuses at the part that reads the table: a key computed from a
table value, or a weight that reads the table beyond the step's read.

The cut `Templates.tableReadView` ([Cuts](Cuts.lean)) answers a request about
the separated target from an answer about the read view's program, whose atoms
are the fold's record.
-/

namespace RePPL.Ag.Memo

open Ch Ch.HigherOrder

variable {context : Ctx} {element state choice key value : Ty}

/-- The key beneath the table. -/
def keyDrop :
    Finite.PartialRenaming (choice :: element :: state :: .arrow key value :: context)
      (choice :: element :: state :: context) :=
  Finite.PartialRenaming.lift (Finite.PartialRenaming.lift (Finite.PartialRenaming.lift Finite.dropping))

/-- The weight beneath the table, above the value read. -/
def weightDrop :
    Finite.PartialRenaming (value :: choice :: element :: state :: .arrow key value :: context)
      (value :: choice :: element :: state :: context) :=
  Finite.PartialRenaming.lift keyDrop

@[trust_claim] def keyRefusal : String :=
  "read view: the read's key reads the table, so the key depends on a table value"

@[trust_claim] def weightRefusal : String :=
  "read view: the weight reads the table beyond the step's read, so its reads are not a finite key list"

/-- A step's one read beneath the table: the key, and the weight of the value
read there. -/
structure SingleRead (context : Ctx) (element state choice key value : Ty) where
  below : Val (choice :: element :: state :: context) key
  scored : Val (value :: choice :: element :: state :: context) .nnreal

/-- The step's reads: one key. -/
abbrev SingleRead.reads (parts : SingleRead context element state choice key value) :
    StepReads context element state choice key value :=
  StepReads.single parts.below parts.scored

/-- The parts of a single read are interpretable. -/
structure SingleRead.Ready (parts : SingleRead context element state choice key value) : Prop where
  below : Interpretable parts.below
  scored : Interpretable parts.scored

theorem SingleRead.Ready.reads {parts : SingleRead context element state choice key value}
    (ready : parts.Ready) : parts.reads.Ready :=
  StepReads.single_ready ready.below ready.scored

/-- Read a step that reads the table at one key as its read view, or refuse at
the part that reads the table. -/
def singleRead? (at_ : Val (choice :: element :: state :: .arrow key value :: context) key)
    (weight : Val (value :: choice :: element :: state :: .arrow key value :: context) .nnreal) :
    Except String (SingleRead context element state choice key value) :=
  match Finite.renameOption at_ keyDrop with
  | none => .error keyRefusal
  | some below =>
      match Finite.renameOption weight weightDrop with
      | none => .error weightRefusal
      | some scored => .ok ⟨below, scored⟩

theorem keyDrop_inverse :
    ∀ {ty : Ty} (boundVar : Var (choice :: element :: state :: .arrow key value :: context) ty)
      (image : Var _ ty), keyDrop boundVar = some image → StepReads.keysBelow image = boundVar :=
  lift_inverse (lift_inverse (lift_inverse dropping_inverse))

/-- An accepted step's key and weight are the read's parts beneath the table. -/
theorem singleRead?_ok {at_ : Val (choice :: element :: state :: .arrow key value :: context) key}
    {weight : Val (value :: choice :: element :: state :: .arrow key value :: context) .nnreal}
    {parts : SingleRead context element state choice key value}
    (viewed : singleRead? at_ weight = .ok parts) :
    at_ = parts.below.rename StepReads.keysBelow ∧
      weight = parts.scored.rename (Renaming.lift StepReads.keysBelow) := by
  unfold singleRead? at viewed
  split at viewed
  · cases viewed
  rename_i below hk
  split at viewed
  · cases viewed
  rename_i scored hw
  cases viewed
  exact ⟨(Finite.rename_of_renameOption at_ _ _ keyDrop_inverse hk).symm,
    (Finite.rename_of_renameOption weight _ _ (lift_inverse keyDrop_inverse) hw).symm⟩

/-- The table read at the key, beneath the step's choice, element and state. -/
abbrev tableRead (at_ : Val (choice :: element :: state :: .arrow key value :: context) key) :
    Val (choice :: element :: state :: .arrow key value :: context) value :=
  .app (.var (.tail (.tail (.tail .head)))) at_

theorem tableRead_interpretable {at_ : Val (choice :: element :: state :: .arrow key value :: context) key}
    (atI : Interpretable at_) : Interpretable (tableRead at_) :=
  ⟨trivial, atI⟩

/-- An accepted step's weight at its read is the view's weight, at every point. -/
theorem singleRead_agree {at_ : Val (choice :: element :: state :: .arrow key value :: context) key}
    {weight : Val (value :: choice :: element :: state :: .arrow key value :: context) .nnreal}
    {parts : SingleRead context element state choice key value}
    (viewed : singleRead? at_ weight = .ok parts) (partsReady : parts.Ready)
    (atI : Interpretable at_) (weightI : Interpretable weight)
    (point : (environment (choice :: element :: state :: .arrow key value :: context)).Carrier) :
    interpret (weight.subst (valueImages (tableRead at_)))
        (weightI.subst _ (valueImages_interpretable (tableRead_interpretable atI))) point =
      interpret parts.reads.weight partsReady.reads.weight point := by
  obtain ⟨rfl, rfl⟩ := singleRead?_ok viewed
  obtain ⟨below, scored⟩ := parts
  obtain ⟨belowI, scoredI⟩ := partsReady
  obtain ⟨choiceValue, elementValue, stateValue, tab, input⟩ := point
  have atAt : interpret (below.rename StepReads.keysBelow) atI
      (choiceValue, elementValue, stateValue, tab, input) =
        interpret below belowI (choiceValue, elementValue, stateValue, input) :=
    interpret_rename_at below belowI _ atI _ _ fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          cases boundVar with
          | head => rfl
          | tail boundVar => cases boundVar <;> rfl
  refine (interpret_subst_at (scored.rename (Renaming.lift StepReads.keysBelow)) weightI _
    (valueImages_interpretable (tableRead_interpretable atI)) _ _
    (tab (interpret below belowI (choiceValue, elementValue, stateValue, input)), choiceValue, elementValue,
      stateValue, tab, input) fun boundVar => ?_).trans ?_
  · cases boundVar with
    | head => exact congrArg tab atAt
    | tail _ => rfl
  refine (interpret_rename_at scored scoredI _ weightI _
    (tab (interpret below belowI (choiceValue, elementValue, stateValue, input)), choiceValue, elementValue,
      stateValue, input) fun boundVar => ?_).trans ?_
  · cases boundVar with
    | head => rfl
    | tail boundVar =>
        cases boundVar with
        | head => rfl
        | tail boundVar =>
            cases boundVar with
            | head => rfl
            | tail boundVar => cases boundVar <;> rfl
  refine Eq.trans ?_ ((StepReads.interpret_weight (StepReads.single_ready belowI scoredI) tab input
    (elementValue, stateValue, choiceValue)).symm)
  exact (StepReads.single_stepWeight belowI scoredI tab input (elementValue, stateValue, choiceValue)).symm

section Law

variable {observed : Ty} {block : Code context .prob (.arrow key value)} {start : Code context .sfin state}
  {r : Recorder context element state choice}
  {at_ : Val (choice :: element :: state :: .arrow key value :: context) key}
  {weight : Val (value :: choice :: element :: state :: .arrow key value :: context) .nnreal}
  {observe : Val (state :: .arrow key value :: context) observed} {ys : Val context (.list element)}
  {parts : SingleRead context element state choice key value}

/-- The view's weight in place of the step's. -/
theorem TableReady.ofView (ready : TableReady block start r (weight.subst (valueImages (tableRead at_))) observe ys)
    (partsReady : parts.Ready) : TableReady block start r parts.reads.weight observe ys :=
  { ready with weight := partsReady.reads.weight }

/-- A separated fold whose steps read the table once has the law of the
record's read view program. -/
@[trust_claim] theorem interpret_tableTarget_view (viewed : singleRead? at_ weight = .ok parts)
    (ready : TableReady block start r (weight.subst (valueImages (tableRead at_))) observe ys)
    (atI : Interpretable at_) (weightI : Interpretable weight) (partsReady : parts.Ready)
    (input : (environment context).Carrier) :
    interpret (tableTarget block start r (weight.subst (valueImages (tableRead at_))) observe ys)
        ready.target input =
      interpret (parts.reads.view.program (foldM (Recorder.traceInitial start) r.traceStep ys) block
          (observe.subst (StepReads.observeAt (element := element) (choice := choice))))
        (partsReady.reads.view.program ready.target.1 ready.block
          (ready.observe.subst _ (StepReads.observeAt_interpretable (element := element) (choice := choice))))
        input :=
  have viewReady := TableReady.ofView ready partsReady
  (tableTarget_congr ready viewReady (singleRead_agree viewed partsReady atI weightI) input).trans
    (read_view_sound partsReady.reads viewReady input)

end Law

end RePPL.Ag.Memo
