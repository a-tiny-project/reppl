module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.SMC.Statistic.Evidence
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Syntax.Core
import Probability.Analysis.Gaussian.Network.Moments
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # The genealogy of a statistic filter (H2)

A filter that carries statistics in place of paths still answers for paths: it
records, at each row, every lane's ancestor and every lane's evaluated source
label, and reconstructs a lane's path from that history on demand.

**The history.** Rows are recorded at fixed capacity `capacity`, one history
row per data row, and each history row holds one entry per lane:
`Ancestors count capacity` holds the ancestor rows and `Labels` the label rows.
The cursor `k` counts the rows recorded so far. Only history rows below `k` are
history: rows at `k` and above may hold anything, and the traceback never reads
them. A lane is an `index [count]`, and a history row is addressed by the data
row's `slot`, an `index [capacity]` whose value is the row's position
(`Access.slot_law`). The runtime list never outgrows the capacity
(`Access.capacity_law`).

**The labels.** A history row stores the source label each lane wrote,
evaluated before that row's update. A label is never decoded from a choice
after the fact: the choice-to-label map reads the pre-update statistic, which
the history does not keep.

**The traceback.** `traceback` reconstructs lane `ℓ`'s path after `k` rows in
two passes. `lineage` walks the rows newest first (the list fold's own order)
and records, for each recorded row `t < k`, the index `iₜ` of `ℓ`'s ancestor
at that row: `i_{k-1} = ℓ` and `i_{t-1} = anc[t][iₜ]`. `replay` then folds the
rows oldest first from the initial path, writing `labels[t][iₜ]` at row `t`.
The writes run in chronological order, so the source's `write` needs no
commutation law.

**The law.** `carried` is the path the gather-every-step population holds:
`carried 0 i = x₀` and `carried (t+1) i = write(labels[t][i], rₜ,
carried t (anc[t][i]))`. H2 (`traceback_law`) says the traceback program's
kernel is the point mass at `carried k ℓ` for every cursor `k` within the rows,
every pair of history arrays and every lane. `carried_record` says that
recording row `k` and advancing the cursor is one population step of the
carried paths.
-/

namespace RePPL.Inference.SMC.Statistic.History

open Probability Probability.Measure
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Measurable.Substitution Ch.Meaning.Safe.FirstOrder Ch.Meaning Ch.Surface.Derived.Fold

variable {context : Ctx} {row path label : Ty} (count capacity : Nat)

/-! ### The Church representation -/

/-- The ancestor rows: one lane-to-parent table per recorded row. -/
abbrev Ancestors : Ty := .tensor [capacity] (.tensor [count] (.index [count]))

/-- The label rows: one lane-to-label table per recorded row. -/
abbrev Labels (label : Ty) : Ty := .tensor [capacity] (.tensor [count] label)

/-- Every recorded row's ancestor index on one lineage. -/
abbrev Lineage : Ty := .tensor [capacity] (.index [count])

/-- The traceback's context: the lane, the cursor, the ancestor rows and the
label rows, above the environment. -/
abbrev Site (context : Ctx) (label : Ty) : Ctx :=
  .index [count] :: .nat :: Ancestors count capacity :: Labels count capacity label :: context

/-- How the history reads a row: its position as a number and as a history
row's index. -/
structure Access (context : Ctx) (row : Ty) where
  /-- The row's position. -/
  cursor : Val (row :: context) .nat
  /-- The row's history row. -/
  slot : Val (row :: context) (.index [capacity])

variable {count capacity}

namespace Access

variable (access : Access capacity context row)

/-- The lineage fold's state beneath a row: the current ancestor index and the
lineage recorded so far. -/
abbrev LineageState : Ty := .product (.index [count]) (Lineage count capacity)

/-- A row's context beneath the lineage state, the row and the site. -/
def beneathLineage :
    Renaming (row :: context)
      (LineageState (count := count) (capacity := capacity) ::
        row ::
        Site count capacity context label)
  | _, .head => .tail .head
  | _, .tail boundVar => .tail (.tail (.tail (.tail (.tail (.tail boundVar)))))

/-- The environment beneath the site. -/
def beneathSite : Renaming context (Site count capacity context label)
  | _, boundVar => .tail (.tail (.tail (.tail boundVar)))

/-- One lineage step at a row, newest row first: at a recorded row, record the
current index at the row's slot and move to its ancestor; at any other row,
keep the state. -/
def lineageStep :
    Val
      (LineageState (count := count) (capacity := capacity) ::
        row ::
        Site count capacity context label)
      (LineageState (count := count) (capacity := capacity)) :=
  let slot := access.slot.rename beneathLineage
  let raisedSlot := slot.rename (Renaming.weaken (.index [capacity]))
  let rowCursor := access.cursor.rename beneathLineage
  ch% labels, ancestors, cursor, lane, item, state ⊢
    if rowCursor < cursor then
      (ancestors[slot][state.1], tabulate fun rowSlot =>
        if rowSlot == raisedSlot then state.1 else state.2[rowSlot])
    else state

/-- Every recorded row's ancestor index on the lane's lineage. Entries at rows
not recorded hold the lane itself and are never read. -/
def lineage (rows : Val context (.list row)) :
    Val (Site count capacity context label) (Lineage count capacity) :=
  let sourceRows := rows.rename beneathSite
  ch% labels, ancestors, cursor, lane ⊢
    (foldr (fun (_item : row) => fun (_state : LineageState (count := count) (capacity := capacity)) =>
      access.lineageStep) (lane, tabulate fun (_slot : .index [capacity]) => lane) sourceRows).2

/-- The replay's context: the row and the path, above the lineage and the
site. -/
abbrev ReplaySite (context : Ctx) (row path label : Ty) : Ctx :=
  row :: path :: Lineage count capacity :: Site count capacity context label

/-- A row's context beneath the path, the lineage and the site. -/
def beneathReplay :
    Renaming (row :: context)
      (ReplaySite (count := count) (capacity := capacity) context row path label)
  | _, .head => .head
  | _, .tail boundVar => .tail (.tail (.tail (.tail (.tail (.tail (.tail boundVar))))))

/-- The source write's context in the replay: the recorded label of the
lineage's lane at the row's slot, the row and the path. -/
def replaySite :
    Assignment (ReplaySite (count := count) (capacity := capacity) context row path label)
      (label :: row :: path :: context) :=
  .cons (let slot := access.slot.rename beneathReplay
         ch% labels, ancestors, cursor, lane, lineage, path, item ⊢ labels[slot][lineage[slot]])
    (.cons (.var .head)
      (.cons (.var (.tail .head))
        (.base (Substitution.ofRenaming (Renaming.shift [_, _, _, _, _, _, _])))))

/-- One replay step's value, oldest row first: at a recorded row, write the recorded
label; at any other row, keep the path. -/
def replayValue (write : Val (label :: row :: path :: context) path) :
    Val (ReplaySite (count := count) (capacity := capacity) context row path label) path :=
  let rowCursor := access.cursor.rename beneathReplay
  let written := write.call access.replaySite
  ch% labels, ancestors, cursor, lane, lineage, path, item ⊢
    if rowCursor < cursor then written else path

/-- The environment beneath the lineage and the site. -/
def beneathLineageSite :
    Renaming context (Lineage count capacity :: Site count capacity context label)
  | _, boundVar => .tail (beneathSite boundVar)

/-- The traceback: the lane's lineage, then the rows replayed oldest first from
the initial path. -/
def traceback (source : Contract.Source context row path label) (rows : Val context (.list row)) :
    Code (Site count capacity context label) .prob path :=
  let initial := source.initial.rename beneathLineageSite
  let replay := access.replayValue source.write
  let sourceRows := rows.rename beneathLineageSite
  let replayed := Code.foldM (ch% pure initial) (ch% pure replay) sourceRows
  ch% do
    let lineage := access.lineage rows
    replayed

/-- A row's context beneath the step's tables and the history. -/
def beneathRecord :
    Renaming (row :: context)
      (.tensor [count] (.index [count]) ::
        .tensor [count] label ::
        row ::
        Ancestors count capacity ::
        Labels count capacity label ::
        context)
  | _, .head => .tail (.tail .head)
  | _, .tail boundVar => .tail (.tail (.tail (.tail (.tail boundVar))))

/-- Recording a row: the step's ancestor table and label table written at the
row's history row. The context is the step's ancestors, its labels, the row,
the history, and the environment. -/
def record :
    Val
      (.tensor [count] (.index [count]) ::
        .tensor [count] label ::
        row ::
        Ancestors count capacity ::
        Labels count capacity label ::
        context)
      (.product (Ancestors count capacity) (Labels count capacity label)) :=
  let slot := access.slot.rename beneathRecord
  let raisedSlot := slot.rename (Renaming.weaken (.index [capacity]))
  ch% labels, ancestors, item, nextLabels, nextAncestors ⊢
    (tabulate fun rowSlot => if rowSlot == raisedSlot then nextAncestors else ancestors[rowSlot],
      tabulate fun rowSlot => if rowSlot == raisedSlot then nextLabels else labels[rowSlot])

/-- A row's context beneath a history row, the row's mean, and the means. -/
def beneathMean :
    Renaming (row :: context)
      (.index [capacity] :: (.real .nonneg) :: row :: Evidence.Means capacity :: context)
  | _, .head => .tail (.tail .head)
  | _, .tail boundVar => .tail (.tail (.tail (.tail boundVar)))

/-- Recording a row's own mean at its history row. The context is the mean,
the row, the means so far, and the environment. -/
def recordMean :
    Val ((.real .nonneg) :: row :: Evidence.Means capacity :: context) (Evidence.Means capacity) :=
  let slot := access.slot.rename beneathMean
  ch% means, item, mean ⊢ tabulate fun rowSlot =>
    if rowSlot == slot then mean else means[rowSlot]

end Access

/-! ### The semantic genealogy -/

/-- The history row at position `t`, inside the capacity. -/
def slotAt (t : Nat) (bound : t < capacity) : Shape.Index [capacity] := (⟨t, bound⟩, ())

/-- The path the gather-every-step population holds on lane `i` after `t`
rows: the initial path, then at each row the lane's label written into its
ancestor's path. Positions outside the rows or the capacity are never reached
under the access laws. -/
def carried (write : label.denote base → row.denote base → path.denote base → path.denote base)
    (initial : path.denote base) (rows : List (row.denote base))
    (ancestors : (Ancestors count capacity).denote base)
    (labels : (Labels count capacity label).denote base) :
    Nat → Shape.Index [count] → path.denote base
  | 0, _ => initial
  | t + 1, i =>
      if bound : t < capacity then
        match rows[t]? with
        | some r =>
            write (labels (slotAt t bound) i) r
              (carried write initial rows ancestors labels t (ancestors (slotAt t bound) i))
        | none => initial
      else initial

/-- The laws of the history's access to rows over one runtime list. -/
structure Laws (access : Access capacity context row) (source : Contract.Source context row path label)
    (rows : Val context (.list row)) (rowsP : Pure rows) where
  cursorP : Pure access.cursor
  slotP : Pure access.slot
  initialP : Pure source.initial
  writeP : Pure source.write
  /-- The row at position `k` reads `k`, so rows don't repeat (`rows_nodup`). -/
  cursor_law : ∀ ρ visited r rest, Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) = visited ++ r :: rest →
    access.cursor.eval base cursorP (r, ρ) = visited.length
  /-- The row at position `k` addresses history row `k`. -/
  slot_law : ∀ ρ visited r rest, Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) = visited ++ r :: rest →
    ((access.slot.eval base slotP (r, ρ)).1 : Nat) = visited.length
  /-- The runtime list fits the history. -/
  capacity_law : ∀ ρ, (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length ≤ capacity

namespace Laws

variable {access : Access capacity context row} {source : Contract.Source context row path label}
  {rows : Val context (.list row)} {rowsP : Pure rows} (laws : Laws access source rows rowsP)

/-- The source's write at an environment. -/
noncomputable def writeAt (ρ : Env base context) :
    label.denote base → row.denote base → path.denote base → path.denote base :=
  fun l r x => source.write.eval base laws.writeP (l, r, x, ρ)

/-- The history read into per-lane paths: lane `i`'s carried path after the
cursor's rows. -/
noncomputable def read (ρ : Env base context) :
    Nat × (Ancestors count capacity).denote base × (Labels count capacity label).denote base →
      Shape.Index [count] →
      path.denote base :=
  fun recorded lane =>
    carried (laws.writeAt ρ) (source.initial.eval base laws.initialP ρ)
      (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)) recorded.2.1
      recorded.2.2 recorded.1 lane

variable {environment : FirstOrderContext context} {rowType : FirstOrder row}
  {pathType : FirstOrder path} {labelType : FirstOrder label}

/-! ### The renamings at their environments -/

/-! ### Purity -/

include laws labelType in
/-- Recording a row is pure. -/
theorem record_pure : Pure (access.record (count := count) (label := label)) := by
  have slotP := laws.slotP
  have labelTotal := labelType.total
  unfold Core.Pure at slotP ⊢
  simp only [Access.record, Phrase.admitted, Phrase.admitted_rename, slotP, labelTotal, Ty.total,
    Bool.and_self]

include laws rowType in
/-- One lineage step is pure. -/
theorem lineage_pure :
    Pure (access.lineage (count := count) (capacity := capacity) (label := label) rows) := by
  have cursorP := laws.cursorP
  have slotP := laws.slotP
  have rowsPure := rowsP
  have rowTotal := rowType.total
  unfold Core.Pure at cursorP slotP rowsPure ⊢
  simp only [Access.lineage, Access.lineageStep, Phrase.admitted, Phrase.listFold_admitted,
    Phrase.admitted_rename, cursorP, slotP, rowsPure, rowTotal, Ty.total, Bool.and_self]

include laws rowType pathType labelType environment in
/-- Every image of the replay's site is pure. -/
theorem replaySite_pure :
    ∀ {ty : Ty} (boundVar : Var (label :: row :: path :: context) ty),
      Pure ((access.replaySite (count := count) (capacity := capacity)).get boundVar) :=
  Assignment.pure_cons (by
      have slotP := laws.slotP
      have labelTotal := labelType.total
      unfold Core.Pure at slotP ⊢
      simp only [Phrase.admitted, Phrase.admitted_rename, slotP, labelTotal, Ty.total,
        Bool.and_self])
    (Assignment.pure_cons
      (by exact rowType.total)
      (Assignment.pure_cons
        (by exact pathType.total) fun boundVar => by exact (environment.lookup boundVar).total))

include laws rowType pathType labelType environment in
/-- One replay step's value is pure. -/
theorem replayValue_pure :
    Pure (access.replayValue (count := count) (capacity := capacity) source.write) := by
  have cursorP := laws.cursorP
  have substP : Pure
      (source.write.call (access.replaySite (count := count) (capacity := capacity))) :=
    call_pure laws.writeP _
      (laws.replaySite_pure (environment := environment) (rowType := rowType) (pathType := pathType)
        (labelType := labelType))
  have pathTotal := pathType.total
  unfold Core.Pure at cursorP substP ⊢
  simp only [Access.replayValue, Phrase.admitted, Phrase.admitted_rename, cursorP, substP,
    pathTotal, Ty.total, Bool.and_self]

/-! ### One step, at its environment -/

/-- The row's position. -/
noncomputable def cursorOf (ρ : Env base context) (r : row.denote base) : Nat :=
  access.cursor.eval base laws.cursorP (r, ρ)

/-- The row's history row. -/
noncomputable def slotOf (ρ : Env base context) (r : row.denote base) : Shape.Index [capacity] :=
  access.slot.eval base laws.slotP (r, ρ)

theorem index_ext {n : Nat} {left right : Shape.Index [n]} (same : left.1.1 = right.1.1) :
    left = right :=
  Prod.ext (Fin.ext same) rfl

include laws in
/-- The history's rows are duplicate-free: its cursor reads a position from a
row's value. Observations that repeat are written as positions. -/
theorem rows_nodup (ρ : Env base context) :
    (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).Nodup :=
  Contract.cursor_nodup (fun r => access.cursor.eval base laws.cursorP (r, ρ)) (laws.cursor_law ρ)

/-- A row at position `t` addresses history row `t`, which fits the capacity. -/
theorem slotOf_position (ρ : Env base context) (visited : List (row.denote base))
    (r : row.denote base) (rest : List (row.denote base))
    (position : Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
      visited ++ r :: rest) :
    ∃ bound : visited.length < capacity, laws.slotOf ρ r = slotAt visited.length bound := by
  have capacity_law := laws.capacity_law ρ
  rw [position, List.length_append, List.length_cons] at capacity_law
  exact ⟨by omega, index_ext (laws.slot_law ρ visited r rest position)⟩

/-- The lineage step at a row. -/
noncomputable def lineageFn (ρ : Env base context) (k : Nat)
    (ancestors : (Ancestors count capacity).denote base) (r : row.denote base)
    (state : (Access.LineageState (count := count) (capacity := capacity)).denote base) :
    (Access.LineageState (count := count) (capacity := capacity)).denote base :=
  match Nat.blt (laws.cursorOf ρ r) k with
  | true =>
      (ancestors (laws.slotOf ρ r) state.1,
        fun index =>
          cond (Shape.indexEqual [capacity] index (laws.slotOf ρ r)) state.1 (state.2 index))
  | false => state

/-- One lineage step's value is the semantic step. -/
theorem lineageStep_eval
    (pure : Pure (access.lineageStep (count := count) (capacity := capacity) (label := label)))
    (state : (Access.LineageState (count := count) (capacity := capacity)).denote base)
    (r : row.denote base) (lane : Shape.Index [count]) (k : Nat)
    (ancestors : (Ancestors count capacity).denote base)
    (labels : (Labels count capacity label).denote base) (ρ : Env base context) :
    access.lineageStep.eval base pure (state, r, lane, k, ancestors, labels, ρ) =
      laws.lineageFn ρ k ancestors r state := by
  simp only [Access.lineageStep, phrase_eval, Phrase.eval_rename, JDen.comap, Access.beneathLineage,
    Renaming.eval, Renaming.weaken, Env.tabulate, Env.tabulate_get, Var.get, BinaryOp.eval]
  unfold lineageFn cursorOf slotOf
  cases Nat.blt (access.cursor.eval base laws.cursorP (r, ρ)) k with
  | false => rfl
  | true =>
      refine Prod.ext rfl (funext fun index => ?_)
      dsimp only
      cases Shape.indexEqual [capacity] index (access.slot.eval base laws.slotP (r, ρ)) <;> rfl

/-! ### The lineage -/

/-- Lane `i`'s ancestor index at row `t`, on the lineage that holds `i` at row
`k - 1`. -/
def line (ancestors : (Ancestors count capacity).denote base) :
    Nat → Shape.Index [count] → Nat → Shape.Index [count]
  | 0, i, _ => i
  | k + 1, i, t =>
      if t = k then i
      else if bound : k < capacity then line ancestors k (ancestors (slotAt k bound) i) t
      else i

theorem line_self (ancestors : (Ancestors count capacity).denote base) (k : Nat)
    (i : Shape.Index [count]) : line ancestors (k + 1) i k = i := by
  rw [line]
  exact ite_eq_left rfl

theorem line_below (ancestors : (Ancestors count capacity).denote base) {k t : Nat}
    (i : Shape.Index [count]) (bound : k < capacity) (below : t < k) :
    line ancestors (k + 1) i t = line ancestors k (ancestors (slotAt k bound) i) t := by
  rw [line, ite_eq_right (Nat.ne_of_lt below), dite_eq_left bound]

/-- The element a split names sits at the split's position. -/
theorem element_at {α : Type} {values visited rest : List α} {element : α}
    (position : values = visited ++ element :: rest) : values[visited.length]? = some element := by
  rw [position]
  simp

/-- The lineage fold over rows that are all recorded: the state's table holds
the lineage on those rows and its starting table elsewhere. -/
theorem foldr_recorded (ρ : Env base context) (k : Nat)
    (ancestors : (Ancestors count capacity).denote base) (earlier : List (row.denote base)) :
    ∀ (rest : List (row.denote base)),
      Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) = earlier ++ rest →
        earlier.length ≤ k →
        ∀ (i : Shape.Index [count]) (table : (Lineage count capacity).denote base)
          (index : Shape.Index [capacity]),
          (earlier.foldr (laws.lineageFn ρ k ancestors) (i, table)).2 index =
            if index.1.1 < earlier.length then line ancestors earlier.length i index.1.1
            else table index := by
  induction earlier using Probability.Analysis.Gaussian.concat_induction with
  | nil =>
      intro _ _ _ i table index
      exact (ite_eq_right (Nat.not_lt_zero _)).symm
  | concat xs r induction =>
      intro rest split within i table index
      have position : Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
          xs ++ r :: rest := split.trans (List.append_assoc xs [r] rest)
      have length : (xs ++ [r]).length = xs.length + 1 := by simp
      rw [length] at within ⊢
      obtain ⟨bound, slot⟩ := laws.slotOf_position ρ xs r rest position
      have cursor : Nat.blt (laws.cursorOf ρ r) k = true := by
        have atPosition : laws.cursorOf ρ r = xs.length := laws.cursor_law ρ xs r rest position
        rw [atPosition, Nat.blt_eq]
        omega
      rw [List.foldr_append]
      show (xs.foldr _ (laws.lineageFn ρ k ancestors r (i, table))).2 index = _
      rw [lineageFn, cursor]
      show (xs.foldr _
            (ancestors (laws.slotOf ρ r) i,
              fun index =>
                cond (Shape.indexEqual [capacity] index (laws.slotOf ρ r)) i (table index))).2
          index = _
      rw [induction (r :: rest) position (by omega), slot]
      rcases Nat.lt_trichotomy index.1.1 xs.length with below | same | above
      · rw [ite_eq_left below, ite_eq_left (by omega), line_below ancestors i bound below]
      · have equal : Shape.indexEqual [capacity] index (slotAt xs.length bound) = true :=
          Shape.indexEqual_iff.mpr (index_ext same)
        rw [ite_eq_right (by omega), ite_eq_left (by omega), same, line_self]
        show cond (Shape.indexEqual [capacity] index (slotAt xs.length bound)) i (table index) = i
        rw [equal]
        rfl
      · have differ : Shape.indexEqual [capacity] index (slotAt xs.length bound) = false := by
          cases equal : Shape.indexEqual [capacity] index (slotAt xs.length bound) with
          | false => rfl
          | true =>
              have same := congrArg (fun value : Shape.Index [capacity] => value.1.1)
                (Shape.indexEqual_iff.mp equal)
              have same : index.1.1 = xs.length := same
              omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        show cond (Shape.indexEqual [capacity] index (slotAt xs.length bound)) i (table index) =
          table index
        rw [differ]
        rfl

/-- The lineage fold skips every row at or past the cursor. -/
theorem foldr_skipped (ρ : Env base context) (k : Nat)
    (ancestors : (Ancestors count capacity).denote base)
    (state : (Access.LineageState (count := count) (capacity := capacity)).denote base)
    (rest : List (row.denote base)) :
    ∀ (earlier : List (row.denote base)),
      Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) = earlier ++ rest →
        k ≤ earlier.length →
        rest.foldr (laws.lineageFn ρ k ancestors) state = state := by
  induction rest with
  | nil => intros; rfl
  | cons r rest induction =>
      intro earlier split past
      have position : Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
          (earlier ++ [r]) ++ rest := split.trans (List.append_assoc earlier [r] rest).symm
      have below := induction (earlier ++ [r]) position (by simp; omega)
      rw [List.foldr_cons, below, lineageFn]
      have cursor : Nat.blt (laws.cursorOf ρ r) k = false := by
        have atPosition : laws.cursorOf ρ r = earlier.length :=
          laws.cursor_law ρ earlier r rest split
        rw [atPosition]
        cases equal : Nat.blt earlier.length k with
        | false => rfl
        | true =>
            have := (Nat.blt_eq ▸ equal : earlier.length < k)
            omega
      rw [cursor]

include laws in
/-- The lineage's table, at every row: the lineage below the cursor, the lane
at or past it. -/
theorem lineage_table (ρ : Env base context) (lane : Shape.Index [count]) (k : Nat)
    (within : k ≤ (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length)
    (ancestors : (Ancestors count capacity).denote base)
    (labels : (Labels count capacity label).denote base) (index : Shape.Index [capacity])
    (pure : Pure (access.lineage (count := count) (capacity := capacity) (label := label) rows)) :
    (access.lineage rows).eval base pure (lane, k, ancestors, labels, ρ) index =
      if index.1.1 < k then line ancestors k lane index.1.1 else lane := by
  have fold : (access.lineage (label := label) rows).eval base pure
        (lane, k, ancestors, labels, ρ) =
      ((Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).foldr
        (laws.lineageFn ρ k ancestors) (lane, fun _ => lane)).2 := by
    simp only [Access.lineage, phrase_eval]
    rw [Surface.Derived.ListLaw.eval_listFold]
    simp only [phrase_eval, Phrase.eval_rename, JDen.comap, Access.beneathSite, Renaming.eval,
      Env.tabulate_get, Var.get, laws.lineageStep_eval, Ty.share]
  rw [fold]
  have split :=
    List.take_append_drop k (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ))
  have length : ((Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).take
        k).length = k := by
    rw [List.length_take]
    exact Nat.min_eq_left within
  conv => lhs; rw [← split, List.foldr_append]
  rw [laws.foldr_skipped ρ k ancestors _ _ _ split.symm (Nat.le_of_eq length.symm),
    laws.foldr_recorded ρ k ancestors _ _ split.symm (Nat.le_of_eq length), length]

/-! ### The replay -/

/-- The replay's step at a row. -/
noncomputable def replayFn (ρ : Env base context) (k : Nat)
    (labels : (Labels count capacity label).denote base)
    (table : (Lineage count capacity).denote base) (x : path.denote base) (r : row.denote base) :
    path.denote base :=
  match Nat.blt (laws.cursorOf ρ r) k with
  | true => laws.writeAt ρ (labels (laws.slotOf ρ r) (table (laws.slotOf ρ r))) r x
  | false => x

/-- One replay step's value is the semantic step. -/
theorem replayValue_eval
    (sitePure : ∀ {ty : Ty} (boundVar : Var (label :: row :: path :: context) ty),
      Pure ((access.replaySite (count := count) (capacity := capacity)).get boundVar))
    (pure : Pure (access.replayValue (count := count) (capacity := capacity) source.write))
    (r : row.denote base) (x : path.denote base) (table : (Lineage count capacity).denote base)
    (lane : Shape.Index [count]) (k : Nat) (ancestors : (Ancestors count capacity).denote base)
    (labels : (Labels count capacity label).denote base) (ρ : Env base context) :
    (access.replayValue source.write).eval base pure (r, x, table, lane, k, ancestors, labels, ρ) =
      laws.replayFn ρ k labels table x r := by
  simp only [Access.replayValue, phrase_eval, Phrase.eval_rename, JDen.comap, Access.beneathReplay,
    Renaming.eval, Env.tabulate, Env.tabulate_get, Var.get, BinaryOp.eval]
  unfold replayFn cursorOf
  cases Nat.blt (access.cursor.eval base laws.cursorP (r, ρ)) k with
  | false => rfl
  | true =>
      refine (eval_call_pure laws.writeP _ sitePure _ _).trans ?_
      rw [assignment_eval_eq_evalV]
      simp only [Access.replaySite, evalV_cons, evalV_base, evalV_ofRenaming, Renaming.eval,
        Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get, Env.tabulate_get,
        Phrase.evalV_rename, JDen.comap, Access.beneathReplay, Env.tabulate,
        ← congrFun (Phrase.eval_eq_evalV base _ laws.slotP)]
      rfl

theorem carried_step
    (write : label.denote base → row.denote base → path.denote base → path.denote base)
    (initial : path.denote base) (values : List (row.denote base))
    (ancestors : (Ancestors count capacity).denote base)
    (labels : (Labels count capacity label).denote base) (t : Nat) (i : Shape.Index [count])
    (bound : t < capacity) (r : row.denote base) (position : values[t]? = some r) :
    carried write initial values ancestors labels (t + 1) i =
      write (labels (slotAt t bound) i) r
        (carried write initial values ancestors labels t (ancestors (slotAt t bound) i)) := by
  rw [carried, dite_eq_left bound]
  simp only [position]

/-- The replay of rows that are all recorded, on a table that holds the lineage
there, is the carried path. -/
theorem foldl_recorded (ρ : Env base context) (k : Nat)
    (ancestors : (Ancestors count capacity).denote base)
    (labels : (Labels count capacity label).denote base)
    (table : (Lineage count capacity).denote base) (initial : path.denote base)
    (earlier : List (row.denote base)) :
    ∀ (rest : List (row.denote base)),
      Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) = earlier ++ rest →
        earlier.length ≤ k →
        ∀ i : Shape.Index [count],
          (∀ index : Shape.Index [capacity],
              index.1.1 < earlier.length →
                table index = line ancestors earlier.length i index.1.1) →
            earlier.foldl (laws.replayFn ρ k labels table) initial =
              carried (laws.writeAt ρ) initial
                (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)) ancestors
                labels earlier.length i := by
  induction earlier using Probability.Analysis.Gaussian.concat_induction with
  | nil => intros; rfl
  | concat xs r induction =>
      intro rest split within i holds
      have position : Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
          xs ++ r :: rest := split.trans (List.append_assoc xs [r] rest)
      have length : (xs ++ [r]).length = xs.length + 1 := by simp
      rw [length] at within holds ⊢
      obtain ⟨bound, slot⟩ := laws.slotOf_position ρ xs r rest position
      have cursor : Nat.blt (laws.cursorOf ρ r) k = true := by
        have atPosition : laws.cursorOf ρ r = xs.length := laws.cursor_law ρ xs r rest position
        rw [atPosition, Nat.blt_eq]
        omega
      rw [List.foldl_append, carried_step _ _ _ _ _ _ _ bound r (element_at position)]
      show laws.replayFn ρ k labels table (xs.foldl _ initial) r = _
      rw [replayFn, cursor]
      show laws.writeAt ρ (labels (laws.slotOf ρ r) (table (laws.slotOf ρ r))) r
          (xs.foldl _ initial) = _
      have here : table (laws.slotOf ρ r) = i := by
        rw [slot, holds _ (Nat.lt_succ_self _)]
        exact line_self ancestors _ i
      rw [here, slot,
        induction (r :: rest) position
          (by omega) (ancestors (slotAt xs.length bound) i)
          fun index below => by rw [holds index (by omega), line_below ancestors i bound below]]

/-- The replay skips every row at or past the cursor. -/
theorem foldl_skipped (ρ : Env base context) (k : Nat)
    (labels : (Labels count capacity label).denote base)
    (table : (Lineage count capacity).denote base) (x : path.denote base)
    (rest : List (row.denote base)) :
    ∀ (earlier : List (row.denote base)),
      Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) = earlier ++ rest →
        k ≤ earlier.length →
        rest.foldl (laws.replayFn ρ k labels table) x = x := by
  induction rest with
  | nil => intros; rfl
  | cons r rest induction =>
      intro earlier split past
      have position : Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
          (earlier ++ [r]) ++ rest := split.trans (List.append_assoc earlier [r] rest).symm
      have cursor : Nat.blt (laws.cursorOf ρ r) k = false := by
        have atPosition : laws.cursorOf ρ r = earlier.length :=
          laws.cursor_law ρ earlier r rest split
        rw [atPosition]
        cases equal : Nat.blt earlier.length k with
        | false => rfl
        | true =>
            have := (Nat.blt_eq ▸ equal : earlier.length < k)
            omega
      rw [List.foldl_cons]
      have stay : laws.replayFn ρ k labels table x r = x := by rw [replayFn, cursor]
      rw [stay]
      exact induction (earlier ++ [r]) position (by simp; omega)

/-- A fold of steps that are point masses is the point mass at the plain fold. -/
theorem foldList_dirac {α β : Type} {space : Space α} (step : β → Kernel space space)
    (next : α → β → α) (holds : ∀ y x, step y x = Measure.dirac space (next x y)) :
    ∀ (ys : List β) (x : α), Kernel.foldList step ys x = Measure.dirac space (ys.foldl next x)
  | [], x => by
      rw [Kernel.foldList_nil]
      exact Kernel.deterministic_apply _ _ x
  | y :: ys, x => by
      rw [Kernel.foldList_cons, Kernel.comp_apply, holds, Measure.dirac_bind,
        foldList_dirac step next holds ys]
      rfl

/-! ### The law -/

/-- The traceback's context is first-order. -/
abbrev siteFirstOrder (environment : FirstOrderContext context) (labelType : FirstOrder label) :
    FirstOrderContext (Site count capacity context label) :=
  FirstOrderContext.cons (.index [count])
    (FirstOrderContext.cons .nat
      (FirstOrderContext.cons (.tensor [capacity] (.tensor [count] (.index [count])))
        (FirstOrderContext.cons (.tensor [capacity] (.tensor [count] labelType)) environment)))

include rowType in
/-- H2: the traceback's kernel is the point mass at the carried path, for every
cursor within the rows, every pair of history arrays, and every lane. Rows at
the cursor and above are never read, and the initial ancestor entries of row
`0` index the initial population, whose every lane holds the initial path. -/
@[trust_claim] theorem traceback_law
    (tracebackI : FirstOrderInterpretation
      (siteFirstOrder (count := count) (capacity := capacity) environment labelType) pathType
      (access.traceback source rows))
    (ρ : Env base context) (k : Nat)
    (within : k ≤ (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length)
    (ancestors : (Ancestors count capacity).denote base)
    (labels : (Labels count capacity label).denote base) (lane : Shape.Index [count]) :
    tracebackI.kernel (lane, k, ancestors, labels, ρ) =
      Measure.dirac _
        (carried (laws.writeAt ρ) (source.initial.eval base laws.initialP ρ)
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)) ancestors labels k
          lane) := by
  have lineageP : Pure
      (access.lineage (count := count) (capacity := capacity) (label := label) rows) :=
    laws.lineage_pure (rowType := rowType)
  have sitePure : ∀ {ty : Ty} (boundVar : Var (label :: row :: path :: context) ty),
      Pure ((access.replaySite (count := count) (capacity := capacity)).get boundVar) :=
    laws.replaySite_pure (environment := environment) (rowType := rowType) (pathType := pathType)
      (labelType := labelType)
  have valueP : Pure (access.replayValue (count := count) (capacity := capacity) source.write) :=
    laws.replayValue_pure (environment := environment) (rowType := rowType) (pathType := pathType)
      (labelType := labelType)
  have rowsRenamed : Pure (rows.rename
    (Access.beneathLineageSite (label := label) (count := count) (capacity := capacity))) :=
    (Phrase.admitted_rename _ _).trans rowsP
  have initialRenamed : Pure (source.initial.rename
    (Access.beneathLineageSite (label := label) (count := count) (capacity := capacity))) :=
    (Phrase.admitted_rename _ _).trans laws.initialP
  let lineageType : FirstOrder (Lineage count capacity) := .tensor [capacity] (.index [count])
  let lineageContext := FirstOrderContext.cons lineageType
    (siteFirstOrder (count := count) (capacity := capacity) environment labelType)
  have startI : FirstOrderInterpretation lineageContext pathType
      (.ret (source.initial.rename Access.beneathLineageSite)) :=
    FirstOrderInterpretation.ret initialRenamed
  have stepI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType lineageContext)) pathType
      (.ret (access.replayValue source.write)) := FirstOrderInterpretation.ret valueP
  have rowsSafe : Safe
      (rows.rename
        (Access.beneathLineageSite (label := label) (count := count) (capacity := capacity)))
      Measure.Set.univ := Safe.of_pure rowsRenamed _
  have foldI : FirstOrderInterpretation lineageContext pathType
      (Code.foldM (.ret (source.initial.rename Access.beneathLineageSite))
        (.ret (access.replayValue source.write)) (rows.rename Access.beneathLineageSite)) :=
    ⟨Fold.Rule.Fold.foldM_safe startI.safe stepI.safe rowsSafe⟩
  let site : Env base (Site count capacity context label) := (lane, k, ancestors, labels, ρ)
  refine (FirstOrderInterpretation.kernel_bind_apply lineageType tracebackI foldI site).trans ?_
  have source' : (tracebackI.source (a := lineageType)).kernel site =
      Measure.dirac _ ((access.lineage (label := label) rows).eval base lineageP site) :=
    FirstOrderInterpretation.kernel_ret_eval lineageP _ site
  rw [source', Measure.dirac_bind, Kernel.precomp_apply]
  let table := (access.lineage (label := label) rows).eval base lineageP site
  refine (FirstOrderInterpretation.kernel_foldM foldI startI stepI rowsRenamed rowsSafe
      (table, site)).trans
    ?_
  have startLaw : startI.kernel (table, site) =
      Measure.dirac _ (source.initial.eval base laws.initialP ρ) := by
    refine (FirstOrderInterpretation.kernel_ret_eval initialRenamed _ _).trans ?_
    rw [Phrase.eval_rename]
    simp only [JDen.comap, site, Access.beneathLineageSite, Access.beneathSite, Renaming.eval,
      Var.get, Env.tabulate_get]
  have valuesLaw : (rows.rename Access.beneathLineageSite).eval base rowsRenamed (table, site) =
      rows.eval base rowsP ρ := by
    rw [Phrase.eval_rename]
    simp only [JDen.comap, site, Access.beneathLineageSite, Access.beneathSite, Renaming.eval,
      Var.get, Env.tabulate_get]
  rw [startLaw, Measure.dirac_bind, valuesLaw, foldList_dirac (stepI.stepKernelAt (table, site))
      (laws.replayFn ρ k labels table) (fun r x => by
        rw [FirstOrderInterpretation.stepKernelAt, Kernel.precomp_apply]
        refine (FirstOrderInterpretation.kernel_ret_eval valueP _ _).trans ?_
        exact congrArg _
          (laws.replayValue_eval sitePure valueP r x table lane k ancestors labels ρ))]
  refine congrArg _ ?_
  have split :=
    List.take_append_drop k (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ))
  have length : ((Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).take
        k).length = k := by
    rw [List.length_take]
    exact Nat.min_eq_left within
  conv => lhs; rw [← split, List.foldl_append]
  rw [laws.foldl_skipped ρ k labels table _ _ _ split.symm (Nat.le_of_eq length.symm)]
  have replay :=
    laws.foldl_recorded ρ k ancestors labels table (source.initial.eval base laws.initialP ρ) _ _
      split.symm (Nat.le_of_eq length) lane fun index below => by
        rw [length] at below ⊢
        have read := laws.lineage_table ρ lane k within ancestors labels index lineageP
        rw [ite_eq_left below] at read
        exact read
  rw [length] at replay
  exact replay

/-! ### Recording -/

/-- The carried paths read no history row at or past their own step. -/
theorem carried_congr
    (write : label.denote base → row.denote base → path.denote base → path.denote base)
    (initial : path.denote base) (values : List (row.denote base))
    {ancestors ancestors' : (Ancestors count capacity).denote base}
    {labels labels' : (Labels count capacity label).denote base} :
    ∀ t : Nat,
      (∀ s (bound : s < capacity),
          s < t →
            ancestors (slotAt s bound) = ancestors' (slotAt s bound) ∧
              labels (slotAt s bound) = labels' (slotAt s bound)) →
        ∀ i,
          carried write initial values ancestors labels t i =
            carried write initial values ancestors' labels' t i
  | 0, _, _ => rfl
  | t + 1, same, i => by
      rw [carried, carried]
      by_cases bound : t < capacity
      · rw [dite_eq_left bound, dite_eq_left bound]
        obtain ⟨sameAncestors, sameLabels⟩ := same t bound (Nat.lt_succ_self t)
        cases position : values[t]? with
        | none => simp only
        | some r =>
            simp only
            rw [sameAncestors, sameLabels,
              carried_congr write initial values t (fun s below within => same s below (by omega))]
      · rw [dite_eq_right bound, dite_eq_right bound]

/-- Recording a row writes both tables at the row's history row. -/
theorem record_eval {mark : Ty} (pure : Pure (access.record (count := count) (label := mark)))
    (stepAncestors : Shape.Index [count] → Shape.Index [count])
    (stepLabels : Shape.Index [count] → mark.denote base) (r : row.denote base)
    (ancestors : (Ancestors count capacity).denote base)
    (labels : (Labels count capacity mark).denote base) (ρ : Env base context) :
    access.record.eval base pure (stepAncestors, stepLabels, r, ancestors, labels, ρ) =
      (fun index =>
          cond (Shape.indexEqual [capacity] index (laws.slotOf ρ r)) stepAncestors
            (ancestors index),
        fun index =>
          cond (Shape.indexEqual [capacity] index (laws.slotOf ρ r)) stepLabels
            (labels index)) := by
  simp only [Access.record, phrase_eval, Phrase.eval_rename, JDen.comap, Access.beneathRecord,
    Renaming.eval, Renaming.weaken, Env.tabulate, Env.tabulate_get, Var.get]
  unfold slotOf
  refine Prod.ext (funext fun index => ?_) (funext fun index => ?_) <;>
    · dsimp only
      cases Shape.indexEqual [capacity] index (access.slot.eval base laws.slotP (r, ρ)) <;> rfl

/-- Recording row `k` with the step's ancestor and label tables, then
advancing the cursor, is the carried population's step at that row. The carried paths read no history row at `k` or above. -/
@[trust_claim] theorem carried_record (ρ : Env base context) (visited : List (row.denote base))
    (r : row.denote base) (rest : List (row.denote base))
    (position : Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) =
      visited ++ r :: rest)
    (ancestors : (Ancestors count capacity).denote base)
    (labels : (Labels count capacity label).denote base)
    (stepAncestors : Shape.Index [count] → Shape.Index [count])
    (stepLabels : Shape.Index [count] → label.denote base) (lane : Shape.Index [count]) :
    let recorded :=
      (access.record.eval base (laws.record_pure (labelType := labelType))
        (stepAncestors, stepLabels, r, ancestors, labels, ρ))
    carried (laws.writeAt ρ) (source.initial.eval base laws.initialP ρ)
        (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)) recorded.1 recorded.2
        (visited.length + 1) lane =
      laws.writeAt ρ (stepLabels lane) r
        (carried (laws.writeAt ρ) (source.initial.eval base laws.initialP ρ)
          (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)) ancestors labels
          visited.length (stepAncestors lane)) := by
  intro recorded
  obtain ⟨bound, slot⟩ := laws.slotOf_position ρ visited r rest position
  have tables : recorded = _ := laws.record_eval _ stepAncestors stepLabels r ancestors labels ρ
  have here : Shape.indexEqual [capacity] (slotAt visited.length bound)
        (slotAt visited.length bound) = true := Shape.indexEqual_iff.mpr rfl
  have below : ∀ s (sBound : s < capacity),
      s < visited.length →
        Shape.indexEqual [capacity] (slotAt s sBound) (slotAt visited.length bound) = false := by
    intro s sBound less
    cases equal : Shape.indexEqual [capacity] (slotAt s sBound) (slotAt visited.length bound) with
    | false => rfl
    | true =>
        have same :=
          congrArg (fun value : Shape.Index [capacity] => value.1.1) (Shape.indexEqual_iff.mp equal)
        have same : s = visited.length := same
        omega
  rw [tables, slot, carried_step _ _ _ _ _ _ _ bound r (element_at position)]
  show laws.writeAt ρ
      (cond
        (Shape.indexEqual [capacity] (slotAt visited.length bound) (slotAt visited.length bound))
        stepLabels (labels (slotAt visited.length bound)) lane)
      r
      (carried _ _ _ _ _ _
        (cond
          (Shape.indexEqual [capacity] (slotAt visited.length bound) (slotAt visited.length bound))
          stepAncestors (ancestors (slotAt visited.length bound)) lane)) = _
  rw [here]
  refine congrArg _ (carried_congr _ _ _ visited.length (fun s sBound less => ?_) _)
  constructor
  · show cond (Shape.indexEqual [capacity] (slotAt s sBound) (slotAt visited.length bound))
        stepAncestors (ancestors (slotAt s sBound)) = _
    rw [below s sBound less]
    rfl
  · show cond (Shape.indexEqual [capacity] (slotAt s sBound) (slotAt visited.length bound))
        stepLabels (labels (slotAt s sBound)) = _
    rw [below s sBound less]
    rfl

end Laws

end RePPL.Inference.SMC.Statistic.History
