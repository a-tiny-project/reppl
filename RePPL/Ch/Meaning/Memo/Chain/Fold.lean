module
import RePPL.Ch.Surface

public import RePPL.Ch.Meaning.Fold.Score
public import RePPL.Ch.Meaning.FirstOrder.MemoCache

@[expose] public section

set_option autoImplicit false

/-!
# A table drawn before a fold

A table block is drawn once, before a fold over a runtime list. Each step
draws a choice and scores a weight that may read the table, and its update
does not read the table. The fold is the R1 shape: allocation, then reads.

This module holds the programs: `tableSource`, and `tableTarget`, which runs
the trace fold, then draws the block, then scores the product of the recorded
weights against it. `table_fold_separate` proves they have one law, for
any probability block, `memo_fold_separate` is its memo-table instance,
and `fold_separate_block` is lane B's form, in which the weight reads the
table only through a pure read at the choice's key.
-/

namespace RePPL.Ch.Meaning.Memo.Chain.Fold

open Probability Probability.QuasiBorel

namespace Recorder

variable {context : Syntax.Core.Ctx} {element state choice : Syntax.Type.Ty}

/-- The recorder beneath a table drawn before the fold. It never reads the
table. -/
def _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.under
    (r : Fold.Score.Recorder context element state choice) (table : Syntax.Type.Ty) :
    Fold.Score.Recorder (table :: context) element state choice where
  choose := r.choose.rename (Syntax.Binding.Renaming.lift
    (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken table)))
  update := r.update.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.lift
    (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken table))))

end Recorder

section Table

variable {context : Syntax.Core.Ctx} {table element state choice observed : Syntax.Type.Ty}

/-- The step beneath the table: the recorder never reads it, the weight may. -/
def tableStep (r : Fold.Score.Recorder context element state choice)
    (weight : Syntax.Core.Val (choice :: element :: state :: table :: context) (.real .nonneg)) :
    Fold.Score.ScoreThenReturn (table :: context) element state choice where
  toRecorder := r.under table
  weight := weight

/-- The observation reads the state from the traced pair, beneath the score
and the table. -/
def observeImages :
    Syntax.Binding.Substitution (state :: table :: context)
      (.unit :: table :: Fold.Score.Traced element state choice :: context)
  | _, .head =>
      (ch% recorded, table, scored ⊢ recorded.1 : Syntax.Core.Val
        (.unit :: table :: Fold.Score.Traced element state choice :: context) state)
  | _, .tail .head =>
      (ch% recorded, table, scored ⊢ table : Syntax.Core.Val
        (.unit :: table :: Fold.Score.Traced element state choice :: context) table)
  | _, .tail (.tail boundVar) => .var (.tail (.tail (.tail boundVar)))

/-- Draw the table, fold over the list, observe the final state with the
table. -/
def tableSource (block : Syntax.Core.Code context .prob table)
    (start : Syntax.Core.Code context .sfin state)
    (r : Fold.Score.Recorder context element state choice)
    (weight : Syntax.Core.Val (choice :: element :: state :: table :: context) (.real .nonneg))
    (observe : Syntax.Core.Val (state :: table :: context) observed)
    (ys : Syntax.Core.Val context (.list element)) : Syntax.Core.Code context .sfin observed :=
  let folded :=
    Syntax.Core.Code.foldM (start.weaken table) (tableStep r weight).step (ys.weaken table)
  ch% do
    let drawn ← block
    let current ← folded
    lift (pure observe)

/-- After the table, score the record's product weight against it and
observe. -/
def tableScore (r : Fold.Score.Recorder context element state choice)
    (weight : Syntax.Core.Val (choice :: element :: state :: table :: context) (.real .nonneg))
    (observe : Syntax.Core.Val (state :: table :: context) observed) :
    Syntax.Core.Code (table :: Fold.Score.Traced element state choice :: context) .sfin observed :=
  let likelihood := (tableStep r weight).traceWeight.rename Space.Laws.swap
  let observed := observe.subst observeImages
  ch% do
    score likelihood
    lift (pure observed)

/-- Run the trace fold without the table, then draw the table, score, and
observe. -/
def tableTarget (block : Syntax.Core.Code context .prob table)
    (start : Syntax.Core.Code context .sfin state)
    (r : Fold.Score.Recorder context element state choice)
    (weight : Syntax.Core.Val (choice :: element :: state :: table :: context) (.real .nonneg))
    (observe : Syntax.Core.Val (state :: table :: context) observed)
    (ys : Syntax.Core.Val context (.list element)) : Syntax.Core.Code context .sfin observed :=
  let trace := Syntax.Core.Code.foldM (Fold.Score.Recorder.traceInitial start) r.traceStep ys
  let finish := tableScore r weight observe
  ch% do
    let recorded ← trace
    let drawn ← block
    finish

end Table

/-! ### Lane B's form: a pure read at the choice's key -/

section Block

variable {context : Syntax.Core.Ctx} {table key aux value element state observed : Syntax.Type.Ty}

/-- The read sees the choice's key and the table beneath the step's binders. -/
def keyImages :
    Syntax.Binding.Substitution (key :: table :: context)
      (.product key aux :: element :: state :: table :: context)
  | _, .head =>
      (ch% table, current, element, choice ⊢ choice.1 : Syntax.Core.Val
        (.product key aux :: element :: state :: table :: context) key)
  | _, .tail .head =>
      (ch% table, current, element, choice ⊢ table : Syntax.Core.Val
        (.product key aux :: element :: state :: table :: context) table)
  | _, .tail (.tail boundVar) => .var (.tail (.tail (.tail (.tail boundVar))))

/-- The read value and the step's parts beneath the table. The read sees the
choice's key and the table, and the weight sees the read value. -/
def readImages (rd : Syntax.Core.Val (key :: table :: context) value) :
    Syntax.Binding.Substitution (value :: .product key aux :: element :: state :: context)
      (.product key aux :: element :: state :: table :: context)
  | _, .head => rd.subst keyImages
  | _, .tail boundVar =>
      .var (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.lift
          (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken table)))
        boundVar)

/-- The weight at the value the read gives. -/
def blockWeight (rd : Syntax.Core.Val (key :: table :: context) value)
    (w : Syntax.Core.Val (value :: .product key aux :: element :: state :: context)
      (.real .nonneg)) :
    Syntax.Core.Val (.product key aux :: element :: state :: table :: context) (.real .nonneg) :=
  w.subst (readImages rd)

end Block

end RePPL.Ch.Meaning.Memo.Chain.Fold
