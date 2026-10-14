import RePPL.Ch.Renaming

set_option autoImplicit false

/-!
# The code of a fold over a runtime list

`foldM initial step ys` runs `initial`, then `step` once per element of the
runtime list `ys`, in order, each time from the state the last step left. Its
laws are in [Fold](../Fold.lean). The code is here, apart from them, so the
surface (`RePPL.Ch.Surface`) can build a fold without importing its semantics.

The fold is a derived form, not a constructor. `ys` folds, by `listFold`, to a
continuation that takes a state to the suspended rest of the fold. An element
runs `step` and passes the new state to the rest, and the empty list returns
its state. `Fold.seq` and `Fold.unit` sequence and return at a grade by
matching on it, so the fold's code reduces at either grade.
-/

namespace RePPL.Ch.HigherOrder

/-- The rest of a fold from a state: the suspended steps that remain. -/
abbrev Rest (grade : Grade) (state : Ty) : Ty := .arrow state (.thunk grade state)

namespace Fold

variable {context : Ctx} {grade : Grade} {element state : Ty}

/-- Sequencing at one grade. -/
def seq {first result : Ty} : {grade : Grade} → Code context grade first →
    Code (first :: context) grade result → Code context grade result
  | .prob, source, body => Phrase.bind (left := .prob) (right := .prob) source body
  | .sfin, source, body => Phrase.bind (left := .sfin) (right := .sfin) source body

/-- Returning a value at a grade. -/
def unit {result : Ty} : {grade : Grade} → Val context result → Code context grade result
  | .prob, value => .ret value
  | .sfin, value => .lift (.ret value)

/-- The step reads its element and state beneath the continuation's binders. -/
def stepPlace : Renaming (element :: state :: context) (state :: Rest grade state :: element :: context)
  | _, .head => .tail (.tail .head)
  | _, .tail .head => .head
  | _, .tail (.tail boundVar) => .tail (.tail (.tail boundVar))

/-- One element: run the step, then the rest from the state it leaves. -/
def cons (step : Code (element :: state :: context) grade state) :
    Val context (.arrow element (.arrow (Rest grade state) (Rest grade state))) :=
  .lam (.lam (.lam (.thunk (seq (step.rename stepPlace)
    (.force (.app (.var (.tail (.tail .head))) (.var .head)))))))

/-- The end of the list returns the state. -/
def done : Val context (Rest grade state) :=
  .lam (.thunk (unit (.var .head)))

/-- The rest of the fold over the whole list. -/
def chain (step : Code (element :: state :: context) grade state)
    (ys : Val context (.list element)) : Val context (Rest grade state) :=
  .listFold (cons step) done ys

end Fold

variable {context : Ctx} {grade : Grade} {element state : Ty}

/-- Run `initial`, then `step` once per element of `ys`, in order. The step
reads the element at the head of its context and the state beneath it. -/
def foldM (initial : Code context grade state) (step : Code (element :: state :: context) grade state)
    (ys : Val context (.list element)) : Code context grade state :=
  Fold.seq initial (.force (.app ((Fold.chain step ys).rename (Renaming.weaken state)) (.var .head)))

end RePPL.Ch.HigherOrder
