module
import RePPL.Ch.Surface

public import RePPL.Ch.Meaning.FirstOrder.MemoCache
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-!
# A memo table carried across a chain

`MemoChain.source` draws a memo table over the naturals, runs a chain of steps
that each choose a key, read the table there and continue, and observes the
final state with the table. `MemoChain.target` draws no table before the
chain. Its state carries a keyed cache, a list of key and value entries in
first-access order. A step looks its key up once: a hit returns the cached
value, and a miss draws the body at the key and appends the entry. After the
chain the target draws the table and observes it through the cache.

This module holds the two programs. Their one law, for any keys in any order,
is `MemoChain.memChain_law` on the global meaning.

The body, the key choice and the continuation see the table only through the
one read, as their contexts enforce. A chain of `n` steps does `O(n²)` cache
work. The generated code is one step per input, whatever the number of keys.
-/

namespace RePPL.Ch.Meaning.Memo.Chain

open Probability Probability.QuasiBorel

/-- A memo table over the naturals read across a chain. `body` draws the
table's value at a key, `start` the first state, `choose` a step's key with
auxiliary data from the state, and `next` the following state from the value
read and the choice. None of them sees the table. `observe` reads the final
state and the table. -/
structure MemoChain (context : Syntax.Core.Ctx) (input : Type) (aux result state observed : Syntax.Type.Ty) where
  body : Syntax.Core.Code (.nat :: context) .prob result
  start : Syntax.Core.Code context .sfin state
  choose : input → Syntax.Core.Code (state :: context) .sfin (.product .nat aux)
  next : input → Syntax.Core.Code (result :: .product .nat aux :: state :: context) .sfin state
  observe : Syntax.Core.Val (state :: .arrow .nat result :: context) observed

/-- The state and cache the target carries. -/
abbrev Carried (state result : Syntax.Type.Ty) : Syntax.Type.Ty :=
  .product state (FirstOrder.MemoCache.cacheTy result)

namespace MemoChain

variable {context : Syntax.Core.Ctx} {input : Type} {aux result state observed : Syntax.Type.Ty}
  (m : MemoChain context input aux result state observed)

/-- A substitution that sends the head to `first` and the rest along `rest`. -/
def consSubst {source target : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    (first : Syntax.Core.Val target bound) (rest : Syntax.Binding.Substitution source target) :
    Syntax.Binding.Substitution (bound :: source) target
  | _, .head => first
  | _, .tail boundVar => rest boundVar

/-- Read the table at the chosen key and continue. -/
def sourceRead (y : input) :
    Syntax.Core.Code (.product .nat aux :: state :: .arrow .nat result :: context) .sfin state :=
  let next := (m.next y).rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.lift
    (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken _))))
  ch% table, current, choice ⊢ do
    let value := table choice.1
    next

/-- One source step: choose a key, read the table there, continue. -/
def sourceStep (y : input) :
    Syntax.Core.Code (state :: .arrow .nat result :: context) .sfin state :=
  let choose :=
    (m.choose y).rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken _))
  let next := m.sourceRead y
  ch% table, current ⊢ do
    let choice ← choose
    next

/-- Draw the table, run the chain, and observe the final state and the table. -/
def source (ys : List input) : Syntax.Core.Code context .sfin observed :=
  let table : Syntax.Core.Code context .prob (.arrow .nat result) :=
    ch% mem Syntax.Core.Key.nat fun key => m.body key
  let chain := FirstOrder.MemoCache.chainCode m.sourceStep ys (m.start.weaken _)
  ch% do
    let table ← table
    let current ← chain
    return m.observe

/-- `choose` reads the state from the carried pair. -/
def chooseSubst :
    Syntax.Binding.Substitution (state :: context) (Carried state result :: context) :=
  consSubst (ch% carried ⊢ carried.1 : Syntax.Core.Val (Carried state result :: context) state)
    fun boundVar => .var (.tail boundVar)

/-- On a miss the body reads the chosen key. -/
def bodySubst :
    Syntax.Binding.Substitution (.nat :: context)
      (.unit :: .product .nat aux :: Carried state result :: context) :=
  consSubst
    (ch% carried, choice, empty ⊢ choice.1 : Syntax.Core.Val
      (.unit :: .product .nat aux :: Carried state result :: context) .nat)
    fun boundVar => .var (.tail (.tail (.tail boundVar)))

/-- `next` reads the value from the read's pair and the state from the carried
pair. -/
def nextSubst :
    Syntax.Binding.Substitution (result :: .product .nat aux :: state :: context)
      (.product result (FirstOrder.MemoCache.cacheTy result) ::
        .product .nat aux ::
        Carried state result ::
        context) :=
  consSubst
    (ch% carried, choice, read ⊢ read.1 : Syntax.Core.Val
      (.product result (FirstOrder.MemoCache.cacheTy result) ::
        .product .nat aux ::
        Carried state result ::
        context)
      result)
    (consSubst
      (ch% carried, choice, read ⊢ choice : Syntax.Core.Val
        (.product result (FirstOrder.MemoCache.cacheTy result) ::
          .product .nat aux ::
          Carried state result ::
          context)
        (.product .nat aux))
      (consSubst
        (ch% carried, choice, read ⊢ carried.1 : Syntax.Core.Val
          (.product result (FirstOrder.MemoCache.cacheTy result) ::
            .product .nat aux ::
            Carried state result ::
            context)
          state)
        fun boundVar => .var (.tail (.tail (.tail boundVar)))))

/-- The observation reads the table through the carried cache. -/
def tailSubst :
    Syntax.Binding.Substitution (state :: .arrow .nat result :: context)
      (.arrow .nat result :: Carried state result :: context) :=
  consSubst
    (ch% carried, table ⊢ carried.1 : Syntax.Core.Val
      (.arrow .nat result :: Carried state result :: context) state)
    (consSubst
      (FirstOrder.MemoCache.overlayAt
        (ch% carried, table ⊢ carried.2 : Syntax.Core.Val
          (.arrow .nat result :: Carried state result :: context)
          (FirstOrder.MemoCache.cacheTy result))
        (ch% carried, table ⊢ table : Syntax.Core.Val
          (.arrow .nat result :: Carried state result :: context) (.arrow .nat result)))
      fun boundVar => .var (.tail (.tail boundVar)))

/-- One lookup of the chosen key: the cached value and the unchanged cache on a
hit, a fresh draw of the body and the extended cache on a miss. -/
def targetRead :
    Syntax.Core.Code (.product .nat aux :: Carried state result :: context) .prob
      (.product result (FirstOrder.MemoCache.cacheTy result)) :=
  let found := FirstOrder.MemoCache.lookupAt
    (ch% carried, choice ⊢ choice.1 : Syntax.Core.Val
      (.product .nat aux :: Carried state result :: context) .nat)
    (ch% carried, choice ⊢ carried.2)
  let draw := m.body.subst bodySubst
  let extended := FirstOrder.MemoCache.appendAt
    (ch% carried, choice, empty, value ⊢ carried.2 : Syntax.Core.Val
      (result :: .unit :: .product .nat aux :: Carried state result :: context)
      (FirstOrder.MemoCache.cacheTy result))
    (ch% carried, choice, empty, value ⊢ (choice.1, value))
  ch% carried, choice ⊢ match found with
    | inl value => pure (value, carried.2)
    | inr empty => do
        let value ← draw
        return (value, extended)

/-- Continue from the value read, carrying the cache the read left. -/
def targetCont (y : input) :
    Syntax.Core.Code
      (.product result (FirstOrder.MemoCache.cacheTy result) ::
        .product .nat aux ::
        Carried state result ::
        context)
      .sfin (Carried state result) :=
  let next := (m.next y).subst nextSubst
  ch% carried, choice, read ⊢ do
    let current ← next
    return (current, read.2)

/-- One target step: choose a key, read it through the cache, continue. -/
def targetStep (y : input) :
    Syntax.Core.Code (Carried state result :: context) .sfin (Carried state result) :=
  let choose := (m.choose y).subst chooseSubst
  let read := m.targetRead
  let next := m.targetCont y
  ch% carried ⊢ do
    let choice ← choose
    let value ← read
    next

/-- The first state with the empty cache. -/
def targetStart : Syntax.Core.Code context .sfin (Carried state result) :=
  ch% do
    let current ← m.start
    return (current, [])

/-- Draw the table after the chain and observe it through the cache. -/
def targetTail : Syntax.Core.Code (Carried state result :: context) .prob observed :=
  let memoized : Syntax.Core.Code context .prob (.arrow .nat result) :=
    ch% mem Syntax.Core.Key.nat fun key => m.body key
  let table := memoized.weaken (Carried state result)
  let observe := m.observe.subst tailSubst
  ch% carried ⊢ do
    let table ← table
    return observe

/-- Run the chain with the cache, then draw the table and observe. -/
def target (ys : List input) : Syntax.Core.Code context .sfin observed :=
  let chain := FirstOrder.MemoCache.chainCode m.targetStep ys m.targetStart
  let observe := m.targetTail
  ch% do
    let carried ← chain
    observe

end MemoChain

end RePPL.Ch.Meaning.Memo.Chain
