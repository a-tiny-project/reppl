module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Memo.Translate.Typed
public import RePPL.Ch.Data.IndexedStore
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed

open Probability Syntax.Core Syntax.Type Syntax.Binding Data

variable {shape : Shape} {result : Ty} {base source target : Ctx}
  (ops : IndexedStore shape result)

abbrev carried : Carried := ⟨.index shape, result, ops.Store⟩

def draw (hole : Hole (carried ops) base source target) :
    Renaming (.index shape :: base) (.unit :: .index shape :: ops.Store :: target)
  | _, .head => .tail .head
  | _, .tail bound => .tail (.tail (.tail (hole.lower bound)))

def insert : Renaming [result, .index shape, ops.Store]
    (result :: .unit :: .index shape :: ops.Store :: target) :=
  Renaming.lift (fun bound => .tail ((Renaming.lift (Renaming.lift Renaming.empty)) bound))

def miss (body : Code (.index shape :: base) .prob result)
    (hole : Hole (carried ops) base source target) :
    Code (.unit :: .index shape :: ops.Store :: target) .prob (.product result ops.Store) :=
  ch% do
    let value ← body.rename (draw ops hole)
    return (value, ops.put.rename (insert ops))

def hit : Code (result :: .index shape :: ops.Store :: target) .prob (.product result ops.Store) :=
  ch% store, key, value ⊢ pure (value, store)

def fetch (body : Code (.index shape :: base) .prob result)
    (hole : Hole (carried ops) base source target) :
    Code (.index shape :: ops.Store :: target) .prob (.product result ops.Store) :=
  let read := ops.read.rename (Renaming.lift (Renaming.lift Renaming.empty))
  ch%
    match read with
    | inl _ => miss ops body hole
    | inr value => hit ops

def reader (body : Code (.index shape :: base) .prob result) {source target : Ctx}
    (hole : Hole (carried ops) base source target) (key : Val target (.index shape)) :
    Code (ops.Store :: target) .prob (.product result ops.Store) :=
  ch% store ⊢ do
    let index := key
    fetch ops body hole

variable {ops} {body : Code (.index shape :: base) .prob result}
  {hole : Hole (carried ops) base source target}

theorem miss_safe (bodySafe : Safe body Measure.Set.univ) :
    Safe (miss ops body hole) Measure.Set.univ :=
  Safe.bind (Safe.rename _ _ bodySafe)
    (Safe.ret (Safe.pair (Safe.var _) (Safe.rename _ _ ops.putSafe)))

theorem hit_safe : Safe (hit ops (target := target)) Measure.Set.univ :=
  Safe.ret (Safe.pair (Safe.var _) (Safe.var _))

theorem fetch_safe (bodySafe : Safe body Measure.Set.univ) :
    Safe (fetch ops body hole) Measure.Set.univ :=
  Sound.sumCases_safe (Safe.rename _ _ ops.readSafe) (miss_safe bodySafe) hit_safe

@[safe_rule] theorem reader_safe {key : Val target (.index shape)} (bodySafe : Safe body Measure.Set.univ)
    (keySafe : Safe key Measure.Set.univ) :
    Safe (reader ops body hole key) Measure.Set.univ :=
  Safe.bind (Safe.ret (Safe.rename _ _ keySafe)) (fetch_safe bodySafe)

end RePPL.Ch.Meaning.Memo.Translate.Typed.Indexed
