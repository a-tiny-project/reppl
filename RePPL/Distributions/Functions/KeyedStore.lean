module
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Syntax.Core

import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Functions.KeyedStore

open RePPL.Ch RePPL.Ch.Syntax.Type

ch data Trie (τ : Ty) where
  | empty : Trie τ
  | leaf : τ → Trie τ
  | branch : Trie τ → Trie τ → Trie τ

open Trie

namespace Raw

ch def descend {τ : Ty} (state : Trie τ × ℕ) (threshold : ℕ) ⊢ Trie τ × ℕ :=
  match state.1 with
  | empty => state
  | leaf _value => state
  | branch left right =>
    if state.2 < threshold then (left, state.2) else (right, state.2 - threshold)

ch def readLeaf {τ : Ty} (tree : Trie τ) ⊢ Unit ⊕ τ :=
  match tree with
  | empty => inl ()
  | leaf value => inr value
  | branch _left _right => inl ()

ch def keyFits (key : ℕ) (bits : List ℕ) ⊢ 𝔹 :=
  match bits with
  | [] => key == 0
  | first :: _rest => key < first + first

ch def lookup {τ : Ty} (input : Trie τ × ℕ × List ℕ) ⊢ Prob (Unit ⊕ τ) := do
  if keyFits input.2.1 input.2.2 then
    let mut state : Trie τ × ℕ := (input.1, input.2.1)
    for threshold in input.2.2 do
      state := descend state threshold
    return readLeaf state.1
  else pure (inl ())

abbrev Path (τ : Ty) : Ty := ty% List (𝔹 × Trie τ)

ch def descendWithPath {τ : Ty} (state : Trie τ × ℕ × Path τ) (threshold : ℕ)
    ⊢ Trie τ × ℕ × Path τ :=
  match state.1 with
  | empty =>
    if state.2.1 < threshold then (empty, state.2.1, (false, empty) :: state.2.2)
    else (empty, state.2.1 - threshold, (true, empty) :: state.2.2)
  | leaf _value => state
  | branch left right =>
    if state.2.1 < threshold then (left, state.2.1, (false, right) :: state.2.2)
    else (right, state.2.1 - threshold, (true, left) :: state.2.2)

ch def rebuild {τ : Ty} (tree : Trie τ) (held : 𝔹 × Trie τ) ⊢ Trie τ :=
  if held.1 then branch held.2 tree else branch tree held.2

ch def insert {τ : Ty} (input : Trie τ × ℕ × τ × List ℕ) ⊢ Prob (Unit ⊕ Trie τ) := do
  if keyFits input.2.1 input.2.2.2 then
    let mut state : Trie τ × ℕ × Path τ := (input.1, input.2.1, [])
    for threshold in input.2.2.2 do
      state := descendWithPath state threshold
    let mut tree : Trie τ := leaf input.2.2.1
    for held in state.2.2 do
      tree := rebuild tree held
    return inr tree
  else pure (inl ())

end Raw

abbrev Store (τ : Ty) : Ty := ty% (ℕ × List ℕ) × Trie τ
abbrev ReadResult (τ : Ty) : Ty := ty% Unit ⊕ (Unit ⊕ τ)

ch def configuration (depth : ℕ) ⊢ Prob (Unit ⊕ (ℕ × List ℕ)) := do
  if 0 < depth && depth < 64 then
    let mut bits : List ℕ := []
    let mut bound : ℕ := 1
    let mut count : ℕ := 0
    for _slot in range 63 do
      bits := if count < depth then bound :: bits else bits
      bound := if count < depth then bound + bound else bound
      count := count + 1
    return inr (bound, bits)
  else pure (inl ())

ch def create {τ : Ty} (depth : ℕ) ⊢ Prob (Unit ⊕ Store τ) :=
  do
    let configured ← configuration depth
    match configured with
      | inl _invalidDepth => pure (inl ())
      | inr settings => pure (inr (settings, Trie.empty))

ch def keyBound {τ : Ty} (store : Store τ) ⊢ ℕ := store.1.1

ch def lookup {τ : Ty} (store : Store τ) (key : ℕ) ⊢ Prob (ReadResult τ) := do
  if key < store.1.1 then
    let found ← Raw.lookup (store.2, key, store.1.2)
    return inr found
  else pure (inl ())

ch def insert {τ : Ty} (store : Store τ) (key : ℕ) (value : τ) ⊢ Prob (Unit ⊕ Store τ) := do
  if key < store.1.1 then
    let attempted ← Raw.insert (store.2, key, value, store.1.2)
    match attempted with
      | inl _outside => pure (inl ())
      | inr updated => pure (inr (store.1, updated))
  else pure (inl ())

end RePPL.Distributions.Functions.KeyedStore
