module

public import RePPL.Ch.Data.RadixWord
public import RePPL.Ch.Surface

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.RadixMap.Mass

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

abbrev Entry := ty% ℕ × ℕ
abbrev Summary := ty% {count : ℕ, mass : ℕ}
abbrev Node := ty% {item : Option Entry, stats : Summary}
abbrev Tree := RadixMap Node
abbrev Ancestor := Frame Node

def empty {context : Ctx} : Val context Tree := emptyVal

def path {context : Ctx} (key : Val context .nat) : Val context (.list .bool) :=
  (RadixKey.wordEncoding 64 0).encode key

def region {context : Ctx} (suffix : Nat) (tree : Val context Tree) (key : Val context .nat) :
    Val context Tree :=
  subtreeVal tree ((RadixKey.wordEncoding (64 - suffix) suffix).encode key)

ch def summary over context (tree : Tree) ⊢ Summary :=
  match hereVal tree with
  | none => {count := 0, mass := 0}
  | some n => n.stats

ch def join over context (l : Tree) (r : Tree) ⊢ Tree :=
  let a := summary l
  let b := summary r
  let s := {count := a.count + b.count, mass := a.mass + b.mass}
  if s.count == 0 then empty
  else branchVal (some {item := none, stats := s}) l r

ch def leaf over context (key : ℕ) (entry : Option ℕ) ⊢ Tree :=
  match entry with
  | none => empty
  | some w =>
    let n : Node := {item := some (key, w), stats := {count := 1, mass := w}}
    branchVal (some n) empty empty

def attach {ctx : Ctx} (frame : Val ctx Ancestor) (sub : Val ctx Tree) : Val ctx Tree :=
  ch% if frame.wentRight then join frame.sibling sub else join sub frame.sibling

def builder : Rebuilder Node := ⟨attach⟩

def rebuild {ctx : Ctx} (tip : Val ctx Tree) (frames : Val ctx (.list Ancestor)) : Val ctx Tree :=
  builder.rebuild tip frames

ch def edit over context (tree : Tree) (key : ℕ) (entry : Option ℕ) ⊢ Tree :=
  rebuild (leaf key entry) (descendVal tree (path key)).frames

ch def item over context (tree : Tree) ⊢ Option Entry :=
  match hereVal tree with
  | none => none
  | some n => n.item

ch def get over context (tree : Tree) (key : ℕ) ⊢ Option ℕ :=
  match item (subtreeVal tree (path key)) with
  | none => none
  | some e => some e.2

ch def descend over context (position : Tree × ℕ) ⊢ Tree × ℕ :=
  let left := leftVal position.1
  let total := (summary left).mass
  if position.2 < total then (left, position.2)
  else (rightVal position.1, position.2 - total)

def select {context : Ctx} (suffix : Nat) (tree : Val context Tree) (rank : Val context .nat) :
    Val context (.sum .unit Entry) :=
  let found : Val context (.product Tree .nat) :=
    ch% foldr (fun level position => descend position) (tree, rank) (range suffix)
  ch% if rank < (summary tree).mass then item found.1 else none

ch def preceding over context (frames : List Ancestor) ⊢ Summary :=
  foldr (fun (frame : Ancestor) (total : Summary) =>
    if frame.wentRight then
      let s := summary frame.sibling
      {count := total.count + s.count, mass := total.mass + s.mass}
    else total) {count := 0, mass := 0} frames

def before {context : Ctx} (suffix : Nat) (tree : Val context Tree) (key : Val context .nat) :
    Val context Summary :=
  let cursor := descendVal tree ((RadixKey.wordEncoding suffix 0).encode key)
  ch% preceding cursor.frames

abbrev Vacancy := ty% {tree : Tree, base : ℕ, half : ℕ, rank : ℕ}

ch def search over context (v : Vacancy) ⊢ Vacancy :=
  let left := leftVal v.tree
  let holes := v.half - (summary left).count
  if v.rank < holes then
    {v with tree := left, half := v.half / 2}
  else
    {tree := rightVal v.tree, base := v.base + v.half, half := v.half / 2, rank := v.rank - holes}

ch def gap over context {n : Nat} (tree : Tree) (key : ℕ) (rank : ℕ) (levels : List (Fin [n]))
    ⊢ Option ℕ :=
  let top := foldr (fun (_i : Fin [n]) (x : ℕ) => 2 * x + 1) 0 levels
  let head := foldr (fun (_i : Fin [n]) (x : ℕ) => x / 2) key levels
  let start := foldr (fun (_i : Fin [n]) (x : ℕ) => 2 * x) head levels
  if top < rank || top - rank < (summary tree).count then none
  else
    let startAt : Vacancy := {tree, base := start, half := top / 2 + 1, rank}
    some (foldr (fun (_i : Fin [n]) (v : Vacancy) => search v) startAt levels).base

def missing {context : Ctx} (suffix : Nat) (tree : Val context Tree) (key rank : Val context .nat) :
    Val context (.sum .unit .nat) := ch% gap tree key rank (range suffix)

end RePPL.Ch.Data.RadixMap.Mass
