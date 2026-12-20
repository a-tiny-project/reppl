module

public import Church.Stream
public import RePPL.Ch.Data.RadixMass
public import RePPL.Ch.Surface.Derived.IndexFold

@[expose] public section

set_option autoImplicit false

namespace Church.Stream

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Data RePPL.Ch.Data.RadixMap

abbrev Tables := ty% List (ℕ × Mass.Tree)
abbrev State (s : Ty) := ty% {payload : s, tables : Tables}

namespace Reference

ch def tableAt over context (tables : Tables) (i : ℕ) ⊢ Mass.Tree :=
  foldr (fun (pair : ℕ × Mass.Tree) (rest : Mass.Tree) =>
    if pair.1 == i then pair.2 else rest) Mass.empty tables

ch def store over context (tables : Tables) (i : ℕ) (tree : Mass.Tree) ⊢ Tables :=
  (i, tree) :: foldr (fun (pair : ℕ × Mass.Tree) (rest : Tables) =>
    if pair.1 == i then rest else pair :: rest) [] tables

ch def update over context (tree : Mass.Tree) (e : Edit) ⊢ Mass.Tree :=
  match e with
  | none => tree
  | some change => Mass.edit tree change.1 change.2

ch def withDefault over context (tree : Mass.Tree) (key : ℕ) ⊢ ℕ :=
  match Mass.get tree key with
  | none => 0
  | some result => result

variable {ctx : Ctx} {a b : Ty}

def fetch (tables : Val ctx Tables) (i : Val ctx .nat) : Val ctx Mass.Tree :=
  ch% tableAt tables i

def put (tables : Val ctx Tables) (i : Val ctx .nat) (tree : Val ctx Mass.Tree) : Val ctx Tables :=
  ch% store tables i tree

def change (tree : Val ctx Mass.Tree) (edit : Val ctx Edit) : Val ctx Mass.Tree :=
  ch% update tree edit

def get (tree : Val ctx Mass.Tree) (key : Val ctx .nat) : Val ctx (Maybe .nat) :=
  ch% Mass.get tree key

def getD (tree : Val ctx Mass.Tree) (key : Val ctx .nat) : Val ctx .nat :=
  ch% withDefault tree key

def stats (tree : Val ctx Mass.Tree) : Val ctx Entry :=
  ch% Mass.summary tree

abbrev Action (a b : Ty) := Code [State a] .prob (State b)

def lift (code : Code [a] .prob b) : Action a b :=
  ch% state ⊢ do
    let result ← code state.payload
    return (result, state.tables)

def read {arg result : Ty} (slot : Nat)
    (f : {γ : Ctx} → Val γ Mass.Tree → Val γ arg → Val γ result) :
    Action (.product a arg) (.product a result) :=
  ch% state ⊢ do
    return ((state.payload.1, f (fetch state.tables slot) state.payload.2), state.tables)

def across (op : {γ : Ctx} → Val γ Mass.Tree → Val γ .nat → Val γ b)
    (n : Option Nat) (tree : Val ctx Mass.Tree) :
    Val ctx (batch n .nat) → Val ctx (batch n b) :=
  match n with
  | none => op tree
  | some size => fun keys => ch% ⟨(i : Fin [size]) ↦ op tree keys[i]⟩

def editTree (tree : Val ctx Mass.Tree) :
    (n : Option Nat) → Val ctx (batch n Edit) → Val ctx Mass.Tree
  | none, e => change tree e
  | some 0, _ => tree
  | some (m + 1), edits =>
    let applyEdit : (ctx, Mass.Tree, Fin [m + 1]) ⊢ Mass.Tree :=
      ch% current, lane ⊢ change current edits[lane]
    Val.foldlPrefix (m + 1) (Nat.le_refl _) (count := m + 1) applyEdit tree

def edit (slot : Nat) (n : Option Nat) : Action (.product a (batch n Edit)) a :=
  ch% state ⊢ do
    return (state.payload.1, put state.tables slot
      (editTree (fetch state.tables slot) n state.payload.2))

def gatherTables (base : Nat) (tables : Val ctx Tables) :
    (n : Nat) → Val ctx (.tensor [n] (.index [n])) → Val ctx Tables
  | 0, _ => tables
  | n + 1, parents =>
    let copy : (ctx, Tables, Fin [n + 1]) ⊢ Tables :=
      ch% updated, lane ⊢
        put updated (base + RadixKey.indexNat lane)
          (fetch tables (base + RadixKey.indexNat parents[lane]))
    Val.foldlPrefix (n + 1) (Nat.le_refl _) (count := n + 1) copy tables

def gather (base n : Nat) : Action (.product a (.tensor [n] (.index [n]))) a :=
  ch% state ⊢ do
    return (state.payload.1, gatherTables base state.tables n state.payload.2)

end Reference

open Reference

def Pipe.reference {a b : Ty} : Pipe a b → Action a b
  | .id => ch% state ⊢ pure state
  | .next first second =>
    let continueWith := second.reference
    ch% state ⊢ do
      let next ← first.reference
      continueWith next
  | .kernel code _ => lift code
  | .lookup slot n => Reference.read slot (across (b := Maybe .nat) get n)
  | .lookupD slot n => Reference.read slot (across (b := .nat) getD n)
  | .range slot n =>
    Reference.read slot fun tree start =>
      ch% ⟨(i : Fin [n]) ↦ getD tree (start + RadixKey.indexNat i)⟩
  | .edit slot n => Reference.edit slot n
  | .summary slot suffix =>
    Reference.read slot fun tree key => stats (Mass.region suffix tree key)
  | .select slot suffix =>
    Reference.read slot fun tree pair =>
      ch% Mass.select suffix (Mass.region suffix tree pair.1) pair.2
  | .gather base n => Reference.gather base n
  | .before slot suffix =>
    Reference.read slot fun tree key => Mass.before suffix (Mass.region suffix tree key) key
  | .missing slot suffix =>
    Reference.read slot fun tree pair =>
      ch% Mass.missing suffix (Mass.region suffix tree pair.1) pair.1 pair.2

end Church.Stream
