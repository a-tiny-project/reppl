module
public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Syntax.Binding.Renaming

import RePPL.Ch.Syntax.Notation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.KeyCompare

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

abbrev Same (left right : Ty) : Type := {Δ : Ctx} → Val Δ left → Val Δ right → Val Δ .bool

def bind2 {Γ : Ctx} {A B : Ty} (a : Val Γ A) (b : Val Γ B) (body : Val (B :: A :: Γ) .bool) :
    Val Γ .bool :=
  .app (.app (.lam (.lam body)) a) b

abbrev bound0 {Γ : Ctx} {A : Ty} : Val (A :: Γ) A := .var .head
abbrev bound1 {Γ : Ctx} {A B : Ty} : Val (B :: A :: Γ) A := .var (.tail .head)

def sumSame {A A' B B' : Ty} (left : Same A A') (right : Same B B') : Same (.sum A B) (.sum A' B') :=
  fun a b => bind2 a b
    (.valueSumCases bound1
      (.valueSumCases bound1 (left bound1 bound0) (.bool false))
      (.valueSumCases bound1 (.bool false) (right bound1 bound0)))

def childrenSame (childA childB : Nat → Ty) (rel : (c : Nat) → Same (childA c) (childB c)) :
    (head : Nat) → (rest : List Nat) → Same (Ty.children childA head rest) (Ty.children childB head rest)
  | head, [] => rel head
  | head, next :: rest => fun a b =>
      .ite (rel head (.projectFirst a) (.projectFirst b))
        (childrenSame childA childB rel next rest (.projectSecond a) (.projectSecond b)) (.bool false)

def partSame (childA childB : Nat → Ty) (rel : (c : Nat) → Same (childA c) (childB c))
    {field : Ty} (same : Same field field) :
    (kids : List Nat) → Same (Ty.part childA kids field) (Ty.part childB kids field)
  | [] => same
  | head :: rest => fun a b =>
      .ite (same (.projectFirst a) (.projectFirst b))
        (childrenSame childA childB rel head rest (.projectSecond a) (.projectSecond b)) (.bool false)

def FieldsSame : {ctors : List (List Nat)} → FieldList ctors → Type
  | _, .nil => PUnit
  | _, .cons field rest => Same field field × FieldsSame rest

def layerSame (childA childB : Nat → Ty) (rel : (c : Nat) → Same (childA c) (childB c)) :
    {ctors : List (List Nat)} → (list : FieldList ctors) → FieldsSame list →
      Same (Ty.sumOf (list.parts childA)) (Ty.sumOf (list.parts childB))
  | _, .nil, _ => fun _ _ => .bool true
  | kids :: _, .cons _ .nil, same => partSame childA childB rel same.1 kids
  | kids :: _ :: _, .cons _ (.cons next rest), same =>
      sumSame (partSame childA childB rel same.1 kids)
        (layerSame childA childB rel (.cons next rest) same.2)

def results (children : Children) (fields : Fields children) : (Nat → Nat) → Nat → List Ty
  | _, 0 => []
  | sortOf, m + 1 =>
      .arrow (.data children fields (sortOf 0)) .bool :: results children fields (fun c => sortOf (c + 1)) m

def relAt (children : Children) (fields : Fields children) :
    (sortOf : Nat → Nat) → (m c : Nat) →
      Same ((results children fields sortOf m).getD c .unit) (.data children fields (sortOf c))
  | _, 0, _ => fun _ _ => .bool false
  | _, _ + 1, 0 => fun a b => .app a b
  | sortOf, m + 1, c + 1 => relAt children fields (fun c => sortOf (c + 1)) m c

def valAt (children : Children) (fields : Fields children) :
    (sortOf : Nat → Nat) → (m s : Nat) → {Δ : Ctx} →
      Val Δ (.arrow (.data children fields (sortOf s)) .bool) →
      Val Δ ((results children fields sortOf m).getD s .unit)
  | _, 0, _, _, _ => .unit
  | _, _ + 1, 0, _, good => good
  | sortOf, m + 1, s + 1, _, good => valAt children fields (fun c => sortOf (c + 1)) m s good

def assemble (child : Nat → Ty) {Δ : Ctx} :
    {children : Children} → (fields : Fields children) → (result : Nat → Ty) →
      ((s : Nat) → Val Δ (.arrow (fields.layerOver child s) (result s))) →
      Val Δ (Fields.algebraOver child fields result)
  | _, .nil, _, _ => .unit
  | _, .cons _ .nil, _, per => per 0
  | _, .cons _ (.cons next rest), result, per =>
      .pair (per 0) (assemble child (.cons next rest) (fun s => result (s + 1)) fun s => per (s + 1))

abbrev ResultChild (children : Children) (fields : Fields children) : Nat → Ty :=
  fun c => (results children fields id children.length).getD c .unit

def dataPer (children : Children) (fields : Fields children)
    (same : (s : Nat) → FieldsSame (fields.at s)) (s : Nat) {Δ : Ctx} :
    Val Δ (.arrow (fields.layerOver (ResultChild children fields) s) (ResultChild children fields s)) :=
  .lam (valAt children fields id children.length s
    (.lam (layerSame _ (.data children fields) (relAt children fields id children.length)
      (fields.at s) (same s) bound1 (.unroll bound0 ⟨rfl⟩))))

def dataAlgebra (children : Children) (fields : Fields children)
    (same : (s : Nat) → FieldsSame (fields.at s)) {Δ : Ctx} :
    Val Δ (Ty.algebra fields (results children fields id children.length)) :=
  assemble _ fields _ fun s => dataPer children fields same s

def dataSame (children : Children) (fields : Fields children)
    (same : (s : Nat) → FieldsSame (fields.at s)) (sort : Nat) :
    Same (.data children fields sort) (.data children fields sort) :=
  fun a b =>
    relAt children fields id children.length sort
      (.fold (results := results children fields id children.length)
        (dataAlgebra children fields same) a ⟨rfl⟩)
      b

def tensorBody (shape : Shape) {element : Ty} (same : Same element element) {Γ : Ctx} :
    Val (.tensor shape element :: .tensor shape element :: Γ) .bool :=
  .fold (children := Ty.list.children) (fields := Ty.list.fields (.index shape))
    (results := [.bool]) (sort := 0)
    (.lam (.valueSumCases bound0 (.bool true)
      (.ite (same (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.projectFirst bound0))
          (.tensorIndex (.var (.tail (.tail .head))) (.projectFirst bound0)))
        (.projectSecond bound0) (.bool false))))
    (.nullary (.positions shape)) ⟨rfl⟩

def tensorSame (shape : Shape) {element : Ty} (same : Same element element) :
    Same (.tensor shape element) (.tensor shape element) :=
  fun a b => bind2 a b (tensorBody shape same)

mutual

def same : {key : Ty} → Key key → Same key key
  | _, .unit => fun _ _ => .bool true
  | _, .bool => fun left right => .ite left right (.ite right (.bool false) (.bool true))
  | _, .nat => fun left right => .natEq left right
  | _, .index _ => fun left right => .indexEq left right
  | _, .product leftKey rightKey => fun left right =>
      .ite (same leftKey (.projectFirst left) (.projectFirst right))
        (same rightKey (.projectSecond left) (.projectSecond right)) (.bool false)
  | _, .sum leftKey rightKey => sumSame (same leftKey) (same rightKey)
  | _, .tensor shape element => tensorSame shape (same element)
  | _, .data (children := children) (fields := fields) sort keys =>
      dataSame children fields (fieldsSame keys) sort

def fieldsSame : {children : Children} → {fields : Fields children} → KeyFields fields →
    (s : Nat) → FieldsSame (fields.at s)
  | _, _, .nil, _ => PUnit.unit
  | _, _, .cons head _, 0 => fieldListSame head
  | _, _, .cons _ tail, s + 1 => fieldsSame tail s

def fieldListSame : {ctors : List (List Nat)} → {list : FieldList ctors} → KeyFieldList list →
    FieldsSame list
  | _, _, .nil => PUnit.unit
  | _, _, .cons key rest => (same key, fieldListSame rest)

end

def fromEmpty {context : Ctx} : Binding.Renaming [] context :=
  fun boundVar => nomatch boundVar

def operands {key : Ty} {context : Ctx} : Binding.Renaming [key, key] (key :: key :: context) :=
  Binding.Renaming.lift (Binding.Renaming.lift fromEmpty)

def keyBound {key : Ty} (keyType : Key key) {context : Ctx} (left right : Val context key) :
    Val context .bool :=
  bind2 left right ((same keyType (Δ := [key, key]) bound1 bound0).rename operands)

def keyEq : {key : Ty} → Key key → {context : Ctx} → Val context key → Val context key →
    Val context .bool
  | _, .unit, _, _, _ => .bool true
  | _, .bool, _, left, right => .ite left right (.ite right (.bool false) (.bool true))
  | _, .nat, _, left, right => .natEq left right
  | _, .index _, _, left, right => .indexEq left right
  | _, .product leftKey rightKey, _, left, right => keyBound (.product leftKey rightKey) left right
  | _, .sum leftKey rightKey, _, left, right => keyBound (.sum leftKey rightKey) left right
  | _, .tensor shape element, _, left, right => keyBound (.tensor shape element) left right
  | _, .data sort keys, _, left, right => keyBound (.data sort keys) left right

structure Equality (key : Ty) where
  same : {current : Ctx} → Val current key → Val current key → Val current .bool

end RePPL.Ch.Syntax.KeyCompare
