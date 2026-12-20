module

public import RePPL.Ch.Surface.Derived.Memo

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.Memo.FiniteKey.Literal

open Syntax.Core Syntax.Type

variable {Γ : Ctx}

def form : {key result : Ty} → (finite : FiniteKey key) →
    LiteralForm .entry result → LiteralForm .entry (finite.table result)
  | _, _, .unit, value => value
  | _, _, .bool, value => .product value value
  | _, _, .index shape, value => .tensor shape value
  | _, _, .product left right, value => form left (form right value)
  | _, _, .sum left right, value => .product (form left value) (form right value)

def size : {key : Ty} → FiniteKey key → Nat
  | _, .unit => 1
  | _, .bool => 2
  | _, .index shape => shape.prod
  | _, .product left right => size left * size right
  | _, .sum left right => size left + size right

def coordinates {α : Type} : (shape : Shape) → (Nat → α) → Shape.Curried shape α
  | [], value => value 0
  | _ :: rest, value => fun i => coordinates rest (fun j => value (i.val * rest.prod + j))

def pack : {key result : Ty} → (finite : FiniteKey key) →
    (value : LiteralForm .entry result) → (Nat → value.Carrier) → (form finite value).Carrier
  | _, _, .unit, _, cells => cells 0
  | _, _, .bool, _, cells => (cells 0, cells 1)
  | _, _, .index shape, _, cells => coordinates shape cells
  | _, _, .product left right, value, cells =>
      pack left (form right value) fun i =>
        pack right value fun j => cells (i * size right + j)
  | _, _, .sum left right, value, cells =>
      (pack left value cells, pack right value fun j => cells (size left + j))

def literal : {result : Ty} → (value : LiteralForm .entry result) → value.Carrier → Val Γ result
  | _, .bool, x => .literal .bool x
  | _, .nat, x => .literal .nat x
  | _, .real d, x => .literal (.real d) x
  | _, .index shape, x => .literal (.index shape) x
  | _, .tensor shape inner, x => .literal (.tensor shape inner) x
  | _, .product left right, x => .pair (literal left x.1) (literal right x.2)

def table {key result : Ty} (finite : FiniteKey key) (value : LiteralForm .entry result)
    (cells : Nat → value.Carrier) : Val Γ (finite.table result) :=
  literal (form finite value) (pack finite value cells)

end RePPL.Ch.Surface.Derived.Memo.FiniteKey.Literal
