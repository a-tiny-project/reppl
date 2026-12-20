module

public import RePPL.Choir.Dialect
public import RePPL.Ch.Syntax.Shape

@[expose] public section

/-! Readers of an operation's attributes: integers, Booleans, strings,
rationals, index coordinates and tensors. They read the IR alone, so a proof
about its shape imports them without the evaluator in `RePPL.Choir.Semantics`. -/

set_option autoImplicit false

namespace RePPL.Choir.Dialect.Read

open RePPL.Ch RePPL.Ch.Syntax.Type

namespace Attr

def _root_.RePPL.Choir.Dialect.Attr.int? : Attr → Option Int
  | .int value => some value
  | _ => none

def _root_.RePPL.Choir.Dialect.Attr.bool? : Attr → Option Bool
  | .bool value => some value
  | _ => none

def _root_.RePPL.Choir.Dialect.Attr.string? : Attr → Option String
  | .string value => some value
  | _ => none

end Attr

/-- The attribute of a name, if the operation carries one. -/
def attribute? (attributes : List (String × Attr)) (name : String) : Option Attr :=
  (attributes.find? fun pair => pair.1 == name).map Prod.snd

/-- The rational an operation's `num` and `den` attributes spell. -/
def rational? (attributes : List (String × Attr)) : Option Rat := do
  let numerator ← (← attribute? attributes "num").int?
  let denominator ← (← attribute? attributes "den").int?
  if 0 < denominator then some (mkRat numerator denominator.toNat) else none

/-- The rational an array of a numerator and a positive denominator spells,
the form a tensor literal's rational entry takes. -/
def _root_.RePPL.Choir.Dialect.Attr.rational? : Attr → Option Rat
  | .array [.int numerator, .int denominator] =>
      if 0 < denominator then some (mkRat numerator denominator.toNat) else none
  | _ => none

/-- An index's coordinates, with cardinality and each extent checked. -/
def readCoordinates : (shape : Shape) → List Attr → Option (Shape.Index shape)
  | [], [] => some ()
  | extent :: rest, .int coordinate :: tail =>
      if 0 ≤ coordinate then
        if below : coordinate.toNat < extent then
          (readCoordinates rest tail).map fun rest => (⟨coordinate.toNat, below⟩, rest)
        else none
      else none
  | _, _ => none

/-- Read finite axes through a typed leaf reader. Every row is validated,
including zero-lane entries; rank zero reads its leaf directly. -/
def readTensorWith {α : Type} (read : Attr → Option α) :
    (shape : Shape) → Attr → Option (Shape.Index shape → α)
  | [], attr => (read attr).map fun value _ => value
  | extent :: rest, .array items =>
      if length : items.length = extent then
        let rows : Fin extent → Option (Shape.Index rest → α) := fun coordinate =>
          readTensorWith read rest (items[coordinate.val]'(length ▸ coordinate.isLt))
        if every : ∀ coordinate, (rows coordinate).isSome then
          some fun index => (rows index.1).get (every index.1) index.2
        else none
      else none
  | _ :: _, _ => none

/-- Read a list of non-negative axis positions stored as an integer array attribute. -/
def readAxisList? : Attr → Option (List Nat)
  | .array items =>
      items.foldr (fun item acc =>
        match item, acc with
        | .int value, some rest => if 0 ≤ value then some (value.toNat :: rest) else none
        | _, _ => none) (some [])
  | _ => none

/-- Read a `DotGeneralSpec` from `lhs_batch`, `rhs_batch`, `lhs_contract`, and
`rhs_contract` attributes. -/
def dotGeneralSpec? (attributes : List (String × Attr)) : Option Syntax.Core.DotGeneralSpec := do
  let lhsBatch ← readAxisList? (← attribute? attributes "lhs_batch")
  let rhsBatch ← readAxisList? (← attribute? attributes "rhs_batch")
  let lhsContract ← readAxisList? (← attribute? attributes "lhs_contract")
  let rhsContract ← readAxisList? (← attribute? attributes "rhs_contract")
  some { lhsBatch, rhsBatch, lhsContract, rhsContract }

end RePPL.Choir.Dialect.Read
