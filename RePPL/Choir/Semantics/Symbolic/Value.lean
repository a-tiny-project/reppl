module

public import RePPL.Choir.Dialect.Value
public import Probability.Tree.Map
public import RePPL.Ch.Exact.Core
public import RePPL.Choir.Semantics.Draw.Decision

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Symbolic.Value

open RePPL.Ch RePPL.Ch.Syntax.Type

abbrev RealValue (domain : Domain) := Dialect.Value (.real domain) ⊕ Draw.Affine

namespace RealValue

def affine {domain : Domain} : RealValue domain → Draw.Affine
  | .inl value => Draw.Affine.constant value.val
  | .inr value => value

noncomputable def denote {domain : Domain} (value : RealValue domain)
    (sample : Probability.Measure.Real.Carrier) : Probability.Measure.Real.Carrier :=
  value.affine.denote sample

end RealValue

/-- A finite family of decisions as one decision over the family. -/
def decisionPi :
    {count : Nat} →
      {values : Fin count → Type} →
      ((index : Fin count) → Draw.Decision (values index)) →
      Draw.Decision ((index : Fin count) → values index)
  | 0, _, _ => .leaf fun index => index.elim0
  | _ + 1, _, trees =>
      (trees 0).bind fun head =>
        (decisionPi fun index => trees index.succ).map fun tail => Probability.Fin.cons head tail

/-- The symbolic carrier: a real is a value or an affine form in the draws, and an
answer is a decision over the draws. -/
abbrev carrier : Dialect.Carrier where
  real := RealValue
  effect := Draw.Decision
  pi := decisionPi
  bind := Draw.Decision.bindM

abbrev _root_.RePPL.Choir.Semantics.Symbolic.Value : Ty → Type := carrier.Value

abbrev FieldsValue {children : Children} (fields : Fields children) : Nat → Nat → Type :=
  carrier.FieldsValue fields

abbrev FieldListValue {ctors : List (List Nat)} (fields : FieldList ctors) : Nat → Type :=
  carrier.FieldListValue fields

structure Entry where
  ty : Ty
  value : Value ty

def Store : Type := Nat → Option Entry

namespace Store

def empty : Store := fun _ => none

def set (store : Store) (level : Nat) (entry : Entry) : Store :=
  fun probe => if probe = level then some entry else store probe

def read (store : Store) (level : Nat) (ty : Ty) : Option (Value ty) :=
  match store level with
  | none => none
  | some entry => if same : entry.ty = ty then some (same ▸ entry.value) else none

end Store

def Entry.read (entry : Entry) (ty : Ty) : Option (Value ty) :=
  if same : entry.ty = ty then some (same ▸ entry.value) else none

end RePPL.Choir.Semantics.Symbolic.Value
