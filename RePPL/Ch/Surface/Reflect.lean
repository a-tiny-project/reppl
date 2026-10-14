import Lean.Elab.Deriving.ToExpr
import RePPL.Ch.Syntax
import Trust.Claim

/-! Reflect a Church value back into the `Expr` that denotes it.

`#eval` of a program prints its result through `ToExpr`: it rebuilds the value
as an `Expr` and hands that to the delaborators, which spell a `Phrase` in the
notation. So these instances are the whole path from a computed program to its
printed form, and no second printer exists.

Every instance is derived except four. A nonnegative rational, a positive
rational and an interval literal each carry a proof, and the derive handler has
no `Expr` for a proof. Their instances rebuild the proof by instantiating a lemma below at the
literal's numerator and denominator, so it checks without evaluating any
rational arithmetic.

A literal's carrier depends on its form, so its instance is written by hand as
well. A tensor's entries are a Lean function, which has no syntax of its own:
the instance reads the function at every index and rebuilds it from rows with
`Shape.row`, so a reflected tensor is as large as its shape.

A reflected value carries no binder names, because a compiled value has none,
and the printer invents them. Reflection is linear in the tree. Each node
reflects its context again, so the worst case is the tree's size times the
context's length.
-/

set_option autoImplicit false

namespace RePPL.Ch.Surface

open Lean Problib.Probability

/-- The literal `n`, as core's `ToExpr Rat` spells an integral rational, is
nonnegative. The statement has exactly that shape so that a reflected
`NNRat` proof checks by instantiation. -/
@[trust_claim] theorem literal_nonneg (n : Nat) : (0 : Rat) ≤ (OfNat.ofNat n : Rat) := Rat.natCast_nonneg

/-- The fraction `n / d`, as core's `ToExpr Rat` spells a rational with
denominator `d`, is nonnegative. The statement has exactly that shape so that a
reflected `NNRat` proof checks by instantiation. -/
@[trust_claim] theorem fraction_nonneg (n d : Nat) :
    (0 : Rat) ≤ (OfNat.ofNat n : Rat) / (OfNat.ofNat d : Rat) := by
  show (0 : Rat) ≤ (n : Rat) / (d : Rat)
  rw [Rat.div_def]
  refine Rat.mul_nonneg Rat.natCast_nonneg ?_
  rcases Nat.eq_zero_or_pos d with zero | positive
  · subst zero; simp
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (by exact_mod_cast positive))

/-- The literal `n`, in core's `ToExpr Rat` spelling, is positive when `n` is.
The statement has exactly that shape so that a reflected `PosRat` proof checks
by instantiation. -/
@[trust_claim] theorem literal_pos (n : Nat) (positive : 1 ≤ n) : (0 : Rat) < (OfNat.ofNat n : Rat) := by
  show ((0 : Nat) : Rat) < (n : Rat)
  exact Rat.natCast_lt_natCast.mpr positive

/-- The fraction `n / d`, in core's `ToExpr Rat` spelling, is positive when both
parts are. The statement has exactly that shape so that a reflected `PosRat`
proof checks by instantiation. -/
@[trust_claim] theorem fraction_pos (n d : Nat) (numerator : 1 ≤ n) (denominator : 1 ≤ d) :
    (0 : Rat) < (OfNat.ofNat n : Rat) / (OfNat.ofNat d : Rat) := by
  show (0 : Rat) < (n : Rat) / (d : Rat)
  rw [Rat.div_def]
  exact Rat.mul_pos (literal_pos n numerator) (Rat.inv_pos.mpr (literal_pos d denominator))

/-- A positive literal from its value and its proof. A reflected `PosRat` is
spelled through it, so the printer finds the value as its first argument. -/
abbrev positiveRat (value : Rat) (positive : 0 < value) : PosRat := ⟨value, positive⟩

/-- The literal `n` in core's `ToExpr Rat` spelling is at most one when `n` is.
The statement has exactly that shape so that a reflected interval proof checks
by instantiation. -/
@[trust_claim] theorem literal_le_one (n : Nat) (bounded : n ≤ 1) : (OfNat.ofNat n : Rat) ≤ 1 := by
  show (n : Rat) ≤ ((1 : Nat) : Rat)
  exact Rat.natCast_le_natCast.mpr bounded

/-- The fraction `n / d` in core's `ToExpr Rat` spelling is at most one when
`n ≤ d`. The statement has exactly that shape so that a reflected interval proof
checks by instantiation. -/
@[trust_claim] theorem fraction_le_one (n d : Nat) (bounded : n ≤ d) :
    (OfNat.ofNat n : Rat) / (OfNat.ofNat d : Rat) ≤ 1 := by
  show (n : Rat) / (d : Rat) ≤ 1
  rw [Rat.div_def]
  rcases Nat.eq_zero_or_pos d with zero | positive
  · subst zero; simp; decide
  · have inverse : (0 : Rat) ≤ (d : Rat)⁻¹ :=
      Rat.le_of_lt (Rat.inv_pos.mpr (by exact_mod_cast positive))
    have scaled := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bounded) inverse
    rwa [Rat.mul_inv_cancel _ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp positive))] at scaled

/-- `n ≤ m` for numerals, proved by `Nat.ble`, which the kernel evaluates on its
binary numerals. -/
private def natLe (n m : Nat) : Expr :=
  mkApp3 (.const ``Nat.le_of_ble_eq_true []) (mkRawNatLit n) (mkRawNatLit m)
    (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true []))

/-- The proof that a nonnegative rational, as `ToExpr Rat` spells it, is
nonnegative. -/
private def nonnegProof (value : Rat) : Expr :=
  let numerator := mkRawNatLit value.num.toNat
  if value.den == 1 then mkApp (.const ``literal_nonneg []) numerator
  else mkApp2 (.const ``fraction_nonneg []) numerator (mkRawNatLit value.den)

instance : ToExpr NNRat where
  toTypeExpr := .const ``NNRat []
  toExpr q := mkApp2 (.const ``NNRat.mk []) (toExpr q.val) (nonnegProof q.val)

/-- The proof that a positive rational, as `ToExpr Rat` spells it, is positive. -/
private def positiveProof (value : Rat) : Expr :=
  let numerator := value.num.toNat
  if value.den == 1 then
    mkApp2 (.const ``literal_pos []) (mkRawNatLit numerator) (natLe 1 numerator)
  else
    mkApp4 (.const ``fraction_pos []) (mkRawNatLit numerator) (mkRawNatLit value.den)
      (natLe 1 numerator) (natLe 1 value.den)

instance : ToExpr PosRat where
  toTypeExpr := .const ``PosRat []
  toExpr q := mkApp2 (.const ``positiveRat []) (toExpr q.val) (positiveProof q.val)

instance : ToExpr IntervalLiteral where
  toTypeExpr := .const ``IntervalLiteral []
  toExpr literal :=
    let value := literal.value.val
    let numerator := value.num.toNat
    let bounded :=
      if value.den == 1 then
        mkApp2 (.const ``literal_le_one []) (mkRawNatLit numerator) (natLe numerator 1)
      else
        mkApp3 (.const ``fraction_le_one []) (mkRawNatLit numerator) (mkRawNatLit value.den)
          (natLe numerator value.den)
    mkApp2 (.const ``IntervalLiteral.mk []) (toExpr literal.value) bounded

deriving instance ToExpr for Grade
deriving instance ToExpr for Ty
deriving instance ToExpr for Judgment
deriving instance ToExpr for Reduction
deriving instance ToExpr for RealFunction
/-- The categorical row carries its `NeZero` proof, which `ToExpr` cannot
derive. A positive count `n + 1` reflects with the instance `Nat.instNeZeroSucc`. -/
instance : ToExpr Prim where
  toExpr
    | .uniform => mkConst ``Prim.uniform
    | .categorical count _ positive =>
        mkApp3 (mkConst ``Prim.categorical) (toExpr count)
          (mkApp (mkConst ``Nat.instNeZeroSucc) (toExpr (count - 1))) (toExpr positive)
  toTypeExpr := mkConst ``Prim
deriving instance ToExpr for Numeric
deriving instance ToExpr for NullaryOp
deriving instance ToExpr for UnaryOp
deriving instance ToExpr for BinaryOp
deriving instance ToExpr for IndexArith
deriving instance ToExpr for Countable
deriving instance ToExpr for Key
deriving instance ToExpr for Var
deriving instance ToExpr for LiteralType
deriving instance ToExpr for LiteralForm

/-- An index, coordinate by coordinate. -/
def indexExpr : (shape : Shape) → Shape.Index shape → Expr
  | [], _ => mkConst ``Unit.unit
  | extent :: rest, index =>
    mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkApp (mkConst ``Fin) (toExpr extent))
      (mkApp (mkConst ``Shape.Index) (toExpr rest)) (toExpr index.1) (indexExpr rest index.2)

/-- A list literal of `Expr`s of one type. -/
def listExpr (type : Expr) (entries : List Expr) : Expr :=
  entries.foldr (mkApp3 (mkConst ``List.cons [Level.zero]) type)
    (mkApp (mkConst ``List.nil [Level.zero]) type)

/-- A curried tensor as nested rows, given each entry's type and `Expr`. -/
def curriedExpr {entry : Type} (entryType : Expr) (entryExpr : entry → Expr) :
    (shape : Shape) → Shape.Curried shape entry → Expr
  | [], value => entryExpr value
  | extent :: rest, tensor =>
    let rowType := mkApp2 (mkConst ``Shape.Curried) (toExpr rest) entryType
    mkApp2 (mkConst ``Shape.row) rowType (listExpr rowType ((List.finRange extent).map
      fun coordinate => curriedExpr entryType entryExpr rest (tensor coordinate)))

/-- The type of a literal type's carrier. -/
def carrierTypeExpr {ty : Ty} (kind : LiteralType ty) : Expr :=
  mkApp2 (mkConst ``LiteralType.Carrier) (toExpr ty) (toExpr kind)

/-- A literal's carrier value. A tensor is rebuilt row by row with `Shape.row`,
so a literal that a computation produced still reflects as a closed term. -/
def literalExpr : {ty : Ty} → (kind : LiteralType ty) → kind.Carrier → Expr
  | _, .bool, value => toExpr value
  | _, .nat, value => toExpr value
  | _, .real, value => toExpr value
  | _, .nnreal, value => toExpr value
  | _, .positive, value => toExpr value
  | _, .unitInterval, value => toExpr value
  | _, .index shape, value => indexExpr shape value
  | _, .product left right, value =>
    mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (carrierTypeExpr left)
      (carrierTypeExpr right) (literalExpr left value.1) (literalExpr right value.2)
  | _, .tensor shape element, value =>
    curriedExpr (carrierTypeExpr element) (literalExpr element) shape value

instance {ty : Ty} (kind : LiteralType ty) : ToExpr kind.Carrier where
  toExpr := literalExpr kind
  toTypeExpr := carrierTypeExpr kind

deriving instance ToExpr for Phrase

end RePPL.Ch.Surface
