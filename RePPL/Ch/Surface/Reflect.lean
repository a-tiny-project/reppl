module
public import Lean.ToExpr

import Lean.Elab.Deriving.ToExpr
public import RePPL.Ch.Syntax.Core
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Reflect

open Lean Probability.Discrete

def boolProof : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr true)

deriving instance ToExpr for Syntax.Type.Domain

instance (domain : Syntax.Type.Domain) : ToExpr (Syntax.Type.Domain.RatIn domain) where
  toExpr value :=
    let predicate := mkLambda `q BinderInfo.default (mkConst ``Rat)
      (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
        (mkApp2 (mkConst ``Syntax.Type.Domain.HoldsRat) (toExpr domain) (mkBVar 0)) (toExpr true))
    mkApp4 (mkConst ``Subtype.mk [1]) (mkConst ``Rat) predicate (toExpr value.val)
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr true))
  toTypeExpr := mkApp (mkConst ``Syntax.Type.Domain.RatIn) (toExpr domain)

def natLe (n m : Nat) : Expr :=
  mkApp3 (.const ``Nat.le_of_ble_eq_true []) (mkRawNatLit n) (mkRawNatLit m)
    (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true []))

deriving instance ToExpr for Syntax.Type.Grade
deriving instance ToExpr for Syntax.Type.Ty, Syntax.Type.Fields, Syntax.Type.FieldList
deriving instance ToExpr for Syntax.Core.Judgment
deriving instance ToExpr for Syntax.Core.RankType
deriving instance ToExpr for Syntax.Core.Reduction
deriving instance ToExpr for Syntax.Core.DotGeneralSpec
instance {ty : Syntax.Type.Ty} : ToExpr (Syntax.Core.ExecutionRequirement ty) where
  toExpr | .positiveTotal shape => mkApp (mkConst ``Syntax.Core.ExecutionRequirement.positiveTotal) (toExpr shape)
  toTypeExpr := mkApp (mkConst ``Syntax.Core.ExecutionRequirement) (toExpr ty)

instance : ToExpr Syntax.Core.Prim where
  toExpr | .uniform => mkConst ``Syntax.Core.Prim.uniform
         | .require (ty := ty) requirement =>
             mkApp2 (mkConst ``Syntax.Core.Prim.require) (toExpr ty) (toExpr requirement)
  toTypeExpr := mkConst ``Syntax.Core.Prim
def rowProof (domain : Syntax.Type.Domain) : Expr :=
  let value := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Syntax.Type.Domain) (toExpr domain)
  mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) (mkConst ``Syntax.Type.Domain)) value

instance {ty : Syntax.Type.Ty} : ToExpr (Syntax.Core.Numeric ty) where
  toExpr | .real domain _ => mkApp2 (mkConst ``Syntax.Core.Numeric.real) (toExpr domain) boolProof
  toTypeExpr := mkApp (mkConst ``Syntax.Core.Numeric) (toExpr ty)
deriving instance ToExpr for Syntax.Core.NullaryOp
instance {operand result : Syntax.Type.Ty} : ToExpr (Syntax.Core.UnaryOp operand result) where
  toExpr op :=
    match op with
    | .widen (d := d) (e := e) _ =>
        mkApp3 (mkConst ``Syntax.Core.UnaryOp.widen) (toExpr d) (toExpr e) boolProof
    | .sqrt (d := d) (r := r) _ =>
        mkApp3 (mkConst ``Syntax.Core.UnaryOp.sqrt) (toExpr d) (toExpr r) (rowProof r)
    | .classify d => mkApp (mkConst ``Syntax.Core.UnaryOp.classify) (toExpr d)
    | .clamp => mkConst ``Syntax.Core.UnaryOp.clamp
    | .exp => mkConst ``Syntax.Core.UnaryOp.exp
    | .log => mkConst ``Syntax.Core.UnaryOp.log
    | .log1p => mkConst ``Syntax.Core.UnaryOp.log1p
    | .natToReal => mkConst ``Syntax.Core.UnaryOp.natToReal
    | .natFloor => mkConst ``Syntax.Core.UnaryOp.natFloor
    | .neg => mkConst ``Syntax.Core.UnaryOp.neg
    | .lgamma => mkConst ``Syntax.Core.UnaryOp.lgamma
    | .sin => mkConst ``Syntax.Core.UnaryOp.sin
    | .cos => mkConst ``Syntax.Core.UnaryOp.cos
    | .atan => mkConst ``Syntax.Core.UnaryOp.atan
    | .normalCdf => mkConst ``Syntax.Core.UnaryOp.normalCdf
    | .logNormalCdf => mkConst ``Syntax.Core.UnaryOp.logNormalCdf
    | .tanh => mkConst ``Syntax.Core.UnaryOp.tanh
    | .logistic => mkConst ``Syntax.Core.UnaryOp.logistic
  toTypeExpr := mkApp2 (mkConst ``Syntax.Core.UnaryOp) (toExpr operand) (toExpr result)
instance {left right result : Syntax.Type.Ty} :
    ToExpr (Syntax.Core.BinaryOp left right result) where
  toExpr op :=
    match op with
    | .add (d := d) (e := e) (r := r) _ =>
        mkApp4 (mkConst ``Syntax.Core.BinaryOp.add) (toExpr d) (toExpr e) (toExpr r) (rowProof r)
    | .mul (d := d) (e := e) (r := r) _ =>
        mkApp4 (mkConst ``Syntax.Core.BinaryOp.mul) (toExpr d) (toExpr e) (toExpr r) (rowProof r)
    | .div (d := d) (e := e) (r := r) _ =>
        mkApp4 (mkConst ``Syntax.Core.BinaryOp.div) (toExpr d) (toExpr e) (toExpr r) (rowProof r)
    | .sub => mkConst ``Syntax.Core.BinaryOp.sub
    | .lt d => mkApp (mkConst ``Syntax.Core.BinaryOp.lt) (toExpr d)
    | .natEq => mkConst ``Syntax.Core.BinaryOp.natEq
    | .natAdd => mkConst ``Syntax.Core.BinaryOp.natAdd
    | .natSub => mkConst ``Syntax.Core.BinaryOp.natSub
    | .natMul => mkConst ``Syntax.Core.BinaryOp.natMul
    | .natDiv => mkConst ``Syntax.Core.BinaryOp.natDiv
    | .natMod => mkConst ``Syntax.Core.BinaryOp.natMod
    | .natLt => mkConst ``Syntax.Core.BinaryOp.natLt
  toTypeExpr := mkApp3 (mkConst ``Syntax.Core.BinaryOp) (toExpr left) (toExpr right) (toExpr result)
deriving instance ToExpr for Syntax.Core.IndexArith
deriving instance ToExpr for Syntax.Core.Key, Syntax.Core.KeyFields, Syntax.Core.KeyFieldList
deriving instance ToExpr for Syntax.Core.Var
deriving instance ToExpr for Syntax.Core.LiteralPlace
deriving instance ToExpr for Syntax.Core.LiteralForm

/-- An index, coordinate by coordinate. -/
def indexExpr : (shape : Syntax.Type.Shape) → Syntax.Type.Shape.Index shape → Expr
  | [], _ => mkConst ``Unit.unit
  | extent :: rest, index =>
      mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkApp (mkConst ``Fin) (toExpr extent))
        (mkApp (mkConst ``Syntax.Type.Shape.Index) (toExpr rest)) (toExpr index.1)
        (indexExpr rest index.2)

/-- A list literal of `Expr`s of one type. -/
def listExpr (type : Expr) (entries : List Expr) : Expr :=
  let entries := entries.toArray
  build (entries.size.log2 - 2) entries.toSubarray
where
  build : Nat → Subarray Expr → Expr
    | 0, entries =>
        entries.foldr (mkApp3 (mkConst ``List.cons [.zero]) type)
          (mkApp (mkConst ``List.nil [.zero]) type)
    | levels + 1, entries =>
        let middle := entries.size / 2
        mkApp3 (mkConst ``List.append [.zero]) type (build levels (entries.take middle))
          (build levels (entries.drop middle))

/-- A curried tensor as nested rows, given each entry's type and `Expr`. -/
def curriedExpr {entry : Type} (entryType : Expr) (entryExpr : entry → Expr) :
    (shape : Syntax.Type.Shape) → Syntax.Type.Shape.Curried shape entry → Expr
  | [], value => entryExpr value
  | extent :: rest, tensor =>
      let rowType := mkApp2 (mkConst ``Syntax.Type.Shape.Curried) (toExpr rest) entryType
      mkApp2 (mkConst ``Syntax.Type.Shape.row) rowType
        (listExpr rowType
          ((List.finRange extent).map fun coordinate =>
            curriedExpr entryType entryExpr rest (tensor coordinate)))

def carrierTypeExpr {place : Syntax.Core.LiteralPlace} {ty : Syntax.Type.Ty}
    (form : Syntax.Core.LiteralForm place ty) : Expr :=
  mkApp3 (mkConst ``Syntax.Core.LiteralForm.Carrier) (toExpr place) (toExpr ty) (toExpr form)

def literalExpr :
    {place : Syntax.Core.LiteralPlace} →
      {ty : Syntax.Type.Ty} →
      (form : Syntax.Core.LiteralForm place ty) →
      form.Carrier →
      Expr
  | _, _, .bool, value => toExpr value
  | _, _, .nat, value => toExpr value
  | _, _, .real domain, value => @toExpr (Syntax.Type.Domain.RatIn domain) _ value
  | _, _, .index shape, value => indexExpr shape value
  | _, _, .atom, value => toExpr value
  | _, _, .product left right, value =>
      mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (carrierTypeExpr left)
        (carrierTypeExpr right) (literalExpr left value.1) (literalExpr right value.2)
  | _, _, .tensor shape element, value =>
      curriedExpr (carrierTypeExpr element) (literalExpr element) shape value

instance {place : Syntax.Core.LiteralPlace} {ty : Syntax.Type.Ty}
    (form : Syntax.Core.LiteralForm place ty) : ToExpr form.Carrier where
  toExpr := literalExpr form
  toTypeExpr := carrierTypeExpr form

instance {left right : Syntax.Type.Ty} : ToExpr (PLift (left = right)) where
  toExpr _ := mkApp2 (mkConst ``PLift.up [Level.zero])
    (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Syntax.Type.Ty) (toExpr left)
      (toExpr right))
    (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Syntax.Type.Ty) (toExpr left))
  toTypeExpr := mkApp (mkConst ``PLift [Level.zero])
    (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) (mkConst ``Syntax.Type.Ty) (toExpr left)
      (toExpr right))

instance {spec : Syntax.Core.DotGeneralSpec} {lhsShape rhsShape outShape : Syntax.Type.Shape} :
    ToExpr (PLift (spec.outputShape? lhsShape rhsShape = some outShape)) where
  toExpr _ :=
    let optShape := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Syntax.Type.Shape)
    let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Syntax.Type.Shape)
      (toExpr outShape)
    let lhs := mkApp3 (mkConst ``Syntax.Core.DotGeneralSpec.outputShape?) (toExpr spec)
      (toExpr lhsShape) (toExpr rhsShape)
    mkApp2 (mkConst ``PLift.up [Level.zero])
      (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) optShape lhs rhs)
      (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) optShape rhs)
  toTypeExpr :=
    let optShape := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Syntax.Type.Shape)
    let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Syntax.Type.Shape)
      (toExpr outShape)
    let lhs := mkApp3 (mkConst ``Syntax.Core.DotGeneralSpec.outputShape?) (toExpr spec)
      (toExpr lhsShape) (toExpr rhsShape)
    mkApp (mkConst ``PLift [Level.zero])
      (mkApp3 (mkConst ``Eq [Level.succ Level.zero]) optShape lhs rhs)

deriving instance ToExpr for Syntax.Core.Phrase

end RePPL.Ch.Surface.Reflect

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
