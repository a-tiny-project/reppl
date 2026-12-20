module
import Lean.Meta.Basic

public import RePPL.Ch.Surface.Reflect
public meta import RePPL.Ch.Surface.Reflect

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Ch.Surface.Leaf

open Lean Meta

def realType (domain : Syntax.Type.Domain) : Expr :=
  mkApp (mkConst ``Syntax.Type.Ty.real) (toExpr domain)

def realDomain? (ty : Expr) : Option Syntax.Type.Domain := do
  let (``Syntax.Type.Ty.real, #[domain]) := ty.getAppFnArgs | none
  match domain.constName? with
  | some ``Syntax.Type.Domain.all => some .all
  | some ``Syntax.Type.Domain.nonneg => some .nonneg
  | some ``Syntax.Type.Domain.positive => some .positive
  | some ``Syntax.Type.Domain.nonzero => some .nonzero
  | some ``Syntax.Type.Domain.aboveMinusOne => some .aboveMinusOne
  | some ``Syntax.Type.Domain.unitInterval => some .unitInterval
  | _ => none

def hasDomain (ty : Expr) (domain : Syntax.Type.Domain) : Bool := realDomain? ty == some domain

def comparisonDomain? (ty : Expr) : Option Syntax.Type.Domain := do
  let domain ← realDomain? ty
  guard (domain == .all || domain == .nonneg || domain == .unitInterval)
  return domain

def domainDescription : Syntax.Type.Domain → String
  | .all => "the rationals"
  | .nonneg => "the rationals at least 0"
  | .positive => "the rationals above 0"
  | .nonzero => "every rational but 0"
  | .aboveMinusOne => "the rationals above -1"
  | .unitInterval => "the rationals from 0 to 1"

structure LiteralLeaf where
  ty : Expr
  form : Expr
  carrier : Expr

def realDomains : List Syntax.Type.Domain :=
  [.all, .nonneg, .positive, .nonzero, .aboveMinusOne, .unitInterval]

def literalLeaves : List LiteralLeaf :=
  [{ ty := mkConst ``Syntax.Type.Ty.bool,
     form := mkApp (mkConst ``Syntax.Core.LiteralForm.bool)
       (mkConst ``Syntax.Core.LiteralPlace.top),
     carrier := mkConst ``Bool },
      { ty := mkConst ``Syntax.Type.Ty.nat,
        form := mkApp (mkConst ``Syntax.Core.LiteralForm.nat)
          (mkConst ``Syntax.Core.LiteralPlace.top),
        carrier := mkConst ``Nat },
      { ty := mkConst ``Syntax.Type.Ty.atom,
        form := mkConst ``Syntax.Core.LiteralForm.atom,
        carrier := mkConst ``String }] ++
    (realDomains.map fun domain =>
      { ty := realType domain,
        form := mkApp2 (mkConst ``Syntax.Core.LiteralForm.real)
          (mkConst ``Syntax.Core.LiteralPlace.top) (toExpr domain),
        carrier := mkApp (mkConst ``Syntax.Type.Domain.RatIn) (toExpr domain) })

def realLeaf (domain : Expr) : LiteralLeaf :=
  { ty := mkApp (mkConst ``Syntax.Type.Ty.real) domain,
    form := mkApp2 (mkConst ``Syntax.Core.LiteralForm.real)
      (mkConst ``Syntax.Core.LiteralPlace.top) domain,
    carrier := mkApp (mkConst ``Syntax.Type.Domain.RatIn) domain }

def leafOfTy? (ty : Expr) : Option LiteralLeaf :=
  match literalLeaves.find? (·.ty == ty) with
  | some leaf => some leaf
  | none =>
      match ty.getAppFnArgs with
      | (``Syntax.Type.Ty.real, #[domain]) =>
          if domain.hasExprMVar then none else some (realLeaf domain)
      | _ => none

def leafOfCarrier? (type : Expr) : MetaM (Option LiteralLeaf) := do
  if let some leaf ← literalLeaves.findM? fun leaf => withReducible (isDefEq type leaf.carrier) then
    return some leaf
  if let (``Syntax.Type.Domain.RatIn, #[domain]) := type.getAppFnArgs then
    unless domain.hasExprMVar do return some (realLeaf domain)
  match (← whnfR type).getAppFnArgs with
  | (``Subtype, #[_, pred]) =>
      let .lam _ _ body _ := pred | return none
      let (``Eq, #[_, lhs, rhs]) := body.getAppFnArgs | return none
      unless rhs.isConstOf ``Bool.true do return none
      let (``Syntax.Type.Domain.HoldsRat, #[domain, arg]) := lhs.getAppFnArgs | return none
      unless arg == .bvar 0 do return none
      if domain.hasExprMVar then return none
      return some (realLeaf domain)
  | _ => return none

def literalFormAt (form : Expr) (place : Syntax.Core.LiteralPlace) : Expr :=
  let args := form.getAppArgs
  match form.getAppFn.constName? with
  | some ``Syntax.Core.LiteralForm.atom => form
  | _ => mkAppN form.getAppFn (args.set! 0 (toExpr place))

end RePPL.Ch.Surface.Leaf
