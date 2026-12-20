module

public import RePPL.Inference.Exact.Enumerate.Discrete
public meta import Lean.Meta.AppBuilder

public meta section

set_option autoImplicit false

namespace RePPL.Inference.Enumerate.Discrete

open Lean Meta

partial def _root_.RePPL.Inference.Exact.Enumerate.Discrete.read? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR ty).getAppFnArgs with
  | (``Ch.Syntax.Type.Ty.unit, _) => return some (mkConst ``Exact.Enumerate.Discrete.unit)
  | (``Ch.Syntax.Type.Ty.bool, _) => return some (mkConst ``Exact.Enumerate.Discrete.bool)
  | (``Ch.Syntax.Type.Ty.nat, _) => return some (mkConst ``Exact.Enumerate.Discrete.nat)
  | (``Ch.Syntax.Type.Ty.atom, _) => return some (mkConst ``Exact.Enumerate.Discrete.atom)
  | (``Ch.Syntax.Type.Ty.index, #[shape]) =>
      return some (mkApp (mkConst ``Exact.Enumerate.Discrete.index) shape)
  | (``Ch.Syntax.Type.Ty.product, #[left, right]) =>
      let some first ← read? left | return none
      let some second ← read? right | return none
      return some (← mkAppM ``Exact.Enumerate.Discrete.product #[first, second])
  | (``Ch.Syntax.Type.Ty.sum, #[left, right]) =>
      let some first ← read? left | return none
      let some second ← read? right | return none
      return some (← mkAppM ``Exact.Enumerate.Discrete.sum #[first, second])
  | _ => return none

end RePPL.Inference.Enumerate.Discrete
