module

public import RePPL.Inference.Core.Decompose.Precheck
public meta import RePPL.Inference.Core.Decompose.Precheck
import RePPL.Inference.Weighted.Request
import RePPL.Inference.Exact.Encoded.Law

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Precheck

open Exact.Encoded

meta def firstOrderInput (map : Lean.Expr) : Bool :=
  match map.consumeMData.getAppFnArgs with
  | (``lawEncoding, #[_, _, _, _, encode, _]) => encode.consumeMData.isAppOf ``Encoding.encode
  | _ => false

/-- A weighted rule at an arbitrary map can defer to its first-order rule when
the request supplies an encoding and the program binds first-order values. -/
meta def scoredBeyondFirstOrder : Core.Decompose.Registry.RequestPrecheck := fun request program => do
  match ← Core.Decompose.Precheck.scored program with
  | .refuse reason => return .refuse reason
  | .admit _ =>
    if let (``Exact.Law.weightedSamplerAt, #[_, _, map, _]) := request.consumeMData.getAppFnArgs then
      if firstOrderInput map then return ← Core.Decompose.Precheck.beyondFirstOrder program
    return .admit m!"the request does not expose a first-order encoding"

meta initialize Core.Decompose.Registry.registerRequestPrecheck ``scoredBeyondFirstOrder scoredBeyondFirstOrder

end RePPL.Inference.Weighted.Precheck
