import Lean
import RePPL.Ch.Stock
import RePPL.Ch.Surface

set_option autoImplicit false

namespace RePPL.Ag.Continuous.StockElab

open Lean Elab Term Meta Tactic

/-- Expose component records without expanding finite product or list folds. -/
def exposeFields (measure : Expr) : MetaM Expr :=
  Meta.transform measure (pre := fun expression => do
    let opaqueFold (value : Expr) : Bool :=
      match value.getAppFn with
      | .const name _ => [``RePPL.Ch.Stock.MeasureData.finPower,
          ``RePPL.Ch.Stock.MeasureData.tensor, ``RePPL.Ch.Stock.MeasureData.listLength].contains name
      | _ => false
    if let .proj name _ value := expression then
      if name == ``RePPL.Ch.Stock.MeasureData || name == ``RePPL.Ch.Stock.Reference then
        if !opaqueFold value then
          if let some field ← reduceProj? expression then return .visit field
    if let some field ← reduceProjOf? expression (fun name =>
        name == ``RePPL.Ch.Stock.MeasureData || name == ``RePPL.Ch.Stock.Reference) then
      return .visit field
    return .continue)

/-- Keep an available coordinate-volume name when it is the same stock by definition. -/
def coordinateVolume (ty measure : Expr) : MetaM Expr := do
  let (``RePPL.Ch.Ty.tensor, #[shape, element]) := (← whnf ty).getAppFnArgs
    | return measure
  unless (← whnf element).isConstOf ``RePPL.Ch.Ty.real do return measure
  let (``List.cons, #[_, extent, tail]) := (← whnf shape).getAppFnArgs
    | return measure
  unless (← whnf tail).isAppOfArity ``List.nil 1 do return measure
  -- The vector module imports this helper through Plan, so its name is read
  -- only when that module is present. Selection still comes from the stock.
  let volumeName := `RePPL.Ag.Continuous.vectorVolume
  unless (← getEnv).contains volumeName do return measure
  let volume ← mkAppM volumeName #[extent]
  let candidate ← mkAppM `Problib.Measure.InvariantVolume.measure #[volume]
  if ← withoutModifyingState (withTransparency .default (isDefEq measure candidate)) then
    return candidate
  return measure

/-- Read the result data type before requesting any fallback carrier evidence. -/
def reference (source ty : Expr) : MetaM Expr := do
  let selected ← whnf (← mkAppM ``RePPL.Ch.Stock.infer #[ty])
  let (``Option.some, #[_, data]) := selected.getAppFnArgs
    | throwError "density: no stock reference for result type `{← PrettyPrinter.ppTerm (← RePPL.Ch.Surface.typeTerm ty)}`"
  -- Expose the selected record so a scalar stock is its existing measure
  -- at the reducer's usual transparency, rather than an opaque selector.
  let result ← whnf (← mkAppM ``RePPL.Ch.Stock.Reference.result #[data])
  let carrier ← mkAppM ``RePPL.Ch.Semantics.FirstOrder.space #[result]
  let stock ← whnf (← mkAppM ``RePPL.Ch.Stock.Reference.stock #[data])
  let measure ← exposeFields (← withReducible
    (whnf (← mkAppM ``RePPL.Ch.Stock.MeasureData.measure #[stock])))
  let measure ← coordinateVolume ty measure
  -- Preserve the Church carrier so existing template instances match it.
  mkAppOptM ``Problib.Measure.Kernel.const #[none, none, some carrier, some source, some measure]

syntax (name := stockReferenceDefault) "stock_reference" : tactic

@[tactic stockReferenceDefault] def defaultReference : Tactic := fun _ => do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeTypeAnnotations
  let (``Problib.Measure.Kernel, #[_, _, source, carrier]) := target.getAppFnArgs
    | throwError "a stock reference default expects a kernel goal"
  let (``RePPL.Ch.Semantics.FirstOrder.space, #[ty, _]) := carrier.getAppFnArgs
    | throwError "a stock reference default expects a first-order result carrier"
  let chosen ← reference source ty
  goal.assign chosen
  replaceMainGoal []

end RePPL.Ag.Continuous.StockElab
