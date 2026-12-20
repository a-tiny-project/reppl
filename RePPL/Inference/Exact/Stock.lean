module

public import RePPL.Ch.Carrier.Stock
public import RePPL.Ch.Surface
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Exact.Stock

open Lean Elab Term Meta Tactic

/-- Expose component records without expanding finite product or list folds. -/
def exposeFields (measure : Expr) : MetaM Expr :=
  Meta.transform measure (pre := fun expression => do
      let opaqueFold (value : Expr) : Bool := match value.getAppFn with
        | .const name _ =>
            [``RePPL.Ch.Carrier.Stock.Discrete.MeasureData.finPower,
                ``RePPL.Ch.Carrier.Stock.Discrete.MeasureData.tensor,
                ``RePPL.Ch.Carrier.Stock.Discrete.MeasureData.listLength].contains
              name
        | _ => false
      if let .proj name _ value := expression then
        if name == ``RePPL.Ch.Carrier.Stock.Discrete.MeasureData ||
            name == ``RePPL.Ch.Carrier.Stock.Reference then
          if !opaqueFold value then
            if let some field ← reduceProj? expression then return .visit field
      if let some field ← reduceProjOf? expression (fun name =>
          name == ``RePPL.Ch.Carrier.Stock.Discrete.MeasureData || name == ``RePPL.Ch.Carrier.Stock.Reference) then
        return .visit field
      return .continue)

/-- Keep an available coordinate-volume name when it is the same stock by definition. -/
def coordinateVolume (ty measure : Expr) : MetaM Expr := do
  let (``RePPL.Ch.Syntax.Type.Ty.tensor, #[shape, element]) := (← whnf ty).getAppFnArgs
    | return measure
  unless (← whnf element).isAppOf ``RePPL.Ch.Syntax.Type.Ty.real do return measure
  let (``List.cons, #[_, extent, tail]) := (← whnf shape).getAppFnArgs
    | return measure
  unless (← whnf tail).isAppOfArity ``List.nil 1 do return measure
  -- The vector module imports this helper through Plan, so its name is read
  -- only when that module is present. Selection still comes from the stock.
  let volumeName := `RePPL.Inference.Density.Densities.Vmap.vectorVolume
  unless (← getEnv).contains volumeName do return measure
  let volume ← mkAppM volumeName #[extent]
  let candidate ← mkAppM `Probability.Measure.InvariantVolume.measure #[volume]
  if ← withoutModifyingState (withTransparency .default (isDefEq measure candidate)) then
    return candidate
  return measure

/-- Read the result data type before requesting any fallback carrier evidence. -/
def reference (source ty : Expr) : MetaM Expr := do
  let selected ← whnf (← mkAppM ``RePPL.Ch.Carrier.Stock.infer #[ty])
  let (``Option.some, #[_, data]) := selected.getAppFnArgs
    | throwError "density: no stock reference for result type `{← RePPL.Ch.Surface.Core.ppTy ty}`"
  -- Expose the selected record so a scalar stock is its existing measure
  -- at the reducer's usual transparency, rather than an opaque selector.
  let result ← whnf (← mkAppM ``RePPL.Ch.Carrier.Stock.Reference.result #[data])
  let carrier ← mkAppM ``RePPL.Ch.Syntax.FirstOrder.space #[result]
  let stock ← whnf (← mkAppM ``RePPL.Ch.Carrier.Stock.Reference.stock #[data])
  let measure ← exposeFields (← withReducible
    (whnf (← mkAppM ``RePPL.Ch.Carrier.Stock.Discrete.MeasureData.measure #[stock])))
  let measure ← coordinateVolume ty measure
  -- Preserve the Church carrier so existing template instances match it.
  mkAppOptM ``Probability.Measure.Kernel.const #[none, none, some carrier, some source, some measure]

syntax (name := stockReferenceDefault) "stock_reference" : tactic

@[tactic stockReferenceDefault] meta def defaultReference : Tactic := fun _ => do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeTypeAnnotations
  let (``Probability.Measure.Kernel, #[_, _, source, carrier]) := target.getAppFnArgs
    | throwError "a stock reference default expects a kernel goal"
  let (``RePPL.Ch.Syntax.FirstOrder.space, #[ty, _]) := carrier.getAppFnArgs
    | throwError "a stock reference default expects a first-order result carrier"
  let chosen ← reference source ty
  goal.assign chosen
  replaceMainGoal []

end RePPL.Inference.Exact.Stock

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
