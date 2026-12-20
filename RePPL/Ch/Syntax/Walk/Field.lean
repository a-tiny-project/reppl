module

public import RePPL.Ch.Syntax.Core
meta import RePPL.Ch.Syntax.Walk.Step
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Eqns
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Eqns
import all Lean.Meta.ForEachExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ForEachExpr
import all Lean.Meta.WHNF
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.WHNF
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

namespace RePPL.Ch.Syntax.Walk.Field

open Lean Meta

meta structure FieldReading where
  name : Name
  field : Name
  fieldParams : Nat
  place : Array (Bool × Nat)
  stepArity : Nat
  trailing : Nat

meta def readFieldReading (step name : Name) : MetaM FieldReading := do
  let info ← getConstInfoDefn name
  lambdaTelescope info.value fun xs body => do
    let some field := (← getEnv).getProjectionFnInfo? body.getAppFn.constName!
      | throwError "{name} is not a field of a step"
    let args := body.getAppArgs
    let self := args[field.numParams]!
    unless self.isAppOf step do throwError "{name} does not read {step}"
    let inStep := self.getAppArgs
    let trailing := args.extract (field.numParams + 1) args.size
    let place ← xs.mapM fun x => do
      if let some index := inStep.findIdx? (· == x) then return (true, index)
      if let some index := trailing.findIdx? (· == x) then return (false, index)
      throwError "{name} drops its parameter {x}"
    return { name, field := body.getAppFn.constName!, fieldParams := field.numParams, place,
             stepArity := inStep.size, trailing := trailing.size }

meta def addFieldUnfolding (step : Name) (readings : Array Name) : MetaM Unit := do
  let table ← readings.mapM (readFieldReading step)
  let some stepUnfolding := (← getEnv).find? (mkSmartUnfoldingNameFor step)
    | throwError "{step} has no smart unfolding: run addFoldUnfolding first"
  let refold (expr : Expr) : Expr := expr.replace fun sub => Id.run do
    let .const head _ := sub.getAppFn | return none
    let some reader := table.find? (·.field == head) | return none
    let args := sub.getAppArgs
    unless args.size == reader.fieldParams + 1 + reader.trailing do return none
    let self := args[reader.fieldParams]!
    unless self.isAppOf step && self.getAppNumArgs == reader.stepArity do return none
    let inStep := self.getAppArgs
    let trailing := args.extract (reader.fieldParams + 1) args.size
    return some <| mkAppN (mkConst reader.name self.getAppFn.constLevels!)
      (reader.place.map fun (fromStep, index) =>
        if fromStep then inStep[index]! else trailing[index]!)
  for reader in table do
    let info ← getConstInfoDefn reader.name
    let exposed := match ((← getEnv).setExporting true).find? reader.name with
      | some (.defnInfo _) => true
      | _ => false
    let value ← lambdaTelescope info.value fun xs body => do
      let args := body.getAppArgs
      let self := args[reader.fieldParams]!
      let trailing := args.extract (reader.fieldParams + 1) args.size
      let opened := stepUnfolding.instantiateValueLevelParams! self.getAppFn.constLevels!
        |>.beta self.getAppArgs
      let .mdata data matched := opened | throwError "{step}'s unfolding has no match marker"
      let some matcher ← getMatcherInfo? matched.getAppFn.constName!
        | throwError "{step}'s unfolding has no matcher"
      let matcherArgs := matched.getAppArgs
      let some fieldIndex :=
          (getStructureFields (← getEnv) (reader.field.getPrefix)).findIdx?
            (fun name => reader.field.getPrefix ++ name == reader.field)
        | throwError "no field {reader.field}"
      let motivePos := matcher.getMotivePos
      let (motive, level) ← lambdaTelescope matcherArgs[motivePos]! fun vars _ => do
        let leading := self.getAppArgs.extract 0 (reader.stepArity - vars.size)
        let stepHere := mkAppN self.getAppFn (leading ++ vars)
        let readHere ← mkAppM reader.field #[stepHere]
        let fieldType ← inferType readHere
        let level ← getLevel fieldType
        return (← mkLambdaFVars vars
          (mkApp2 (mkConst ``id [mkLevelSucc level]) (mkSort level) fieldType), level)
      let firstAlt := matcher.getFirstAltPos
      let mut newArgs := matcherArgs.set! motivePos motive
      for offset in [:matcher.numAlts] do
        let alt := matcherArgs[firstAlt + offset]!
        let arity := matcher.altNumParams[offset]!
        let newAlt ← lambdaBoundedTelescope alt arity fun fields inner => do
          let (marker, arm) := match inner with
            | .mdata altData arm => (Expr.mdata altData, arm)
            | arm => (id, arm)
          let arm ← if (← isConstructorApp? arm).isSome then pure arm else whnfCore arm
          let fieldValue := arm.getAppArgs[reader.fieldParams + fieldIndex]!
          forallBoundedTelescope (← inferType fieldValue) (some reader.trailing) fun rest _ => do
            mkLambdaFVars (fields ++ rest) (marker (refold (fieldValue.beta rest)))
        newArgs := newArgs.set! (firstAlt + offset) newAlt
      let levels := match matcher.uElimPos? with
        | some position => matched.getAppFn.constLevels!.set position level
        | none => matched.getAppFn.constLevels!
      let head := mkConst matched.getAppFn.constName! levels
      mkLambdaFVars xs (.mdata data (mkAppN (mkAppN head newArgs) trailing))
    let declaration := Declaration.defnDecl
      { info with name := mkSmartUnfoldingNameFor reader.name, value }
    if exposed then withExporting <| addDecl declaration else addDecl declaration

end RePPL.Ch.Syntax.Walk.Field

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
