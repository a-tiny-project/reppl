module
public import Lean.Meta.RecExt
public import Lean.Meta.WHNF

public import RePPL.Ch.Registry.Spelling
public import RePPL.Ch.Surface.Derived.Basic
meta import RePPL.Ch.Registry.Spelling
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.MetavarContext
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.MetavarContext
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Surface.Program.View

open Lean Meta

structure ProgramView where
  source : Expr
  program : Expr
  equation : Expr
  expansions : Array Name := #[]
  attempts : Nat := 0
  exhausted : Bool := false

namespace ProgramView

partial def headForm (program : Expr) : Expr :=
  let program := program.consumeMData
  match program with
  | .letE _ _ value body _ => headForm (body.instantiate1 value)
  | _ =>
    if program.isHeadBetaTarget (useZeta := true) then
      headForm (program.getAppFn.betaRev program.getAppRevArgs (useZeta := true))
    else program

def definitionEquation? (program : Expr) (sourceDefinitions : Bool := false) :
    MetaM (Option (Expr × Expr)) := do
  let program := headForm (← instantiateMVars program)
  let .const head levels := program.getAppFn | return none
  if Registry.Spelling.registeredProgram (← getEnv) head then
    return ← Registry.Spelling.programEquation? program
  let .defnInfo info ← getConstInfo head | return none
  unless ← isReducible head do
    unless sourceDefinitions && !(← isIrreducible head) && !(← isRecursiveDefinition head) do
      return none
    let (``Syntax.Core.Phrase, #[_, judgment]) := (← whnfR (← inferType program)).getAppFnArgs
      | return none
    unless (← whnfR judgment).isAppOf ``Syntax.Core.Judgment.code do return none
  let right := (info.value.instantiateLevelParams info.levelParams levels).beta program.getAppArgs
  return some (right, ← mkExpectedTypeHint (← mkEqRefl program) (← mkEq program right))

def projectionEquation? (program : Expr) : MetaM (Option (Expr × Expr)) := do
  let program := headForm (← instantiateMVars program)
  let .const head _ := program.getAppFn | return none
  let some info ← getProjectionFnInfo? head | return none
  let arguments := program.getAppArgs
  let some structure_ := arguments[info.numParams]? | return none
  let (``Syntax.Core.Phrase, #[_, judgment]) := (← whnfR (← inferType program)).getAppFnArgs
    | return none
  unless (← whnfR judgment).isAppOf ``Syntax.Core.Judgment.code do return none
  let some field ← Meta.project? structure_ info.i | return none
  let right := (mkAppN field (arguments.extract (info.numParams + 1) arguments.size)).headBeta
  return some (right, ← mkExpectedTypeHint (← mkEqRefl program) (← mkEq program right))

def expand? (program : Expr) (budget : Nat) (definitionalOnly : Bool := false)
    (sourceDefinitions : Bool := false) : MetaM (Option (Expr × Expr × Name) × Nat) := do
  if budget == 0 then return (none, 0)
  let program := headForm (← instantiateMVars program)
  let some head := program.getAppFn.constName? | return (none, budget)
  if sourceDefinitions then
    if let some (right, equation) ← projectionEquation? program then
      return (some (right, equation, head), budget - 1)
  if let some (right, equation) ← definitionEquation? program then
    return (some (right, equation, head), budget - 1)
  let mut remaining := budget
  for spelling in Registry.Spelling.spellingsAt (← getEnv) head do
    if remaining == 0 then return (none, 0)
    remaining := remaining - 1
    if definitionalOnly && !(← Registry.Spelling.spellingDefinitional spelling) then continue
    if let some (right, equation) ← Registry.Spelling.spellingEquation? spelling program then
      unless right == program do
        return (some (right, equation, spelling), remaining)
  if sourceDefinitions && remaining > 0 then
    if let some (right, equation) ← definitionEquation? program true then
      return (some (right, equation, head), remaining - 1)
  return (none, remaining)

def read (fuel : Nat) (source : Expr) (stop : Expr → MetaM Bool) (definitionalOnly : Bool := false)
    (sourceDefinitions : Bool := false) : MetaM ProgramView := do
  let source ← instantiateMVars source
  go fuel fuel { source, program := source, equation := ← mkEqRefl source } {}
where
  go (fuel budget : Nat) (view : ProgramView) (seen : Std.HashSet Expr) : MetaM ProgramView := do
    let current := headForm view.program
    if ← stop current then return { view with program := current }
    match fuel, budget with
    | 0, _ | _, 0 => return { view with exhausted := true }
    | fuel + 1, budget + 1 =>
      if seen.contains current then return view
      let (step, remaining) ← expand? current (budget + 1) definitionalOnly sourceDefinitions
      let view := { view with attempts := view.attempts + (budget + 1 - remaining) }
      let some (right, equation, name) := step
        | return { view with exhausted := remaining == 0 }
      let equation ← mkEqTrans view.equation equation
      let next := { view with
        program := right
        equation := equation
        expansions := view.expansions.push name }
      go fuel remaining next (seen.insert current)

def condition (fuel : Nat) (source : Expr) (stop : Expr → MetaM Bool := fun _ => pure false)
    (sourceDefinitions : Bool := false) : MetaM ProgramView := do
  let view ← read fuel source (fun program => do
      if program.isAppOf ``Syntax.Core.Code.condition ||
          program.isAppOf ``Syntax.Core.Phrase.bind then
        return true
      if program.isAppOf ``Syntax.Core.Code.bind then return false
      stop program) (sourceDefinitions := sourceDefinitions)
  if view.exhausted || view.program.isAppOf ``Syntax.Core.Code.condition then return view
  unless view.program.isAppOf ``Syntax.Core.Phrase.bind do return view
  let type ← whnfR (← inferType view.program)
  let (``Syntax.Core.Phrase, #[context, judgment]) := type.getAppFnArgs | return view
  let (``Syntax.Core.Judgment.code, #[_, result]) := (← whnfR judgment).getAppFnArgs | return view
  withNewMCtxDepth do
    let prior ← mkFreshExprMVar (← mkAppM ``Syntax.Core.Code #[context, mkConst ``Syntax.Type.Grade.prob, result])
    let likelihood ← mkFreshExprMVar (← mkAppM ``Syntax.Core.Val #[← mkAppM ``List.cons #[result, context],
      mkApp (mkConst ``Syntax.Type.Ty.real) (mkConst ``Syntax.Type.Domain.nonneg)])
    let conditioned ← mkAppM ``Syntax.Core.Code.condition #[prior, likelihood]
    let some (expansion, _) ← Registry.Spelling.spellingEquation? ``Syntax.Core.Code.condition conditioned | return view
    unless ← withReducible (isDefEq view.program expansion) do return view
    let conditioned ← instantiateMVars conditioned
    let same ← mkExpectedTypeHint (← mkEqRefl view.program) (← mkEq view.program conditioned)
    return { view with
      program := conditioned
      equation := ← mkEqTrans view.equation same }

end ProgramView

end RePPL.Ch.Surface.Program.View

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
