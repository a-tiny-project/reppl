module
import Lean.Meta.Tactic.Simp.RegisterCommand
meta import Lean.Meta.Tactic.Simp.Attr

public import RePPL.Meta.ArmEquations
public meta import RePPL.Meta.ArmEquations
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Binders
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Binders
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Eqns
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Eqns
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.WHNF
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.WHNF
import all Lean.PrettyPrinter.Delaborator.FieldNotation
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.PrettyPrinter.Delaborator.FieldNotation
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Named constructor equations for the lowering proof.

These are ordinary theorems, separate from Lean's reserved equation names.
An equation states a leaf of one constructor arm,
using the structural equation metadata. Its proof is checked by the
kernel. The two mutual emitter families can therefore be read one arm at a
time, without asking Lean to generate either whole unfolding family.
-/

open Lean Meta Elab Command

namespace RePPL.Choir.Lower.Proof

register_simp_attr choir_emit

end RePPL.Choir.Lower.Proof

namespace RePPL.Choir.Lower.Proof

/-- The equation target at one constructor. Its nested indexed matches are
split below until each saved leaf holds by reflexivity or by contradiction
from its overlap hypotheses. The target itself is not assumed definitional.
The structural metadata and substitution use public Lean and ArmEquations
APIs; no reserved equation name is written. -/
meta def constructorTarget (declName ctorName : Name) : MetaM Expr := do
  let some eqnInfo := Structural.eqnInfoExt.find? (← getEnv) declName
    | throwError "choir_equations: {declName} is not structurally recursive"
  let info ← getConstInfoDefn declName
  let us := info.levelParams.map mkLevelParam
  lambdaTelescope eqnInfo.value fun xs body => do
    let some major := xs[eqnInfo.recArgPos]?
      | throwError "choir_equations: {declName} matches before binding its recursive argument"
    let majorType ← whnf (← inferType major)
    let .const indName indUs := majorType.getAppFn
      | throwError "choir_equations: argument {eqnInfo.recArgPos} of {declName} is not inductive"
    let ind ← getConstInfoInduct indName
    let params := majorType.getAppArgs[:ind.numParams].toArray
    let indices := majorType.getAppArgs[ind.numParams:].toArray
    unless indices.all (xs.contains ·) && indices.size == indices.toList.eraseDups.length do
      throwError "choir_equations: the indices of {declName}'s recursive argument are not distinct parameters"
    let ctor ← getConstInfoCtor ctorName
    let ctorType ← instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams indUs) params
    forallTelescope ctorType fun fields ctorResult => do
      let mut sources : Array Expr := #[major]
      let mut targets : Array Expr := #[mkAppN (mkAppN (mkConst ctorName indUs) params) fields]
      for index in indices, image in ctorResult.getAppArgs[ind.numParams:].toArray do
        let image := RePPL.Meta.ArmEquations.substitute sources targets image
        if image.isFVar && fields.contains image && !sources.contains image then
          sources := sources.push image
          targets := targets.push index
        else
          sources := sources.push index
          targets := targets.push image
      let mut moved := sources
      let mut kept : Array Expr := #[]
      let mut dependent : Array Expr := #[]
      for x in xs do
        if sources.contains x then continue
        let type ← instantiateMVars (← inferType x)
        if moved.any fun source => type.containsFVar source.fvarId! then
          moved := moved.push x
          dependent := dependent.push x
        else
          kept := kept.push x
      let binders := kept ++ fields.filter (!sources.contains ·) ++ dependent
      let mut lctx ← getLCtx
      for binder in xs ++ fields do
        let decl ← binder.fvarId!.getDecl
        lctx := lctx.modifyLocalDecl binder.fvarId! fun decl' =>
          (decl'.setType (RePPL.Meta.ArmEquations.substitute sources targets decl.type)).setBinderInfo .default
      withLCtx lctx (← getLocalInstances) do
        let lhs := RePPL.Meta.ArmEquations.substitute sources targets (mkAppN (mkConst declName us) xs)
        let .reduced arm ← reduceMatcher? (RePPL.Meta.ArmEquations.substitute sources targets body)
          | throwError "choir_equations: {declName}'s match does not reduce at {ctorName}"
        let rhs := RePPL.Meta.ArmEquations.eraseMData (← instantiateMVars arm)
        mkForallFVars binders (← mkEq lhs rhs)

/-- Split only the source matches that block reflexivity. Each leaf is a
separate ordinary equation, so a nested force does not require a whole-family
unfolding equation or a nondefinitional coarse equation. -/
meta partial def constructorLeaves (goal : MVarId) : MetaM (Array MVarId) := goal.withContext do
  if ← RePPL.Meta.ArmEquations.closesByRfl goal then return #[goal]
  let some (_, _, rhs) := (← goal.getType).eq?
    | throwError "choir_equations: constructor target is not an equality"
  let env ← getEnv
  if let some split := rhs.find? (RePPL.Meta.ArmEquations.splitsInto env) then
    let children ← Split.splitMatch goal split
    let mut leaves := #[]
    for child in children do
      leaves := leaves ++ (← constructorLeaves child)
    return leaves
  let hypotheses ← (← getLCtx).getFVarIds.mapM fun id => pure (mkFVar id)
  let hypotheses ← hypotheses.filterM fun value => do isProp (← inferType value)
  if ← hypotheses.anyM (RePPL.Meta.ArmEquations.refutes goal ·) then return #[goal]
  RePPL.Meta.ArmEquations.closeByCases goal hypotheses
    (← RePPL.Meta.ArmEquations.dependentsFirst (← RePPL.Meta.ArmEquations.inspected hypotheses))
  return #[goal]

meta def leafEquation (goal : MVarId) : MetaM (Expr × Expr) := goal.withContext do
  let type ← RePPL.Meta.ArmEquations.savedStatement goal
  let proof ← mkFreshExprSyntheticOpaqueMVar type
  let (fvars, target) ← proof.mvarId!.intros
  unless ← RePPL.Meta.ArmEquations.closesByRfl target do
    target.withContext do
      let hypotheses ← (fvars.map mkFVar).filterM fun value => do isProp (← inferType value)
      RePPL.Meta.ArmEquations.closeByCases target hypotheses
        (← RePPL.Meta.ArmEquations.dependentsFirst (← RePPL.Meta.ArmEquations.inspected hypotheses))
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwError "choir_equations: constructor leaf was not closed"
  return (type, proof)

elab "choir_equations " functions:ident+ " at " constructor:ident : command => do
  let constructorName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo constructor
  for function in functions do
    let functionName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo function
    let names ← liftTermElabM do
      let target ← constructorTarget functionName constructorName
      forallTelescope target fun _ equation => do
        let goal ← mkFreshExprSyntheticOpaqueMVar equation
        let leaves ← constructorLeaves goal.mvarId!
        let mut names := #[]
        for index in [:leaves.size] do
          let name := functionName ++ Name.mkSimple s!"constructor_{constructorName.getString!}_{index}"
          let (type, value) ← leafEquation leaves[index]!
          addDecl <| .thmDecl { name, levelParams := (← getConstInfo functionName).levelParams, type, value }
          names := names.push name
        return names
    for name in names do
      elabCommand (← `(attribute [choir_emit] $(mkIdent name)))

end RePPL.Choir.Lower.Proof

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
