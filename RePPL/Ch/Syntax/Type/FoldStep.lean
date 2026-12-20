module
public meta import Lean.Meta.WHNF
public meta import Std.Do.Triple.SpecLemmas
public meta import Lean.Meta.Tactic.Simp.Types
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Eqns
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Eqns
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.WHNF
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.WHNF
meta import RePPL.Meta.CoreSpecialization
-- import-all: end


@[expose] public section

namespace RePPL.Ch.Syntax.Type.FoldStep

open Lean Meta

meta def addTyFoldUnfolding (ty fields list : Name) (walkImplPrefix : Name) : MetaM Unit := do
  let impls :=
    #[walkImplPrefix ++ `walkImpl, walkImplPrefix ++ `walkFieldsImpl,
      walkImplPrefix ++ `walkListImpl]
  let folds := #[ty, fields, list]
  let layouts ← folds.mapM fun fold => do
    let info ← getConstInfoDefn fold
    lambdaTelescope info.value fun xs body => do
      let some alg := body.getAppArgs[3]? | throwError "{fold} is not a type fold"
      return xs.map fun x => alg.containsFVar x.fvarId!
  let applied (i : Nat) (walked params : Array Expr) : Option (Array Expr) := Id.run do
    let mut out := #[]
    let mut w := 0
    let mut p := 0
    for isParam in layouts[i]! do
      if isParam then
        let some param := params[p]? | return none
        out := out.push param
        p := p + 1
      else if h : w < walked.size then
        out := out.push walked[w]
        w := w + 1
      else if p == params.size then break
      else return none
    unless w == walked.size && p == params.size do return none
    return some out
  for index in [0:3] do
    let fold := folds[index]!
    let impl := impls[index]!
    let info ← getConstInfoDefn fold
    let some template := (← getEnv).find? (mkSmartUnfoldingNameFor impl)
      | throwError "no smart unfolding for {impl}"
    let value ← lambdaTelescope info.value fun xs body => do
      let spine := body.getAppArgs
      let motives := spine.extract 0 3
      let alg := spine[3]!
      let levels := body.getAppFn.constLevels!
      let opened ← whnfD alg
      let env ← getEnv
      let params := xs.filter fun x => alg.containsFVar x.fvarId!
      let arity (i : Nat) := if i == 0 then 5 else 6
      for i in [0:3] do
        if (applied i (Array.replicate (arity i - 4) alg) params).isNone then
          throwError "{folds[i]!} takes its parameters where the fold cannot place them"
      let refolded := (template.instantiateValueLevelParams! levels).beta (motives.push alg)
        |>.replace fun sub => Id.run do
          for i in [0:3] do
            if sub.getAppFn.isConstOf impls[i]! && sub.getAppNumArgs == arity i then
              let some args := applied i (sub.getAppArgs.extract 4 (arity i)) params | return none
              return some (mkAppN (mkConst folds[i]! (info.levelParams.map mkLevelParam)) args)
          return none
      let extras := spine.size - arity index
      let armOf (sub : Expr) : Option Expr := Id.run do
        let .const projection _ := sub.getAppFn | return none
        let some field := env.getProjectionFnInfo? projection | return none
        let args := sub.getAppArgs
        if args.size ≤ field.numParams then return none
        unless args[field.numParams]! == alg do return none
        let arm := opened.getAppArgs[field.numParams + field.i]!
        return some (arm.beta (args.extract (field.numParams + 1) args.size))
      let rec sink (data : MData) : Nat → Expr → Expr
        | 0, body => .mdata data body
        | count + 1, .lam name type body info => .lam name type (sink data count body) info
        | _, body => .mdata data body
      let stepped := refolded.replace fun sub =>
        match sub with
        | .mdata data inner => (armOf inner).map (sink data extras)
        | other => armOf other
      let trailing := spine.extract (arity index) spine.size
      let hideMotive (matched : Expr) : MetaM Expr := do
        let some matcher ← getMatcherInfo? matched.getAppFn.constName! | return matched
        let hidden ← lambdaTelescope matched.getAppArgs[matcher.getMotivePos]! fun vars body => do
          let level ← getLevel body
          mkLambdaFVars vars (mkApp2 (mkConst ``id [mkLevelSucc level]) (mkSort level) body)
        return mkAppN matched.getAppFn (matched.getAppArgs.set! matcher.getMotivePos hidden)
      let result ← match stepped.beta (spine.extract 4 (arity index)) with
        | .mdata data matched => pure (.mdata data (mkAppN (← hideMotive matched) trailing))
        | other => pure (mkAppN other trailing)
      mkLambdaFVars xs result
    withExporting <| addDecl <| .defnDecl { info with name := mkSmartUnfoldingNameFor fold, value }

/-- One step of a type fold whose argument at `position` has a constructor at its
head. The fold's smart unfolding does the work, so the children stay refolded. -/
meta def foldStep (position : Nat) (e : Expr) : MetaM Simp.DStep := withDefault do
  let args := e.getAppArgs
  if args.size ≤ position then return .continue
  unless (← isConstructorApp? (← whnfR args[position]!)).isSome do return .continue
  let some stepped ← unfoldDefinition? e | return .continue
  return .visit stepped.headBeta

end RePPL.Ch.Syntax.Type.FoldStep

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
