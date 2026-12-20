module
public meta import Lean.Meta.WHNF
public meta import Std.Do.Triple.SpecLemmas
public meta import Lean.Meta.Tactic.Simp.Types

public import RePPL.Ch.Syntax.Core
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

namespace RePPL.Ch.Syntax.Walk.Step

open Lean Meta

/-- Give a fold defined with `Phrase.walk` the unfolding behavior of
structural recursion. For `f (ctor fields) rest`, expose the corresponding arm
with each recursive call still written as `f child`. Leave `f` folded when the
constructor is unknown.

We start with the smart unfolding definition of `walkImpl`. We place the
marker under the arm's trailing binders so that after beta reduction, weak
head reduction stops before entering the body. Keeping the arguments inside
the marker also keeps `smartUnfoldingReduce?` from visiting each one on every
step. We wrap a function-valued motive in `id` so the test for a class can
stop at the head of the type.

Lean looks up the smart unfolding declaration by name. The kernel checks its
definition against the fold in the usual way. -/
meta def addFoldUnfolding (fold : Name) : MetaM Unit := do
  let info ← getConstInfoDefn fold
  let walkImpl := `RePPL.Ch.Syntax.Core.Phrase.walkImpl
  let some template := (← getEnv).find? (mkSmartUnfoldingNameFor walkImpl)
    | throwError "no smart unfolding for {walkImpl}"
  let value ← lambdaTelescope info.value fun xs body => do
    let spine := body.getAppArgs
    let motive := spine[0]!
    let alg := spine[1]!
    let levels := body.getAppFn.constLevels!
    let opened ← whnfD alg
    unless (← isConstructorApp? opened).isSome do throwError "algebra {alg} does not unfold"
    let env ← getEnv
    let some start := xs.findIdx? (· == spine[2]!) | throwError "no context binder in {fold}"
    let self := mkAppN (mkConst fold (info.levelParams.map mkLevelParam)) (xs.extract 0 start)
    let refolded := (template.instantiateValueLevelParams! levels).beta #[motive, alg]
      |>.replace (fun sub =>
        if sub.getAppFn.isConstOf walkImpl && sub.getAppNumArgs == 5 then
          some (mkAppN self (sub.getAppArgs.extract 2 5))
        else none)
    let extras := spine.size - 5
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
    let trailing := spine.extract 5 spine.size
    let hideMotive (matched : Expr) : MetaM Expr := do
      let some matcher ← getMatcherInfo? matched.getAppFn.constName! | return matched
      let hidden ← lambdaTelescope matched.getAppArgs[matcher.getMotivePos]! fun vars body => do
        let level ← getLevel body
        mkLambdaFVars vars (mkApp2 (mkConst ``id [mkLevelSucc level]) (mkSort level) body)
      return mkAppN matched.getAppFn (matched.getAppArgs.set! matcher.getMotivePos hidden)
    let result ← match stepped.beta (spine.extract 2 5) with
      | .mdata data matched => pure (.mdata data (mkAppN (← hideMotive matched) trailing))
      | other => pure (mkAppN other trailing)
    mkLambdaFVars xs result
  withExporting <| addDecl <| .defnDecl { info with name := mkSmartUnfoldingNameFor fold, value }

/-- One step of a fold on a phrase whose head is a constructor. The fold's own
smart unfolding does the work, so the children stay refolded. -/
meta def foldStep (e : Expr) : MetaM Simp.DStep := withDefault do
  let args := e.getAppArgs
  if args.size < 3 then return .continue
  unless (← isConstructorApp? (← whnfR args[2]!)).isSome do return .continue
  let some stepped ← unfoldDefinition? e | return .continue
  return .visit stepped.headBeta

end RePPL.Ch.Syntax.Walk.Step

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
