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

/-- Give a fold of `Phrase.walk` the smart unfolding structural recursion would
have given it, built from `walkImpl`'s: `f (ctor fields) rest` unfolds to the
algebra's arm at `fields` with each child still written `f child`, and `f` on a
stuck phrase does not unfold. Lean reads the declaration by name. The kernel
never does, and checks it against the fold like any other definition. -/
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
    -- The match leaves a fold's own trailing arguments applied outside it, and a marked
    -- alternative stops whnf only with the marker at the head after beta. Sink the marker
    -- under the arm's binders for those arguments so the step stops where a structural
    -- definition's would, instead of whnf running on into the arm's body.
    let rec sink (data : MData) : Nat → Expr → Expr
      | 0, body => .mdata data body
      | count + 1, .lam name type body info => .lam name type (sink data count body) info
      | _, body => .mdata data body
    let stepped := refolded.replace fun sub =>
      match sub with
      | .mdata data inner => (armOf inner).map (sink data extras)
      | other => armOf other
    -- Keep those arguments inside the match marker: `smartUnfoldingReduce?` walks every
    -- argument of an application above the marker, with no cache, on each step.
    let trailing := spine.extract 5 spine.size
    -- Each match step telescopes every alternative's type to test it for a class. A fold whose
    -- motive is a function type sends that test through the whole function type, binder
    -- instances included, once per alternative. Behind `id` the test stops at the head.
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
