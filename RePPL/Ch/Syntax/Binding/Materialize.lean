module
import Lean.Meta.WHNF
import Lean.Meta.AppBuilder

public import RePPL.Ch.Syntax.Binding.SubstRule
public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Syntax.Binding.Materialization
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.WHNF
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.WHNF
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding.Materialize

open Lean Meta Core

theorem assign_subst_base_nil {middle target : Ctx}
    (images : RePPL.Ch.Syntax.Binding.Substitution [] middle)
    (after : RePPL.Ch.Syntax.Binding.Substitution middle target)
    (images' : RePPL.Ch.Syntax.Binding.Substitution [] target) :
    (RePPL.Ch.Syntax.Binding.Assignment.base images).subst after =
      RePPL.Ch.Syntax.Binding.Assignment.base images' := by
  refine congrArg RePPL.Ch.Syntax.Binding.Assignment.base ?_
  funext ty boundVar
  exact nomatch boundVar

theorem assign_subst_cons_congr {source middle target : Ctx} {bound : RePPL.Ch.Syntax.Type.Ty}
    {value : RePPL.Ch.Syntax.Core.Val middle bound}
    {value' : RePPL.Ch.Syntax.Core.Val target bound}
    {rest : RePPL.Ch.Syntax.Binding.Assignment middle source}
    {rest' : RePPL.Ch.Syntax.Binding.Assignment target source}
    {after : RePPL.Ch.Syntax.Binding.Substitution middle target}
    (head : value.subst after = value')
    (tail : rest.subst after = rest') :
    (RePPL.Ch.Syntax.Binding.Assignment.cons value rest).subst after =
      RePPL.Ch.Syntax.Binding.Assignment.cons value' rest' := by
  rw [RePPL.Ch.Syntax.Binding.Assignment.subst_cons, head, tail]

theorem subst_call_assignment {source middle target : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment)
    (arguments : RePPL.Ch.Syntax.Binding.Assignment middle source)
    (arguments' : RePPL.Ch.Syntax.Binding.Assignment target source)
    (after : RePPL.Ch.Syntax.Binding.Substitution middle target)
    (same : arguments.subst after = arguments') :
    (callee.subst arguments.substitution).subst after =
      callee.subst arguments'.substitution := by
  rw [Phrase.subst_comp, ← RePPL.Ch.Syntax.Binding.Assignment.substitution_subst, same]

theorem subst_of_id_eq {context : Ctx}
    {σ : RePPL.Ch.Syntax.Binding.Substitution context context}
    (same : @σ = @RePPL.Ch.Syntax.Binding.Substitution.id context)
    {judgment : Judgment} {phrase out : Phrase context judgment}
    (eq : phrase = out) : phrase.subst σ = out := by
  cases same
  exact phrase.subst_id.trans eq

theorem eq_of_id_substInto {context : Ctx}
    {σ : RePPL.Ch.Syntax.Binding.Substitution context context}
    (same : @σ = @RePPL.Ch.Syntax.Binding.Substitution.id context)
    {judgment : Judgment} {phrase out : Phrase context judgment}
    (certificate : Materialization.SubstInto context context σ judgment phrase out) :
    phrase = out := by
  cases same
  exact phrase.subst_id.symm.trans certificate.sound

inductive Kind where
  | ident
  | lift (parent : Nat) (ty : Expr)
  | shift
  | subst (parent : Nat) (substitution : Expr)
  | rename (parent : Nat) (map : Expr)
  | drop (parent : Nat)
  deriving Inhabited, BEq, Hashable

structure EnvData where
  src : Expr
  tgt : Expr
  srcTys : Array Expr
  srcSuffix : Array Expr
  tgtTys : Array Expr
  tgtSuffix : Array Expr
  kind : Kind
  substitution : Expr := default
  isIdent : Bool := false
  deriving Inhabited

/-- What the materialiser evaluates. It unfolds the definitions of
`unfoldNamespaces` and those `unfoldDecls` names. With `applied` it unfolds
every definition that takes arguments, a function that computes syntax, and so
keeps by name only a program that stands as a constant. -/
structure Config where
  unfoldNamespaces : Array Name := #[]
  unfoldDecls : Array Name := #[]
  applied : Bool := false

inductive CtorArgKind where
  | ctx
  | index
  | sameCtxPhrase
  | oneArgBinder (argIdx : Nat)
  | openPhrase (ctxTemplate : Expr)
  | closedPhrase (ctxTemplate : Expr)
  | other
  deriving Inhabited

structure St where
  config : Config := {}
  envs : Array EnvData := #[]
  envKeys : Std.HashMap (Expr × Expr × Kind) Nat := {}
  images : Std.HashMap (Nat × Nat) Expr := {}
  lifts : Std.HashMap (Nat × Expr) Nat := {}
  shifts : Std.HashMap (Nat × Expr) Nat := {}
  memo : Std.HashMap (Nat × Expr) Expr := {}
  certificates : Std.HashMap (Nat × Expr) Expr := {}
  imageCertificates : Std.HashMap (Nat × Nat) Expr := {}
  canonical : Std.HashMap Nat (Array Expr) := {}
  environmentCertificates : Std.HashMap Nat Expr := {}
  indices : Std.HashMap Expr Expr := {}
  renameTargets : Std.HashMap (Nat × Nat) Nat := {}
  substValues : Std.HashMap (Nat × Nat) Expr := {}
  ctorSpecs : Std.HashMap (Name × Nat) (Option (Array CtorArgKind)) := {}
  knownReady : Expr → Bool := fun _ => false

abbrev M := StateRefT St MetaM

partial def isBasicNormalIndex : Expr → Bool
  | .const name _ =>
      name == ``RePPL.Ch.Syntax.Type.Ty.unit ||
        name == ``RePPL.Ch.Syntax.Type.Ty.bool ||
        name == ``RePPL.Ch.Syntax.Type.Ty.nat ||
        name == ``RePPL.Ch.Syntax.Type.Ty.atom ||
        name == ``RePPL.Ch.Syntax.Type.Grade.prob ||
        name == ``RePPL.Ch.Syntax.Type.Grade.sfin
  | e@(.app ..) =>
      match e.getAppFnArgs with
      | (``RePPL.Ch.Syntax.Type.Ty.arrow, #[a, b]) => isBasicNormalIndex a && isBasicNormalIndex b
      | (``RePPL.Ch.Syntax.Type.Ty.product, #[a, b]) => isBasicNormalIndex a && isBasicNormalIndex b
      | (``RePPL.Ch.Syntax.Type.Ty.sum, #[a, b]) => isBasicNormalIndex a && isBasicNormalIndex b
      | (``RePPL.Ch.Syntax.Type.Ty.thunk, #[g, a]) => isBasicNormalIndex g && isBasicNormalIndex a
      | (``RePPL.Ch.Syntax.Type.Ty.list, #[a]) => isBasicNormalIndex a
      | (``RePPL.Ch.Syntax.Core.Judgment.val, #[a]) => isBasicNormalIndex a
      | (``RePPL.Ch.Syntax.Core.Judgment.code, #[g, a]) => isBasicNormalIndex g && isBasicNormalIndex a
      | (``List.nil, #[α]) => α.isConstOf ``RePPL.Ch.Syntax.Type.Ty
      | (``List.cons, #[α, h, t]) =>
          α.isConstOf ``RePPL.Ch.Syntax.Type.Ty && isBasicNormalIndex h && isBasicNormalIndex t
      | _ => false
  | _ => false

def indexType (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  if type.isConstOf ``RePPL.Ch.Syntax.Type.Ty || type.isConstOf ``RePPL.Ch.Syntax.Type.Grade ||
      type.isConstOf ``Judgment then
    return true
  if type.isAppOfArity ``List 1 then
    return (← whnfR type.appArg!).isConstOf ``RePPL.Ch.Syntax.Type.Ty
  return false

def declaredType (index : Expr) : MetaM Bool := do
  let some unfolded ← unfoldDefinition? index | return false
  return unfolded.isAppOf ``RePPL.Ch.Syntax.Type.Ty.data

partial def normalIndex (index : Expr) : M Expr := do
  if isBasicNormalIndex index then return index
  if index.hasLooseBVars || index.hasMVar then return index
  if let some known := (← get).indices[index]? then return known
  let normal ← evaluate index
  modify fun state => { state with indices := state.indices.insert index normal }
  return normal
where evaluate (index : Expr) : M Expr := do
  let index ← whnfCore index
  let head := index.getAppFn
  let keep ← match head with
    | .const name _ => pure ((← isConstructorApp index) || (← declaredType index) ||
        (← getConstInfo name).isInductive)
    | .lit _ => pure true
    | _ => pure false
  if keep then
    let mut arguments := index.getAppArgs
    for position in [0:arguments.size] do
      let argument := arguments[position]!
      let argType ← inferType argument
      if ← indexType argType then
        arguments := arguments.set! position (← normalIndex argument)
      else if (← whnfR argType).isAppOf ``RePPL.Ch.Syntax.Type.Fields &&
          argument.getAppFn.isConst && !(← isConstructorApp argument) then
        let mut subArgs := argument.getAppArgs
        for subPos in [0:subArgs.size] do
          if ← indexType (← inferType subArgs[subPos]!) then
            subArgs := subArgs.set! subPos (← normalIndex subArgs[subPos]!)
        arguments := arguments.set! position (mkAppN argument.getAppFn subArgs)
    return mkAppN head arguments
  if let some unfolded ← unfoldDefinition? index then return ← normalIndex unfolded
  let reduced ← whnf index
  if reduced == index then return index
  normalIndex reduced

partial def ctxSpine (c : Expr) : M (Array Expr × Array Expr) := do
  let mut tys := #[]
  let mut cur := c
  repeat
    if cur.isAppOfArity ``List.cons 3 then
      tys := tys.push (← normalIndex cur.appFn!.appArg!)
      cur := cur.appArg!
    else if cur.isAppOfArity ``List.nil 1 then
      break
    else
      let next ← whnf cur
      if next == cur then throwError "ctxSpine: stuck at {cur}"
      cur := next
  let mut suffix := Array.replicate (tys.size + 1) cur
  for k in [0:tys.size] do
    let i := tys.size - 1 - k
    suffix := suffix.set! i (mkApp3 (mkConst ``List.cons [Level.zero])
      (mkConst ``RePPL.Ch.Syntax.Type.Ty) tys[i]! suffix[i+1]!)
  return (tys, suffix)

def mkVarAt (tys suffix : Array Expr) (i : Nat) : Expr := Id.run do
  let ty := tys[i]!
  let mut v := mkApp2 (mkConst ``Var.head) suffix[i+1]! ty
  for k in [0:i] do
    let j := i - 1 - k
    v := mkApp4 (mkConst ``Var.tail) suffix[j+1]! ty tys[j]! v
  return v

def mkPVar (tys suffix : Array Expr) (i : Nat) : Expr :=
  mkApp3 (mkConst ``Phrase.var) suffix[0]! tys[i]! (mkVarAt tys suffix i)

def evalDiscr (term : Expr) : MetaM Expr := do
  if !term.hasFVar && !term.hasMVar && !term.hasLooseBVars then
    ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) term)
  else
    whnf term

partial def varIndex (v : Expr) : MetaM Nat := do
  let constructor (e : Expr) := e.isAppOf ``Var.head || e.isAppOf ``Var.tail
  let v ← if constructor v then pure v else do
    let reduced ← evalDiscr v
    if constructor reduced then pure reduced else whnf v
  if v.isAppOf ``Var.head then return 0
  if v.isAppOf ``Var.tail then return 1 + (← varIndex v.appArg!)
  throwError "varIndex: stuck at {v}"

def isPhraseCtor (n : Name) : MetaM Bool := do
  match (← getEnv).find? n with
  | some (.ctorInfo info) => return info.induct == ``Phrase
  | _ => return false

def isBindingOp (n : Name) : Bool :=
  n == ``Phrase.subst || n == `RePPL.Ch.Syntax.Core.Phrase.call || n == ``Phrase.rename || n == ``Phrase.weaken

def shouldDelta (config : Config) (n : Name) : MetaM Bool := do
  if n == ``Phrase.instantiate || n == ``dite || n == ``ite then return true
  if config.unfoldDecls.contains n then return true
  if config.unfoldNamespaces.any (·.isPrefixOf n) then return true
  if (`RePPL.Ch.Syntax.Binding).isPrefixOf n then return true
  if (← getEnv).isProjectionFn n then return true
  if (`RePPL.Ch.Syntax.Core).isPrefixOf n then
    return (← getReducibilityStatus n) == .reducible
  if config.applied then
    let info ← getConstInfo n
    return info.hasValue && info.type.isForall
  return false

def deltaHead? (e : Expr) : MetaM (Option Expr) := do
  let .const n ls := e.getAppFn | return none
  let info ← getConstInfo n
  let some v := info.value? | return none
  return some ((v.instantiateLevelParams info.levelParams ls).betaRev e.getAppRevArgs)

partial def reduceHead (config : Config) (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  let .const n _ := e.getAppFn | return e
  if (← isPhraseCtor n) || isBindingOp n then return e
  if (n == ``dite || n == ``ite) && e.getAppNumArgs >= 5 then
    let args := e.getAppArgs
    let dec ← evalDiscr args[2]!
    let e' := mkAppN e.getAppFn (args.set! 2 dec)
    let reduced ← whnfCore e'
    if reduced != e' then return ← reduceHead config reduced
  if let some info ← getMatcherInfo? n then
    let args := e.getAppArgs
    let mut args' := args
    for i in [info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs] do
      args' := args'.set! i (← whnf args[i]!)
    let e' := mkAppN e.getAppFn args'
    let reduced ← whnfCore e'
    if reduced == e' then throwError "reduceHead: stuck matcher {n}"
    return ← reduceHead config reduced
  if let some (.recInfo info) := (← getEnv).find? n then
    let args := e.getAppArgs
    let major := info.getMajorIdx
    if major < args.size then
      let scrutinee := args[major]!
      let scrutineeType ← whnfR (← inferType scrutinee)
      let evaluated ← if scrutineeType.isAppOf ``Phrase then reduceHead config scrutinee
        else whnf scrutinee
      let e' := mkAppN e.getAppFn (args.set! major evaluated)
      let reduced ← whnfCore e'
      if reduced == e' then throwError "reduceHead: stuck recursor {n}"
      return ← reduceHead config reduced
  if ← shouldDelta config n then
    if let some e' ← deltaHead? e then return ← reduceHead config e'
  return e

def envOf (eid : Nat) : M EnvData := return (← get).envs[eid]!

def pushEnv (d : EnvData) : M Nat := do
  let s ← get
  let key := (d.src, d.tgt, d.kind)
  if let some found := s.envKeys.get? key then return found
  let (substitution, isIdent) := match d.kind with
    | .ident =>
        (mkApp (mkConst ``Substitution.id) d.src, true)
    | .shift =>
        let rename := mkApp2 (mkConst ``Renaming.weaken) d.src d.tgtTys[0]!
        (mkApp3 (mkConst ``Substitution.ofRenaming) d.src d.tgt rename, false)
    | .lift parent ty =>
        let original := s.envs[parent]!
        (mkApp4 (mkConst ``Substitution.lift) original.src original.tgt ty original.substitution,
          original.isIdent)
    | .subst parent before =>
        let original := s.envs[parent]!
        (mkApp5 (mkConst ``Substitution.comp) d.src original.src d.tgt before original.substitution,
          false)
    | .rename parent before =>
        let original := s.envs[parent]!
        (mkApp5 (mkConst ``Substitution.preRename) d.src original.src d.tgt before original.substitution,
          false)
    | .drop parent =>
        let original := s.envs[parent]!
        let rename := mkApp2 (mkConst ``Renaming.weaken) d.src original.srcTys[0]!
        (mkApp5 (mkConst ``Substitution.preRename) d.src original.src d.tgt rename original.substitution,
          false)
  let d := { d with substitution, isIdent }
  set { s with envs := s.envs.push d, envKeys := s.envKeys.insert key s.envs.size }
  return s.envs.size

def isIdent (eid : Nat) : M Bool := do
  return (← envOf eid).isIdent

partial def identityProof (eid : Nat) : M (Option Expr) := do
  let d ← envOf eid
  unless d.isIdent do return none
  match d.kind with
  | .ident => return some (← mkEqRefl d.substitution)
  | .lift parent ty => do
      let some same ← identityProof parent | return none
      let original ← envOf parent
      let fn := mkApp3 (mkConst ``Substitution.lift) original.src original.src ty
      let lifted ← mkCongrArg fn same
      let kept := mkApp2 (mkConst ``Substitution.lift_id) original.src ty
      return some (← mkEqTrans lifted kept)
  | _ => return none

def liftEnv (eid : Nat) (ty : Expr) : M Nat := do
  if let some r := (← get).lifts.get? (eid, ty) then return r
  let d ← envOf eid
  let src := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty) ty d.src
  let tgt := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty) ty d.tgt
  let kind := Kind.lift eid ty
  let r ← pushEnv {
    src, tgt
    srcTys := #[ty] ++ d.srcTys, srcSuffix := #[src] ++ d.srcSuffix
    tgtTys := #[ty] ++ d.tgtTys, tgtSuffix := #[tgt] ++ d.tgtSuffix
    kind }
  modify fun s => { s with lifts := s.lifts.insert (eid, ty) r }
  return r

def shiftEnv (eid : Nat) (ty : Expr) : M Nat := do
  if let some r := (← get).shifts.get? (eid, ty) then return r
  let d ← envOf eid
  let tgt := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty) ty d.tgt
  let r ← pushEnv {
    src := d.tgt, tgt
    srcTys := d.tgtTys, srcSuffix := d.tgtSuffix
    tgtTys := #[ty] ++ d.tgtTys, tgtSuffix := #[tgt] ++ d.tgtSuffix
    kind := .shift }
  modify fun s => { s with shifts := s.shifts.insert (eid, ty) r }
  return r

def peel (c ctx : Expr) : MetaM (Option (Array Expr)) := do
  let mut tys := #[]
  let mut cur := c
  repeat
    if cur == ctx then return some tys
    if cur.isAppOfArity ``List.cons 3 then
      tys := tys.push cur.appFn!.appArg!
      cur := cur.appArg!
    else
      return none
  return none

def phraseType? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← if ty.isAppOfArity ``Phrase 2 then pure ty else withImplicit (whnf ty)
  unless ty.isAppOfArity ``Phrase 2 do return none
  return some (ty.appFn!.appArg!, ty.appArg!)

def phraseContext? (dom : Expr) : MetaM (Option Expr) := do
  return (← phraseType? dom).map Prod.fst

def phraseJudgmentOfType? (ty : Expr) : MetaM (Option Expr) := do
  return (← phraseType? ty).map Prod.snd

def phraseIndices (e : Expr) : MetaM (Expr × Expr) := do
  let ty ← inferType e
  if let some indices ← phraseType? ty then return indices
  let some indices ← phraseType? (← withDefault (whnf ty))
    | throwError "materialize: not a phrase{indentExpr e}"
  return indices

partial def administrativeHead (expression : Expr) : MetaM Expr := do
  Lean.Core.checkMaxHeartbeats "materialize head"
  let reduced := expression.consumeMData.headBeta
  if reduced != expression then return ← administrativeHead reduced
  let expression := reduced
  match expression with
  | .letE _ _ value body _ => administrativeHead (body.instantiate1 value)
  | .proj name index parent =>
      let parent ← administrativeHead parent
      if let some field ← projectCore? parent index then return ← administrativeHead field
      if let some field ← projectCore? (← whnf parent) index then return ← administrativeHead field
      return .proj name index parent
  | _ =>
      match expression.getAppFn with
      | .proj .. | .letE .. | .mdata .. =>
          let head ← administrativeHead expression.getAppFn
          if head != expression.getAppFn then
            administrativeHead (mkAppN head expression.getAppArgs)
          else pure expression
      | _ => pure expression

def ctorSpec? (n : Name) (ctxPos : Nat := 0) : M (Option (Array CtorArgKind)) := do
  if let some found := (← get).ctorSpecs.get? (n, ctxPos) then return found
  let spec? ← (do
    let info ← getConstInfo n
    unless info.levelParams.isEmpty do return none
    forallTelescope info.type fun xs retTy => do
      if ctxPos >= xs.size then return none
      let ctxVar := xs[ctxPos]!
      let ctxDom ← whnfR (← inferType ctxVar)
      unless ctxDom.isAppOfArity ``List 1 && ctxDom.appArg!.isConstOf ``RePPL.Ch.Syntax.Type.Ty do
        return none
      let mut kinds := #[]
      let mut phraseFVars : Array FVarId := #[]
      for i in [0:xs.size] do
        if i == ctxPos then
          kinds := kinds.push .ctx
          continue
        let dom ← whnfR (← inferType xs[i]!)
        if dom.isAppOfArity ``Phrase 2 then
          phraseFVars := phraseFVars.push xs[i]!.fvarId!
          let c := dom.appFn!.appArg!
          if c.containsFVar ctxVar.fvarId! then
            if c == ctxVar then
              kinds := kinds.push .sameCtxPhrase
            else if c.isAppOfArity ``List.cons 3 && c.appArg! == ctxVar then
              let b := c.appFn!.appArg!
              match (xs.extract 0 i).findIdx? (· == b) with
              | some k =>
                  if k != ctxPos then kinds := kinds.push (.oneArgBinder k)
                  else kinds := kinds.push (.openPhrase (c.abstract (xs.extract 0 i)))
              | none => kinds := kinds.push (.openPhrase (c.abstract (xs.extract 0 i)))
            else
              kinds := kinds.push (.openPhrase (c.abstract (xs.extract 0 i)))
          else
            kinds := kinds.push (.closedPhrase (c.abstract (xs.extract 0 i)))
        else if ← indexType dom then
          if dom.containsFVar ctxVar.fvarId! then return none
          kinds := kinds.push .index
        else
          if dom.containsFVar ctxVar.fvarId! then return none
          kinds := kinds.push .other
      unless phraseFVars.isEmpty do
        if phraseFVars.any (retTy.containsFVar ·) then return none
        for i in [0:xs.size] do
          let dom ← inferType xs[i]!
          if phraseFVars.any (dom.containsFVar ·) then return none
      return some kinds)
  modify fun s => { s with ctorSpecs := s.ctorSpecs.insert (n, ctxPos) spec? }
  return spec?

def peelCallAssignment (assign : Expr) : MetaM (Option (Array (Expr × Expr × Expr) × Expr)) := do
  let mut cur := assign.consumeMData
  let mut levels := #[]
  repeat
    let c := cur.consumeMData
    if c.isAppOfArity ``RePPL.Ch.Syntax.Binding.Assignment.cons 5 then
      let a := c.getAppArgs
      levels := levels.push (a[1]!, a[2]!, a[3]!)
      cur := a[4]!
    else
      let c' ← whnfR c
      if c'.isAppOfArity ``RePPL.Ch.Syntax.Binding.Assignment.cons 5 then
        let a := c'.getAppArgs
        levels := levels.push (a[1]!, a[2]!, a[3]!)
        cur := a[4]!
      else if c'.isAppOfArity ``RePPL.Ch.Syntax.Binding.Assignment.base 3 then
        let a := c'.getAppArgs
        let baseSrc ← whnfR a[1]!
        if baseSrc.isAppOfArity ``List.nil 1 then
          return some (levels, a[2]!)
        return none
      else
        return none
  return none

def unfoldedCallAssign? (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Array (Expr × Expr × Expr) × Expr)) := do
  let .const n _ := e.getAppFn | return none
  if (← getReducibilityStatus n) == .irreducible then return none
  let some body ← deltaHead? e | return none
  let body := body.consumeMData
  if body.isAppOfArity ``Phrase.subst 5 then
    let bArgs := body.getAppArgs
    let sub ← whnfR bArgs[4]!
    if sub.isAppOfArity ``RePPL.Ch.Syntax.Binding.Assignment.substitution 3 then
      let sArgs := sub.getAppArgs
      if let some (levels, baseSubst) ← peelCallAssignment sArgs[2]! then
        return some (bArgs[0]!, bArgs[1]!, bArgs[2]!, levels, baseSubst)
  else if body.isAppOfArity ``Phrase.call 5 then
    let bArgs := body.getAppArgs
    if let some (levels, baseSubst) ← peelCallAssignment bArgs[4]! then
      return some (bArgs[0]!, bArgs[2]!, bArgs[3]!, levels, baseSubst)
  return none

partial def stripEta (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isApp && e.getAppFn.consumeMData.isLambda then
    stripEta (e.getAppFn.consumeMData.beta e.getAppArgs)
  else
    match e with
    | .lam n d b bi =>
        let b' := b.consumeMData
        if b'.isApp && b'.appArg! == .bvar 0 && !b'.appFn!.hasLooseBVar 0 then
          stripEta b'.appFn!
        else if b' != b then
          stripEta (.lam n d b' bi)
        else e
    | _ => e

partial def renVarIndex? (ren : Expr) (idx : Nat) : Option Nat :=
  let r := stripEta ren
  let args := r.getAppArgs
  match r.getAppFn.constName?, args.size with
  | some ``Renaming.id, 1 => some idx
  | some ``Renaming.weaken, 2 => some (idx + 1)
  | some ``Renaming.lift, 4 =>
      if idx == 0 then some 0
      else (renVarIndex? args[3]! (idx - 1)).map (· + 1)
  | some ``Renaming.skip, 4 =>
      (renVarIndex? args[3]! idx).map (· + 1)
  | some ``Renaming.extend, 5 =>
      if idx == 0 then varDeBruijn? args[4]!
      else renVarIndex? args[3]! (idx - 1)
  | some ``Renaming.comp, 5 =>
      (renVarIndex? args[3]! idx).bind fun mid => renVarIndex? args[4]! mid
  | some `RePPL.Ch.Meaning.Memo.Translate.swapTop, 3 =>
      some (if idx == 0 then 1 else if idx == 1 then 0 else idx)
  | _, _ => none
where
  varDeBruijn? (v : Expr) : Option Nat :=
    let v := v.consumeMData
    if v.isAppOf ``Var.head then some 0
    else if v.isAppOf ``Var.tail then (varDeBruijn? v.appArg!).map (· + 1)
    else none

partial def mkVarAtFrom (tys suffix : Array Expr) (start idx : Nat) : Expr := Id.run do
  let ty := tys[start + idx]!
  let mut v := mkApp2 (mkConst ``Var.head) suffix[start + idx + 1]! ty
  for k in [0:idx] do
    let j := start + idx - 1 - k
    v := mkApp4 (mkConst ``Var.tail) suffix[j + 1]! ty tys[j]! v
  return v

partial def substImage? (sub : Expr) (srcTys srcSuffix : Array Expr) (start idx : Nat) :
    M (Option Expr) := do
  let mut curSub := stripEta sub
  let mut curStart := start
  let mut curIdx := idx
  while curIdx > 0 do
    let args := curSub.getAppArgs
    if curSub.isAppOfArity ``Substitution.push 5 then
      curSub := stripEta args[3]!
      curStart := curStart + 1
      curIdx := curIdx - 1
    else
      break
  if curStart + curIdx >= srcTys.size then return none
  let rec readAssign (assign : Expr) (aStart aIdx : Nat) : M (Option Expr) := do
    let mut curA := assign.consumeMData
    let mut s := aStart
    let mut i := aIdx
    while i > 0 do
      let aArgs := curA.getAppArgs
      if curA.isAppOfArity `RePPL.Ch.Syntax.Binding.Assignment.cons 5 then
        curA := aArgs[4]!.consumeMData
        s := s + 1
        i := i - 1
      else
        break
    let aArgs := curA.getAppArgs
    match curA.getAppFn.constName?, aArgs.size with
    | some `RePPL.Ch.Syntax.Binding.Assignment.cons, 5 =>
        if i == 0 then return some aArgs[3]!
        return none
    | some `RePPL.Ch.Syntax.Binding.Assignment.base, 3 =>
        substImage? aArgs[2]! srcTys srcSuffix s i
    | _, _ => return none
  if curSub.isLambda then
    let ty := srcTys[curStart + curIdx]!
    let v := mkVarAtFrom srcTys srcSuffix curStart curIdx
    let b1 := stripEta (curSub.beta #[ty])
    let applied := if b1.isLambda then stripEta (b1.beta #[v]) else b1
    let aFn := applied.getAppFn.constName?
    let aArgs := applied.getAppArgs
    if aFn == some ``Phrase.var || aFn == some ``Phrase.projectFirst ||
        aFn == some ``Phrase.projectSecond || aFn == some ``Phrase.pair ||
        aFn == some ``Phrase.unit || aFn == some ``Phrase.literal ||
        aFn == some ``Phrase.inl || aFn == some ``Phrase.inr then
      return some applied
    if aFn == some ``Phrase.subst && aArgs.size == 5 then
      return some applied
    if aFn == some `RePPL.Ch.Syntax.Core.Phrase.call && aArgs.size == 5 then
      return some applied
    if aFn == some ``Phrase.rename && aArgs.size == 5 then
      return some applied
    if aFn == some ``Phrase.weaken && aArgs.size == 4 then
      return some applied
    if aFn == some `RePPL.Ch.Syntax.Binding.Assignment.get && aArgs.size == 5 then
      return ← readAssign aArgs[2]! curStart curIdx
    if aArgs.size >= 2 && aArgs[aArgs.size - 2]! == ty && aArgs[aArgs.size - 1]! == v then
      let peeled := mkAppN applied.getAppFn (aArgs.extract 0 (aArgs.size - 2))
      if peeled != curSub then
        return ← substImage? peeled srcTys srcSuffix curStart curIdx
  let args := curSub.getAppArgs
  match curSub.getAppFn.constName?, args.size with
  | some ``Substitution.push, 5 =>
      if curIdx == 0 then return some args[4]!
      substImage? args[3]! srcTys srcSuffix (curStart + 1) (curIdx - 1)
  | some ``Substitution.id, 1 =>
      return some (mkApp3 (mkConst ``Phrase.var) args[0]! srcTys[curStart + curIdx]!
        (mkVarAtFrom srcTys srcSuffix curStart curIdx))
  | some ``Substitution.single, 3 =>
      if curIdx == 0 then return some args[2]!
      let v := mkVarAtFrom srcTys srcSuffix (curStart + 1) (curIdx - 1)
      return some (mkApp3 (mkConst ``Phrase.var) args[0]! srcTys[curStart + curIdx]! v)
  | some ``Substitution.replaceHead, 4 =>
      if curIdx == 0 then return some args[3]!
      let tailCtx := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        args[2]! args[0]!
      let innerV := mkVarAtFrom srcTys srcSuffix (curStart + 1) (curIdx - 1)
      let v := mkApp4 (mkConst ``Var.tail) args[0]! srcTys[curStart + curIdx]! args[2]! innerV
      return some (mkApp3 (mkConst ``Phrase.var) tailCtx srcTys[curStart + curIdx]! v)
  | some ``Substitution.lift, 4 =>
      if curIdx == 0 then
        let tgtCtx := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
          args[2]! args[1]!
        let headVar := mkApp2 (mkConst ``Var.head) args[1]! args[2]!
        return some (mkApp3 (mkConst ``Phrase.var) tgtCtx args[2]! headVar)
      let some inner ← substImage? args[3]! srcTys srcSuffix (curStart + 1) (curIdx - 1)
        | return none
      return some (mkApp4 (mkConst ``Phrase.weaken) args[1]!
        (mkApp (mkConst ``Judgment.val) srcTys[curStart + curIdx]!) args[2]! inner)
  | some ``Substitution.comp, 5 =>
      let some inner ← substImage? args[3]! srcTys srcSuffix curStart curIdx | return none
      return some (mkApp5 (mkConst ``Phrase.subst) args[1]!
        (mkApp (mkConst ``Judgment.val) srcTys[curStart + curIdx]!) inner args[2]! args[4]!)
  | some ``Substitution.rename, 5 =>
      let some inner ← substImage? args[3]! srcTys srcSuffix curStart curIdx | return none
      return some (mkApp5 (mkConst ``Phrase.rename) args[1]!
        (mkApp (mkConst ``Judgment.val) srcTys[curStart + curIdx]!) inner args[2]! args[4]!)
  | some ``Substitution.ofRenaming, 3 =>
      let some j := renVarIndex? args[2]! curIdx | return none
      let (tgtTys, tgtSuffix) ← ctxSpine args[1]!
      if j >= tgtTys.size then return none
      return some (mkPVar tgtTys tgtSuffix j)
  | some ``Substitution.preRename, 5 =>
      let some j := renVarIndex? args[3]! curIdx | return none
      let (midTys, midSuffix) ← ctxSpine args[1]!
      substImage? args[4]! midTys midSuffix 0 j
  | some `RePPL.Ch.Syntax.Binding.Assignment.substitution, 3 =>
      readAssign args[2]! curStart curIdx
  | some `RePPL.Ch.Meaning.Memo.Translate.unpair, 3 =>
      let pairTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) args[2]! args[0]!
      let sCons := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        args[0]! args[1]!
      let tgtCtx := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        pairTy sCons
      let headVar := mkApp3 (mkConst ``Phrase.var) tgtCtx pairTy
        (mkApp2 (mkConst ``Var.head) sCons pairTy)
      if curIdx == 0 then
        return some (mkApp4 (mkConst ``Phrase.projectSecond) tgtCtx args[2]! args[0]! headVar)
      if curIdx == 1 then
        return some (mkApp4 (mkConst ``Phrase.projectFirst) tgtCtx args[2]! args[0]! headVar)
      let tailV := mkVarAtFrom srcTys srcSuffix (curStart + 2) (curIdx - 2)
      let ty := srcTys[curStart + curIdx]!
      let v1 := mkApp4 (mkConst ``Var.tail) args[1]! ty args[0]! tailV
      let v2 := mkApp4 (mkConst ``Var.tail) sCons ty pairTy v1
      return some (mkApp3 (mkConst ``Phrase.var) tgtCtx ty v2)
  | some `RePPL.Ch.Meaning.Memo.Translate.rankUnpair, 4 =>
      let pairTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) args[3]! args[0]!
      let sCons := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        args[0]! args[1]!
      let aCons := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        args[2]! sCons
      let tgtCtx := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        pairTy aCons
      let headVar := mkApp3 (mkConst ``Phrase.var) tgtCtx pairTy
        (mkApp2 (mkConst ``Var.head) aCons pairTy)
      if curIdx == 0 then
        return some (mkApp4 (mkConst ``Phrase.projectSecond) tgtCtx args[3]! args[0]! headVar)
      if curIdx == 1 then
        return some (mkApp4 (mkConst ``Phrase.projectFirst) tgtCtx args[3]! args[0]! headVar)
      if curIdx == 2 then
        let v := mkApp4 (mkConst ``Var.tail) aCons args[2]! pairTy
          (mkApp2 (mkConst ``Var.head) sCons args[2]!)
        return some (mkApp3 (mkConst ``Phrase.var) tgtCtx args[2]! v)
      let tailV := mkVarAtFrom srcTys srcSuffix (curStart + 3) (curIdx - 3)
      let ty := srcTys[curStart + curIdx]!
      let v1 := mkApp4 (mkConst ``Var.tail) args[1]! ty args[0]! tailV
      let v2 := mkApp4 (mkConst ``Var.tail) sCons ty args[2]! v1
      let v3 := mkApp4 (mkConst ``Var.tail) aCons ty pairTy v2
      return some (mkApp3 (mkConst ``Phrase.var) tgtCtx ty v3)
  | some `RePPL.Ch.Meaning.Memo.Translate.foldSubst, 4 =>
      let pairTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) args[3]! args[0]!
      let sCons := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        args[0]! args[1]!
      let pCons := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        pairTy sCons
      let tgtCtx := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        args[2]! pCons
      let pairVar := mkApp3 (mkConst ``Phrase.var) tgtCtx pairTy
        (mkApp4 (mkConst ``Var.tail) pCons pairTy args[2]! (mkApp2 (mkConst ``Var.head) sCons pairTy))
      if curIdx == 0 then
        return some (mkApp4 (mkConst ``Phrase.projectSecond) tgtCtx args[3]! args[0]! pairVar)
      if curIdx == 1 then
        return some (mkApp3 (mkConst ``Phrase.var) tgtCtx args[2]!
          (mkApp2 (mkConst ``Var.head) pCons args[2]!))
      if curIdx == 2 then
        return some (mkApp4 (mkConst ``Phrase.projectFirst) tgtCtx args[3]! args[0]! pairVar)
      let tailV := mkVarAtFrom srcTys srcSuffix (curStart + 3) (curIdx - 3)
      let ty := srcTys[curStart + curIdx]!
      let v1 := mkApp4 (mkConst ``Var.tail) args[1]! ty args[0]! tailV
      let v2 := mkApp4 (mkConst ``Var.tail) sCons ty pairTy v1
      let v3 := mkApp4 (mkConst ``Var.tail) pCons ty args[2]! v2
      return some (mkApp3 (mkConst ``Phrase.var) tgtCtx ty v3)
  | some `RePPL.Ch.Meaning.Memo.Translate.stateOnly, 2 =>
      let pairTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) args[0]! args[1]!
      let nilCtx := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
      let tgtCtx := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
        pairTy nilCtx
      let headVar := mkApp3 (mkConst ``Phrase.var) tgtCtx pairTy
        (mkApp2 (mkConst ``Var.head) nilCtx pairTy)
      return some (mkApp4 (mkConst ``Phrase.projectFirst) tgtCtx args[0]! args[1]! headVar)
  | _, _ => return none

mutual

partial def image (eid i : Nat) : M Expr := do
  if let some r := (← get).images.get? (eid, i) then return r
  let d ← envOf eid
  let r ← match d.kind with
    | .ident => pure (mkPVar d.tgtTys d.tgtSuffix i)
    | .shift => pure (mkPVar d.tgtTys d.tgtSuffix (i + 1))
    | .lift parent ty =>
        if i == 0 then pure (mkPVar d.tgtTys d.tgtSuffix 0)
        else do
          let below ← image parent (i - 1)
          realize (← shiftEnv parent ty) below
    | .subst parent substitution => do
        let value ← match ← substImage? substitution d.srcTys d.srcSuffix 0 i with
          | some v => pure v
          | none =>
              reduceHead (← get).config (mkApp2 substitution d.srcTys[i]! (mkVarAt d.srcTys d.srcSuffix i))
        modify fun s => { s with substValues := s.substValues.insert (eid, i) value }
        realize parent value
    | .rename parent map => do
        let j ← match renVarIndex? map i with
          | some j => pure j
          | none =>
              varIndex (mkApp2 map d.srcTys[i]! (mkVarAt d.srcTys d.srcSuffix i))
        modify fun s => { s with renameTargets := s.renameTargets.insert (eid, i) j }
        image parent j
    | .drop parent => image parent (i + 1)
  modify fun s => { s with images := s.images.insert (eid, i) r }
  return r

partial def canonicalArguments (eid : Nat) : M (Array Expr) := do
  if let some found := (← get).canonical.get? eid then return found
  let d ← envOf eid
  let empty := mkApp3 (mkConst ``Assignment.base) d.tgt d.srcSuffix[d.srcTys.size]!
    (mkApp (mkConst ``Substitution.empty) d.tgt)
  let mut arguments := Array.replicate (d.srcTys.size + 1) empty
  for k in [0:d.srcTys.size] do
    let i := d.srcTys.size - 1 - k
    let value ← image eid i
    arguments := arguments.set! i (mkApp5 (mkConst ``Assignment.cons)
      d.tgt d.srcTys[i]! d.srcSuffix[i+1]! value arguments[i+1]!)
  modify fun s => { s with canonical := s.canonical.insert eid arguments }
  return arguments

partial def field (eid : Nat) (ctx dom abstractDom : Expr) (ctxFVar : FVarId) (arg : Expr) :
    M Expr := do
  match ← phraseContext? dom with
  | some c =>
      if abstractDom.containsFVar ctxFVar then
        let some tys ← peel c ctx | throwError "field: context {c} is not over {ctx}"
        let mut target := eid
        for ty in tys.reverse do
          target ← liftEnv target (← normalIndex ty)
        realize target arg
      else
        let (tys, suffix) ← ctxSpine c
        let closedEid ← pushEnv
          { src := suffix[0]!, tgt := suffix[0]!, srcTys := tys, srcSuffix := suffix
            tgtTys := tys, tgtSuffix := suffix, kind := .ident }
        realize closedEid arg
  | none =>
      if abstractDom.containsFVar ctxFVar then throwError "field: {dom} mentions the context"
      if ← indexType dom then return ← normalIndex arg
      return arg

partial def fieldWithSpec (eid : Nat) (ctx : Expr) (args : Array Expr) (i : Nat)
    (kind : CtorArgKind) : M Expr := do
  let arg := args[i]!
  match kind with
  | .ctx => unreachable!
  | .index => normalIndex arg
  | .other => pure arg
  | .sameCtxPhrase => realize eid arg
  | .oneArgBinder k =>
      let target ← liftEnv eid (← normalIndex args[k]!)
      realize target arg
  | .openPhrase tmpl =>
      let c := tmpl.instantiateRev (args.extract 0 i)
      let some tys ← peel c ctx | throwError "field: context {c} is not over {ctx}"
      let mut target := eid
      for ty in tys.reverse do
        target ← liftEnv target (← normalIndex ty)
      realize target arg
  | .closedPhrase tmpl =>
      let c := tmpl.instantiateRev (args.extract 0 i)
      let (tys, suffix) ← ctxSpine c
      let closedEid ← pushEnv
        { src := suffix[0]!, tgt := suffix[0]!, srcTys := tys, srcSuffix := suffix
          tgtTys := tys, tgtSuffix := suffix, kind := .ident }
      realize closedEid arg

partial def rebuild (eid : Nat) (ctxPos : Nat) (f : Expr) (args : Array Expr) : M Expr := do
  let d ← envOf eid
  let ctx := args[ctxPos]!
  let .const n ls := f | throwError "rebuild: head"
  if let some spec ← ctorSpec? n ctxPos then
    if spec.size == args.size then
      let mut out := #[]
      for i in [0:args.size] do
        if i == ctxPos then out := out.push d.tgt
        else out := out.push (← fieldWithSpec eid ctx args i spec[i]!)
      return mkAppN f out
  let info ← getConstInfo n
  let startTy := info.type.instantiateLevelParams info.levelParams ls
  let ctxDom := mkApp (mkConst ``List [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
  withLocalDeclD `_ctx ctxDom fun ctxFVar => do
    let mut ty := startTy
    let mut abstractTy := startTy
    let mut out := #[]
    for i in [0:args.size] do
      ty ← whnfR ty
      abstractTy ← whnfR abstractTy
      let .forallE _ dom body _ := ty | throwError "rebuild: {n} is not a function at {i}"
      let .forallE _ abstractDom abstractBody _ := abstractTy
        | throwError "rebuild: {n} is not a function at {i}"
      let a := args[i]!
      if i == ctxPos then out := out.push d.tgt
      else out := out.push (← field eid ctx dom abstractDom ctxFVar.fvarId! a)
      ty := body.instantiate1 a
      abstractTy := abstractBody.instantiate1 (if i == ctxPos then ctxFVar else a)
    return mkAppN f out

partial def leafCtxAndJudgment? (n : Name) (f : Expr) (args : Array Expr) :
    M (Option (Nat × Expr)) := do
  let ls := f.constLevels!
  let info ← getConstInfo n
  let mut ty := info.type.instantiateLevelParams info.levelParams ls
  for a in args do
    ty ← whnfR ty
    let .forallE _ _ body _ := ty | return none
    ty := body.instantiate1 a
  let some (c, judgment) ← phraseType? ty | return none
  match args.findIdx? (· == c) with
  | some k => return some (k, judgment)
  | none => return none

partial def leafCandidateInfo (eid : Nat) (n : Name) (f : Expr) (args : Array Expr) (e : Expr) :
    M (Option Expr × Expr) := do
  let ls := f.constLevels!
  let info ← getConstInfo n
  let mut ty := info.type.instantiateLevelParams info.levelParams ls
  for a in args do
    ty ← whnfR ty
    let .forallE _ _ body _ := ty | throwError "leaf: {n} over-applied"
    ty := body.instantiate1 a
  let some (c, judgment) ← phraseType? ty | throwError "leaf: {n} is not a phrase"
  if ← isIdent eid then return (some e, judgment)
  match args.findIdx? (· == c) with
  | some k =>
      try return (some (← rebuild eid k f args), judgment)
      catch error =>
        if error.isRuntime then throw error
        return (none, judgment)
  | none => return (none, judgment)

partial def leafIdentCandidate? (eid : Nat) (n : Name) (f : Expr) (args : Array Expr) :
    M (Option Expr) := do
  if args.isEmpty then return none
  let some (k, _) ← leafCtxAndJudgment? n f args | return none
  let some spec ← ctorSpec? n k | return none
  unless spec.size == args.size do return none
  let hasPhrase := spec.any fun
    | .sameCtxPhrase | .oneArgBinder _ | .openPhrase _ | .closedPhrase _ => true
    | _ => false
  unless hasPhrase do return none
  let d ← envOf eid
  let ctx := args[k]!
  let mut out := #[]
  let mut anyPhraseChanged := false
  for i in [0:args.size] do
    if i == k then
      out := out.push d.tgt
    else
      let arg' ← fieldWithSpec eid ctx args i spec[i]!
      match spec[i]! with
      | .sameCtxPhrase | .oneArgBinder _ | .openPhrase _ | .closedPhrase _ =>
          if arg' != args[i]! then anyPhraseChanged := true
      | _ => pure ()
      out := out.push arg'
  unless anyPhraseChanged do return none
  return some (mkAppN f out)

partial def matchesCallWrapper (eid : Nat) (e candidate : Expr) : M Bool := do
  let some (src, judg, callee, levels, _) ← unfoldedCallAssign? e | return false
  let some (src', judg', callee', levels', _) ← unfoldedCallAssign? candidate | return false
  unless src == src' && judg == judg' && callee == callee' && levels.size == levels'.size do
    return false
  for i in [0:levels.size] do
    let (b1, in1, v1) := levels[i]!
    let (b2, in2, v2) := levels'[i]!
    unless b1 == b2 && in1 == in2 do return false
    if (← realize eid v1) != v2 then return false
  return true

partial def originalLeaf (eid : Nat) (e : Expr) (judgment? : Option Expr) : M Expr := do
  let d ← envOf eid
  let arguments := (← canonicalArguments eid)[0]!
  let j? ← match judgment? with
    | some j => pure (some j)
    | none => phraseJudgmentOfType? (← inferType e)
  if let some judgment := j? then
    let res := mkApp5 (mkConst ``Phrase.call) d.src d.tgt judgment e arguments
    if res.hasMVar then return ← instantiateMVars res
    return res
  instantiateMVars (← mkAppM ``Phrase.call #[e, arguments])

partial def leaf (eid : Nat) (n : Name) (f : Expr) (args : Array Expr) (e : Expr) : M Expr := do
  let d ← envOf eid
  if n.isAnonymous || n == `RePPL.Ch.Meaning.Memo.Recursive.certifiedFetch ||
      n == `RePPL.Ch.Meaning.Memo.Recursive.certifiedFetchCode then
    if d.isIdent then return e
    return ← originalLeaf eid e none
  if (SubstRule.lookup (← getEnv) n args.size).isSome then
    let input ← realize eid args.back!
    if d.isIdent && input == args.back! then return e
    return mkAppN f ((args.set! 0 d.tgt).set! (args.size - 1) input)
  if d.isIdent then
    let identCand? ←
      try leafIdentCandidate? eid n f args
      catch error => if error.isRuntime then throw error else pure none
    if let some candidate := identCand? then
      return candidate
    return e
  let info? ←
    try some <$> leafCandidateInfo eid n f args e
    catch error => if error.isRuntime then throw error else pure none
  let some (cand?, judgment) := info?
    | return ← originalLeaf eid e none
  let original ← originalLeaf eid e (some judgment)
  let some candidate := cand? | return original
  if original.hasMVar || candidate.hasMVar then return original
  if ← matchesCallWrapper eid e candidate then
    return candidate
  if ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) original candidate) then
    return candidate
  return original

partial def step (eid : Nat) (e : Expr) : M Expr := do
  let e ← administrativeHead e
  let f := e.getAppFn
  let args := e.getAppArgs
  let n ← match f with
    | .const n _ => pure n
    | .fvar _ => pure Name.anonymous
    | .proj .. => pure Name.anonymous
    | _ => throwError "realize: head {f}"
  if n == ``Phrase.var then
    return ← image eid (← varIndex args[2]!)
  if ← isPhraseCtor n then
    return ← rebuild eid 0 f args
  let d ← envOf eid
  if n == ``Phrase.subst then
    let (tys, suffix) ← ctxSpine args[0]!
    let inner ← pushEnv {
      src := suffix[0]!, tgt := d.tgt, srcTys := tys, srcSuffix := suffix
      tgtTys := d.tgtTys, tgtSuffix := d.tgtSuffix, kind := .subst eid args[4]! }
    return ← realize inner args[2]!
  if n == `RePPL.Ch.Syntax.Core.Phrase.call then
    let (tys, suffix) ← ctxSpine args[0]!
    let sub := mkApp3 (mkConst `RePPL.Ch.Syntax.Binding.Assignment.substitution)
      args[0]! args[1]! args[4]!
    let inner ← pushEnv {
      src := suffix[0]!, tgt := d.tgt, srcTys := tys, srcSuffix := suffix
      tgtTys := d.tgtTys, tgtSuffix := d.tgtSuffix, kind := .subst eid sub }
    return ← realize inner args[3]!
  if n == ``Phrase.rename then
    let (tys, suffix) ← ctxSpine args[0]!
    let inner ← pushEnv {
      src := suffix[0]!, tgt := d.tgt, srcTys := tys, srcSuffix := suffix
      tgtTys := d.tgtTys, tgtSuffix := d.tgtSuffix, kind := .rename eid args[4]! }
    return ← realize inner args[2]!
  if n == ``Phrase.weaken then
    let (tys, suffix) ← ctxSpine args[0]!
    let inner ← pushEnv {
      src := suffix[0]!, tgt := d.tgt, srcTys := tys, srcSuffix := suffix
      tgtTys := d.tgtTys, tgtSuffix := d.tgtSuffix, kind := .drop eid }
    return ← realize inner args[3]!
  if (← shouldDelta (← get).config n) || Lean.isRecCore (← getEnv) n then
    let reduced ← reduceHead (← get).config e
    if reduced != e then
      return ← realize eid reduced
  leaf eid n f args e

partial def realize (eid : Nat) (e : Expr) : M Expr := do
  if let .mdata data inner := e then return .mdata data (← realize eid inner)
  if let some r := (← get).memo.get? (eid, e) then return r
  if (← envOf eid).isIdent && (← get).knownReady e then
    modify fun s => { s with memo := s.memo.insert (eid, e) e }
    return e
  let r ← step eid e
  modify fun s => { s with memo := s.memo.insert (eid, e) r }
  return r

partial def imageProof (eid i : Nat) : M Expr := do
  if let some found := (← get).imageCertificates.get? (eid, i) then return found
  let d ← envOf eid
  let ready ← image eid i
  let proof ← match d.kind with
    | .ident | .shift => mkEqRefl ready
    | .subst parent substitution => do
        let value ← match (← get).substValues.get? (eid, i) with
          | some v => pure v
          | none => reduceHead (← get).config (mkApp2 substitution d.srcTys[i]! (mkVarAt d.srcTys d.srcSuffix i))
        mkAppM ``Materialization.SubstInto.sound #[← prove parent value]
    | .rename parent map => do
        let j ← match (← get).renameTargets.get? (eid, i) with
          | some j => pure j
          | none => varIndex (mkApp2 map d.srcTys[i]! (mkVarAt d.srcTys d.srcSuffix i))
        imageProof parent j
    | .drop parent => imageProof parent (i + 1)
    | .lift parent ty => do
        if i == 0 then mkEqRefl ready
        else do
          let previous ← imageProof parent (i - 1)
          let value ← image parent (i - 1)
          let original ← envOf parent
          let judgment := mkApp (mkConst ``Judgment.val) d.srcTys[i]!
          let body := mkAppN (mkConst ``Phrase.weaken)
            #[original.tgt, judgment, ty, .bvar 0]
          let moved ← mkCongrArg (.lam `image (← inferType value) body .default) previous
          let rename ← mkAppOptM ``Renaming.weaken #[some original.tgt, some ty]
          let through ← mkAppM ``Phrase.subst_ofRenaming #[value, rename]
          let shifted ← mkAppM ``Materialization.SubstInto.sound
            #[← prove (← shiftEnv parent ty) value]
          let next ← mkEqTrans (← mkEqSymm through) shifted
          mkEqTrans moved next
  modify fun s => { s with imageCertificates := s.imageCertificates.insert (eid, i) proof }
  return proof

partial def environmentProof (eid : Nat) : M Expr := do
  if let some found := (← get).environmentCertificates.get? eid then return found
  let d ← envOf eid
  let arguments ← canonicalArguments eid
  let select (index : Nat) : Expr := Id.run do
    let mut boundVar := Expr.bvar 0
    for k in [0:index] do
      let j := index - 1 - k
      boundVar := mkApp4 (mkConst ``Var.tail) d.srcSuffix[j+1]!
        (.bvar 1) d.srcTys[j]! boundVar
    let body := mkApp2 d.substitution (.bvar 1) boundVar
    let domain := mkApp2 (mkConst ``Var) d.srcSuffix[index]! (.bvar 0)
    return .lam `ty (mkConst ``RePPL.Ch.Syntax.Type.Ty)
      (.lam `v domain body .default) .implicit
  let mut proof := mkAppN (mkConst ``Materialization.Images.nil)
    #[d.tgt, select d.srcTys.size]
  for k in [0:d.srcTys.size] do
    let i := d.srcTys.size - 1 - k
    proof := mkAppN (mkConst ``Materialization.Images.cons)
      #[d.srcSuffix[i+1]!, d.tgt, d.srcTys[i]!, select i, arguments[i+1]!,
        ← image eid i, ← imageProof eid i, proof]
  modify fun s => { s with environmentCertificates := s.environmentCertificates.insert eid proof }
  return proof

partial def prove (eid : Nat) (expression : Expr) : M Expr := do
  if let .mdata _ inner := expression then return ← prove eid inner
  if let some found := (← get).certificates.get? (eid, expression) then return found
  let d ← envOf eid
  let ready ← realize eid expression
  let (_, judgment) ← phraseIndices expression
  let proof ←
    if d.isIdent && expression == ready then
      match ← identityProof eid with
      | some same =>
          pure (some (mkAppN (mkConst ``Materialization.SubstInto.identity)
            #[d.src, d.substitution, same, judgment, expression]))
      | none => pure none
    else pure none
  let proof ← match proof with
    | some found => pure found
    | none => proveStep eid expression ready judgment
  modify fun s => { s with certificates := s.certificates.insert (eid, expression) proof }
  return proof

partial def proveStep (eid : Nat) (expression ready judgment : Expr) : M Expr := do
  let expression ← administrativeHead expression
  let d ← envOf eid
  let f := expression.getAppFn
  let args := expression.getAppArgs
  let name ← match f with
    | .const name _ => pure name
    | .fvar _ => pure Name.anonymous
    | .proj .. => pure Name.anonymous
    | _ => throwError "materialize: unsupported phrase head"
  if name == ``Phrase.var then
    return mkAppN (mkConst ``Materialization.SubstInto.var)
      #[d.src, d.tgt, d.substitution, args[1]!, args[2]!, ready,
        ← imageProof eid (← varIndex args[2]!)]
  if ← isPhraseCtor name then
    if let some spec ← ctorSpec? name then
      if spec.size == args.size then
        let readyArgs := ready.consumeMData.getAppArgs
        let mut parameters := #[d.src, d.tgt, d.substitution]
        let mut premises := #[]
        for index in [1:args.size] do
          let argument := args[index]!
          parameters := parameters.push argument
          match spec[index]! with
          | .sameCtxPhrase =>
              parameters := parameters.push readyArgs[index]!
              premises := premises.push (← prove eid argument)
          | .oneArgBinder k =>
              parameters := parameters.push readyArgs[index]!
              let child ← liftEnv eid (← normalIndex args[k]!)
              premises := premises.push (← prove child argument)
          | .openPhrase tmpl =>
              parameters := parameters.push readyArgs[index]!
              let context := tmpl.instantiateRev (args.extract 0 index)
              let some binders ← peel context args[0]!
                | throwError "materialize: unsupported child context in {name} at {index}"
              let mut child := eid
              for ty in binders.reverse do child ← liftEnv child (← normalIndex ty)
              premises := premises.push (← prove child argument)
          | .closedPhrase tmpl =>
              parameters := parameters.push readyArgs[index]!
              let context := tmpl.instantiateRev (args.extract 0 index)
              let (tys, suffix) ← ctxSpine context
              let closedEid ← pushEnv
                { src := suffix[0]!, tgt := suffix[0]!, srcTys := tys, srcSuffix := suffix
                  tgtTys := tys, tgtSuffix := suffix, kind := .ident }
              premises := premises.push (← prove closedEid argument)
          | .ctx | .index | .other => pure ()
        let .str _ last := name | throwError "materialize: unnamed constructor"
        let constructor := Name.str ``Materialization.SubstInto last
        return mkAppN (mkConst constructor) (parameters ++ premises)
    let info ← getConstInfo name
    let startTelescope := info.type.instantiateLevelParams info.levelParams f.constLevels!
    let ctxDom := mkApp (mkConst ``List [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
    return ← withLocalDeclD `_ctx ctxDom fun ctxFVar => do
      let mut parameters := #[d.src, d.tgt, d.substitution]
      let mut premises := #[]
      let mut telescope := startTelescope
      let mut abstractTelescope := startTelescope
      for index in [0:args.size] do
        let .forallE _ domain body _ ← whnfR telescope
          | throwError "materialize: constructor telescope ended"
        let .forallE _ abstractDomain abstractBody _ ← whnfR abstractTelescope
          | throwError "materialize: constructor telescope ended"
        let argument := args[index]!
        if index > 0 then
          parameters := parameters.push argument
          if let some context ← phraseContext? domain then
            parameters := parameters.push ready.consumeMData.getAppArgs[index]!
            if abstractDomain.containsFVar ctxFVar.fvarId! then
              let some binders ← peel context args[0]!
                | throwError "materialize: unsupported child context in {name} at {index}"
              let mut child := eid
              for ty in binders.reverse do child ← liftEnv child (← normalIndex ty)
              premises := premises.push (← prove child argument)
            else
              let (tys, suffix) ← ctxSpine context
              let closedEid ← pushEnv
                { src := suffix[0]!, tgt := suffix[0]!, srcTys := tys, srcSuffix := suffix
                  tgtTys := tys, tgtSuffix := suffix, kind := .ident }
              premises := premises.push (← prove closedEid argument)
        telescope := body.instantiate1 argument
        abstractTelescope := abstractBody.instantiate1 (if index == 0 then ctxFVar else argument)
      let .str _ last := name | throwError "materialize: unnamed constructor"
      let constructor := Name.str ``Materialization.SubstInto last
      return mkAppN (mkConst constructor) (parameters ++ premises)
  if name == `RePPL.Ch.Syntax.Core.Phrase.call then
    let source := args[0]!
    let (tys, suffix) ← ctxSpine source
    let sub := mkApp3 (mkConst `RePPL.Ch.Syntax.Binding.Assignment.substitution)
      source args[1]! args[4]!
    let inner ← pushEnv {
      src := suffix[0]!, tgt := d.tgt, srcTys := tys, srcSuffix := suffix
      tgtTys := d.tgtTys, tgtSuffix := d.tgtSuffix, kind := Kind.subst eid sub }
    return mkAppN (mkConst ``Materialization.SubstInto.substituted)
      #[source, d.src, d.tgt, sub, d.substitution, judgment, args[3]!, ready,
        ← prove inner args[3]!]
  if name == ``Phrase.subst || name == ``Phrase.rename || name == ``Phrase.weaken then
    let source := args[0]!
    let (tys, suffix) ← ctxSpine source
    let kind := if name == ``Phrase.subst then Kind.subst eid args[4]!
      else if name == ``Phrase.rename then Kind.rename eid args[4]!
      else Kind.drop eid
    let inner ← pushEnv {
      src := suffix[0]!, tgt := d.tgt, srcTys := tys, srcSuffix := suffix
      tgtTys := d.tgtTys, tgtSuffix := d.tgtSuffix, kind }
    if name == ``Phrase.subst then
      return mkAppN (mkConst ``Materialization.SubstInto.substituted)
        #[source, d.src, d.tgt, args[4]!, d.substitution, judgment, args[2]!, ready,
          ← prove inner args[2]!]
    let phrase := if name == ``Phrase.rename then args[2]! else args[3]!
    let rename ← if name == ``Phrase.rename then pure args[4]!
      else mkAppOptM ``Renaming.weaken #[some source, some args[2]!]
    return mkAppN (mkConst ``Materialization.SubstInto.renamed)
      #[source, d.src, d.tgt, rename, d.substitution, judgment, phrase, ready,
        ← prove inner phrase]
  if (← shouldDelta (← get).config name) || Lean.isRecCore (← getEnv) name then
    let reduced ← reduceHead (← get).config expression
    if reduced != expression then return ← prove eid reduced
  if expression == ready then
    if let some same ← identityProof eid then
      return mkAppN (mkConst ``Materialization.SubstInto.identity)
        #[d.src, d.substitution, same, judgment, expression]
  if let some rule := SubstRule.lookup (← getEnv) name args.size then
    unless ready.consumeMData.isAppOfArity name args.size do
      throwError "materialize: expected substitution through {name}"
    let input := args.back!
    let inputEq ← mkAppM ``Materialization.SubstInto.sound #[← prove eid input]
    let law := mkAppN (mkConst rule f.constLevels!) (args.extract 1 (args.size - 1))
    let substEq := mkApp4 law d.src d.tgt d.substitution input
    let same ← mkEqTrans substEq (← mkCongrArg ready.consumeMData.appFn! inputEq)
    return mkAppN (mkConst ``Materialization.SubstInto.equation)
      #[d.src, d.tgt, d.substitution, judgment, expression, ready, same]
  if let some idSame ← identityProof eid then
    let readyClean := ready.consumeMData
    let readyArgs := readyClean.getAppArgs
    if readyClean.getAppFn == f && readyArgs.size == args.size then
      if let some (k, _) ← leafCtxAndJudgment? name f args then
        if let some spec ← ctorSpec? name k then
          if spec.size == args.size then
            let mut curL := f
            let mut curR := f
            let mut eq? : Option Expr := none
            let mut ok := true
            for i in [0:args.size] do
              let aL := args[i]!
              let aR := readyArgs[i]!
              let child? : Option Nat ← match spec[i]! with
                | .sameCtxPhrase => pure (some eid)
                | .oneArgBinder binderIdx => pure (some (← liftEnv eid (← normalIndex args[binderIdx]!)))
                | .openPhrase tmpl =>
                    let context := tmpl.instantiateRev (args.extract 0 i)
                    match ← peel context args[k]! with
                    | some binders =>
                        let mut child := eid
                        for ty in binders.reverse do child ← liftEnv child (← normalIndex ty)
                        pure (some child)
                    | none => pure none
                | .closedPhrase tmpl =>
                    let context := tmpl.instantiateRev (args.extract 0 i)
                    let (tys, suffix) ← ctxSpine context
                    let closedEid ← pushEnv
                      { src := suffix[0]!, tgt := suffix[0]!, srcTys := tys, srcSuffix := suffix
                        tgtTys := tys, tgtSuffix := suffix, kind := .ident }
                    pure (some closedEid)
                | .ctx | .index | .other => pure none
              match child? with
              | some childEid =>
                  if aL == aR then
                    if let some h := eq? then
                      eq? := some (← mkCongrFun h aL)
                  else
                    let some childId ← identityProof childEid | do ok := false; break
                    let childD ← envOf childEid
                    let childCert ← prove childEid aL
                    let (_, childJudg) ← phraseIndices aL
                    let argEq := mkAppN (mkConst ``eq_of_id_substInto)
                      #[childD.src, childD.substitution, childId, childJudg, aL, aR, childCert]
                    match eq? with
                    | none =>
                        if curL == curR then
                          eq? := some (← mkCongrArg curL argEq)
                        else
                          let fnEq ← mkExpectedTypeHint (← mkEqRefl curR) (← mkEq curL curR)
                          eq? := some (← mkCongr fnEq argEq)
                    | some h =>
                        eq? := some (← mkCongr h argEq)
              | none =>
                  if let some h := eq? then
                    eq? := some (← mkCongrFun h aR)
              curL := .app curL aL
              curR := .app curR aR
            if ok then
              let exprEq ← match eq? with
                | some h => pure h
                | none => mkExpectedTypeHint (← mkEqRefl ready) (← mkEq expression ready)
              let same := mkAppN (mkConst ``subst_of_id_eq)
                #[d.src, d.substitution, idSame, judgment, expression, ready, exprEq]
              return mkAppN (mkConst ``Materialization.SubstInto.equation)
                #[d.src, d.tgt, d.substitution, judgment, expression, ready, same]
    return mkAppN (mkConst ``Materialization.SubstInto.identity)
      #[d.src, d.substitution, idSame, judgment, expression]
  if ready.consumeMData.getAppFn == f then
    if let some (src, judg, callee, levels, baseSubst) ← unfoldedCallAssign? expression then
      if let some (src', judg', callee', levels', baseSubst') ← unfoldedCallAssign? ready then
        if src == src' && judg == judg' && callee == callee' && levels.size == levels'.size then
          let nilCtx := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
          let mut curOrig := mkApp3 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.base) d.src nilCtx baseSubst
          let mut curReady := mkApp3 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.base) d.tgt nilCtx baseSubst'
          let mut assignEq := mkAppN (mkConst ``assign_subst_base_nil)
            #[d.src, d.tgt, baseSubst, d.substitution, baseSubst']
          let mut ok := true
          for idx in [0:levels.size] do
            let i := levels.size - 1 - idx
            let (bound, inner, val) := levels[i]!
            let (bound', inner', val') := levels'[i]!
            if bound != bound' || inner != inner' then
              ok := false
              break
            let valCert ← prove eid val
            let valEq ← mkAppM ``Materialization.SubstInto.sound #[valCert]
            assignEq := mkAppN (mkConst ``assign_subst_cons_congr)
              #[inner, d.src, d.tgt, bound, val, val', curOrig, curReady, d.substitution, valEq, assignEq]
            curOrig := mkApp5 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.cons) d.src bound inner val curOrig
            curReady := mkApp5 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.cons) d.tgt bound inner val' curReady
          if ok then
            let same := mkAppN (mkConst ``subst_call_assignment)
              #[src, d.src, d.tgt, judg, callee, curOrig, curReady, d.substitution, assignEq]
            return mkAppN (mkConst ``Materialization.SubstInto.equation)
              #[d.src, d.tgt, d.substitution, judgment, expression, ready, same]
  let arguments := (← canonicalArguments eid)[0]!
  let same := mkAppN (mkConst ``Materialization.Images.call)
    #[d.src, d.tgt, d.substitution, arguments, judgment, expression, ← environmentProof eid]
  return mkAppN (mkConst ``Materialization.SubstInto.equation)
    #[d.src, d.tgt, d.substitution, judgment, expression, ready, same]

end

def realizeTop (e : Expr) (config : Config := {})
    (knownReady : Expr → Bool := fun _ => false) : MetaM (Expr × St) := do
  let (c, _) ← phraseIndices e
  let run : M Expr := do
    let (tys, suffix) ← ctxSpine c
    let eid ← pushEnv
      { src := suffix[0]!
        tgt := suffix[0]!
        srcTys := tys
        srcSuffix := suffix
        tgtTys := tys
        tgtSuffix := suffix
        kind := .ident }
    realize eid e
  run.run { config, knownReady }

/-- Bring a phrase to constructors: push its binding operations (`subst`,
`rename`, `weaken`) to its variables and leaves, and evaluate the definitions
the configuration unfolds. Returns the phrase and a proof that it equals the
original. Metadata on a phrase, such as a binder's mark, stays on the phrase it
becomes: a node the materialiser rebuilds keeps its marks. Marks change neither
the result nor the proof, and the caches key on phrases without them. -/
def certified (raw : Expr) (config : Config := {})
    (knownReady : Expr → Bool := fun _ => false) : MetaM (Expr × Expr) := do
  if raw.hasMVar || raw.hasLooseBVars then
    throwError "materialize: the phrase is not determined"
  let (ready, state) ← realizeTop raw config knownReady
  if raw == ready then return (raw, ← mkEqRefl raw)
  let (certificate, _) ← (prove 0 raw).run state
  let (ctx, judgment) ← phraseIndices raw
  let proof := mkAppN (mkConst ``Materialization.SubstInto.realized)
    #[ctx, judgment, raw, ready, certificate]
  return (ready, proof)


end RePPL.Ch.Syntax.Binding.Materialize

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
