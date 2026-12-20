module

public meta import RePPL.Ch.Surface.Call
public import RePPL.Inference.Memo.Compile.Hole
public meta import RePPL.Inference.Memo.Compile.Hole
public import RePPL.Ch.Cps.Promote
public meta import RePPL.Ch.Cps.Promote
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.SubExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.SubExpr
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

namespace CpsMeta

meta def mkTupleTy (captures : Array Expr) : Expr :=
  captures.foldr
    (fun ty acc => mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) ty acc)
    (mkConst ``RePPL.Ch.Syntax.Type.Ty.unit)

inductive MetaLayout where
  | leaf (captures : Array Expr)
  | node (left right : MetaLayout)

meta def MetaLayout.comb (sites : Array (Array Expr)) : MetaLayout :=
  if sites.isEmpty then .leaf #[]
  else
    let rec go (i : Nat) : MetaLayout :=
      if i + 1 >= sites.size then .leaf sites[i]!
      else .node (.leaf sites[i]!) (go (i + 1))
    go 0

meta def MetaLayout.rightFrom (sites : Array (Array Expr)) (start : Nat) : MetaLayout :=
  if start + 1 >= sites.size then .leaf sites[start]!
  else .node (.leaf sites[start]!) (rightFrom sites (start + 1))

meta def MetaLayout.frameTy : MetaLayout → Expr
  | .leaf cs => mkTupleTy cs
  | .node l r => mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.sum) l.frameTy r.frameTy

meta def MetaLayout.toExpr : MetaLayout → Expr
  | .leaf cs => mkApp (mkConst ``RePPL.Ch.Defun.Records.Layout.leaf) (literalContext cs)
  | .node l r => mkApp2 (mkConst ``RePPL.Ch.Defun.Records.Layout.node) l.toExpr r.toExpr

inductive MetaPath where
  | here
  | left (inner : MetaPath)
  | right (inner : MetaPath)

meta def MetaPath.toExpr : MetaLayout → MetaPath → Expr
  | .leaf cs, .here => mkApp (mkConst ``RePPL.Ch.Defun.Records.Layout.Path.here) (literalContext cs)
  | .node l r, .left p =>
      mkApp3 (mkConst ``RePPL.Ch.Defun.Records.Layout.Path.left) l.toExpr r.toExpr (toExpr l p)
  | .node l r, .right p =>
      mkApp3 (mkConst ``RePPL.Ch.Defun.Records.Layout.Path.right) l.toExpr r.toExpr (toExpr r p)
  | _, _ => mkApp (mkConst ``RePPL.Ch.Defun.Records.Layout.Path.here) (literalContext #[])

meta def pathAtComb (numSites idx : Nat) : Option MetaPath :=
  if numSites == 1 && idx == 0 then some .here
  else if numSites >= 2 then
    if idx == 0 then some (.left .here)
    else (pathAtComb (numSites - 1) (idx - 1)).map .right
  else none

meta def injectFrame (ctx : Expr) : MetaLayout → MetaPath → Expr → Expr
  | .leaf _, .here, val => val
  | .node l r, .left p, val =>
      mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.inl) ctx l.frameTy r.frameTy
        (injectFrame ctx l p val)
  | .node l r, .right p, val =>
      mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.inr) ctx l.frameTy r.frameTy
        (injectFrame ctx r p val)
  | _, _, val => val

structure MetaScope where
  outerTys : Array Expr
  stackTy : Expr
  localTys : Array Expr
  sourceTys : Array Expr
  targetTys : Array Expr
  sourceMap : Array Nat
  targetMap : Array Nat
  againIdx : Nat
  stackIdx : Nat
  captures : Array Expr
  scopeExpr : Expr := default

meta def MetaScope.root (outerTys : Array Expr) (stateTy resultTy stackTy : Expr) : MetaScope :=
  let sfin := mkConst ``RePPL.Ch.Syntax.Type.Grade.sfin
  let againTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.arrow) stateTy
    (mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.thunk) sfin resultTy)
  let localTys := #[stateTy] ++ outerTys
  let sourceTys := #[stateTy, againTy] ++ outerTys
  let targetTys := #[stateTy, stackTy] ++ outerTys
  let skipOne := #[0] ++ (Array.range outerTys.size).map (· + 2)
  { outerTys
    stackTy
    localTys
    sourceTys
    targetTys
    sourceMap := skipOne
    targetMap := skipOne
    againIdx := 1
    stackIdx := 1
    captures := #[stateTy] }

meta def MetaScope.cons (s : MetaScope) (bound : Expr) : MetaM MetaScope := do
  return { s with
    localTys := #[bound] ++ s.localTys
    sourceTys := #[bound] ++ s.sourceTys
    targetTys := #[bound] ++ s.targetTys
    sourceMap := #[0] ++ s.sourceMap.map (· + 1)
    targetMap := #[0] ++ s.targetMap.map (· + 1)
    againIdx := s.againIdx + 1
    stackIdx := s.stackIdx + 1
    captures := #[bound] ++ s.captures }

meta def MetaScope.over (s : MetaScope) : MetaM MetaScope := do
  return { s with
    targetTys := #[s.stackTy] ++ s.targetTys
    targetMap := s.targetMap.map (· + 1)
    stackIdx := 0 }

meta def MetaScope.base (s : MetaScope) : MetaScope :=
  let newTargetTys := #[s.stackTy] ++ s.outerTys
  { outerTys := s.outerTys
    stackTy := s.stackTy
    localTys := s.outerTys
    sourceTys := s.sourceTys
    targetTys := newTargetTys
    sourceMap := (Array.range s.outerTys.size).map fun k => s.sourceMap[s.captures.size + k]!
    targetMap := (Array.range s.outerTys.size).map (· + 1)
    againIdx := s.againIdx
    stackIdx := 0
    captures := #[] }

meta def MetaScope.keepOne (s : MetaScope) (bound : Expr) (srcIdx : Nat) : MetaM MetaScope := do
  return { s with
    localTys := #[bound] ++ s.localTys
    targetTys := #[bound] ++ s.targetTys
    sourceMap := #[srcIdx] ++ s.sourceMap
    targetMap := #[0] ++ s.targetMap.map (· + 1)
    stackIdx := s.stackIdx + 1
    captures := #[bound] ++ s.captures }

meta def MetaScope.narrow (s : MetaScope) (liveIndices : Array Nat) :
    MetaM (MetaScope × Array Nat) := do
  let mut narrowed := s.base
  for k in [0:liveIndices.size] do
    let idx := liveIndices[liveIndices.size - 1 - k]!
    narrowed ← narrowed.keepOne s.localTys[idx]! s.sourceMap[idx]!
  let embedMap := liveIndices.map (fun idx => s.targetMap[idx]!) ++
    #[s.stackIdx] ++
    (Array.range s.outerTys.size).map (fun k => s.targetMap[s.captures.size + k]!)
  return (narrowed, embedMap)

meta def MetaScope.rootWithExpr (outerTys : Array Expr) (ctxExpr stateTy resultTy layoutExpr stackTy : Expr) :
    MetaScope :=
  { MetaScope.root outerTys stateTy resultTy stackTy with
    scopeExpr := mkApp4 (mkConst ``RePPL.Ch.Cps.Translate.Scope.root)
      stateTy resultTy layoutExpr ctxExpr }

meta def MetaScope.consWithExpr (s : MetaScope) (bound : Expr) : MetaM MetaScope := do
  let next ← s.cons bound
  return { next with scopeExpr := ← mkAppM ``RePPL.Ch.Cps.Translate.Scope.cons #[s.scopeExpr, bound] }

meta def MetaScope.overWithExpr (s : MetaScope) : MetaM MetaScope := do
  let next ← s.over
  return { next with scopeExpr := ← mkAppM ``RePPL.Ch.Cps.Translate.Scope.over #[s.scopeExpr] }

meta def MetaScope.narrowWithExpr (s : MetaScope) (liveIndices : Array Nat) :
    MetaM (MetaScope × Expr × Expr) := do
  let (narrowed, _) ← s.narrow liveIndices
  let localCtx := literalContext s.localTys
  let keptTys := liveIndices.map (s.localTys[·]!)
  let keptCtx := literalContext keptTys
  let mut keepExpr := mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.empty) localCtx
  for k in [0:liveIndices.size] do
    let pos := liveIndices.size - 1 - k
    let idx := liveIndices[pos]!
    let ty := s.localTys[idx]!
    let suffixCtx := literalContext (keptTys.extract (pos + 1))
    keepExpr := mkApp5 (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.extend)
      suffixCtx localCtx ty keepExpr (literalVariable s.localTys idx)
  let scopeExpr ← mkAppM ``RePPL.Ch.Cps.Translate.Scope.narrow #[s.scopeExpr, keptCtx, keepExpr]
  return ({ narrowed with scopeExpr }, keptCtx, keepExpr)

meta initialize ctorChildSpecs :
    RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap Name (Option (Array (Option Expr))))) ←
  RePPL.Meta.Invocation.Cache.new

meta def ctorChildTemplate? (n : Name) : MetaM (Option (Array (Option Expr))) := do
  let cache ← ctorChildSpecs.current (IO.mkRef {})
  if let some found := (← cache.get).find? n then return found
  let spec? ← (do
    let env ← getEnv
    let some (.ctorInfo info) := env.find? n | return none
    unless info.induct == ``RePPL.Ch.Syntax.Core.Phrase && info.levelParams.isEmpty do return none
    forallTelescope info.type fun xs _ => do
      if xs.isEmpty then return none
      let ctxVar := xs[0]!
      let mut out := #[none]
      for i in [1:xs.size] do
        let dom ← whnfR (← inferType xs[i]!)
        if dom.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 then
          let c := dom.appFn!.appArg!
          if c.containsFVar ctxVar.fvarId! then
            out := out.push (some (c.abstract (xs.extract 0 i)))
          else
            out := out.push none
        else if dom.containsFVar ctxVar.fvarId! then
          return none
        else
          out := out.push none
      return some out)
  cache.modify (·.insert n spec?)
  return spec?

meta def peelTemplateBinders (tmpl : Expr) (args : Array Expr) (i : Nat) : Option (Array Expr) := Id.run do
  let mut cur := tmpl.instantiateRev (args.extract 0 i)
  let mut bounds := #[]
  while cur != args[0]! do
    if cur.isAppOfArity ``List.cons 3 then
      bounds := bounds.push cur.appFn!.appArg!
      cur := cur.appArg!
    else
      return none
  return some bounds

meta def varDepth? (v : Expr) : Option Nat := Id.run do
  let mut cur := v.consumeMData
  let mut d := 0
  while cur.isAppOf ``RePPL.Ch.Syntax.Core.Var.tail do
    d := d + 1
    cur := cur.appArg!.consumeMData
  if cur.isAppOf ``RePPL.Ch.Syntax.Core.Var.head then some d else none

meta def writtenCall? (e : Expr) :
    Option (RePPL.Ch.Surface.Call × Array (Expr × Expr × Expr)) := do
  let call ← RePPL.Ch.Surface.Call.read? e
  guard (!call.callee.hasMVar && !call.callee.hasLooseBVars)
  let mut cur := call.arguments.consumeMData
  let mut levels := #[]
  while cur.isAppOfArity ``RePPL.Ch.Syntax.Binding.Assignment.cons 5 do
    let args := cur.getAppArgs
    levels := levels.push (args[2]!, args[1]!, args[3]!)
    cur := args[4]!.consumeMData
  guard (cur.isAppOfArity ``RePPL.Ch.Syntax.Binding.Assignment.nil 1 ||
    cur.isAppOfArity ``RePPL.Ch.Syntax.Binding.Assignment.base 3)
  let .empty := RePPL.Ch.Surface.Under.baseOf cur | none
  return (call, levels)

meta def mapCallM {m : Type → Type} [Monad m] (call : RePPL.Ch.Surface.Call) (target : Expr)
    (levels : Array (Expr × Expr × Expr)) (mapValue : Nat → Expr → m Expr) : m Expr := do
  let mut arguments := mkApp3 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.base)
    target (literalContext #[]) (mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.empty) target)
  for k in [0:levels.size] do
    let index := levels.size - 1 - k
    let (inner, ty, value) := levels[index]!
    arguments := mkApp5 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.cons)
      target ty inner (← mapValue index value) arguments
  return mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.call)
    call.source target call.judgment call.callee arguments

meta partial def scanUsedVars (numSourceVars : Nat) (phrase : Expr) : MetaM (Option (Array Bool)) := do
  let used ← IO.mkRef (Array.replicate numSourceVars false)
  let seen ← IO.mkRef (({} : Std.HashMap (Nat × Expr) Unit))
  let rec visit (depth : Nat) (e : Expr) : MetaM Bool := do
    let e := e.consumeMData
    if (← seen.get).contains (depth, e) then return true
    let ok ← match e.getAppFnArgs with
      | (``RePPL.Ch.Syntax.Core.Phrase.var, #[_, _, v]) => do
          let some idx := varDepth? v | pure false
          if idx >= depth then
            let src := idx - depth
            if src < numSourceVars then
              used.modify (·.set! src true)
          pure true
      | (``RePPL.Ch.Syntax.Core.Phrase.subst, _) | (``RePPL.Ch.Syntax.Core.Phrase.call, _) => do
          let some (_, levels) := writtenCall? e | pure false
          levels.allM fun (_, _, value) => visit depth value
      | (n, args) => do
          let some spec ← ctorChildTemplate? n | pure false
          if spec.size != args.size then pure false
          else
            let mut allOk := true
            for i in [1:args.size] do
              if let some tmpl := spec[i]! then
                let some bounds := peelTemplateBinders tmpl args i | do allOk := false; break
                unless ← visit (depth + bounds.size) args[i]! do
                  allOk := false
                  break
            pure allOk
    if ok then
      seen.modify (·.insert (depth, e) ())
    return ok
  if ← visit 0 phrase then
    return some (← used.get)
  return none

meta partial def remapPhrase? (srcToLocal : Array (Option Nat)) (localTys : Array Expr) (phrase : Expr) :
    MetaM (Option Expr) := do
  let memo ← IO.mkRef (({} : Std.HashMap (Expr × Expr) Expr))
  let rec go (boundTys : Array Expr) (e : Expr) : MetaM (Option Expr) := do
    let e := e.consumeMData
    let depth := boundTys.size
    let tgtCtx := literalContext (boundTys ++ localTys)
    if let some hit := (← memo.get)[(tgtCtx, e)]? then return some hit
    let out? ← match e.getAppFnArgs with
      | (``RePPL.Ch.Syntax.Core.Phrase.var, #[_, ty, v]) => do
          let some idx := varDepth? v | pure none
          let newIdx? := if idx < depth then some idx
            else if idx - depth < srcToLocal.size then
              (srcToLocal[idx - depth]!).map (depth + ·)
            else none
          match newIdx? with
          | none => pure none
          | some newIdx =>
              let newVar := literalVariable (boundTys ++ localTys) newIdx
              pure (some (mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.var) tgtCtx ty newVar))
      | (``RePPL.Ch.Syntax.Core.Phrase.subst, _) | (``RePPL.Ch.Syntax.Core.Phrase.call, _) => do
          let some (call, levels) := writtenCall? e | pure none
          (mapCallM (m := OptionT MetaM) call tgtCtx levels (fun _ value => go boundTys value)).run
      | (n, args) => do
          let some spec ← ctorChildTemplate? n | pure none
          if spec.size != args.size then pure none
          else
            let mut newArgs := #[tgtCtx]
            let mut ok := true
            for i in [1:args.size] do
              if let some tmpl := spec[i]! then
                let some bounds := peelTemplateBinders tmpl args i | do ok := false; break
                let some child' ← go (bounds ++ boundTys) args[i]! | do ok := false; break
                newArgs := newArgs.push child'
              else
                newArgs := newArgs.push args[i]!
            if ok then pure (some (mkAppN e.getAppFn newArgs)) else pure none
    if let some out := out? then
      memo.modify (·.insert (tgtCtx, e) out)
    return out?
  go #[] phrase

meta def dropToLocal (s : MetaScope) (phrase : Expr) : MetaM (Option Expr) := do
  let mut srcToLocal : Array (Option Nat) := Array.replicate s.sourceTys.size none
  for locIdx in [0:s.sourceMap.size] do
    srcToLocal := srcToLocal.set! s.sourceMap[locIdx]! (some locIdx)
  if let some used ← scanUsedVars s.sourceTys.size phrase then
    for srcIdx in [0:s.sourceTys.size] do
      if used[srcIdx]! && srcToLocal[srcIdx]!.isNone then
        return none
    if let some mapped ← remapPhrase? srcToLocal s.localTys phrase then
      return some mapped
  let mut curPhrase := phrase
  let mut curTys := s.sourceTys
  let mut remainingSrc := Array.range s.sourceTys.size
  for k in [0:s.sourceTys.size] do
    let srcIdx := s.sourceTys.size - 1 - k
    if (s.sourceMap.findIdx? (· == srcIdx)).isNone then
      let some next ← strengthenSyntax curTys srcIdx curPhrase (pushes := true) | return none
      curPhrase := next
      curTys := eraseAt curTys srcIdx
      remainingSrc := remainingSrc.eraseIdx! srcIdx
  let images := remainingSrc.map fun srcIdx => (s.sourceMap.findIdx? (· == srcIdx)).get!
  if curTys.size == s.localTys.size && images == Array.range s.localTys.size then
    return some curPhrase
  return some (← renameSyntax curTys s.localTys images curPhrase)

meta def liveOf (s : MetaScope) (phrase : Expr) : MetaM (Array Nat) := do
  if let some used ← scanUsedVars s.sourceTys.size phrase then
    let mut live := #[]
    for idx in [0:s.captures.size] do
      if used[s.sourceMap[idx]!]! then
        live := live.push idx
    return live
  let mut live := #[]
  for idx in [0:s.captures.size] do
    if (← strengthenSyntax s.sourceTys s.sourceMap[idx]! phrase (pushes := true)).isNone then
      live := live.push idx
  return live

meta def sameTy (a b : Expr) : MetaM Bool := do
  if a == b then return true
  if !a.hasMVar && !b.hasMVar && !a.hasLooseBVars && !b.hasLooseBVars then
    return ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) a b)
  isDefEq a b

meta def callArgument? (s : MetaScope) (stateTy resultTy phrase : Expr) : MetaM (Option Expr) := do
  let p := phrase.consumeMData
  unless p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.force 4 do return none
  let pArgs := p.getAppArgs
  unless (← whnfR pArgs[1]!).isConstOf ``RePPL.Ch.Syntax.Type.Grade.sfin do return none
  unless ← sameTy pArgs[2]! resultTy do return none
  let thunk := pArgs[3]!.consumeMData
  unless thunk.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.app 5 do return none
  let tArgs := thunk.getAppArgs
  unless ← sameTy tArgs[1]! stateTy do return none
  let fn := tArgs[3]!.consumeMData
  unless fn.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 do return none
  unless (← variableIndex fn.appArg!) == s.againIdx do return none
  let some dropped ← dropToLocal s tArgs[4]! | return none
  return some dropped

meta def answerCode? (s : MetaScope) (resultTy phrase : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType phrase)
  unless ty.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do return none
  let judg ← whnfR ty.appArg!
  unless judg.isAppOfArity ``RePPL.Ch.Syntax.Core.Judgment.code 2 do return none
  let jArgs := judg.getAppArgs
  unless (← whnfR jArgs[0]!).isConstOf ``RePPL.Ch.Syntax.Type.Grade.sfin do return none
  unless ← sameTy jArgs[1]! resultTy do return none
  let some code ← dropToLocal s phrase | return none
  return some code

meta partial def sitesOfMeta (s : MetaScope) (stateTy resultTy phrase : Expr) :
    MetaM (Array (Array Expr)) := do
  if (← answerCode? s resultTy phrase).isSome then return #[]
  let p := phrase.consumeMData
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.bind 7 then
    let args := p.getAppArgs
    let first := args[1]!
    let start := args[5]!
    let rest := args[6]!
    if (← callArgument? s stateTy resultTy start).isSome then
      let live ← liveOf s phrase
      let (narrowed, _) ← s.narrow live
      let nextScope ← narrowed.cons first
      return #[narrowed.captures] ++ (← sitesOfMeta nextScope stateTy resultTy rest)
    if (← dropToLocal s start).isSome then
      let nextScope ← s.cons first
      return ← sitesOfMeta nextScope stateTy resultTy rest
    let live ← liveOf s phrase
    let (narrowed, _) ← s.narrow live
    let overScope ← narrowed.over
    let nextScope ← narrowed.cons first
    return #[narrowed.captures] ++
      (← sitesOfMeta overScope stateTy resultTy start) ++
      (← sitesOfMeta nextScope stateTy resultTy rest)
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.sumCases 8 then
    let args := p.getAppArgs
    let s1 ← s.cons args[1]!
    let s2 ← s.cons args[2]!
    return (← sitesOfMeta s1 stateTy resultTy args[6]!) ++
      (← sitesOfMeta s2 stateTy resultTy args[7]!)
  return #[]

meta partial def proveCalls? (scopeExpr : Expr) (againIdx : Nat) (phrase : Expr) :
    MetaM (Option Expr) := do
  let p := phrase.consumeMData
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
    if (← variableIndex p.appArg!) == againIdx then
      return some (← mkAppM ``RePPL.Ch.Cps.calls_var #[scopeExpr])
    return none
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.app 5 then
    let args := p.getAppArgs
    if let some sub ← proveCalls? scopeExpr againIdx args[3]! then
      return some (← mkAppM ``RePPL.Ch.Cps.calls_app_left #[args[4]!, sub])
    return none
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.force 4 then
    let args := p.getAppArgs
    if let some sub ← proveCalls? scopeExpr againIdx args[3]! then
      return some (← mkAppM ``RePPL.Ch.Cps.calls_force #[sub])
    return none
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.lift 3 then
    let args := p.getAppArgs
    if let some sub ← proveCalls? scopeExpr againIdx args[2]! then
      return some (← mkAppM ``RePPL.Ch.Cps.calls_lift #[sub])
    return none
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.bind 7 then
    let args := p.getAppArgs
    if let some sub ← proveCalls? scopeExpr againIdx args[5]! then
      return some (← mkAppM ``RePPL.Ch.Cps.calls_bind_left #[args[6]!, sub])
    let nextScope ← mkAppM ``RePPL.Ch.Cps.Translate.Scope.cons #[scopeExpr, args[1]!]
    if let some sub ← proveCalls? nextScope (againIdx + 1) args[6]! then
      return some (← mkAppM ``RePPL.Ch.Cps.calls_bind_right #[args[5]!, sub])
    return none
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.sumCases 8 then
    let args := p.getAppArgs
    let s1 ← mkAppM ``RePPL.Ch.Cps.Translate.Scope.cons #[scopeExpr, args[1]!]
    if let some sub ← proveCalls? s1 (againIdx + 1) args[6]! then
      return some (← mkAppM ``RePPL.Ch.Cps.calls_sumCases_left #[args[5]!, args[7]!, sub])
    let s2 ← mkAppM ``RePPL.Ch.Cps.Translate.Scope.cons #[scopeExpr, args[2]!]
    if let some sub ← proveCalls? s2 (againIdx + 1) args[7]! then
      return some (← mkAppM ``RePPL.Ch.Cps.calls_sumCases_right #[args[5]!, args[6]!, sub])
    return none
  return none

meta def materializeStep (raw : Expr) : MetaM (Expr × Expr) :=
  RePPL.Ch.Syntax.Binding.Materialize.Cache.certified raw cpsMaterializeConfig

meta def certifyEq (raw expected : Expr) : MetaM Expr :=
  certifyRenameEq raw expected

meta def mkLookupHEq (bodiesExpr pathExpr siteBody : Expr) : MetaM Expr := do
  let lhs := mkApp bodiesExpr pathExpr
  let lhsTy ← inferType lhs
  let siteTy ← inferType siteBody
  let u ← getLevel siteTy
  let heqTy := mkApp4 (mkConst ``HEq [u]) lhsTy lhs siteTy siteBody
  mkExpectedTypeHint (mkApp2 (mkConst ``HEq.refl [u]) siteTy siteBody) heqTy

meta def mkSourceMap (scopeExpr : Expr) : MetaM Expr :=
  pure (.proj ``RePPL.Ch.Cps.Translate.Scope 0 scopeExpr)

meta def mkTargetMap (scopeExpr : Expr) : MetaM Expr :=
  pure (.proj ``RePPL.Ch.Cps.Translate.Scope 1 scopeExpr)

meta def mkAgainVar (scopeExpr : Expr) : MetaM Expr :=
  pure (.proj ``RePPL.Ch.Cps.Translate.Scope 2 scopeExpr)

meta def mkScopeCaptures (scopeExpr : Expr) : MetaM Expr :=
  pure (.proj ``RePPL.Ch.Cps.Translate.Scope 5 scopeExpr)

meta def mkLiftedRestore (scopeExpr bound : Expr) : MetaM Expr := do
  let scArgs := (← whnfR (← inferType scopeExpr)).getAppArgs
  let restore := Expr.proj ``RePPL.Ch.Cps.Translate.Scope 7 scopeExpr
  let captures := Expr.proj ``RePPL.Ch.Cps.Translate.Scope 5 scopeExpr
  let tupleCap := mkApp (mkConst ``RePPL.Ch.Defun.Records.tuple) captures
  let stackLayout := mkApp (mkConst ``RePPL.Ch.Cps.Translate.stack) scArgs[2]!
  let tyConst := mkConst ``RePPL.Ch.Syntax.Type.Ty
  let mkCtxCons (h t : Expr) := mkApp3 (mkConst ``List.cons [Level.zero]) tyConst h t
  let substTarget := mkCtxCons tupleCap (mkCtxCons stackLayout scArgs[3]!)
  return mkApp4 (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.lift)
    scArgs[6]! substTarget bound restore

meta def mkScopeEmbed (scopeExpr keptCtx keepExpr : Expr) : MetaM Expr := do
  let scArgs := (← whnfR (← inferType scopeExpr)).getAppArgs
  return mkAppN (mkConst ``RePPL.Ch.Cps.Translate.Scope.embed)
    (scArgs.extract 0 7 ++ #[scopeExpr, keptCtx, keepExpr])

meta partial def proveMeta (proveSafe : Expr → TacticM Expr) (layout : MetaLayout) (numSites : Nat)
    (s : MetaScope) (stateTy resultTy outcomeTy : Expr) (count : Nat) (phrase : Expr) :
    TacticM (Option (Expr × Array (Array Expr × Expr) × (Expr → MetaM Expr))) := do
  if let some code ← answerCode? s resultTy phrase then
    let safeProof ← proveSafe code
    let srcRaw ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename #[code, ← mkSourceMap s.scopeExpr]
    let srcEq ← certifyEq srcRaw phrase
    let step ← mkAppM ``RePPL.Ch.Cps.Compile.answerStep #[s.scopeExpr, code]
    let tgtEq ← mkEqRefl step
    return some (step, #[], fun bodiesExpr =>
      mkAppM ``RePPL.Ch.Cps.answerEq #[bodiesExpr, s.scopeExpr, code, safeProof, srcEq, tgtEq])
  let p := phrase.consumeMData
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.force 4 then
    let some arg ← callArgument? s stateTy resultTy p | return none
    let safeProof ← proveSafe arg
    let argRenamed ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename #[arg, ← mkSourceMap s.scopeExpr]
    let againVar ← mkAgainVar s.scopeExpr
    let srcRaw ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.force
      #[← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.app
        #[← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.var #[againVar], argRenamed]]
    let srcEq ← certifyEq srcRaw phrase
    let step ← mkAppM ``RePPL.Ch.Cps.Compile.tailStep #[s.scopeExpr, arg]
    let tgtEq ← mkEqRefl step
    return some (step, #[], fun bodiesExpr =>
      mkAppM ``RePPL.Ch.Cps.tailEq #[bodiesExpr, s.scopeExpr, arg, safeProof, srcEq, tgtEq])
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.bind 7 then
    let args := p.getAppArgs
    let first := args[1]!
    let leftGrade ← whnfR args[3]!
    let start := args[5]!
    let rest := args[6]!
    if (← callArgument? s stateTy resultTy start).isSome then
      unless ← sameTy first resultTy do return none
      let live ← liveOf s phrase
      let (narrowed, keptCtx, keepExpr) ← s.narrowWithExpr live
      let some argLocal ← callArgument? narrowed stateTy resultTy start | return none
      let some path := pathAtComb numSites count | return none
      let pathExpr := MetaPath.toExpr layout path
      let capturedEq ← mkExpectedTypeHint (← mkEqRefl (literalContext narrowed.captures))
        (← mkEq (← mkAppM ``RePPL.Ch.Defun.Records.Layout.Path.captures #[pathExpr])
          (← mkScopeCaptures narrowed.scopeExpr))
      let safeProof ← proveSafe argLocal
      let consScope ← narrowed.consWithExpr resultTy
      let some (restStep, restSites, mkRestProof) ←
        proveMeta proveSafe layout numSites consScope stateTy resultTy outcomeTy (count + 1) rest
        | return none
      let siteRaw ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.subst
        #[restStep, ← mkLiftedRestore narrowed.scopeExpr resultTy]
      let (siteBody, siteEq) ← materializeStep siteRaw
      let argRenamed ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename
        #[argLocal, ← mkSourceMap narrowed.scopeExpr]
      let againVar ← mkAgainVar narrowed.scopeExpr
      let callSrc ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.force
        #[← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.app
          #[← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.var #[againVar], argRenamed]]
      let callEq ← certifyEq callSrc start
      let bindHead := mkAppN (mkConst ``RePPL.Ch.Syntax.Core.Phrase.bind) (args.extract 0 5)
      let congrCall ← mkCongrArg (.lam `c (← inferType start) (mkApp2 bindHead (.bvar 0) rest) .default) callEq
      let rhsBind := mkApp2 bindHead start rest
      let srcEq ← if rhsBind == phrase then pure congrCall
        else mkEqTrans congrCall (← mkExpectedTypeHint (← mkEqRefl phrase) (← mkEq rhsBind phrase))
      let pushedNarrow ← mkAppM ``RePPL.Ch.Cps.Compile.pushStep
        #[narrowed.scopeExpr, argLocal, pathExpr, capturedEq]
      let pushEq ← mkEqRefl pushedNarrow
      let pushedStep ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename
        #[pushedNarrow, ← mkScopeEmbed s.scopeExpr keptCtx keepExpr]
      let embedEq ← mkEqRefl pushedStep
      let mkProof (bodiesExpr : Expr) : MetaM Expr := do
        let restTrans ← mkRestProof bodiesExpr
        let lookupEq ← mkLookupHEq bodiesExpr pathExpr siteBody
        let innerTrans ← mkAppM ``RePPL.Ch.Cps.pushEq
          #[bodiesExpr, narrowed.scopeExpr, argLocal, safeProof, pathExpr, capturedEq,
            restTrans, siteEq, lookupEq, srcEq, pushEq]
        mkAppM ``RePPL.Ch.Cps.narrowEq #[bodiesExpr, s.scopeExpr, keptCtx, keepExpr, innerTrans, embedEq]
      return some (pushedStep, #[(narrowed.captures, siteBody)] ++ restSites, mkProof)
    if let some code ← dropToLocal s start then
      let safeProof ← proveSafe code
      let consScope ← s.consWithExpr first
      let some (restStep, restSites, mkRestProof) ←
        proveMeta proveSafe layout numSites consScope stateTy resultTy outcomeTy count rest
        | return none
      let srcRaw ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename #[code, ← mkSourceMap s.scopeExpr]
      let srcEq ← certifyEq srcRaw start
      let codeTgt ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename #[code, ← mkTargetMap s.scopeExpr]
      let tgtEq ← mkEqRefl codeTgt
      let sfin := mkConst ``RePPL.Ch.Syntax.Type.Grade.sfin
      let isProb := leftGrade.isConstOf ``RePPL.Ch.Syntax.Type.Grade.prob
      let gradeConst := if isProb then mkConst ``RePPL.Ch.Syntax.Type.Grade.prob else sfin
      let boundStep := mkApp7 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.bind)
        (literalContext s.targetTys) first outcomeTy gradeConst sfin codeTgt restStep
      let rule := if isProb then ``RePPL.Ch.Cps.bindProbEq else ``RePPL.Ch.Cps.bindSfinEq
      return some (boundStep, restSites, fun bodiesExpr => do
        mkAppM rule #[bodiesExpr, s.scopeExpr, code, safeProof, ← mkRestProof bodiesExpr, srcEq, tgtEq])
    unless ← sameTy first resultTy do return none
    let live ← liveOf s phrase
    let (narrowed, keptCtx, keepExpr) ← s.narrowWithExpr live
    let some callsProof ← proveCalls? narrowed.scopeExpr narrowed.againIdx start | return none
    let some path := pathAtComb numSites count | return none
    let pathExpr := MetaPath.toExpr layout path
    let capturedEq ← mkExpectedTypeHint (← mkEqRefl (literalContext narrowed.captures))
      (← mkEq (← mkAppM ``RePPL.Ch.Defun.Records.Layout.Path.captures #[pathExpr])
        (← mkScopeCaptures narrowed.scopeExpr))
    let overScope ← narrowed.overWithExpr
    let some (startStep, startSites, mkStartProof) ←
      proveMeta proveSafe layout numSites overScope stateTy resultTy outcomeTy (count + 1) start
      | return none
    let consScope ← narrowed.consWithExpr resultTy
    let some (restStep, restSites, mkRestProof) ←
      proveMeta proveSafe layout numSites consScope stateTy resultTy outcomeTy
        (count + 1 + startSites.size) rest
      | return none
    let siteRaw ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.subst
      #[restStep, ← mkLiftedRestore narrowed.scopeExpr resultTy]
    let (siteBody, siteEq) ← materializeStep siteRaw
    let joinedNarrow ← mkAppM ``RePPL.Ch.Cps.Compile.joinStep
      #[narrowed.scopeExpr, pathExpr, capturedEq, startStep]
    let joinEq ← mkEqRefl joinedNarrow
    let joinedStep ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename
      #[joinedNarrow, ← mkScopeEmbed s.scopeExpr keptCtx keepExpr]
    let embedEq ← mkEqRefl joinedStep
    let mkProof (bodiesExpr : Expr) : MetaM Expr := do
      let startTrans ← mkStartProof bodiesExpr
      let restTrans ← mkRestProof bodiesExpr
      let lookupEq ← mkLookupHEq bodiesExpr pathExpr siteBody
      let innerTrans ← mkAppM ``RePPL.Ch.Cps.joinEq
        #[bodiesExpr, narrowed.scopeExpr, pathExpr, capturedEq, callsProof,
          startTrans, restTrans, siteEq, lookupEq, joinEq]
      mkAppM ``RePPL.Ch.Cps.narrowEq #[bodiesExpr, s.scopeExpr, keptCtx, keepExpr, innerTrans, embedEq]
    return some (joinedStep, #[(narrowed.captures, siteBody)] ++ startSites ++ restSites, mkProof)
  if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.sumCases 8 then
    let args := p.getAppArgs
    let left := args[1]!
    let right := args[2]!
    let some dropped ← dropToLocal s args[5]! | return none
    let safeProof ← proveSafe dropped
    let s1 ← s.consWithExpr left
    let some (firstStep, firstSites, mkFirstProof) ←
      proveMeta proveSafe layout numSites s1 stateTy resultTy outcomeTy count args[6]!
      | return none
    let s2 ← s.consWithExpr right
    let some (secondStep, secondSites, mkSecondProof) ←
      proveMeta proveSafe layout numSites s2 stateTy resultTy outcomeTy
        (count + firstSites.size) args[7]!
      | return none
    let srcRaw ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename #[dropped, ← mkSourceMap s.scopeExpr]
    let srcEq ← certifyEq srcRaw args[5]!
    let scrutTgt ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename #[dropped, ← mkTargetMap s.scopeExpr]
    let tgtEq ← mkEqRefl scrutTgt
    let sfin := mkConst ``RePPL.Ch.Syntax.Type.Grade.sfin
    let cased := mkApp8 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.sumCases)
      (literalContext s.targetTys) left right outcomeTy sfin scrutTgt firstStep secondStep
    return some (cased, firstSites ++ secondSites, fun bodiesExpr => do
      mkAppM ``RePPL.Ch.Cps.casesEq
        #[bodiesExpr, s.scopeExpr, dropped, safeProof, ← mkFirstProof bodiesExpr,
          ← mkSecondProof bodiesExpr, srcEq, tgtEq])
  return none

meta partial def compileCertified? (proveSafe : Expr → TacticM Expr)
    (ctxExpr stateTy resultTy body : Expr) :
    TacticM (Option (Expr × Expr × Expr × Expr × Expr)) := do
  let outerTys ← contextTypes ctxExpr
  let dummyStack := mkApp (mkConst ``RePPL.Ch.Syntax.List.Declaration.ty)
    (mkConst ``RePPL.Ch.Syntax.Type.Ty.unit)
  let rootPass1 := MetaScope.root outerTys stateTy resultTy dummyStack
  let siteCaptures ← sitesOfMeta rootPass1 stateTy resultTy body
  let layout := MetaLayout.comb siteCaptures
  let layoutExpr := layout.toExpr
  let frameTy := layout.frameTy
  let stackTy := mkApp (mkConst ``RePPL.Ch.Syntax.List.Declaration.ty) frameTy
  let ctrlTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.sum) stateTy resultTy
  let machineTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) ctrlTy stackTy
  let outcomeTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.sum) machineTy resultTy
  let rootPass2 := MetaScope.rootWithExpr outerTys ctxExpr stateTy resultTy layoutExpr stackTy
  let some (entryStep, sites, mkEntryProof) ←
    proveMeta proveSafe layout siteCaptures.size rootPass2 stateTy resultTy outcomeTy 0 body
    | return none
  unless sites.size == siteCaptures.size do return none
  for i in [0:sites.size] do
    unless (sites[i]!.1).size == siteCaptures[i]!.size do return none
  let (bodiesExpr, bodiesSafeProof) ← if sites.isEmpty then do
      let nilCaps := literalContext #[]
      let unreachedRaw := mkApp5 (mkConst ``RePPL.Ch.Cps.Compile.unreached)
        stateTy resultTy layoutExpr ctxExpr nilCaps
      let (unreachedReady, _) ← materializeStep unreachedRaw
      let safeSite ← proveSafe unreachedReady
      pure (mkApp6 (mkConst ``RePPL.Ch.Cps.bodiesLeaf)
          stateTy resultTy layoutExpr ctxExpr nilCaps unreachedReady,
        mkAppN (mkConst ``RePPL.Ch.Cps.bodiesLeaf_safe)
          #[stateTy, resultTy, layoutExpr, ctxExpr, nilCaps, unreachedReady, safeSite])
    else
      let rec buildBodies (idx : Nat) : TacticM (Expr × Expr × Expr) := do
        let (caps, siteBody) := sites[idx]!
        let capsCtx := literalContext caps
        let leafLayout := mkApp (mkConst ``RePPL.Ch.Defun.Records.Layout.leaf) capsCtx
        let safeSite ← proveSafe siteBody
        let leafB := mkApp6 (mkConst ``RePPL.Ch.Cps.bodiesLeaf)
          stateTy resultTy layoutExpr ctxExpr capsCtx siteBody
        let leafS := mkAppN (mkConst ``RePPL.Ch.Cps.bodiesLeaf_safe)
          #[stateTy, resultTy, layoutExpr, ctxExpr, capsCtx, siteBody, safeSite]
        if idx + 1 >= sites.size then
          return (leafLayout, leafB, leafS)
        let (rightLayout, rightB, rightS) ← buildBodies (idx + 1)
        let nodeLayout := mkApp2 (mkConst ``RePPL.Ch.Defun.Records.Layout.node)
          leafLayout rightLayout
        return (nodeLayout,
          mkApp8 (mkConst ``RePPL.Ch.Cps.bodiesNode)
            stateTy resultTy layoutExpr leafLayout rightLayout ctxExpr leafB rightB,
          mkApp10 (mkConst ``RePPL.Ch.Cps.bodiesNode_safe)
            stateTy resultTy layoutExpr leafLayout rightLayout ctxExpr leafB rightB leafS rightS)
      let (_, bExpr, sExpr) ← buildBodies 0
      pure (bExpr, sExpr)
  let translatesProof ← mkEntryProof bodiesExpr
  return some (layoutExpr, entryStep, bodiesExpr, translatesProof, bodiesSafeProof)

end CpsMeta

end RePPL.Inference.Memo.Compile

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
