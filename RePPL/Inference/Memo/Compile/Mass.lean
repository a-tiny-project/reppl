module

public import RePPL.Inference.Memo.Compile.Safe
public meta import RePPL.Inference.Memo.Compile.Safe
public import RePPL.Inference.Memo.Compile.CpsMeta
public meta import RePPL.Inference.Memo.Compile.CpsMeta
public import RePPL.Ch.Meaning.Memo.Translate.Mass
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

namespace MassMeta

meta inductive MetaMask where
  | exact (ty : Expr)
  | any (ty : Expr)
  | prod (a b : Expr) (m₁ m₂ : MetaMask)
  | sum (a b : Expr) (m₁ m₂ : MetaMask)
  | list (a : Expr) (m : MetaMask)

meta def MetaMask.isExact : MetaMask → Bool
  | .exact _ => true
  | _ => false

meta def MetaMask.ty : MetaMask → Expr
  | .exact t => t
  | .any t => t
  | .prod a b _ _ => mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) a b
  | .sum a b _ _ => mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.sum) a b
  | .list a _ => mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.list) a

meta def MetaMask.toExpr : MetaMask → Expr
  | .exact t => mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.Mask.exact) t
  | .any t => mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.Mask.any) t
  | .prod a b m₁ m₂ =>
      mkApp4 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.Mask.prod) a b m₁.toExpr m₂.toExpr
  | .sum a b m₁ m₂ =>
      mkApp4 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.Mask.sum) a b m₁.toExpr m₂.toExpr
  | .list a m =>
      mkApp2 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.Mask.list) a m.toExpr

meta def MetaMask.same : MetaMask → MetaMask → MetaM Bool
  | .exact _, .exact _ => pure true
  | .any _, .any _ => pure true
  | .prod _ _ a₁ b₁, .prod _ _ a₂ b₂ => do
      if ← a₁.same a₂ then b₁.same b₂ else pure false
  | .sum _ _ a₁ b₁, .sum _ _ a₂ b₂ => do
      if ← a₁.same a₂ then b₁.same b₂ else pure false
  | .list _ a₁, .list _ a₂ => a₁.same a₂
  | _, _ => pure false

meta inductive MetaEnvMask where
  | nil
  | keep (ty : Expr) (m : MetaMask) (rest : MetaEnvMask)
  | skipLeft (ty : Expr) (rest : MetaEnvMask)
  | skipRight (ty : Expr) (rest : MetaEnvMask)

meta def MetaEnvMask.toExpr : MetaEnvMask → MetaM Expr
  | .nil => pure (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.nil)
  | .keep _ m rest => do
      mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[m.toExpr, ← rest.toExpr]
  | .skipLeft ty rest => do
      mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipLeft #[ty, ← rest.toExpr]
  | .skipRight ty rest => do
      mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipRight #[ty, ← rest.toExpr]

meta def listElemTy? (ty : Expr) : MetaM (Option Expr) := do
  let raw := ty.consumeMData
  if raw.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.list 1 then
    return some raw.appArg!
  if raw.isAppOfArity ``RePPL.Ch.Syntax.List.Declaration.ty 1 then
    return some raw.appArg!
  if raw.isAppOfArity ``RePPL.Ch.Cps.Translate.stack 1 then
    return some (mkApp (mkConst ``RePPL.Ch.Cps.Translate.frame) raw.appArg!)
  let t := (← evaluate raw).consumeMData
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.data 3 then
    let fields := (← evaluate t.getAppArgs[1]!).consumeMData
    if fields.isAppOfArity ``RePPL.Ch.Syntax.Type.Fields.cons 3 then
      let f0 := (← evaluate fields.getAppArgs[1]!).consumeMData
      if f0.isAppOfArity ``RePPL.Ch.Syntax.Type.FieldList.cons 4 then
        let f1 := (← evaluate f0.getAppArgs[3]!).consumeMData
        if f1.isAppOfArity ``RePPL.Ch.Syntax.Type.FieldList.cons 4 then
          let elem := f1.getAppArgs[2]!
          if ← CpsMeta.sameTy t (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.list) elem) then
            return some elem
  return none

meta partial def buildMask (hideTy ty : Expr) : MetaM MetaMask := do
  if ← CpsMeta.sameTy ty hideTy then
    return .any ty
  if let some elem ← listElemTy? ty then
    let mElem ← buildMask hideTy elem
    if mElem.isExact then return .exact ty
    return .list elem mElem
  let t := (← evaluate ty).consumeMData
  if ← CpsMeta.sameTy t hideTy then
    return .any ty
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.product 2 then
    let a := t.getAppArgs[0]!; let b := t.getAppArgs[1]!
    let mA ← buildMask hideTy a
    let mB ← buildMask hideTy b
    if mA.isExact && mB.isExact then return .exact ty
    return .prod a b mA mB
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.sum 2 then
    let a := t.getAppArgs[0]!; let b := t.getAppArgs[1]!
    let mA ← buildMask hideTy a
    let mB ← buildMask hideTy b
    if mA.isExact && mB.isExact then return .exact ty
    return .sum a b mA mB
  return .exact ty

meta partial def buildNonemptyProof (ty : Expr) : MetaM Expr := do
  let t := (← evaluate ty).consumeMData
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.arrow 2 then
    let k := t.getAppArgs[0]!
    let hv ← buildNonemptyProof t.getAppArgs[1]!
    return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.nonempty_arrow #[some k, none, some hv]
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.sum 2 then
    let a := (← evaluate t.getAppArgs[0]!).consumeMData
    if a.isConstOf ``RePPL.Ch.Syntax.Type.Ty.unit then
      return mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.nonempty_sum_unit) t.getAppArgs[1]!
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.thunk 2 then
    let g := (← evaluate t.getAppArgs[0]!).consumeMData
    if g.isConstOf ``RePPL.Ch.Syntax.Type.Grade.sfin then
      return mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.nonempty_thunk_sfin) t.getAppArgs[1]!
    if g.isConstOf ``RePPL.Ch.Syntax.Type.Grade.prob then
      let hv ← buildNonemptyProof t.getAppArgs[1]!
      return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.nonempty_thunk_prob #[hv]
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.product 2 then
    let ha ← buildNonemptyProof t.getAppArgs[0]!
    let hb ← buildNonemptyProof t.getAppArgs[1]!
    return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.nonempty_product #[ha, hb]
  let synth := mkApp (mkConst ``RePPL.Ch.Meaning.Measurable.Canonical.synthesize?) ty
  let res := (← evaluate synth).consumeMData
  if res.isAppOfArity ``Option.some 2 then
    return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.nonempty_of_canonical #[res.getAppArgs[1]!]
  throwError "memo mass: cannot prove carrier nonempty{indentExpr ty}"

meta partial def buildEnvMask (hole : Expr) : MetaM (MetaEnvMask × Expr × Expr) := do
  let h ← evalHole hole
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.here 2 then
    let carried := h.getAppArgs[0]!
    let base := h.getAppArgs[1]!
    let baseTys ← contextTypes base
    let mut em := MetaEnvMask.nil
    let mut emExpr := mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.nil
    let mut surj := mkConst ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.surj_nil
    for ty in baseTys.reverse do
      let m := MetaMask.exact ty
      em := .keep ty m em
      emExpr ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[m.toExpr, emExpr]
      surj ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.surj_keep
        #[none, none, some ty, some m.toExpr, none, some surj]
    let tableTy := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.table) carried
    let inhab ← buildNonemptyProof tableTy
    let em' := MetaEnvMask.skipLeft tableTy em
    let emExpr' ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipLeft #[tableTy, emExpr]
    let surj' ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.surj_skipLeft
      #[none, none, some tableTy, none, some inhab, some surj]
    return (em', emExpr', surj')
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.there 6 then
    let bound := h.getAppArgs[4]!
    let inner := h.getAppArgs[5]!
    let (em, emExpr, surj) ← buildEnvMask inner
    let m := MetaMask.exact bound
    let emExpr' ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[m.toExpr, emExpr]
    let surj' ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.surj_keep
      #[none, none, some bound, some m.toExpr, none, some surj]
    return (.keep bound m em, emExpr', surj')
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.extra 6 then
    let bound := h.getAppArgs[4]!
    let inner := h.getAppArgs[5]!
    let (em, emExpr, surj) ← buildEnvMask inner
    let emExpr' ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipRight #[bound, emExpr]
    let surj' ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.surj_skipRight
      #[none, none, some bound, none, some surj]
    return (.skipRight bound em, emExpr', surj')
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.reading 9 then
    let bound := h.getAppArgs[4]!
    let passed := h.getAppArgs[5]!
    let inner := h.getAppArgs[8]!
    let (em, emExpr, surj) ← buildEnvMask inner
    let emExpr1 ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipRight #[passed, emExpr]
    let surj1 ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.surj_skipRight
      #[none, none, some passed, none, some surj]
    let inhab ← buildNonemptyProof bound
    let emExpr2 ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipLeft #[bound, emExpr1]
    let surj2 ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.surj_skipLeft
      #[none, none, some bound, none, some inhab, some surj1]
    return (.skipLeft bound (.skipRight passed em), emExpr2, surj2)
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain 7 then
    let carried := h.getAppArgs[0]!
    let state := h.getAppArgs[4]!
    let answer := h.getAppArgs[5]!
    let inner := h.getAppArgs[6]!
    let (em, emExpr, surj) ← buildEnvMask inner
    let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
    let srcTy := mkApp2 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.RankAgain) state answer
    let tgtTy := mkApp3 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.RankAgainCarried) store state answer
    let emExpr1 ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipRight #[tgtTy, emExpr]
    let surj1 ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.surj_skipRight
      #[none, none, some tgtTy, none, some surj]
    let inhab ← buildNonemptyProof srcTy
    let emExpr2 ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipLeft #[srcTy, emExpr1]
    let surj2 ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.surj_skipLeft
      #[none, none, some srcTy, none, some inhab, some surj1]
    return (.skipLeft srcTy (.skipRight tgtTy em), emExpr2, surj2)
  throwError "memo mass: unsupported hole{indentExpr h}"

meta def lookupSrcMask : MetaEnvMask → Nat → Option MetaMask
  | .nil, _ => none
  | .keep _ m _, 0 => some m
  | .keep _ _ rest, n + 1 => lookupSrcMask rest n
  | .skipLeft _ _, 0 => none
  | .skipLeft _ rest, n + 1 => lookupSrcMask rest n
  | .skipRight _ rest, n => lookupSrcMask rest n

meta partial def buildVarRel? : MetaEnvMask → Expr → Nat → Nat → MetaM (Option (MetaMask × Expr))
  | .nil, _, _, _ => return none
  | .keep ty m rest, emExpr, idx₁, idx₂ => do
      let restExpr := emExpr.appArg!
      if idx₁ == 0 && idx₂ == 0 then
        let p ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.VarRel.head
          #[none, none, some ty, some m.toExpr, some restExpr]
        return some (m, p)
      if idx₁ > 0 && idx₂ > 0 then
        if let some (resM, sub) ← buildVarRel? rest restExpr (idx₁ - 1) (idx₂ - 1) then
          let p ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.VarRel.tailKeep
            #[none, none, some ty, none, some m.toExpr, none, none, none, none, some sub]
          return some (resM, p)
      return none
  | .skipLeft ty rest, emExpr, idx₁, idx₂ => do
      if idx₁ == 0 then return none
      let restExpr := emExpr.appArg!
      if let some (resM, sub) ← buildVarRel? rest restExpr (idx₁ - 1) idx₂ then
        let p ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.VarRel.skipLeft
          #[none, none, some ty, none, none, none, none, none, some sub]
        return some (resM, p)
      return none
  | .skipRight ty rest, emExpr, idx₁, idx₂ => do
      if idx₂ == 0 then return none
      let restExpr := emExpr.appArg!
      if let some (resM, sub) ← buildVarRel? rest restExpr idx₁ (idx₂ - 1) then
        let p ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.VarRel.skipRight
          #[none, none, some ty, none, none, none, none, none, some sub]
        return some (resM, p)
      return none

meta def asProdMask (m : MetaMask) : MetaM (Expr × Expr × MetaMask × MetaMask) := do
  match m with
  | .prod a b m₁ m₂ => return (a, b, m₁, m₂)
  | .exact ty =>
      let t := (← evaluate ty).consumeMData
      if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.product 2 then
        let a := t.getAppArgs[0]!; let b := t.getAppArgs[1]!
        return (a, b, .exact a, .exact b)
      throwError "memo mass: expected product mask{indentExpr ty}"
  | .any ty =>
      let t := (← evaluate ty).consumeMData
      if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.product 2 then
        let a := t.getAppArgs[0]!; let b := t.getAppArgs[1]!
        return (a, b, .any a, .any b)
      throwError "memo mass: expected product mask{indentExpr ty}"
  | _ => throwError "memo mass: expected product mask{indentExpr m.ty}"

meta def asSumMask (m : MetaMask) : MetaM (Expr × Expr × MetaMask × MetaMask) := do
  match m with
  | .sum a b m₁ m₂ => return (a, b, m₁, m₂)
  | .exact ty =>
      let t := (← evaluate ty).consumeMData
      if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.sum 2 then
        let a := t.getAppArgs[0]!; let b := t.getAppArgs[1]!
        return (a, b, .exact a, .exact b)
      throwError "memo mass: expected sum mask{indentExpr ty}"
  | _ => throwError "memo mass: expected sum mask{indentExpr m.ty}"

meta def asListMask (m : MetaMask) : MetaM (Expr × MetaMask) := do
  match m with
  | .list a m₁ => return (a, m₁)
  | .exact ty =>
      if let some a ← listElemTy? ty then
        return (a, .exact a)
      throwError "memo mass: expected list mask{indentExpr ty}"
  | _ => throwError "memo mass: expected list mask{indentExpr m.ty}"

meta partial def unfoldPhraseAlias (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  let fn := e.getAppFn
  if let .const n _ := fn then
    let s := n.toString
    if (s.startsWith "RePPL.Ch.Syntax.Core.Code." || s.startsWith "RePPL.Ch.Syntax.Core.Val.") &&
        n != ``RePPL.Ch.Syntax.Core.Code.stateFix then
      if let some e1 ← Meta.unfoldDefinition? e then
        return ← unfoldPhraseAlias e1
  return e

meta partial def inferValMask (hideTy : Expr) (em : MetaEnvMask) (v : Expr) : MetaM MetaMask := do
  let v ← unfoldPhraseAlias v
  if v.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
    let idx ← variableIndex v.appArg!
    if let some m := lookupSrcMask em idx then
      return m
    return .any v.getAppArgs[1]!
  if v.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.projectFirst 4 then
    let pm ← inferValMask hideTy em v.getAppArgs[3]!
    let (_, _, m₁, _) ← asProdMask pm
    return m₁
  if v.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.projectSecond 4 then
    let pm ← inferValMask hideTy em v.getAppArgs[3]!
    let (_, _, _, m₂) ← asProdMask pm
    return m₂
  if v.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.pair 5 then
    let a := v.getAppArgs[1]!; let b := v.getAppArgs[2]!
    let m₁ ← inferValMask hideTy em v.getAppArgs[3]!
    let m₂ ← inferValMask hideTy em v.getAppArgs[4]!
    if m₁.isExact && m₂.isExact then
      return .exact (mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) a b)
    return .prod a b m₁ m₂
  if v.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.unroll && v.getAppNumArgs >= 7 then
    let arg := v.getAppArgs[5]!
    let argTy := (← whnfR (← inferType arg)).appArg!.appArg!
    if (← listElemTy? argTy).isSome then
      let lm ← inferValMask hideTy em arg
      let (a, mElem) ← asListMask lm
      let unitTy := mkConst ``RePPL.Ch.Syntax.Type.Ty.unit
      let prodTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) a
        (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.list) a)
      return .sum unitTy prodTy (.exact unitTy) (.prod a (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.list) a) mElem (.list a mElem))
  if v.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.listView ||
      v.isAppOf ``RePPL.Ch.Surface.Derived.List.viewValue then
    let arg := v.appArg!
    let lm ← inferValMask hideTy em arg
    let (a, mElem) ← asListMask lm
    let unitTy := mkConst ``RePPL.Ch.Syntax.Type.Ty.unit
    let prodTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) a
      (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.list) a)
    return .sum unitTy prodTy (.exact unitTy) (.prod a (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.list) a) mElem (.list a mElem))
  let vTy := (← whnfR (← inferType v)).appArg!.appArg!
  buildMask hideTy vTy

meta def proveSafeTerm (phrase : Expr) : TacticM Expr := do
  let pTy ← whnfR (← inferType phrase)
  let safeTy := mkUnivSafeStmt (pTy.getArg! 0) (pTy.getArg! 1) phrase
  let mvar ← mkFreshExprSyntheticOpaqueMVar safeTy
  closeSafe mvar.mvarId!
  instantiateMVars mvar

meta def proveExactRename? (emExpr p₁ p₂ : Expr) : MetaM (Option Expr) := do
  let dropExpr ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.exactDrop #[emExpr]
  let lhs ← mkAppM ``RePPL.Ch.Syntax.Binding.PartialRenaming.renameOption #[p₁, dropExpr]
  let rhs ← mkAppM ``Option.some #[p₂]
  let ok ← if !lhs.hasMVar && !rhs.hasMVar && !lhs.hasFVar && !rhs.hasFVar then
      ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs)
    else isDefEq lhs rhs
  if ok then
    return some (← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs))
  return none

meta def isListNilExpr (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.listNil ||
      e.isAppOf ``RePPL.Ch.Surface.Derived.List.nilValue then true
  else if e.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.roll 5 then
    let inner := e.getAppArgs[4]!.consumeMData
    inner.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.inl 4 &&
      inner.getAppArgs[3]!.consumeMData.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.unit
  else false

meta def listConsArgs? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.listCons 4 ||
      e.isAppOfArity ``RePPL.Ch.Surface.Derived.List.consValue 4 then
    some (e.getAppArgs[2]!, e.getAppArgs[3]!)
  else if e.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.roll 5 then
    let inner := e.getAppArgs[4]!.consumeMData
    if inner.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.inr 4 then
      let p := inner.getAppArgs[3]!.consumeMData
      if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.pair 5 then
        some (p.getAppArgs[3]!, p.getAppArgs[4]!)
      else none
    else none
  else none

meta def listViewArg? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.listView ||
      e.isAppOf ``RePPL.Ch.Surface.Derived.List.viewValue then
    return some e.appArg!
  if e.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.unroll && e.getAppNumArgs >= 7 then
    let arg := e.getAppArgs[5]!
    let argTy := (← whnfR (← inferType arg)).appArg!.appArg!
    if (← listElemTy? argTy).isSome then
      return some arg
  return none

meta def unweakenHead? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.weaken then
    return some e.appArg!
  let ctx := (← whnfR (← inferType e)).getArg! 0
  let tys ← contextTypes ctx
  if tys.isEmpty then return none
  let drops := (Array.replicate tys.size false).set! 0 true
  let plan := DropPlan.ofDrops tys drops
  (strengthenAt plan e false).run' { pushes := true }

meta partial def proveValSim (hideTy : Expr) (em : MetaEnvMask) (emExpr : Expr)
    (mask : MetaMask) (v₁ v₂ : Expr) : TacticM Expr := do
  if let .any _ := mask then
    let s₁ ← proveSafeTerm v₁
    let s₂ ← proveSafeTerm v₂
    return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.any
      #[none, none, some emExpr, none, none, none, some s₁, some s₂]
  let a₁ ← unfoldPhraseAlias v₁
  let a₂ ← unfoldPhraseAlias v₂
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
    let idx₁ ← variableIndex a₁.appArg!
    let idx₂ ← variableIndex a₂.appArg!
    if let some (varMask, vrProof) ← buildVarRel? em emExpr idx₁ idx₂ then
      if ← varMask.same mask then
        return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.var #[vrProof]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.pair 5 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.pair 5 then
    if !mask.isExact then
      let (_, _, m₁, m₂) ← asProdMask mask
      let h₁ ← proveValSim hideTy em emExpr m₁ a₁.getAppArgs[3]! a₂.getAppArgs[3]!
      let h₂ ← proveValSim hideTy em emExpr m₂ a₁.getAppArgs[4]! a₂.getAppArgs[4]!
      return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.pair #[h₁, h₂]
    else
      if let some found ← proveExactRename? emExpr v₁ v₂ then
        let s₁ ← proveSafeTerm v₁
        let s₂ ← proveSafeTerm v₂
        return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.of_exact
          #[none, none, some emExpr, none, some mask.toExpr, none, none, some found, some s₁, some s₂]
      let (_, _, m₁, m₂) ← asProdMask mask
      let h₁ ← proveValSim hideTy em emExpr m₁ a₁.getAppArgs[3]! a₂.getAppArgs[3]!
      let h₂ ← proveValSim hideTy em emExpr m₂ a₁.getAppArgs[4]! a₂.getAppArgs[4]!
      return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.pair_exact #[h₁, h₂]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.projectFirst 4 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.projectFirst 4 then
    let pm ← inferValMask hideTy em a₁.getAppArgs[3]!
    if !pm.isExact then
      let (a, b, m₁, m₂) ← asProdMask pm
      if ← m₁.same mask then
        let hp ← proveValSim hideTy em emExpr (.prod a b m₁ m₂) a₁.getAppArgs[3]! a₂.getAppArgs[3]!
        return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.projectFirst #[hp]
    else if mask.isExact then
      if let some found ← proveExactRename? emExpr v₁ v₂ then
        let s₁ ← proveSafeTerm v₁
        let s₂ ← proveSafeTerm v₂
        return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.of_exact
          #[none, none, some emExpr, none, some mask.toExpr, none, none, some found, some s₁, some s₂]
      let hp ← proveValSim hideTy em emExpr pm a₁.getAppArgs[3]! a₂.getAppArgs[3]!
      return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.projectFirst_exact #[hp]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.projectSecond 4 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.projectSecond 4 then
    let pm ← inferValMask hideTy em a₁.getAppArgs[3]!
    if !pm.isExact then
      let (a, b, m₁, m₂) ← asProdMask pm
      if ← m₂.same mask then
        let hp ← proveValSim hideTy em emExpr (.prod a b m₁ m₂) a₁.getAppArgs[3]! a₂.getAppArgs[3]!
        return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.projectSecond #[hp]
    else if mask.isExact then
      if let some found ← proveExactRename? emExpr v₁ v₂ then
        let s₁ ← proveSafeTerm v₁
        let s₂ ← proveSafeTerm v₂
        return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.of_exact
          #[none, none, some emExpr, none, some mask.toExpr, none, none, some found, some s₁, some s₂]
      let hp ← proveValSim hideTy em emExpr pm a₁.getAppArgs[3]! a₂.getAppArgs[3]!
      return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.projectSecond_exact #[hp]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.inl 4 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.inl 4 then
    if !mask.isExact then
      let (_, _, m₁, m₂) ← asSumMask mask
      let hx ← proveValSim hideTy em emExpr m₁ a₁.getAppArgs[3]! a₂.getAppArgs[3]!
      return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.inl
        #[none, none, none, none, none, none, some m₂.toExpr, none, none, some hx]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.inr 4 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.inr 4 then
    if !mask.isExact then
      let (_, _, m₁, m₂) ← asSumMask mask
      let hx ← proveValSim hideTy em emExpr m₂ a₁.getAppArgs[3]! a₂.getAppArgs[3]!
      return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.inr
        #[none, none, none, none, none, some m₁.toExpr, none, none, none, some hx]
  if isListNilExpr a₁ && isListNilExpr a₂ then
    if !mask.isExact then
      let (a, mElem) ← asListMask mask
      return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.listNil
        #[none, none, some emExpr, some a, some mElem.toExpr]
  if let (some (h₁, t₁), some (h₂, t₂)) := (listConsArgs? a₁, listConsArgs? a₂) then
    if !mask.isExact then
      let (a, mElem) ← asListMask mask
      let hh ← proveValSim hideTy em emExpr mElem h₁ h₂
      let ht ← proveValSim hideTy em emExpr (.list a mElem) t₁ t₂
      return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.listCons #[hh, ht]
  if let (some xs₁, some xs₂) := (← listViewArg? a₁, ← listViewArg? a₂) then
    let lm ← inferValMask hideTy em xs₁
    if !lm.isExact then
      let (a, mElem) ← asListMask lm
      let hxs ← proveValSim hideTy em emExpr (.list a mElem) xs₁ xs₂
      return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.listView #[hxs]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.valueSumCases 7 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.valueSumCases 7 then
    let s₁ := a₁.getAppArgs[4]!; let s₂ := a₂.getAppArgs[4]!
    let (a, b, mA, mB) ← asSumMask (← inferValMask hideTy em s₁)
    let hs ← proveValSim hideTy em emExpr (.sum a b mA mB) s₁ s₂
    let emL := MetaEnvMask.keep a mA em
    let emLExpr ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[mA.toExpr, emExpr]
    let hl ← proveValSim hideTy emL emLExpr mask a₁.getAppArgs[5]! a₂.getAppArgs[5]!
    let emR := MetaEnvMask.keep b mB em
    let emRExpr ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[mB.toExpr, emExpr]
    let hr ← proveValSim hideTy emR emRExpr mask a₁.getAppArgs[6]! a₂.getAppArgs[6]!
    return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.valueSumCases #[hs, hl, hr]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.ite 5 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.ite 5 then
    let hc ← proveValSim hideTy em emExpr (.exact (mkConst ``RePPL.Ch.Syntax.Type.Ty.bool))
      a₁.getAppArgs[2]! a₂.getAppArgs[2]!
    let ht ← proveValSim hideTy em emExpr mask a₁.getAppArgs[3]! a₂.getAppArgs[3]!
    let hf ← proveValSim hideTy em emExpr mask a₁.getAppArgs[4]! a₂.getAppArgs[4]!
    return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.ite #[hc, ht, hf]
  if let some found ← proveExactRename? emExpr v₁ v₂ then
    let s₁ ← proveSafeTerm v₁
    let s₂ ← proveSafeTerm v₂
    return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.ValSim.of_exact
      #[none, none, some emExpr, none, some mask.toExpr, none, none, some found, some s₁, some s₂]
  throwError "memo mass: ValSim failed on{indentExpr v₁}\nand{indentExpr v₂}"

meta partial def provePureCodeSim (hideTy : Expr) (em : MetaEnvMask) (emExpr : Expr)
    (mask : MetaMask) (c₁ c₂ : Expr) : TacticM Expr := do
  let c₁Ty ← whnfR (← inferType c₁)
  let judg₁ ← whnfR (c₁Ty.getArg! 1)
  let grade₁ ← whnfR (judg₁.getArg! 0)
  if let .any _ := mask then
    if grade₁.isConstOf ``RePPL.Ch.Syntax.Type.Grade.prob then
      let s₁ ← proveSafeTerm c₁
      let s₂ ← proveSafeTerm c₂
      return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.PureCodeSim.probAny
        #[none, none, some emExpr, none, none, none, some s₁, some s₂]
  let a₁ ← unfoldPhraseAlias c₁
  let a₂ ← unfoldPhraseAlias c₂
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.ret 3 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.ret 3 then
    let hv ← proveValSim hideTy em emExpr mask a₁.getAppArgs[2]! a₂.getAppArgs[2]!
    return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.PureCodeSim.ret #[hv]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.lift 3 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.lift 3 then
    let hc ← provePureCodeSim hideTy em emExpr mask a₁.getAppArgs[2]! a₂.getAppArgs[2]!
    return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.PureCodeSim.lift #[hc]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.bind 7 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.bind 7 then
    let boundTy := a₁.getAppArgs[1]!
    let mA ← buildMask hideTy boundTy
    let hf ← provePureCodeSim hideTy em emExpr mA a₁.getAppArgs[5]! a₂.getAppArgs[5]!
    let em' := MetaEnvMask.keep boundTy mA em
    let emExpr' ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[mA.toExpr, emExpr]
    let hr ← provePureCodeSim hideTy em' emExpr' mask a₁.getAppArgs[6]! a₂.getAppArgs[6]!
    return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.PureCodeSim.bind #[hf, hr]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.sumCases 8 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.sumCases 8 then
    let s₁ := a₁.getAppArgs[5]!; let s₂ := a₂.getAppArgs[5]!
    let (a, b, mA, mB) ← asSumMask (← inferValMask hideTy em s₁)
    let hs ← proveValSim hideTy em emExpr (.sum a b mA mB) s₁ s₂
    let emL := MetaEnvMask.keep a mA em
    let emLExpr ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[mA.toExpr, emExpr]
    let hl ← provePureCodeSim hideTy emL emLExpr mask a₁.getAppArgs[6]! a₂.getAppArgs[6]!
    let emR := MetaEnvMask.keep b mB em
    let emRExpr ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[mB.toExpr, emExpr]
    let hr ← provePureCodeSim hideTy emR emRExpr mask a₁.getAppArgs[7]! a₂.getAppArgs[7]!
    return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.PureCodeSim.sumCases #[hs, hl, hr]
  if let some found ← proveExactRename? emExpr c₁ c₂ then
    let s₁ ← proveSafeTerm c₁
    let s₂ ← proveSafeTerm c₂
    return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.PureCodeSim.of_exact
      #[none, none, some emExpr, none, none, some mask.toExpr, none, none, some found, some s₁, some s₂]
  throwError "memo mass: PureCodeSim failed on{indentExpr c₁}\nand{indentExpr c₂}"

meta def seqArgs? (c₂ : Expr) : Option (Expr × Expr × Expr) :=
  let c₂ := c₂.consumeMData
  if c₂.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.seq 8 then
    some (c₂.getAppArgs[2]!, c₂.getAppArgs[6]!, c₂.getAppArgs[7]!)
  else if c₂.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.sequence 10 then
    let lEff := c₂.getAppArgs[6]!.consumeMData
    let rEff := c₂.getAppArgs[7]!.consumeMData
    if lEff.isConstOf ``RePPL.Ch.Syntax.Type.Effect.reads &&
        rEff.isConstOf ``RePPL.Ch.Syntax.Type.Effect.reads then
      some (c₂.getAppArgs[2]!, c₂.getAppArgs[8]!, c₂.getAppArgs[9]!)
    else none
  else none

meta def retRaiseArg? (c₂ : Expr) : MetaM (Option Expr) := do
  let c₂ := c₂.consumeMData
  if c₂.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.raise then
    return some c₂.appArg!
  if c₂.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.ret || c₂.isAppOf ``RePPL.Ch.Syntax.Core.Code.ret then
    let p := c₂.appArg!.consumeMData
    if p.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.pair || p.isAppOf ``RePPL.Ch.Syntax.Core.Val.pair then
      let fst := p.getAppArgs[p.getAppNumArgs - 2]!.consumeMData
      return ← unweakenHead? fst
  return none

meta partial def proveCodeSim (storeTy hideTy : Expr) (em : MetaEnvMask) (emExpr : Expr)
    (mask : MetaMask) (c₁ c₂ : Expr) : TacticM Expr := do
  let c₁Ty ← whnfR (← inferType c₁)
  let judg₁ ← whnfR (c₁Ty.getArg! 1)
  let grade₁ ← whnfR (judg₁.getArg! 0)
  if let .any _ := mask then
    if grade₁.isConstOf ``RePPL.Ch.Syntax.Type.Grade.prob then
      let s₁ ← proveSafeTerm c₁
      let s₂ ← proveSafeTerm c₂
      return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.CodeSim.probAny
        #[some storeTy, none, none, some emExpr, none, none, none, some s₁, some s₂]
  let a₁ ← unfoldPhraseAlias c₁
  let a₂ ← unfoldPhraseAlias c₂
  if a₂.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.keep 5 then
    let hp ← provePureCodeSim hideTy em emExpr mask c₁ a₂.getAppArgs[4]!
    return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.CodeSim.of_keep
      #[some storeTy, none, none, none, none, none, none, none, none, some hp]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.lift 3 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.lift 3 then
    let hc ← proveCodeSim storeTy hideTy em emExpr mask a₁.getAppArgs[2]! a₂.getAppArgs[2]!
    return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.CodeSim.lift #[hc]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.ret 3 then
    if let some v₂ ← retRaiseArg? a₂ then
      let hv ← proveValSim hideTy em emExpr mask a₁.getAppArgs[2]! v₂
      return ← mkAppOptM ``RePPL.Ch.Meaning.Memo.Translate.Mass.CodeSim.ret
        #[some storeTy, none, none, none, none, none, none, none, some hv]
  if let some (bound₂, f₂, r₂) := seqArgs? a₂ then
    if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.bind 7 then
      let bound₁ := a₁.getAppArgs[1]!
      if ← CpsMeta.sameTy bound₁ bound₂ then
        let f₁ := a₁.getAppArgs[5]!
        let r₁ := a₁.getAppArgs[6]!
        let f₁Grade ← whnfR ((← whnfR (← inferType f₁)).getArg! 1 |>.getArg! 0)
        let f₂Grade ← whnfR ((← whnfR (← inferType f₂)).getArg! 1 |>.getArg! 0)
        if f₁Grade == f₂Grade then
          let saved ← saveState
          try
            let mA ← buildMask hideTy bound₁
            let hf ← proveCodeSim storeTy hideTy em emExpr mA f₁ f₂
            let em' := MetaEnvMask.keep bound₁ mA em
            let emExpr' ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[mA.toExpr, emExpr]
            let hr ← proveCodeSim storeTy hideTy em' emExpr' mask r₁ r₂
            return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.CodeSim.bind #[hf, hr]
          catch err =>
            trace[RePPL.memo.compile] "memo mass: bind match failed: {err.toMessageData}"
            saved.restore
    let f₂Stripped ← unfoldPhraseAlias f₂
    let f₂Grade ← whnfR ((← whnfR (← inferType f₂Stripped)).getArg! 1 |>.getArg! 0)
    if f₂Grade.isConstOf ``RePPL.Ch.Syntax.Type.Grade.prob then
      let sf₂ ← proveSafeTerm f₂
      let em' := MetaEnvMask.skipRight bound₂ em
      let emExpr' ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipRight #[bound₂, emExpr]
      let hr ← proveCodeSim storeTy hideTy em' emExpr' mask c₁ r₂
      return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.CodeSim.bindRightProb #[sf₂, hr]
    if f₂Stripped.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.lift 3 &&
        grade₁.isConstOf ``RePPL.Ch.Syntax.Type.Grade.sfin then
      let f₂Inner := f₂Stripped.getAppArgs[2]!
      let sf₂ ← proveSafeTerm f₂Inner
      let em' := MetaEnvMask.skipRight bound₂ em
      let emExpr' ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.skipRight #[bound₂, emExpr]
      let hr ← proveCodeSim storeTy hideTy em' emExpr' mask c₁ r₂
      return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.CodeSim.bindRightProbLift #[sf₂, hr]
  if a₁.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.sumCases 8 &&
      a₂.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.sumCases 8 then
    let s₂W := a₂.getAppArgs[5]!.consumeMData
    let l₂R := a₂.getAppArgs[6]!.consumeMData
    let r₂R := a₂.getAppArgs[7]!.consumeMData
    if l₂R.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.rename 5 &&
        r₂R.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.rename 5 then
      if let some s₂ ← unweakenHead? s₂W then
        let s₁ := a₁.getAppArgs[5]!
        let l₁ := a₁.getAppArgs[6]!
        let l₂ := l₂R.getAppArgs[2]!
        let r₁ := a₁.getAppArgs[7]!
        let r₂ := r₂R.getAppArgs[2]!
        let (a, b, mA, mB) ← asSumMask (← inferValMask hideTy em s₁)
        let hs ← proveValSim hideTy em emExpr (.sum a b mA mB) s₁ s₂
        let emL := MetaEnvMask.keep a mA em
        let emLExpr ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[mA.toExpr, emExpr]
        let hl ← proveCodeSim storeTy hideTy emL emLExpr mask l₁ l₂
        let emR := MetaEnvMask.keep b mB em
        let emRExpr ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[mB.toExpr, emExpr]
        let hr ← proveCodeSim storeTy hideTy emR emRExpr mask r₁ r₂
        return ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.CodeSim.sumCases #[hs, hl, hr]
  throwError "memo mass: CodeSim failed on{indentExpr c₁}\nand{indentExpr c₂}"

meta def closeStateFixPromoteSafe (goal : MVarId) (hole storeTy machineTy resultTy : Expr)
    (init₁ init₂ step₁ step₂ srcPromSafe : Expr) : TacticM Unit := goal.withContext do
  let (em, emExpr, surj) ← buildEnvMask hole
  let stateMask ← buildMask resultTy machineTy
  let initSim ← proveValSim resultTy em emExpr stateMask init₁ init₂
  let stepEm := MetaEnvMask.keep machineTy stateMask em
  let stepEmExpr ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.EnvMask.keep #[stateMask.toExpr, emExpr]
  let outMask := MetaMask.sum machineTy resultTy stateMask (.any resultTy)
  let stepSim ← proveCodeSim storeTy resultTy stepEm stepEmExpr outMask step₁ step₂
  let prf ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Mass.CodeSim.stateFix_promote_safe
    #[emExpr, surj, stateMask.toExpr, srcPromSafe, initSim, stepSim]
  let expected ← instantiateMVars (← goal.getType)
  unless ← isDefEq (← inferType prf) expected do
    throwError "memo mass: stateFix_promote_safe type mismatch{indentExpr (← inferType prf)}\nexpected{indentExpr expected}"
  goal.assign prf

end MassMeta

end RePPL.Inference.Memo.Compile

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
