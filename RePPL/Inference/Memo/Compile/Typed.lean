module

public import RePPL.Inference.Memo.Compile.Hole
public meta import RePPL.Inference.Memo.Compile.Hole
public import RePPL.Inference.Memo.Compile.Terms
public meta import RePPL.Inference.Memo.Compile.Terms
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

meta def mkFillPure (ty : Expr) : Expr :=
  mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Latent.fill)
    (mkConst ``RePPL.Ch.Syntax.Type.Effect) (mkConst ``RePPL.Ch.Syntax.Type.Effect.pure) ty

meta initialize stableLatentCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Std.HashMap (ExprStructEq × ExprStructEq) Bool)) ←
  RePPL.Meta.Invocation.Cache.new

meta initialize passingTyCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Std.HashMap (ExprStructEq × ExprStructEq × ExprStructEq) (Expr × Expr))) ←
  RePPL.Meta.Invocation.Cache.new

meta def splitPairExpr (e : Expr) : MetaM (Expr × Expr) := do
  let e := (← evaluate e).consumeMData
  if e.isAppOfArity ``Prod.mk 4 then
    return (e.getAppArgs[2]!, e.getAppArgs[3]!)
  return (← evaluate (← mkAppM ``Prod.fst #[e]), ← evaluate (← mkAppM ``Prod.snd #[e]))

meta partial def isStableLatent (ty latent : Expr) : MetaM Bool := do
  let l := latent.consumeMData
  if l.isAppOf ``RePPL.Ch.Syntax.Type.Latent.fill then
    return (l.getAppArgs[1]!).consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.pure
  let ref ← stableLatentCache.current (IO.mkRef {})
  let key : ExprStructEq × ExprStructEq := (⟨ty⟩, ⟨l⟩)
  if let some cached := (← ref.get)[key]? then return cached
  let res ← do
    let t := (← evaluate ty).consumeMData
    if t.isConstOf ``RePPL.Ch.Syntax.Type.Ty.unit ||
        t.isConstOf ``RePPL.Ch.Syntax.Type.Ty.bool ||
        t.isConstOf ``RePPL.Ch.Syntax.Type.Ty.atom ||
        t.isConstOf ``RePPL.Ch.Syntax.Type.Ty.nat ||
        t.isAppOf ``RePPL.Ch.Syntax.Type.Ty.real ||
        t.isAppOf ``RePPL.Ch.Syntax.Type.Ty.index ||
        t.isAppOf ``RePPL.Ch.Syntax.Type.Ty.data then
      pure true
    else if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.tensor 2 then
      isStableLatent t.getAppArgs[1]! l
    else if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.product 2 ||
        t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.sum 2 then
      let (l1, l2) ← splitPairExpr l
      if ← isStableLatent t.getAppArgs[0]! l1 then
        isStableLatent t.getAppArgs[1]! l2
      else pure false
    else if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.arrow 2 then
      let (eff, rest) ← splitPairExpr l
      if !(← evaluate eff).consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.pure then
        pure false
      else
        let (l1, l2) ← splitPairExpr rest
        if ← isStableLatent t.getAppArgs[0]! l1 then
          isStableLatent t.getAppArgs[1]! l2
        else pure false
    else if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.thunk 2 then
      let (eff, retL) ← splitPairExpr l
      if !(← evaluate eff).consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.pure then
        pure false
      else
        isStableLatent t.getAppArgs[1]! retL
    else
      let st ← evaluate (mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Latent.stable) ty l)
      pure (st.consumeMData.isConstOf ``Bool.true)
  ref.modify (·.insert key res)
  return res

meta partial def evalVar (v : Expr) : MetaM Expr := do
  let v := (← evaluate v).consumeMData
  if v.isAppOfArity ``RePPL.Ch.Syntax.Core.Var.tail 4 then
    let args := v.getAppArgs
    return mkApp4 v.getAppFn args[0]! args[1]! args[2]! (← evalVar args[3]!)
  return v

meta partial def evalPassingTy (store ty latent : Expr) : MetaM (Expr × Expr) := do
  let l := latent.consumeMData
  if l.isAppOf ``RePPL.Ch.Syntax.Type.Latent.fill &&
      (l.getAppArgs[1]!).consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.pure then
    let t0 := ty.consumeMData
    if t0.isAppOf ``RePPL.Ch.Syntax.Type.Ty.part ||
        t0.isAppOf ``RePPL.Ch.Syntax.Type.Ty.children ||
        t0.isAppOf ``RePPL.Ch.Syntax.Type.Ty.sumOf then
      let t ← evaluate t0
      let passingExpr := mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing) store ty l
      let proof ← mkExpectedTypeHint (mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing_fill_pure) store ty)
        (← mkEq passingExpr t)
      return (t, proof)
    return (ty, mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing_fill_pure) store ty)
  let ref ← passingTyCache.current (IO.mkRef {})
  let key : ExprStructEq × ExprStructEq × ExprStructEq := (⟨store⟩, ⟨ty⟩, ⟨l⟩)
  if let some cached := (← ref.get)[key]? then return cached
  let passingExpr := mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing) store ty l
  let tyConst := mkConst ``RePPL.Ch.Syntax.Type.Ty
  let res ← do
    let t := (← evaluate ty).consumeMData
    if t.isConstOf ``RePPL.Ch.Syntax.Type.Ty.unit ||
        t.isConstOf ``RePPL.Ch.Syntax.Type.Ty.bool ||
        t.isConstOf ``RePPL.Ch.Syntax.Type.Ty.atom ||
        t.isConstOf ``RePPL.Ch.Syntax.Type.Ty.nat ||
        t.isAppOf ``RePPL.Ch.Syntax.Type.Ty.real ||
        t.isAppOf ``RePPL.Ch.Syntax.Type.Ty.index ||
        t.isAppOf ``RePPL.Ch.Syntax.Type.Ty.data then
      let proof ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) tyConst ty)
        (← mkEq passingExpr ty)
      pure (ty, proof)
    else if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.product 2 then
      let a := t.getAppArgs[0]!
      let b := t.getAppArgs[1]!
      let (l1, l2) ← splitPairExpr l
      let (a', p1) ← evalPassingTy store a l1
      let (b', p2) ← evalPassingTy store b l2
      let passed := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) a' b'
      let rawProof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.passing_pair)
        #[store, a, b, a', b', l1, l2, p1, p2]
      let proof ← mkExpectedTypeHint rawProof (← mkEq passingExpr passed)
      pure (passed, proof)
    else if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.sum 2 then
      let a := t.getAppArgs[0]!
      let b := t.getAppArgs[1]!
      let (l1, l2) ← splitPairExpr l
      let (a', p1) ← evalPassingTy store a l1
      let (b', p2) ← evalPassingTy store b l2
      let passed := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.sum) a' b'
      let rawProof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.passing_sum)
        #[store, a, b, a', b', l1, l2, p1, p2]
      let proof ← mkExpectedTypeHint rawProof (← mkEq passingExpr passed)
      pure (passed, proof)
    else if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.arrow 2 then
      let a := t.getAppArgs[0]!
      let b := t.getAppArgs[1]!
      let (eff, rest) ← splitPairExpr l
      let eff ← evaluate eff
      let (l1, l2) ← splitPairExpr rest
      let (a', p1) ← evalPassingTy store a l1
      let (b', p2) ← evalPassingTy store b l2
      let passed := mkApp4 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.Arrow) store eff a' b'
      let rawProof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.passing_arrow)
        #[store, a, b, a', b', eff, l1, l2, p1, p2]
      let proof ← mkExpectedTypeHint rawProof (← mkEq passingExpr passed)
      pure (passed, proof)
    else if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.thunk 2 then
      let g := t.getAppArgs[0]!
      let a := t.getAppArgs[1]!
      let (eff, l1) ← splitPairExpr l
      let eff ← evaluate eff
      let (a', p1) ← evalPassingTy store a l1
      let passed := mkApp4 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.Thunk) store eff g a'
      let rawProof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.passing_thunk)
        #[store, a, a', g, eff, l1, p1]
      let proof ← mkExpectedTypeHint rawProof (← mkEq passingExpr passed)
      pure (passed, proof)
    else
      let passed ← evaluate passingExpr
      let proof ← mkExpectedTypeHint (← mkEqRefl passed) (← mkEq passingExpr passed)
      pure (passed, proof)
  ref.modify (·.insert key res)
  return res

meta partial def readingLatentFor (ty : Expr) : MetaM (Option Expr) := do
  let ty ← evaluate ty
  if ty.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.thunk 2 then
    let ans := ty.getAppArgs[1]!
    return some (← mkAppM ``Prod.mk #[mkConst ``RePPL.Ch.Syntax.Type.Effect.reads, mkFillPure ans])
  if ty.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.arrow 2 then
    let argTy := ty.getAppArgs[0]!
    let retTy := ty.getAppArgs[1]!
    match ← readingLatentFor retTy with
    | some retL =>
        let inner ← mkAppM ``Prod.mk #[mkFillPure argTy, retL]
        return some (← mkAppM ``Prod.mk #[mkConst ``RePPL.Ch.Syntax.Type.Effect.pure, inner])
    | none =>
        let inner ← mkAppM ``Prod.mk #[mkFillPure argTy, mkFillPure retTy]
        return some (← mkAppM ``Prod.mk #[mkConst ``RePPL.Ch.Syntax.Type.Effect.reads, inner])
  return none

meta partial def isRankAgainVar (hole : Expr) (idx : Nat) : MetaM Bool := do
  let h ← evalHole hole
  if h.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.here then return false
  if h.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.extra then
    return ← isRankAgainVar h.appArg! idx
  if h.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain then
    if idx == 0 then return true
    return ← isRankAgainVar h.appArg! (idx - 1)
  if h.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.there ||
      h.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.reading then
    if idx == 0 then return false
    return ← isRankAgainVar h.appArg! (idx - 1)
  return false

meta partial def holeVarLatent? (hole : Expr) (idx : Nat) : MetaM (Option (Expr × Expr)) := do
  let h ← evalHole hole
  if h.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.here then return none
  if h.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.extra then
    return ← holeVarLatent? h.appArg! idx
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.reading 9 then
    let args := h.getAppArgs
    if idx == 0 then return some (args[4]!, args[6]!)
    return ← holeVarLatent? args[8]! (idx - 1)
  if h.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.there ||
      h.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain then
    if idx == 0 then return none
    return ← holeVarLatent? h.appArg! (idx - 1)
  return none

/-- Structurally build `(passed, latent, mapped, targetVar, ImageAt hole latent mapped boundVar targetVar)`
in `O(depth)` without reducing `Hole.image?` or `Option.map`. -/
meta partial def buildImageAt (hole ty boundVar : Expr) :
    MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let h ← evalHole hole
  let v := (← evaluate boundVar).consumeMData
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.here 2 then
    let args := h.getAppArgs
    let carried := args[0]!; let base := args[1]!
    unless v.isAppOfArity ``RePPL.Ch.Syntax.Core.Var.tail 4 do
      throwError "memo_walk: table variable has no image in Hole.here"
    let innerV := v.getAppArgs[3]!
    let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
    let latent := mkFillPure ty
    let mapped := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing_fill_pure) store ty
    let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.ImageAt.here)
      #[carried, base, ty, innerV]
    return (ty, latent, mapped, innerV, proof)
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.there 6 then
    let args := h.getAppArgs
    let carried := args[0]!; let base := args[1]!; let iSrc := args[2]!; let iTgt := args[3]!
    let bound := args[4]!; let inner := args[5]!
    if v.isAppOf ``RePPL.Ch.Syntax.Core.Var.head then
      let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
      let latent := mkFillPure bound
      let mapped := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing_fill_pure) store bound
      let tgtVar := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Var.head) iTgt bound
      let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.ImageAt.thereHead)
        #[carried, base, bound, iSrc, iTgt, inner]
      return (bound, latent, mapped, tgtVar, proof)
    unless v.isAppOfArity ``RePPL.Ch.Syntax.Core.Var.tail 4 do
      throwError "memo_walk: unexpected variable in Hole.there{indentExpr v}"
    let innerV := v.getAppArgs[3]!
    let (passed, latent, mapped, innerW, innerProof) ← buildImageAt inner ty innerV
    let tgtVar := mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Var.tail) iTgt passed bound innerW
    let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.ImageAt.thereTail)
      #[carried, base, bound, iSrc, iTgt, inner, ty, passed, latent, mapped, innerV, innerW, innerProof]
    return (passed, latent, mapped, tgtVar, proof)
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.reading 9 then
    let args := h.getAppArgs
    let carried := args[0]!; let base := args[1]!; let iSrc := args[2]!; let iTgt := args[3]!
    let bound := args[4]!; let passedB := args[5]!; let latentB := args[6]!; let mappedB := args[7]!
    let inner := args[8]!
    if v.isAppOf ``RePPL.Ch.Syntax.Core.Var.head then
      let tgtVar := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Var.head) iTgt passedB
      let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.ImageAt.readingHead)
        #[carried, base, bound, passedB, latentB, mappedB, iSrc, iTgt, inner]
      return (passedB, latentB, mappedB, tgtVar, proof)
    unless v.isAppOfArity ``RePPL.Ch.Syntax.Core.Var.tail 4 do
      throwError "memo_walk: unexpected variable in Hole.reading{indentExpr v}"
    let innerV := v.getAppArgs[3]!
    let (passed, latent, mapped, innerW, innerProof) ← buildImageAt inner ty innerV
    let tgtVar := mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Var.tail) iTgt passed passedB innerW
    let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.ImageAt.readingTail)
      #[carried, base, bound, passedB, latentB, mappedB, iSrc, iTgt, inner, ty, passed, latent, mapped,
        innerV, innerW, innerProof]
    return (passed, latent, mapped, tgtVar, proof)
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain 7 then
    let args := h.getAppArgs
    let carried := args[0]!; let base := args[1]!; let iSrc := args[2]!; let iTgt := args[3]!
    let state := args[4]!; let answer := args[5]!; let inner := args[6]!
    unless v.isAppOfArity ``RePPL.Ch.Syntax.Core.Var.tail 4 do
      throwError "memo_walk: rankAgain variable has no image in Hole.rankAgain"
    let innerV := v.getAppArgs[3]!
    let (passed, latent, mapped, innerW, innerProof) ← buildImageAt inner ty innerV
    let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
    let rankAgainTgt := mkApp3 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.RankAgainCarried) store state answer
    let tgtVar := mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Var.tail) iTgt passed rankAgainTgt innerW
    let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.ImageAt.rankAgainTail)
      #[carried, base, state, answer, iSrc, iTgt, inner, ty, passed, latent, mapped, innerV, innerW, innerProof]
    return (passed, latent, mapped, tgtVar, proof)
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.extra 6 then
    let args := h.getAppArgs
    let carried := args[0]!; let base := args[1]!; let iSrc := args[2]!; let iTgt := args[3]!
    let bound := args[4]!; let inner := args[5]!
    let (passed, latent, mapped, innerW, innerProof) ← buildImageAt inner ty v
    let tgtVar := mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Var.tail) iTgt passed bound innerW
    let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.ImageAt.extra)
      #[carried, base, bound, iSrc, iTgt, inner, ty, passed, latent, mapped, v, innerW, innerProof]
    return (passed, latent, mapped, tgtVar, proof)
  throwError "memo_walk: cannot build ImageAt for hole{indentExpr h}"

meta partial def inferNonPureLatent? (hole val : Expr) : MetaM (Option (Expr × Expr)) := do
  let v := (← evaluate val).consumeMData
  if v.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.var then
    let idx ← variableIndex v.appArg!
    return ← holeVarLatent? hole idx
  if v.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.projectFirst then
    let some (prodTy, l) ← inferNonPureLatent? hole v.appArg! | return none
    let prodTy ← evaluate prodTy
    unless prodTy.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.product 2 do return none
    let leftTy := prodTy.getAppArgs[0]!
    let l1 ← evaluate (← mkAppM ``Prod.fst #[l])
    if ← isStableLatent leftTy l1 then return none
    return some (leftTy, l1)
  if v.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.projectSecond then
    let some (prodTy, l) ← inferNonPureLatent? hole v.appArg! | return none
    let prodTy ← evaluate prodTy
    unless prodTy.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.product 2 do return none
    let rightTy := prodTy.getAppArgs[1]!
    let l2 ← evaluate (← mkAppM ``Prod.snd #[l])
    if ← isStableLatent rightTy l2 then return none
    return some (rightTy, l2)
  if v.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fold then
    let ty ← boundType v
    let some l ← readingLatentFor ty | return none
    return some (ty, l)
  if let some (fn, _) := application? v then
    let some (fnTy, fnL) ← inferNonPureLatent? hole fn | return none
    let fnTy ← evaluate fnTy
    unless fnTy.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.arrow 2 do return none
    let eff ← evaluate (← mkAppM ``Prod.fst #[fnL])
    if eff.consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.pure then
      let rest ← evaluate (← mkAppM ``Prod.snd #[fnL])
      let retL ← evaluate (← mkAppM ``Prod.snd #[rest])
      let retTy := fnTy.getAppArgs[1]!
      if ← isStableLatent retTy retL then return none
      return some (retTy, retL)
  return none

meta def applyRuleWith (goal : MVarId) (ruleName : Name) (overrides : Array (Nat × Expr)) :
    MetaM (List MVarId) := do
  let rule ← mkConstWithFreshMVarLevels ruleName
  let (args, _, _) ← forallMetaTelescope (← inferType rule)
  let target ← instantiateMVars (← goal.getType)
  if target.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt 14 ||
      target.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue 11 ||
      target.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Translates 11 then
    let tArgs := target.getAppArgs
    for i in [0:7] do
      if args[i]!.isMVar && !(← args[i]!.mvarId!.isAssigned) then
        args[i]!.mvarId!.assign tArgs[i]!
      else
        discard <| isDefEq args[i]! tArgs[i]!
  for (idx, val) in overrides do
    unless ← isDefEq args[idx]! val do
      throwError "memo_walk: override {idx} failed for {ruleName}"
  let gs ← goal.apply (mkAppN rule args)
  gs.filterM fun sub => do
    if ← sub.isAssigned then return false
    isProp (← sub.getType)

meta def mkBinderFor (carried base source target hole bound latent : Expr) :
    MetaM (Expr × Expr × Expr) := do
  let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
  if ← isStableLatent bound latent then
    let binder := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Binder.stable)
      #[carried, base, source, target, hole, bound]
    let proof := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing_fill_pure) store bound
    return (binder, bound, proof)
  let (passed, mapped) ← evalPassingTy store bound latent
  let binder := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Binder.reading)
    #[carried, base, source, target, hole, bound, passed, latent, mapped]
  return (binder, passed, mapped)

meta partial def mkLatentsList (results : Expr) (sort : Nat) (targetLatent : Expr) : MetaM Expr := do
  let r ← evaluate results
  if r.isAppOfArity ``List.nil 1 then return mkConst ``Unit.unit
  if r.isAppOfArity ``List.cons 3 then
    let args := r.getAppArgs
    let headTy := args[1]!
    let tailTys := args[2]!
    let headL := if sort == 0 then targetLatent else mkFillPure headTy
    let tailL ← mkLatentsList tailTys (if sort == 0 then 999999 else sort - 1) targetLatent
    return ← mkAppM ``Prod.mk #[headL, tailL]
  throwError "memo: expected a list of fold result types{indentExpr results}"

end RePPL.Inference.Memo.Compile

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
