module

public import RePPL.Inference.Derive.Reverse.Builders
public import RePPL.Inference.Core.Tactic.SiteFold
public meta import RePPL.Inference.Derive.Reverse.Builders
public meta import RePPL.Inference.Core.Tactic.SiteFold

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-! Reverse-mode `derive` site fold: draw-polynomial builders, `ValidBalls`,
`SplitBuilt`, `CodeExpectation`, goal closers, and `SiteFold` registration. -/

namespace RePPL.Inference.Derive.Reverse

open Lean Elab Tactic Meta
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Inference.ADEV.Reverse.Plan

initialize reverseRefusals : IO.Ref (Std.HashMap MVarId MessageData) ← IO.mkRef {}

/-! ### Compositional draw-polynomial builder (`ValConstIn`, `ValAffineIn`, `ValQuadIn`) -/

/-- Classification of each binder in a context with respect to the active
standard Normal draw `draw`. -/
inductive VarDrawKind where
  | const (eqZeroProof : Expr)
  | affine (affineProof : Expr)
  | unknown

/-- Compute the de Bruijn index of a Church `Var`. -/
def varIndex : Nat → Expr → Option Nat
  | 0, _ => none
  | fuel + 1, v =>
      match v.consumeMData.getAppFnArgs with
      | (``Var.head, _) => some 0
      | (``Var.tail, #[_, _, _, rest]) => (varIndex fuel rest).map (· + 1)
      | _ => none

/-- Compute `VarDrawKind` for a Church variable `v` given the binder stack `kinds`. -/
def lookupVarKind (kinds : List VarDrawKind) (v : Expr) : VarDrawKind :=
  match varIndex 128 v with
  | some n => kinds.getD n .unknown
  | none => .unknown

/-- Build `ValConstIn envOf val valPure` structurally when `val` does not depend
on the active standard Normal draw. -/
def buildValConstIn : Nat → CtxInfo → Expr → List VarDrawKind → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _, _, _ => return none
  | fuel + 1, info, envOf, kinds, val, valPure => do
      let peeled ← peelValCached 64 val
      if let some inner ← matchRecompute? peeled then
        let pIn ← mkAppM ``RePPL.Ch.Surface.Derived.Recompute.pure_of_recompute #[valPure]
        let some hIn ← buildValConstIn fuel info envOf kinds inner pIn | return none
        return some (← mkAppOptM ``ValConstIn.recompute #[some info.ctx, none, some envOf, some inner, some valPure, some hIn])
      if let some (_, bound, inner) ← matchWeaken? peeled then
        let some (_, _, _, _, tailInfo) := info.parent? | return none
        let some pIn ← buildPure 128 tailInfo.fo inner | return none
        let ren ← mkWeakenRenaming tailInfo.ctx bound
        let drawTy := realCarrierExpr
        let envTail ← withLocalDeclD `d drawTy fun d => do
          let e ← mkAppM ``Renaming.eval #[mkConst ``RePPL.Ch.Carrier.Base.base, ren, mkApp envOf d]
          mkLambdaFVars #[d] e
        let some hIn ← buildValConstIn fuel tailInfo envTail kinds.tail inner pIn | return none
        return some (← mkAppM ``ValConstIn.rename #[ren, hIn])
      match peeled.consumeMData.getAppFnArgs with
      | (``Phrase.var, #[_, _, v]) => do
          match lookupVarKind kinds v with
          | .const eqPrf =>
              return some (← mkAppOptM ``ValConstIn.of_var #[some info.ctx, none, some envOf, some v, some valPure, some eqPrf])
          | _ => return none
      | (``Phrase.unit, #[_]) =>
          return some (← mkAppOptM ``ValConstIn.unit #[some info.ctx, some envOf])
      | (``Phrase.literal, #[_, _, form, c]) =>
          return some (← mkAppOptM ``ValConstIn.literal #[some info.ctx, none, some envOf, some form, some c])
      | (``Phrase.nullary, #[_, _, op]) =>
          return some (← mkAppOptM ``ValConstIn.nullary #[some info.ctx, none, some envOf, some op])
      | (``Phrase.pair, #[_, _, _, a, b]) => do
          let some pA ← buildPure 128 info.fo a | return none
          let some pB ← buildPure 128 info.fo b | return none
          let some hA ← buildValConstIn fuel info envOf kinds a pA | return none
          let some hB ← buildValConstIn fuel info envOf kinds b pB | return none
          return some (← mkAppM ``ValConstIn.pair #[hA, hB])
      | (``Phrase.projectFirst, #[_, _, _, p]) => do
          let some pP ← buildPure 128 info.fo p | return none
          let some hP ← buildValConstIn fuel info envOf kinds p pP | return none
          return some (← mkAppOptM ``ValConstIn.projectFirst
            #[some info.ctx, none, none, some envOf, some p, some pP, some valPure, some hP])
      | (``Phrase.projectSecond, #[_, _, _, p]) => do
          let some pP ← buildPure 128 info.fo p | return none
          let some hP ← buildValConstIn fuel info envOf kinds p pP | return none
          return some (← mkAppOptM ``ValConstIn.projectSecond
            #[some info.ctx, none, none, some envOf, some p, some pP, some valPure, some hP])
      | (``Phrase.atomEq, #[_, l, r]) => do
          let some pL ← buildPure 128 info.fo l | return none
          let some pR ← buildPure 128 info.fo r | return none
          let some hL ← buildValConstIn fuel info envOf kinds l pL | return none
          let some hR ← buildValConstIn fuel info envOf kinds r pR | return none
          return some (← mkAppM ``ValConstIn.atomEq #[hL, hR])
      | (``Phrase.indexEq, #[_, _, l, r]) => do
          let some pL ← buildPure 128 info.fo l | return none
          let some pR ← buildPure 128 info.fo r | return none
          let some hL ← buildValConstIn fuel info envOf kinds l pL | return none
          let some hR ← buildValConstIn fuel info envOf kinds r pR | return none
          return some (← mkAppM ``ValConstIn.indexEq #[hL, hR])
      | (``Phrase.ite, #[_, _, c, t, f]) => do
          let some pC ← buildPure 128 info.fo c | return none
          let some pT ← buildPure 128 info.fo t | return none
          let some pF ← buildPure 128 info.fo f | return none
          let some hC ← buildValConstIn fuel info envOf kinds c pC | return none
          let some hT ← buildValConstIn fuel info envOf kinds t pT | return none
          let some hF ← buildValConstIn fuel info envOf kinds f pF | return none
          return some (← mkAppM ``ValConstIn.ite #[hC, hT, hF])
      | (``Phrase.unary, #[_, _, _, op, x]) => do
          let pX ← mkAppM ``pure_cast #[x, valPure]
          let some hX ← buildValConstIn fuel info envOf kinds x pX | return none
          return some (← mkAppM ``valConstIn_cast #[val, envOf, valPure, ← mkAppM ``ValConstIn.unary #[op, hX]])
      | (``Phrase.binary, #[_, _, _, _, op, l, r]) => do
          let some pL ← buildPure 128 info.fo l | return none
          let some pR ← buildPure 128 info.fo r | return none
          let some hL ← buildValConstIn fuel info envOf kinds l pL | return none
          let some hR ← buildValConstIn fuel info envOf kinds r pR | return none
          return some (← mkAppM ``valConstIn_cast #[val, envOf, valPure, ← mkAppM ``ValConstIn.binary #[op, hL, hR]])
      | (``Phrase.reduce, #[_, shape, _, op, num, t]) => do
          if !(← whnfR op).isConstOf ``Reduction.sum then return none
          match (← whnfR num).consumeMData.getAppFnArgs with
          | (``Numeric.real, #[d, row]) => do
              let pT ← mkAppM ``pure_cast #[t, valPure]
              let some hT ← buildValConstIn fuel info envOf kinds t pT | return none
              let res ← mkAppOptM ``ValConstIn.reduce_sum
                #[some info.ctx, some shape, some d, some envOf, some row, some t, some pT, some hT]
              return some (← mkAppM ``valConstIn_cast #[val, envOf, valPure, res])
          | _ => return none
      | (``Phrase.tabulate, #[_, shape, _, body]) => do
          let idxTy := mkApp (mkConst ``Ty.index) shape
          let info' ← info.cons idxTy
            (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape)
            (mkApp (mkConst ``tracked_index) shape)
            (mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.index) shape)
          let idxValTy ← mkAppM ``Shape.Index #[shape]
          let drawTy := realCarrierExpr
          let pB ← mkAppM ``pure_cast #[body, valPure]
          let bodyFn? ← withLocalDeclD `idx idxValTy fun idx => do
            let envOf' ← withLocalDeclD `d drawTy fun d => do
              mkLambdaFVars #[d] (← mkAppM ``Prod.mk #[idx, mkApp envOf d])
            let idxConst ← withLocalDeclD `d drawTy fun d => do
              mkLambdaFVars #[d] (← mkEqRefl idx)
            let some hB ← buildValConstIn fuel info' envOf' (.const idxConst :: kinds) body pB
              | return none
            some <$> mkLambdaFVars #[idx] hB
          let some bodyFn := bodyFn? | return none
          return some (← mkAppM ``valConstIn_cast #[val, envOf, valPure, ← mkAppM ``ValConstIn.tabulate #[bodyFn]])
      | (``Phrase.tensorIndex, #[_, _, _, t, i]) => do
          let some pT ← buildPure 128 info.fo t | return none
          let some pI ← buildPure 128 info.fo i | return none
          let some hT ← buildValConstIn fuel info envOf kinds t pT | return none
          let some hI ← buildValConstIn fuel info envOf kinds i pI | return none
          return some (← mkAppM ``valConstIn_cast #[val, envOf, valPure, ← mkAppM ``ValConstIn.tensorIndex #[hT, hI]])
      | (``Phrase.dotGeneral, #[_, lhsShape, rhsShape, outShape, _, spec, num, valid, l, r]) => do
          match (← whnfR num).consumeMData.getAppFnArgs with
          | (``Numeric.real, #[d, row]) => do
              let some pL ← buildPure 128 info.fo l | return none
              let some pR ← buildPure 128 info.fo r | return none
              let some hL ← buildValConstIn fuel info envOf kinds l pL | return none
              let some hR ← buildValConstIn fuel info envOf kinds r pR | return none
              let res ← mkAppOptM ``ValConstIn.dotGeneral
                #[some info.ctx, some lhsShape, some rhsShape, some outShape, some d, some envOf,
                  some spec, some row, some valid, some l, some r, some pL, some pR, some hL, some hR]
              return some (← mkAppM ``valConstIn_cast #[val, envOf, valPure, res])
          | _ => return none
      | (``Phrase.scatterAdd, #[_, targetShape, updateShape, _, num, b, i, u]) => do
          match (← whnfR num).consumeMData.getAppFnArgs with
          | (``Numeric.real, #[d, row]) => do
              let some pB ← buildPure 128 info.fo b | return none
              let some pI ← buildPure 128 info.fo i | return none
              let some pU ← buildPure 128 info.fo u | return none
              let some hB ← buildValConstIn fuel info envOf kinds b pB | return none
              let some hI ← buildValConstIn fuel info envOf kinds i pI | return none
              let some hU ← buildValConstIn fuel info envOf kinds u pU | return none
              let res ← mkAppOptM ``ValConstIn.scatterAdd
                #[some info.ctx, some targetShape, some updateShape, some d, some envOf, some row,
                  some b, some i, some u, some pB, some pI, some pU, some hB, some hI, some hU]
              return some (← mkAppM ``valConstIn_cast #[val, envOf, valPure, res])
          | _ => return none
      | (``Phrase.app, #[_, bound, _, fn, rhs]) => do
          let fn ← peelVal 32 fn
          match fn.consumeMData.getAppFnArgs with
          | (``Phrase.lam, #[_, _, _, body]) => do
              let some pRhs ← buildPure 128 info.fo rhs | return none
              let some (bFO, bTr, bFr) ← buildTyMeta 64 bound | return none
              let info' ← info.cons bound bFO bTr bFr
              let some pBody ← buildPure 128 info'.fo body | return none
              let drawTy := realCarrierExpr
              let envOf' ← withLocalDeclD `d drawTy fun d => do
                let ev ← mkAppM ``Phrase.eval #[mkConst ``RePPL.Ch.Carrier.Base.base, rhs, pRhs, mkApp envOf d]
                let sh ← mkAppM ``Ty.share #[mkConst ``RePPL.Ch.Carrier.Base.base, bound, ev]
                mkLambdaFVars #[d] (← mkAppM ``Prod.mk #[sh, mkApp envOf d])
              let headKind ← match ← buildValConstIn fuel info envOf kinds rhs pRhs with
                | some hConst => do
                    let shareFn ← mkAppM ``Ty.share #[mkConst ``RePPL.Ch.Carrier.Base.base, bound]
                    let eqPrf ← withLocalDeclD `d drawTy fun d => do
                      mkLambdaFVars #[d] (← mkCongrArg shareFn (mkApp hConst d))
                    pure (.const eqPrf)
                | none => pure .unknown
              let some hBody ← buildValConstIn fuel info' envOf' (headKind :: kinds) body pBody | return none
              return some (← mkAppOptM ``ValConstIn.letIn
                #[some info.ctx, some bound, none, some envOf, some rhs, some body, some pRhs, some pBody, some valPure, some hBody])
          | _ => return none
      | _ => return none

/-- Build `ValAffineIn envOf val valPure` structurally. -/
def buildValAffineIn : Nat → CtxInfo → Expr → List VarDrawKind → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _, _, _ => return none
  | fuel + 1, info, envOf, kinds, val, valPure => do
      if let some hConst ← buildValConstIn fuel info envOf kinds val valPure then
        return some (← mkAppM ``ValAffineIn.of_const #[hConst])
      let peeled ← peelValCached 64 val
      if let some inner ← matchRecompute? peeled then
        let pIn ← mkAppM ``RePPL.Ch.Surface.Derived.Recompute.pure_of_recompute #[valPure]
        let some hIn ← buildValAffineIn fuel info envOf kinds inner pIn | return none
        return some (← mkAppOptM ``ValAffineIn.recompute #[some info.ctx, none, some envOf, some inner, some valPure, some hIn])
      if let some (_, bound, inner) ← matchWeaken? peeled then
        let some (_, _, _, _, tailInfo) := info.parent? | return none
        let some pIn ← buildPure 128 tailInfo.fo inner | return none
        let ren ← mkWeakenRenaming tailInfo.ctx bound
        let drawTy := realCarrierExpr
        let envTail ← withLocalDeclD `d drawTy fun d => do
          let e ← mkAppM ``Renaming.eval #[mkConst ``RePPL.Ch.Carrier.Base.base, ren, mkApp envOf d]
          mkLambdaFVars #[d] e
        let some hIn ← buildValAffineIn fuel tailInfo envTail kinds.tail inner pIn | return none
        return some (← mkAppM ``ValAffineIn.rename #[ren, hIn])
      match peeled.consumeMData.getAppFnArgs with
      | (``Phrase.var, #[_, _, v]) => do
          match lookupVarKind kinds v with
          | .affine affPrf =>
              return some (← mkAppOptM ``ValAffineIn.of_var #[some info.ctx, none, some envOf, some v, some valPure, some affPrf])
          | _ => return none
      | (``Phrase.unary, #[_, _, _, op, x]) => do
          let pX ← mkAppM ``pure_cast #[x, valPure]
          let op ← whnfR op
          match op.consumeMData.getAppFnArgs with
          | (``UnaryOp.widen, #[d, e, leD]) => do
              let some hX ← buildValAffineIn fuel info envOf kinds x pX | return none
              let ans ← mkAppOptM ``ValAffineIn.widen
                #[some info.ctx, some d, some e, some leD, some envOf, some x, some pX, some hX]
              return some (← mkAppM ``valAffineIn_cast #[val, envOf, valPure, ans])
          | (``UnaryOp.neg, #[]) => do
              let some hX ← buildValAffineIn fuel info envOf kinds x pX | return none
              return some (← mkAppM ``valAffineIn_cast #[val, envOf, valPure, ← mkAppM ``ValAffineIn.neg #[hX]])
          | _ => return none
      | (``Phrase.binary, #[_, _, _, _, op, l, r]) => do
          let some pL ← buildPure 128 info.fo l | return none
          let some pR ← buildPure 128 info.fo r | return none
          let op ← whnfR op
          match op.consumeMData.getAppFnArgs with
          | (``BinaryOp.add, #[d, e, res, row]) => do
              let some hL ← buildValAffineIn fuel info envOf kinds l pL | return none
              let some hR ← buildValAffineIn fuel info envOf kinds r pR | return none
              let ans ← mkAppOptM ``ValAffineIn.add
                #[some info.ctx, some d, some e, some res, some row, some envOf,
                  some l, some r, some pL, some pR, some hL, some hR]
              return some (← mkAppM ``valAffineIn_cast #[val, envOf, valPure, ans])
          | (``BinaryOp.sub, #[]) => do
              let some hL ← buildValAffineIn fuel info envOf kinds l pL | return none
              let some hR ← buildValAffineIn fuel info envOf kinds r pR | return none
              return some (← mkAppM ``valAffineIn_cast #[val, envOf, valPure, ← mkAppM ``ValAffineIn.sub #[hL, hR]])
          | (``BinaryOp.mul, #[d, e, res, row]) => do
              if let some hLC ← buildValConstIn fuel info envOf kinds l pL then
                if let some hRA ← buildValAffineIn fuel info envOf kinds r pR then
                  let ans ← mkAppOptM ``ValAffineIn.mul_const_left
                    #[some info.ctx, some d, some e, some res, some row, some envOf,
                      some l, some r, some pL, some pR, some hLC, some hRA]
                  return some (← mkAppM ``valAffineIn_cast #[val, envOf, valPure, ans])
              if let some hLA ← buildValAffineIn fuel info envOf kinds l pL then
                if let some hRC ← buildValConstIn fuel info envOf kinds r pR then
                  let ans ← mkAppOptM ``ValAffineIn.mul_const_right
                    #[some info.ctx, some d, some e, some res, some row, some envOf,
                      some l, some r, some pL, some pR, some hLA, some hRC]
                  return some (← mkAppM ``valAffineIn_cast #[val, envOf, valPure, ans])
              return none
          | (``BinaryOp.div, #[d, e, res, row]) => do
              let some hLA ← buildValAffineIn fuel info envOf kinds l pL | return none
              let some hRC ← buildValConstIn fuel info envOf kinds r pR | return none
              let ans ← mkAppOptM ``ValAffineIn.div_const_right
                #[some info.ctx, some d, some e, some res, some row, some envOf,
                  some l, some r, some pL, some pR, some hLA, some hRC]
              return some (← mkAppM ``valAffineIn_cast #[val, envOf, valPure, ans])
          | _ => return none
      | (``Phrase.ite, #[_, _, c, t, f]) => do
          let some pC ← buildPure 128 info.fo c | return none
          let some pT ← buildPure 128 info.fo t | return none
          let some pF ← buildPure 128 info.fo f | return none
          let some hC ← buildValConstIn fuel info envOf kinds c pC | return none
          let some hT ← buildValAffineIn fuel info envOf kinds t pT | return none
          let some hF ← buildValAffineIn fuel info envOf kinds f pF | return none
          return some (← mkAppM ``ValAffineIn.ite_const #[hC, hT, hF])
      | (``Phrase.app, #[_, bound, _, fn, rhs]) => do
          let fn ← peelVal 32 fn
          match fn.consumeMData.getAppFnArgs with
          | (``Phrase.lam, #[_, _, _, body]) => do
              let some pRhs ← buildPure 128 info.fo rhs | return none
              let some (bFO, bTr, bFr) ← buildTyMeta 64 bound | return none
              let info' ← info.cons bound bFO bTr bFr
              let some pBody ← buildPure 128 info'.fo body | return none
              let drawTy := realCarrierExpr
              let envOf' ← withLocalDeclD `d drawTy fun d => do
                let ev ← mkAppM ``Phrase.eval #[mkConst ``RePPL.Ch.Carrier.Base.base, rhs, pRhs, mkApp envOf d]
                let sh ← mkAppM ``Ty.share #[mkConst ``RePPL.Ch.Carrier.Base.base, bound, ev]
                mkLambdaFVars #[d] (← mkAppM ``Prod.mk #[sh, mkApp envOf d])
              let headKind ← do
                if let some hConst ← buildValConstIn fuel info envOf kinds rhs pRhs then
                  let shareFn ← mkAppM ``Ty.share #[mkConst ``RePPL.Ch.Carrier.Base.base, bound]
                  let eqPrf ← withLocalDeclD `d drawTy fun d => do
                    mkLambdaFVars #[d] (← mkCongrArg shareFn (mkApp hConst d))
                  pure (.const eqPrf)
                else if (← whnfR bound).isAppOf ``Ty.real then
                  match ← buildValAffineIn fuel info envOf kinds rhs pRhs with
                  | some hAff => pure (.affine hAff)
                  | none => pure .unknown
                else pure .unknown
              let some hBody ← buildValAffineIn fuel info' envOf' (headKind :: kinds) body pBody | return none
              return some (← mkAppOptM ``ValAffineIn.letIn
                #[some info.ctx, some bound, none, some envOf, some rhs, some body, some pRhs, some pBody, some valPure, some hBody])
          | _ => return none
      | _ => return none

/-- Build `ValQuadIn envOf val valPure` structurally. -/
def buildValQuadIn : Nat → CtxInfo → Expr → List VarDrawKind → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _, _, _ => return none
  | fuel + 1, info, envOf, kinds, val, valPure => do
      if let some hAff ← buildValAffineIn fuel info envOf kinds val valPure then
        return some (← mkAppM ``ValQuadIn.of_affine #[hAff])
      let peeled ← peelValCached 64 val
      if let some inner ← matchRecompute? peeled then
        let pIn ← mkAppM ``RePPL.Ch.Surface.Derived.Recompute.pure_of_recompute #[valPure]
        let some hIn ← buildValQuadIn fuel info envOf kinds inner pIn | return none
        return some (← mkAppOptM ``ValQuadIn.recompute #[some info.ctx, none, some envOf, some inner, some valPure, some hIn])
      if let some (_, bound, inner) ← matchWeaken? peeled then
        let some (_, _, _, _, tailInfo) := info.parent? | return none
        let some pIn ← buildPure 128 tailInfo.fo inner | return none
        let ren ← mkWeakenRenaming tailInfo.ctx bound
        let drawTy := realCarrierExpr
        let envTail ← withLocalDeclD `d drawTy fun d => do
          let e ← mkAppM ``Renaming.eval #[mkConst ``RePPL.Ch.Carrier.Base.base, ren, mkApp envOf d]
          mkLambdaFVars #[d] e
        let some hIn ← buildValQuadIn fuel tailInfo envTail kinds.tail inner pIn | return none
        return some (← mkAppM ``ValQuadIn.rename #[ren, hIn])
      match peeled.consumeMData.getAppFnArgs with
      | (``Phrase.unary, #[_, _, _, op, x]) => do
          let pX ← mkAppM ``pure_cast #[x, valPure]
          let op ← whnfR op
          match op.consumeMData.getAppFnArgs with
          | (``UnaryOp.widen, #[d, e, leD]) => do
              let some hX ← buildValQuadIn fuel info envOf kinds x pX | return none
              let ans ← mkAppOptM ``ValQuadIn.widen
                #[some info.ctx, some d, some e, some leD, some envOf, some x, some pX, some hX]
              return some (← mkAppM ``valQuadIn_cast #[val, envOf, valPure, ans])
          | (``UnaryOp.neg, #[]) => do
              let some hX ← buildValQuadIn fuel info envOf kinds x pX | return none
              return some (← mkAppM ``valQuadIn_cast #[val, envOf, valPure, ← mkAppM ``ValQuadIn.neg #[hX]])
          | _ => return none
      | (``Phrase.binary, #[_, _, _, _, op, l, r]) => do
          let some pL ← buildPure 128 info.fo l | return none
          let some pR ← buildPure 128 info.fo r | return none
          let op ← whnfR op
          match op.consumeMData.getAppFnArgs with
          | (``BinaryOp.add, #[d, e, res, row]) => do
              let some hL ← buildValQuadIn fuel info envOf kinds l pL | return none
              let some hR ← buildValQuadIn fuel info envOf kinds r pR | return none
              let ans ← mkAppOptM ``ValQuadIn.add
                #[some info.ctx, some d, some e, some res, some row, some envOf,
                  some l, some r, some pL, some pR, some hL, some hR]
              return some (← mkAppM ``valQuadIn_cast #[val, envOf, valPure, ans])
          | (``BinaryOp.sub, #[]) => do
              let some hL ← buildValQuadIn fuel info envOf kinds l pL | return none
              let some hR ← buildValQuadIn fuel info envOf kinds r pR | return none
              return some (← mkAppM ``valQuadIn_cast #[val, envOf, valPure, ← mkAppM ``ValQuadIn.sub #[hL, hR]])
          | (``BinaryOp.mul, #[d, e, res, row]) => do
              if let some hLC ← buildValConstIn fuel info envOf kinds l pL then
                if let some hRQ ← buildValQuadIn fuel info envOf kinds r pR then
                  let ans ← mkAppOptM ``ValQuadIn.mul_const_left
                    #[some info.ctx, some d, some e, some res, some row, some envOf,
                      some l, some r, some pL, some pR, some hLC, some hRQ]
                  return some (← mkAppM ``valQuadIn_cast #[val, envOf, valPure, ans])
              if let some hLQ ← buildValQuadIn fuel info envOf kinds l pL then
                if let some hRC ← buildValConstIn fuel info envOf kinds r pR then
                  let ans ← mkAppOptM ``ValQuadIn.mul_const_right
                    #[some info.ctx, some d, some e, some res, some row, some envOf,
                      some l, some r, some pL, some pR, some hLQ, some hRC]
                  return some (← mkAppM ``valQuadIn_cast #[val, envOf, valPure, ans])
              if let some hLA ← buildValAffineIn fuel info envOf kinds l pL then
                if let some hRA ← buildValAffineIn fuel info envOf kinds r pR then
                  let ans ← mkAppOptM ``ValQuadIn.mul_affine
                    #[some info.ctx, some d, some e, some res, some row, some envOf,
                      some l, some r, some pL, some pR, some hLA, some hRA]
                  return some (← mkAppM ``valQuadIn_cast #[val, envOf, valPure, ans])
              return none
          | (``BinaryOp.div, #[d, e, res, row]) => do
              let some hLQ ← buildValQuadIn fuel info envOf kinds l pL | return none
              let some hRC ← buildValConstIn fuel info envOf kinds r pR | return none
              let ans ← mkAppOptM ``ValQuadIn.div_const_right
                #[some info.ctx, some d, some e, some res, some row, some envOf,
                  some l, some r, some pL, some pR, some hLQ, some hRC]
              return some (← mkAppM ``valQuadIn_cast #[val, envOf, valPure, ans])
          | _ => return none
      | (``Phrase.ite, #[_, _, c, t, f]) => do
          let some pC ← buildPure 128 info.fo c | return none
          let some pT ← buildPure 128 info.fo t | return none
          let some pF ← buildPure 128 info.fo f | return none
          let some hC ← buildValConstIn fuel info envOf kinds c pC | return none
          let some hT ← buildValQuadIn fuel info envOf kinds t pT | return none
          let some hF ← buildValQuadIn fuel info envOf kinds f pF | return none
          return some (← mkAppM ``ValQuadIn.ite_const #[hC, hT, hF])
      | (``Phrase.app, #[_, bound, _, fn, rhs]) => do
          let fn ← peelVal 32 fn
          match fn.consumeMData.getAppFnArgs with
          | (``Phrase.lam, #[_, _, _, body]) => do
              let some pRhs ← buildPure 128 info.fo rhs | return none
              let some (bFO, bTr, bFr) ← buildTyMeta 64 bound | return none
              let info' ← info.cons bound bFO bTr bFr
              let some pBody ← buildPure 128 info'.fo body | return none
              let drawTy := realCarrierExpr
              let envOf' ← withLocalDeclD `d drawTy fun d => do
                let ev ← mkAppM ``Phrase.eval #[mkConst ``RePPL.Ch.Carrier.Base.base, rhs, pRhs, mkApp envOf d]
                let sh ← mkAppM ``Ty.share #[mkConst ``RePPL.Ch.Carrier.Base.base, bound, ev]
                mkLambdaFVars #[d] (← mkAppM ``Prod.mk #[sh, mkApp envOf d])
              let headKind ← do
                if let some hConst ← buildValConstIn fuel info envOf kinds rhs pRhs then
                  let shareFn ← mkAppM ``Ty.share #[mkConst ``RePPL.Ch.Carrier.Base.base, bound]
                  let eqPrf ← withLocalDeclD `d drawTy fun d => do
                    mkLambdaFVars #[d] (← mkCongrArg shareFn (mkApp hConst d))
                  pure (.const eqPrf)
                else if (← whnfR bound).isAppOf ``Ty.real then
                  match ← buildValAffineIn fuel info envOf kinds rhs pRhs with
                  | some hAff => pure (.affine hAff)
                  | none => pure .unknown
                else pure .unknown
              let some hBody ← buildValQuadIn fuel info' envOf' (headKind :: kinds) body pBody | return none
              return some (← mkAppOptM ``ValQuadIn.letIn
                #[some info.ctx, some bound, none, some envOf, some rhs, some body, some pRhs, some pBody, some valPure, some hBody])
          | _ => return none
      | _ => return none

/-- Construct the list of `VarDrawKind.const` proofs for all variables reading a
fixed base environment `env : Env base ctx`. -/
def constKindsForCtx : Nat → Expr → Expr → MetaM (List VarDrawKind)
  | 0, _, _ => return []
  | fuel + 1, ctx, env => do
      match (← whnfR ctx).consumeMData.getAppFnArgs with
      | (``List.nil, _) => return []
      | (``List.cons, #[_, _, tail]) => do
          let drawTy := realCarrierExpr
          let fst ← mkAppM ``Prod.fst #[env]
          let eqPrf ← withLocalDeclD `d drawTy fun d => do
            mkLambdaFVars #[d] (← mkEqRefl fst)
          let rest ← constKindsForCtx fuel tail (← mkAppM ``Prod.snd #[env])
          return .const eqPrf :: rest
      | _ => return []

/-- Prove single-site Gaussian quadraticity `∀ env, Quadratic ...` for `bindGaussianRet`. -/
def buildSingleGaussianQuad (info : CtxInfo) (arg argPure val valPure : Expr) :
    ReverseM (Option Expr) := do
  let realAllTy := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
  let info1 ← info.cons realAllTy
    (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.real) (mkConst ``Domain.all))
    (mkApp (mkConst ``tracked_real) (mkConst ``Domain.all))
    (mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real) (mkConst ``Domain.all))
  let envTy ← mkAppM ``Env #[mkConst ``RePPL.Ch.Carrier.Base.base, info.ctx]
  let drawTy := realCarrierExpr
  let prf? ← withLocalDeclD `env envTy fun env => do
    let argEval ← mkAppM ``Phrase.eval #[mkConst ``RePPL.Ch.Carrier.Base.base, arg, argPure, env]
    let envOf ← withLocalDeclD `draw drawTy fun draw => do
      let aff ← mkAppM ``RePPL.Distributions.Normal.Affine.affineAt #[argEval, draw]
      let z ← mkAppM ``RePPL.Ch.Carrier.Stock.Real.realLift #[aff]
      mkLambdaFVars #[draw] (← mkAppM ``Prod.mk #[z, env])
    let headAff ← mkAppM ``RePPL.Inference.ADEV.Reverse.Envelope.Quadratic.AffineIn.affineAt #[argEval]
    let tailKinds ← constKindsForCtx 64 info.ctx env
    let some hQuad ← buildValQuadIn 128 info1 envOf (.affine headAff :: tailKinds) val valPure
      | return none
    some <$> mkLambdaFVars #[env] hQuad
  let some prf := prf? | return none
  some <$> hoistProp "quad" prf

/-- Prove 2-site Gaussian biquadraticity `∀ env, Biquadratic ...` for
`bindGaussianGaussianRet`. Supports both mean-field (`arg2` independent of `z1`)
and hierarchical (`arg2` mean affine in `z1`, variance constant in `z1`) VAEs. -/
def buildTwoGaussianBiquad (info : CtxInfo) (arg1 arg1Pure arg2 arg2Pure val valPure : Expr) :
    ReverseM (Option Expr) := do
  let realAllTy := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
  let realAllFO := mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.real) (mkConst ``Domain.all)
  let realAllFr := mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real) (mkConst ``Domain.all)
  let info1 ← info.cons realAllTy realAllFO (mkApp (mkConst ``tracked_real) (mkConst ``Domain.all)) realAllFr
  let info2 ← info1.cons realAllTy realAllFO (mkApp (mkConst ``tracked_real) (mkConst ``Domain.all)) realAllFr
  let envTy ← mkAppM ``Env #[mkConst ``RePPL.Ch.Carrier.Base.base, info.ctx]
  let drawTy := realCarrierExpr
  let prf? ← withLocalDeclD `env envTy fun env => do
    let arg1Eval ← mkAppM ``Phrase.eval #[mkConst ``RePPL.Ch.Carrier.Base.base, arg1, arg1Pure, env]
    let tailKinds ← constKindsForCtx 64 info.ctx env
    let z1Of (d1 : Expr) : MetaM Expr := do
      let aff ← mkAppM ``RePPL.Distributions.Normal.Affine.affineAt #[arg1Eval, d1]
      mkAppM ``RePPL.Ch.Carrier.Stock.Real.realLift #[aff]
    let env1Of ← withLocalDeclD `d1 drawTy fun d1 => do
      mkLambdaFVars #[d1] (← mkAppM ``Prod.mk #[← z1Of d1, env])
    let z1Aff ← mkAppM ``RePPL.Inference.ADEV.Reverse.Envelope.Quadratic.AffineIn.affineAt #[arg1Eval]
    let part1? ← withLocalDeclD `d2 drawTy fun d2 => do
      let envOf1 ← withLocalDeclD `d1 drawTy fun d1 => do
        let z1 ← z1Of d1
        let arg2Eval ← mkAppM ``Phrase.eval
          #[mkConst ``RePPL.Ch.Carrier.Base.base, arg2, arg2Pure, ← mkAppM ``Prod.mk #[z1, env]]
        let aff2 ← mkAppM ``RePPL.Distributions.Normal.Affine.affineAt #[arg2Eval, d2]
        let z2 ← mkAppM ``RePPL.Ch.Carrier.Stock.Real.realLift #[aff2]
        mkLambdaFVars #[d1] (← mkAppM ``Prod.mk #[z2, ← mkAppM ``Prod.mk #[z1, env]])
      let z2Kind ← do
        if let some hArg2Const ← buildValConstIn 128 info1 env1Of (.affine z1Aff :: tailKinds) arg2 arg2Pure then
          let eqPrf ← withLocalDeclD `d1 drawTy fun d1 => do
            let liftAff ← withLocalDeclD `p (← inferType arg1Eval) fun p => do
              let aff ← mkAppM ``RePPL.Distributions.Normal.Affine.affineAt #[p, d2]
              mkLambdaFVars #[p] (← mkAppM ``RePPL.Ch.Carrier.Stock.Real.realLift #[aff])
            mkLambdaFVars #[d1] (← mkCongrArg liftAff (mkApp hArg2Const d1))
          pure (.const eqPrf)
        else
          let arg2Peeled ← peelVal 32 arg2
          match arg2Peeled.consumeMData.getAppFnArgs with
          | (``Phrase.pair, #[_, _, _, meanVal, varVal]) => do
              let some pM ← buildPure 128 info1.fo meanVal | return none
              let some pV ← buildPure 128 info1.fo varVal | return none
              let some hMeanAff ← buildValAffineIn 128 info1 env1Of (.affine z1Aff :: tailKinds) meanVal pM
                | return none
              let some hVarConst ← buildValConstIn 128 info1 env1Of (.affine z1Aff :: tailKinds) varVal pV
                | return none
              let aff ← mkAppOptM ``affineAt_pair_of_affine_const
                #[some info1.ctx, some env1Of, some meanVal, some varVal, some pM, some pV,
                  some arg2Pure, some hMeanAff, some hVarConst, some d2]
              pure (.affine aff)
          | _ => pure .unknown
      let some hQ1 ← buildValQuadIn 128 info2 envOf1 (z2Kind :: .affine z1Aff :: tailKinds) val valPure
        | return none
      some <$> mkLambdaFVars #[d2] hQ1
    let some part1 := part1? | return none
    let part2? ← withLocalDeclD `d1 drawTy fun d1 => do
      let z1 ← z1Of d1
      let arg2Eval ← mkAppM ``Phrase.eval
        #[mkConst ``RePPL.Ch.Carrier.Base.base, arg2, arg2Pure, ← mkAppM ``Prod.mk #[z1, env]]
      let envOf2 ← withLocalDeclD `d2 drawTy fun d2 => do
        let aff2 ← mkAppM ``RePPL.Distributions.Normal.Affine.affineAt #[arg2Eval, d2]
        let z2 ← mkAppM ``RePPL.Ch.Carrier.Stock.Real.realLift #[aff2]
        mkLambdaFVars #[d2] (← mkAppM ``Prod.mk #[z2, ← mkAppM ``Prod.mk #[z1, env]])
      let z2Aff ← mkAppM ``RePPL.Inference.ADEV.Reverse.Envelope.Quadratic.AffineIn.affineAt #[arg2Eval]
      let z1Const ← withLocalDeclD `d2 drawTy fun d2 => do mkLambdaFVars #[d2] (← mkEqRefl z1)
      let some hQ2 ← buildValQuadIn 128 info2 envOf2 (.affine z2Aff :: .const z1Const :: tailKinds) val valPure
        | return none
      some <$> mkLambdaFVars #[d1] hQ2
    let some part2 := part2? | return none
    let bi ← mkAppM ``And.intro #[part1, part2]
    some <$> mkLambdaFVars #[env] bi
  let some prf := prf? | return none
  some <$> hoistProp "biquad" prf

/-! ### Compositional `ValidBalls` builder -/

/-- Peel a validity predicate body without unfolding `True`, `And`,
`Dedekind.lt`, or universal quantifiers. -/
def peelPred : Nat → Expr → MetaM Expr
  | 0, e => instantiateMVars e
  | fuel + 1, e => do
      let e := (← instantiateMVars e).consumeMData
      match e with
      | .letE _ _ v b _ => peelPred fuel (b.instantiate1 v)
      | .forallE .. => return e
      | _ =>
          let e := e.headBeta
          if let some name := e.getAppFn.constName? then
            if name == ``True || name == ``And ||
                name == ``Probability.Real.Construction.Dedekind.lt then
              return e
            if let some unfolded ← unfoldDefinition? e then
              return ← peelPred fuel unfolded
          return e

/-- Build `ValidBalls euclidean valid` structurally across `everywhere`,
conjunctions, open intervals, scalar bounds, products, and tensors. -/
def buildValidBalls : Nat → Expr → Expr → MetaM (Option Expr)
  | 0, _, _ => return none
  | fuel + 1, euclidean, valid => do
      let euclidean ← whnf (← instantiateMVars euclidean)
      let valid ← instantiateMVars valid
      let some ty := (← inferType euclidean).getAppArgs[0]? | return none
      let paramDenote ← mkAppM ``Ty.denote #[ty, mkConst ``RePPL.Ch.Carrier.Base.base]
      let reduced? ← withLocalDeclD `x paramDenote fun x => do
        let body ← peelPred 32 (mkApp valid x)
        if body.isConstOf ``True then
          let all ← mkLambdaFVars #[x] (mkConst ``True.intro)
          return some (← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls.of_forall
            #[some ty, some euclidean, some valid, some all])
        match body.consumeMData.getAppFnArgs with
        | (``And, #[p, q]) => do
            let v1 ← mkLambdaFVars #[x] p
            let v2 ← mkLambdaFVars #[x] q
            let some b1 ← buildValidBalls fuel euclidean v1 | return none
            let some b2 ← buildValidBalls fuel euclidean v2 | return none
            return some (← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls.and
              #[some ty, some euclidean, some v1, some v2, some b1, some b2])
        | _ => pure ()
        match euclidean.consumeMData.getAppFnArgs with
        | (``RePPL.Inference.ADEV.Requests.Directional.Euclidean.real, #[]) => do
            match body.consumeMData.getAppFnArgs with
            | (``Probability.Real.Construction.Dedekind.lt, #[a, b]) => do
                let xVal ← mkAppM ``Subtype.val #[x]
                if !a.containsFVar x.fvarId! && (← isDefEq b xVal) then
                  return some (← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls.gtConst #[a])
                if !b.containsFVar x.fvarId! && (← isDefEq a xVal) then
                  return some (← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls.ltConst #[b])
                return none
            | _ => return none
        | (``RePPL.Inference.ADEV.Requests.Directional.Euclidean.product, #[l, r, eL, eR]) => do
            let lDen ← mkAppM ``Ty.denote #[l, mkConst ``RePPL.Ch.Carrier.Base.base]
            let rDen ← mkAppM ``Ty.denote #[r, mkConst ``RePPL.Ch.Carrier.Base.base]
            let x1 ← mkAppM ``Prod.fst #[x]
            let x2 ← mkAppM ``Prod.snd #[x]
            let abstracted1 ← withLocalDeclD `y lDen fun y => do
              let replaced ← Meta.transform body (pre := fun sub => do
                match sub.consumeMData with
                | .proj ``Prod 0 e => if e == x then return .done y
                | _ =>
                    match sub.consumeMData.getAppFnArgs with
                    | (``Prod.fst, #[_, _, e]) => if e == x then return .done y
                    | _ =>
                        if ← withoutModifyingState (withNewMCtxDepth (isDefEq sub x1)) then
                          return .done y
                return .continue)
              if !replaced.containsFVar x.fvarId! then
                return some (← mkLambdaFVars #[y] replaced)
              return none
            if let some vL := abstracted1 then
              if let some bL ← buildValidBalls fuel eL vL then
                return some (← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls.left
                  #[some l, some r, some eL, some eR, some vL, some bL])
            let abstracted2 ← withLocalDeclD `y rDen fun y => do
              let replaced ← Meta.transform body (pre := fun sub => do
                match sub.consumeMData with
                | .proj ``Prod 1 e => if e == x then return .done y
                | _ =>
                    match sub.consumeMData.getAppFnArgs with
                    | (``Prod.snd, #[_, _, e]) => if e == x then return .done y
                    | _ =>
                        if ← withoutModifyingState (withNewMCtxDepth (isDefEq sub x2)) then
                          return .done y
                return .continue)
              if !replaced.containsFVar x.fvarId! then
                return some (← mkLambdaFVars #[y] replaced)
              return none
            if let some vR := abstracted2 then
              if let some bR ← buildValidBalls fuel eR vR then
                return some (← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls.right
                  #[some l, some r, some eL, some eR, some vR, some bR])
            return none
        | (``RePPL.Inference.ADEV.Requests.Directional.Euclidean.tensor, #[shape, elem, eE]) => do
            match body with
            | .forallE idxName idxTy inner _ => do
                let eDen ← mkAppM ``Ty.denote #[elem, mkConst ``RePPL.Ch.Carrier.Base.base]
                let vE? ← withLocalDeclD idxName idxTy fun idx => do
                  let inner' := inner.instantiate1 idx
                  let xIdx := mkApp x idx
                  withLocalDeclD `y eDen fun y => do
                    let replaced ← Meta.transform inner' (pre := fun sub => do
                      if ← withoutModifyingState (withNewMCtxDepth (isDefEq sub xIdx)) then
                        return .done y
                      return .continue)
                    if !replaced.containsFVar x.fvarId! && !replaced.containsFVar idx.fvarId! then
                      return some (← mkLambdaFVars #[y] replaced)
                    return none
                let some vE := vE? | return none
                let some bE ← buildValidBalls fuel eE vE | return none
                return some (← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls.tensorAll
                  #[some shape, some elem, some eE, some vE, some bE])
            | _ => return none
        | _ => return none
      return reduced?

/-! ### Compositional `SplitBuilt` and `CodeExpectation` builders -/

/-- Build `ValueEvidence env tyFO val` from a `Pure val` proof. -/
def mkValueEvidence (envFO tyFO val valPure : Expr) : MetaM Expr := do
  let meas ← mkAppM ``RePPL.Ch.Meaning.Measurable.Evidence.valueMeasurable
    #[envFO, tyFO, val, valPure]
  mkAppM ``RePPL.Ch.Meaning.Measurable.ValueEvidence.mk #[valPure, meas]

/-- Build dual `ValueEvidence` for `dualValue val` from a `Pure val` proof. -/
def mkDualValueEvidence (envFO tyFO val valPure : Expr) : MetaM Expr := do
  let dualEnv ← mkAppM ``RePPL.Inference.ADEV.Dual.Core.dual_firstOrderContext #[envFO]
  let dualTy ← mkAppM ``RePPL.Inference.ADEV.Dual.Core.dual_firstOrder #[tyFO]
  let dualVal ← mkAppM ``RePPL.Inference.ADEV.Dual.Core.dualValue #[val]
  let dualPure ← mkAppM ``RePPL.Inference.ADEV.Dual.Core.dualValue_pure #[valPure]
  mkValueEvidence dualEnv dualTy dualVal dualPure

/-- Build `SplitBuilt` bottom-up for a scalar-valued program under
`Loss.identity info.ctx domain`, binding sequential sites with named `let`s. -/
def buildSplitBuilt : Nat → CtxInfo → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _ => return none
  | fuel + 1, info, domain, program => do
      let peeled ← peelCode 64 program
      let realAllFO := mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.real) (mkConst ``Domain.all)
      let loss ← mkAppOptM ``RePPL.Inference.ADEV.Rules.Loss.identity
        #[some info.ctx, some domain, some (mkConst ``Probability.Analysis.Real.Side.two)]
      match peeled.consumeMData.getAppFnArgs with
      | (``Phrase.ret, #[_, _, val]) => do
          let some eVal ← buildValueSplit 256 info val | return none
          let some hAdm ← buildAdmissibleAll 256 info val eVal.pureProof | return none
          let admAlong ← mkAppOptM ``AdmissibleAll.toAlongRelated
            #[none, none, some domain, some val, some eVal.pureProof, some hAdm]
          let admAlong ← hoistProp "adm_ret" admAlong
          let realAllTr := mkApp (mkConst ``tracked_real) (mkConst ``Domain.all)
          let realAllFr := mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real)
            (mkConst ``Domain.all)
          some <$> mkAppOptM ``SplitBuilt.ret
            #[some info.ctx, some (mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)),
              some info.fo, some realAllFO, some info.tracked, some realAllTr,
              some info.free, some realAllFr, some val, some eVal.pureProof, some loss, some eVal.split, some admAlong]
      | (``Phrase.lift, #[_, _, inner]) => do
          let some innerSB ← buildSplitBuilt fuel info domain inner | return none
          some <$> mkAppM ``SplitBuilt.lift #[innerSB]
      | (``Phrase.bind, #[_, first, _, _, _, src, body]) => do
          let srcPeeled ← peelCode 64 src
          match srcPeeled.consumeMData.getAppFnArgs with
          | (``Phrase.ret, #[_, _, val]) => do
              let some eVal ← buildValueSplit 256 info val | return none
              let some hAdm ← buildAdmissibleAll 256 info val eVal.pureProof | return none
              let admAlong ← mkAppOptM ``AdmissibleAll.toAlongRelated
                #[none, none, some domain, some val, some eVal.pureProof, some hAdm]
              let admAlong ← hoistProp "adm_let" admAlong
              let some (firstFO, _, firstFree) ← buildTyMeta 64 first | return none
              let info' ← info.cons first firstFO eVal.tracked firstFree
              let envTy' ← mkAppM ``Env #[mkConst ``RePPL.Ch.Carrier.Base.base, info'.ctx]
              let domain' ← withLocalDeclD `e envTy' fun e => do
                mkLambdaFVars #[e] (mkApp domain (← mkAppM ``Prod.snd #[e]))
              let some bodySB ← buildSplitBuilt fuel info' domain' body | return none
              let sbTy ← inferType bodySB
              withLetDecl `site_body sbTy bodySB fun bVar => do
                let realAllTr := mkApp (mkConst ``tracked_real) (mkConst ``Domain.all)
                let realAllFr := mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real)
                  (mkConst ``Domain.all)
                let res ← mkAppOptM ``SplitBuilt.bindRet
                  #[some info.ctx, some first, some (mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)), none,
                    some info.fo, some firstFO, some realAllFO,
                    some info.tracked, some eVal.tracked, some realAllTr,
                    some info.free, some firstFree, some realAllFr,
                    some val, some eVal.pureProof, some body, some loss, some eVal.split, some admAlong, some bVar]
                some <$> mkLetFVars #[bVar] res
          | _ =>
              if let some (count, neZ, weights) ← matchCategoricalCall? srcPeeled then
                let some eW ← buildValueSplit 256 info weights | return none
                let some hAdm ← buildAdmissibleAll 256 info weights eW.pureProof | return none
                let some hAllPos ← buildAllPos 128 info weights eW.pureProof | return none
                let hAdmAll ← mkAppM ``AdmissibleAll.toForall #[hAdm]
                let supp ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.categoricalSupport_of_pos
                  #[some info.ctx, some count, some neZ, some domain, some weights,
                    some eW.pureProof, some hAdmAll, some hAllPos]
                let supp ← hoistProp "cat_supp" supp
                let shape ← mkAppOptM ``List.cons #[some (mkConst ``Nat), some count,
                  some (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))]
                let idxTy := mkApp (mkConst ``Ty.index) shape
                let idxFO := mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape
                let idxFr := mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.index) shape
                let info' ← info.cons idxTy idxFO (mkApp (mkConst ``tracked_index) shape) idxFr
                let envTy' ← mkAppM ``Env #[mkConst ``RePPL.Ch.Carrier.Base.base, info'.ctx]
                let domain' ← withLocalDeclD `e envTy' fun e => do
                  mkLambdaFVars #[e] (mkApp domain (← mkAppM ``Prod.snd #[e]))
                let some bodySB ← buildSplitBuilt fuel info' domain' body | return none
                let sbTy ← inferType bodySB
                withLetDecl `site_cat_body sbTy bodySB fun bVar => do
                  let realAllTr := mkApp (mkConst ``tracked_real) (mkConst ``Domain.all)
                  let realAllFr := mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real)
                    (mkConst ``Domain.all)
                  let res ← mkAppOptM ``SplitBuilt.bindCategorical
                    #[some info.ctx, some count, some neZ, some (mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)), none,
                      some info.fo, some realAllFO,
                      some info.tracked, some realAllTr, some info.free, some realAllFr,
                      some weights, some eW.pureProof,
                      some body, some loss, some eW.split, some supp, some bVar]
                  some <$> mkLetFVars #[bVar] res
              else if let some arg1 ← matchGaussianCall? info.ctx srcPeeled then
                let some eArg1 ← buildValueSplit 256 info arg1 | return none
                let some hAdm1 ← buildAdmissibleAll 256 info arg1 eArg1.pureProof | return none
                let adm1 ← hoistProp "adm_g1" (← mkAppOptM ``AdmissibleAll.toAlongRelated
                  #[none, none, some domain, some arg1, some eArg1.pureProof, some hAdm1])
                let paramOrder := mkConst ``RePPL.Distributions.Normal.Polar.Proposal.parameterOrder
                let ev1 ← mkValueEvidence info.fo paramOrder arg1 eArg1.pureProof
                let dualEv1 ← mkDualValueEvidence info.fo paramOrder arg1 eArg1.pureProof
                let realAllTy := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
                let realAllFr := mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real)
                  (mkConst ``Domain.all)
                let info1 ← info.cons realAllTy realAllFO (mkApp (mkConst ``tracked_real) (mkConst ``Domain.all)) realAllFr
                let bodyPeeled ← peelCode 64 body
                match bodyPeeled.consumeMData.getAppFnArgs with
                | (``Phrase.ret, #[_, _, val]) => do
                    let some eVal ← buildValueSplit 256 info1 val | return none
                    let some hAdmV ← buildAdmissibleAll 256 info1 val eVal.pureProof | return none
                    let admV ← hoistProp "adm_gv" (← mkAppOptM ``AdmissibleAll.toAlongRelated1
                      #[none, none, none, some domain, some val, some eVal.pureProof, some hAdmV])
                    let some hQuadAll ← buildSingleGaussianQuad info arg1 eArg1.pureProof val eVal.pureProof
                      | return none
                    let quadAlong ← hoistProp "quad_along" (← mkAppOptM ``alongRelated_of_forall_env
                      #[some info.ctx, some domain, none, some hQuadAll])
                    some <$> mkAppOptM ``SplitBuilt.bindGaussianRet
                      #[some info.ctx, some info.fo, some info.tracked, some info.free, some domain,
                        some arg1, some ev1, some dualEv1, some eArg1.split,
                        some val, some eVal.pureProof, some eVal.split, some adm1, some admV, some quadAlong]
                | (``Phrase.bind, #[_, _, _, _, _, src2, body2]) => do
                    let some arg2 ← matchGaussianCall? info1.ctx src2 | return none
                    let body2Peeled ← peelCode 64 body2
                    match body2Peeled.consumeMData.getAppFnArgs with
                    | (``Phrase.ret, #[_, _, val]) => do
                        let some eArg2 ← buildValueSplit 256 info1 arg2 | return none
                        let some hAdm2 ← buildAdmissibleAll 256 info1 arg2 eArg2.pureProof | return none
                        let adm2 ← hoistProp "adm_g2" (← mkAppOptM ``AdmissibleAll.toAlongRelated1
                          #[none, none, none, some domain, some arg2, some eArg2.pureProof, some hAdm2])
                        let ev2 ← mkValueEvidence info1.fo paramOrder arg2 eArg2.pureProof
                        let dualEv2 ← mkDualValueEvidence info1.fo paramOrder arg2 eArg2.pureProof
                        let info2 ← info1.cons realAllTy realAllFO (mkApp (mkConst ``tracked_real) (mkConst ``Domain.all)) realAllFr
                        let some eVal ← buildValueSplit 256 info2 val | return none
                        let some hAdmV ← buildAdmissibleAll 256 info2 val eVal.pureProof | return none
                        let admV ← hoistProp "adm_g2v" (← mkAppOptM ``AdmissibleAll.toAlongRelated2
                          #[none, none, none, none, some domain, some val, some eVal.pureProof, some hAdmV])
                        let some hBiquadAll ← buildTwoGaussianBiquad info arg1 eArg1.pureProof
                          arg2 eArg2.pureProof val eVal.pureProof | return none
                        let some hInnerQuadAll ← buildSingleGaussianQuad info1 arg2 eArg2.pureProof
                          val eVal.pureProof | return none
                        let biquadAlong ← hoistProp "biquad_along" (← mkAppOptM ``alongRelated_of_forall_env
                          #[some info.ctx, some domain, none, some hBiquadAll])
                        let env1Ty ← mkAppM ``Env #[mkConst ``RePPL.Ch.Carrier.Base.base, info1.ctx]
                        let domain1 ← withLocalDeclD `e env1Ty fun e => do
                          mkLambdaFVars #[e] (mkApp domain (← mkAppM ``Prod.snd #[e]))
                        let innerQuadAlong ← hoistProp "iquad_along" (← mkAppOptM ``alongRelated_of_forall_env
                          #[some info1.ctx, some domain1, none, some hInnerQuadAll])
                        some <$> mkAppOptM ``SplitBuilt.bindGaussianGaussianRet
                          #[some info.ctx, some info.fo, some info.tracked, some info.free, some domain,
                            some arg1, some ev1, some dualEv1, some eArg1.split,
                            some arg2, some ev2, some dualEv2, some eArg2.split,
                            some val, some eVal.pureProof, some eVal.split,
                            some adm1, some adm2, some admV, some biquadAlong, some innerQuadAlong]
                    | _ => return none
                | _ => return none
              else return none
      | _ => failWith m!"buildSplitBuilt: unsupported code head {peeled.getAppFn}"

/-- Build `(FirstOrderInterpretation, CodeExpectation)` bottom-up for `Request.Regular`. -/
def buildCodeExpectation : Nat → CtxInfo → Expr → Option Expr → ReverseM (Option (Expr × Expr))
  | 0, _, _, _ => return none
  | fuel + 1, info, program, interp? => do
      let peeled ← peelCode 64 program
      let realAllFO := mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.real) (mkConst ``Domain.all)
      match peeled.consumeMData.getAppFnArgs with
      | (``Phrase.ret, #[_, _, val]) => do
          let some pVal ← buildPure 128 info.fo val | return none
          let some hDiff ← buildValDiff 256 info val pVal | return none
          let interp ← match interp? with
            | some i => pure i
            | none => hoistProp "fo_ret" (← mkAppM ``foInterp_ret #[info.fo, realAllFO, val, pVal])
          let ce ← mkAppOptM ``CodeExpectation.ret
            #[some info.ctx, some info.fo, some val, some pVal, some interp, some hDiff]
          return some (interp, ce)
      | (``Phrase.lift, #[_, _, inner]) => do
          let some (innerInterp, innerCE) ← buildCodeExpectation fuel info inner none | return none
          let interp ← match interp? with
            | some i => pure i
            | none => hoistProp "fo_lift" (← mkAppM ``foInterp_lift #[innerInterp])
          let ce ← mkAppM ``CodeExpectation.lift #[interp, innerCE]
          return some (interp, ce)
      | (``Phrase.bind, #[_, first, _, _, _, src, body]) => do
          let srcPeeled ← peelCode 64 src
          match srcPeeled.consumeMData.getAppFnArgs with
          | (``Phrase.ret, #[_, _, val]) => do
              let some pVal ← buildPure 128 info.fo val | return none
              let some hDiff ← buildValDiff 256 info val pVal | return none
              let some (firstFO, firstTr, firstFree) ← buildTyMeta 64 first | return none
              let info' ← info.cons first firstFO firstTr firstFree
              let some (bodyInterp, bodyCE) ← buildCodeExpectation fuel info' body none | return none
              let interp ← match interp? with
                | some i => pure i
                | none =>
                    let srcInterp ← mkAppM ``foInterp_ret #[info.fo, firstFO, val, pVal]
                    hoistProp "fo_bind_ret" (← mkAppM ``foInterp_bind #[srcInterp, bodyInterp])
              let ceTy ← inferType bodyCE
              let ce ← withLetDecl `exp_body ceTy bodyCE fun bVar => do
                let res ← mkAppOptM ``CodeExpectation.bindRet
                  #[some info.ctx, some first, none, some info.fo, some firstFO, some val, some pVal,
                    some body, some bodyInterp, some interp, some hDiff, some bVar]
                mkLetFVars #[bVar] res
              return some (interp, ce)
          | _ =>
              if let some (count, neZ, weights) ← matchCategoricalCall? srcPeeled then
                let some pW ← buildPure 128 info.fo weights | return none
                let some hDiffW ← buildValDiff 256 info weights pW | return none
                let some hAllPos ← buildAllPos 128 info weights pW | return none
                let hTotPos ← hoistProp "cat_tot"
                  (← mkAppOptM ``CodeExpectation.totalPos_of_allPos
                    #[some info.ctx, some count, some neZ, some weights, some pW, some hAllPos])
                let shape ← mkAppOptM ``List.cons #[some (mkConst ``Nat), some count,
                  some (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat))]
                let idxTy := mkApp (mkConst ``Ty.index) shape
                let idxFO := mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape
                let idxFr := mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.index) shape
                let info' ← info.cons idxTy idxFO (mkApp (mkConst ``tracked_index) shape) idxFr
                let some (bodyInterp, bodyCE) ← buildCodeExpectation fuel info' body none | return none
                let interp ← match interp? with
                  | some i => pure i
                  | none =>
                      let catInterp ← mkAppOptM ``foInterp_categorical
                        #[some info.ctx, some count, some neZ, some info.fo, some weights, some pW]
                      hoistProp "fo_bind_cat" (← mkAppM ``foInterp_bind #[catInterp, bodyInterp])
                let ceTy ← inferType bodyCE
                let ce ← withLetDecl `exp_cat_body ceTy bodyCE fun bVar => do
                  let res ← mkAppOptM ``CodeExpectation.bindCategorical
                    #[some info.ctx, some count, some neZ, none, some info.fo, some weights, some pW,
                      some body, some bodyInterp, some interp, some hDiffW, some hTotPos, some bVar]
                  mkLetFVars #[bVar] res
                return some (interp, ce)
              else if let some arg1 ← matchGaussianCall? info.ctx srcPeeled then
                let some pArg1 ← buildPure 128 info.fo arg1 | return none
                let some hDiff1 ← buildValDiff 256 info arg1 pArg1 | return none
                let paramOrder := mkConst ``RePPL.Distributions.Normal.Polar.Proposal.parameterOrder
                let ev1 ← mkValueEvidence info.fo paramOrder arg1 pArg1
                let realAllTy := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
                let realAllFr := mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real)
                  (mkConst ``Domain.all)
                let info1 ← info.cons realAllTy realAllFO (mkApp (mkConst ``tracked_real) (mkConst ``Domain.all)) realAllFr
                let bodyPeeled ← peelCode 64 body
                match bodyPeeled.consumeMData.getAppFnArgs with
                | (``Phrase.ret, #[_, _, val]) => do
                    let some pVal ← buildPure 128 info1.fo val | return none
                    let some hDiffV ← buildValDiff 256 info1 val pVal | return none
                    let some hQuad ← buildSingleGaussianQuad info arg1 pArg1 val pVal | return none
                    let interp ← match interp? with
                      | some i => pure i
                      | none =>
                          let g1 ← mkAppM ``foInterp_gaussian #[info.fo, arg1, ev1]
                          let rv ← mkAppM ``foInterp_ret #[info1.fo, realAllFO, val, pVal]
                          hoistProp "fo_g1" (← mkAppM ``foInterp_bind #[g1, rv])
                    let ce ← mkAppOptM ``CodeExpectation.bindGaussianRet
                      #[some info.ctx, some info.fo, some arg1, some ev1, some val, some pVal,
                        some interp, some hDiff1, some hDiffV, some hQuad]
                    return some (interp, ce)
                | (``Phrase.bind, #[_, _, _, _, _, src2, body2]) => do
                    let some arg2 ← matchGaussianCall? info1.ctx src2 | return none
                    let body2Peeled ← peelCode 64 body2
                    match body2Peeled.consumeMData.getAppFnArgs with
                    | (``Phrase.ret, #[_, _, val]) => do
                        let some pArg2 ← buildPure 128 info1.fo arg2 | return none
                        let some hDiff2 ← buildValDiff 256 info1 arg2 pArg2 | return none
                        let ev2 ← mkValueEvidence info1.fo paramOrder arg2 pArg2
                        let info2 ← info1.cons realAllTy realAllFO (mkApp (mkConst ``tracked_real) (mkConst ``Domain.all)) realAllFr
                        let some pVal ← buildPure 128 info2.fo val | return none
                        let some hDiffV ← buildValDiff 256 info2 val pVal | return none
                        let some hBiquad ← buildTwoGaussianBiquad info arg1 pArg1 arg2 pArg2 val pVal
                          | return none
                        let interp ← match interp? with
                          | some i => pure i
                          | none =>
                              let g1 ← mkAppM ``foInterp_gaussian #[info.fo, arg1, ev1]
                              let g2 ← mkAppM ``foInterp_gaussian #[info1.fo, arg2, ev2]
                              let rv ← mkAppM ``foInterp_ret #[info2.fo, realAllFO, val, pVal]
                              let innerB ← mkAppM ``foInterp_bind #[g2, rv]
                              hoistProp "fo_g2" (← mkAppM ``foInterp_bind #[g1, innerB])
                        let ce ← mkAppOptM ``CodeExpectation.bindGaussianGaussianRet
                          #[some info.ctx, some info.fo, some arg1, some ev1, some arg2, some ev2,
                            some val, some pVal, some interp, some hDiff1, some hDiff2, some hDiffV,
                            some hBiquad]
                        return some (interp, ce)
                    | _ => return none
                | _ => return none
              else return none
      | _ => return none

/-! ### Goal closers and `SiteFold` registration -/

meta initialize registerTraceClass `RePPL.derive.reverse

/-- Close `ExactReversePremise euclidean valid program`. -/
def closeExactPremise (goal : MVarId) (ty grade euclidean valid program : Expr) :
    TacticM Bool := goal.withContext do
  let saved ← saveState
  try
    let (res?, st) ← ((do
      let info ← rootCtxInfo ty euclidean
      let domain ← mkAppM ``RePPL.Inference.ADEV.Sound.validDomain #[valid]
      let some sb ← buildSplitBuilt 64 info domain program
        | return ← failWith m!"reverse exact: buildSplitBuilt failed on {program}"
      let some balls ← buildValidBalls 64 euclidean valid
        | return ← failWith m!"reverse exact: buildValidBalls failed on {valid}"
      let ballsTy ← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls #[euclidean, valid]
      let balls ← hoistPropAs "balls" ballsTy balls
      let nbhd ← hoistProp "nbhd"
        (← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls.toNeighborhoods #[balls])
      let sbTy ← inferType sb
      let full? ← withLetDecl `site_root sbTy sb fun sbVar => do
        let pm ← mkAppM ``SplitBuilt.isPointMass_of_some #[sbVar, ← mkEqRefl (mkConst ``Bool.true)]
        let built ← mkAppM ``SplitBuilt.built #[sbVar]
        let interp ← mkAppM ``RePPL.Inference.ADEV.Plan.Built.interpretation #[built]
        let some (_, ce) ← buildCodeExpectation 64 info program (some interp)
          | return ← failWith m!"reverse exact: buildCodeExpectation failed on {program}"
        let reg ← mkAppOptM ``CodeExpectation.toRegular
          #[some ty, some grade, some euclidean, some valid, some program, some interp, some ce, some balls]
        let prem ← mkAppOptM ``ExactReversePremise.mk
          #[some ty, some grade, some euclidean, some valid, some program, some sbVar, some pm, some nbhd, some reg]
        some <$> mkLetFVars #[sbVar] prem
      return full?) : ReverseM (Option Expr)).run {}
    let some proof := res? | do
      saved.restore
      if let some msg := st.failMsg? then
        trace[RePPL.derive.reverse] "{msg}"
        reverseRefusals.modify (·.insert goal msg)
      return false
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      let pt ← inferType proof
      let gt ← goal.getType
      saved.restore
      let msg := m!"reverse exact: type mismatch\n  got: {pt}\n  expected: {gt}"
      trace[RePPL.derive.reverse] "{msg}"
      reverseRefusals.modify (·.insert goal msg)
      return false
    goal.assignChecked proof
    replaceMainGoal []
    return true
  catch e =>
    let msg := e.toMessageData
    saved.restore
    trace[RePPL.derive.reverse] "reverse exact exception: {msg}"
    reverseRefusals.modify (·.insert goal m!"reverse exact exception: {msg}")
    return false

/-- Close `StagedReversePremise euclidean valid program`. -/
def closeStagedPremise (goal : MVarId) (ty grade euclidean valid program : Expr) :
    TacticM Bool := goal.withContext do
  let saved ← saveState
  try
    let (res?, st) ← ((do
      let info ← rootCtxInfo ty euclidean
      let domain ← mkAppM ``RePPL.Inference.ADEV.Sound.validDomain #[valid]
      let some sb ← buildSplitBuilt 64 info domain program
        | return ← failWith m!"reverse staged: buildSplitBuilt failed on {program}"
      let some balls ← buildValidBalls 64 euclidean valid
        | return ← failWith m!"reverse staged: buildValidBalls failed on {valid}"
      let ballsTy ← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls #[euclidean, valid]
      let balls ← hoistPropAs "balls" ballsTy balls
      let nbhd ← hoistProp "nbhd"
        (← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls.toNeighborhoods #[balls])
      let prem ← mkAppOptM ``StagedReversePremise.mk
        #[some ty, some grade, some euclidean, some valid, some program, some sb, some nbhd]
      return some prem) : ReverseM (Option Expr)).run {}
    let some proof := res? | do
      saved.restore
      if let some msg := st.failMsg? then
        trace[RePPL.derive.reverse] "{msg}"
        reverseRefusals.modify (·.insert goal msg)
      return false
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      let pt ← inferType proof
      let gt ← goal.getType
      saved.restore
      let msg := m!"reverse staged: type mismatch\n  got: {pt}\n  expected: {gt}"
      trace[RePPL.derive.reverse] "{msg}"
      reverseRefusals.modify (·.insert goal msg)
      return false
    goal.assignChecked proof
    replaceMainGoal []
    return true
  catch e =>
    let msg := e.toMessageData
    saved.restore
    trace[RePPL.derive.reverse] "reverse staged exception: {msg}"
    reverseRefusals.modify (·.insert goal m!"reverse staged exception: {msg}")
    return false

/-- Close `Request.Regular euclidean valid (interp.kernel.precomp ...)`. -/
def closeRegular (goal : MVarId) (ty euclidean valid kernel : Expr) :
    TacticM Bool := goal.withContext do
  let saved ← saveState
  try
    let kernel ← whnfR (← instantiateMVars kernel)
    let interp? ← match kernel.consumeMData.getAppFnArgs with
      | (``Probability.Measure.Kernel.precomp, args) => do
          let some rawK := args[args.size - 3]? | pure none
          match (← whnfR rawK).consumeMData.getAppFnArgs with
          | (``RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel, kArgs) =>
              pure kArgs.back?
          | _ => pure none
      | _ => pure none
    let some interp := interp? | saved.restore; return false
    let interpTy ← whnfR (← inferType interp)
    let (``RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation, #[_, grade, _, _, _, program]) :=
      interpTy.consumeMData.getAppFnArgs | saved.restore; return false
    let (res?, st) ← ((do
      let info ← rootCtxInfo ty euclidean
      let some (_, ce) ← buildCodeExpectation 64 info program (some interp)
        | return ← failWith m!"reverse regular: buildCodeExpectation failed on {program}"
      let some balls ← buildValidBalls 64 euclidean valid
        | return ← failWith m!"reverse regular: buildValidBalls failed on {valid}"
      let ballsTy ← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls #[euclidean, valid]
      let balls ← hoistPropAs "balls" ballsTy balls
      let reg ← mkAppOptM ``CodeExpectation.toRegular
        #[some ty, some grade, some euclidean, some valid, some program, some interp, some ce, some balls]
      return some (← hoistProp "regular" reg)) : ReverseM (Option Expr)).run {}
    let some proof := res? | do
      saved.restore
      if let some msg := st.failMsg? then
        trace[RePPL.derive.reverse] "{msg}"
        reverseRefusals.modify (·.insert goal msg)
      return false
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      let pt ← inferType proof
      let gt ← goal.getType
      saved.restore
      let msg := m!"reverse regular: type mismatch\n  got: {pt}\n  expected: {gt}"
      trace[RePPL.derive.reverse] "{msg}"
      reverseRefusals.modify (·.insert goal msg)
      return false
    goal.assignChecked proof
    replaceMainGoal []
    return true
  catch e =>
    let msg := e.toMessageData
    saved.restore
    trace[RePPL.derive.reverse] "reverse regular exception: {msg}"
    reverseRefusals.modify (·.insert goal m!"reverse regular exception: {msg}")
    return false

/-- Close `ValidBalls euclidean valid` or `ValidBall euclidean valid point`. -/
def closeValidBallsGoal (goal : MVarId) (target : Expr) : TacticM Bool := goal.withContext do
  let saved ← saveState
  try
    let target ← whnfR (← instantiateMVars target)
    match target.consumeMData.getAppFnArgs with
    | (``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls, #[_, euclidean, valid]) => do
        let some balls ← buildValidBalls 64 euclidean valid | saved.restore; return false
        unless ← isDefEq (← inferType balls) (← goal.getType) do
          saved.restore; return false
        goal.assignChecked balls
        replaceMainGoal []
        return true
    | (``RePPL.Inference.ADEV.Reverse.Regular.ValidBall, #[_, euclidean, valid, point]) => do
        let some balls ← buildValidBalls 64 euclidean valid | saved.restore; return false
        let lctx ← getLCtx
        for decl in lctx do
          if decl.isImplementationDetail then continue
          if ← withoutModifyingState (withNewMCtxDepth (isDefEq decl.type (mkApp valid point))) then
            let sub ← mkAppM ``Subtype.mk #[point, decl.toExpr]
            let ball := mkApp balls sub
            if ← isDefEq (← inferType ball) (← goal.getType) then
              goal.assignChecked ball
              replaceMainGoal []
              return true
        saved.restore
        return false
    | _ => saved.restore; return false
  catch _ =>
    saved.restore
    return false

/-- Dispatch reverse-mode `derive` site goals cleanly without interfering with
other `derive` sites. -/
def reverseSiteStep (goal : MVarId) (site : Expr) (_only : Bool) : TacticM (Option Bool) :=
  goal.withContext do
    let target ← instantiateMVars site
    let head := target.consumeMData.getAppFn.constName
    if head == ``ExactReversePremise then
      let #[ty, grade, euclidean, valid, program] := target.consumeMData.getAppArgs
        | return some false
      return some (← closeExactPremise goal ty grade euclidean valid program)
    if head == ``StagedReversePremise then
      let #[ty, grade, euclidean, valid, program] := target.consumeMData.getAppArgs
        | return some false
      return some (← closeStagedPremise goal ty grade euclidean valid program)
    if head == ``RePPL.Inference.ADEV.Reverse.Request.Regular then
      let #[ty, euclidean, valid, kernel] := target.consumeMData.getAppArgs | return none
      if ← closeRegular goal ty euclidean valid kernel then
        return some true
      return none
    if head == ``RePPL.Inference.ADEV.Reverse.Regular.ValidBalls ||
        head == ``RePPL.Inference.ADEV.Reverse.Regular.ValidBall then
      if ← closeValidBallsGoal goal target then
        return some true
      return none
    return none

/-- Reverse-mode site fold registered with `derive`. -/
def reverseSiteFold : Core.Tactic.SiteFold.SiteFold where
  step := reverseSiteStep
  trial _ _ _ := return false
  refusal hole := return (← reverseRefusals.get).get? hole
  explain _ hole := return (← reverseRefusals.get).get? hole

meta initialize Core.Tactic.SiteFold.registerSiteFold reverseSiteFold

end RePPL.Inference.Derive.Reverse
