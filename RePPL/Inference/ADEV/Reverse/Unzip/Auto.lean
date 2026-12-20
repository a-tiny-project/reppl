module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.Unzip.Structural
public import RePPL.Inference.ADEV.Reverse.Unzip.Tensor
public import RePPL.Inference.ADEV.Reverse.Unzip.Ops
meta import Trust.Claim

@[expose] public section

/-! Automatic recursive pure-value unzipping: recognizes `recompute` checkpoint
boundaries, shared `letIn` bindings, bulk `tabulateGather`, `dotGeneral`,
`scatterAdd`, `reduce .sum`, `tensorIndex`, `tabulate`, `ite`, pairs and
projections, and smooth unary/binary primitives. Uses structural recursion on a
computable AST node budget so `exhibit.covectorCode` and `exhibit.transposeProgram`
reduce cleanly by kernel `rfl`. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Unzip

open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Ch.Surface.Derived.Recompute
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging

/-! ### Computable AST node count and structural deciders -/

/-- Structural AST node count of any Church phrase (invariant under renaming). -/
def phraseNodes {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Nat
  | _, .var _ => 1
  | _, .unit => 1
  | _, .atomEq l r => phraseNodes l + phraseNodes r + 1
  | _, .indexEq l r => phraseNodes l + phraseNodes r + 1
  | _, .indexArith _ l r => phraseNodes l + phraseNodes r + 1
  | _, .literal _ _ => 1
  | _, .pair a b => phraseNodes a + phraseNodes b + 1
  | _, .projectFirst p => phraseNodes p + 1
  | _, .projectSecond p => phraseNodes p + 1
  | _, .inl v => phraseNodes v + 1
  | _, .inr v => phraseNodes v + 1
  | _, .valueSumCases s l r => phraseNodes s + phraseNodes l + phraseNodes r + 1
  | _, .lam b => phraseNodes b + 1
  | _, .app f a => phraseNodes f + phraseNodes a + 1
  | _, .ite c t f => phraseNodes c + phraseNodes t + phraseNodes f + 1
  | _, .nullary _ => 1
  | _, .unary _ x => phraseNodes x + 1
  | _, .binary _ a b => phraseNodes a + phraseNodes b + 1
  | _, .reduce _ _ t => phraseNodes t + 1
  | _, .tabulate b => phraseNodes b + 1
  | _, .tensorIndex t i => phraseNodes t + phraseNodes i + 1
  | _, .dotGeneral _ _ _ a b => phraseNodes a + phraseNodes b + 1
  | _, .scatterAdd _ b i u => phraseNodes b + phraseNodes i + phraseNodes u + 1
  | _, .argsNil => 1
  | _, .argsCons h t => phraseNodes h + phraseNodes t + 1
  | _, .ret v => phraseNodes v + 1
  | _, .prim _ a => phraseNodes a + 1
  | _, .lift c => phraseNodes c + 1
  | _, .bind a b => phraseNodes a + phraseNodes b + 1
  | _, .score w => phraseNodes w + 1
  | _, .sumCases s l r => phraseNodes s + phraseNodes l + phraseNodes r + 1
  | _, .superpose _ c => phraseNodes c + 1
  | _, .mem _ c => phraseNodes c + 1
  | _, .vmap v c => phraseNodes v + phraseNodes c + 1
  | _, .thunk c => phraseNodes c + 1
  | _, .force v => phraseNodes v + 1
  | _, .promote c => phraseNodes c + 1
  | _, .fail => 1
  | _, .fix s b => phraseNodes s + phraseNodes b + 1
  | _, .foldM i s l => phraseNodes i + phraseNodes s + phraseNodes l + 1
  | _, .normalizeTotal c => phraseNodes c + 1
  | _, .roll v => phraseNodes v + 1
  | _, .unroll v _ => phraseNodes v + 1
  | _, .fold a v _ => phraseNodes a + phraseNodes v + 1
  | _, .memRec _ _ r b => phraseNodes r + phraseNodes b + 1
  | _, .rankFix _ r s b => phraseNodes r + phraseNodes s + phraseNodes b + 1

/-- Decide `SumFree ty` structurally on sum-free first-order types. -/
def sumFree? : (ty : Ty) → Option (PLift (SumFree ty))
  | .unit => some ⟨.unit⟩
  | .bool => some ⟨.bool⟩
  | .atom => some ⟨.atom⟩
  | .nat => some ⟨.nat⟩
  | .real d => some ⟨.real d⟩
  | .index s => some ⟨.index s⟩
  | .product l r => do
      let hl ← sumFree? l
      let hr ← sumFree? r
      some ⟨.product hl.down hr.down⟩
  | .tensor s e => do
      let he ← sumFree? e
      some ⟨.tensor s he.down⟩
  | .sum _ _ | .arrow _ _ | .thunk _ _ | .data _ _ _ => none

/-- Decide `Tracked ty` structurally on tracked types. -/
def tracked? : (ty : Ty) → Option (PLift (Tracked ty))
  | .unit => some ⟨trivial⟩
  | .bool => some ⟨trivial⟩
  | .atom => some ⟨trivial⟩
  | .nat => some ⟨trivial⟩
  | .real _ => some ⟨trivial⟩
  | .index _ => some ⟨trivial⟩
  | .product l r => do
      let hl ← tracked? l
      let hr ← tracked? r
      some ⟨⟨hl.down, hr.down⟩⟩
  | .sum l r => do
      let hl ← tracked? l
      let hr ← tracked? r
      some ⟨⟨hl.down, hr.down⟩⟩
  | .tensor _ e => do
      let he ← tracked? e
      some ⟨he.down⟩
  | .arrow _ _ | .thunk _ _ | .data _ _ _ => none

/-! ### Structural unweakening helper for bulk `tabulate`-gather recognition -/

/-- Attempt to strip a top weakening binder from a phrase, returning the
unweakened phrase together with its syntactic equality proof. Fuel-indexed on
`Nat` so structural recursion reduces cleanly by kernel `rfl`. -/
def unweakenPhrase? : Nat → {bound : Ty} → {context : Ctx} →
    {judgment : Judgment} → (p : Phrase (bound :: context) judgment) →
    Option (Σ' u : Phrase context judgment, PLift (p = u.weaken bound))
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, .var (.tail v) => some ⟨.var v, ⟨rfl⟩⟩
  | _ + 1, _, _, _, .var .head => none
  | _ + 1, _, _, _, .unit => some ⟨.unit, ⟨rfl⟩⟩
  | _ + 1, _, _, _, .literal form val => some ⟨.literal form val, ⟨rfl⟩⟩
  | _ + 1, _, _, _, .nullary op => some ⟨.nullary op, ⟨rfl⟩⟩
  | fuel + 1, _, _, _, .pair a b => do
      let ⟨a', ⟨ha⟩⟩ ← unweakenPhrase? fuel a
      let ⟨b', ⟨hb⟩⟩ ← unweakenPhrase? fuel b
      some ⟨.pair a' b', ⟨by rw [ha, hb]; rfl⟩⟩
  | fuel + 1, _, _, _, .projectFirst p => do
      let ⟨p', ⟨hp⟩⟩ ← unweakenPhrase? fuel p
      some ⟨.projectFirst p', ⟨by rw [hp]; rfl⟩⟩
  | fuel + 1, _, _, _, .projectSecond p => do
      let ⟨p', ⟨hp⟩⟩ ← unweakenPhrase? fuel p
      some ⟨.projectSecond p', ⟨by rw [hp]; rfl⟩⟩
  | fuel + 1, _, _, _, .unary op x => do
      let ⟨x', ⟨hx⟩⟩ ← unweakenPhrase? fuel x
      some ⟨.unary op x', ⟨by rw [hx]; rfl⟩⟩
  | fuel + 1, _, _, _, .binary op a b => do
      let ⟨a', ⟨ha⟩⟩ ← unweakenPhrase? fuel a
      let ⟨b', ⟨hb⟩⟩ ← unweakenPhrase? fuel b
      some ⟨.binary op a' b', ⟨by rw [ha, hb]; rfl⟩⟩
  | fuel + 1, _, _, _, .tensorIndex t i => do
      let ⟨t', ⟨ht⟩⟩ ← unweakenPhrase? fuel t
      let ⟨i', ⟨hi⟩⟩ ← unweakenPhrase? fuel i
      some ⟨.tensorIndex t' i', ⟨by rw [ht, hi]; rfl⟩⟩
  | fuel + 1, _, _, _, .dotGeneral spec num valid a b => do
      let ⟨a', ⟨ha⟩⟩ ← unweakenPhrase? fuel a
      let ⟨b', ⟨hb⟩⟩ ← unweakenPhrase? fuel b
      some ⟨.dotGeneral spec num valid a' b', ⟨by rw [ha, hb]; rfl⟩⟩
  | fuel + 1, _, _, _, .scatterAdd num b i u => do
      let ⟨b', ⟨hb⟩⟩ ← unweakenPhrase? fuel b
      let ⟨i', ⟨hi⟩⟩ ← unweakenPhrase? fuel i
      let ⟨u', ⟨hu⟩⟩ ← unweakenPhrase? fuel u
      some ⟨.scatterAdd num b' i' u', ⟨by rw [hb, hi, hu]; rfl⟩⟩
  | fuel + 1, _, _, _, .reduce op num t => do
      let ⟨t', ⟨ht⟩⟩ ← unweakenPhrase? fuel t
      some ⟨.reduce op num t', ⟨by rw [ht]; rfl⟩⟩
  | _ + 1, _, _, _, _ => none

/-! ### Automatic recursive pure-value unzipper `unzipVal?` -/

/-- Fuel-indexed structural worker for `unzipVal?`. -/
noncomputable def unzipValAux : Nat → {context : Ctx} →
    (tracked : TrackedCtx context) → (ctxFree : SumFree (ctxTy context)) →
    (ctxFO : FirstOrderContext context) →
    {ty : Ty} → (value : Val context ty) → (hPure : Pure value) →
    Option ((tr : PLift (Tracked ty)) × ValueSplit tracked tr.down value hPure)
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .var v, hPure =>
      some ⟨⟨trackedVar tracked v⟩, ValueSplit.var tracked ctxFree v (firstOrderVar ctxFO v) hPure⟩
  | fuel + 1, _, tracked, ctxFree, _, _, .unit, _ =>
      some ⟨⟨trivial⟩, ValueSplit.unit tracked ctxFree⟩
  | fuel + 1, _, tracked, ctxFree, _, ty, .literal form val, _ => do
      let tr ← tracked? ty
      some ⟨tr, ValueSplit.literal tracked tr.down ctxFree form val⟩
  | fuel + 1, _, tracked, ctxFree, _, ty, .nullary op, _ => do
      let tr ← tracked? ty
      let fr ← sumFree? ty
      some ⟨tr, ValueSplit.nullary tracked tr.down ctxFree fr.down op⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .atomEq l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.atomEq tracked ctxFree sL sR⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .indexEq l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.indexEq tracked ctxFree sL sR⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .pair a b, hPure => do
      let ⟨trA, sA⟩ ← unzipValAux fuel tracked ctxFree ctxFO a (Pure.left hPure)
      let ⟨trB, sB⟩ ← unzipValAux fuel tracked ctxFree ctxFO b (Pure.right hPure)
      some ⟨⟨⟨trA.down, trB.down⟩⟩, ValueSplit.pair ctxFree sA sB⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .projectFirst (.pair inner .unit), hPure => do
      let innerPure : Pure inner := pure_of_recompute hPure
      let ⟨tr, sInner⟩ ← unzipValAux fuel tracked ctxFree ctxFO inner innerPure
      some ⟨tr, ValueSplit.recompute ctxFree sInner hPure⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .projectFirst p, hPure => do
      let pPure : Pure p := Pure.right (Pure.right hPure)
      let ⟨tr, sP⟩ ← unzipValAux fuel tracked ctxFree ctxFO p pPure
      some ⟨⟨tr.down.1⟩, ValueSplit.projectFirst (leftTracked := tr.down.1) (rightTracked := tr.down.2) ctxFree sP⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .projectSecond p, hPure => do
      let pPure : Pure p := Pure.right (Pure.right hPure)
      let ⟨tr, sP⟩ ← unzipValAux fuel tracked ctxFree ctxFO p pPure
      some ⟨⟨tr.down.2⟩, ValueSplit.projectSecond (leftTracked := tr.down.1) (rightTracked := tr.down.2) ctxFree sP⟩
  | fuel + 1, context, tracked, ctxFree, ctxFO, _, .app (.lam body) arg, hPure => do
      let argPure : Pure arg := Pure.right hPure
      let bodyPure : Pure body := Pure.right (Pure.right (Pure.left hPure))
      let ⟨trArg, sArg⟩ ← unzipValAux fuel tracked ctxFree ctxFO arg argPure
      let ⟨trBody, sBody⟩ ← unzipValAux fuel (context := _ :: context)
        (⟨trArg.down, tracked⟩ : TrackedCtx (_ :: context)) (.product sArg.free ctxFree)
        (FirstOrderContext.cons sArg.firstOrder ctxFO) body bodyPure
      some ⟨trBody, ValueSplit.letIn ctxFree sArg sBody hPure⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .ite c t f, hPure => do
      let cPure : Pure c := Pure.left hPure
      let tPure : Pure t := Pure.left (Pure.right hPure)
      let fPure : Pure f := Pure.right (Pure.right hPure)
      let ⟨_, sC⟩ ← unzipValAux fuel tracked ctxFree ctxFO c cPure
      let ⟨trT, sT⟩ ← unzipValAux fuel tracked ctxFree ctxFO t tPure
      let ⟨_, sF⟩ ← unzipValAux fuel tracked ctxFree ctxFO f fPure
      some ⟨trT, ValueSplit.ite ctxFree sC sT sF⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .tensorIndex tensor idx, hPure => do
      let ⟨trT, sT⟩ ← unzipValAux fuel tracked ctxFree ctxFO tensor (Pure.left hPure)
      let ⟨_, sI⟩ ← unzipValAux fuel tracked ctxFree ctxFO idx (Pure.right hPure)
      some ⟨trT, ValueSplit.tensorIndex ctxFree sT sI⟩
  | fuel + 1, context, tracked, ctxFree, ctxFO, .tensor updateShape (.real domain),
      .tabulate (.tensorIndex tensor idxExpr), hPure =>
      match unweakenPhrase? (fuel + 1) tensor, hRow : domain.numericRow with
      | some ⟨baseTensor, ⟨hEq⟩⟩, true => do
          have basePure : Pure baseTensor := by
            have hL : Pure tensor := Pure.left hPure
            rw [hEq] at hL
            exact (Phrase.admitted_rename baseTensor _).symm.trans hL
          have idxPure : Pure idxExpr := Pure.right hPure
          let ⟨_, sT⟩ ← unzipValAux fuel tracked ctxFree ctxFO baseTensor basePure
          let ⟨_, sI⟩ ← unzipValAux fuel (context := .index updateShape :: context)
            (⟨trivial, tracked⟩ : TrackedCtx (.index updateShape :: context))
            (.product (.index updateShape) ctxFree)
            (FirstOrderContext.cons (.index updateShape) ctxFO) idxExpr idxPure
          let split := ValueSplit.tabulateGather (idxExpr := idxExpr) (idxPure := idxPure)
            hRow ctxFree sT fun env dir u => by
              have h := sI.dual_root (u, env) ((), dir)
              simpa only [zipEnv, zip, ty_walk, zipAlgebra] using h
          some ⟨⟨trivial⟩, hEq ▸ split⟩
      | _, _ => do
          let ⟨trB, sB⟩ ← unzipValAux fuel (context := .index updateShape :: context)
            (⟨trivial, tracked⟩ : TrackedCtx (.index updateShape :: context))
            (.product (.index updateShape) ctxFree)
            (FirstOrderContext.cons (.index updateShape) ctxFO) (.tensorIndex tensor idxExpr) hPure
          some ⟨trB, ValueSplit.tabulate ctxFree sB⟩
  | fuel + 1, context, tracked, ctxFree, ctxFO, .tensor shape _, .tabulate body, hPure => do
      let ⟨trB, sB⟩ ← unzipValAux fuel (context := .index shape :: context)
        (⟨trivial, tracked⟩ : TrackedCtx (.index shape :: context))
        (.product (.index shape) ctxFree)
        (FirstOrderContext.cons (.index shape) ctxFO) body hPure
      some ⟨trB, ValueSplit.tabulate ctxFree sB⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .reduce .sum (.real _ row) tensor, hPure => do
      let ⟨_, sT⟩ ← unzipValAux fuel tracked ctxFree ctxFO tensor hPure
      some ⟨⟨trivial⟩, ValueSplit.reduceSum row ctxFree sT⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .dotGeneral spec (.real _ row) valid lhs rhs, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO lhs (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO rhs (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.dotGeneral spec row ⟨valid⟩ ctxFree sL sR⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .scatterAdd (.real _ row) baseT idxs upd, hPure => do
      let ⟨_, sB⟩ ← unzipValAux fuel tracked ctxFree ctxFO baseT (Pure.left hPure)
      let ⟨_, sI⟩ ← unzipValAux fuel tracked ctxFree ctxFO idxs (Pure.left (Pure.right hPure))
      let ⟨_, sU⟩ ← unzipValAux fuel tracked ctxFree ctxFO upd (Pure.right (Pure.right hPure))
      some ⟨⟨trivial⟩, ValueSplit.scatterAdd row ctxFree sB sI sU⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .tanh x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.tanh ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .exp x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.exp ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .log x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.log ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .log1p x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.log1p ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary (.sqrt row) x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.sqrt row ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .sin x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.sin ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .cos x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.cos ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .atan x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.atan ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .logNormalCdf x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.logNormalCdf ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .neg x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.neg ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary (.widen le) x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.widen le ctxFree sX⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .logistic x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.unaryZero .logistic ctxFree (.real .unitInterval) sX fun env dir => by
        have hX := congrArg Prod.fst (sX.dual_root env dir)
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
          phrase_eval, UnaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
        exact Subtype.ext (congrArg base.logistic (congrArg Subtype.val hX))⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .normalCdf x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.unaryZero .normalCdf ctxFree (.real .unitInterval) sX fun env dir => by
        have hX := congrArg Prod.fst (sX.dual_root env dir)
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
          phrase_eval, UnaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
        exact Subtype.ext (congrArg base.normalCdf (congrArg Subtype.val hX))⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .natToReal x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.unaryZero .natToReal ctxFree (.real .all) sX fun env dir => by
        have hX := sX.dual_root env dir
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
          phrase_eval, UnaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
        rw [hX]
        exact Prod.ext rfl (Subtype.ext Dedekind.ofRat_zero)⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .natFloor x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.unaryZero .natFloor ctxFree .nat sX fun env dir => by
        have hX := sX.dual_root env dir
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
          phrase_eval, UnaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
        rw [hX]⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .unary .lgamma x, hPure => do
      let ⟨_, sX⟩ ← unzipValAux fuel tracked ctxFree ctxFO x hPure
      some ⟨⟨trivial⟩, ValueSplit.unaryZero .lgamma ctxFree (.real .all) sX fun env dir => by
        have hX := congrArg Prod.fst (sX.dual_root env dir)
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.UnaryOp.dual,
          phrase_eval, UnaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hX ⊢
        exact Prod.ext (Subtype.ext (congrArg base.lgamma hX)) (Subtype.ext Dedekind.ofRat_zero)⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary (.add row) l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binAdd row ctxFree sL sR⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary .sub l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binSub ctxFree sL sR⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary (.mul row) l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binMul row ctxFree sL sR⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary (.div row) l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binDiv row ctxFree sL sR⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary (.lt d) l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binZero (.lt d) ctxFree .bool sL sR fun env dir => by
        have hL := sL.dual_root env dir
        have hR := sR.dual_root env dir
        cases d <;> (
          simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
            phrase_eval, BinaryOp.eval, zip, ty_walk, zipAlgebra, zipLane] at hL hR ⊢
          rw [hL, hR])⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary .natEq l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binZero .natEq ctxFree .bool sL sR fun env dir => by
        have hL := sL.dual_root env dir; have hR := sR.dual_root env dir
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
          phrase_eval, BinaryOp.eval, zip, ty_walk, zipAlgebra] at hL hR ⊢; rw [hL, hR]⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary .natAdd l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binZero .natAdd ctxFree .nat sL sR fun env dir => by
        have hL := sL.dual_root env dir; have hR := sR.dual_root env dir
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
          phrase_eval, BinaryOp.eval, zip, ty_walk, zipAlgebra] at hL hR ⊢; rw [hL, hR]⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary .natSub l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binZero .natSub ctxFree .nat sL sR fun env dir => by
        have hL := sL.dual_root env dir; have hR := sR.dual_root env dir
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
          phrase_eval, BinaryOp.eval, zip, ty_walk, zipAlgebra] at hL hR ⊢; rw [hL, hR]⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary .natMul l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binZero .natMul ctxFree .nat sL sR fun env dir => by
        have hL := sL.dual_root env dir; have hR := sR.dual_root env dir
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
          phrase_eval, BinaryOp.eval, zip, ty_walk, zipAlgebra] at hL hR ⊢; rw [hL, hR]⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary .natDiv l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binZero .natDiv ctxFree .nat sL sR fun env dir => by
        have hL := sL.dual_root env dir; have hR := sR.dual_root env dir
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
          phrase_eval, BinaryOp.eval, zip, ty_walk, zipAlgebra] at hL hR ⊢; rw [hL, hR]⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary .natMod l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binZero .natMod ctxFree .nat sL sR fun env dir => by
        have hL := sL.dual_root env dir; have hR := sR.dual_root env dir
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
          phrase_eval, BinaryOp.eval, zip, ty_walk, zipAlgebra] at hL hR ⊢; rw [hL, hR]⟩
  | fuel + 1, _, tracked, ctxFree, ctxFO, _, .binary .natLt l r, hPure => do
      let ⟨_, sL⟩ ← unzipValAux fuel tracked ctxFree ctxFO l (Pure.left hPure)
      let ⟨_, sR⟩ ← unzipValAux fuel tracked ctxFree ctxFO r (Pure.right hPure)
      some ⟨⟨trivial⟩, ValueSplit.binZero .natLt ctxFree .bool sL sR fun env dir => by
        have hL := sL.dual_root env dir; have hR := sR.dual_root env dir
        simp only [Dual.Core.dualValue, Dual.Core.dualPhrase, Dual.Core.BinaryOp.dual,
          phrase_eval, BinaryOp.eval, zip, ty_walk, zipAlgebra] at hL hR ⊢; rw [hL, hR]⟩
  | _ + 1, _, _, _, _, _, _, _ => none

/-- Automatic recursive pure-value unzipper recognizing `recompute`, shared
`letIn`, bulk `tabulateGather`, `dotGeneral`, `scatterAdd`, `reduce .sum`,
`tensorIndex`, `tabulate`, `ite`, pairs and projections, and smooth
`unary`/`binary` primitives. -/
@[trust_claim] noncomputable def unzipVal? {context : Ctx}
    (tracked : TrackedCtx context) (ctxFree : SumFree (ctxTy context))
    (ctxFO : FirstOrderContext context)
    {ty : Ty} (value : Val context ty) (hPure : Pure value) :
    Option ((tr : PLift (Tracked ty)) × ValueSplit tracked tr.down value hPure) :=
  unzipValAux (phraseNodes value + 1) tracked ctxFree ctxFO value hPure

end RePPL.Inference.ADEV.Reverse.Unzip
