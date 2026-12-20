module

public import RePPL.Inference.Weighted.Balance
public import RePPL.Inference.Derive.Candidate
public import RePPL.Inference.Derive.Cut
public meta import RePPL.Inference.Derive.Candidate
public meta import RePPL.Inference.Derive.Cut
meta import RePPL.Meta.Kernel
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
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

namespace RePPL.Inference.Weighted.Balance

open Lean Meta Elab Tactic
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Rewrite
open Probability Probability.QuasiBorel

private meta def minChainLength : Nat := 32
private meta def chunkSize : Nat := 16

private meta partial def parseConcreteCtx (ctxExpr : Expr) : MetaM (Option (Array Expr)) := do
  let mut cur ← whnfR ctxExpr
  let mut tys : Array Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    tys := tys.push (cur.getArg! 1)
    cur ← whnfR (cur.getArg! 2)
  if cur.isAppOfArity ``List.nil 1 then
    return some tys
  return none

private meta def mkCtxCons (ty tail : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Ty) ty tail

private meta partial def unshiftVar? (cutoff dropCount : Nat) (extraRev : List Expr)
    (baseCtx : Expr) (v : Expr) : Option Expr := Id.run do
  let mut cur := v.consumeMData
  let mut kept : Array Expr := #[]
  for i in [:cutoff] do
    cur := cur.consumeMData
    if cur.isAppOfArity ``Var.head 2 then
      let innerTy := extraRev[i]!
      let mut ctx := baseCtx
      for j in [i + 1 : cutoff] do
        ctx := mkCtxCons extraRev[cutoff - 1 - (j - (i + 1))]! ctx
      let mut out := mkApp2 (mkConst ``Var.head) ctx innerTy
      let mut outCtx := mkCtxCons innerTy ctx
      for idx in [:kept.size] do
        let b := kept[kept.size - 1 - idx]!
        out := mkApp4 (mkConst ``Var.tail) outCtx innerTy b out
        outCtx := mkCtxCons b outCtx
      return some out
    else if cur.isAppOfArity ``Var.tail 4 then
      kept := kept.push (cur.getArg! 2)
      cur := cur.getArg! 3
    else
      return none
  for _ in [:dropCount] do
    cur := cur.consumeMData
    if cur.isAppOfArity ``Var.tail 4 then
      cur := cur.getArg! 3
    else
      return none
  cur := cur.consumeMData
  let mut out := cur
  let varTy :=
    if cur.isAppOfArity ``Var.head 2 then cur.getArg! 1
    else if cur.isAppOfArity ``Var.tail 4 then cur.getArg! 1
    else mkConst ``Ty.unit
  let mut outCtx := baseCtx
  for idx in [:cutoff] do
    let b := extraRev[cutoff - 1 - idx]!
    out := mkApp4 (mkConst ``Var.tail) outCtx varTy b out
    outCtx := mkCtxCons b outCtx
  return some out

private meta partial def unshiftPhrase? (dropCount : Nat) (baseCtx : Expr)
    (cutoff : Nat) (extraRev : List Expr) (e : Expr) : MetaM (Option Expr) := do
  let e ← whnfR e
  let curCtx := extraRev.foldr mkCtxCons baseCtx
  let fn := e.getAppFn
  let args := e.getAppArgs
  let some name := fn.constName? | return none
  let recChild (extra : List Expr) (child : Expr) : MetaM (Option Expr) :=
    unshiftPhrase? dropCount baseCtx (cutoff + extra.length) (extra ++ extraRev) child
  match name with
  | ``Phrase.var =>
      unless args.size == 3 do return none
      let some v' := unshiftVar? cutoff dropCount extraRev baseCtx args[2]! | return none
      return some (mkApp3 fn curCtx args[1]! v')
  | ``Phrase.unit =>
      unless args.size == 1 do return none
      return some (mkApp fn curCtx)
  | ``Phrase.argsNil =>
      unless args.size == 1 do return none
      return some (mkApp fn curCtx)
  | ``Phrase.fail =>
      unless args.size == 2 do return none
      return some (mkApp2 fn curCtx args[1]!)
  | ``Phrase.nullary =>
      unless args.size == 3 do return none
      return some (mkApp3 fn curCtx args[1]! args[2]!)
  | ``Phrase.literal =>
      unless args.size == 4 do return none
      return some (mkApp4 fn curCtx args[1]! args[2]! args[3]!)
  | ``Phrase.atomEq | ``Phrase.ret | ``Phrase.promote | ``Phrase.normalizeTotal =>
      unless args.size == 3 do return none
      let some a' ← recChild [] args[2]! | return none
      return some (mkApp3 fn curCtx args[1]! a')
  | ``Phrase.score =>
      unless args.size == 2 do return none
      let some w' ← recChild [] args[1]! | return none
      return some (mkApp2 fn curCtx w')
  | ``Phrase.lift =>
      unless args.size == 3 do return none
      let some b' ← recChild [] args[2]! | return none
      return some (mkApp3 fn curCtx args[1]! b')
  | ``Phrase.prim =>
      unless args.size == 3 do return none
      let some a' ← recChild [] args[2]! | return none
      return some (mkApp3 fn curCtx args[1]! a')
  | ``Phrase.indexEq | ``Phrase.projectFirst | ``Phrase.projectSecond
  | ``Phrase.inl | ``Phrase.inr | ``Phrase.thunk | ``Phrase.force =>
      unless args.size == 4 do return none
      let some a' ← recChild [] args[3]! | return none
      return some (mkApp4 fn curCtx args[1]! args[2]! a')
  | ``Phrase.pair | ``Phrase.app | ``Phrase.ite | ``Phrase.argsCons
  | ``Phrase.tensorIndex =>
      unless args.size == 5 do return none
      let some a' ← recChild [] args[3]! | return none
      let some b' ← recChild [] args[4]! | return none
      return some (mkApp5 fn curCtx args[1]! args[2]! a' b')
  | ``Phrase.dotGeneral =>
      unless args.size == 10 do return none
      let some a' ← recChild [] args[8]! | return none
      let some b' ← recChild [] args[9]! | return none
      return some (mkAppN fn #[curCtx, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, a', b'])
  | ``Phrase.scatterAdd =>
      unless args.size == 8 do return none
      let some a' ← recChild [] args[5]! | return none
      let some b' ← recChild [] args[6]! | return none
      let some c' ← recChild [] args[7]! | return none
      return some (mkApp8 fn curCtx args[1]! args[2]! args[3]! args[4]! a' b' c')
  | ``Phrase.unary =>
      unless args.size == 5 do return none
      let some a' ← recChild [] args[4]! | return none
      return some (mkApp5 fn curCtx args[1]! args[2]! args[3]! a')
  | ``Phrase.reduce =>
      unless args.size == 6 do return none
      let some a' ← recChild [] args[5]! | return none
      return some (mkApp6 fn curCtx args[1]! args[2]! args[3]! args[4]! a')
  | ``Phrase.indexArith =>
      unless args.size == 6 do return none
      let some a' ← recChild [] args[4]! | return none
      let some b' ← recChild [] args[5]! | return none
      return some (mkApp6 fn curCtx args[1]! args[2]! args[3]! a' b')
  | ``Phrase.binary =>
      unless args.size == 7 do return none
      let some a' ← recChild [] args[5]! | return none
      let some b' ← recChild [] args[6]! | return none
      return some (mkApp7 fn curCtx args[1]! args[2]! args[3]! args[4]! a' b')
  | ``Phrase.lam =>
      unless args.size == 4 do return none
      let some b' ← recChild [args[1]!] args[3]! | return none
      return some (mkApp4 fn curCtx args[1]! args[2]! b')
  | ``Phrase.tabulate =>
      unless args.size == 4 do return none
      let idxTy := mkApp (mkConst ``Ty.index) args[1]!
      let some b' ← recChild [idxTy] args[3]! | return none
      return some (mkApp4 fn curCtx args[1]! args[2]! b')
  | ``Phrase.bind =>
      unless args.size == 7 do return none
      let some s' ← recChild [] args[5]! | return none
      let some b' ← recChild [args[1]!] args[6]! | return none
      return some (mkApp7 fn curCtx args[1]! args[2]! args[3]! args[4]! s' b')
  | ``Phrase.valueSumCases =>
      unless args.size == 7 do return none
      let some scr' ← recChild [] args[4]! | return none
      let some l' ← recChild [args[1]!] args[5]! | return none
      let some r' ← recChild [args[2]!] args[6]! | return none
      return some (mkApp7 fn curCtx args[1]! args[2]! args[3]! scr' l' r')
  | ``Phrase.sumCases =>
      unless args.size == 8 do return none
      let some scr' ← recChild [] args[5]! | return none
      let some l' ← recChild [args[1]!] args[6]! | return none
      let some r' ← recChild [args[2]!] args[7]! | return none
      return some (mkApp8 fn curCtx args[1]! args[2]! args[3]! args[4]! scr' l' r')
  | ``Phrase.superpose =>
      unless args.size == 5 do return none
      let some b' ← recChild [args[1]!] args[4]! | return none
      return some (mkApp5 fn curCtx args[1]! args[2]! args[3]! b')
  | ``Phrase.vmap =>
      unless args.size == 7 do return none
      let some vals' ← recChild [] args[5]! | return none
      let some b' ← recChild [args[2]!] args[6]! | return none
      return some (mkApp7 fn curCtx args[1]! args[2]! args[3]! args[4]! vals' b')
  | _ => return none

private meta def isPurePhrase (valExpr : Expr) : MetaM (Option Expr) := do
  let admitted ← mkAppM ``Phrase.admitted #[valExpr]
  let some reduced ← RePPL.Meta.Kernel.kernelWhnf? admitted | return none
  unless reduced.isConstOf ``Bool.true do return none
  let pureTy ← mkAppM ``RePPL.Ch.Syntax.Core.Pure #[valExpr]
  return some (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) pureTy)

private meta partial def proveSyntacticSafe? (ctxExpr univExpr phrase : Expr) :
    MetaM (Option Expr) := do
  if phrase.isAppOfArity ``Phrase.score 2 then
    let w := phrase.getArg! 1
    if w.isAppOfArity ``Phrase.var 3 then
      let safeW ← mkAppOptM ``Safe.var #[ctxExpr, univExpr, w.getArg! 1, w.getArg! 2]
      return some (← mkAppOptM ``Safe.score #[ctxExpr, univExpr, w, safeW])
    let some pureEq ← isPurePhrase w | return none
    let safeW ← mkAppM ``valSafeOfPure #[w, pureEq, univExpr]
    return some (← mkAppOptM ``Safe.score #[ctxExpr, univExpr, w, safeW])
  if phrase.isAppOfArity ``Phrase.lift 3 then
    let body := phrase.getArg! 2
    let some safeBody ← proveSyntacticSafe? ctxExpr univExpr body | return none
    return some (← mkAppM ``Safe.lift #[safeBody])
  if phrase.isAppOfArity ``Phrase.ret 3 then
    let v := phrase.getArg! 2
    let some pureEq ← isPurePhrase v | return none
    let safeV ← mkAppM ``valSafeOfPure #[v, pureEq, univExpr]
    return some (← mkAppM ``Safe.ret #[safeV])
  return none

private meta inductive TreeShape where
  | leaf (code grade ty safe targetCode targetSafe : Expr) (answer? : Option Expr)
  | node (code grade ty safe : Expr) (left right : TreeShape)
  deriving Inhabited

private meta def TreeShape.code : TreeShape → Expr
  | .leaf _ _ _ _ c _ _ => c
  | .node c .. => c

private meta def TreeShape.grade : TreeShape → Expr
  | .leaf _ g .. => g
  | .node _ g .. => g

private meta def TreeShape.ty : TreeShape → Expr
  | .leaf _ _ t .. => t
  | .node _ _ t _ .. => t

private meta def TreeShape.safe : TreeShape → Expr
  | .leaf _ _ _ _ _ s _ => s
  | .node _ _ _ s .. => s

private meta def realCarrierExpr : Expr :=
  mkConst ``Probability.Measure.Real.Carrier

private meta def randomSourceExpr : Expr :=
  mkConst ``Space.Types.randomSource

private meta def mkEnvExpr (ctx : Expr) : Expr :=
  mkApp (mkConst ``Space.Types.environment) ctx

private meta def mkEnvCarrierExpr (env : Expr) : Expr :=
  mkApp3 (mkConst ``QuasiBorel.Space.Carrier [Level.zero, Level.zero])
    realCarrierExpr randomSourceExpr env

private meta def mkEnvUnivExpr (carrier : Expr) : Expr :=
  mkApp (mkConst ``Measure.Set.univ [Level.zero]) carrier

private meta def mkHomIdentityExpr (env : Expr) : Expr :=
  mkApp3 (mkConst ``Hom.identity [Level.zero, Level.zero])
    realCarrierExpr randomSourceExpr env

private meta def mkHomCompExpr (s1 s2 s3 f g : Expr) : Expr :=
  mkApp7 (mkConst ``Hom.comp [Level.zero, Level.zero, Level.zero, Level.zero])
    realCarrierExpr randomSourceExpr s1 s2 s3 f g

private meta def mkEnvHomApplyExpr (dom cod f e : Expr) : Expr :=
  mkApp6 (mkConst ``Hom.apply [Level.zero, Level.zero, Level.zero])
    realCarrierExpr randomSourceExpr dom cod f e

private meta def mkCodeJudgExpr (g ty : Expr) : Expr :=
  mkApp2 (mkConst ``Judgment.code) g ty

private meta def mkPhraseExpr (ctx judg : Expr) : Expr :=
  mkApp2 (mkConst ``Phrase) ctx judg

private meta def mkEqRefl0 (ty x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) ty x

private meta def mkDrop1Hom (ctx bound : Expr) : Expr :=
  mkApp2 (mkConst ``drop1) ctx bound

private meta def mkDrop16Hom (ctx : Expr) (bs : Array Expr) : Expr :=
  mkAppN (mkConst ``drop16) (#[ctx] ++ bs)

private meta def mkEnvUniv (ctxExpr : Expr) : Expr :=
  mkEnvUnivExpr (mkEnvCarrierExpr (mkEnvExpr ctxExpr))

private meta def mkRenameStep (baseTys : Array Expr) (targetCtx : Expr)
    (targetVars : Array Expr) : Expr := Id.run do
  let m := baseTys.size
  let mut r := mkApp (mkConst ``emptyRenaming) targetCtx
  let mut tailCtx := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Ty)
  for idx in [:m] do
    let j := m - 1 - idx
    let ty := baseTys[j]!
    r := mkApp5 (mkConst ``consRenaming) ty tailCtx targetCtx targetVars[j]! r
    tailCtx := mkCtxCons ty tailCtx
  return r

private meta def mkAgreeProof (baseTys : Array Expr) (targetCtx : Expr)
    (targetVars : Array Expr) (dropHom : Expr) (varEqs : Array Expr) : Expr := Id.run do
  let m := baseTys.size
  let mut dropTails : Array Expr := #[]
  let mut dCur := dropHom
  let mut remList := baseTys.toList
  let targetEnv := mkEnvExpr targetCtx
  let nilCtx := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Ty)
  while !remList.isEmpty do
    let headTy := remList.head!
    let restList := remList.tail!
    let tailCtxExpr := restList.foldr mkCtxCons nilCtx
    let headCtxExpr := mkCtxCons headTy tailCtxExpr
    dropTails := dropTails.push dCur
    dCur := mkHomCompExpr targetEnv (mkEnvExpr headCtxExpr) (mkEnvExpr tailCtxExpr)
      (mkDrop1Hom tailCtxExpr headTy) dCur
    remList := restList
  let mut agree := mkApp2 (mkConst ``agree_empty) targetCtx dCur
  let mut curRenaming := mkApp (mkConst ``emptyRenaming) targetCtx
  let mut curTailCtx := nilCtx
  for idx in [:m] do
    let j := m - 1 - idx
    let headTy := baseTys[j]!
    agree := mkApp8 (mkConst ``agree_cons) headTy curTailCtx targetCtx targetVars[j]! curRenaming
      dropTails[j]! varEqs[j]! agree
    curRenaming := mkApp5 (mkConst ``consRenaming) headTy curTailCtx targetCtx targetVars[j]! curRenaming
    curTailCtx := mkCtxCons headTy curTailCtx
  return agree

private meta def joinGradeExpr (g1 g2 : Expr) : Expr :=
  if g1.isConstOf ``Grade.prob && g2.isConstOf ``Grade.prob then
    mkConst ``Grade.prob
  else
    mkConst ``Grade.sfin

private meta def mkBindNode (baseCtx lCode lGrade lTy lSafe rCode rGrade rTy rSafe : Expr) :
    Expr × Expr × Expr × Expr :=
  let jGrade := joinGradeExpr lGrade rGrade
  let rJudg := mkCodeJudgExpr rGrade rTy
  let rWeak := mkApp4 (mkConst ``Phrase.weaken) baseCtx rJudg lTy rCode
  let code := mkApp7 (mkConst ``Phrase.bind) baseCtx lTy rTy lGrade rGrade lCode rWeak
  let rWeakSafe := mkApp6 (mkConst ``Safe.rename) baseCtx (mkCtxCons lTy baseCtx) rJudg rCode
    (mkApp2 (mkConst ``Renaming.weaken) baseCtx lTy) rSafe
  let safe := mkApp9 (mkConst ``Safe.bind) baseCtx lGrade rGrade lTy rTy lCode rWeak lSafe rWeakSafe
  (code, jGrade, rTy, safe)

private meta partial def pairMergePass (baseCtx resTy envCarrier : Expr)
    (items : Array TreeShape)
    (kCode kGrade kSafe : Expr) :
    MetaM (Array TreeShape × Expr × Expr × Expr × Expr) := do
  let buildChain (arr : Array TreeShape) (pos : Nat) : Expr × Expr × Expr := Id.run do
    let mut c := kCode
    let mut g := kGrade
    let mut s := kSafe
    for idx in [:arr.size - pos] do
      let item := arr[arr.size - 1 - idx]!
      let (c', g', _, s') := mkBindNode baseCtx item.code item.grade item.ty item.safe c g resTy s
      c := c'; g := g'; s := s'
    return (c, g, s)
  let rec go (pos : Nat) :
      MetaM (Array TreeShape × Expr × Expr × Expr × Expr) := do
    if pos + 1 < items.size then
      let a := items[pos]!
      let b := items[pos + 1]!
      let (restItems, sufNew, sufNewGrade, sufNewSafe, sufEq) ← go (pos + 2)
      let (sufOld, sufOldGrade, sufOldSafe) := buildChain items (pos + 2)
      let (oldMid, _, _, oldMidSafe) :=
        mkBindNode baseCtx b.code b.grade b.ty b.safe sufOld sufOldGrade resTy sufOldSafe
      let step1 ← withLocalDeclD `e envCarrier fun e => do
        mkLambdaFVars #[e] (← mkAppM ``bind_right_meaning_congr #[b.safe, sufOldSafe, sufNewSafe, sufEq, e])
      let (_, _, _, midNewSafe) :=
        mkBindNode baseCtx b.code b.grade b.ty b.safe sufNew sufNewGrade resTy sufNewSafe
      let step2 ← withLocalDeclD `e envCarrier fun e => do
        mkLambdaFVars #[e] (← mkAppM ``bind_right_meaning_congr #[a.safe, oldMidSafe, midNewSafe, step1, e])
      let step3 ← withLocalDeclD `e envCarrier fun e => do
        mkLambdaFVars #[e] (← mkAppM ``bind_unused_assoc_meaning #[a.code, b.code, sufNew, a.safe, b.safe, sufNewSafe, e])
      let (abCode, abGrade, _, abSafe) :=
        mkBindNode baseCtx a.code a.grade a.ty a.safe b.code b.grade b.ty b.safe
      let (newTop, newTopGrade, _, newTopSafe) :=
        mkBindNode baseCtx abCode abGrade b.ty abSafe sufNew sufNewGrade resTy sufNewSafe
      let combinedEq ← withLocalDeclD `e envCarrier fun e => do
        mkLambdaFVars #[e] (← mkAppM ``Eq.trans #[mkApp step2 e, mkApp step3 e])
      let mergedNode := TreeShape.node abCode abGrade b.ty abSafe a b
      let _ := oldMid
      return (#[mergedNode] ++ restItems, newTop, newTopGrade, newTopSafe, combinedEq)
    else
      let rem := items.extract pos items.size
      let (curCode, curGrade, curSafe) := buildChain items pos
      let eq ← withLocalDeclD `e envCarrier fun e => do
        let spaceRes ← mkAppM ``Space.Types.space #[resTy]
        let meaningHom ← mkAppM ``Safe.Meaning.meaning #[curCode, curSafe]
        let meaningE ← mkAppM ``Hom.apply #[meaningHom, e]
        let embedHom ← mkAppM ``Laws.embed #[curGrade, spaceRes]
        let embedded ← mkAppM ``Hom.apply #[embedHom, meaningE]
        mkLambdaFVars #[e] (← mkEqRefl embedded)
      return (rem, curCode, curGrade, curSafe, eq)
  go 0

private meta def balanceSlice (baseCtx resTy envCarrier : Expr)
    (leaves : Array TreeShape)
    (kCode kGrade kSafe : Expr) :
    MetaM (TreeShape × Expr × Expr × Expr × Expr) := do
  let mut curItems := leaves
  let mut curCode := kCode
  let mut curGrade := kGrade
  let mut curSafe := kSafe
  for idx in [:leaves.size] do
    let item := leaves[leaves.size - 1 - idx]!
    let (c, g, _, s) := mkBindNode baseCtx item.code item.grade item.ty item.safe curCode curGrade resTy curSafe
    curCode := c; curGrade := g; curSafe := s
  let spaceRes ← mkAppM ``Space.Types.space #[resTy]
  let mut curEq ← withLocalDeclD `e envCarrier fun e => do
    let meaningHom ← mkAppM ``Safe.Meaning.meaning #[curCode, curSafe]
    let m ← mkAppM ``Hom.apply #[meaningHom, e]
    let embedHom ← mkAppM ``Laws.embed #[curGrade, spaceRes]
    let embedded ← mkAppM ``Hom.apply #[embedHom, m]
    mkLambdaFVars #[e] (← mkEqRefl embedded)
  while curItems.size > 1 do
    let (nextItems, nextCode, nextGrade, nextSafe, passEq) ←
      pairMergePass baseCtx resTy envCarrier curItems kCode kGrade kSafe
    curEq ← withLocalDeclD `e envCarrier fun e => do
      mkLambdaFVars #[e] (← mkAppM ``Eq.trans #[mkApp curEq e, mkApp passEq e])
    curItems := nextItems
    curCode := nextCode
    curGrade := nextGrade
    curSafe := nextSafe
  return (curItems[0]!, curCode, curGrade, curSafe, curEq)

private meta structure CollectedChain where
  steps : Array (Expr × Expr × Expr × Expr × Expr)
  rawSuffixes : Array Expr
  tail : Expr
  tailGrade : Expr
  resultTy : Expr

private meta partial def collectBindChain (source : Expr) (baseCtx : Expr)
    (maxLook : Nat := 10000) : MetaM (Option (Expr × CollectedChain)) := do
  let mut cur ← whnfR source
  if !cur.isAppOfArity ``Phrase.bind 7 then
    if let some unfolded ← unfoldDefinition? source then
      cur := unfolded
    else
      let some w ← RePPL.Meta.Kernel.kernelWhnf? source | return none
      cur := w
  let unfoldedHead := cur
  let mut steps : Array (Expr × Expr × Expr × Expr × Expr) := #[]
  let mut rawSuffixes : Array Expr := #[]
  let mut count := 0
  while count < maxLook do
    let norm ← whnfR cur
    unless norm.isAppOfArity ``Phrase.bind 7 do break
    let args := norm.getAppArgs
    let binderTy := args[1]!
    let stepGrade := args[3]!
    let bodyGrade := args[4]!
    let stepCode := args[5]!
    let bodyCode := args[6]!
    if let some s' ← unshiftPhrase? count baseCtx 0 [] stepCode then
      rawSuffixes := rawSuffixes.push cur
      steps := steps.push (stepCode, stepGrade, binderTy, s', bodyGrade)
      cur := bodyCode
      count := count + 1
    else
      break
  if steps.size < minChainLength then
    return none
  rawSuffixes := rawSuffixes.push cur
  let tailTy ← whnfR (← inferType cur)
  unless tailTy.isAppOfArity ``Phrase 2 do return none
  let tailJudg ← whnfR (tailTy.getArg! 1)
  unless tailJudg.isAppOfArity ``Judgment.code 2 do return none
  let tailGrade := tailJudg.getArg! 0
  let resTy := tailJudg.getArg! 1
  return some (unfoldedHead, { steps, rawSuffixes, tail := cur, tailGrade, resultTy := resTy })

private meta def extractGoalInfo (goalType : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let site ← whnfR goalType
  let site ← if site.isAppOfArity ``Refinement 1 then whnfR site.appArg! else pure site
  unless site.isAppOfArity ``Core.Answer 4 do return none
  let subject ← whnfR (site.getArg! 1)
  unless subject.isAppOfArity ``Core.Law.churchLawSubject 3 do return none
  let baseCtx := subject.getArg! 0
  let outerGrade := subject.getArg! 1
  let resultTy := subject.getArg! 2
  let request ← whnfR (site.getArg! 2)
  unless request.isAppOfArity ``Exact.Law.weightedSamplerAt 4 do return none
  let xSpace := request.getArg! 1
  let encodeHom := request.getArg! 2
  let source := site.getArg! 3
  return some (baseCtx, outerGrade, resultTy, xSpace, encodeHom, request, source, site)

private meta partial def assembleAnswerTree (leafAnswers : Std.HashMap Expr Expr)
    (tree : TreeShape) : MetaM Expr := do
  match tree with
  | .leaf code grade _ _ targetCode _ answer? =>
      let rawAns ← match answer? with
        | some direct => pure direct
        | none =>
            match leafAnswers.get? code with
            | some a => pure a
            | none => throwError "balanceWeighted: missing leaf answer"
      if grade.isConstOf ``Grade.prob && targetCode.isAppOfArity ``Phrase.lift 3 then
        mkAppM ``Core.Answer.lift #[rawAns]
      else
        pure rawAns
  | .node _ _ _ _ left right =>
      let leftAns ← assembleAnswerTree leafAnswers left
      let rightAns ← assembleAnswerTree leafAnswers right
      mkAppM ``balanceWeighted #[leftAns, rightAns]

/-- Reassociate a deep unused-binder `Code.bind` chain into a chunked balanced tree. -/
meta def balanceWeightedApply (goal : MVarId)
    (selected : Option Core.Decompose.Select.GoalView := none) :
    TacticM (Option Derive.Cut.TemplateApplication) := do
  let goal ← Derive.Cut.viewedGoal goal (mkConst ``balanceRefinesAnswer) selected
  goal.withContext do
    let goalType ← instantiateMVars (← goal.getType)
    let some (baseCtx, outerGrade, resultTy, _, encodeHom, _, source, _) ← extractGoalInfo goalType
      | return none
    let some baseTys ← parseConcreteCtx baseCtx | return none
    let some (unfoldedSource, chain) ← collectBindChain source baseCtx | return none
    let n := chain.steps.size
    let some tail' ← unshiftPhrase? n baseCtx 0 [] chain.tail | return none
    let baseUniv := mkEnvUniv baseCtx
    let envBase := mkEnvExpr baseCtx
    let baseCarrier := mkEnvCarrierExpr envBase
    let nilCtx := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Ty)
    let m := baseTys.size
    let mut baseVars : Array Expr := #[]
    for j in [:m] do
      let mut remCtx := nilCtx
      for idx in [:m - 1 - j] do
        remCtx := mkCtxCons baseTys[m - 1 - idx]! remCtx
      let mut bv := mkApp2 (mkConst ``Var.head) remCtx baseTys[j]!
      let mut curC := mkCtxCons baseTys[j]! remCtx
      for idx in [:j] do
        let b := baseTys[j - 1 - idx]!
        bv := mkApp4 (mkConst ``Var.tail) curC baseTys[j]! b bv
        curC := mkCtxCons b curC
      baseVars := baseVars.push bv
    let idDrop := mkHomIdentityExpr envBase
    let mut curDrop := idDrop
    let mut curChunkDrop := idDrop
    let mut curVars := baseVars
    let mut curVarEqs : Array Expr := #[]
    for j in [:m] do
      let eqProof :=
        .lam `e baseCarrier (mkApp4 (mkConst ``lookup_base) baseCtx baseTys[j]! baseVars[j]! (.bvar 0)) .default
      curVarEqs := curVarEqs.push eqProof
    let mut curCtx := baseCtx
    let mut ctxs : Array Expr := #[baseCtx]
    let mut envs : Array Expr := #[envBase]
    let mut carriers : Array Expr := #[baseCarrier]
    let mut binders : Array Expr := #[]
    for idx in [:n] do
      let (_, _, bTy, _, _) := chain.steps[idx]!
      binders := binders.push bTy
      curCtx := mkCtxCons bTy curCtx
      let curEnv := mkEnvExpr curCtx
      ctxs := ctxs.push curCtx
      envs := envs.push curEnv
      carriers := carriers.push (mkEnvCarrierExpr curEnv)
    let mut drops : Array Expr := #[idDrop]
    let mut chunkDrops : Array Expr := #[idDrop]
    let mut varsAt : Array (Array Expr) := #[baseVars]
    let mut varEqsAt : Array (Array Expr) := #[curVarEqs]
    let mut chunkVarEqs : Array Expr := curVarEqs
    for k in [1 : n + 1] do
      let mut newVars : Array Expr := #[]
      for j in [:m] do
        newVars := newVars.push (mkApp4 (mkConst ``Var.tail) ctxs[k - 1]! baseTys[j]! binders[k - 1]! curVars[j]!)
      let prevDrop := curDrop
      let isChunkEnd := (k % chunkSize == 0)
      let newDrop ← if isChunkEnd then
          let cStart := k - chunkSize
          let d16 := mkDrop16Hom ctxs[cStart]! (binders.extract cStart k)
          let dChunk := mkHomCompExpr envs[k]! envs[cStart]! envBase curChunkDrop d16
          curChunkDrop := dChunk
          chunkDrops := chunkDrops.push dChunk
          pure dChunk
        else
          pure (mkHomCompExpr envs[k]! envs[k - 1]! envBase prevDrop (mkDrop1Hom ctxs[k - 1]! binders[k - 1]!))
      let mut newEqs : Array Expr := #[]
      for j in [:m] do
        let auxProof ← if isChunkEnd then
            let cStart := k - chunkSize
            let prevChunkDrop := chunkDrops[cStart / chunkSize]!
            let eqProof := mkAppN (mkConst ``lookup_tail_comp16)
              (#[ctxs[cStart]!, baseCtx] ++ binders.extract cStart k ++
                #[baseTys[j]!, varsAt[cStart]![j]!, baseVars[j]!, prevChunkDrop, chunkVarEqs[j]!])
            let auxName ← mkAuxLemma [] (← inferType eqProof) eqProof (cache := false)
            pure (mkConst auxName)
          else
            pure (mkApp8 (mkConst ``lookup_tail_comp1)
              ctxs[k - 1]! baseCtx binders[k - 1]! baseTys[j]! curVars[j]! baseVars[j]! prevDrop curVarEqs[j]!)
        newEqs := newEqs.push auxProof
      if isChunkEnd then
        chunkVarEqs := newEqs
      curVars := newVars
      curDrop := newDrop
      curVarEqs := newEqs
      drops := drops.push curDrop
      varsAt := varsAt.push curVars
      varEqsAt := varEqsAt.push curVarEqs
    let mut pureSafeCache : Std.HashMap Expr Expr := {}
    let mut neededSafeKeys : Array (Expr × Expr × Expr) := #[]
    for k in [:n] do
      let (_, stepGrade, binderTy, s', _) := chain.steps[k]!
      if !pureSafeCache.contains s' then
        if let some pf ← proveSyntacticSafe? baseCtx baseUniv s' then
          pureSafeCache := pureSafeCache.insert s' pf
        else if !neededSafeKeys.any (·.1 == s') then
          neededSafeKeys := neededSafeKeys.push (s', stepGrade, binderTy)
    let tailSyntactic? ← proveSyntacticSafe? baseCtx baseUniv tail'
    let rec withSafeFVars (idx : Nat) (acc : Array (Expr × Expr))
        (body : Option Expr → Std.HashMap Expr Expr → MetaM (Name × Name × TreeShape)) :
        MetaM (Name × Name × TreeShape) := do
      if hLt : idx < neededSafeKeys.size then
        let (s', _, _) := neededSafeKeys[idx]
        let safeTy ← mkAppM ``Safe #[s', baseUniv]
        withLocalDeclD (.mkSimple s!"leafSafe{idx}") safeTy fun fv =>
          withSafeFVars (idx + 1) (acc.push (s', fv)) body
      else
        let mut map := pureSafeCache
        for (k, fv) in acc do
          map := map.insert k fv
        match tailSyntactic? with
        | some pf => body (some pf) map
        | none =>
            let tailSafeTy ← mkAppM ``Safe #[tail', baseUniv]
            withLocalDeclD `tailSafe tailSafeTy fun tailFV =>
              body (some tailFV) map
    termination_by neededSafeKeys.size - idx
    let (auxRefinesConst, auxSafeConst, fullTreeShape) ←
      withSafeFVars 0 #[] fun tailSafeOpt safeMap => do
        let tail'Safe := tailSafeOpt.get!
        let rN := mkRenameStep baseTys ctxs[n]! varsAt[n]!
        let agreeN := mkAgreeProof baseTys ctxs[n]! varsAt[n]! drops[n]! varEqsAt[n]!
        let tailJudg := mkCodeJudgExpr chain.tailGrade resultTy
        let tailSameN := mkEqRefl0 (mkPhraseExpr ctxs[n]! tailJudg) chain.tail
        let rawTailSafe := mkAppN (mkConst ``step_safe_of_rename)
          #[baseCtx, ctxs[n]!, chain.tailGrade, resultTy, tail', chain.tail, rN, tailSameN, tail'Safe]
        let rawTailEq := Expr.lam `e carriers[n]!
          (mkAppN (mkConst ``step_meaning_of_rename)
            #[baseCtx, ctxs[n]!, chain.tailGrade, resultTy, tail', chain.tail, rN, tailSameN,
              tail'Safe, rawTailSafe, drops[n]!, agreeN, .bvar 0])
          .default
        let auxTailSafeName ← mkAuxLemma [] (← inferType rawTailSafe) rawTailSafe (cache := false)
        let mut curRawSafe := mkConst auxTailSafeName
        let auxTailEqName ← mkAuxLemma [] (← inferType rawTailEq) rawTailEq (cache := false)
        let mut curRawEq := mkConst auxTailEqName
        let mut curRawCode := chain.tail
        let mut curRawGrade := chain.tailGrade
        let mut curSufCode := tail'
        let mut curSufGrade := chain.tailGrade
        let mut curSufSafe := tail'Safe
        let numChunks := (n + chunkSize - 1) / chunkSize
        let mut chunkTrees : Array TreeShape :=
          Array.replicate numChunks (TreeShape.leaf tail' chain.tailGrade resultTy tail'Safe tail' tail'Safe none)
        for cIdx in [:numChunks] do
          let c := numChunks - 1 - cIdx
          let cStart := c * chunkSize
          let cEnd := min n ((c + 1) * chunkSize)
          let prevSufCode := curSufCode
          let prevSufGrade := curSufGrade
          let prevSufSafe := curSufSafe
          let mut leafShapes : Array TreeShape := #[]
          for k in [cStart : cEnd] do
            let (_, stepGrade, binderTy, s', _) := chain.steps[k]!
            let s'Safe := safeMap.get! s'
            let scoreAns? ← if s'.isAppOfArity ``Phrase.score 2 then
                let w := s'.getArg! 1
                if let some purePf ← isPurePhrase w then
                  pure (some (← mkAppM ``balanceScoreAnswer #[encodeHom, w, purePf]))
                else pure none
              else pure none
            leafShapes := leafShapes.push (.leaf s' stepGrade binderTy s'Safe s' s'Safe scoreAns?)
          let mut stepSafes : Array Expr := #[]
          let mut stepEqs : Array Expr := #[]
          for k in [cStart : cEnd] do
            let (rawStep, stepGrade, binderTy, s', _) := chain.steps[k]!
            let s'Safe := safeMap.get! s'
            let rk := mkRenameStep baseTys ctxs[k]! varsAt[k]!
            let agreeK := mkAgreeProof baseTys ctxs[k]! varsAt[k]! drops[k]! varEqsAt[k]!
            let sameK := mkEqRefl0 (mkPhraseExpr ctxs[k]! (mkCodeJudgExpr stepGrade binderTy)) rawStep
            let sSafe := mkAppN (mkConst ``step_safe_of_rename)
              #[baseCtx, ctxs[k]!, stepGrade, binderTy, s', rawStep, rk, sameK, s'Safe]
            let sEq := Expr.lam `e carriers[k]!
              (mkAppN (mkConst ``step_meaning_of_rename)
                #[baseCtx, ctxs[k]!, stepGrade, binderTy, s', rawStep, rk, sameK, s'Safe, sSafe, drops[k]!, agreeK, .bvar 0])
              .default
            stepSafes := stepSafes.push sSafe
            stepEqs := stepEqs.push sEq
          let countChunk := cEnd - cStart
          for idx in [:countChunk] do
            let off := countChunk - 1 - idx
            let k := cStart + off
            let (rawStep, stepGrade, binderTy, _, bodyGrade) := chain.steps[k]!
            let leaf := leafShapes[off]!
            let nextRawCode := chain.rawSuffixes[k]!
            let nextRawGrade := mkApp2 (mkConst ``Grade.join) stepGrade bodyGrade
            let nextRawSafe := mkApp9 (mkConst ``bind_step_safe)
              ctxs[k]! stepGrade bodyGrade binderTy resultTy rawStep curRawCode stepSafes[off]! curRawSafe
            let (nextSufCode, nextSufGrade, _, nextSufSafe) :=
              mkBindNode baseCtx leaf.code leaf.grade leaf.ty leaf.safe curSufCode curSufGrade resultTy curSufSafe
            let hDrop :=
              if (k + 1) % chunkSize == 0 then
                mkAppN (mkConst ``hDrop_comp16)
                  (#[ctxs[cStart]!, baseCtx] ++ binders.extract cStart cEnd ++ #[chunkDrops[c]!])
              else
                mkApp4 (mkConst ``hDrop_comp1) ctxs[k]! baseCtx binderTy drops[k]!
            let nextRawEq := Expr.lam `e carriers[k]!
              (mkAppN (mkConst ``bind_step_meaning)
                #[ctxs[k]!, baseCtx, stepGrade, leaf.grade, bodyGrade, curSufGrade, binderTy, resultTy,
                  rawStep, curRawCode, leaf.code, curSufCode,
                  stepSafes[off]!, curRawSafe, leaf.safe, curSufSafe, drops[k]!, drops[k + 1]!,
                  hDrop, stepEqs[off]!, curRawEq, .bvar 0])
              .default
            curRawCode := nextRawCode
            curRawGrade := nextRawGrade
            curRawSafe := nextRawSafe
            curRawEq := nextRawEq
            curSufCode := nextSufCode
            curSufGrade := nextSufGrade
            curSufSafe := nextSufSafe
          let (chunkShape, balCode, balGrade, balSafe, balEq) ←
            balanceSlice baseCtx resultTy baseCarrier leafShapes prevSufCode prevSufGrade prevSufSafe
          chunkTrees := chunkTrees.set! c chunkShape
          let combinedChunkEq ← withLocalDeclD `e carriers[cStart]! fun e => do
            let dropE := mkEnvHomApplyExpr envs[cStart]! envBase drops[cStart]! e
            mkLambdaFVars #[e] (← mkAppM ``Eq.trans #[mkApp curRawEq e, mkApp balEq dropE])
          let auxSafeName ← mkAuxLemma [] (← inferType curRawSafe) curRawSafe (cache := false)
          curRawSafe := mkConst auxSafeName
          let auxEqName ← mkAuxLemma [] (← inferType combinedChunkEq) combinedChunkEq (cache := false)
          curRawEq := mkConst auxEqName
          curSufCode := balCode
          curSufGrade := balGrade
          curSufSafe := balSafe
        let (fullTreeShape, finalRewritten, _, finalRewrittenSafe, topEq) ←
          balanceSlice baseCtx resultTy baseCarrier chunkTrees tail' chain.tailGrade tail'Safe
        let topCombinedEq ← withLocalDeclD `e baseCarrier fun e => do
          mkLambdaFVars #[e] (← mkAppM ``Eq.trans #[mkApp curRawEq e, mkApp topEq e])
        let finalRefines ← mkAppM ``lawRefines_of_embed_eq #[curRawSafe, finalRewrittenSafe, topCombinedEq]
        let refinesTy ← mkAppM ``Rewrite.LawRefines #[source, finalRewritten]
        let sourceSafeTy ← mkAppM ``Safe #[source, baseUniv]
        let refinesChecked ←
          if source == unfoldedSource then pure finalRefines
          else mkExpectedTypeHint finalRefines refinesTy
        let safeChecked ←
          if source == unfoldedSource then pure curRawSafe
          else mkExpectedTypeHint curRawSafe sourceSafeTy
        let auxRefName ← mkAuxLemma [] refinesTy refinesChecked (cache := false)
        let auxSafeName ← mkAuxLemma [] sourceSafeTy safeChecked (cache := false)
        return (auxRefName, auxSafeName, fullTreeShape)
    let mut leafAnswers : Std.HashMap Expr Expr := {}
    let mut openedGoals : Array MVarId := #[]
    let mut safeArgs : Array Expr := #[]
    for (s', stepGrade, binderTy) in neededSafeKeys do
      let reqType ← mkAppM ``Exact.Law.weightedSamplerAt #[encodeHom, binderTy]
      let subj ← mkAppM ``Core.Law.churchLawSubject #[baseCtx, stepGrade, binderTy]
      let goalTy ← mkAppM ``Core.Answer #[subj, reqType, s']
      let leafMVar ← mkFreshExprSyntheticOpaqueMVar goalTy ((← goal.getTag) ++ `leaf)
      openedGoals := openedGoals.push leafMVar.mvarId!
      leafAnswers := leafAnswers.insert s' leafMVar
      safeArgs := safeArgs.push (← mkAppM ``answerSafe #[leafMVar])
    let tailReqType ← mkAppM ``Exact.Law.weightedSamplerAt #[encodeHom, resultTy]
    let tailSubj ← mkAppM ``Core.Law.churchLawSubject #[baseCtx, chain.tailGrade, resultTy]
    let tailGoalTy ← mkAppM ``Core.Answer #[tailSubj, tailReqType, tail']
    let tailMVar ← mkFreshExprSyntheticOpaqueMVar tailGoalTy ((← goal.getTag) ++ `tail)
    openedGoals := openedGoals.push tailMVar.mvarId!
    if tailSyntactic?.isNone then
      safeArgs := safeArgs.push (← mkAppM ``answerSafe #[tailMVar])
    let treeAnswer ← assembleAnswerTree leafAnswers fullTreeShape
    let rewrittenAnswer ← mkAppM ``balanceWeighted #[treeAnswer, tailMVar]
    let refinesApp := mkAppN (mkConst auxRefinesConst) safeArgs
    let safeApp := mkAppN (mkConst auxSafeConst) safeArgs
    let finalAnswer ← mkAppM ``balanceRefinesAnswer #[refinesApp, safeApp, rewrittenAnswer]
    goal.assignChecked finalAnswer
    return some {
      template := ``balanceWeighted
      declaration := some ``balanceWeighted
      filled := #[]
      determined := #[]
      opened := openedGoals
      parameters := #[] }

/-- Candidate provider proposing balanced reassociation for unused-binder chains of length ≥ 32. -/
@[candidate_provider] meta def balanceCandidates : Derive.Candidate.Provider := fun site => do
  let some (baseCtx, _, _, _, _, _, source, _) ← extractGoalInfo site | return #[]
  let some _ ← parseConcreteCtx baseCtx | return #[]
  let some _ ← collectBindChain source baseCtx (maxLook := minChainLength) | return #[]
  return #[{
    declaration := ``balanceWeighted
    strategy := .exploit
    rank := 1300
    source := ← instantiateMVars source
    site
    view := site
    apply := fun goal selected => balanceWeightedApply goal selected }]

meta initialize Derive.Candidate.registerProvider ``balanceCandidates balanceCandidates


end RePPL.Inference.Weighted.Balance

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
