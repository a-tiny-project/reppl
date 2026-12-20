module

public import RePPL.Inference.Memo.Compile.Hole
public meta import RePPL.Inference.Memo.Compile.Hole
public import RePPL.Inference.Memo.Eager
import RePPL.Inference.Density.Registry
public meta import RePPL.Inference.Density.Registry
public import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.Images
public import RePPL.Ch.Meaning.Safe.Substituted
public import RePPL.Ch.Meaning.Safe.Generative
public meta import RePPL.Ch.Meaning.Safe.Generative
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Inference.Core.Tactic.SiteFold
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

/-- The safety a rewrite gives the code it rewrites to, held while that code is
walked: each entry is a statement `Safe code univ` and its proof. -/
meta initialize rewrittenSafety : RePPL.Meta.Invocation.Cache (IO.Ref (Array (Expr × Expr))) ←
  RePPL.Meta.Invocation.Cache.new

/-- Close a safety goal that a rewrite being walked has proved, where the
kernel takes its statement for the goal's. The kernel is asked only about a
statement over the goal's own context, judgment and region, so a goal about a
subterm under a binder costs a comparison of contexts. -/
meta def closeRewritten (goal : MVarId) : MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let target := target.consumeMData
  if target.hasExprMVar || !target.isAppOfArity ``RePPL.Ch.Meaning.Safe 4 then return false
  for (statement, proof) in (← (← rewrittenSafety.current (IO.mkRef #[])).get).reverse do
    if statement == target then
      goal.assign proof
      return true
    unless statement.isAppOfArity ``RePPL.Ch.Meaning.Safe 4 do continue
    let mut same := true
    for index in [0, 1, 3] do
      if same && statement.getArg! index != target.getArg! index then
        same ← ofExceptKernelException
          (Kernel.isDefEq (← getEnv) (← getLCtx) (statement.getArg! index) (target.getArg! index))
    unless same do continue
    if ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) statement target) then
      goal.assign (← mkExpectedTypeHint proof target)
      return true
  return false

meta def extraSafeRules : Array (Name × Name) :=
  #[ (`RePPL.Distributions.Gamma.Code.gamma, `RePPL.Distributions.Gamma.Boost.gamma_safe),
     (`RePPL.Distributions.Gamma.Code.standard, `RePPL.Distributions.Gamma.Kernel.standard_safe),
     (`RePPL.Distributions.Gamma.Code.boostTail, `RePPL.Distributions.Gamma.Boost.boostTail_safe),
     (`RePPL.Distributions.Gamma.Code.boost, `RePPL.Distributions.Gamma.Boost.boost_safe),
     (`RePPL.Distributions.Gamma.Code.direct, `RePPL.Distributions.Gamma.Direct.direct_safe),
     (`RePPL.Distributions.Gamma.Code.body, `RePPL.Distributions.Gamma.Boost.body_safe),
     (`RePPL.Distributions.Beta.Code.gammaRatio, `RePPL.Distributions.Beta.Law.gammaRatio_safe),
     (`RePPL.Distributions.Dirichlet.Code.draw, `RePPL.Distributions.Dirichlet.Law.draw_safe),
     (`RePPL.Distributions.Dirichlet.Code.code, `RePPL.Distributions.Dirichlet.Law.code_safe),
     (`RePPL.Distributions.Prelude.Bernoulli.bernoulli, `RePPL.Distributions.Prelude.Bernoulli.bernoulli_safe),
     (`RePPL.Distributions.Stick.Code.outcome, `RePPL.Distributions.Stick.Code.outcome_safe),
     (`RePPL.Distributions.Stick.Code.step, `RePPL.Distributions.Stick.Code.step_safe),
     (`RePPL.Distributions.Stick.Code.search, `RePPL.Distributions.Stick.Code.search_safe),
     (`RePPL.Ch.Meaning.FirstOrder.MemoCache.Keyed.lookupAt, `RePPL.Ch.Meaning.Memo.Cache.Keyed.lookupAt_safe),
     (`RePPL.Ch.Meaning.FirstOrder.MemoCache.lookupAt, `RePPL.Ch.Meaning.Memo.Cache.lookupAt_safe),
     (`RePPL.Ch.Meaning.FirstOrder.MemoCache.appendAt, `RePPL.Ch.Meaning.Memo.Cache.appendAt_safe),
     (`RePPL.Ch.Syntax.KeyCompare.keyEq, `RePPL.Ch.Meaning.Memo.Keys.keyEq_safe) ]

meta def safeRulesWithCalleeFacts (head : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let base := RePPL.Ch.Meaning.Safe.TacticAttr.safeRules env head
  let extra := (RePPL.Inference.Density.Registry.calleeFacts.getState env).filterMap fun fact =>
    if fact.callee.getAppFn.constName? == some head && (env.find? fact.aux).isSome then
      some fact.aux
    else
      none
  let known := extraSafeRules.filterMap fun (h, rule) =>
    if h == head && (env.find? rule).isSome then some rule else none
  return base ++ extra ++ known

meta initialize closedSafe : RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap Expr Expr)) ←
  RePPL.Meta.Invocation.Cache.new

meta initialize totalTyCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Std.HashMap ExprStructEq Bool)) ←
  RePPL.Meta.Invocation.Cache.new

mutual

meta partial def isTotalFieldList (list : Expr) : MetaM (Option Bool) := do
  let l := list.consumeMData
  if l.isAppOfArity ``RePPL.Ch.Syntax.Type.FieldList.nil 0 then
    return some true
  if l.isAppOfArity ``RePPL.Ch.Syntax.Type.FieldList.cons 4 then
    let args := l.getAppArgs
    if !(← isTotalTy args[2]!) then return some false
    return ← isTotalFieldList args[3]!
  return none

meta partial def isTotalFields (fields : Expr) : MetaM (Option Bool) := do
  let f := fields.consumeMData
  if f.isAppOfArity ``RePPL.Ch.Syntax.Type.Fields.nil 0 then
    return some true
  if f.isAppOfArity ``RePPL.Ch.Syntax.Type.Fields.cons 4 then
    let args := f.getAppArgs
    match ← isTotalFieldList args[2]! with
    | some false => return some false
    | some true => return ← isTotalFields args[3]!
    | none => return none
  return none

meta partial def isTotalTy (ty : Expr) : MetaM Bool := do
  let t := ty.consumeMData
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.unit 0 ||
      t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.bool 0 ||
      t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.atom 0 ||
      t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.nat 0 ||
      t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.real 1 ||
      t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.index 1 then
    return true
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.thunk 2 then
    return false
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.product 2 ||
      t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.sum 2 ||
      t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.arrow 2 then
    let args := t.getAppArgs
    return (← isTotalTy args[0]!) && (← isTotalTy args[1]!)
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.tensor 2 then
    return ← isTotalTy (t.getArg! 1)
  if t.isAppOfArity ``RePPL.Ch.Syntax.Type.Ty.data 3 then
    if let some b ← isTotalFields (t.getArg! 1) then return b
  let cache? ← if !t.hasExprMVar && !t.hasFVar && !t.hasLooseBVars && !t.hasLevelParam then
    let ref ← totalTyCache.current (IO.mkRef {})
    if let some b := (← ref.get).get? ⟨t⟩ then return b
    pure (some ref)
  else pure none
  let res ←
    evaluate (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) t)
  let b := res.isConstOf ``Bool.true
  if let some ref := cache? then
    ref.modify (·.insert ⟨t⟩ b)
  return b

end

meta partial def isAdmittedVal? (val : Expr) : MetaM (Option Bool) := do
  let mut p := val.consumeMData
  let matchFast (q : Expr) : MetaM (Option Bool) := do
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.unit 1 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.literal 4 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.nullary 3 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.argsNil 1 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.nat 2 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.rat 3 then
      return some true
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
      return some (← isTotalTy (q.getArg! 1))
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.atomEq 3 then
      let args := q.getAppArgs
      let some l ← isAdmittedVal? args[1]! | return none
      if !l then return some false
      return ← isAdmittedVal? args[2]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.indexEq 4 then
      let args := q.getAppArgs
      let some l ← isAdmittedVal? args[2]! | return none
      if !l then return some false
      return ← isAdmittedVal? args[3]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.indexArith 6 then
      let args := q.getAppArgs
      let some l ← isAdmittedVal? args[4]! | return none
      if !l then return some false
      return ← isAdmittedVal? args[5]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.pair 5 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.app 5 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.tensorIndex 5 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.argsCons 5 then
      let args := q.getAppArgs
      let some l ← isAdmittedVal? args[3]! | return none
      if !l then return some false
      return ← isAdmittedVal? args[4]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.projectFirst 4 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.projectSecond 4 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.inl 4 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.inr 4 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.lam 4 then
      let args := q.getAppArgs
      unless (← isTotalTy args[1]!) && (← isTotalTy args[2]!) do return some false
      return ← isAdmittedVal? args[3]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.valueSumCases 7 then
      let args := q.getAppArgs
      let some s ← isAdmittedVal? args[4]! | return none
      if !s then return some false
      let some l ← isAdmittedVal? args[5]! | return none
      if !l then return some false
      return ← isAdmittedVal? args[6]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.ite 5 then
      let args := q.getAppArgs
      let some c ← isAdmittedVal? args[2]! | return none
      if !c then return some false
      let some l ← isAdmittedVal? args[3]! | return none
      if !l then return some false
      return ← isAdmittedVal? args[4]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.unary 5 then
      return ← isAdmittedVal? q.appArg!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.binary 7 then
      let args := q.getAppArgs
      let some l ← isAdmittedVal? args[5]! | return none
      if !l then return some false
      return ← isAdmittedVal? args[6]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.reduce 6 then
      return ← isAdmittedVal? (q.getArg! 5)
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.tabulate 4 then
      return ← isAdmittedVal? (q.getArg! 3)
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.roll 5 then
      let args := q.getAppArgs
      let dataTy := mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Ty.data) args[1]! args[2]! args[3]!
      unless ← isTotalTy dataTy do return some false
      return ← isAdmittedVal? args[4]!
    if q.isAppOfArity ``RePPL.Ch.Surface.Derived.Declared.Term.construct 7 then
      let args := q.getAppArgs
      let dataTy := mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Ty.data) args[1]! args[2]! args[3]!
      unless ← isTotalTy dataTy do return some false
      return ← isAdmittedVal? args[6]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.unroll 7 then
      let args := q.getAppArgs
      unless ← isTotalTy args[4]! do return some false
      return ← isAdmittedVal? args[5]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.fold 9 then
      let args := q.getAppArgs
      unless ← isTotalTy args[5]! do return some false
      let some a ← isAdmittedVal? args[6]! | return none
      if !a then return some false
      return ← isAdmittedVal? args[7]!
    if q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.thunk then
      return some false
    return none
  if let some b ← matchFast p then return some b
  if let some n := p.getAppFn.constName? then
    if ((`RePPL.Ch.Syntax.Core).isPrefixOf n || (`RePPL.Ch.Surface.Derived.List).isPrefixOf n) &&
        n != ``RePPL.Ch.Syntax.Core.Phrase.subst &&
        n != ``RePPL.Ch.Syntax.Core.Phrase.call &&
        n != ``RePPL.Ch.Syntax.Core.Phrase.rename then
      let p' := (← whnfR p).consumeMData
      if p' != p then
        p := p'
        if let some b ← matchFast p then return some b
  return none

meta partial def isGenerativeNoCerts (judgment code : Expr) : MetaM (Option Bool) := do
  let j := judgment.consumeMData
  if j.isAppOf ``RePPL.Ch.Syntax.Core.Judgment.val ||
      j.isAppOf ``RePPL.Ch.Syntax.Core.Judgment.args then
    return ← isAdmittedVal? code
  let mut p := code.consumeMData
  let matchFast (q : Expr) : MetaM (Option Bool) := do
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.ret 3 ||
        q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.prim 3 then
      return ← isAdmittedVal? q.appArg!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.lift 3 then
      return ← isGenerativeNoCerts j q.appArg!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.bind 7 then
      let args := q.getAppArgs
      let j1 := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Judgment.code) args[3]! args[1]!
      let j2 := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Judgment.code) args[4]! args[2]!
      match ← isGenerativeNoCerts j1 args[5]! with
      | some false => return some false
      | some true => return ← isGenerativeNoCerts j2 args[6]!
      | none => return none
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.sumCases 8 then
      let args := q.getAppArgs
      match ← isAdmittedVal? args[5]! with
      | some false => return some false
      | none => return none
      | some true => pure ()
      let jc := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Judgment.code) args[4]! args[3]!
      match ← isGenerativeNoCerts jc args[6]! with
      | some false => return some false
      | some true => return ← isGenerativeNoCerts jc args[7]!
      | none => return none
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.vmap 7 then
      let args := q.getAppArgs
      match ← isAdmittedVal? args[5]! with
      | some false => return some false
      | none => return none
      | some true => pure ()
      let jb := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Judgment.code) args[4]! args[3]!
      return ← isGenerativeNoCerts jb args[6]!
    if q.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.foldM 7 then
      let args := q.getAppArgs
      match ← isAdmittedVal? args[6]! with
      | some false => return some false
      | none => return none
      | some true => pure ()
      let jf := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Judgment.code) args[3]! args[2]!
      match ← isGenerativeNoCerts jf args[4]! with
      | some false => return some false
      | some true => return ← isGenerativeNoCerts jf args[5]!
      | none => return none
    if q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.score ||
        q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.superpose ||
        q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.mem ||
        q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.memRec ||
        q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.thunk ||
        q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.force ||
        q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fail ||
        q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fix ||
        q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.rankFix ||
        q.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.normalizeTotal then
      return some false
    return none
  if let some b ← matchFast p then return b
  if let some n := p.getAppFn.constName? then
    if (`RePPL.Ch.Syntax.Core).isPrefixOf n && n != ``RePPL.Ch.Syntax.Core.Phrase.subst &&
        n != ``RePPL.Ch.Syntax.Core.Phrase.call &&
        n != ``RePPL.Ch.Syntax.Core.Phrase.rename then
      let p' := (← whnfR p).consumeMData
      if p' != p then
        p := p'
        if let some b ← matchFast p then return b
  return none

/-- Close a safety premise from a rewrite being walked, or with `safe`, or else
`derive`. The search `safe` runs is called on the goal itself, and the tactics
are elaborated only for a goal it does not close. -/
meta def mkUnivRegion (ctx : Expr) : Expr :=
  let envSpace := mkApp (mkConst ``RePPL.Ch.Meaning.Space.Types.environment) ctx
  let carrier := Expr.proj ``Probability.QuasiBorel.Space 0 envSpace
  mkApp (mkConst ``Probability.Measure.Set.univ [Level.zero]) carrier

meta def mkConsCtx (ty ctx : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty) ty ctx

meta def mkValJudg (ty : Expr) : Expr :=
  mkApp (mkConst ``RePPL.Ch.Syntax.Core.Judgment.val) ty

meta def mkCodeJudg (grade ty : Expr) : Expr :=
  mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Judgment.code) grade ty

meta def mkArgsJudg (tys : Expr) : Expr :=
  mkApp (mkConst ``RePPL.Ch.Syntax.Core.Judgment.args) tys

meta partial def peelEta (e : Expr) : Expr :=
  let rec go (n : Nat) (cur : Expr) : Option Expr :=
    match cur.consumeMData with
    | .lam _ _ body _ => go (n + 1) body
    | body =>
        if n == 0 then none
        else if body.getAppFn.consumeMData.isLambda then
          let reduced := body.getAppFn.consumeMData.beta body.getAppArgs
          go n reduced
        else
          let args := body.getAppArgs
          if args.size >= n then
            let tail := args.extract (args.size - n) args.size
            let expected := (List.range n).toArray.map fun i => Expr.bvar (n - 1 - i)
            if tail == expected then
              let fn := mkAppN body.getAppFn (args.extract 0 (args.size - n))
              if !fn.hasLooseBVars then some fn else none
            else none
          else none
  let e0 := e.consumeMData
  if let some fn := go 0 e0 then peelEta fn
  else if e0.isApp && e0.getAppFn.consumeMData.isLambda then
    peelEta (e0.getAppFn.consumeMData.beta e0.getAppArgs)
  else e0

meta def mkForallImagesProof (src : Expr) (mkBody : Expr → Expr → MetaM (Option Expr)) :
    MetaM (Option Expr) := do
  Meta.withLocalDecl `ty .implicit (mkConst ``RePPL.Ch.Syntax.Type.Ty) fun tyFVar => do
    let varTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Var) src tyFVar
    Meta.withLocalDecl `boundVar .default varTy fun vFVar => do
      let some body ← mkBody tyFVar vFVar | return none
      return some (← Meta.mkLambdaFVars #[tyFVar, vFVar] body)

meta def lookupRewrittenSafe? (ctx judg p : Expr) : MetaM (Option Expr) := do
  let facts ← (← rewrittenSafety.current (IO.mkRef #[])).get
  if facts.isEmpty then return none
  for (statement, proof) in facts.reverse do
    unless statement.isAppOfArity ``RePPL.Ch.Meaning.Safe 4 do continue
    if statement.getArg! 2 != p then continue
    unless (statement.getArg! 3).consumeMData.isAppOfArity ``Probability.Measure.Set.univ 1 do continue
    let sameCtx ← if statement.getArg! 0 == ctx then pure true else
      ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) (statement.getArg! 0) ctx)
    unless sameCtx do continue
    let sameJudg ← if statement.getArg! 1 == judg then pure true else
      ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) (statement.getArg! 1) judg)
    if sameJudg then return some proof
  return none

mutual

meta partial def proveSafe (cache : IO.Ref (Lean.PersistentHashMap ExprStructEq Expr))
    (depth : Nat) (ctx judg phrase region : Expr) : TacticM (Option Expr) := do
  let some univProof ← proveUniv cache depth ctx judg phrase | return none
  if region.consumeMData.isAppOfArity ``Probability.Measure.Set.univ 1 then
    return some univProof
  return some (mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.of_univ) ctx judg phrase region univProof)

meta partial def proveSubImages (cache : IO.Ref (Lean.PersistentHashMap ExprStructEq Expr))
    (depth : Nat) (src tgt subExpr : Expr) : TacticM (Option Expr) := do
  let s := peelEta subExpr
  let fn := s.getAppFn
  let args := s.getAppArgs
  let some name := fn.constName? | return none
  if name == ``RePPL.Ch.Meaning.Memo.Translate.unpair && args.size == 3 then
    return some (mkApp3 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Sound.unpair_safe)
      args[0]! args[1]! args[2]!)
  if name == ``RePPL.Ch.Meaning.Memo.Translate.foldSubst && args.size == 4 then
    return some (mkApp4 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Sound.foldSubst_safe)
      args[0]! args[1]! args[2]! args[3]!)
  if name == ``RePPL.Ch.Meaning.Memo.Translate.rankUnpair && args.size == 4 then
    return some (mkApp4 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Sound.rankUnpair_safe)
      args[0]! args[2]! args[3]! args[1]!)
  if name == ``RePPL.Ch.Meaning.Memo.Translate.drawSubst && args.size == 7 then
    let some keyProof ← proveUniv cache depth args[3]! (mkValJudg args[0]!) args[6]! | return none
    return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Sound.drawSubst_safe)
      (args.push keyProof))
  if name == ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.argumentStore && args.size == 3 then
    return some (mkApp3 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.argumentStore_images)
      args[0]! args[1]! args[2]!)
  if name == ``RePPL.Ch.Meaning.Memo.Translate.Evaluation.plug && args.size == 4 then
    let some valProof ← proveUniv cache depth args[1]! (mkValJudg args[2]!) args[3]! | return none
    return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.plug_images)
      #[args[0]!, args[1]!, args[2]!, args[3]!, valProof])
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.empty && args.size == 1 then
    return some (mkApp2 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.empty_images) args[0]! s)
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.id && args.size == 1 then
    return ← mkForallImagesProof src fun ty v =>
      return some (mkApp3 (mkConst ``RePPL.Ch.Meaning.Safe.idImage) src ty v)
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.ofRenaming && args.size == 3 then
    return ← mkForallImagesProof src fun ty v =>
      return some (mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.ofRenamingImage) src tgt ty args[2]! v)
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.push && args.size == 5 then
    let some valProof ← proveUniv cache depth tgt (mkValJudg args[2]!) args[4]! | return none
    let some restProof ← proveSubImages cache depth args[0]! tgt args[3]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.pushImage)
        #[args[0]!, tgt, args[2]!, ty, args[3]!, args[4]!, v, valProof, restProof])
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.single && args.size == 3 then
    let some valProof ← proveUniv cache depth tgt (mkValJudg args[1]!) args[2]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.singleImage)
        #[tgt, args[1]!, ty, args[2]!, v, valProof])
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.lift && args.size == 4 then
    let some restProof ← proveSubImages cache depth args[0]! args[1]! args[3]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.liftImage)
        #[args[0]!, args[1]!, args[2]!, ty, args[3]!, v, restProof])
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.replaceHead && args.size == 4 then
    let some valProof ← proveUniv cache depth tgt (mkValJudg args[1]!) args[3]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.replaceHeadImage)
        #[args[0]!, args[1]!, args[2]!, ty, args[3]!, v, valProof])
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.comp && args.size == 5 then
    let some secondProof ← proveSubImages cache depth args[1]! tgt args[4]! | return none
    let some firstProof ← proveSubImages cache depth args[0]! args[1]! args[3]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.compImage)
        #[args[0]!, args[1]!, tgt, ty, args[3]!, args[4]!, v, mkApp2 firstProof ty v, secondProof])
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.rename && args.size == 5 then
    let some firstProof ← proveSubImages cache depth args[0]! args[1]! args[3]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.renameImage)
        #[args[0]!, args[1]!, tgt, ty, args[3]!, args[4]!, v, mkApp2 firstProof ty v])
  if name == ``RePPL.Ch.Syntax.Binding.Substitution.preRename && args.size == 5 then
    let some secondProof ← proveSubImages cache depth args[1]! tgt args[4]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.preRenameImage)
        #[args[0]!, args[1]!, tgt, ty, args[3]!, args[4]!, v, secondProof])
  if name == ``RePPL.Ch.Syntax.Binding.Assignment.substitution && args.size == 3 then
    return ← proveAssignImages cache depth src tgt args[2]!
  return none

meta partial def proveAssignImages (cache : IO.Ref (Lean.PersistentHashMap ExprStructEq Expr))
    (depth : Nat) (src tgt assignExpr : Expr) : TacticM (Option Expr) := do
  let a := peelEta assignExpr
  let fn := a.getAppFn
  let args := a.getAppArgs
  let some name := fn.constName? | return none
  if name == ``RePPL.Ch.Syntax.Binding.Assignment.cons && args.size == 5 then
    let some valProof ← proveUniv cache depth tgt (mkValJudg args[1]!) args[3]! | return none
    let some restProof ← proveAssignImages cache depth args[2]! tgt args[4]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.assignmentConsImage)
        #[args[2]!, tgt, args[1]!, ty, args[3]!, args[4]!, v, valProof, restProof])
  if name == ``RePPL.Ch.Syntax.Binding.Assignment.base && args.size == 3 then
    let some subProof ← proveSubImages cache depth src tgt args[2]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.assignmentBaseImage)
        #[src, tgt, ty, args[2]!, v, subProof])
  if name == ``RePPL.Ch.Syntax.Binding.Assignment.subst && args.size == 5 then
    let some afterProof ← proveSubImages cache depth args[0]! tgt args[4]! | return none
    let some assignProof ← proveAssignImages cache depth src args[0]! args[3]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.assignmentSubstImage)
        #[src, args[0]!, tgt, ty, args[3]!, args[4]!, v, mkApp2 assignProof ty v, afterProof])
  if name == ``RePPL.Ch.Syntax.Binding.Assignment.rename && args.size == 5 then
    let some assignProof ← proveAssignImages cache depth src args[0]! args[3]! | return none
    return ← mkForallImagesProof src fun ty v =>
      return some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.assignmentRenameImage)
        #[src, args[0]!, tgt, ty, args[3]!, args[4]!, v, mkApp2 assignProof ty v])
  return none

meta partial def proveUniv (cache : IO.Ref (Lean.PersistentHashMap ExprStructEq Expr))
    (depth : Nat) (ctx judg phrase : Expr) : TacticM (Option Expr) := do
  let p := phrase.consumeMData
  if let some cached := (← cache.get).find? ⟨p⟩ then
    return some cached
  if let some proof ← lookupRewrittenSafe? ctx judg p then
    cache.modify (·.insert ⟨p⟩ proof)
    return some proof
  let finish (res? : Option Expr) : TacticM (Option Expr) := do
    if let some proof := res? then
      cache.modify (·.insert ⟨p⟩ proof)
    return res?
  let fn := p.getAppFn
  let some name := fn.constName? | do
    if depth < 128 && (fn.isLambda || fn.isProj || p.isProj) then
      let p' ← whnf p
      if p' != p then
        return ← proveUniv cache (depth + 1) ctx judg p'
    return none
  let args := p.getAppArgs
  let u := mkUnivRegion ctx
  if name == ``RePPL.Ch.Syntax.Core.Phrase.var && args.size == 3 then
    return ← finish (some (mkApp4 (mkConst ``RePPL.Ch.Meaning.Safe.var) ctx u args[1]! args[2]!))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.unit && args.size == 1 then
    return ← finish (some (mkApp2 (mkConst ``RePPL.Ch.Meaning.Safe.unit) ctx u))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.bool && args.size == 2 then
    return ← finish (some (mkApp3 (mkConst ``RePPL.Ch.Meaning.Safe.bool) ctx u args[1]!))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.nat && args.size == 2 then
    return ← finish (some (mkApp3 (mkConst ``RePPL.Ch.Meaning.Safe.nat) ctx u args[1]!))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.atom && args.size == 2 then
    return ← finish (some (mkApp3 (mkConst ``RePPL.Ch.Meaning.Safe.atom) ctx u args[1]!))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.literal && args.size == 4 then
    return ← finish (some (mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.literal) ctx u args[1]! args[2]! args[3]!))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.nullary && args.size == 3 then
    return ← finish (some (mkApp4 (mkConst ``RePPL.Ch.Meaning.Safe.nullary) ctx u args[1]! args[2]!))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.fail && args.size == 2 then
    return ← finish (some (mkApp3 (mkConst ``RePPL.Ch.Meaning.Safe.failOn) ctx u args[1]!))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.argsNil && args.size == 1 then
    return ← finish (some (mkApp2 (mkConst ``RePPL.Ch.Meaning.Safe.argsNil) ctx u))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.ret && args.size == 3 then
    let some p1 ← proveUniv cache depth ctx (mkValJudg args[1]!) args[2]! | return none
    return ← finish (some (mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.ret) ctx args[1]! args[2]! u p1))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.lift && args.size == 3 then
    let prob := mkConst ``RePPL.Ch.Syntax.Type.Grade.prob
    let some p1 ← proveUniv cache depth ctx (mkCodeJudg prob args[1]!) args[2]! | return none
    return ← finish (some (mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.lift) ctx args[1]! args[2]! u p1))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.thunk && args.size == 4 then
    let some p1 ← proveUniv cache depth ctx (mkCodeJudg args[1]! args[2]!) args[3]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.thunk) #[ctx, u, args[1]!, args[2]!, args[3]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.force && args.size == 4 then
    let thunkTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.thunk) args[1]! args[2]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg thunkTy) args[3]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.force) #[ctx, u, args[1]!, args[2]!, args[3]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.projectFirst && args.size == 4 then
    let prodTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) args[1]! args[2]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg prodTy) args[3]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.projectFirst) #[ctx, u, args[1]!, args[2]!, args[3]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.projectSecond && args.size == 4 then
    let prodTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) args[1]! args[2]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg prodTy) args[3]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.projectSecond) #[ctx, u, args[1]!, args[2]!, args[3]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.inl && args.size == 4 then
    let some p1 ← proveUniv cache depth ctx (mkValJudg args[1]!) args[3]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.inl) #[ctx, u, args[1]!, args[2]!, args[3]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.inr && args.size == 4 then
    let some p1 ← proveUniv cache depth ctx (mkValJudg args[2]!) args[3]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.inr) #[ctx, u, args[1]!, args[2]!, args[3]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.unary && args.size == 5 then
    let some p1 ← proveUniv cache depth ctx (mkValJudg args[1]!) args[4]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.unary) #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.roll && args.size == 5 then
    let layerTy := mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Ty.layer) args[1]! args[2]! args[3]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg layerTy) args[4]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.roll) #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.unroll && args.size == 7 then
    let dataTy := mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Ty.data) args[1]! args[2]! args[3]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg dataTy) args[5]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.unroll)
      #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.reduce && args.size == 6 then
    let tensTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.tensor) args[1]! args[2]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg tensTy) args[5]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.reduce) #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.prim && args.size == 3 then
    let params := mkApp (mkConst ``RePPL.Ch.Syntax.Core.Prim.parameters) args[1]!
    let some p1 ← proveUniv cache depth ctx (mkArgsJudg params) args[2]! | return none
    return ← finish (some (mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.prim) ctx u args[1]! args[2]! p1))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.score && args.size == 2 then
    let nonnegTy := mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.real) (mkConst ``RePPL.Ch.Syntax.Type.Domain.nonneg)
    let some p1 ← proveUniv cache depth ctx (mkValJudg nonnegTy) args[1]! | return none
    return ← finish (some (mkApp4 (mkConst ``RePPL.Ch.Meaning.Safe.score) ctx u args[1]! p1))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.lam && args.size == 4 then
    let some p1 ← proveUniv cache depth (mkConsCtx args[1]! ctx) (mkValJudg args[2]!) args[3]! | return none
    return ← finish (some (mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.lam) ctx args[1]! args[2]! args[3]! p1))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.tabulate && args.size == 4 then
    let idxTy := mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.index) args[1]!
    let some p1 ← proveUniv cache depth (mkConsCtx idxTy ctx) (mkValJudg args[2]!) args[3]! | return none
    return ← finish (some (mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.tabulate) ctx args[1]! args[2]! args[3]! p1))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.pair && args.size == 5 then
    let some p1 ← proveUniv cache depth ctx (mkValJudg args[1]!) args[3]! | return none
    let some p2 ← proveUniv cache depth ctx (mkValJudg args[2]!) args[4]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.pair) #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, p1, p2]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.app && args.size == 5 then
    let arrowTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.arrow) args[1]! args[2]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg arrowTy) args[3]! | return none
    let some p2 ← proveUniv cache depth ctx (mkValJudg args[1]!) args[4]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.app) #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, p1, p2]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.tensorIndex && args.size == 5 then
    let tensTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.tensor) args[1]! args[2]!
    let idxTy := mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.index) args[1]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg tensTy) args[3]! | return none
    let some p2 ← proveUniv cache depth ctx (mkValJudg idxTy) args[4]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.tensorIndex) #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, p1, p2]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.argsCons && args.size == 5 then
    let some p1 ← proveUniv cache depth ctx (mkValJudg args[1]!) args[3]! | return none
    let some p2 ← proveUniv cache depth ctx (mkArgsJudg args[2]!) args[4]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.argsCons) #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, p1, p2]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.binary && args.size == 7 then
    let some p1 ← proveUniv cache depth ctx (mkValJudg args[1]!) args[5]! | return none
    let some p2 ← proveUniv cache depth ctx (mkValJudg args[2]!) args[6]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.binary) #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, p1, p2]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.atomEq && args.size == 3 then
    let atomTy := mkConst ``RePPL.Ch.Syntax.Type.Ty.atom
    let some p1 ← proveUniv cache depth ctx (mkValJudg atomTy) args[1]! | return none
    let some p2 ← proveUniv cache depth ctx (mkValJudg atomTy) args[2]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.atomEq) #[ctx, u, args[1]!, args[2]!, p1, p2]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.indexEq && args.size == 4 then
    let idxTy := mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.index) args[1]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg idxTy) args[2]! | return none
    let some p2 ← proveUniv cache depth ctx (mkValJudg idxTy) args[3]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.indexEq) #[ctx, u, args[1]!, args[2]!, args[3]!, p1, p2]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.indexArith && args.size == 6 then
    let nilNat := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nat)
    let sh1 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) args[1]! nilNat
    let sh2 := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) args[2]! nilNat
    let idx1 := mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.index) sh1
    let idx2 := mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.index) sh2
    let some p1 ← proveUniv cache depth ctx (mkValJudg idx1) args[4]! | return none
    let some p2 ← proveUniv cache depth ctx (mkValJudg idx2) args[5]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.indexArith) #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, p1, p2]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.bind && args.size == 7 then
    let some p1 ← proveUniv cache depth ctx (mkCodeJudg args[3]! args[1]!) args[5]! | return none
    let some p2 ← proveUniv cache depth (mkConsCtx args[1]! ctx) (mkCodeJudg args[4]! args[2]!) args[6]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.bind)
      #[ctx, args[3]!, args[4]!, args[1]!, args[2]!, args[5]!, args[6]!, p1, p2]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.ite && args.size == 5 then
    let some p1 ← proveUniv cache depth ctx (mkValJudg (mkConst ``RePPL.Ch.Syntax.Type.Ty.bool)) args[2]! | return none
    let some p2 ← proveUniv cache depth ctx (mkValJudg args[1]!) args[3]! | return none
    let some p3 ← proveUniv cache depth ctx (mkValJudg args[1]!) args[4]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.ite)
      #[ctx, args[1]!, args[2]!, args[3]!, args[4]!, p1, p2, p3]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.valueSumCases && args.size == 7 then
    let sumTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.sum) args[1]! args[2]!
    let some p1 ← proveUniv cache depth ctx (mkValJudg sumTy) args[4]! | return none
    let some p2 ← proveUniv cache depth (mkConsCtx args[1]! ctx) (mkValJudg args[3]!) args[5]! | return none
    let some p3 ← proveUniv cache depth (mkConsCtx args[2]! ctx) (mkValJudg args[3]!) args[6]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.valueSumCases)
      #[ctx, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, p1, p2, p3]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.sumCases && args.size == 8 then
    let sumTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.sum) args[1]! args[2]!
    let some sP ← proveUniv cache depth ctx (mkValJudg sumTy) args[5]! | return none
    let lCtx := mkConsCtx args[1]! ctx
    let rCtx := mkConsCtx args[2]! ctx
    let bJudg := mkCodeJudg args[4]! args[3]!
    let some fUniv ← proveUniv cache depth lCtx bJudg args[6]! | return none
    let some gUniv ← proveUniv cache depth rCtx bJudg args[7]! | return none
    let scrutM := mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.meaningOn) #[ctx, mkValJudg sumTy, args[5]!, u, sP]
    let lReg := mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.Region.leftCases) ctx args[1]! args[2]! u scrutM
    let rReg := mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.Region.rightCases) ctx args[1]! args[2]! u scrutM
    let fP := mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.of_univ) lCtx bJudg args[6]! lReg fUniv
    let gP := mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.of_univ) rCtx bJudg args[7]! rReg gUniv
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.sumCases)
      #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, sP, fP, gP]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.vmap && args.size == 7 then
    let tensTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.tensor) args[1]! args[2]!
    let some valsP ← proveUniv cache depth ctx (mkValJudg tensTy) args[5]! | return none
    let bCtx := mkConsCtx args[2]! ctx
    let bJudg := mkCodeJudg args[4]! args[3]!
    let some bUniv ← proveUniv cache depth bCtx bJudg args[6]! | return none
    let valsM := mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.meaningOn) #[ctx, mkValJudg tensTy, args[5]!, u, valsP]
    let lReg := mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.Region.lanes) ctx args[1]! args[2]! u valsM
    let bP := mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.of_univ) bCtx bJudg args[6]! lReg bUniv
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.vmap)
      #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, valsP, bP]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.foldM && args.size == 7 then
    let listTy := mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.list) args[1]!
    let some initP ← proveUniv cache depth ctx (mkCodeJudg args[3]! args[2]!) args[4]! | return none
    let sCtx := mkConsCtx args[1]! (mkConsCtx args[2]! ctx)
    let sJudg := mkCodeJudg args[3]! args[2]!
    let some stepUniv ← proveUniv cache depth sCtx sJudg args[5]! | return none
    let some rowsP ← proveUniv cache depth ctx (mkValJudg listTy) args[6]! | return none
    let sReg := mkApp3 (mkConst ``RePPL.Ch.Meaning.Safe.Region.extend) (mkConsCtx args[2]! ctx)
      (mkApp3 (mkConst ``RePPL.Ch.Meaning.Safe.Region.extend) ctx u args[2]!) args[1]!
    let stepP := mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.of_univ) sCtx sJudg args[5]! sReg stepUniv
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.foldM)
      #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, initP, stepP, rowsP]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.superpose && args.size == 5 then
    let bCtx := mkConsCtx args[1]! ctx
    let bJudg := mkCodeJudg (mkConst ``RePPL.Ch.Syntax.Type.Grade.sfin) args[2]!
    let some bUniv ← proveUniv cache depth bCtx bJudg args[4]! | return none
    let bReg := mkApp3 (mkConst ``RePPL.Ch.Meaning.Safe.Region.extend) ctx u args[1]!
    let bP := mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.of_univ) bCtx bJudg args[4]! bReg bUniv
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.superpose)
      #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, bP]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.fold && args.size == 9 then
    let algTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.algebra) args[2]! args[3]!
    let dataTy := mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Ty.data) args[1]! args[2]! args[4]!
    let some algP ← proveUniv cache depth ctx (mkValJudg algTy) args[6]! | return none
    let some treeP ← proveUniv cache depth ctx (mkValJudg dataTy) args[7]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.fold)
      #[ctx, u, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, algP, treeP]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.rename && args.size == 5 then
    let some p1 ← proveUniv cache depth args[0]! args[1]! args[2]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.rename)
      #[args[0]!, args[3]!, args[1]!, args[2]!, args[4]!, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.weaken && args.size == 4 then
    let some p1 ← proveUniv cache depth args[0]! args[1]! args[3]! | return none
    return ← finish (some (mkApp5 (mkConst ``RePPL.Ch.Meaning.Safe.weaken)
      args[0]! args[1]! args[3]! args[2]! p1))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.subst && args.size == 5 then
    let some imagesP ← proveSubImages cache depth args[0]! args[3]! args[4]! | return none
    let some p1 ← proveUniv cache (depth + 1) args[0]! args[1]! args[2]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.subst)
      #[args[0]!, args[3]!, args[1]!, args[2]!, args[4]!, imagesP, p1]))
  if name == ``RePPL.Ch.Syntax.Core.Phrase.call && args.size == 5 then
    let some imagesP ← proveAssignImages cache depth args[0]! args[1]! args[4]! | return none
    let some p1 ← proveUniv cache (depth + 1) args[0]! args[2]! args[3]! | return none
    return ← finish (some (mkAppN (mkConst ``RePPL.Ch.Meaning.Safe.phraseCall)
      #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, p1, imagesP]))
  let isClosed := !ctx.hasFVar && !ctx.hasExprMVar && !judg.hasFVar && !judg.hasExprMVar &&
    !p.hasFVar && !p.hasExprMVar
  let checkGlobal? : MetaM (Option Expr) := do
    unless isClosed do return none
    let ref ← closedSafe.current (IO.mkRef {})
    let stmt := mkApp4 (mkConst ``RePPL.Ch.Meaning.Safe) ctx judg p u
    let some cached := (← ref.get).find? stmt | return none
    let env ← getEnv
    let locals := cached.getUsedConstants.filter fun cname =>
      (env.getModuleIdxFor? cname).isNone
    if locals.all env.containsOnBranch then return some cached
    return none
  if let some cached ← checkGlobal? then
    return ← finish (some cached)
  let rules ← safeRulesWithCalleeFacts name
  unless rules.isEmpty do
    let stmt := mkApp4 (mkConst ``RePPL.Ch.Meaning.Safe) ctx judg p u
    for rule in rules do
      let saved ← saveState
      try
        let m ← mkFreshExprSyntheticOpaqueMVar stmt
        let some subs ← RePPL.Ch.Meaning.Safe.Tactic.safeRuleAt m.mvarId! rule
          | saved.restore; continue
        let mut ok := true
        for sub in subs do
          if ← sub.isAssigned then continue
          let subTy := (← instantiateMVars (← sub.getType)).consumeMData
          if subTy.isAppOfArity ``RePPL.Ch.Meaning.Safe 4 then
            let sA := subTy.getAppArgs
            if let some sp ← proveSafe cache (depth + 1) sA[0]! sA[1]! sA[2]! sA[3]! then
              sub.assign (← mkExpectedTypeHint sp subTy)
            else
              ok := false
              break
          else
            let left ← try
                Tactic.run sub (evalTactic (← `(tactic|
                  first | rfl | (exact inferInstance) | first_order | decide +kernel)))
              catch _ => pure [sub]
            unless left.isEmpty do
              ok := false
              break
        if ok then
          let proof ← instantiateMVars m
          return ← finish (some proof)
      catch _ => pure ()
      saved.restore
    return none
  if depth >= 128 then return none
  let env ← getEnv
  if (env.find? name) matches some (.defnInfo _) &&
      name != ``RePPL.Ch.Syntax.Core.Phrase.mem &&
      name != ``RePPL.Ch.Syntax.Core.Phrase.memRec &&
      name != ``RePPL.Ch.Syntax.Core.Phrase.fix &&
      name != ``RePPL.Ch.Syntax.Core.Phrase.promote then
    if let some unfolded ← Meta.unfoldDefinition? p then
      let p' ← whnfCore unfolded
      if p' != p then
        if let some res ← proveUniv cache (depth + 1) ctx judg p' then
          return ← finish (some res)
  return none

end

meta def closeSafe (goal : MVarId) : TacticM Unit := goal.withContext do
  withTraceNode `RePPL.memo.compile (fun _ => return m!"safe") do
    if ← closeRewritten goal then return
    let target := (← instantiateMVars (← goal.getType)).consumeMData
    let env ← getEnv
    let cacheRef? ← if !target.hasExprMVar && !target.hasFVar &&
        target.isAppOfArity ``RePPL.Ch.Meaning.Safe 4 then
      let ref ← closedSafe.current (IO.mkRef {})
      if let some proof := (← ref.get).find? target then
        let locals := proof.getUsedConstants.filter fun name =>
          (env.getModuleIdxFor? name).isNone
        if locals.all env.containsOnBranch then
          goal.assign proof
          return
      pure (some ref)
    else pure none
    let assignGenProof (sArgs : Array Expr) : TacticM Unit := do
      let nilCerts := mkApp (mkConst ``List.nil [Level.zero])
        (mkConst ``RePPL.Ch.Meaning.Safe.Certificate)
      let genExpr := mkApp4 (mkConst ``RePPL.Ch.Meaning.Safe.Generative)
        nilCerts sArgs[0]! sArgs[1]! sArgs[2]!
      let trueConst := mkConst ``Bool.true
      let boolTy := mkConst ``Bool
      let genProof ← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) boolTy trueConst)
        (mkApp3 (mkConst ``Eq [Level.one]) boolTy genExpr trueConst)
      let proof ← mkExpectedTypeHint
        (mkApp6 (mkConst ``RePPL.Ch.Meaning.Safe.generative_safe)
          nilCerts sArgs[0]! sArgs[1]! sArgs[2]! genProof sArgs[3]!) target
      goal.assign proof
      if let some ref := cacheRef? then
        let inst ← instantiateMVars proof
        if !inst.hasMVar && !inst.hasFVar then
          ref.modify (·.insert target inst)
    let mut isGenNone := false
    if !target.hasExprMVar && target.isAppOfArity ``RePPL.Ch.Meaning.Safe 4 then
      let sArgs := target.getAppArgs
      match ← isGenerativeNoCerts sArgs[1]! sArgs[2]! with
      | some true =>
          assignGenProof sArgs
          return
      | some false => pure ()
      | none => isGenNone := true
    let saved ← saveState
    if target.isAppOfArity ``RePPL.Ch.Meaning.Safe 4 then
      let sArgs := target.getAppArgs
      let fastCache ← IO.mkRef ({} : Lean.PersistentHashMap ExprStructEq Expr)
      if let some fastProof ← proveSafe fastCache 0 sArgs[0]! sArgs[1]! sArgs[2]! sArgs[3]! then
        goal.assign (← mkExpectedTypeHint fastProof target)
        if let some ref := cacheRef? then
          let proof ← instantiateMVars fastProof
          if !proof.hasMVar && !proof.hasFVar then
            ref.modify (·.insert target proof)
        return
      saved.restore
    let trySafeGoal (g : MVarId) : TacticM Bool := do
      try
        let finishRest (rest : List MVarId) : TacticM Bool := do
          if rest.isEmpty then return true
          if rest.length <= 4 then
            let mut allClosed := true
            for sub in rest do
              if ← sub.isAssigned then continue
              let left ← try
                  Tactic.run sub (evalTactic (← `(tactic|
                    first | rfl | (exact inferInstance) | first_order | decide +kernel)))
                catch _ => pure [sub]
              unless left.isEmpty do
                allClosed := false
                break
            if allClosed then return true
          pure false
        let savedFast ← saveState
        let fastOk ← try
            let restFast ← RePPL.Ch.Meaning.Safe.Tactic.safeGoalWith
              safeRulesWithCalleeFacts g (fun _ _ => pure none)
            finishRest restFast
          catch _ => pure false
        if fastOk then return true
        savedFast.restore
        let rest ← RePPL.Ch.Meaning.Safe.Tactic.safeGoalWith
          safeRulesWithCalleeFacts g RePPL.Ch.Meaning.Safe.Tactic.realizeSummary?
        finishRest rest
      catch _ =>
        pure false
    let mut direct ← trySafeGoal goal
    if !direct && target.isAppOfArity ``RePPL.Ch.Meaning.Safe 4 then
      let sArgs := target.getAppArgs
      let p := sArgs[2]!.consumeMData
      let mut unfolded? : Option Expr := none
      if let some under := RePPL.Ch.Surface.Under.read? p then
        if let some headName := under.body.consumeMData.getAppFn.constName? then
          if !(`RePPL.Ch.Syntax.Core).isPrefixOf headName &&
              !(`RePPL.Ch.Meaning.Memo.Translate).isPrefixOf headName then
            if let some body' ← Meta.unfoldDefinition? under.body then
              let body' ← if body'.consumeMData.getAppFn.constName?.any
                  (fun n => !(`RePPL.Ch.Syntax.Core).isPrefixOf n) then
                pure ((← Meta.unfoldDefinition? body').getD body')
              else pure body'
              if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.subst 5 then
                let pArgs := p.getAppArgs
                unfolded? := some (mkAppN p.getAppFn (pArgs.set! 2 body'))
              else if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.call 5 then
                let pArgs := p.getAppArgs
                unfolded? := some (mkAppN p.getAppFn (pArgs.set! 3 body'))
              else if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.rename 5 then
                let pArgs := p.getAppArgs
                unfolded? := some (mkAppN p.getAppFn (pArgs.set! 2 body'))
      else if p.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.rename 5 then
        let pArgs := p.getAppArgs
        let inner := pArgs[2]!.consumeMData
        if let some headName := inner.getAppFn.constName? then
          if !(`RePPL.Ch.Syntax.Core).isPrefixOf headName &&
              !(`RePPL.Ch.Meaning.Memo.Translate).isPrefixOf headName then
            if let some body' ← Meta.unfoldDefinition? inner then
              let body' ← if body'.consumeMData.getAppFn.constName?.any
                  (fun n => !(`RePPL.Ch.Syntax.Core).isPrefixOf n) then
                pure ((← Meta.unfoldDefinition? body').getD body')
              else pure body'
              unfolded? := some (mkAppN p.getAppFn (pArgs.set! 2 body'))
      else if let some headName := p.getAppFn.constName? then
        if !(`RePPL.Ch.Syntax.Core).isPrefixOf headName &&
            !(`RePPL.Ch.Meaning.Memo.Translate).isPrefixOf headName then
          if let some body' ← Meta.unfoldDefinition? sArgs[2]! then
            unfolded? := some ((← Meta.unfoldDefinition? body').getD body')
      if let some unfolded := unfolded? then
        saved.restore
        let goal' ← goal.replaceTargetDefEq
          (mkApp4 target.getAppFn sArgs[0]! sArgs[1]! unfolded sArgs[3]!)
        direct ← trySafeGoal goal'
    if direct then
      if let some ref := cacheRef? then
        let proof ← instantiateMVars (mkMVar goal)
        if !proof.hasMVar && !proof.hasFVar then
          ref.modify (·.insert target proof)
      return
    saved.restore
    if isGenNone && !target.hasExprMVar && target.isAppOfArity ``RePPL.Ch.Meaning.Safe 4 then
      let sArgs := target.getAppArgs
      if !hasCallOrSubst sArgs[2]! then
        let nilCerts := mkApp (mkConst ``List.nil [Level.zero])
          (mkConst ``RePPL.Ch.Meaning.Safe.Certificate)
        let genExpr := mkApp4 (mkConst ``RePPL.Ch.Meaning.Safe.Generative)
          nilCerts sArgs[0]! sArgs[1]! sArgs[2]!
        let genRes ← evaluate genExpr
        if genRes.isConstOf ``Bool.true then
          assignGenProof sArgs
          return
    saved.restore
    let rest ← try
        Tactic.run goal do
          Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| derive))
      catch error =>
        if error.isRuntime then throw error
        throwError "memo: a safety premise is not proved{indentExpr target}\n{error.toMessageData}"
    for premise in rest do
      let type ← instantiateMVars (← premise.getType)
      if let some body := RePPL.Inference.Density.Registry.massBody? type then
        throwError "memo: promotion needs a proof of mass one at every input for{indentExpr body}"
    unless rest.isEmpty do throwError "memo: provide a proof of{indentExpr target}"
    if let some ref := cacheRef? then
      let proof ← instantiateMVars (mkMVar goal)
      if !proof.hasMVar && !proof.hasFVar then
        ref.modify (·.insert target proof)

meta def mkUnivSafeStmt (ctx judg phrase : Expr) : Expr :=
  let envSpace := mkApp (mkConst ``RePPL.Ch.Meaning.Space.Types.environment) ctx
  let carrier := Expr.proj ``Probability.QuasiBorel.Space 0 envSpace
  let univ := mkApp (mkConst ``Probability.Measure.Set.univ [Level.zero]) carrier
  mkApp4 (mkConst ``RePPL.Ch.Meaning.Safe) ctx judg phrase univ

end RePPL.Inference.Memo.Compile

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
