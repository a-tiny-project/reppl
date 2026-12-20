module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Replace
public meta import Lean.Meta.Reduce
public meta import RePPL.Ch.Syntax.Binding.Materialize.Cache
public import RePPL.Inference.Marginal.Frame
public import RePPL.Inference.Marginal.Frame.Close
public import RePPL.Inference.Marginal.Frame.Plain
public meta import RePPL.Inference.Marginal.Frame.Plain
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Marginal.Frame.Settle

open Lean Elab Tactic Meta
open RePPL.Inference.Marginal.Frame
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding

theorem rename_congr {context context' : Ctx} {judgment : Judgment}
    {first second : Phrase context judgment} (contextMap : Renaming context context')
    (same : first = second) :
    first.rename contextMap = second.rename contextMap :=
  congrArg (fun phrase => phrase.rename contextMap) same

theorem subst_congr {context context' : Ctx} {judgment : Judgment}
    {first second : Phrase context judgment} (substitution : Substitution context context')
    (same : first = second) :
    first.subst substitution = second.subst substitution :=
  congrArg (fun phrase => phrase.subst substitution) same

theorem pair_rename_congr {context context' : Ctx} {left right : Ty}
    {first : Val context left} {second : Val context right}
    (contextMap : Renaming context context')
    {first' : Val context' left} {second' : Val context' right}
    (hFirst : first.rename contextMap = first')
    (hSecond : second.rename contextMap = second') :
    (Phrase.pair first second).rename contextMap = Phrase.pair first' second' := by
  rw [← hFirst, ← hSecond]
  rfl

theorem projectFirst_rename_congr {context context' : Ctx} {left right : Ty}
    {inner : Val context (.product left right)} (contextMap : Renaming context context')
    {inner' : Val context' (.product left right)}
    (hInner : inner.rename contextMap = inner') :
    (Phrase.projectFirst inner).rename contextMap = Phrase.projectFirst inner' := by
  rw [← hInner]
  rfl

theorem projectSecond_rename_congr {context context' : Ctx} {left right : Ty}
    {inner : Val context (.product left right)} (contextMap : Renaming context context')
    {inner' : Val context' (.product left right)}
    (hInner : inner.rename contextMap = inner') :
    (Phrase.projectSecond inner).rename contextMap = Phrase.projectSecond inner' := by
  rw [← hInner]
  rfl

theorem pair_subst_congr {context context' : Ctx} {left right : Ty}
    {first : Val context left} {second : Val context right}
    (substitution : Substitution context context')
    {first' : Val context' left} {second' : Val context' right}
    (hFirst : first.subst substitution = first')
    (hSecond : second.subst substitution = second') :
    (Phrase.pair first second).subst substitution = Phrase.pair first' second' := by
  rw [← hFirst, ← hSecond]
  rfl

theorem projectFirst_subst_congr {context context' : Ctx} {left right : Ty}
    {inner : Val context (.product left right)} (substitution : Substitution context context')
    {inner' : Val context' (.product left right)}
    (hInner : inner.subst substitution = inner') :
    (Phrase.projectFirst inner).subst substitution = Phrase.projectFirst inner' := by
  rw [← hInner]
  rfl

theorem projectSecond_subst_congr {context context' : Ctx} {left right : Ty}
    {inner : Val context (.product left right)} (substitution : Substitution context context')
    {inner' : Val context' (.product left right)}
    (hInner : inner.subst substitution = inner') :
    (Phrase.projectSecond inner).subst substitution = Phrase.projectSecond inner' := by
  rw [← hInner]
  rfl

/-- A phrase brought to constructors by the materialiser, with the frame
layer's definitions unfolded and named callees kept, and the materialiser's
proof that it equals the phrase. Nothing where the phrase stays: it is not
determined, the materialiser does not read it, or it is already so written. -/
meta def ready? (value : Expr) : MetaM (Option (Expr × Expr)) := do
  let value ← instantiateMVars value
  if value.hasMVar || value.hasLooseBVars then return none
  try
    let (ready, proof) ← RePPL.Ch.Syntax.Binding.Materialize.Cache.certified value
      { unfoldNamespaces := Plain.frameNamespaces }
    if ready == value then return none
    return some (ready, proof)
  catch _ => return none

/-- A phrase brought to constructors (`ready?`), or the phrase where it stays. -/
meta def ready (value : Expr) : MetaM Expr := do
  return ((← ready? value).map (·.1)).getD (← instantiateMVars value)

/-- A term rewritten and the proof that the term as it was equals it, or
nothing where the term stays. -/
abbrev Rewritten := Option (Expr × Expr)

/-- Hook allowing higher layers (such as Gaussian-network `placeAt` / `entryOf`)
to keep domain-specific phrase heads folded across `settle_frame` renamings,
substitutions, and type-context normalization without unfolding them into raw
core ASTs. -/
meta structure FoldedHandler where
  head : Name
  normalize : (Expr → MetaM Expr) → (Expr → MetaM Expr) → Expr → MetaM Expr
  onValue : Expr → MetaM Rewritten
  onRename : (srcCtx tgtCtx judgment inner contextMap : Expr) → MetaM Rewritten
  onSubst : (srcCtx tgtCtx judgment inner substitution : Expr) → MetaM Rewritten
  onSubstRename : (srcCtx tgtCtx judgment inner contextMap : Expr) → MetaM Rewritten :=
    fun _ _ _ _ _ => pure none
  onSubstComp : (srcCtx tgtCtx judgment inner substitution : Expr) → MetaM Rewritten :=
    fun _ _ _ _ _ => pure none

meta initialize foldedHandlers : IO.Ref (Std.HashMap Name FoldedHandler) ← IO.mkRef {}

meta def registerFoldedHandler (handler : FoldedHandler) : IO Unit :=
  foldedHandlers.modify fun m => m.insert handler.head handler

meta partial def reduceVar (v : Expr) : MetaM Expr := do
  let v ← whnf v
  match v.getAppFnArgs with
  | (``Var.head, #[ctx, ty]) => return mkApp2 v.getAppFn ctx ty
  | (``Var.tail, #[ctx, ty, bound, rest]) =>
      return mkApp4 v.getAppFn ctx ty bound (← reduceVar rest)
  | _ => return v

private meta def isCorePhraseHead (name : Name) : Bool :=
  name == ``Phrase.var || name == ``Phrase.unit ||
  name == ``Phrase.pair || name == ``Phrase.projectFirst || name == ``Phrase.projectSecond ||
  name == ``Phrase.rename || name == ``Phrase.subst ||
  name == ``Phrase.literal || name == ``Phrase.unary || name == ``Phrase.binary ||
  name == ``Phrase.inl || name == ``Phrase.inr || name == ``Phrase.lam || name == ``Phrase.app ||
  name == ``Phrase.listNil || name == ``Phrase.listCons

private meta def shouldUnfoldToPhrase (name : Name) : MetaM Bool := do
  if name == ``Phrase.weaken || name == ``Phrase.instantiate ||
     Plain.frameNamespaces.any (·.isPrefixOf name) ||
     (`RePPL.Ch.Syntax.Binding).isPrefixOf name ||
     (`RePPL.Ch.Syntax.Core).isPrefixOf name then
    return true
  return (← getProjectionFnInfo? name).isSome

meta partial def unfoldToPhrase (handlers : Std.HashMap Name FoldedHandler) : Nat → Expr → MetaM Expr
  | 0, e => return e
  | fuel + 1, e => do
      let e ← whnfCore e
      match e.getAppFn with
      | .const name _ =>
          if isCorePhraseHead name || handlers.contains name then return e
          else if ← shouldUnfoldToPhrase name then
            match ← unfoldDefinition? e with
            | some e' => unfoldToPhrase handlers fuel e'
            | none => return e
          else return e
      | _ => return e

private structure SettleCache where
  readyCache : Std.HashMap Expr Rewritten := {}
  reduceCache : Std.HashMap Expr Expr := {}
  tyCache : Std.HashMap Expr Expr := {}
  ctxCache : Std.HashMap Expr Expr := {}

private abbrev SettleM := StateRefT SettleCache MetaM

private meta partial def needsMaterializeAux (env : Environment) (e : Expr)
    (seen : Std.HashSet UInt64) : Bool × Std.HashSet UInt64 :=
  if seen.contains e.data then (false, seen)
  else
    let seen := seen.insert e.data
    match e with
    | .letE .. | .proj .. | .mvar .. => (true, seen)
    | .mdata _ b => needsMaterializeAux env b seen
    | .lam _ t b _ | .forallE _ t b _ =>
        let (nt, seen) := needsMaterializeAux env t seen
        if nt then (true, seen) else needsMaterializeAux env b seen
    | .app f a =>
        let fn := e.getAppFn
        match fn with
        | .lam .. | .letE .. | .proj .. | .mdata .. => (true, seen)
        | _ =>
            let (nf, seen) := needsMaterializeAux env f seen
            if nf then (true, seen) else needsMaterializeAux env a seen
    | .const n _ =>
        if n == ``RePPL.Ch.Syntax.Core.Phrase.subst ||
           n == ``RePPL.Ch.Syntax.Core.Phrase.rename ||
           n == ``RePPL.Ch.Syntax.Core.Phrase.weaken ||
           n == ``RePPL.Ch.Syntax.Core.Phrase.instantiate ||
           n == ``ite || n == ``dite ||
           Plain.frameNamespaces.any (·.isPrefixOf n) ||
           (`RePPL.Ch.Syntax.Binding).isPrefixOf n ||
           env.isProjectionFn n then
          (true, seen)
        else if env.isConstructor n then (false, seen)
        else if (`RePPL.Ch.Syntax.Core).isPrefixOf n then
          match env.find? n with
          | some info =>
              if info.hasValue then (true, seen) else (false, seen)
          | none => (false, seen)
        else
          match env.find? n with
          | some (.defnInfo info) =>
              if info.type.isForall && e.getAppNumArgs > 0 then (true, seen) else (false, seen)
          | _ => (false, seen)
    | _ => (false, seen)

private meta def needsMaterialize? (e : Expr) : MetaM Bool := do
  return (needsMaterializeAux (← getEnv) e {}).1

private meta partial def normTyCached (e : Expr) : SettleM Expr := do
  if let some cached := (← get).tyCache[e]? then return cached
  let orig := e
  let e ← whnfCore e
  let res ← match e.getAppFn with
    | .const name _ =>
        if name == ``Ty.real || name == ``Ty.unit || name == ``Ty.list ||
           name == ``Ty.nat || name == ``Ty.bool || name == ``Ty.atom || name == ``Ty.data then
          pure e
        else if (name == ``Ty.product || name == ``Ty.sum || name == ``Ty.arrow) &&
            e.getAppNumArgs == 2 then
          pure (mkApp2 e.getAppFn (← normTyCached (e.getArg! 0)) (← normTyCached (e.getArg! 1)))
        else if e.isConst then
          match ← unfoldDefinition? e with
          | some e' =>
              let e'' ← whnfCore e'
              if e''.isAppOf ``Ty.list then pure e
              else normTyCached e''
          | none => pure e
        else
          match ← unfoldDefinition? e with
          | some e' => normTyCached e'
          | none =>
              let e' ← whnf e
              if e' == e then pure e else normTyCached e'
    | _ => pure e
  modify fun s => { s with tyCache := s.tyCache.insert orig res }
  return res

private meta partial def normCtxCached (e : Expr) : SettleM Expr := do
  if let some cached := (← get).ctxCache[e]? then return cached
  let orig := e
  let e ← whnf e
  let res ← match e.getAppFnArgs with
    | (``List.nil, #[α]) => pure (mkApp e.getAppFn α)
    | (``List.cons, #[α, head, tail]) =>
        pure (mkApp3 e.getAppFn α (← normTyCached head) (← normCtxCached tail))
    | _ => pure e
  modify fun s => { s with ctxCache := s.ctxCache.insert orig res }
  return res

private meta partial def normVarCtx (v : Expr) : SettleM Expr := do
  match v.getAppFnArgs with
  | (``Var.head, #[ctx, ty]) =>
      return mkApp2 v.getAppFn (← normCtxCached ctx) (← normTyCached ty)
  | (``Var.tail, #[ctx, ty, bound, rest]) =>
      return mkApp4 v.getAppFn (← normCtxCached ctx) (← normTyCached ty) (← normTyCached bound)
        (← normVarCtx rest)
  | _ => return v

private meta partial def normSuffixCtx (s : Expr) : SettleM Expr := do
  match s.getAppFnArgs with
  | (``Suffix.refl, #[ctx]) =>
      return mkApp s.getAppFn (← normCtxCached ctx)
  | (``Suffix.cons, #[ty, ctx1, ctx2, rest]) =>
      return mkApp4 s.getAppFn (← normTyCached ty) (← normCtxCached ctx1)
        (← normCtxCached ctx2) (← normSuffixCtx rest)
  | _ => return s

private meta partial def normPhraseCtx (handlers : Std.HashMap Name FoldedHandler) (p : Expr) :
    SettleM Expr := do
  if let .const name _ := p.getAppFn then
    if let some handler := handlers[name]? then
      let cache ← get
      let (res, cache') ← (do
        let ctxFn : Expr → MetaM Expr := fun c => return (← (normCtxCached c).run cache).1
        let varFn : Expr → MetaM Expr := fun v => return (← (normVarCtx v).run cache).1
        return (← handler.normalize ctxFn varFn p, cache))
      set cache'
      return res
  match p.getAppFnArgs with
  | (``Phrase.var, #[ctx, ty, v]) =>
      return mkApp3 p.getAppFn (← normCtxCached ctx) (← normTyCached ty) (← normVarCtx v)
  | (``Phrase.unit, #[ctx]) =>
      return mkApp p.getAppFn (← normCtxCached ctx)
  | (``Phrase.pair, #[ctx, left, right, first, second]) =>
      return mkApp5 p.getAppFn (← normCtxCached ctx) (← normTyCached left) (← normTyCached right)
        (← normPhraseCtx handlers first) (← normPhraseCtx handlers second)
  | (``Phrase.projectFirst, #[ctx, left, right, inner]) =>
      return mkApp4 p.getAppFn (← normCtxCached ctx) (← normTyCached left) (← normTyCached right)
        (← normPhraseCtx handlers inner)
  | (``Phrase.projectSecond, #[ctx, left, right, inner]) =>
      return mkApp4 p.getAppFn (← normCtxCached ctx) (← normTyCached left) (← normTyCached right)
        (← normPhraseCtx handlers inner)
  | _ => return p

/-- `function argument` where either part may have been rewritten: the
application as it was, and its rewriting by congruence. -/
meta def applied (function : Expr) (functionChange : Rewritten) (argument : Expr)
    (argumentChange : Rewritten) : MetaM (Expr × Rewritten) := do
  let raw := mkApp function argument
  match functionChange, argumentChange with
  | none, none => return (raw, none)
  | none, some (argument', proof) =>
      return (raw, some (mkApp function argument', ← mkCongrArg function proof))
  | some (function', proof), none =>
      return (raw, some (mkApp function' argument, ← mkCongrFun proof argument))
  | some (function', functionProof), some (argument', proof) =>
      return (raw, some (mkApp function' argument', ← mkCongr functionProof proof))

private meta partial def readyValueAux (handlers : Std.HashMap Name FoldedHandler) :
    Nat → Expr → SettleM Rewritten
  | 0, _ => return none
  | fuel + 1, origValue => do
      let origValue ← instantiateMVars origValue
      if let some cached := (← get).readyCache[origValue]? then
        return cached
      if origValue.hasMVar || origValue.hasLooseBVars then
        modify fun s => { s with readyCache := s.readyCache.insert origValue none }
        return none
      let value ← unfoldToPhrase handlers 64 origValue
      let wrap (res : Rewritten) : SettleM Rewritten := do
        let out ← if value == origValue then
          pure res
        else
          match res with
          | some (final, hFinal) =>
              pure <| some (final, ← mkExpectedTypeHint hFinal (← mkEq origValue final))
          | none =>
              pure <| some (value, ← mkExpectedTypeHint (← mkEqRefl value) (← mkEq origValue value))
        modify fun s => { s with readyCache := s.readyCache.insert origValue out }
        return out
      if let .const name _ := value.getAppFn then
        if let some handler := handlers[name]? then
          return ← wrap (← handler.onValue value)
      let step : Rewritten ← match value.getAppFnArgs with
        | (``Phrase.unit, _) => pure none
        | (``Phrase.var, #[ctx, ty, v]) =>
            let v' ← reduceVar v
            if v' == v then pure none
            else
              let rewritten := mkApp3 value.getAppFn ctx ty v'
              pure <| some (rewritten, ← mkExpectedTypeHint (← mkEqRefl rewritten) (← mkEq value rewritten))
        | (``Phrase.pair, #[ctx, left, right, first, second]) =>
            let fChange ← readyValueAux handlers fuel first
            let sChange ← readyValueAux handlers fuel second
            let (p1, c1) ← applied (mkApp3 value.getAppFn ctx left right) none first fChange
            let (_, c2) ← applied p1 c1 second sChange
            pure c2
        | (``Phrase.projectFirst, #[ctx, left, right, inner]) =>
            let iChange ← readyValueAux handlers fuel inner
            let (_, c) ← applied (mkApp3 value.getAppFn ctx left right) none inner iChange
            pure c
        | (``Phrase.projectSecond, #[ctx, left, right, inner]) =>
            let iChange ← readyValueAux handlers fuel inner
            let (_, c) ← applied (mkApp3 value.getAppFn ctx left right) none inner iChange
            pure c
        | (``Phrase.rename, #[srcCtx, judgment, inner, tgtCtx, contextMap]) =>
            let innerChange ← readyValueAux handlers fuel inner
            let (base, hBase?) := match innerChange with
              | some (inner', hInner) => (inner', some hInner)
              | none => (inner, none)
            let chain (res : Expr × Expr) : MetaM Rewritten := do
              match hBase? with
              | none => return some res
              | some hInner =>
                  let h1 := mkAppN (mkConst ``rename_congr)
                    #[srcCtx, tgtCtx, judgment, inner, base, contextMap, hInner]
                  return some (res.1, ← mkEqTrans h1 res.2)
            let lhs := mkApp5 value.getAppFn srcCtx judgment base tgtCtx contextMap
            let handled? ← do
              if let .const name _ := base.getAppFn then
                if let some handler := handlers[name]? then
                  if let some res ← handler.onRename srcCtx tgtCtx judgment base contextMap then
                    pure (some (← chain res))
                  else
                    match hBase? with
                    | some _ => pure (some (some (lhs, ← mkEqRefl lhs)))
                    | none => pure (some none)
                else pure none
              else pure none
            match handled? with
            | some out => pure out
            | none =>
                match base.getAppFnArgs with
                | (``Phrase.unit, _) =>
                    let rewritten := mkApp (mkConst ``Phrase.unit) tgtCtx
                    let eq ← mkExpectedTypeHint (← mkEqRefl rewritten) (← mkEq lhs rewritten)
                    chain (rewritten, eq)
                | (``Phrase.var, #[_, ty, v]) =>
                    let mapped ← reduceVar (mkApp2 contextMap ty v)
                    let rewritten := mkApp3 (mkConst ``Phrase.var) tgtCtx ty mapped
                    let eq ← mkExpectedTypeHint (← mkEqRefl rewritten) (← mkEq lhs rewritten)
                    chain (rewritten, eq)
                | (``Phrase.subst, #[_, _, callee, _, _]) =>
                    let substHandled? ← do
                      if let .const name _ := callee.getAppFn then
                        if let some handler := handlers[name]? then
                          if let some res ← handler.onSubstRename srcCtx tgtCtx judgment base contextMap then
                            pure (some (← chain res))
                          else pure none
                        else pure none
                      else pure none
                    match substHandled? with
                    | some out => pure out
                    | none =>
                        match hBase? with
                        | some _ =>
                            match ← ready? lhs with
                            | some res => chain res
                            | none => chain (lhs, ← mkEqRefl lhs)
                        | none => ready? value
                | (``Phrase.pair, #[pCtx, left, right, a, b]) =>
                    let aRen := mkApp5 value.getAppFn pCtx (mkApp (mkConst ``Judgment.val) left) a tgtCtx contextMap
                    let bRen := mkApp5 value.getAppFn pCtx (mkApp (mkConst ``Judgment.val) right) b tgtCtx contextMap
                    let (a', hA) ← match ← readyValueAux handlers fuel aRen with
                      | some p => pure p
                      | none => pure (aRen, ← mkEqRefl aRen)
                    let (b', hB) ← match ← readyValueAux handlers fuel bRen with
                      | some p => pure p
                      | none => pure (bRen, ← mkEqRefl bRen)
                    let rewritten := mkAppN (mkConst ``Phrase.pair) #[tgtCtx, left, right, a', b']
                    let eq := mkAppN (mkConst ``pair_rename_congr)
                      #[pCtx, tgtCtx, left, right, a, b, contextMap, a', b', hA, hB]
                    chain (rewritten, eq)
                | (``Phrase.projectFirst, #[pCtx, left, right, c]) =>
                    let pairTy := mkApp2 (mkConst ``Ty.product) left right
                    let cRen := mkApp5 value.getAppFn pCtx (mkApp (mkConst ``Judgment.val) pairTy) c tgtCtx contextMap
                    let (c', hC) ← match ← readyValueAux handlers fuel cRen with
                      | some p => pure p
                      | none => pure (cRen, ← mkEqRefl cRen)
                    let rewritten := mkAppN (mkConst ``Phrase.projectFirst) #[tgtCtx, left, right, c']
                    let eq := mkAppN (mkConst ``projectFirst_rename_congr)
                      #[pCtx, tgtCtx, left, right, c, contextMap, c', hC]
                    chain (rewritten, eq)
                | (``Phrase.projectSecond, #[pCtx, left, right, c]) =>
                    let pairTy := mkApp2 (mkConst ``Ty.product) left right
                    let cRen := mkApp5 value.getAppFn pCtx (mkApp (mkConst ``Judgment.val) pairTy) c tgtCtx contextMap
                    let (c', hC) ← match ← readyValueAux handlers fuel cRen with
                      | some p => pure p
                      | none => pure (cRen, ← mkEqRefl cRen)
                    let rewritten := mkAppN (mkConst ``Phrase.projectSecond) #[tgtCtx, left, right, c']
                    let eq := mkAppN (mkConst ``projectSecond_rename_congr)
                      #[pCtx, tgtCtx, left, right, c, contextMap, c', hC]
                    chain (rewritten, eq)
                | _ =>
                    match hBase? with
                    | some _ =>
                        match ← ready? lhs with
                        | some res => chain res
                        | none => chain (lhs, ← mkEqRefl lhs)
                    | none => ready? value
        | (``Phrase.subst, #[srcCtx, judgment, inner, tgtCtx, substitution]) =>
            let innerChange ← readyValueAux handlers fuel inner
            let (base, hBase?) := match innerChange with
              | some (inner', hInner) => (inner', some hInner)
              | none => (inner, none)
            let chain (res : Expr × Expr) : MetaM Rewritten := do
              match hBase? with
              | none => return some res
              | some hInner =>
                  let h1 := mkAppN (mkConst ``subst_congr)
                    #[srcCtx, tgtCtx, judgment, inner, base, substitution, hInner]
                  return some (res.1, ← mkEqTrans h1 res.2)
            let lhs := mkApp5 value.getAppFn srcCtx judgment base tgtCtx substitution
            let handled? ← do
              if let .const name _ := base.getAppFn then
                if let some handler := handlers[name]? then
                  if let some res ← handler.onSubst srcCtx tgtCtx judgment base substitution then
                    pure (some (← chain res))
                  else
                    match hBase? with
                    | some _ => pure (some (some (lhs, ← mkEqRefl lhs)))
                    | none => pure (some none)
                else pure none
              else pure none
            match handled? with
            | some out => pure out
            | none =>
                match base.getAppFnArgs with
                | (``Phrase.unit, _) =>
                    let rewritten := mkApp (mkConst ``Phrase.unit) tgtCtx
                    let eq ← mkExpectedTypeHint (← mkEqRefl rewritten) (← mkEq lhs rewritten)
                    chain (rewritten, eq)
                | (``Phrase.var, #[_, ty, v]) =>
                    let reduced ← unfoldToPhrase handlers 64 (mkApp2 substitution ty v)
                    match ← readyValueAux handlers fuel reduced with
                    | some (final, hFinal) =>
                        let eq ← mkExpectedTypeHint hFinal (← mkEq lhs final)
                        chain (final, eq)
                    | none =>
                        let eq ← mkExpectedTypeHint (← mkEqRefl reduced) (← mkEq lhs reduced)
                        chain (reduced, eq)
                | (``Phrase.subst, #[_, _, callee, _, _]) =>
                    let substHandled? ← do
                      if let .const name _ := callee.getAppFn then
                        if let some handler := handlers[name]? then
                          if let some res ← handler.onSubstComp srcCtx tgtCtx judgment base substitution then
                            pure (some (← chain res))
                          else pure none
                        else pure none
                      else pure none
                    match substHandled? with
                    | some out => pure out
                    | none =>
                        match hBase? with
                        | some _ =>
                            match ← ready? lhs with
                            | some res => chain res
                            | none => chain (lhs, ← mkEqRefl lhs)
                        | none => ready? value
                | (``Phrase.projectFirst, #[pCtx, left, right, c]) =>
                    let pairTy := mkApp2 (mkConst ``Ty.product) left right
                    let cSub := mkApp5 value.getAppFn pCtx (mkApp (mkConst ``Judgment.val) pairTy) c tgtCtx substitution
                    let (c', hC) ← match ← readyValueAux handlers fuel cSub with
                      | some p => pure p
                      | none => pure (cSub, ← mkEqRefl cSub)
                    let rewritten := mkAppN (mkConst ``Phrase.projectFirst) #[tgtCtx, left, right, c']
                    let eq := mkAppN (mkConst ``projectFirst_subst_congr)
                      #[pCtx, tgtCtx, left, right, c, substitution, c', hC]
                    chain (rewritten, eq)
                | (``Phrase.projectSecond, #[pCtx, left, right, c]) =>
                    let pairTy := mkApp2 (mkConst ``Ty.product) left right
                    let cSub := mkApp5 value.getAppFn pCtx (mkApp (mkConst ``Judgment.val) pairTy) c tgtCtx substitution
                    let (c', hC) ← match ← readyValueAux handlers fuel cSub with
                      | some p => pure p
                      | none => pure (cSub, ← mkEqRefl cSub)
                    let rewritten := mkAppN (mkConst ``Phrase.projectSecond) #[tgtCtx, left, right, c']
                    let eq := mkAppN (mkConst ``projectSecond_subst_congr)
                      #[pCtx, tgtCtx, left, right, c, substitution, c', hC]
                    chain (rewritten, eq)
                | (``Phrase.pair, #[pCtx, left, right, a, b]) =>
                    let aSub := mkApp5 value.getAppFn pCtx (mkApp (mkConst ``Judgment.val) left) a tgtCtx substitution
                    let bSub := mkApp5 value.getAppFn pCtx (mkApp (mkConst ``Judgment.val) right) b tgtCtx substitution
                    let (a', hA) ← match ← readyValueAux handlers fuel aSub with
                      | some p => pure p
                      | none => pure (aSub, ← mkEqRefl aSub)
                    let (b', hB) ← match ← readyValueAux handlers fuel bSub with
                      | some p => pure p
                      | none => pure (bSub, ← mkEqRefl bSub)
                    let rewritten := mkAppN (mkConst ``Phrase.pair) #[tgtCtx, left, right, a', b']
                    let eq := mkAppN (mkConst ``pair_subst_congr)
                      #[pCtx, tgtCtx, left, right, a, b, substitution, a', b', hA, hB]
                    chain (rewritten, eq)
                | _ =>
                    match hBase? with
                    | some _ =>
                        match ← ready? lhs with
                        | some res => chain res
                        | none => chain (lhs, ← mkEqRefl lhs)
                    | none => ready? value
        | _ =>
            if ← needsMaterialize? value then ready? value else pure none
      wrap step

private meta def readyCached? (handlers : Std.HashMap Name FoldedHandler) (value : Expr) :
    SettleM Rewritten :=
  readyValueAux handlers 32 value

private meta def readyCellCached (handlers : Std.HashMap Name FoldedHandler) (cell : Expr) :
    SettleM (Expr × Rewritten) := do
  let cell ← whnf cell
  unless cell.isAppOfArity ``Cell.mk 8 do return (cell, none)
  let arguments := cell.getAppArgs
  let (placed, placedChange) ← applied (mkAppN cell.getAppFn arguments[0:6]) none
    arguments[6]! (← readyCached? handlers arguments[6]!)
  applied placed placedChange arguments[7]! (← readyCached? handlers arguments[7]!)

private meta partial def readyCellsCached (handlers : Std.HashMap Name FoldedHandler) (cells : Expr) :
    SettleM (Expr × Rewritten) := do
  let cells ← whnf cells
  match cells.getAppFnArgs with
  | (``Cells.cons, #[residual, value, latents, cell, rest]) =>
      let (cell, cellChange) ← readyCellCached handlers cell
      let (rest, restChange) ← readyCellsCached handlers rest
      let (headed, headedChange) ←
        applied (mkAppN cells.getAppFn #[residual, value, latents]) none cell cellChange
      applied headed headedChange rest restChange
  | _ => return (cells, none)

private meta partial def readyReadsCached (handlers : Std.HashMap Name FoldedHandler) (reads : Expr) :
    SettleM (Expr × Rewritten) := do
  let reads ← whnf reads
  match reads.getAppFnArgs with
  | (``Reads.cons, #[residual, latents, type, source, value, rest]) =>
      let (headed, headedChange) ←
        applied (mkAppN reads.getAppFn #[residual, latents, type, source]) none value
          (← readyCached? handlers value)
      let (rest, restChange) ← readyReadsCached handlers rest
      applied headed headedChange rest restChange
  | _ => return (reads, none)

private meta def literalCellCached (handlers : Std.HashMap Name FoldedHandler) (cell : Expr) :
    SettleM Expr := do
  unless cell.isAppOfArity ``Cell.mk 8 do return cell
  let arguments := cell.getAppArgs
  return mkAppN cell.getAppFn #[← normCtxCached arguments[0]!, ← normCtxCached arguments[1]!,
    ← normTyCached arguments[2]!, ← normTyCached arguments[3]!, arguments[4]!,
    ← normTyCached arguments[5]!, ← normPhraseCtx handlers arguments[6]!,
    ← normPhraseCtx handlers arguments[7]!]

private meta partial def literalCellsCached (handlers : Std.HashMap Name FoldedHandler) (cells : Expr) :
    SettleM Expr := do
  match cells.getAppFnArgs with
  | (``Cells.cons, #[residual, value, latents, cell, rest]) =>
      return mkAppN cells.getAppFn #[← normCtxCached residual, ← normTyCached value,
        ← normCtxCached latents, ← literalCellCached handlers cell,
        ← literalCellsCached handlers rest]
  | (``Cells.nil, #[residual]) =>
      return mkApp cells.getAppFn (← normCtxCached residual)
  | _ => return cells

private meta partial def literalReadsCached (handlers : Std.HashMap Name FoldedHandler) (reads : Expr) :
    SettleM Expr := do
  match reads.getAppFnArgs with
  | (``Reads.cons, #[residual, latents, type, source, value, rest]) =>
      return mkAppN reads.getAppFn #[← normCtxCached residual, ← normCtxCached latents,
        ← normTyCached type, ← normCtxCached source, ← normPhraseCtx handlers value,
        ← literalReadsCached handlers rest]
  | (``Reads.nil, #[residual, latents]) =>
      return mkApp2 reads.getAppFn (← normCtxCached residual) (← normCtxCached latents)
  | (``Reads.same, #[residual, latents, source, suffix]) =>
      return mkApp4 reads.getAppFn (← normCtxCached residual) (← normCtxCached latents)
        (← normCtxCached source) (← normSuffixCtx suffix)
  | _ => return reads

/-- **The frame's normal form.** Rewrite a judgment's frame to a literal:
`Frame.mk` at a literal list of latents, cells by `Cells.cons` and `Cell.mk`
with their types evaluated and their place and statistic settled, reads by
`Reads.cons` with each value settled. Folded heads registered via
`registerFoldedHandler` stay folded across renamings, substitutions, and
context normalization. A cell's family stays as written. A goal that is not a
judgment, or whose frame is not determined, is returned unchanged. -/
meta def settle (goal : MVarId) : MetaM MVarId := goal.withContext do
  if ← goal.isAssigned then return goal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``J 14 do return goal
  let origFrame := target.getArg! 10
  let frame ← whnf origFrame
  unless frame.isAppOfArity ``Frame.mk 5 do return goal
  let handlers ← foldedHandlers.get
  let arguments := frame.getAppArgs
  let ((cells, cellsChange), cache) ← (readyCellsCached handlers arguments[3]!).run {}
  let ((reads, readsChange), cache) ← (readyReadsCached handlers arguments[4]!).run cache
  let (celled, celledChange) ← applied (mkAppN frame.getAppFn arguments[0:3]) none cells cellsChange
  let (exposed, change) ← applied celled celledChange reads readsChange
  let judged (frame : Expr) := mkAppN target.getAppFn (target.getAppArgs.set! 10 frame)
  let mut goal ← if exposed == origFrame then pure goal else goal.replaceTargetDefEq (judged exposed)
  let mut frame := exposed
  if let some (rewritten, proof) := change then
    let motive ← withLocalDeclD `frame (← inferType exposed) fun slot =>
      mkLambdaFVars #[slot] (judged slot)
    let next ← mkFreshExprSyntheticOpaqueMVar (judged rewritten) (← goal.getTag)
    goal.assign (← mkEqMPR (← mkCongrArg motive proof) next)
    goal := next.mvarId!
    frame := rewritten
  let arguments := frame.getAppArgs
  let (literal, _) ← (do
    return mkAppN frame.getAppFn #[← normCtxCached arguments[0]!, ← normCtxCached arguments[1]!,
      ← normCtxCached arguments[2]!, ← literalCellsCached handlers arguments[3]!,
      ← literalReadsCached handlers arguments[4]!]).run cache
  if literal == frame then
    return goal
  goal.replaceTargetDefEq (judged literal)

/-- Assign the return type metavariable of a judgment before `J.returned` so
`Cells.packTy` is normalized to a literal product type instead of embedding the
previous `Frame` into subsequent residual contexts `Δ`. -/
meta def pinReturnedType : TacticM Unit := do
  let goal ← getMainGoal
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``J 14 do return
  let retTyMVar := target.getArg! 5
  unless retTyMVar.isMVar do return
  let frame ← whnf (target.getArg! 10)
  unless frame.isAppOfArity ``Frame.mk 5 do return
  let cells := frame.getArg! 3
  let residualBase := target.getArg! 9
  let front ← mkAppM ``Close.localFront #[residualBase]
  let unitFront ← mkAppM ``List.cons #[mkConst ``Ty.unit, front]
  let tup ← mkAppM ``Close.tupleTy #[unitFront]
  let packed ← mkAppM ``Cells.packTy #[cells, tup]
  let lit ← (normTyCached packed).run' {}
  unless ← withAssignableSyntheticOpaque (isDefEq retTyMVar lit) do
    throwError "pin_returned_type: failed to assign return type{indentExpr lit}"

/-- `settle_frame` brings the main goal's frame to its normal form (`settle`). -/
syntax (name := settleFrame) "settle_frame" : tactic

@[tactic settleFrame] meta def evalSettleFrame : Tactic := fun _ => do
  replaceMainGoal [← settle (← getMainGoal)]

/-- `pin_returned_type` evaluates and assigns a judgment's return type metavariable
before `apply J.returned`. -/
syntax (name := pinReturnedTypeTactic) "pin_returned_type" : tactic

@[tactic pinReturnedTypeTactic] meta def evalPinReturnedType : Tactic := fun _ =>
  pinReturnedType

end RePPL.Inference.Marginal.Frame.Settle

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
