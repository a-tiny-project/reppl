module

public import RePPL.Ch.Meaning.Memo.Translate.Certificate
public import RePPL.Ch.Syntax.Binding.Materialize.Cache
public meta import RePPL.Ch.Syntax.Binding.Materialize.Cache
public import RePPL.Ch.Cps.Promote
public meta import RePPL.Ch.Cps.Promote
public meta import RePPL.Ch.Surface.Strengthen
public meta import Lean.Meta.Tactic.Replace
public meta import Lean.Elab.Tactic.Basic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

initialize registerTraceClass `RePPL.memo.compile

meta initialize holeEvalCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap ExprStructEq Expr)) ←
  RePPL.Meta.Invocation.Cache.new

meta initialize tablePosCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap ExprStructEq Nat)) ←
  RePPL.Meta.Invocation.Cache.new

meta initialize rankReplCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap ExprStructEq (Array (Nat × Expr)))) ←
  RePPL.Meta.Invocation.Cache.new

/-- Evaluate a hole to its head constructor, memoized across the invocation. -/
meta def evalHole (hole : Expr) : MetaM Expr := do
  let stripped := hole.consumeMData
  if stripped.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.here ||
      stripped.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.there ||
      stripped.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.reading ||
      stripped.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain ||
      stripped.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.extra then
    return stripped
  let ref ← holeEvalCache.current (IO.mkRef {})
  let key : ExprStructEq := ⟨stripped⟩
  if let some cached := (← ref.get).find? key then return cached
  let res := (← evaluate stripped).consumeMData
  ref.modify (·.insert key res)
  return res

/-- The table's position in a hole's source context: one per binder above it. -/
meta partial def tablePosition (hole : Expr) : MetaM Nat := do
  let ref ← tablePosCache.current (IO.mkRef {})
  let key : ExprStructEq := ⟨hole⟩
  if let some cached := (← ref.get).find? key then return cached
  let hole ← evalHole hole
  let res ←
    if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.here then pure 0
    else if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.extra then
      tablePosition hole.appArg!
    else if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.there ||
        hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.reading ||
        hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain then
      pure ((← tablePosition hole.appArg!) + 1)
    else
      throwError "memo: the hole is not a chain of binders over the table{indentExpr hole}"
  ref.modify (·.insert key res)
  return res

/-- The binders above the table whose types change in the target, each as
`(depth, targetType)`. -/
meta partial def rankReplacements (hole : Expr) (depth : Nat := 0) : MetaM (Array (Nat × Expr)) := do
  if depth == 0 then
    let ref ← rankReplCache.current (IO.mkRef {})
    let key : ExprStructEq := ⟨hole⟩
    if let some cached := (← ref.get).find? key then return cached
    let res ← rankReplacementsCore hole 0
    ref.modify (·.insert key res)
    return res
  rankReplacementsCore hole depth
where
  rankReplacementsCore (hole : Expr) (depth : Nat) : MetaM (Array (Nat × Expr)) := do
    let hole ← evalHole hole
    if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.here then return #[]
    if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.there then
      return ← rankReplacementsCore hole.appArg! (depth + 1)
    if hole.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.reading 9 then
      let args := hole.getAppArgs
      return #[(depth, args[5]!)] ++ (← rankReplacementsCore args[8]! (depth + 1))
    if hole.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain 7 then
      let args := hole.getAppArgs
      let store ← whnfR (← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Carried.store #[args[0]!])
      let targetTy ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.RankAgainCarried
        #[store, args[4]!, args[5]!]
      return #[(depth, targetTy)] ++ (← rankReplacementsCore args[6]! (depth + 1))
    throwError "memo: the hole is not a chain of binders over the table{indentExpr hole}"

/-- Strengthen a phrase through `hole.drop`: drop the table and replace each
non-stable binder that the phrase omits by its store-carrying counterpart. -/
meta initialize strengthenCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap (ExprStructEq × ExprStructEq) (Option (Expr × Option Expr)))) ←
  RePPL.Meta.Invocation.Cache.new

meta initialize suffixWalkCache :
    RePPL.Meta.Invocation.Cache
      (IO.Ref (Lean.PersistentHashMap (Array ExprStructEq × Array Bool) (IO.Ref (Walk (Option Expr))))) ←
  RePPL.Meta.Invocation.Cache.new

/-- A term with its computed parts reduced by the kernel: each node of a
phrase, variable, context or type (with a declaration's field types), beneath
constructors only. A part that many nodes share, as a context is by every
phrase of it, is reduced once. -/
meta partial def normalizeAt (term : Expr) : StateRefT (Lean.PersistentHashMap Expr Expr) MetaM Expr := do
  if let some found := (← get).find? term then return found
  let reduced ← evaluate term
  let result ← (do
    let .const name _ := reduced.getAppFn | return reduced
    unless (← getEnv).isConstructor name do return reduced
    let mut arguments := #[]
    for argument in reduced.getAppArgs do
      let type ← whnfR (← inferType argument)
      let data := type.isAppOf ``RePPL.Ch.Syntax.Core.Phrase ||
        type.isAppOf ``RePPL.Ch.Syntax.Core.Var || type.isAppOf ``RePPL.Ch.Syntax.Core.Judgment ||
        type.isConstOf ``RePPL.Ch.Syntax.Type.Ty || type.isAppOf ``RePPL.Ch.Syntax.Type.Fields ||
        type.isAppOf ``RePPL.Ch.Syntax.Type.FieldList || type.isConstOf ``RePPL.Ch.Syntax.Type.Grade ||
        isContextType type
      arguments := arguments.push (← if data then normalizeAt argument else pure argument)
    return mkAppN reduced.getAppFn arguments)
  modify fun known => (known.insert term result).insert result result
  return result

/-- The normal forms a run has computed. A compile rewrites its program many
times, and each rewriting shares terms with the last. -/
meta initialize known : RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap Expr Expr)) ←
  RePPL.Meta.Invocation.Cache.new

meta def strengthenHoleCore (hole phrase : Expr) : MetaM (Option (Expr × Option Expr)) := do
  let ref ← strengthenCache.current (IO.mkRef {})
  let key : ExprStructEq × ExprStructEq := (⟨hole⟩, ⟨phrase⟩)
  if let some cached := (← ref.get).find? key then
    return cached
  let current ← contextTypes ((← whnfR (← inferType phrase)).getArg! 0)
  let tablePos ← tablePosition hole
  let replacements ← rankReplacements hole
  let runSuffixWalk (suffix : Array Expr) (drops : Array Bool) (targetPhrase : Expr) : MetaM (Option Expr) := do
    let plan := DropPlan.ofDrops suffix drops
    if !targetPhrase.hasExprMVar && !targetPhrase.hasFVar && !targetPhrase.hasLooseBVars &&
        !suffix.any (fun t => t.hasExprMVar || t.hasFVar || t.hasLooseBVars) then
      let wCacheRef ← suffixWalkCache.current (IO.mkRef {})
      let wKey := (suffix.map ExprStructEq.mk, drops)
      let wRef ← match (← wCacheRef.get).find? wKey with
        | some r => pure r
        | none =>
            let r ← IO.mkRef { pushes := true : Walk (Option Expr) }
            wCacheRef.modify (·.insert wKey r)
            pure r
      let (res, walk') ← (strengthenAt plan targetPhrase false).run (← wRef.get)
      wRef.set walk'
      return res
    (strengthenAt plan targetPhrase false).run' { pushes := true }
  let finish : MetaM (Option (Expr × Option Expr)) := do
    if replacements.isEmpty then
      let suffix := current.extract tablePos
      let mut drops := Array.replicate suffix.size false
      drops := drops.set! 0 true
      return (← runSuffixWalk suffix drops phrase).map fun kept => (kept, none)
    let mut minDepth := tablePos
    for (depth, _) in replacements do
      if depth < minDepth then minDepth := depth
    let suffix := current.extract minDepth
    let mut drops := Array.replicate suffix.size false
    drops := drops.set! (tablePos - minDepth) true
    for (depth, _) in replacements do
      let origIdx := if depth < tablePos then depth else depth + 1
      drops := drops.set! (origIdx - minDepth) true
    let some withoutAll ← runSuffixWalk suffix drops phrase | return none
    let mut erased := current.extract 0 minDepth
    for i in [0:suffix.size] do
      unless drops[i]! do
        erased := erased.push suffix[i]!
    let curNoTable := eraseAt current tablePos
    let mut replaced := curNoTable
    let mut isReplaced := Array.replicate curNoTable.size false
    for (depth, targetTy) in replacements do
      replaced := replaced.set! depth targetTy
      isReplaced := isReplaced.set! depth true
    let mut images := #[]
    for j in [0:curNoTable.size] do
      unless isReplaced[j]! do
        images := images.push j
    return some (← renameSyntax erased replaced images withoutAll, some withoutAll)
  if let some candidate ← (try finish catch _ => pure none) then
    ref.modify (·.insert key (some candidate))
    return some candidate
  ref.modify (·.insert key none)
  return none

meta def strengthenHole (hole phrase : Expr) : MetaM (Option Expr) :=
  return (← strengthenHoleCore hole phrase).map (·.1)

@[inherit_doc normalizeAt]
meta def normalize (term : Expr) : MetaM Expr := do
  let established ← known.current (IO.mkRef {})
  let (result, normal) ← (normalizeAt term).run (← established.get)
  established.set normal
  return result

/-- A phrase with its maps pushed in, by syntax (`literalSyntax`) where that
walk reads it, and by the kernel (`normalize`) where it does not. -/
meta def pushed (phrase : Expr) : MetaM Expr := do
  try literalSyntax phrase catch _ => normalize phrase

meta def confirmed (left right : Expr) : MetaM Bool := do
  unless left.hasFVar || right.hasFVar || (← isTracingEnabledFor `RePPL.memo.compile) do return true
  let environment ← getEnv
  ofExceptKernelException (Kernel.isDefEq environment (← getLCtx) left right)

meta def realizationConfig : RePPL.Ch.Syntax.Binding.Materialize.Config :=
  { unfoldNamespaces := #[`RePPL.Ch.Meaning.Memo.Translate]
    unfoldDecls := #[`RePPL.Ch.Meaning.Rewrite.total,
      `RePPL.Ch.Surface.Derived.Fold.seq,
      `RePPL.Ch.Syntax.Core.Code.seq,
      `RePPL.Ch.Syntax.Core.Code.stateBody,
      `RePPL.Ch.Syntax.Core.Code.stateTail,
      `RePPL.Ch.Syntax.Core.Code.stateLoop] }

meta def cpsMaterializeConfig : RePPL.Ch.Syntax.Binding.Materialize.Config :=
  { realizationConfig with
    unfoldNamespaces := #[`RePPL.Ch.Cps, `RePPL.Ch.Defun] ++ realizationConfig.unfoldNamespaces }

meta partial def hasCallOrSubst (e : Expr) : Bool :=
  let p := e.consumeMData
  if p.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.call ||
      p.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.subst then
    true
  else
    p.getAppArgs.any hasCallOrSubst

meta def isAtomicPhrase (e : Expr) : Bool :=
  let p := e.consumeMData
  p.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.var ||
    p.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.unit ||
    p.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.bool ||
    p.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.nat ||
    p.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.literal

meta def certifyRenameEq (raw expected : Expr) : MetaM Expr := do
  if isAtomicPhrase expected && !hasCallOrSubst expected then
    return ← mkExpectedTypeHint (← mkEqRefl expected) (← mkEq raw expected)
  let (ready, certEq) ←
    RePPL.Ch.Syntax.Binding.Materialize.Cache.certified raw realizationConfig
  if ready == expected then return certEq
  let (expReady, expEq) ←
    RePPL.Ch.Syntax.Binding.Materialize.Cache.certified expected realizationConfig
  if ready == expReady then
    return ← mkEqTrans certEq (← mkEqSymm expEq)
  unless ← confirmed ready expReady do
    throwError "memo: the materialized phrases disagree under renaming"
  let stepEq ← mkExpectedTypeHint (← mkEqRefl expReady) (← mkEq ready expReady)
  mkEqTrans (← mkEqTrans certEq stepEq) (← mkEqSymm expEq)

meta def mkIdRenaming (ctx : Expr) : Expr :=
  mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.id) ctx

meta def mkTailRenaming (erased target headTy inner : Expr) : Expr :=
  mkApp4 (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.skip) erased target headTy inner

meta initialize holeEmbedCache :
    RePPL.Meta.Invocation.Cache
      (IO.Ref (Lean.PersistentHashMap ExprStructEq (Option (Expr × Expr × Expr × Expr × Expr × Expr)))) ←
  RePPL.Meta.Invocation.Cache.new

meta partial def holeEmbed? (hole : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let ref ← holeEmbedCache.current (IO.mkRef {})
  let key : ExprStructEq := ⟨hole⟩
  if let some cached := (← ref.get).find? key then return cached
  let res ← holeEmbedCore hole
  ref.modify (·.insert key res)
  return res
where
  holeEmbedCore (hole : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Expr × Expr)) := do
  let h ← evalHole hole
  let tyConst := mkConst ``RePPL.Ch.Syntax.Type.Ty
  let cons (a b : Expr) := mkApp3 (mkConst ``List.cons [Level.zero]) tyConst a b
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.here 2 then
    let args := h.getAppArgs
    let carried := args[0]!
    let base := args[1]!
    let tableTy := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.table) carried
    let src := cons tableTy base
    let toSource := mkApp2 (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.weaken) base tableTy
    let toTarget := mkIdRenaming base
    let proof := mkApp2 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Embed.here) carried base
    return some (base, src, base, toSource, toTarget, proof)
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.there 6 then
    let args := h.getAppArgs
    let carried := args[0]!
    let base := args[1]!
    let bound := args[4]!
    let inner := args[5]!
    let some (iErased, iSrc, iTgt, iToSrc, iToTgt, iProof) ← holeEmbed? inner | return none
    let erased := cons bound iErased
    let src := cons bound iSrc
    let tgt := cons bound iTgt
    let toSource := mkApp4 (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.lift) iErased iSrc bound iToSrc
    let toTarget := mkApp4 (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.lift) iErased iTgt bound iToTgt
    let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Embed.there)
      #[carried, base, bound, iErased, iSrc, iTgt, inner, iToSrc, iToTgt, iProof]
    return some (erased, src, tgt, toSource, toTarget, proof)
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.reading 9 then
    let args := h.getAppArgs
    let carried := args[0]!
    let base := args[1]!
    let bound := args[4]!
    let passed := args[5]!
    let latent := args[6]!
    let mapped := args[7]!
    let inner := args[8]!
    let some (iErased, iSrc, iTgt, iToSrc, iToTgt, iProof) ← holeEmbed? inner | return none
    let src := cons bound iSrc
    let tgt := cons passed iTgt
    let toSource := mkTailRenaming iErased iSrc bound iToSrc
    let toTarget := mkTailRenaming iErased iTgt passed iToTgt
    let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Embed.reading)
      #[carried, base, bound, passed, latent, mapped, iErased, iSrc, iTgt, inner, iToSrc, iToTgt, iProof]
    return some (iErased, src, tgt, toSource, toTarget, proof)
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain 7 then
    let args := h.getAppArgs
    let carried := args[0]!
    let base := args[1]!
    let state := args[4]!
    let answer := args[5]!
    let inner := args[6]!
    let some (iErased, iSrc, iTgt, iToSrc, iToTgt, iProof) ← holeEmbed? inner | return none
    let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
    let srcHead := mkApp2 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.RankAgain) state answer
    let tgtHead := mkApp3 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.RankAgainCarried) store state answer
    let src := cons srcHead iSrc
    let tgt := cons tgtHead iTgt
    let toSource := mkTailRenaming iErased iSrc srcHead iToSrc
    let toTarget := mkTailRenaming iErased iTgt tgtHead iToTgt
    let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Embed.rankAgain)
      #[carried, base, state, answer, iErased, iSrc, iTgt, inner, iToSrc, iToTgt, iProof]
    return some (iErased, src, tgt, toSource, toTarget, proof)
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.extra 6 then
    let args := h.getAppArgs
    let carried := args[0]!
    let base := args[1]!
    let bound := args[4]!
    let inner := args[5]!
    let some (iErased, iSrc, iTgt, iToSrc, iToTgt, iProof) ← holeEmbed? inner | return none
    let tgt := cons bound iTgt
    let toTarget := mkTailRenaming iErased iTgt bound iToTgt
    let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Embed.extra)
      #[carried, base, bound, iErased, iSrc, iTgt, inner, iToSrc, iToTgt, iProof]
    return some (iErased, iSrc, tgt, iToSrc, toTarget, proof)
  return none

meta partial def holeBack? (hole : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let h ← evalHole hole
  if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.here 2 then
    let args := h.getAppArgs
    let carried := args[0]!
    let base := args[1]!
    let tableTy := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.table) carried
    let src := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty) tableTy base
    let back := mkApp2 (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.weaken) base tableTy
    let proof := mkApp2 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Back.here) carried base
    return some (src, base, back, proof)
  else if h.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.there 6 then
    let args := h.getAppArgs
    let carried := args[0]!
    let base := args[1]!
    let bound := args[4]!
    let inner := args[5]!
    match ← holeBack? inner with
    | none => return none
    | some (innerSrc, innerTgt, innerBack, innerProof) =>
        let tyConst := mkConst ``RePPL.Ch.Syntax.Type.Ty
        let src := mkApp3 (mkConst ``List.cons [Level.zero]) tyConst bound innerSrc
        let tgt := mkApp3 (mkConst ``List.cons [Level.zero]) tyConst bound innerTgt
        let back := mkApp4 (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.lift) innerTgt innerSrc bound innerBack
        let proof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Back.there)
          #[carried, base, bound, innerSrc, innerTgt, inner, innerBack, innerProof]
        return some (src, tgt, back, proof)
  else
    return none

/-- Close `Hole.RankVar hole sourceVar ?targetVar` by walking `hole` and `sourceVar`. -/
meta partial def closeRankVar (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let args := target.getAppArgs
  unless args.size == 9 do throwError "memo: unexpected RankVar arity{indentExpr target}"
  let hole ← evaluate args[6]!
  let sourceVar ← evaluate args[7]!
  let goal ← goal.replaceTargetDefEq (mkAppN target.getAppFn ((args.set! 6 hole).set! 7 sourceVar))
  let tailed := sourceVar.isAppOf ``RePPL.Ch.Syntax.Core.Var.tail
  let rule? : Option Name :=
    if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.extra then
      some ``RePPL.Ch.Meaning.Memo.Translate.Hole.RankVar.extra
    else if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain &&
        sourceVar.isAppOf ``RePPL.Ch.Syntax.Core.Var.head then
      some ``RePPL.Ch.Meaning.Memo.Translate.Hole.RankVar.here
    else if !tailed then none
    else if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.there then
      some ``RePPL.Ch.Meaning.Memo.Translate.Hole.RankVar.there
    else if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.reading then
      some ``RePPL.Ch.Meaning.Memo.Translate.Hole.RankVar.reading
    else if hole.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain then
      some ``RePPL.Ch.Meaning.Memo.Translate.Hole.RankVar.rankAgain
    else none
  let some rule := rule?
    | throwError "memo: variable is not a rankFix handle in hole{indentExpr target}"
  for sub in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
    if ← sub.isAssigned then continue
    if (← instantiateMVars (← sub.getType)).consumeMData.isAppOf
        ``RePPL.Ch.Meaning.Memo.Translate.Hole.RankVar then
      closeRankVar sub

/-- Close `fallback? context ty = some ?fallback`: the kernel runs the search,
whose type comparisons the elaborator would unfold step by step, and the
fallback is the value it finds. -/
meta def closeFallback (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some (_, search, expected) := target.eq? | throwError "memo: not a fallback premise"
  if search.hasMVar then throwError "memo: the fallback's context or type is not known{indentExpr search}"
  let found ← evaluate search
  unless found.isAppOfArity ``Option.some 2 do
    throwError "memo: no value of the promote's result type to fall back on{indentExpr search}"
  unless ← isDefEq expected found do
    throwError "memo: the fallback premise does not take the value found{indentExpr target}"
  goal.assign (← mkExpectedTypeHint (← mkEqRefl search) target)

/-- Whether a goal's type is an application of one of the names. -/
meta def goalIs (goal : MVarId) (name : Name) : MetaM Bool := do
  return (← instantiateMVars (← goal.getType)).consumeMData.isAppOf name

end RePPL.Inference.Memo.Compile

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
