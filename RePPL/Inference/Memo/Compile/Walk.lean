module

public import RePPL.Inference.Memo.Compile.Hole
public meta import RePPL.Inference.Memo.Compile.Hole
public import RePPL.Inference.Memo.Compile.Safe
public meta import RePPL.Inference.Memo.Compile.Safe
public import RePPL.Inference.Memo.Compile.Terms
public meta import RePPL.Inference.Memo.Compile.Terms
public import RePPL.Inference.Memo.Compile.CpsMeta
public meta import RePPL.Inference.Memo.Compile.CpsMeta
public import RePPL.Inference.Memo.Compile.Typed
public meta import RePPL.Inference.Memo.Compile.Typed
public import RePPL.Inference.Memo.Compile.Mass
public meta import RePPL.Inference.Memo.Compile.Mass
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
import all Lean.Meta.Tactic.Apply
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Apply
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning in
theorem tailRead {context : Ctx} {state answer : Ty}
    {body : Code (state :: Code.stateAgain state answer :: context) .sfin answer}
    (ok : Fix.Congr.readable (Safe.Accept.generative []) (Safe.FixScope.root state answer context).drop
      (.tail .head) body = true) : Fix.Congr.Readable Fix.Congr.Opened.root body :=
  Fix.Congr.readable_sound (accept := Safe.Accept.generative []) _
    Fix.Congr.Opened.root body (Nat.le_refl _) ok

meta def certifySafe (phrase : Expr) : TacticM Expr := do
  let (context, judgment) ← RePPL.Ch.Syntax.Binding.Materialize.phraseIndices phrase
  let safeTy := mkUnivSafeStmt context judgment phrase
  let safeMVar ← mkFreshExprSyntheticOpaqueMVar safeTy
  try closeSafe safeMVar.mvarId!
  catch error =>
    if error.isRuntime then throw error
    let some under := RePPL.Ch.Surface.Under.read? phrase | throw error
    unless under.body.consumeMData.isFVar do throw error
    let (ctx, kind) ← RePPL.Ch.Syntax.Binding.Materialize.phraseIndices under.body
    let required := mkUnivSafeStmt ctx kind under.body
    throwError (MessageData.tagged `RePPL.memo.premise m!"memo: provide a proof of{indentExpr required}")
  instantiateMVars safeMVar

meta def certifiedLoop (ctxExpr resultTy code : Expr) : TacticM (Expr × Expr × Expr) := do
  unless code.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fix do
    throwError "memo: expected a general recursion{indentExpr code}"
  let init := code.getAppArgs[code.getAppNumArgs - 2]!
  let body := code.getAppArgs[code.getAppNumArgs - 1]!
  let stateTy := (← whnfR (← inferType init)).appArg!.appArg!
  let some (layoutExpr, entryStep, bodiesExpr, translatesProof, bodiesSafeProof) ←
      CpsMeta.compileCertified? certifySafe ctxExpr stateTy resultTy body
    | throwError "memo: cannot translate this recursion to a stack loop{indentExpr code}"
  let frameTy := mkApp (mkConst ``RePPL.Ch.Cps.Translate.frame) layoutExpr
  let stackTy := mkApp (mkConst ``RePPL.Ch.Cps.Translate.stack) layoutExpr
  let ctrlTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.sum) stateTy resultTy
  let inlInit := mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.inl) ctxExpr stateTy resultTy init
  let nilStack := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.listNil) ctxExpr frameTy
  let rawInitPair := mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.pair)
    ctxExpr ctrlTy stackTy inlInit nilStack
  let rawStep := mkApp6 (mkConst ``RePPL.Ch.Cps.Translate.step)
    stateTy resultTy layoutExpr ctxExpr entryStep bodiesExpr
  let (initReady, initEq) ←
    RePPL.Ch.Syntax.Binding.Materialize.Cache.certified rawInitPair cpsMaterializeConfig
  let (stepReady, stepEq) ←
    RePPL.Ch.Syntax.Binding.Materialize.Cache.certified rawStep cpsMaterializeConfig
  let machineReady := (← whnfR (← inferType initReady)).appArg!.appArg!
  let cleanStateFix := mkAppN (mkConst ``RePPL.Ch.Syntax.Core.Code.stateFix)
    #[ctxExpr, machineReady, resultTy, mkConst ``RePPL.Ch.Syntax.Type.Grade.sfin, initReady, stepReady]
  let law := mkAppN (mkConst ``RePPL.Ch.Cps.fix_translates_lawRefines)
    #[stateTy, resultTy, layoutExpr, ctxExpr, init, body, entryStep, bodiesExpr,
      translatesProof, bodiesSafeProof, initReady, stepReady, initEq, stepEq]
  return (cleanStateFix, law, translatesProof)

meta def rewriteWith (goal : MVarId) (close : MVarId → TacticM (List MVarId))
    (alreadyNormalized : Bool) (sourceSafe? : Option Expr)
    (translate : MVarId → Expr → List MVarId → TacticM Unit) : TacticM Unit := do
  withTraceNode `RePPL.memo.compile (fun _ => return m!"rewrite") do
    let goals ← goal.apply
      (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.Translates.rewrite)
    let mut refines? := none
    let mut source? := none
    let mut trans? := none
    let mut rest := []
    for premise in goals do
      if ← goalIs premise ``RePPL.Ch.Meaning.Rewrite.LawRefines then refines? := some premise
      else if ← goalIs premise ``RePPL.Ch.Meaning.Safe then source? := some premise
      else if ← goalIs premise ``RePPL.Ch.Meaning.Memo.Translate.Translates then trans? := some premise
      else rest := premise :: rest
    let (some refines, some source, some trans) := (refines?, source?, trans?)
      | throwError "memo: missing rewrite premises"
    let sides ← close refines
    if let some proof := sourceSafe? then source.assign proof else closeSafe source
    let target ← instantiateMVars (← trans.getType)
    let code ← if alreadyNormalized then pure (target.getArg! 9)
      else withTraceNode `RePPL.memo.compile (fun _ => return m!"normalize") do
        pushed (target.getArg! 9)
    let trans ← trans.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 9 code))
    let sourceType ← instantiateMVars (← source.getType)
    let statement ← mkAppM ``RePPL.Ch.Meaning.Safe #[code, sourceType.appArg!]
    let proof ← instantiateMVars (← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Translates.rewritten_safe
      #[mkMVar refines, mkMVar source])
    let facts ← rewrittenSafety.current (IO.mkRef #[])
    let held ← facts.get
    facts.set (held.push (statement, proof))
    try translate trans proof (sides ++ rest.reverse) finally facts.set held
    if sourceType.appArg!.consumeMData.isAppOfArity ``Probability.Measure.Set.univ 1 then
      let stmt ← instantiateMVars statement
      let prf ← instantiateMVars proof
      if !stmt.hasMVar && !stmt.hasFVar && !prf.hasMVar && !prf.hasFVar then
        let ref ← closedSafe.current (IO.mkRef {})
        ref.modify (·.insert stmt prf)
        let code0 := code.consumeMData
        if code0.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.promote 3 then
          let inner := code0.getArg! 2
          let innerPrf ← instantiateMVars (← mkAppM ``RePPL.Ch.Meaning.Safe.promote_body #[prf])
          let innerStmt ← instantiateMVars (← inferType innerPrf)
          if !innerStmt.hasMVar && !innerStmt.hasFVar && !innerPrf.hasMVar && !innerPrf.hasFVar then
            ref.modify (·.insert innerStmt innerPrf)
            if let some unfolded ← Meta.unfoldDefinition? inner then
              let uStmt := mkApp4 (mkConst ``RePPL.Ch.Meaning.Safe)
                (innerStmt.getArg! 0) (innerStmt.getArg! 1) unfolded (innerStmt.getArg! 3)
              let uPrf ← mkExpectedTypeHint innerPrf uStmt
              ref.modify (·.insert uStmt uPrf)
              if unfolded.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.normalizeTotal 3 ||
                  unfolded.isAppOfArity ``RePPL.Ch.Syntax.Core.Code.normalizeTotal 3 then
                let fixPrf ← instantiateMVars (← mkAppM ``RePPL.Ch.Meaning.Safe.normalizeTotal_body #[uPrf])
                let fixStmt ← instantiateMVars (← inferType fixPrf)
                if !fixStmt.hasMVar && !fixStmt.hasFVar && !fixPrf.hasMVar && !fixPrf.hasFVar then
                  ref.modify (·.insert fixStmt fixPrf)

mutual

/-- Close `TranslatesValAt reader guard hole effect latent mapped value ?out`. -/
meta partial def walkTypedVal (goal : MVarId) (tryStable : Bool := true) : TacticM Unit := goal.withContext do
  withTraceNode `RePPL.memo.compile (fun _ => return m!"walk typed value") do
    let target ← instantiateMVars (← goal.getType)
    if target.isAppOfArity ``Eq 3 then
      discard <| goal.apply (← mkConstWithFreshMVarLevels ``rfl)
      return
    unless target.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt 14 do
      throwError "memo_walk: not a typed value translation goal{indentExpr target}"
    let base := target.getArg! 0
    let carried := target.getArg! 1
    let hole := target.getArg! 6
    let effect ← evaluate (target.getArg! 7)
    let ty := target.getArg! 8
    let latent := target.getArg! 10
    let value := target.getArg! 12
    let mut stableFailure : Option MessageData := none
    if tryStable && (← isStableLatent ty latent) then
      let saved ← saveState
      try
        let pureTarget := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue)
          #[base, carried, target.getArg! 2, target.getArg! 3, target.getArg! 4,
            target.getArg! 5, hole, effect, ty, value, target.getArg! 13]
        let g' ← goal.replaceTargetDefEq pureTarget
        walkValue g'
        return
      catch err =>
        stableFailure := some err.toMessageData
        saved.restore
        if effect.consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.reads then
          unless (application? (← evaluate value)).isSome do
            throwError "memo_walk: stable reads value failed: {err.toMessageData}"
    let (goal, head) ← headAt goal 12
    let target ← instantiateMVars (← goal.getType)
    let base := target.getArg! 0
    let carried := target.getArg! 1
    let srcCtx := target.getArg! 4
    let tgtCtx := target.getArg! 5
    let hole := target.getArg! 6
    let ty := target.getArg! 8
    let latent := target.getArg! 10
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.var then
      let boundVar := head.appArg!
      let (passedV, latentV, mappedV, targetVar, imageProof) ← buildImageAt hole ty boundVar
      let gs ← applyRuleWith goal ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.varAt
        #[(7, ty), (8, passedV), (9, latentV), (10, mappedV),
          (11, boundVar), (12, targetVar), (13, imageProof)]
      for sub in gs do
        if ← sub.isAssigned then continue
        throwError "memo_walk: varAt left goal open{indentExpr (← sub.getType)}"
      return
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.pair then
      let gs ← goal.apply (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.pair)
      for sub in gs do
        if ← sub.isAssigned then continue
        walkTypedVal sub
      return
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.projectFirst then
      let inner := head.appArg!
      let (prodTy, prodL) ← match ← inferNonPureLatent? hole inner with
        | some found => pure found
        | none =>
            let pt ← evaluate (← boundType inner)
            pure (pt, mkFillPure pt)
      let prodTy ← evaluate prodTy
      let rightTy := prodTy.getAppArgs[1]!
      let (_, rightL) ← splitPairExpr prodL
      let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
      let (rightPassed, rightMap) ← evalPassingTy store rightTy rightL
      let gs ← applyRuleWith goal ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.projectFirst
        #[(8, rightTy), (10, rightPassed), (12, rightL), (14, rightMap)]
      for sub in gs do
        if ← sub.isAssigned then continue
        walkTypedVal sub
      return
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.projectSecond then
      let inner := head.appArg!
      let (prodTy, prodL) ← match ← inferNonPureLatent? hole inner with
        | some found => pure found
        | none =>
            let pt ← evaluate (← boundType inner)
            pure (pt, mkFillPure pt)
      let prodTy ← evaluate prodTy
      let leftTy := prodTy.getAppArgs[0]!
      let (leftL, _) ← splitPairExpr prodL
      let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
      let (leftPassed, leftMap) ← evalPassingTy store leftTy leftL
      let gs ← applyRuleWith goal ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.projectSecond
        #[(7, leftTy), (9, leftPassed), (11, leftL), (13, leftMap)]
      for sub in gs do
        if ← sub.isAssigned then continue
        walkTypedVal sub
      return
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.lam then
      let tyEval ← evaluate ty
      let argTy := tyEval.getAppArgs[0]!
      let retTy := tyEval.getAppArgs[1]!
      let (arrowEff, pairRest) ← splitPairExpr latent
      let arrowEff ← evaluate arrowEff
      let (givenL, retL) ← splitPairExpr pairRest
      let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
      let (binder, argPassed, givenMap) ← mkBinderFor carried base srcCtx tgtCtx hole argTy givenL
      let (retPassed, retMap) ← evalPassingTy store retTy retL
      let ruleName := if arrowEff.consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.pure then
          ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.lamPure
        else
          ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.lamReads
      let gs ← applyRuleWith goal ruleName
        #[(7, argTy), (8, retTy), (9, argPassed), (10, retPassed),
          (11, givenL), (12, retL), (13, givenMap), (14, retMap), (17, binder)]
      for sub in gs do
        if ← sub.isAssigned then continue
        walkTypedVal sub
      return
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.valueSumCases then
      let args := head.getAppArgs
      let leftTy := args[1]!
      let rightTy := args[2]!
      let scrut := args[args.size - 3]!
      let (leftL, rightL) ← match ← inferNonPureLatent? hole scrut with
        | some (_, sumL) => splitPairExpr sumL
        | none => pure (mkFillPure leftTy, mkFillPure rightTy)
      let (firstBinder, leftPassed, leftMap) ← mkBinderFor carried base srcCtx tgtCtx hole leftTy leftL
      let (secondBinder, rightPassed, rightMap) ← mkBinderFor carried base srcCtx tgtCtx hole rightTy rightL
      let gs ← applyRuleWith goal ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.valueSumCasesPure
        #[(7, leftTy), (8, rightTy), (9, leftPassed), (10, rightPassed),
          (13, leftL), (14, rightL), (16, leftMap), (17, rightMap),
          (25, firstBinder), (26, secondBinder)]
      for sub in gs do
        if ← sub.isAssigned then continue
        walkTypedVal sub
      return
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.thunk then
      let gs ← goal.apply (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.thunkReads)
      for sub in gs do
        if ← sub.isAssigned then continue
        walk sub
      return
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fold then
      let fArgs := head.getAppArgs
      let fields := fArgs[2]!
      let results := fArgs[3]!
      let sortVal ← evaluate fArgs[4]!
      let some sortNat := sortVal.rawNatLit?
        | throwError "memo_walk: fold sort is not a literal{indentExpr sortVal}"
      let latents ← mkLatentsList results sortNat latent
      let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
      let rec evalResultsList (rs ls : Expr) : MetaM Expr := do
        let r ← evaluate rs
        if r.isAppOfArity ``List.nil 1 then return r
        if r.isAppOfArity ``List.cons 3 then
          let rArgs := r.getAppArgs
          let (hL, tL) ← splitPairExpr ls
          let (hPassed, _) ← evalPassingTy store rArgs[1]! hL
          let tPassed ← evalResultsList rArgs[2]! tL
          return mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty) hPassed tPassed
        return mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Latents.passing) store rs ls
      let results' ← evalResultsList results latents
      let rawResults' := mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Latents.passing) store results latents
      let passes := mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Latents.passing_getD) store results latents
      let passesSymm := .lam `sort (mkConst ``Nat)
        (mkApp4 (mkConst ``Eq.symm [Level.one]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
          (mkApp4 (mkConst ``List.getD [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
            rawResults' (.bvar 0) (mkConst ``RePPL.Ch.Syntax.Type.Ty.unit))
          (mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing) store
            (mkApp4 (mkConst ``List.getD [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
              results (.bvar 0) (mkConst ``RePPL.Ch.Syntax.Type.Ty.unit))
            (mkApp3 (mkConst ``RePPL.Ch.Syntax.Type.Latents.get) results latents (.bvar 0)))
          (mkApp passes (.bvar 0))) .default
      let mapped := mkApp5 (mkConst ``RePPL.Ch.Syntax.Type.Ty.passing_algebraLatent)
        store fArgs[1]! fields results latents
      let gs ← applyRuleWith goal ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.fold
        #[(7, fArgs[1]!), (8, fields), (9, results), (10, results'), (11, sortVal),
          (12, latents), (13, passesSymm), (14, mapped)]
      for sub in gs do
        if ← sub.isAssigned then continue
        walkTypedVal sub
      return
    if let some (fn, arg) := application? head then
      let argTy ← boundType arg
      let (callEff, givenL) ← if (← evaluate fn).isAppOf ``RePPL.Ch.Syntax.Core.Phrase.lam then
          let argL := match ← inferNonPureLatent? hole arg with
            | some (_, l) => l
            | none => mkFillPure argTy
          pure (mkConst ``RePPL.Ch.Syntax.Type.Effect.pure, argL)
        else
          match ← inferNonPureLatent? hole fn with
          | some (_, fnL) =>
              let eff ← evaluate (← mkAppM ``Prod.fst #[fnL])
              let rest ← evaluate (← mkAppM ``Prod.snd #[fnL])
              let givenL ← evaluate (← mkAppM ``Prod.fst #[rest])
              pure (eff, givenL)
          | none =>
              throwError "memo_walk: cannot infer arrow latent for typed app{indentExpr head}"
      let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
      let (givenPassed, givenMap) ← evalPassingTy store argTy givenL
      let ruleName := if callEff.consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.pure then
          ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.appPure
        else
          ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.appReads
      let gs ← applyRuleWith goal ruleName
        #[(7, argTy), (9, givenPassed), (11, givenL), (13, givenMap)]
      for sub in gs do
        if ← sub.isAssigned then continue
        walkTypedVal sub
      return
    match stableFailure with
    | some msg => throwError "memo_walk: no typed rule translates{indentExpr head}\n{msg}"
    | none => throwError "memo_walk: no typed rule translates{indentExpr head}"

/-- Close `Translates reader guard hole code ?out`. -/
meta partial def walk (goal : MVarId) : TacticM Unit := goal.withContext do
  withTraceNode `RePPL.memo.compile (fun _ => return m!"walk") do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Translates 11 do
      throwError "memo_walk: not a translation goal{indentExpr target}"
    let hole := target.getArg! 6
    let origCode := target.getArg! 9
    let strOpt? ← try strengthenHole hole origCode catch _ => pure none
    if strOpt?.isSome then
      let saved ← saveState
      try
        let gs ←
          goal.apply (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.Translates.kept)
        premises hole gs
        return
      catch _ => saved.restore
    let origStripped := origCode.consumeMData
    if origStripped.isAppOf ``RePPL.Ch.Syntax.Core.Code.stateFix then
      let saved ← saveState
      try
        premises hole (← goal.apply (← mkConstWithFreshMVarLevels
          ``RePPL.Ch.Meaning.Memo.Translate.Translates.stateFix))
        return
      catch _ => saved.restore
    let mut floatFailure? : Option MessageData := none
    let mut promotedFailure? : Option MessageData := none
    if let some under := RePPL.Ch.Surface.Under.read? origStripped then
      let envHead := under.environment.consumeMData.getAppFn.constName?
      if envHead != some ``RePPL.Ch.Meaning.Memo.Translate.rankUnpair then
        let env ← getEnv
        let mut innerBody := under.body.consumeMData
        while true do
          if let some deeper := RePPL.Ch.Surface.Under.read? innerBody then
            innerBody := deeper.body.consumeMData
          else if innerBody.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.weaken 4 then
            innerBody := innerBody.getAppArgs[3]!.consumeMData
          else if innerBody.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.rename 5 then
            innerBody := innerBody.getAppArgs[2]!.consumeMData
          else
            break
        let tryFloat := match innerBody.getAppFn.constName? with
          | some name => !env.isConstructor name &&
              !(`RePPL.Ch.Syntax.Core).isPrefixOf name &&
              !(`RePPL.Ch.Meaning.Memo.Translate).isPrefixOf name
          | none => false
        if tryFloat then
          let saved ← saveState
          try
            floatCall goal hole origCode
            return
          catch error =>
            if error.isRuntime then throw error
            floatFailure? := some m!"floatCall: {error.toMessageData}"
            saved.restore
    let mayExposePromoted ← match origStripped.getAppFn.constName? with
      | some name => pure (!(← getEnv).isConstructor name || name == ``RePPL.Ch.Syntax.Core.Phrase.promote)
      | none => pure false
    if mayExposePromoted then
      match ← (try Except.ok <$> exposePromotedFix? origCode
               catch err =>
                 if err.isRuntime then throw err
                 pure (.error err)) with
      | .ok (some (ctxExpr, resultTy, fixCode, promEq)) =>
          let safe ← certifySafe origCode
          let saved ← saveState
          try
            promotedLoopWith goal hole origCode ctxExpr resultTy fixCode promEq safe
            return
          catch err =>
            if err.isRuntime then throw err
            promotedFailure? := some m!"promotedLoopWith: {err.toMessageData}"
            saved.restore
      | .ok none => pure ()
      | .error err =>
          promotedFailure? := some m!"exposePromotedFix?: {err.toMessageData}"
    let (goal, head) ← headAt goal 9
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.bind then
      let bArgs := head.getAppArgs
      let bSource ← evaluate bArgs[bArgs.size - 2]!
      if bSource.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.ret then
        let bValue ← evaluate bSource.appArg!
        if (abstraction? bValue).isSome && (← mentionsTable hole bValue) then
          let bTy ← boundType bValue
          if let some givenL ← readingLatentFor bTy then
            let saved ← saveState
            try
              let target ← instantiateMVars (← goal.getType)
              let base := target.getArg! 0
              let carried := target.getArg! 1
              let srcCtx := target.getArg! 4
              let tgtCtx := target.getArg! 5
              let (binder, passedBound, givenMap) ←
                mkBinderFor carried base srcCtx tgtCtx hole bTy givenL
              let retWritten := mkAppN bSource.getAppFn
                (bSource.getAppArgs.set! (bSource.getAppNumArgs - 1) bValue)
              let bindWritten := mkAppN head.getAppFn
                (bArgs.set! (bArgs.size - 2) retWritten)
              let g' ← codeAt goal bindWritten
              let gs ← applyRuleWith g' ``RePPL.Ch.Meaning.Memo.Translate.Translates.bindReading
                #[(7, bTy), (8, passedBound), (11, givenL), (12, givenMap), (17, binder)]
              for sub in gs do
                if ← sub.isAssigned then continue
                if ← goalIs sub ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt then
                  walkTypedVal sub
                else if ← goalIs sub ``RePPL.Ch.Meaning.Memo.Translate.Translates then
                  walk sub
              return
            catch _ => saved.restore
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.vmap then
      let body ← evaluate head.appArg!
      if body.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.ret then
        let law ← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Rewrite.Value.vmap_ret_lawRefines
        rewriteBy goal hole fun refines => refines.apply law
        return
    if let some (written, law) ← bindAbstraction? hole head then
      rewriteBy (← codeAt goal written) hole fun refines => refines.apply law
      return
    if let some (written, law) ← forceReduced? head then
      rewriteBy (← codeAt goal written) hole fun refines => refines.apply law
      return
    let (goal, head) ← if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fix then stateLoop goal head
      else if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.force then exposeForceCall goal head
      else pure (goal, head)
    let rules := match head.getAppFn.constName? with
      | some ``RePPL.Ch.Syntax.Core.Phrase.bind => [``RePPL.Ch.Meaning.Memo.Translate.Translates.bind]
      | some ``RePPL.Ch.Syntax.Core.Phrase.ret => [``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.returned]
      | some ``RePPL.Ch.Syntax.Core.Phrase.sumCases =>
          [``RePPL.Ch.Meaning.Memo.Translate.Translates.sumCases]
      | some ``RePPL.Ch.Syntax.Core.Phrase.lift => [``RePPL.Ch.Meaning.Memo.Translate.Translates.lift]
      | some ``RePPL.Ch.Syntax.Core.Phrase.promote =>
          [``RePPL.Ch.Meaning.Memo.Translate.Translates.promoteTotal,
            ``RePPL.Ch.Meaning.Memo.Translate.Translates.promote,
            ``RePPL.Ch.Meaning.Memo.Translate.Translates.promoteTotalForm]
      | some ``RePPL.Ch.Syntax.Core.Phrase.fix =>
          [``RePPL.Ch.Meaning.Memo.Translate.Translates.stateFix,
            ``RePPL.Ch.Meaning.Memo.Translate.Translates.tailFix]
      | some ``RePPL.Ch.Syntax.Core.Code.stateFix =>
          [``RePPL.Ch.Meaning.Memo.Translate.Translates.stateFix]
      | some ``RePPL.Ch.Syntax.Core.Phrase.rankFix =>
          [``RePPL.Ch.Meaning.Memo.Translate.Translates.rankFix]
      | some ``RePPL.Ch.Syntax.Core.Phrase.force =>
          [``RePPL.Ch.Meaning.Memo.Translate.Translates.rankCall]
      | some ``RePPL.Ch.Syntax.Core.Phrase.foldM => [``RePPL.Ch.Meaning.Memo.Translate.Translates.foldM]
      | _ => []
    let mut failures : Array MessageData := #[]
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.promote then
      if ← isGeneralFix head.appArg! then
        let saved ← saveState
        try
          promotedLoop goal hole origCode head
          return
        catch error =>
          if error.isRuntime then throw error
          promotedFailure? := some (match promotedFailure? with
            | some prev => m!"{prev}\npromotedLoop: {error.toMessageData}"
            | none => m!"promotedLoop: {error.toMessageData}")
          saved.restore
    for rule in rules do
      let saved ← saveState
      try
        withTraceNode `RePPL.memo.compile (fun _ => return m!"rule {rule}") do
          let goal ← if rule == ``RePPL.Ch.Meaning.Memo.Translate.Translates.rankCall then
              let some (fn, _) := application? (head.appArg!.consumeMData)
                | throwError "memo: not a rankCall application"
              let fn ← evaluate fn
              unless fn.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.var &&
                  (← isRankAgainVar hole (← variableIndex fn.appArg!)) do
                throwError "memo: not a rankFix handle call"
              pure goal
            else pure goal
          let gs ← goal.apply (← mkConstWithFreshMVarLevels rule)
          premises hole gs
        return
      catch error =>
        if error.isRuntime then throw error
        failures := failures.push error.toMessageData
        saved.restore
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fix then
      let saved ← saveState
      try
        let (fixCode, same) ← materializeFix origCode
        let (_, loopLaw, translates) ← certifiedLoop (target.getArg! 4) (target.getArg! 8) fixCode
        let before ← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines.of_eq #[same]
        let law ← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines.trans #[before, loopLaw]
        let init := fixCode.getArg! (fixCode.getAppNumArgs - 2)
        let safe ← mkAppM ``RePPL.Ch.Cps.Law.fix_safe #[translates, init, ← certifySafe init]
        let back ← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines.of_eq #[← mkEqSymm same]
        let original ← mkAppM ``RePPL.Ch.Meaning.Memo.Translate.Translates.rewritten_safe #[back, safe]
        rewriteBy (← codeAt goal origCode) hole (fun refines => refines.apply law)
          (some ``RePPL.Ch.Meaning.Memo.Translate.Translates.stateFix) (alreadyNormalized := true)
          (sourceSafe? := some original)
        return
      catch error =>
        if error.isRuntime then throw error
        failures := failures.push error.toMessageData
        saved.restore
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.promote then
      unless ← isGeneralFix head.appArg! do
        let saved ← saveState
        try
          promotedLoop goal hole origCode head
          return
        catch error =>
          if error.isRuntime then throw error
          promotedFailure? := some (match promotedFailure? with
            | some prev => m!"{prev}\npromotedLoop: {error.toMessageData}"
            | none => m!"promotedLoop: {error.toMessageData}")
          saved.restore
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.force then
      let val := head.appArg!
      if let some (_, valL) ← inferNonPureLatent? hole val then
        let eff ← evaluate (← mkAppM ``Prod.fst #[valL])
        if eff.consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.reads then
          let saved ← saveState
          try
            let gs ← goal.apply (← mkConstWithFreshMVarLevels
              ``RePPL.Ch.Meaning.Memo.Translate.Translates.thunkForce)
            for sub in gs do
              if ← sub.isAssigned then continue
              walkTypedVal sub
            return
          catch error =>
            if error.isRuntime then throw error
            failures := failures.push error.toMessageData
            saved.restore
    unless head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.ret do
      let saved ← saveState
      try
        float goal hole head ``RePPL.Ch.Meaning.Memo.Translate.Translates.bindValue
        return
      catch error =>
        if error.isRuntime then throw error
        failures := failures.push error.toMessageData
        saved.restore
    if let some unmet := failures.find? (fun m => m.hasTag (· == `RePPL.memo.premise)) then
      throwError unmet
    let mut parts : Array MessageData := #[]
    if let some pf := promotedFailure? then
      parts := parts.push pf
    if let some ff := floatFailure? then
      parts := parts.push ff
    parts := parts ++ failures
    if parts.isEmpty then
      throwError "memo_walk: no rule translates{indentExpr head}"
    throwError (MessageData.joinSep parts.toList "\n")

/-- Close `TranslatesValue reader guard hole effect value ?out`: a value that reads no
table is kept, and raised at `.reads`; a read is the store's; a case split
translates its scrutinee and its branches. Otherwise, at `.reads`, the value
translates as the code that returns it under a law rewrite, or binds first an
argument that mentions the table; a `tabulate` whose entries read the table at
their index runs as a sequential tabulate (`Fold.TabulateM`). -/
meta partial def walkValue (goal : MVarId) : TacticM Unit := goal.withContext do
  withTraceNode `RePPL.memo.compile (fun _ => return m!"walk value") do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue 11 do
      throwError "memo_walk: not a value translation goal{indentExpr target}"
    let hole := target.getArg! 6
    let effect ← whnfR (target.getArg! 7)
    let mut keptFailure : Option MessageData := none
    if (← try strengthenHole hole (target.getArg! 9) catch _ => pure none).isSome then
      let kept := if effect.isConstOf ``RePPL.Ch.Syntax.Type.Effect.reads then
          [``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.raise,
            ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.kept]
        else [``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.kept]
      let saved ← saveState
      try
        let mut goals := [goal]
        for rule in kept do
          let some current := goals.head? | throwError "memo_walk: no goal left"
          let stepGs ←
            current.apply (← mkConstWithFreshMVarLevels rule)
          goals := stepGs ++ goals.tail
        premises hole goals
        return
      catch err =>
        keptFailure := some err.toMessageData
        saved.restore
    let (goal, head) ← headAt goal 9
    let rules := match head.getAppFn.constName? with
      | some ``RePPL.Ch.Syntax.Core.Phrase.valueSumCases =>
          [``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.valueSumCases]
      | some ``RePPL.Ch.Syntax.Core.Phrase.app => [``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.read]
      | _ => []
    let mut failure := match keptFailure with
      | some msg => m!"memo_walk: kept failed: {msg}\nmemo_walk: no rule translates the value{indentExpr head}"
      | none => m!"memo_walk: no rule translates the value{indentExpr head}"
    for rule in rules do
      let saved ← saveState
      try
        let goal ← if rule == ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.read then
            let some (fn, key) := application? head.consumeMData
              | throwError "memo: not a read application"
            let fn ← evaluate fn
            unless fn.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.var &&
                (← variableIndex fn.appArg!) == (← tablePosition hole) do
              throwError "memo: not a read of the table"
            let readAtExpr := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.readAt)
              #[target.getArg! 1, target.getArg! 0, target.getArg! 4, target.getArg! 5, hole, key]
            unless ← (do
                if ← withReducible (isDefEq readAtExpr head.consumeMData) then pure true
                else if !readAtExpr.hasMVar && !head.hasMVar then
                  ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) readAtExpr head.consumeMData)
                else isDefEq readAtExpr head.consumeMData) do
              throwError "memo: not a read of the table"
            codeAt goal readAtExpr
          else pure goal
        let gs ← goal.apply (← mkConstWithFreshMVarLevels rule)
        premises hole gs
        return
      catch error =>
        failure := error.toMessageData
        saved.restore
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.projectFirst ||
        head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.projectSecond then
      let saved ← saveState
      try
        let gPure ← if effect.isConstOf ``RePPL.Ch.Syntax.Type.Effect.reads then
            let [sub] ← goal.apply (← mkConstWithFreshMVarLevels
              ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.raise)
              | throwError "memo_walk: raise did not leave one goal"
            pure sub
          else pure goal
        let gTarget ← instantiateMVars (← gPure.getType)
        let ty := gTarget.getArg! 8
        let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) (gTarget.getArg! 1)
        let typedTarget := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt)
          #[gTarget.getArg! 0, gTarget.getArg! 1, gTarget.getArg! 2, gTarget.getArg! 3,
            gTarget.getArg! 4, gTarget.getArg! 5, gTarget.getArg! 6,
            mkConst ``RePPL.Ch.Syntax.Type.Effect.pure, ty, ty,
            mkFillPure ty,
            mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing_fill_pure) store ty,
            gTarget.getArg! 9, gTarget.getArg! 10]
        let gTyped ← gPure.replaceTargetDefEq typedTarget
        walkTypedVal gTyped (tryStable := false)
        return
      catch error =>
        failure := m!"{failure}\n{error.toMessageData}"
        saved.restore
    unless effect.isConstOf ``RePPL.Ch.Syntax.Type.Effect.reads do throwError failure
    if let some (fn, arg) := application? head then
      let fnEval ← evaluate fn
      if fnEval.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.lam then
        let argEval ← evaluate arg
        if !argEval.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.lam && (← mentionsTable hole arg) then
          let saved ← saveState
          try
            let betaHead := mkAppN head.getAppFn (head.getAppArgs.set! (head.getAppNumArgs - 2) fnEval)
            let g' ← codeAt goal betaHead
            let gs ← g'.apply (← mkConstWithFreshMVarLevels
              ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.beta)
            premises hole gs
            return
          catch error =>
            failure := m!"{failure}\n{error.toMessageData}"
            saved.restore
      else if !(← mentionsTable hole arg) then
        if let some (_, fnL) ← inferNonPureLatent? hole fn then
          let eff ← evaluate (← mkAppM ``Prod.fst #[fnL])
          if eff.consumeMData.isConstOf ``RePPL.Ch.Syntax.Type.Effect.reads then
            let saved ← saveState
            try
              let argTy ← boundType arg
              let givenL := mkFillPure argTy
              let store := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) (target.getArg! 1)
              let givenMap := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Latent.passing_fill_pure) store argTy
              let gs ← applyRuleWith goal ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValAt.appReads
                #[(7, argTy), (9, argTy), (11, givenL), (13, givenMap)]
              for sub in gs do
                if ← sub.isAssigned then continue
                walkTypedVal sub
              return
            catch error =>
              failure := m!"{failure}\n{error.toMessageData}"
              saved.restore
    let returned (written : Expr) (close : MVarId → TacticM (List MVarId)) : TacticM Unit := do
      let returning ← (← codeAt goal written).apply
        (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.returning)
      let [code] := returning | throwError "memo: a value's return is not one goal"
      rewriteBy code hole close
    if let some folded ← listFold? head then
      let saved ← saveState
      try
        returned folded fun refines => do
          refines.apply (← mkConstWithFreshMVarLevels
            ``RePPL.Ch.Meaning.Rewrite.Value.ret_listFold_lawRefines)
        return
      catch error =>
        failure := m!"{failure}\n{error.toMessageData}"
        saved.restore
    else if let some (written, _, law) ← reduceHead? head then
      let saved ← saveState
      try
        returned written fun refines => do
          refines.apply (← mkAppM ``RePPL.Ch.Meaning.Rewrite.ret_congr_lawRefines #[law])
        return
      catch error =>
        failure := m!"{failure}\n{error.toMessageData}"
        saved.restore
    let saved ← saveState
    try
      float goal hole head ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue.bind
      return
    catch error =>
      failure := m!"{failure}\n{error.toMessageData}"
      saved.restore
    if let some (shape, first) ← firstLane? head then
      let saved ← saveState
      try
        returned head fun refines => do
          let law ← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Fold.TabulateM.ret_tabulate_lawRefines
          let (arguments, _, _) ← forallMetaTelescope (← inferType law)
          unless (← isDefEq arguments[1]! shape) && (← isDefEq arguments.back! first) do
            throwError "memo: the tabulate's first lane does not fit its shape"
          let goals ← refines.apply (mkAppN law arguments)
          let unassigned ← arguments.toList.filterM fun argument => return !(← argument.mvarId!.isAssigned)
          return goals ++ unassigned.map Expr.mvarId!
        return
      catch error =>
        failure := m!"{failure}\n{error.toMessageData}"
        saved.restore
    throwError failure

/-- Close a rule's premises: its renamings first, which fix the kept parts,
then its walks, which fix the translations, then its safety. -/
meta partial def premises (hole : Expr) (goals : List MVarId) : TacticM Unit := do
  let facts ← rewrittenSafety.current (IO.mkRef #[])
  let held ← facts.get
  try
    for goal in goals do
      if ← goal.isAssigned then continue
      let target ← instantiateMVars (← goal.getType)
      if let some (_, renamed, _) := target.eq? then
        if renamed.isAppOf ``RePPL.Ch.Syntax.Binding.PartialRenaming.renameOption then
          if let some pairs ← closeFound hole goal then
            facts.modify (· ++ pairs)
        else if renamed.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Hole.uniform ||
            renamed.isAppOf ``RePPL.Ch.Meaning.Fix.Tail.tailStep then
          discard <| goal.apply (← mkConstWithFreshMVarLevels ``rfl)
        else if renamed.isAppOf ``RePPL.Ch.Meaning.Rewrite.Fallback.fallback? then
          closeFallback goal
      if ← goalIs goal ``RePPL.Ch.Meaning.Fix.Congr.Readable then
        for checked in ← goal.apply (← mkConstWithFreshMVarLevels ``tailRead) do
          withTransparency .all do discard <| checked.apply (← mkConstWithFreshMVarLevels ``rfl)
      if ← goalIs goal ``RePPL.Ch.Meaning.Memo.Translate.Hole.RankVar then
        closeRankVar goal
      if ← goalIs goal ``RePPL.Ch.Meaning.Memo.Translate.SafeReader then
        if ← goal.assumptionCore then continue
        let (_, safe) ← goal.introN 6
        let rest ← safe.withContext do
          try RePPL.Ch.Meaning.Safe.Tactic.safeGoalWith safeRulesWithCalleeFacts safe
          catch error =>
            if error.isRuntime then throw error
            throwError "memo_walk: provide a proof of{indentExpr target}\n{← addMessageContext error.toMessageData}"
        unless rest.isEmpty do throwError "memo: the reader has unmet safety premises"
      if ← goalIs goal ``RePPL.Ch.Meaning.Memo.Translate.Typed.Total then
        if ← goal.assumptionCore then continue
        for found in ← goal.apply (← mkConstWithFreshMVarLevels
            ``RePPL.Ch.Meaning.Memo.Translate.Typed.Closed.total_of) do
          discard <| found.apply (← mkConstWithFreshMVarLevels ``rfl)
    for goal in goals do
      if ← goal.isAssigned then continue
      if ← goalIs goal ``RePPL.Ch.Meaning.Memo.Translate.Translates then walk goal
      else if ← goalIs goal ``RePPL.Ch.Meaning.Memo.Translate.TranslatesValue then walkValue goal
    for goal in goals do
      if ← goal.isAssigned then continue
      if ← goalIs goal ``RePPL.Ch.Meaning.Safe then closeSafe goal
    for goal in goals do
      unless ← goal.isAssigned do
        throwError "memo: a premise is left open{indentExpr (← goal.getType)}"
  finally
    facts.set held

/-- The goal with its phrase written as `rest` with `first` bound in it, closed
by `rule`. -/
meta partial def bindFirst (goal : MVarId) (hole rest first : Expr) (rule : Name) : TacticM Unit :=
    goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let origPhrase := target.getArg! 9
  let instantiated ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.instantiate #[← pushed rest, first]
  let goal ← do
    let certified? ← try
        let (origReady, origEq) ←
          RePPL.Ch.Syntax.Binding.Materialize.Cache.certified origPhrase realizationConfig
        let (instReady, instEq) ←
          RePPL.Ch.Syntax.Binding.Materialize.Cache.certified instantiated realizationConfig
        if origReady == instReady then
          let eqProof ← mkEqTrans origEq (← mkEqSymm instEq)
          let rhsTy := mkAppN target.getAppFn (target.getAppArgs.set! 9 instantiated)
          let family := mkAppN target.getAppFn (target.getAppArgs.set! 9 (.bvar 0))
          let same ← mkCongrArg (.lam `code (← inferType origPhrase) family .default) eqProof
          let fresh ← mkFreshExprSyntheticOpaqueMVar rhsTy
          goal.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) target rhsTy same fresh)
          pure (some fresh.mvarId!)
        else pure none
      catch _ => pure none
    match certified? with
    | some g => pure g
    | none =>
        goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 9 instantiated))
  premises hole (← goal.apply (← mkConstWithFreshMVarLevels rule))

/-- Bind first, by `rule`, what of the phrase reads the table. A read at a key
that mentions no table, found through the phrase's value arguments outside the
binders they hold, is bound once, at the phrase, for all its occurrences at
that key, so the key is read once and nothing around the read is bound. A
phrase with no such read binds an argument that mentions the table, as when
its reads are at keys the argument binds. -/
meta partial def float (goal : MVarId) (hole head : Expr) (rule : Name) : TacticM Unit :=
    goal.withContext do
  withTraceNode `RePPL.memo.compile (fun _ => return m!"float") do
    let context := (← whnfR (← inferType head)).getArg! 0
    let candidates ← valueArguments head context
    let mut read? := none
    for index in candidates do
      let argument := head.getAppArgs[index]!
      unless ← mentionsTable hole argument do continue
      if let some read ← firstRead? hole argument context then
        read? := some read
        break
    if let some read := read? then
      let some key ← readKey? hole read | throwError "memo: not a read{indentExpr read}"
      let bound ← boundType read
      let rest ← rebuild head bound context (abstractRead hole key bound context)
      bindFirst goal hole rest read rule
      return
    let mut failure := m!"memo: no value argument that reads the table translates{indentExpr head}"
    for index in candidates do
      let argument := head.getAppArgs[index]!
      unless ← mentionsTable hole argument do continue
      let saved ← saveState
      try
        bindFirst goal hole (← replaceArgument head index (← boundType argument) context candidates)
          argument rule
        return
      catch error =>
        failure := m!"{failure}\n{error.toMessageData}"
        saved.restore
    if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.force then
      if let some (function, callArg) := application? head.appArg! then
        if ← mentionsTable hole callArg then
          let saved ← saveState
          try
            let bound ← boundType callArg
            let weakFn ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.weaken #[bound, function]
            let headVar ← headVariable context bound
            let rest ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.force
              #[← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.app #[weakFn, headVar]]
            bindFirst goal hole rest callArg rule
            return
          catch error =>
            failure := m!"{failure}\n{error.toMessageData}"
            saved.restore
    throwError failure

/-- Bind first an argument of a call that reads the table, and translate the
call with the bound variable in its place. The callee is not opened: once no
argument reads the table the call is kept, and its safety is the callee's.
The call and the call with its argument bound first are one phrase by the
materialiser's certificates for each, which meet at the callee under the same
written arguments. -/
meta partial def floatCall (goal : MVarId) (hole origCode : Expr) : TacticM Unit :=
    goal.withContext do
  withTraceNode `RePPL.memo.compile (fun _ => return m!"float call") do
    let (ready, readyEq) ←
      RePPL.Ch.Syntax.Binding.Materialize.Cache.certified origCode realizationConfig
    let some (under, levels) := CpsMeta.writtenCall? ready.consumeMData
      | throwError "memo: expected a call with its arguments written out{indentExpr ready}"
    unless under.callee.consumeMData.getAppFn.isConst do
      throwError "memo: the call's callee is not a named program{indentExpr under.callee}"
    let mut chosen? := none
    for index in [0:levels.size] do
      if ← mentionsTable hole levels[index]!.2.2 then
        chosen? := some index
        break
    let some chosen := chosen?
      | throwError "memo: no argument of the call reads the table"
    let (_, bound, first) := levels[chosen]!
    let extended ← mkAppM ``List.cons #[bound, under.target]
    let rest ← CpsMeta.mapCallM (m := MetaM) under extended levels fun index value =>
      if index == chosen then headVariable under.target bound
      else mkAppM ``RePPL.Ch.Syntax.Core.Phrase.weaken #[bound, value]
    let written ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.instantiate #[rest, first]
    let (again, writtenEq) ←
      RePPL.Ch.Syntax.Binding.Materialize.Cache.certified written realizationConfig
    unless again == ready do
      throwError "memo: the call with its argument bound first is written otherwise{indentExpr again}"
    let same ← mkEqTrans readyEq (← mkEqSymm writtenEq)
    let type ← whnfR (← inferType origCode)
    let law := mkAppN (mkConst ``RePPL.Ch.Meaning.Rewrite.LawRefines.of_eq)
      #[type.getArg! 0, type.getArg! 1, origCode, written, same]
    let goal ← codeAt goal origCode
    rewriteBy goal hole (fun refines => refines.apply law)
      (some ``RePPL.Ch.Meaning.Memo.Translate.Translates.bindValue) (alreadyNormalized := true)

/-- Close a translation goal at a promoted general recursion: rewrite it to the
`fix`'s stack loop through a synthesized `Cps.Translate.Translates` certificate
(`Ch.Cps.fix_translates_lawRefines` under promotion), keeping `origCode`
for its source safety premise, and translate the loop's promote through its
total form (`Translates.promoteTotalForm`). Both the `fix` body and the emitted
loop step are materialized by syntax (`Materialize.Cache.certified`) so closed
callees stay unopened in both elaboration and kernel checking. -/
meta partial def promotedLoopWith (goal : MVarId) (hole origCode ctxExpr resultTy code promInnerEq safe : Expr) :
    TacticM Unit := goal.withContext do
  withTraceNode `RePPL.memo.compile (fun _ => return m!"promoted loop") do
    let (cleanStateFix, loopLaw, _) ← certifiedLoop ctxExpr resultTy code
    let lifted := mkApp5 (mkConst ``RePPL.Ch.Meaning.Rewrite.promote_congr_lawRefines)
      ctxExpr resultTy code cleanStateFix loopLaw
    let before ← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines.of_eq #[promInnerEq]
    let law ← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines.trans #[before, lifted]
    let goal ← codeAt goal origCode
    let direct (transGoal : MVarId) (rewrittenSafe : Expr) : TacticM Unit := do
      let saved ← saveState
      try
        premises hole (← transGoal.apply
          (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.Translates.promoteTotal))
        return
      catch err =>
        if err.isRuntime then throw err
        saved.restore
      let pGoals ← transGoal.apply
        (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.Translates.promote)
      let mut codeSafeG? := none
      let mut outSafeG? := none
      let mut innerTransG? := none
      for g in pGoals do
        if ← goalIs g ``RePPL.Ch.Meaning.Memo.Translate.Translates then
          innerTransG? := some g
        else if ← goalIs g ``RePPL.Ch.Meaning.Safe then
          if codeSafeG?.isNone then codeSafeG? := some g else outSafeG? := some g
      let (some codeSafeG, some outSafeG, some innerTransG) := (codeSafeG?, outSafeG?, innerTransG?)
        | throwError "memo: Translates.promote did not yield expected subgoals"
      codeSafeG.assign rewrittenSafe
      walk innerTransG
      let innerType ← instantiateMVars (← innerTransG.getType)
      let carried := innerType.getArg! 1
      let storeTy := mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Carried.store) carried
      let innerOut := (innerType.getArg! 10).consumeMData
      unless innerOut.isAppOfArity ``RePPL.Ch.Syntax.Core.Code.stateFix 6 do
        throwError "memo mass: translated loop is not Code.stateFix{indentExpr innerOut}"
      let outInit := innerOut.getAppArgs[4]!.consumeMData
      let outStep := innerOut.getAppArgs[5]!.consumeMData
      unless (outInit.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.pair ||
            outInit.isAppOf ``RePPL.Ch.Syntax.Core.Val.pair) &&
          outStep.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.outcome do
        throwError "memo mass: unexpected translated stateFix shape\ninit:{indentExpr outInit}\nstep:{indentExpr outStep}"
      let initWeak := outInit.getAppArgs[outInit.getAppNumArgs - 2]!.consumeMData
      unless initWeak.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.weaken do
        throwError "memo mass: unexpected translated stateFix init{indentExpr initWeak}"
      let init₂ := initWeak.appArg!
      let step₂ := outStep.appArg!
      MassMeta.closeStateFixPromoteSafe outSafeG hole storeTy (cleanStateFix.getArg! 1) resultTy
        (cleanStateFix.getArg! 4) init₂ (cleanStateFix.getArg! 5) step₂ rewrittenSafe
    rewriteWith goal (fun refines => refines.apply law) true (some safe) fun trans proof sides => do
      premises hole sides
      let saved ← saveState
      try direct trans proof
      catch err =>
        if err.isRuntime then throw err
        let directErr ← addMessageContext err.toMessageData
        saved.restore
        try
          premises hole (← trans.apply
            (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.Translates.promoteTotalForm))
        catch fallbackErr =>
          if fallbackErr.isRuntime then throw fallbackErr
          throwError "memo: direct promotion failed\n{directErr}\npromotion in total form failed\n{fallbackErr.toMessageData}"

meta partial def promotedLoop (goal : MVarId) (hole origCode head : Expr) : TacticM Unit :=
    goal.withContext do
  let headArgs := head.getAppArgs
  let ctxExpr := headArgs[0]!
  let resultTy := headArgs[1]!
  let rawInner := headArgs.back!
  let (code, innerEq) ← materializeFix rawInner
  let promoteFn := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.promote) ctxExpr resultTy
  let promInnerEq ← mkCongrArg promoteFn innerEq
  let promotedHead := mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.promote) ctxExpr resultTy rawInner
  let outerEq ← mkExpectedTypeHint (← mkEqRefl promotedHead) (← mkEq origCode promotedHead)
  promotedLoopWith goal hole origCode ctxExpr resultTy code (← mkEqTrans outerEq promInnerEq)
    (← certifySafe origCode)

/-- Rewrite the goal's code by a law from it, which `close` proves, leaving the
law's premises, and walk the code it rewrites to, or translate it by `rule`
when one is given. -/
meta partial def rewriteBy (goal : MVarId) (hole : Expr) (close : MVarId → TacticM (List MVarId))
    (rule : Option Name := none) (alreadyNormalized : Bool := false)
    (sourceSafe? : Option Expr := none) : TacticM Unit := do
  rewriteWith goal close alreadyNormalized sourceSafe? fun trans _ sides => do
    let rest ← match rule with
      | some name => trans.apply (← mkConstWithFreshMVarLevels name)
      | none => pure [trans]
    premises hole (sides ++ rest)

end

/-- A translation goal whose code is a renamed phrase, with the renaming
certified by `Materialize.Cache.certified` and rewritten via `Eq.mpr` so the
kernel does not reduce `Phrase.rename`, then walked. -/
meta partial def walkRenamed (goal : MVarId) : TacticM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let code := target.getArg! 9
  let certified? ← try
      let (renamed, eqProof) ←
        RePPL.Ch.Syntax.Binding.Materialize.Cache.certified code realizationConfig
      if renamed == code then
        pure (some goal)
      else
        let rhsTy := mkAppN target.getAppFn (target.getAppArgs.set! 9 renamed)
        let family := mkAppN target.getAppFn (target.getAppArgs.set! 9 (.bvar 0))
        let same ← mkCongrArg (.lam `code (← inferType code) family .default) eqProof
        let fresh ← mkFreshExprSyntheticOpaqueMVar rhsTy
        goal.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) target rhsTy same fresh)
        pure (some fresh.mvarId!)
    catch _ => pure none
  if let some fresh := certified? then
    walk fresh
    return
  let some renamed ← pushMap? code | return ← walk goal
  Meta.check renamed
  unless ← confirmed code renamed do
    throwError "memo: the renamed phrase is not the renaming's{indentExpr renamed}"
  walk (← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 9 renamed)))

/-- Close `Sharpens swap code ?step` (`Recursive.Sharpens`) by materializing the
swap renaming into the translated body (`Materialize.Cache.certified`). -/
meta partial def closeSharpens (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let arguments := target.getAppArgs
  unless arguments.size == 7 do
    throwError "memo: unexpected Sharpens arity{indentExpr target}"
  let renamedExpr ← mkAppOptM ``RePPL.Ch.Syntax.Core.Phrase.rename
    #[some arguments[0]!, none, some arguments[5]!, some arguments[1]!, some arguments[2]!]
  let (step, proof) ← try
      RePPL.Ch.Syntax.Binding.Materialize.Cache.certified renamedExpr realizationConfig
    catch _ =>
      let fallback ← match ← (try pushMap? renamedExpr catch _ => pure none) with
        | some pushed => pure pushed
        | none => pure renamedExpr
      pure (fallback, ← mkEqRefl fallback)
  unless ← isDefEq arguments[6]! step do
    throwError "memo: the sharpened step has another type{indentExpr step}"
  goal.assign (← mkExpectedTypeHint proof target)

end RePPL.Inference.Memo.Compile

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
