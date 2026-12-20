module

public import RePPL.Inference.Memo.Compile.Hole
public meta import RePPL.Inference.Memo.Compile.Hole
public import RePPL.Inference.Memo.Compile.Safe
public meta import RePPL.Inference.Memo.Compile.Safe
public meta import RePPL.Ch.Surface.Strengthen.ListFold
public import RePPL.Ch.Meaning.Rewrite.Value
public import RePPL.Ch.Meaning.Fold.TabulateM
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

export RePPL.Ch.Surface.Strengthen (application? abstraction? listFold?)

/-- Close `renameOption phrase drop = some ?kept` through the hole: strengthen
the phrase by syntax, and where the hole embeds back by a total renaming,
certify the renaming equation without kernel evaluation of `renameOption` and
derive source safety from target safety. -/
meta def closeFound (hole : Expr) (goal : MVarId) : TacticM (Option (Array (Expr × Expr))) :=
    goal.withContext do
  withTraceNode `RePPL.memo.compile (fun _ => return m!"strengthen") do
    let target ← instantiateMVars (← goal.getType)
    let some (_, renamed, expected) := target.eq? | throwError "memo: not a renaming premise"
    unless renamed.isAppOfArity ``RePPL.Ch.Syntax.Binding.PartialRenaming.renameOption 5 do
      throwError "memo: not a renaming premise{indentExpr target}"
    let rArgs := renamed.getAppArgs
    let some (candidate, core?) ← strengthenHoleCore hole rArgs[2]!
      | throwError "memo: the phrase reads a dropped variable"
    let phraseTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Phrase) rArgs[3]! rArgs[1]!
    unless ← isDefEq expected (mkApp2 (mkConst ``Option.some [Level.zero]) phraseTy candidate) do
      throwError "memo: the strengthened phrase has another type{indentExpr candidate}"
    let renamed ← instantiateMVars renamed
    let expected ← instantiateMVars expected
    if renamed.hasMVar || expected.hasMVar then throwError "memo: the renaming premise is not ground"
    let dropExpr := peelEta rArgs[4]!
    if dropExpr.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Hole.drop 5 then
      let dArgs := dropExpr.getAppArgs
      if let some (bSrc, bTgt, back, backProof) ← holeBack? dArgs[4]! then
        let rawRenamed := mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.rename)
          bTgt rArgs[1]! candidate bSrc back
        if let some sameEq ← (try some <$> certifyRenameEq rawRenamed rArgs[2]! catch _ => pure none) then
          let foundProof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Back.renameOption)
            #[dArgs[0]!, dArgs[1]!, bSrc, bTgt, dArgs[4]!, back, backProof,
              rArgs[1]!, rArgs[2]!, candidate, sameEq]
          goal.assign (← mkExpectedTypeHint foundProof target)
          let keptSafeStmt := mkUnivSafeStmt bTgt rArgs[1]! candidate
          let keptMVar ← mkFreshExprSyntheticOpaqueMVar keptSafeStmt
          closeSafe keptMVar.mvarId!
          let keptSafe ← instantiateMVars keptMVar
          let codeSafeStmt := mkUnivSafeStmt bSrc rArgs[1]! rArgs[2]!
          let codeSafe := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Back.safe)
            #[dArgs[0]!, dArgs[1]!, bSrc, bTgt, dArgs[4]!, back, backProof,
              rArgs[1]!, rArgs[2]!, candidate, sameEq, keptSafe]
          return some #[(keptSafeStmt, keptSafe), (codeSafeStmt, codeSafe)]
      else if let some core := core? then
        if let some (eErased, eSrc, eTgt, toSource, toTarget, embedProof) ← holeEmbed? dArgs[4]! then
          let rawSrc := mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.rename)
            eErased rArgs[1]! core eSrc toSource
          let rawTgt := mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.rename)
            eErased rArgs[1]! core eTgt toTarget
          let sameSrc? ← try some <$> certifyRenameEq rawSrc rArgs[2]! catch _ => pure none
          let sameTgt? ← try some <$> certifyRenameEq rawTgt candidate catch _ => pure none
          if let (some sameSrc, some sameTgt) := (sameSrc?, sameTgt?) then
            let foundProof := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Embed.renameOption)
              #[dArgs[0]!, dArgs[1]!, eErased, eSrc, eTgt, dArgs[4]!, toSource, toTarget, embedProof,
                rArgs[1]!, core, rArgs[2]!, candidate, sameSrc, sameTgt]
            goal.assign (← mkExpectedTypeHint foundProof target)
            let coreSafeStmt := mkUnivSafeStmt eErased rArgs[1]! core
            let coreMVar ← mkFreshExprSyntheticOpaqueMVar coreSafeStmt
            closeSafe coreMVar.mvarId!
            let coreSafe ← instantiateMVars coreMVar
            let keptSafeStmt := mkUnivSafeStmt eTgt rArgs[1]! candidate
            let keptSafe := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Embed.safeTarget)
              #[dArgs[0]!, dArgs[1]!, eErased, eSrc, eTgt, dArgs[4]!, toSource, toTarget, embedProof,
                rArgs[1]!, core, candidate, sameTgt, coreSafe]
            let codeSafeStmt := mkUnivSafeStmt eSrc rArgs[1]! rArgs[2]!
            let codeSafe := mkAppN (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Hole.Embed.safeSource)
              #[dArgs[0]!, dArgs[1]!, eErased, eSrc, eTgt, dArgs[4]!, toSource, toTarget, embedProof,
                rArgs[1]!, core, rArgs[2]!, sameSrc, coreSafe]
            return some #[(keptSafeStmt, keptSafe), (codeSafeStmt, codeSafe)]
    unless ← confirmed renamed expected do
      throwError "memo: cannot verify this renaming. For a symbolic operation with one phrase \
        argument, register its substitution theorem with @[phrase_subst].{indentExpr candidate}"
    goal.assign (← mkExpectedTypeHint (← mkEqRefl expected) target)
    return none

/-- The goal with the phrase at an argument replaced by its kernel head. -/
meta def headAt (goal : MVarId) (index : Nat) : MetaM (MVarId × Expr) := do
  let target ← instantiateMVars (← goal.getType)
  let current := target.getArg! index
  let stripped := current.consumeMData
  if let .const name _ := stripped.getAppFn then
    if (← getEnv).isConstructor name then
      return (goal, stripped)
  let head := (← evaluate stripped).consumeMData
  if head == stripped then return (goal, head)
  let arguments := target.getAppArgs.set! index head
  return (← goal.replaceTargetDefEq (mkAppN target.getAppFn arguments), head)

/-- The goal with its phrase, the ninth argument, written as `written`, which
the kernel takes for the same phrase when it checks the proof. -/
meta def codeAt (goal : MVarId) (written : Expr) : MetaM MVarId := do
  let target ← instantiateMVars (← goal.getType)
  goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 9 written))

/-- A recursion whose body is a state loop's, written as the loop: its step is
the body's first computation strengthened past `again` by syntax, and the
kernel confirms the loop it rebuilds. -/
meta def stateLoop (goal : MVarId) (head : Expr) : MetaM (MVarId × Expr) := goal.withContext do
  let arguments := head.getAppArgs
  let initial := arguments[arguments.size - 2]!
  let body ← evaluate arguments[arguments.size - 1]!
  unless body.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.bind do return (goal, head)
  let bodyArguments := body.getAppArgs
  let first := bodyArguments[bodyArguments.size - 2]!
  let type ← whnfR (← inferType first)
  let current ← contextTypes (type.getArg! 0)
  let some step ← (try strengthenSyntax current 1 first (pushes := true) catch _ => pure none) | return (goal, head)
  let some loop ← (try some <$> mkAppM ``RePPL.Ch.Syntax.Core.Code.stateFix #[initial, step]
    catch _ => pure none) | return (goal, head)
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) loop head) do
    return (goal, head)
  let target ← instantiateMVars (← goal.getType)
  return (← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 9 loop)), loop)

/-- Whether a phrase mentions a variable dropped by the hole, so that the hole
keeps no form of it. -/
meta def mentionsTable (hole phrase : Expr) : MetaM Bool := do
  let kept ← try strengthenHole hole phrase catch _ => pure none
  return kept.isNone

/-- A value whose head applies an abstraction, as `(written, reduced, law)`:
the value with the functions on its head's spine at their kernel heads, the
kernel head of what it reduces to, and the law that the first refines to the
second. An application's function is reduced first, an abstraction it reduces
to is applied (`beta_lawRefines`), and what that gives is reduced again. -/
meta partial def reduceHead? (value : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let value ← evaluate value
  let some (function, argument) := application? value | return none
  let applying (function : Expr) : Expr :=
    mkAppN value.getAppFn (value.getAppArgs.set! (value.getAppNumArgs - 2) function)
  let (written, function, first?) ← match ← reduceHead? function with
    | some (written, reduced, law) =>
        pure (applying written, reduced,
          some (← mkAppM ``RePPL.Ch.Meaning.Rewrite.Value.app_function_lawRefines #[law, argument]))
    | none =>
        let function ← evaluate function
        pure (applying function, function, none)
  let some body := abstraction? function | return none
  let reduced ← pushed (← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.instantiate #[body, argument])
  let applied ← mkExpectedTypeHint
    (← mkAppM ``RePPL.Ch.Meaning.Rewrite.beta_lawRefines #[body, argument])
    (← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines #[applying function, reduced])
  let law ← match first? with
    | some first => mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines.trans #[first, applied]
    | none => pure applied
  match ← reduceHead? reduced with
  | some (_, further, more) =>
      let more ← mkExpectedTypeHint more
        (← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines #[reduced, further])
      return some (written, further, ← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines.trans #[law, more])
  | none => return some (written, reduced, law)

/-- A `tabulate`'s shape and first index, when the shape is known and has one:
where the sequential tabulate it rewrites to takes its seed. -/
meta def firstLane? (value : Expr) : MetaM (Option (Expr × Expr)) := do
  unless value.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.tabulate do return none
  let shape := value.getArg! 1
  let found ← whnf (mkApp (mkConst ``RePPL.Ch.Surface.Derived.TabulateM.first?) shape)
  unless found.isAppOfArity ``Option.some 2 do return none
  return some (shape, (← instantiateMVars found.appArg!).headBeta)

/-- A bind of a returned abstraction that reads the table, as `(written,
law)`: the bind with its source and the abstraction at their kernel heads, and
the law that it refines to its continuation at the abstraction. No rule
translates a returned abstraction that reads, so its uses are reduced. -/
meta def bindAbstraction? (hole code : Expr) : MetaM (Option (Expr × Expr)) := do
  unless code.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.bind do return none
  let arguments := code.getAppArgs
  let source ← evaluate arguments[arguments.size - 2]!
  unless source.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.ret do return none
  let value ← evaluate source.appArg!
  unless (abstraction? value).isSome do return none
  unless ← mentionsTable hole value do return none
  let returned := mkAppN source.getAppFn (source.getAppArgs.set! (source.getAppNumArgs - 1) value)
  return some (mkAppN code.getAppFn (arguments.set! (arguments.size - 2) returned),
    ← mkAppM ``RePPL.Ch.Meaning.Rewrite.Value.bind_ret_lawRefines #[value, arguments[arguments.size - 1]!])

/-- The type a value phrase has. -/
meta def boundType (value : Expr) : MetaM Expr := do
  let judgment ← whnfR ((← whnfR (← inferType value)).getArg! 1)
  unless judgment.isAppOfArity ``RePPL.Ch.Syntax.Core.Judgment.val 1 do
    throwError "memo: not a value{indentExpr value}"
  return judgment.appArg!

/-- The fresh head variable of a context extended by a type. -/
meta def headVariable (context bound : Expr) : MetaM Expr := do
  mkAppM ``RePPL.Ch.Syntax.Core.Phrase.var
    #[← mkAppOptM ``RePPL.Ch.Syntax.Core.Var.head #[some context, some bound]]

/-- The explicit arguments of a value's constructor that are values in the
value's own context. -/
meta def valueArguments (value context : Expr) : MetaM (List Nat) := do
  let .const name _ := value.getAppFn | return []
  unless (← getEnv).isConstructor name do return []
  let info ← getFunInfoNArgs value.getAppFn value.getAppArgs.size
  let mut found := []
  for index in [0:value.getAppArgs.size] do
    unless info.paramInfo[index]!.binderInfo.isExplicit do continue
    let type ← whnfR (← inferType value.getAppArgs[index]!)
    unless type.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do continue
    unless type.getArg! 0 == context || (← isDefEq (type.getArg! 0) context) do continue
    unless (← whnfR (type.getArg! 1)).isAppOf ``RePPL.Ch.Syntax.Core.Judgment.val do continue
    found := found ++ [index]
  return found

/-- A phrase of a context that extends `context` by binders, weakened past
`bound` at the head of `context`, beneath those binders. -/
meta def weakenBeneath (phrase bound context : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← inferType phrase)
  unless type.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do return none
  let mut source ← whnfR (type.getArg! 0)
  let mut binders := #[]
  while source != context && !(← isDefEq source context) do
    unless source.isAppOfArity ``List.cons 3 do return none
    binders := binders.push (source.getArg! 1)
    source ← whnfR source.appArg!
  let mut inner := context
  let mut outer ← mkAppM ``List.cons #[bound, context]
  let mut map ← mkAppOptM ``RePPL.Ch.Syntax.Binding.Renaming.weaken #[some context, some bound]
  for binder in binders.reverse do
    map ← mkAppOptM ``RePPL.Ch.Syntax.Binding.Renaming.lift #[some inner, some outer, some binder, some map]
    inner ← mkAppM ``List.cons #[binder, inner]
    outer ← mkAppM ``List.cons #[binder, outer]
  return some (← mkAppOptM ``RePPL.Ch.Syntax.Core.Phrase.rename
    #[some inner, some (type.getArg! 1), some phrase, some outer, some map])

/-- The phrase with one argument replaced by the fresh head variable, its other
phrases weakened past it, each beneath the binders it holds, and its context
extended by it. -/
meta def replaceArgument (value : Expr) (chosen : Nat) (bound context : Expr) (values : List Nat) :
    MetaM Expr := do
  let extended ← mkAppM ``List.cons #[bound, context]
  let mut arguments := #[]
  for index in [0:value.getAppArgs.size] do
    let argument := value.getAppArgs[index]!
    if index == chosen then arguments := arguments.push (← headVariable context bound)
    else if values.contains index then
      arguments := arguments.push (← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.weaken #[bound, argument])
    else if isContextType (← whnfR (← inferType argument)) &&
        (argument == context || (← isDefEq argument context)) then
      arguments := arguments.push extended
    else if let some weakened ← weakenBeneath argument bound context then
      arguments := arguments.push weakened
    else arguments := arguments.push argument
  let replaced := mkAppN value.getAppFn arguments
  Meta.check replaced
  return replaced

/-- The type of a constant's applications, beneath its binders. -/
meta def codomain : Expr → Expr
  | .forallE _ _ body _ => codomain body
  | other => other

/-- `term` with each closed grade a definition computes, as a `Grade.join` of
constructors, replaced by the constructor the kernel reduces it to. A grade
that reduces to no constructor, as one with a variable, stays. -/
meta partial def canonicalGrades (term : Expr) : MetaM Expr := do
  let environment ← getEnv
  let context ← getLCtx
  let reduceGrade? (part : Expr) : Option Expr :=
    match part.getAppFn with
    | .const name _ =>
        if part.hasLooseBVars || part.hasMVar || environment.isConstructor name then none
        else if !(environment.find? name).any (fun info =>
            (codomain info.type).isConstOf ``RePPL.Ch.Syntax.Type.Grade) then none
        else match Kernel.whnf environment context part with
          | .ok value =>
              if value.isConstOf ``RePPL.Ch.Syntax.Type.Grade.prob ||
                  value.isConstOf ``RePPL.Ch.Syntax.Type.Grade.sfin then some value
              else none
          | .error _ => none
    | _ => none
  let rec visit (e : Expr) : StateRefT (Lean.PersistentHashMap Expr Expr) MetaM Expr := do
    if let some cached := (← get).find? e then return cached
    let res ← do
      if let some g := reduceGrade? e then pure g
      else if e.isAppOfArity ``RePPL.Ch.Meaning.Memo.Recursive.certifiedFetch 5 then
        let args := e.getAppArgs
        let c' ← visit args[3]!
        if c' == args[3]! then pure e
        else pure (mkAppN e.getAppFn (args.set! 3 c'))
      else if e.isAppOfArity ``RePPL.Ch.Meaning.Memo.Recursive.certifiedFetchCode 6 then
        let args := e.getAppArgs
        let c' ← visit args[4]!
        if c' == args[4]! then pure e
        else pure (mkAppN e.getAppFn (args.set! 4 c'))
      else match e with
        | .app fn arg =>
            let fn' ← visit fn
            let arg' ← visit arg
            if fn' == fn && arg' == arg then pure e else pure (.app fn' arg')
        | .lam n dom body bi =>
            let dom' ← visit dom
            let body' ← visit body
            if dom' == dom && body' == body then pure e else pure (.lam n dom' body' bi)
        | .letE n ty val body nd =>
            let ty' ← visit ty
            let val' ← visit val
            let body' ← visit body
            if ty' == ty && val' == val && body' == body then pure e
            else pure (.letE n ty' val' body' nd)
        | .mdata d inner =>
            let inner' ← visit inner
            if inner' == inner then pure e else pure (.mdata d inner')
        | _ => pure e
    modify (·.insert e res)
    return res
  (visit term).run' {}

/-- The key of a read of the table at a key that mentions no dropped variable. -/
meta def readKey? (hole phrase : Expr) : MetaM (Option Expr) := do
  unless phrase.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.app do return none
  let arguments := phrase.getAppArgs
  let function ← evaluate arguments[arguments.size - 2]!
  let key := arguments[arguments.size - 1]!
  unless function.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.var do return none
  unless (← variableIndex function.appArg!) == (← tablePosition hole) do return none
  if ← mentionsTable hole key then return none
  return some (← normalize key)

/-- The first read at a key that mentions no table, through value arguments in
the phrase's own context. -/
meta partial def firstRead? (hole phrase context : Expr) : MetaM (Option Expr) := do
  let phrase ← evaluate phrase
  if (← readKey? hole phrase).isSome then return some phrase
  for index in ← valueArguments phrase context do
    let argument := phrase.getAppArgs[index]!
    unless ← mentionsTable hole argument do continue
    if let some read ← firstRead? hole argument context then return some read
  return none

/-- The phrase in its context extended by `bound`, each value argument in its
own context given by `inner`, and each other phrase weakened beneath the
binders it holds. A phrase holding a phrase in another context is not rebuilt. -/
meta def rebuild (phrase bound context : Expr) (inner : Expr → MetaM Expr) : MetaM Expr := do
  let extended ← mkAppM ``List.cons #[bound, context]
  let values ← valueArguments phrase context
  let mut arguments := #[]
  for index in [0:phrase.getAppArgs.size] do
    let argument := phrase.getAppArgs[index]!
    let type ← whnfR (← inferType argument)
    if values.contains index then arguments := arguments.push (← inner argument)
    else if type.isAppOf ``RePPL.Ch.Syntax.Core.Phrase then
      let some weakened ← weakenBeneath argument bound context
        | throwError "memo: the phrase holds a phrase of another context{indentExpr phrase}"
      arguments := arguments.push weakened
    else if isContextType type && (argument == context || (← isDefEq argument context)) then
      arguments := arguments.push extended
    else arguments := arguments.push argument
  let rebuilt := mkAppN phrase.getAppFn arguments
  Meta.check rebuilt
  return rebuilt

/-- The phrase past a fresh variable bound to the read at `key`, each read at
`key` outside binders written as that variable. -/
meta partial def abstractRead (hole key bound context phrase : Expr) : MetaM Expr := do
  let phrase ← evaluate phrase
  if let some found ← readKey? hole phrase then
    if found == key then return ← headVariable context bound
  let weakened ← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.weaken #[bound, phrase]
  unless ← mentionsTable hole phrase do return weakened
  try rebuild phrase bound context (abstractRead hole key bound context)
  catch _ => return weakened

/-- Peel outer substitutions, calls, and non-constructor definitions from `term`
until `stop` holds of the body (and `disallow` does not). Returns either
`(none, headBody, term = headBody)` or
`(some (src, tgt, judg, env), headBody, term = Phrase.subst src judg headBody tgt env)`. -/
meta partial def peelToHead (stop disallow : Expr → Bool) (term : Expr) (fuel : Nat := 16) :
    MetaM (Option (Option (Expr × Expr × Expr × Expr) × Expr × Expr)) := do
  let start := term.consumeMData
  if disallow start then return none
  if stop start then return some (none, start, ← mkEqRefl term)
  let mut cur := start
  let mut state? : Option (Expr × Expr × Expr × Expr × Expr) := none
  for _ in [0:fuel] do
    if disallow cur then return none
    if stop cur then
      match state? with
      | none =>
          let directEq ← mkExpectedTypeHint (← mkEqRefl cur) (← mkEq term cur)
          return some (none, cur, directEq)
      | some (src, tgt, judg, env, proof) =>
          let currentTerm := mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst)
            src judg cur tgt env
          let rhs := (← inferType proof).getArg! 2
          let curEq ← mkExpectedTypeHint (← mkEqRefl currentTerm) (← mkEq rhs currentTerm)
          return some (some (src, tgt, judg, env), cur, ← mkEqTrans proof curEq)
    if let some inner := RePPL.Ch.Surface.Under.read? cur then
      match state? with
      | none =>
          let stepProof ← mkExpectedTypeHint (← mkEqRefl inner.term) (← mkEq term inner.term)
          state? := some (inner.source, inner.target, inner.judgment, inner.environment, stepProof)
      | some (src, tgt, judg, env, proof) =>
          let wrappedInner := mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst)
            src judg inner.term tgt env
          let rhs := (← inferType proof).getArg! 2
          let defEqStep ← mkExpectedTypeHint (← mkEqRefl wrappedInner) (← mkEq rhs wrappedInner)
          let compStep ← mkAppOptM ``RePPL.Ch.Syntax.Core.Phrase.subst_comp
            #[some inner.source, some judg, some inner.body, some inner.target, some tgt,
              some inner.environment, some env]
          let nextEnv := mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.comp)
            #[inner.source, inner.target, tgt, inner.environment, env]
          state? := some (inner.source, tgt, judg, nextEnv,
            ← mkEqTrans (← mkEqTrans proof defEqStep) compStep)
      cur := inner.body.consumeMData
    else
      let .const headName _ := cur.getAppFn | return none
      if headName == ``RePPL.Ch.Syntax.Core.Phrase.rename ||
          headName == ``RePPL.Ch.Syntax.Core.Phrase.weaken ||
          headName == ``RePPL.Ch.Syntax.Core.Phrase.walk ||
          (← getEnv).isConstructor headName then
        return none
      let some unfolded ← unfoldDefinition? cur | return none
      cur := unfolded.consumeMData
  return none

/-- Materialize the inner `fix` of a promoted recursion without unfolding closed
callees inside its body, returning `(fixCode, rawInner = fixCode)`. -/
meta partial def materializeFix (rawInner : Expr) : MetaM (Expr × Expr) := do
  let isFix (e : Expr) : Bool := e.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fix
  let isStateFix (e : Expr) : Bool := e.isAppOf ``RePPL.Ch.Syntax.Core.Code.stateFix
  if let some (env?, fixBody, peelEq) ← peelToHead isFix isStateFix rawInner then
    let toMat := match env? with
      | none => fixBody
      | some (src, tgt, judg, env) =>
          mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst) src judg fixBody tgt env
    let (ready, matEq) ←
      RePPL.Ch.Syntax.Binding.Materialize.Cache.certified toMat cpsMaterializeConfig
    return (ready, ← mkEqTrans peelEq matEq)
  let (ready, matEq) ←
    RePPL.Ch.Syntax.Binding.Materialize.Cache.certified rawInner cpsMaterializeConfig
  return (ready, matEq)

/-- A forced thunk, or a forced application of an abstraction, as `(written,
law)`: the force with its suspension reduced at the head, and the law refining
it to what it suspends. -/
meta def forceReduced? (code : Expr) : MetaM (Option (Expr × Expr)) := do
  unless code.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.force do return none
  let arguments := code.getAppArgs
  let rawSuspended := arguments.back!
  let suspended ← evaluate rawSuspended
  if suspended.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.thunk then
    let written := mkAppN code.getAppFn (arguments.set! (arguments.size - 1) suspended)
    return some (written, ← mkAppM ``RePPL.Ch.Meaning.Rewrite.force_thunk_lawRefines #[suspended.appArg!])
  if let some (writtenSusp, reducedSusp, suspLaw) ← reduceHead? rawSuspended then
    let written := mkAppN code.getAppFn (arguments.set! (arguments.size - 1) writtenSusp)
    let congrLaw ← mkAppM ``RePPL.Ch.Meaning.Rewrite.force_congr_lawRefines #[suspLaw]
    let reducedEval ← evaluate reducedSusp
    if reducedEval.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.thunk then
      let thunkLaw ← mkAppM ``RePPL.Ch.Meaning.Rewrite.force_thunk_lawRefines #[reducedEval.appArg!]
      return some (written, ← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines.trans #[congrLaw, thunkLaw])
    return some (written, congrLaw)
  return none

/-- Expose the suspension and callee of a `Phrase.force` at their kernel heads. -/
meta def exposeForceCall (goal : MVarId) (head : Expr) : MetaM (MVarId × Expr) := do
  let arguments := head.getAppArgs
  let suspended ← evaluate arguments.back!
  if let some (function, _) := application? suspended then
    let function ← evaluate function
    let appArgs := suspended.getAppArgs
    let suspended' := mkAppN suspended.getAppFn (appArgs.set! (appArgs.size - 2) function)
    let head' := mkAppN head.getAppFn (arguments.set! (arguments.size - 1) suspended')
    return (← codeAt goal head', head')
  let head' := mkAppN head.getAppFn (arguments.set! (arguments.size - 1) suspended)
  return (← codeAt goal head', head')

meta def isGeneralFix (rawInner : Expr) : MetaM Bool := do
  let isFix (e : Expr) : Bool := e.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fix
  let isStateFix (e : Expr) : Bool := e.isAppOf ``RePPL.Ch.Syntax.Core.Code.stateFix
  return (← peelToHead isFix isStateFix rawInner).isSome

meta partial def exposePromotedFix? (origCode : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let isPromote (e : Expr) : Bool := e.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.promote 3
  let some (env?, promBody, peelEq) ← peelToHead isPromote (fun _ => false) origCode
    | return none
  let promArgs := promBody.getAppArgs
  let (ctxExpr, resultTy, rawInner, outerEq) ← match env? with
    | none => pure (promArgs[0]!, promArgs[1]!, promArgs[2]!, peelEq)
    | some (src, tgt, judg, env) => do
        let resTy := promArgs[1]!
        let sfinJudg := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Judgment.code)
          (mkConst ``RePPL.Ch.Syntax.Type.Grade.sfin) resTy
        let innerSubst := mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst)
          src sfinJudg promArgs[2]! tgt env
        let promotedSubst := mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.promote)
          tgt resTy innerSubst
        let lhs := mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst) src judg promBody tgt env
        let pushEq ← mkExpectedTypeHint (← mkEqRefl promotedSubst) (← mkEq lhs promotedSubst)
        pure (tgt, resTy, innerSubst, ← mkEqTrans peelEq pushEq)
  unless ← isGeneralFix rawInner do return none
  let (fixCode, innerEq) ← materializeFix rawInner
  unless fixCode.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.fix do return none
  let promoteFn := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.promote) ctxExpr resultTy
  let promInnerEq ← mkCongrArg promoteFn innerEq
  return some (ctxExpr, resultTy, fixCode, ← mkEqTrans outerEq promInnerEq)

end RePPL.Inference.Memo.Compile

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
