import Lean

/-! Constructor equations for structurally recursive definitions.

Lean derives a recursive definition's equation lemmas from its unfolding
equation `f.eq_def`, which it proves by splitting an arbitrary argument into
every constructor. For a definition with dozens of arms over an indexed family
that split costs seconds, and every module that unfolds the definition without
importing one that already did pays it again. At a known constructor the arm is
definitional, so its equation checks by `rfl` in milliseconds.

`arm_equations f` states the equation of each arm of `f`, at the constructor of
`f`'s recursive argument that the arm matches, proves each by `rfl`, and records
them as `f.eq_1 … f.eq_n` in the order of the arms. An arm that splits into
several equations is described below.

The command relies on one mechanism of Lean's equation generator, checked on
Lean 4.34.1. The names `f.eq_i` are reserved for `f`'s equation lemmas, and
`Lean.Meta.getEqnsFor?` first asks `alreadyGenerated?`, which returns `f.eq_1`
and every consecutive `f.eq_i` present in the environment instead of generating
them. So `simp only [f]`, `rw [f]` and `dsimp only [f]` use these lemmas, and
`f.eq_def` is never proved. The lemmas are realized with `realizeConst`, as
Lean realizes its own, so modules that realize them independently agree on
import.

Because the lemmas take Lean's names, they state what Lean would: the
equations follow the arms in order, with Lean's binders in Lean's order. Lean
numbers one equation per arm, so the command refuses, naming the arm, a
definition whose arms are not one constructor each: an arm whose recursive
argument is a wildcard or a nested pattern, and an arm that matches another
argument against a pattern.

An arm whose body is one `match` on variables has one equation per
alternative, numbered in place among the arms. The command splits the arm's
goal with Lean's own `Split.splitMatch`, whose substitutions set the order of
the binders and of a fallthrough's overlap hypotheses, and states each case as
`Lean.Elab.Eqns.saveEqn` does, which is private to its module and so is
restated here. A case without hypotheses holds by `rfl`. A fallthrough holds by
cases on the variables its hypotheses equate with constructors, each case by
`rfl` or by contradicting a hypothesis, which is the one split Lean's generator
pays for that arm. The command refuses an arm whose body holds any other
`match` that Lean splits, including `nomatch`: one below the top of the body,
one on a term that is not a variable, and one inside an alternative of the
split match.

`#check_arm_equations f` checks that claim on a definition that has no
equations yet: it asks Lean to generate them and compares each with the
statement `arm_equations f` would give. Once a module states a definition's
equations, every importer sees them, so to check `Phrase.eval`, copy its module
to a scratch file without the `arm_equations` line and end it with
`#check_arm_equations Phrase.eval`.
-/

open Lean Meta Elab Command

namespace RePPL.ArmEquations

/-- `e` without metadata, which Lean's statements carry on
inaccessible patterns and definitions on borrowed arguments. -/
private partial def eraseMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ body => some (eraseMData body)
    | _ => none

/-- Replace each fvar of `sources` by the matching image in `targets`, until no
source remains, which takes at most one pass per source. -/
private def substitute (sources targets : Array Expr) (e : Expr) : Expr := Id.run do
  let mut e := e
  for _ in [:sources.size + 1] do
    unless sources.any fun source => e.containsFVar source.fvarId! do
      return e
    e := e.replaceFVars sources targets
  return e

/-- Whether Lean's equation generator splits `e`, a subterm of an arm's body:
a `match` under no binder its discriminants depend on, with a free variable
among them (`Lean.Elab.Eqns.findMatchToSplit?`). -/
private def splitsInto (env : Environment) (e : Expr) : Bool :=
  !e.hasLooseBVars && match isMatcherAppCore? env e with
    | some info => e.getAppArgs[info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs].any Expr.isFVar
    | none => false

/-- The `match` at the top of `e` that Lean's generator splits, if any. -/
private def topSplit? (e : Expr) : MetaM (Option MatcherApp) := do
  let e := e.consumeMData
  if splitsInto (← getEnv) e then matchMatcherApp? e else return none

/-- Close `goal` by assigning it `rfl` when its sides agree. -/
private def closesByRfl (goal : MVarId) : MetaM Bool :=
  goal.withContext <| commitWhen do
    let type ← whnfR (← goal.getType)
    if let some (_, left, right) := type.eq? then
      if ← isDefEq left right then
        goal.assign (← mkEqRefl left)
        return true
    else if let some (leftType, left, rightType, right) := type.heq? then
      if (← isDefEq leftType rightType) && (← isDefEq left right) then
        goal.assign (← mkHEqRefl left)
        return true
    return false

/-- Close `goal` from `hypothesis`, an overlap hypothesis `∀ …, … → False`
whose equations all hold by `rfl` in `goal`'s case. -/
private def refutes (goal : MVarId) (hypothesis : Expr) : MetaM Bool :=
  goal.withContext <| commitWhen do
    try
      let subgoals ← (← goal.exfalso).apply hypothesis
      let heqs ← subgoals.filterM fun subgoal => return (← subgoal.getType).isAppOf ``HEq
      let eqs ← subgoals.filterM fun subgoal => return (← subgoal.getType).isAppOf ``Eq
      for subgoal in heqs ++ eqs do
        unless ← closesByRfl subgoal do return false
      subgoals.allM (·.isAssigned)
    catch _ => return false

/-- Close `goal`, a fallthrough's equation, by cases on `targets` in turn, each
case by contradicting one of `hypotheses` or by `rfl`. -/
private partial def closeByCases (goal : MVarId) (hypotheses : Array Expr) (targets : List Expr) :
    MetaM Unit := do
  let target :: rest := targets.filter Expr.isFVar
    | throwError "arm_equations: a case of a fallthrough equation does not hold by rfl{indentExpr (← goal.getType)}"
  for case in ← goal.cases target.fvarId! do
    let hypotheses := hypotheses.map case.subst.apply
    unless (← hypotheses.anyM (refutes case.mvarId ·)) || (← closesByRfl case.mvarId) do
      closeByCases case.mvarId hypotheses (rest.map case.subst.apply)

/-- The statement Lean saves for `goal`, as `Lean.Elab.Eqns.saveEqn` forms it:
the target over the variables it needs and their dependencies, in context
order, and over every hypothesis that mentions them and is not a substitution
left over. -/
private partial def savedStatement (goal : MVarId) : MetaM Expr := goal.withContext do
  let target ← goal.getType'
  let lctx ← getLCtx
  let fvarState := collectFVars {} target
  let fvarState ← lctx.foldrM (init := fvarState) fun decl fvarState => do
    if fvarState.fvarSet.contains decl.fvarId then
      return collectFVars fvarState (← instantiateMVars decl.type)
    else
      return fvarState
  let mut fvarIdSet := fvarState.fvarSet
  let mut fvarIds ← sortFVarIds fvarState.fvarSet.toArray
  let mut modified := true
  while modified do
    modified := false
    for decl in lctx do
      unless fvarIdSet.contains decl.fvarId do
        if ← isProp decl.type then
          let type ← instantiateMVars decl.type
          unless ← irrelevant fvarIdSet type do
            modified := true
            (fvarIdSet, fvarIds) ← push fvarIdSet fvarIds decl
  mkForallFVars (fvarIds.map mkFVar) target
where
  irrelevant (fvarIdSet : FVarIdSet) (type : Expr) : MetaM Bool := do
    if (type.find? fun e => e.isFVar && fvarIdSet.contains e.fvarId!).isNone then
      return true
    if let some (_, lhs, rhs) := type.eq? then
      return (lhs.isFVar && !fvarIdSet.contains lhs.fvarId!) ||
        (rhs.isFVar && !fvarIdSet.contains rhs.fvarId!)
    return false
  push (fvarIdSet : FVarIdSet) (fvarIds : Array FVarId) (decl : LocalDecl) :
      MetaM (FVarIdSet × Array FVarId) := do
    let mut fvarIdSet := fvarIdSet
    let mut fvarIds := fvarIds
    for fvarId in ← sortFVarIds (collectFVars {} (← instantiateMVars decl.type)).fvarSet.toArray do
      unless fvarIdSet.contains fvarId do
        (fvarIdSet, fvarIds) ← push fvarIdSet fvarIds (← fvarId.getDecl)
    return (fvarIdSet.insert decl.fvarId, fvarIds.push decl.fvarId)

/-- The variables an overlap hypothesis among `hypotheses` equates with a
constructor application, which are the ones a fallthrough's proof splits. -/
private def inspected (hypotheses : Array Expr) : MetaM (List Expr) := do
  let mut targets : Array Expr := #[]
  for hypothesis in hypotheses do
    targets ← forallTelescope (← inferType hypothesis) fun premises _ => do
      let mut targets := targets
      for premise in premises do
        let type ← inferType premise
        let sides := match type.eq?, type.heq? with
          | some (_, left, right), _ => some (left, right)
          | none, some (_, left, _, right) => some (left, right)
          | none, none => none
        if let some (left, right) := sides then
          if left.isFVar && !premises.contains left && !targets.contains left &&
              (← isConstructorApp right) then
            targets := targets.push left
      return targets
  return targets.toList

/-- The equations of `inner`, the `match` at the top of an arm whose equation
would be `lhs = inner`, as Lean's generator states them: `Split.splitMatch`
splits the goal into one case per alternative, and each statement is formed as
`savedStatement` forms it. Each holds by `rfl`, or, for a fallthrough, by cases
on the variables its overlap hypotheses inspect. -/
private def branchEquation (lhs : Expr) (inner : Expr) (count branch : Nat) :
    MetaM (Expr × Expr) :=
  withOptions (tactic.hygienic.set · false) do
    let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq lhs inner)
    let cases ← Split.splitMatch goal.mvarId! inner
    unless cases.length == count do
      throwError "arm_equations: Lean splits the match of {lhs} into {cases.length} cases, not one per alternative"
    let type ← savedStatement cases[branch]!
    let proof ← mkFreshExprSyntheticOpaqueMVar type
    let (fvars, mvarId) ← proof.mvarId!.intros
    unless ← closesByRfl mvarId do
      mvarId.withContext do
        let hypotheses ← (fvars.map mkFVar).filterM fun fvar => do isProp (← inferType fvar)
        closeByCases mvarId hypotheses (← inspected hypotheses)
    let proof ← instantiateMVars proof
    if proof.hasMVar then
      throwError "arm_equations: equation {branch + 1} of the match of {lhs} was not closed"
    return (type, proof)

/-- The statement and proof of equation `branch` of `declName` at constructor
`ctorName`, stated as Lean states the equation of that arm: the constructor's
index equations are solved as `cases` solves them, keeping an index variable
over the field it equals, and the binders are the arguments that do not depend
on the recursive one, then the remaining fields, then the arguments that do,
all explicit. The right-hand side is the arm's body as written, which the
definition's `match` reduces to at the constructor, and the equation holds by
`rfl`. An arm whose body is a `match` Lean splits has one equation per
alternative, `branchEquation`. -/
def armEquation (declName ctorName : Name) (branch : Nat) : MetaM (Expr × Expr) := do
  let some eqnInfo := Structural.eqnInfoExt.find? (← getEnv) declName
    | throwError "arm_equations: {declName} is not structurally recursive"
  let info ← getConstInfoDefn declName
  let us := info.levelParams.map mkLevelParam
  lambdaTelescope eqnInfo.value fun xs body => do
    let some major := xs[eqnInfo.recArgPos]?
      | throwError "arm_equations: {declName} matches before binding its recursive argument"
    let majorType ← whnf (← inferType major)
    let .const indName indUs := majorType.getAppFn
      | throwError "arm_equations: argument {eqnInfo.recArgPos} of {declName} is not inductive"
    let ind ← getConstInfoInduct indName
    let params := majorType.getAppArgs[:ind.numParams].toArray
    let indices := majorType.getAppArgs[ind.numParams:].toArray
    unless indices.all (xs.contains ·) && indices.size == indices.toList.eraseDups.length do
      throwError "arm_equations: the indices of {declName}'s recursive argument are not distinct parameters"
    let ctor ← getConstInfoCtor ctorName
    let ctorType ← instantiateForall (ctor.type.instantiateLevelParams ctor.levelParams indUs) params
    forallTelescope ctorType fun fields ctorResult => do
      let mut sources : Array Expr := #[major]
      let mut targets : Array Expr := #[mkAppN (mkAppN (mkConst ctorName indUs) params) fields]
      for index in indices, image in ctorResult.getAppArgs[ind.numParams:].toArray do
        let image := substitute sources targets image
        if image.isFVar && fields.contains image && !sources.contains image then
          sources := sources.push image
          targets := targets.push index
        else
          sources := sources.push index
          targets := targets.push image
      let mut moved := sources
      let mut kept : Array Expr := #[]
      let mut dependent : Array Expr := #[]
      for x in xs do
        if sources.contains x then continue
        let type ← instantiateMVars (← inferType x)
        if moved.any fun source => type.containsFVar source.fvarId! then
          moved := moved.push x
          dependent := dependent.push x
        else
          kept := kept.push x
      let binders := kept ++ fields.filter (!sources.contains ·) ++ dependent
      let mut lctx ← getLCtx
      for binder in xs ++ fields do
        let decl ← binder.fvarId!.getDecl
        lctx := lctx.modifyLocalDecl binder.fvarId! fun decl' =>
          (decl'.setType (substitute sources targets decl.type)).setBinderInfo .default
      withLCtx lctx (← getLocalInstances) do
        let lhs := substitute sources targets (mkAppN (mkConst declName us) xs)
        let .reduced arm ← reduceMatcher? (substitute sources targets body)
          | throwError "arm_equations: {declName}'s match does not reduce at {ctorName}"
        let rhs := eraseMData (← instantiateMVars arm)
        if let some inner ← topSplit? rhs then
          return ← branchEquation lhs rhs inner.alts.size branch
        return (← mkForallFVars binders (← mkEq lhs rhs), ← mkLambdaFVars binders (← mkEqRefl lhs))

/-- Realize `declName.eq_{index}` as equation `branch` at `ctorName`. -/
private def realizeArm (declName ctorName : Name) (branch index : Nat) : MetaM Unit := do
  let name := declName ++ Name.mkSimple s!"eq_{index}"
  realizeConst declName name do
    let (type, value) ← armEquation declName ctorName branch
    addDecl <| .thmDecl { name, levelParams := (← getConstInfo declName).levelParams, type, value }
  inferDefEqAttr name

/-- The constructor that arm `arm` of the matcher applies to distinct pattern
variables, after checking that every other matched argument that is not an
index of the recursive one is a pattern variable. -/
private def checkArm (declName : Name) (ind : InductiveVal) (arm : Nat) (majorPos : Nat)
    (freeDiscrs : Array Bool) (altType : Expr) : MetaM Name :=
  forallTelescope altType fun vars pattern => do
    let isVar (e : Expr) := e.isFVar && vars.contains e
    let patterns := pattern.getAppArgs
    let mut ctorName := Name.anonymous
    for h : position in [:patterns.size] do
      let pat := patterns[position].consumeMData
      if position == majorPos then
        let .const name _ := pat.getAppFn
          | throwError "arm_equations: arm {arm} of {declName} matches {pat}, not a constructor"
        unless ind.ctors.contains name do
          throwError "arm_equations: arm {arm} of {declName} matches {pat}, not a constructor of {ind.name}"
        ctorName := name
        let fields := pat.getAppArgs[ind.numParams:].toArray.map Expr.consumeMData
        unless fields.all isVar && fields.size == (fields.toList.eraseDups).length do
          throwError "arm_equations: arm {arm} of {declName} matches {pat}, whose fields are not distinct variables"
      else if freeDiscrs[position]! && !isVar pat then
        throwError "arm_equations: arm {arm} of {declName} matches {pat}, not a variable, at another argument"
    return ctorName

/-- The number of equations of arm `arm`, whose body is `body`: one, or one
per alternative of the `match` at its top that Lean splits, after refusing any
other `match` Lean would split. -/
private def armBranches (declName : Name) (arm : Nat) (body : Expr) : MetaM Nat := do
  let env ← getEnv
  let refuse (split : Expr) (place : MessageData) : MetaM Nat := do
    let some info := isMatcherAppCore? env split | unreachable!
    let discrs := split.getAppArgs[info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs]
    throwError "arm_equations: arm {arm} of {declName} matches {MessageData.joinSep (discrs.toList.map toMessageData) ", "} {place}, which Lean splits into further equations"
  let some inner ← topSplit? body
    | if let some split := body.find? (splitsInto env) then
        refuse split m!"inside its body"
      else return 1
  unless inner.discrs.all Expr.isFVar && inner.discrs.size == inner.discrs.toList.eraseDups.length do
    discard <| refuse body.consumeMData m!"at the top of its body, not all distinct variables"
  for h : index in [:inner.alts.size] do
    let altInfo := inner.altInfos[index]!
    let arity := altInfo.numFields + if altInfo.hasUnitThunk then 1 else 0
    lambdaBoundedTelescope inner.alts[index] arity fun _ altBody => do
      if let some split := altBody.find? (splitsInto env) then
        discard <| refuse split m!"inside alternative {index + 1} of the match at the top of its body"
  return inner.alts.size

/-- The constructor of each arm and its number of equations, in the order of
the arms, after refusing a definition whose equations Lean would not number as
`arm_equations` states them. -/
private def checkArms (declName : Name) (eqnInfo : Structural.EqnInfo) (ind : InductiveVal) :
    MetaM (Array (Name × Nat)) := do
  unless eqnInfo.declNames.size == 1 do
    throwError "arm_equations: {declName} is mutually recursive"
  lambdaTelescope eqnInfo.value fun params body => do
    let some major := params[eqnInfo.recArgPos]?
      | throwError "arm_equations: {declName} matches before binding its recursive argument"
    let some app ← matchMatcherApp? body
      | throwError "arm_equations: {declName} does not match on its arguments"
    let some majorPos := app.discrs.idxOf? major
      | throwError "arm_equations: {declName} does not match on its recursive argument"
    let indices := (← whnf (← inferType major)).getAppArgs[ind.numParams:].toArray
    let freeDiscrs := app.discrs.map fun discr => !indices.contains discr
    let matcher ← getConstInfo app.matcherName
    let matcherType ← instantiateForall (matcher.instantiateTypeLevelParams app.matcherLevels.toList) app.params
    let arity := 1 + app.discrs.size + app.alts.size
    let ctors ← forallBoundedTelescope matcherType (some arity) fun binders _ => do
      let mut ctors : Array (Name × Nat) := #[]
      for h : index in [:app.alts.size] do
        let arm := index + 1
        let ctorName ← checkArm declName ind arm majorPos freeDiscrs
          (← inferType binders[1 + app.discrs.size + index]!)
        if ctors.any (·.1 == ctorName) then
          throwError "arm_equations: arm {arm} of {declName} matches {ctorName} again"
        let altInfo := app.altInfos[index]!
        let arity := altInfo.numFields + if altInfo.hasUnitThunk then 1 else 0
        let branches ← lambdaBoundedTelescope (← instantiateMVars app.alts[index]) arity fun _ armBody =>
          armBranches declName arm armBody
        ctors := ctors.push (ctorName, branches)
      return ctors
    unless ctors.size == ind.ctors.length do
      throwError "arm_equations: {declName} has {ctors.size} arms for the {ind.ctors.length} constructors of {ind.name}"
    return ctors

/-- The constructor of each arm of `declName` and its number of equations, in
the order of the arms, after refusing a definition whose equations Lean would
not number as `arm_equations` states them. -/
def armConstructors (declName : Name) : MetaM (Array (Name × Nat)) := do
  let some eqnInfo := Structural.eqnInfoExt.find? (← getEnv) declName
    | throwError "arm_equations: {declName} is not structurally recursive"
  let recArgPos := eqnInfo.recArgPos
  let info ← getConstInfoDefn declName
  forallBoundedTelescope info.type (some (recArgPos + 1)) fun pre _ => do
    let .const indName _ := (← whnf (← inferType pre[recArgPos]!)).getAppFn
      | throwError "arm_equations: argument {recArgPos} of {declName} is not inductive"
    checkArms declName eqnInfo (← getConstInfoInduct indName)

/-- Realize `declName.eq_1 … eq_n` in the order of the arms, before Lean's own
generator is asked for them. -/
def realizeArms (declName : Name) : MetaM Unit := do
  let mut index := 0
  for (ctorName, branches) in ← armConstructors declName do
    for branch in [:branches] do
      index := index + 1
      realizeArm declName ctorName branch index

/-- The binder annotations of the leading binders of `type`. -/
private def binderInfos (type : Expr) : MetaM (Array BinderInfo) :=
  forallTelescope type fun binders _ => binders.mapM (·.fvarId!.getBinderInfo)

/-- Check that Lean generates the equations of `declName` that `arm_equations`
would state, one by one, up to metadata and binder names, and return how many.
Lean generates them here, so `declName` must not have its equations yet. -/
def checkParity (declName : Name) : MetaM Nat := do
  if (← getEnv).contains (declName ++ `eq_1) then
    throwError "#check_arm_equations: {declName} already has its equations"
  let arms ← armConstructors declName
  let count := arms.foldl (· + ·.2) 0
  let some names ← getEqnsFor? declName
    | throwError "#check_arm_equations: Lean generates no equations for {declName}"
  unless names.size == count do
    throwError "#check_arm_equations: Lean generates {names.size} equations where arm_equations states {count} for {declName}"
  let mut index := 0
  for (ctorName, branches) in arms do
    for branch in [:branches] do
      let (ours, _) ← armEquation declName ctorName branch
      let ours := eraseMData ours
      let theirs := eraseMData (← getConstInfo names[index]!).type
      unless ours == theirs && (← binderInfos ours) == (← binderInfos theirs) do
        throwError "#check_arm_equations: Lean states {names[index]!} as{indentExpr theirs}\nbut arm_equations states{indentExpr ours}"
      index := index + 1
  return count

/-- `#check_arm_equations f` asks Lean to generate `f`'s equations and checks
that `arm_equations f` would have stated the same ones. -/
elab "#check_arm_equations " names:ident+ : command => do
  for name in names do
    let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
    let count ← liftTermElabM <| checkParity declName
    logInfo m!"{declName}: Lean's {count} equations are the ones arm_equations states"

elab "arm_equations " names:ident+ : command => do
  for name in names do
    let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
    liftTermElabM <| realizeArms declName

end RePPL.ArmEquations
