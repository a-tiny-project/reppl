module
public import RePPL.Meta.ArmEquations.Simproc
import Lean.Meta.Tactic.Simp.Simproc
import Lean.Meta.Tactic.Split
import Lean.Meta.Tactic.Replace
import Lean.Elab.PreDefinition.Structural.Eqns

public meta import Lean.Elab.PreDefinition.Structural.Eqns
public meta import Lean.Meta.Tactic.Split
public import Lean.Meta.Match.MatcherApp.Basic
public meta import Lean.Meta.Tactic.Simp.Simproc
public import Lean.Meta.Tactic.Simp.Types
public meta import Lean.Meta.Tactic.Replace
public import Std.Do.Triple.SpecLemmas
public meta import Std.Do.Triple.SpecLemmas
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.PreDefinition.FixedParams
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.PreDefinition.FixedParams
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.Eqns
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Eqns
import all Lean.Meta.ForEachExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ForEachExpr
import all Lean.Meta.FunInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.FunInfo
import all Lean.Meta.GeneralizeVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.GeneralizeVars
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.Match.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.Basic
import all Lean.Meta.Match.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.Match
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Cases
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Cases
import all Lean.Meta.Tactic.Contradiction
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Contradiction
import all Lean.Meta.WHNF
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.WHNF
import all Lean.PrettyPrinter.Delaborator.FieldNotation
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.PrettyPrinter.Delaborator.FieldNotation
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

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
Lean 4.35.0. The names `f.eq_i` are reserved for `f`'s equation lemmas, and
`Lean.Meta.getEqnsFor?` first asks `alreadyGenerated?`, which returns `f.eq_1`
and every consecutive `f.eq_i` present in the environment instead of generating
them. So `simp only [f]`, `rw [f]` and `dsimp only [f]` use these lemmas, and
`f.eq_def` is never proved. The lemmas are realized with `realizeConst`, as
Lean realizes its own, so modules that realize them independently agree on
import.

Because the lemmas take Lean's names, they state what Lean would: the
equations follow the arms in order, with Lean's binders in Lean's order. Lean
numbers one equation per arm. An arm that matches the recursive argument with
one constructor of distinct variables holds by `rfl`. Lean's generator tries
`rfl` first on every equation, and when it succeeds Lean drops the hypotheses
its split added for the arms before. So an arm that leaves the recursive
argument a variable, or matches it with a nested pattern, is stated after the
same check, and the command refuses it, naming the arm, when `rfl` fails or
when its body holds a `match` Lean splits. The command reduces the definition's
`match` at each arm's patterns as Lean's split first tries to, at reducible
transparency, and refuses an arm where it does not reduce. It refuses an arm
that matches another argument against a pattern. Lean states the equations from
the unfolding, after making each `let` that its body does not depend on a
`have`, and after each split it zeta-reduces the `let`s at the head of the right
side, so the command does both. Where some `match` in an equation has a
constructor among its discriminants, Lean rewrites the equation's `match`es by
their equation lemmas, which realizes those lemmas and their splitters, so the
command refuses that arm.

A member of a block of mutually recursive definitions has arms of its own, and
Lean states its equations from them as it does for a definition alone. So
`arm_equations f g` states the equations of `f` and of `g` from each one's own
arms.

An arm whose body is one `match` on variables has one equation per
alternative, numbered in place among the arms. The command splits the arm's
goal with Lean's own `Split.splitMatch`, whose substitutions set the order of
the binders and of a fallthrough's overlap hypotheses, and states each case as
`Lean.Elab.Eqns.saveEqn` does, which is private to its module and so is
restated here. A case without hypotheses holds by `rfl`. A fallthrough holds by
cases on the variables its hypotheses equate with constructors, each case by
`rfl` or by contradicting a hypothesis, which is the one split Lean's generator
pays for that arm. The targets are split dependents first, so a family's value
is split before the indices it fixes. The command refuses an arm whose body holds any other
`match` that Lean splits, including `nomatch`: one below the top of the body,
one on a term that is not a variable, and one inside an alternative of the
split match.

A sealed definition, one that is public but not exposed, has no body in its
importers, so Lean refuses `simp only [f]` there before asking for equations,
and names `f`'s equations privately. `arm_equations (simp := s) f` realizes
them at those private names, so the owner and modules that `import all` it
rewrite without proving `f.eq_def`, and adds a public copy `f.arm_i` of each,
with the body's auxiliary proofs inlined, to the simp set `s`. Importers
rewrite with `simp only [s]`. The set also holds `f.arm_simproc`, which
rewrites by the arm at a constructor while passing the application's proofs
through as they are: a proof's type may still name a definition that unfolded
to the constructor, and simp cannot unify such a type with the arm's. It
matches the constructor and the indices before it at default transparency, for
the same reason: an index may be spelled through a definition. The
simproc assigns only the outer constructor's fields, so with a simp set every
arm matches one constructor of distinct variables. The owner then needs `public meta import RePPL.Meta.ArmEquations` for the
simproc's code. An exposed definition marked irreducible takes a simp set the
same way: the kernel may compute it, the elaborator does not unfold it, and
its equations are public, so `f.arm_i` copies them unchanged. The command
refuses a simp set for an exposed definition that is not irreducible and a
sealed definition without one, so `s` holds exactly `f`'s arm equations.

`#check_arm_equations f` checks that claim on a definition that has no
equations yet: it asks Lean to generate them and compares each with the
statement `arm_equations f` would give. Once a module states a definition's
equations, every importer sees them, so a check of an owner's definition runs
in a copy of its module without its `arm_equations` line.

The command copies steps of Lean's equation generator, which a toolchain bump
can change. Tests/ArmEquations.lean holds it to Lean: it compares each shape
the command states with Lean's own equations by `#check_arm_equations`, and
runs in every gate. Lean's own generator fails on `Phrase.eval`, the one
sealed owner, so `Phrase.eval` has no Lean statement to compare: its arm
equations are proved by `rfl`, and no parity is claimed for them.
-/

open Lean Meta Elab Command

namespace RePPL.Meta.ArmEquations

/-- `e` without metadata, which Lean's statements carry on
inaccessible patterns and definitions on borrowed arguments. -/
partial def eraseMData (e : Expr) : Expr := e.replace fun
  | .mdata _ body => some (eraseMData body)
  | _ => none

/-- Replace each fvar of `sources` by the matching image in `targets`, until no
source remains, which takes at most one pass per source. -/
def substitute (sources targets : Array Expr) (e : Expr) : Expr := Id.run do
  let mut e := e
  for _ in [:sources.size + 1] do
    unless sources.any fun source => e.containsFVar source.fvarId! do return e
    e := e.replaceFVars sources targets
  return e

/-- Whether Lean's equation generator splits `e`, a subterm of an arm's body:
a `match` under no binder its discriminants depend on, with a free variable
among them (`Lean.Elab.Eqns.findMatchToSplit?`). -/
def splitsInto (env : Environment) (e : Expr) : Bool :=
  !e.hasLooseBVars &&
    match isMatcherAppCore? env e with
    | some info =>
        e.getAppArgs[info.getFirstDiscrPos:info.getFirstDiscrPos + info.numDiscrs].any Expr.isFVar
    | none => false

/-- Copies `Lean.Elab.Eqns.expand` (Lean/Elab/PreDefinition/Eqns.lean,
Lean v4.35.0): `e` with the `let`s and `have`s at its head zeta-reduced and the
metadata there consumed, and whether there were any. -/
partial def expand (progress : Bool) (e : Expr) : Bool × Expr :=
  match e with
  | Expr.letE _ _ v b _ => expand true (b.instantiate1 v)
  | Expr.mdata _ b => expand true b
  | e => (progress, e)

/-- Copies `Lean.Elab.Eqns.expandRHS?` (Lean/Elab/PreDefinition/Eqns.lean,
Lean v4.35.0), which Lean's generator applies to a goal before each step, in
`goal`'s context and returning `goal` where core returns `none`. -/
def expandRHS (goal : MVarId) : MetaM MVarId := goal.withContext do
  let target ← goal.getType'
  let some (_, lhs, rhs) := target.eq? | return goal
  let (true, rhs') := expand false rhs | return goal
  goal.replaceTargetDefEq (← mkEq lhs rhs')

/-- Copies `Lean.Elab.Eqns.shouldUseSimpMatch` (Lean/Elab/PreDefinition/Eqns.lean,
Lean v4.35.0): whether some `match` in `e` has a constructor among its
discriminants. Where it holds, Lean's generator rewrites the `match`es of the
equation `e` by their equation lemmas (`simpMatch?`), which realizes those
lemmas and their splitters, so the command refuses the equation. -/
def shouldUseSimpMatch (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let find (root : Expr) : ExceptT Unit MetaM Unit := root.forEach fun e => do
    if let some info := isMatcherAppCore? env e then
      let args := e.getAppArgs
      for discr in args[info.getFirstDiscrPos...(info.getFirstDiscrPos + info.numDiscrs)] do
        if (← Meta.isConstructorApp discr) then throwThe Unit ()
  return (← (find e).run) matches .error _

/-- The `match` at the top of `e` that Lean's generator splits, if any. -/
def topSplit? (e : Expr) : MetaM (Option MatcherApp) := do
  let e := e.consumeMData
  if splitsInto (← getEnv) e then matchMatcherApp? e else return none

/-- The constructor of `ind` that `pattern` applies to distinct variables among
`vars`, if it is one. -/
def constructorOf? (ind : InductiveVal) (vars : Array Expr) (pattern : Expr) : Option Name := do
  let .const name _ := pattern.getAppFn | none
  guard (ind.ctors.contains name)
  let fields := pattern.getAppArgs[ind.numParams:].toArray.map Expr.consumeMData
  guard (fields.all fun field => field.isFVar && vars.contains field)
  guard (fields.size == fields.toList.eraseDups.length)
  return name

/-- Close `goal` by assigning it `rfl` when its sides agree. -/
def closesByRfl (goal : MVarId) : MetaM Bool :=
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
def refutes (goal : MVarId) (hypothesis : Expr) : MetaM Bool :=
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
partial def closeByCases (goal : MVarId) (hypotheses : Array Expr) (targets : List Expr) :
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
partial def savedStatement (goal : MVarId) : MetaM Expr := goal.withContext do
  let target ← goal.getType'
  let lctx ← getLCtx
  let fvarState := collectFVars {} target
  let fvarState ← lctx.foldrM (init := fvarState)
    fun decl fvarState => do
      if fvarState.fvarSet.contains decl.fvarId then
        return collectFVars fvarState (← instantiateMVars decl.type)
      else return fvarState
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
def inspected (hypotheses : Array Expr) : MetaM (List Expr) := do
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

/-- `targets` ordered so that a target whose type mentions another is split
before it: a family's value comes before the indices it fixes. Each step takes
the first target that no other remaining target's type mentions, so targets
with no dependencies among them keep their order. -/
def dependentsFirst (targets : List Expr) : MetaM (List Expr) := do
  let mut remaining := targets
  let mut ordered : Array Expr := #[]
  while !remaining.isEmpty do
    let free ← remaining.filterM fun target => do
      let mentioned ← remaining.anyM fun other => do
        if other == target then return false
        exprDependsOn (← inferType other) target.fvarId!
      return !mentioned
    let some next := free.head?
      | throwError "arm_equations: the inspected variables {remaining} depend on one another"
    ordered := ordered.push next
    remaining := remaining.erase next
  return ordered.toList

/-- The equations of `inner`, the `match` at the top of an arm whose equation
would be `lhs = inner` at `type`, as Lean's generator states them:
`Split.splitMatch` splits the goal into one case per alternative, and each
statement is formed as `savedStatement` forms it. Each holds by `rfl`, or, for
a fallthrough, by cases on the variables its overlap hypotheses inspect. -/
def branchEquation (type lhs inner : Expr) (count branch : Nat) : MetaM (Expr × Expr) :=
  withOptions (tactic.hygienic.set · false) do
    let equation := mkApp3 (mkConst ``Eq [← getLevel type]) type lhs inner
    let goal ← mkFreshExprSyntheticOpaqueMVar equation
    let cases ← Split.splitMatch goal.mvarId! inner
    unless cases.length == count do
      throwError "arm_equations: Lean splits the match of {lhs} into {cases.length} cases, not one per alternative"
    let case ← expandRHS cases[branch]!
    if ← shouldUseSimpMatch (← case.getType') then
      throwError "arm_equations: equation {branch + 1} of the match of {lhs} matches a constructor inside it, which Lean rewrites by that match's equations and arm_equations does not"
    let type ← savedStatement case
    let proof ← mkFreshExprSyntheticOpaqueMVar type
    let (fvars, mvarId) ← proof.mvarId!.intros
    unless ← closesByRfl mvarId do
      mvarId.withContext do
        let hypotheses ← (fvars.map mkFVar).filterM fun fvar => do isProp (← inferType fvar)
        closeByCases mvarId hypotheses (← dependentsFirst (← inspected hypotheses))
    let proof ← instantiateMVars proof
    if proof.hasMVar then
      throwError "arm_equations: equation {branch + 1} of the match of {lhs} was not closed"
    return (type, proof)

/-- The variables of arm `arm`'s equation in the order Lean's generator leaves
them, with each variable it eliminates and that variable's image.
`Split.splitMatch` solves the equation of each discriminant with the arm's
pattern for it, in the order of the discriminants, as `Lean.Meta.unifyEq?`
does: of two variables it eliminates the later one, and of a variable and a
term the variable. `Lean.MVarId.substCore` then moves each variable whose type
mentions the eliminated one, or a variable moved with it, to the end of the
context, keeping their order. `context` is the definition's arguments followed
by the arm's pattern variables. An equation between two terms, which Lean
solves by injection, is refused. -/
def unifyArm (declName : Name) (arm : Nat) (context : Array Expr)
    (equations : Array (Expr × Expr)) : MetaM (Array Expr × Array Expr × Array Expr) := do
  let mut order := context
  let mut sources : Array Expr := #[]
  let mut targets : Array Expr := #[]
  for (discr, pattern) in equations do
    let left := substitute sources targets discr
    let right := substitute sources targets pattern
    if left == right then continue
    let (position, gone, image) ← match order.idxOf? left, order.idxOf? right with
      | some leftAt, some rightAt =>
          pure (if leftAt < rightAt then (rightAt, right, left) else (leftAt, left, right))
      | some leftAt, none => pure (leftAt, left, right)
      | none, some rightAt => pure (rightAt, right, left)
      | none, none =>
          throwError "arm_equations: arm {arm + 1} of {declName} equates {left} with {right}, which Lean solves by injection and arm_equations does not"
    if image.containsFVar gone.fvarId! then
      throwError "arm_equations: arm {arm + 1} of {declName} equates {gone} with {image}, which contains it"
    let mut moved : Array Expr := #[]
    for x in order[position + 1:] do
      let type := substitute sources targets (← instantiateMVars (← inferType x))
      if type.containsFVar gone.fvarId! || moved.any (type.containsFVar ·.fvarId!) then
        moved := moved.push x
    if moved.any (image.containsFVar ·.fvarId!) then
      throwError "arm_equations: arm {arm + 1} of {declName} equates {gone} with {image}, which mentions a variable whose type mentions {gone}"
    order := order.filter (fun x => x != gone && !moved.contains x) ++ moved
    targets := targets.map (·.replaceFVar gone image)
    sources := sources.push gone
    targets := targets.push image
  return (order, sources, targets)

/-- The statement and proof of equation `branch` of arm `arm` of `declName`,
whose variables in Lean's order are `order` and whose eliminated variables
`sources` have images `targets` (`unifyArm`). Each variable is declared anew,
in that order, as Lean's split leaves it, so a split of the arm's body sees
Lean's context: one of `headers`, the parameters the definition's `match` does
not inspect, with the binder the definition gives it, and every other
explicit.
An arm's variable takes its name from `names`, and `seeds` are the names that
Lean's split already holds in that context, so a split of the body names its
own variables as Lean's does.
The equation is `lhs = rhs` for the arm's body `rhs`, which `body`, the
definition's `match`, reduces to at the arm's patterns, over the variables it
mentions and those their types mention, and it holds by `rfl`. An arm whose
body is a `match` Lean splits has one equation per alternative,
`branchEquation`. For an arm that is not one constructor of distinct variables,
`general?` holds its pattern at the recursive argument, and its equation is
stated only when `rfl` proves it, as Lean's generator first tries. -/
def armStatement (declName : Name) (arm branch : Nat) (order sources targets headers : Array Expr)
    (names : Array (FVarId × Name)) (seeds : Array Name) (lhs body : Expr)
    (general? : Option Expr) : MetaM (Expr × Expr) := do
  -- Lean infers the equation's type before its split substitutes. An image
  -- that is a lambda, put where its variable was applied, leaves a redex that
  -- inference after the substitution would reduce.
  let lhsType := substitute sources targets (← instantiateMVars (← inferType lhs))
  let mut lctx : LocalContext := {}
  for name in seeds do
    lctx := lctx.mkLocalDecl (← mkFreshFVarId) name (mkConst ``Unit) .default
  for x in order do
    let decl ← x.fvarId!.getDecl
    let type := substitute sources targets (← instantiateMVars decl.type)
    let missing := (collectFVars {} type).fvarIds.filter (!lctx.contains ·)
    unless missing.isEmpty do
      throwError "arm_equations: in arm {arm + 1} of {declName}, the type of {x} mentions {missing.map mkFVar}, which Lean's split does not leave before it"
    let userName := ((names.find? (·.1 == decl.fvarId)).map (·.2)).getD decl.userName
    -- Lean's split leaves a parameter its `match` does not inspect as the
    -- definition binds it, and binds every other variable explicitly.
    let binderInfo := if headers.contains x then decl.binderInfo else .default
    lctx := lctx.mkLocalDecl decl.fvarId userName type binderInfo
  let instances := (← getLocalInstances).filter fun inst => order.contains inst.fvar
  withLCtx lctx instances do
    let lhs := substitute sources targets lhs
    -- Lean's split reduces each case's `match` inside `simp`, at reducible
    -- transparency and without structure eta (`Lean.Meta.Split.simpMatchCore`).
    -- Lean then tries the `match`'s equation lemma, whose realization builds the
    -- splitter as well, so an arm that only the lemma reduces is refused.
    let some rhs ← withConfig (fun config => { config with etaStruct := .none }) <|
        withReducible <| reduceRecMatcher? (substitute sources targets body)
      | throwError "arm_equations: {declName}'s match does not reduce at arm {arm + 1} at reducible transparency"
    let rhs := (expand false (eraseMData (← instantiateMVars rhs))).2
    if ← shouldUseSimpMatch (mkApp3 (mkConst ``Eq [← getLevel lhsType]) lhsType lhs rhs) then
      throwError "arm_equations: arm {arm + 1} of {declName} matches a constructor inside its body, which Lean rewrites by that match's equations and arm_equations does not"
    if let some inner ← topSplit? rhs then
      return ← branchEquation lhsType lhs rhs inner.alts.size branch
    if let some pattern := general? then
      -- `Lean.Elab.Eqns.tryURefl`
      unless ← withNewMCtxDepth <| withOptions (smartUnfolding.set · false) <| isDefEq lhs rhs do
        throwError "arm_equations: arm {arm + 1} of {declName} matches {substitute sources targets pattern}, and its equation does not hold by rfl, which arm_equations requires of an arm that is not one constructor of distinct variables"
    let mut needed := collectFVars (collectFVars {} lhs) rhs
    for x in order.reverse do
      if needed.fvarSet.contains x.fvarId! then
        needed := collectFVars needed (← instantiateMVars (← inferType x))
    let binders := order.filter (needed.fvarSet.contains ·.fvarId!)
    let equation := mkApp3 (mkConst ``Eq [← getLevel lhsType]) lhsType lhs rhs
    return (← mkForallFVars binders equation, ← mkLambdaFVars binders (← mkEqRefl lhs))

/-- The statement and proof of equation `branch` of arm `arm` of `declName`,
stated as Lean states it. Its variables are the definition's arguments and the
arm's pattern variables, read from the type of the matcher's alternative,
solved and ordered as Lean's split leaves them (`unifyArm`, `armStatement`).
Each variable takes the name Lean's split gives it. A statement that is not
closed is refused, naming the arm, before the kernel sees it. -/
def armEquation (declName : Name) (arm branch : Nat) : MetaM (Expr × Expr) := do
  let some eqnInfo := Structural.eqnInfoExt.find? (← getEnv) declName
    | throwError "arm_equations: {declName} is not structurally recursive"
  let info ← getConstInfoDefn declName
  let us := info.levelParams.map mkLevelParam
  let (type, value) ← lambdaTelescope eqnInfo.value fun xs body => do
    -- Lean states the equations from the unfolding, whose nondependent `let`s
    -- it first makes `have`s (`Lean.Elab.Structural.mkUnfoldEq`).
    let body ← letToHave body
    let some major := xs[eqnInfo.recArgPos]?
      | throwError "arm_equations: {declName} matches before binding its recursive argument"
    let majorType ← whnf (← inferType major)
    let .const indName _ := majorType.getAppFn
      | throwError "arm_equations: argument {eqnInfo.recArgPos} of {declName} is not inductive"
    let ind ← getConstInfoInduct indName
    let indices := majorType.getAppArgs[ind.numParams:].toArray
    unless indices.all (xs.contains ·) && indices.size == indices.toList.eraseDups.length do
      throwError "arm_equations: the indices of {declName}'s recursive argument are not distinct parameters"
    let some app ← matchMatcherApp? body
      | throwError "arm_equations: {declName} does not match on its arguments"
    unless app.discrs.all (xs.contains ·) do
      throwError "arm_equations: {declName} matches a term that is not one of its arguments"
    unless app.getNumDiscrEqs == 0 do
      throwError "arm_equations: {declName} names the equation of a discriminant"
    let some altInfo := app.altInfos[arm]?
      | throwError "arm_equations: {declName} has no arm {arm + 1}"
    let matcher ← getConstInfo app.matcherName
    let matcherType ← instantiateForall
      (matcher.instantiateTypeLevelParams app.matcherLevels.toList) app.params
    let arity := 1 + app.discrs.size + app.alts.size
    forallBoundedTelescope matcherType (some arity) fun binders _ => do
      forallTelescope (← inferType binders[1 + app.discrs.size + arm]!) fun variables motive => do
        let patterns := motive.getAppArgs.map eraseMData
        unless patterns.size == app.discrs.size do
          throwError "arm_equations: arm {arm + 1} of {declName} has {patterns.size} patterns for {app.discrs.size} discriminants"
        -- Lean's split clears the unit parameter of an arm without variables.
        let variables := if altInfo.hasUnitThunk then #[] else variables
        -- Lean's split introduces the generalized discriminants and then the
        -- arm's variables with `tactic.hygienic` off, beside the definition's
        -- arguments: each takes its binder's name without macro scopes,
        -- suffixed when the context already uses it (`getUnusedName`).
        let mut context : LocalContext := {}
        for x in xs do
          context := context.mkLocalDecl (← mkFreshFVarId) (← x.fvarId!.getUserName) (mkConst ``Unit)
        let discrNames ← forallTelescope (← inferType binders[0]!) fun discrs _ =>
          discrs.mapM (·.fvarId!.getUserName)
        let mut seeds : Array Name := #[]
        for name in discrNames do
          let name := context.getUnusedName name
          context := context.mkLocalDecl (← mkFreshFVarId) name (mkConst ``Unit)
          seeds := seeds.push name
        let mut names : Array (FVarId × Name) := #[]
        for field in variables do
          let name := context.getUnusedName (← field.fvarId!.getUserName)
          context := context.mkLocalDecl (← mkFreshFVarId) name (mkConst ``Unit)
          names := names.push (field.fvarId!, name)
        let general? := do
          let majorAt ← app.discrs.idxOf? major
          let pattern := patterns[majorAt]!
          guard (constructorOf? ind variables pattern).isNone
          return pattern
        let (order, sources, targets) ←
          unifyArm declName arm (xs ++ variables) (app.discrs.zip patterns)
        armStatement declName arm branch order sources targets
          (xs.filter (!app.discrs.contains ·)) names seeds
          (mkAppN (mkConst declName us) xs) body general?
  if type.hasFVar || type.hasMVar || value.hasFVar || value.hasMVar then
    throwError "arm_equations: equation {branch + 1} of arm {arm + 1} of {declName} is not closed{indentExpr type}"
  return (type, value)

/-- The public copy of `matcher`, a private matcher of the sealed `declName`'s
body: `declName.arm.match_k` for `declName.match_k`, exposed and registered as
a matcher, as Lean adds its own, so an importer reads, splits and reduces it. -/
def publishMatcher (declName matcher : Name) (info : Match.MatcherInfo) : MetaM Name := do
  let suffix := match privateToUserName matcher with
    | .str _ last => last
    | _ => "match"
  -- Lean reads a matcher's info only under a last component `match_k`.
  let exported := declName ++ `arm ++ Name.mkSimple suffix
  if (← getEnv).contains exported then return exported
  let .defnInfo value ← getConstInfo matcher
    | throwError "arm_equations: {matcher} is not a definition"
  withExporting do
    addDecl <| .defnDecl { value with name := exported }
  setReducibilityStatus exported .instanceReducible
  Match.addMatcherInfo exported info
  enableRealizationsForConst exported
  return exported

/-- `e` with what a sealed definition's body leaves private made public: each
private theorem, `f._proof_i`, replaced by its proof, and each private matcher,
`f.match_k`, by its public copy. Each pass inlines one level of proofs, and a
proof names only theorems declared before it, so the passes end. -/
partial def publishPrivate (declName : Name) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  let mut matchers : Std.HashMap Name Name := {}
  for name in e.getUsedConstants do
    if isPrivateName name then
      if let some info := getMatcherInfoCore? env name then
        matchers := matchers.insert name (← publishMatcher declName name info)
  let named := e.find? fun
    | .const name _ => isPrivateName name && (env.find? name).any (·.isTheorem)
    | _ => false
  let e := e.replace fun
    | .const name us =>
        do
          if let some exported := matchers[name]? then return .const exported us
          let .thmInfo info ← env.find? name | none
          guard (isPrivateName name)
          some (info.value.instantiateLevelParams info.levelParams us)
    | _ => none
  if named.isNone then return e
  publishPrivate declName (← Core.betaReduce e)

/-- Realize `declName.eq_{index}` as equation `branch` of arm `arm`, and for a
sealed or irreducible `declName` its public copy `declName.arm_{index}` in
`simpExt?`. -/
def realizeArm (declName : Name) (arm branch index : Nat) (simpExt? : Option SimpExtension) :
    MetaM Unit := do
  let suffix := s!"eq_{index}"
  let name := mkEqLikeNameFor (← getEnv) declName suffix
  let levelParams := (← getConstInfo declName).levelParams
  realizeConst declName name do
    let (type, value) ← armEquation declName arm branch
    addDecl <| .thmDecl { name, levelParams, type, value }
  inferDefEqAttr name
  if !isPrivateName name then
    let some _ := simpExt? | return
    unless (← getReducibilityStatus declName) == .irreducible do
      throwError "arm_equations: {declName} is exposed and not irreducible, so its importers rewrite with Lean's equations, not a simp set"
  let some ext := simpExt?
    | throwError "arm_equations: {declName} is sealed, so its equations need a simp set"
  let exported := declName ++ Name.mkSimple s!"arm_{index}"
  let info ← getConstInfo name
  addDecl <| .thmDecl
    { name := exported, levelParams := levelParams, type := ← publishPrivate declName info.type
      value := mkConst name (levelParams.map mkLevelParam) }
  addSimpTheorem ext exported (post := true) (inv := false) .global (eval_prio default)

/-- The constructor that arm `arm` of the matcher applies to distinct pattern
variables, or `none` for an arm that is not one constructor of distinct
variables, which a `sealed` definition's simp set refuses, after checking that
every other matched argument that is not an index of the recursive one is a
pattern variable. -/
def checkArm (declName : Name) (ind : InductiveVal) (arm : Nat) (majorPos : Nat)
    (freeDiscrs : Array Bool) (sealed : Bool) (altType : Expr) : MetaM (Option Name) :=
  forallTelescope altType fun vars pattern => do
    let isVar (e : Expr) := e.isFVar && vars.contains e
    let patterns := pattern.getAppArgs
    let mut ctorName? := none
    for h : position in [:patterns.size] do
      let pat := patterns[position].consumeMData
      if position == majorPos then
        ctorName? := constructorOf? ind vars pat
        if sealed && ctorName?.isNone then
          let .const name _ := pat.getAppFn
            | throwError "arm_equations: arm {arm} of {declName} matches {pat}, not a constructor"
          unless ind.ctors.contains name do
            throwError "arm_equations: arm {arm} of {declName} matches {pat}, not a constructor of {ind.name}"
          throwError "arm_equations: arm {arm} of {declName} matches {pat}, whose fields are not distinct variables"
      else if freeDiscrs[position]! && !isVar pat then
        throwError "arm_equations: arm {arm} of {declName} matches {pat}, not a variable, at another argument"
    return ctorName?

/-- The number of equations of arm `arm`, whose body is `body`: one, or one
per alternative of the `match` at its top that Lean splits, after refusing any
other `match` Lean would split. -/
def armBranches (declName : Name) (arm : Nat) (body : Expr) : MetaM Nat := do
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

/-- The constructor of each arm, or `none` for an arm that is not one
constructor of distinct variables, and its number of equations, in the order of
the arms, after refusing a definition whose equations Lean would not number as
`arm_equations` states them. -/
def checkArms (declName : Name) (eqnInfo : Structural.EqnInfo) (ind : InductiveVal)
    (sealed : Bool) : MetaM (Array (Option Name × Nat)) := do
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
    let arms ← forallBoundedTelescope matcherType (some arity) fun binders _ => do
      let mut arms : Array (Option Name × Nat) := #[]
      for h : index in [:app.alts.size] do
        let arm := index + 1
        let ctorName? ← checkArm declName ind arm majorPos freeDiscrs sealed
          (← inferType binders[1 + app.discrs.size + index]!)
        if let some ctorName := ctorName? then
          if arms.any (·.1 == some ctorName) then
            throwError "arm_equations: arm {arm} of {declName} matches {ctorName} again"
        let altInfo := app.altInfos[index]!
        let arity := altInfo.numFields + if altInfo.hasUnitThunk then 1 else 0
        let branches ← lambdaBoundedTelescope (← instantiateMVars app.alts[index]) arity fun _ armBody =>
          armBranches declName arm armBody
        if ctorName?.isNone && branches != 1 then
          throwError "arm_equations: arm {arm} of {declName} is not one constructor of distinct variables and splits its body, which arm_equations does not state"
        arms := arms.push (ctorName?, branches)
      return arms
    if arms.all (·.1.isSome) && arms.size != ind.ctors.length then
      throwError "arm_equations: {declName} has {arms.size} arms for the {ind.ctors.length} constructors of {ind.name}"
    return arms

/-- The constructor of each arm of `declName`, or `none` for an arm that is not
one constructor of distinct variables, and its number of equations, in the
order of the arms, after refusing a definition whose equations Lean would not
number as `arm_equations` states them, and for a `sealed` one with a simp set an
arm that is not one constructor of distinct variables. -/
def armConstructors (declName : Name) (sealed : Bool := false) :
    MetaM (Array (Option Name × Nat)) := do
  let some eqnInfo := Structural.eqnInfoExt.find? (← getEnv) declName
    | throwError "arm_equations: {declName} is not structurally recursive"
  let recArgPos := eqnInfo.recArgPos
  let info ← getConstInfoDefn declName
  forallBoundedTelescope info.type (some (recArgPos + 1)) fun pre _ => do
    let .const indName _ := (← whnf (← inferType pre[recArgPos]!)).getAppFn
      | throwError "arm_equations: argument {recArgPos} of {declName} is not inductive"
    checkArms declName eqnInfo (← getConstInfoInduct indName) sealed

/-- Realize `declName.eq_1 … eq_n` in the order of the arms, before Lean's own
generator is asked for them. -/
def realizeArms (declName : Name) (simpExt? : Option SimpExtension := none) : MetaM Unit := do
  let arms ← armConstructors declName (sealed := simpExt?.isSome)
  let mut index := 0
  for h : arm in [:arms.size] do
    for branch in [:arms[arm].2] do
      index := index + 1
      realizeArm declName arm branch index simpExt?

/-- Check that Lean generates the equations of `declName` that `arm_equations`
would state, one by one, up to metadata, with the same binder names and
annotations, and return how many. Lean generates them here, so `declName` must
not have its equations yet. -/
def checkParity (declName : Name) : MetaM Nat := do
  if (← getEnv).contains (mkEqLikeNameFor (← getEnv) declName "eq_1") then
    throwError "#check_arm_equations: {declName} already has its equations"
  let arms ← armConstructors declName
  let count := arms.foldl (· + ·.2) 0
  let some names ← getEqnsFor? declName
    | throwError "#check_arm_equations: Lean generates no equations for {declName}"
  unless names.size == count do
    throwError "#check_arm_equations: Lean generates {names.size} equations where arm_equations states {count} for {declName}"
  let mut index := 0
  for h : arm in [:arms.size] do
    for branch in [:arms[arm].2] do
      let (ours, _) ← armEquation declName arm branch
      let ours := eraseMData ours
      let theirs := eraseMData (← getConstInfo names[index]!).type
      unless ours.equal theirs do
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

/-- Declare `declName.arm_simproc`, the `sealedArms` simproc of the sealed
`declName`, on `declName` applied as its arms' left sides are, and add it to the
simp set `set`. -/
def addArmSimproc (declName set : Name) : CommandElabM Unit := do
  let some eqnInfo := Structural.eqnInfoExt.find? (← getEnv) declName
    | throwError "arm_equations: {declName} is not structurally recursive"
  let some first := (← getEnv).find? (declName ++ `arm_1)
    | throwError "arm_equations: {declName} has no arm copies"
  let some (_, lhs, _) := first.type.getForallBody.eq?
    | throwError "arm_equations: {first.name} is not an equation"
  let procName := declName ++ `arm_simproc
  let holes := Array.replicate lhs.getAppNumArgs (← `(_))
  -- `_root_`, so the current namespace does not prefix the full name again.
  elabCommand (← `(meta def $(mkIdent (`_root_ ++ procName)) : Lean.Meta.Simp.Simproc :=
    RePPL.Meta.ArmEquations.sealedArms $(quote declName) $(quote eqnInfo.recArgPos)))
  elabCommand (← `(simproc_pattern% @$(mkIdent (`_root_ ++ declName)) $holes* =>
    $(mkIdent (`_root_ ++ procName))))
  let some ext ← liftIO <| Simp.getSimprocExtension? set
    | throwError "arm_equations: {set} has no simproc set"
  liftCoreM <| Simp.addSimprocAttrCore ext procName .global (post := true)

syntax "arm_equations " ("(" &"simp" " := " ident ")")? ident+ : command

elab_rules : command
  | `(arm_equations $[(simp := $set?)]? $names*) => do
    let simpExt? ← match set? with
      | some set => do
        let some ext ← liftCoreM <| getSimpExtension? set.getId
          | throwErrorAt set "arm_equations: {set.getId} is not a simp set"
        pure (some ext)
      | none => pure none
    for name in names do
      let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo name
      liftTermElabM <| realizeArms declName simpExt?
      if let some set := set? then
        addArmSimproc declName set.getId

end RePPL.Meta.ArmEquations

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
