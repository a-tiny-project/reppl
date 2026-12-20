module
public import RePPL.Ch.Meaning.Safe.Tactic.Lemmas
public meta import Lean.Meta.Tactic.Cases
public import RePPL.Ch.Registry.Provenance
public meta import RePPL.Ch.Registry.Provenance
public import RePPL.Ch.Registry.Delivery
public meta import RePPL.Ch.Registry.Delivery
public meta import Lean.Meta.Tactic.Apply
public meta import Lean.Meta.Tactic.Replace
public meta import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Replace
import Lean.Meta.Tactic.Apply

public import RePPL.Ch.Meaning.Safe.TacticAttr
public import RePPL.Meta.Invocation
public meta import RePPL.Meta.Invocation
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Build
public import RePPL.Ch.Syntax.Decrease
public import Lean.HeadIndex
public meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.ForEachExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ForEachExpr
import all Lean.Meta.FunInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.FunInfo
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Util
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Util
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-! # Safety and meaning through the rules

`safe` closes a goal `Safe phrase region` from the registered rules. It
exposes the phrase's head by reducible unfolding only and applies the rules
registered at that head with reducible matching, so it never unfolds a sealed
definition or reduces a program at default transparency. A rule whose phrase
takes, at each explicit argument, a variable of its own or a constructor of
them, as `Safe.fold` and `Arms.select_cons_safe` do, is matched by the node's
explicit structure. When the reducible match fails, it is matched again at
default transparency, where only the types and indices that structure
determines are compared: a fold's algebra, typed through `List.getD`, or a
match arm typed through `partOf`. The one exception to reading a phrase by its
head is a
head declared by `ch def` at which no rule is registered: a declared program
spells its body, so the search reads it through its definition, unfolded once,
and the program stays named in the phrase it was given. Everywhere, the search
first proves the program's safety once over its binders and keeps it as a
realized rule, `head.safe_summary`, which later goals at the head apply; a
program whose body is not closed that way everywhere, or a goal on a smaller
region, is read through its definition. Before the rules it
tries a hypothesis at the goal's region, then a hypothesis everywhere, among
the hypotheses whose phrase exposes the goal's head (`hypothesisHead`). A goal
whose region is not everywhere and that no rule closes is retried everywhere.
A side condition that is not a safety goal, such as a bind's measurability or a
promotion's mass, is left as a goal. A safety goal whose head has no rule that
closes it is an error naming the head: register a rule for that head with
`@[safe_rule]`, proved from the rules. A goal that is not a safety goal once
its annotations, lets and beta-redexes are read past is an error.

When a phrase unfolds, a registered proof matching the entire original
statement by syntax closes the goal after local hypotheses. Otherwise the search
tries the rules at the exposed head in registration order, each as a
candidate under its own heartbeat budget (`reppl.safe.candidateHeartbeats`)
and all of them under the search's (`reppl.safe.searchHeartbeats`). A rule
whose premises lead back to a goal already on the search's path ends that
candidate, and the next one is tried; a phrase may change its region once on a
path, besides the retry everywhere. A search whose rules only come back, and a
search whose candidates stopped at a limit, each end in an error of its own,
apart from the error that no rule closes the goal.

A rule whose conclusion matches the goal by syntax is applied without the
unifier (`applySafeShape`): the conclusion gives each binder its value, and the
premises it leaves are the new goals. A safety goal is stated over its phrase's
own context and judgment (`safeRetarget`), which is what lets the conclusion
match so. Any other rule is applied by unification. Within one run
(`RePPL.Meta.Invocation`), a closed safety statement that left no side
condition is kept with its proof and closes each later goal that states it.

`simp (disch := safe) only [meaning_simps]` rewrites `meaning` and `meaningOn`
by the owners' equations. The discharger proves the children's safety the
equations take. An equation whose right side lands in a carrier only through
`space`, such as `inl_apply` into a sum, rewrites where the goal states that
carrier; under a head that fixes the carrier type, such as `cond`, simp refuses
it as not type correct at reducible transparency, and `rw` applies it. -/

namespace RePPL.Ch.Meaning.Safe.Tactic

open Lean Meta Elab Tactic Probability

variable {context : Syntax.Core.Ctx}

attribute [safe_rule] Safe.weaken Safe.var Safe.unit
  Safe.literal Safe.nullary Safe.failOn Safe.atomEq Safe.indexEq
  Safe.indexArith Safe.pair Safe.projectFirst Safe.projectSecond Safe.inl Safe.inr
  Safe.valueSumCasesOn Safe.lamOn Safe.app Safe.iteOn Safe.binary Safe.unary Safe.reduce
  Safe.tabulateOn Safe.tensorIndex Safe.dotGeneral Safe.scatterAdd Safe.listNil Safe.listCons Safe.listView Safe.listFold
  Safe.roll Safe.unroll Safe.fold
  Safe.argsNil Safe.argsCons Safe.ret Safe.prim Safe.lift Meaning.bind_safe Safe.score
  Safe.sumCases Safe.superpose Safe.memOn Safe.memRecOn Safe.vmap Safe.thunk Safe.force Safe.promoteLift Safe.promoteOn
  Safe.fixOn Safe.rankFixOn Safe.foldM Safe.normalizeTotal Safe.rename

attribute [meaning_simps] Values.var_apply Rules.unit_apply Rules.bool_apply Rules.nat_apply Rules.literal_apply Rules.atom_apply
  Rules.nullary_apply Rules.atomEq_apply Rules.indexEq_apply Rules.indexArith_apply
  Rules.listNil_apply Rules.listCons_apply Rules.pair_apply Rules.projectFirst_apply Rules.projectSecond_apply Rules.inl_apply
  Rules.inr_apply Values.app_apply Values.lam_apply Values.thunk_apply Values.force_apply Values.listFold_apply Values.ite_apply
  Values.valueSumCases_apply Space.Operations.sumCases_apply Values.binary_apply Values.unary_apply Rules.tensorIndex_apply Rules.dotGeneral_apply Rules.scatterAdd_apply Values.tabulate_apply
  Rules.ret_everywhere_of Rules.lift_ret_apply ret_apply lift_apply lookup_head lookup_tail varOn_apply
  inlOn_apply inrOn_apply pairOn_apply projectFirstOn_apply projectSecondOn_apply unitOn_apply
  boolOn_apply atomOn_apply natOn_apply literalOn_apply nullaryOn_apply atomEqOn_apply indexEqOn_apply
  indexArithOn_apply binaryOn_apply unaryOn_apply reduceOn_apply appOn_apply tensorIndexOn_apply dotGeneralOn_apply scatterAddOn_apply
  tabulateOn_apply lamOn_apply List.listNilOn_apply List.listConsOn_apply rollOn_apply unrollOn_apply
  foldOn_apply Rules.argsCons_apply
  Rules.score_apply Rules.prim_apply argsConsOn_apply scoreOn_apply primOn_apply thunkOn_apply
  forceOn_apply List.listFoldOn_apply

attribute [meaning_simps] Probability.QuasiBorel.Hom.apply Space.Values.literalPoint

/-! The derived phrases that are definitions rather than abbreviations: `safe`
sees their heads and applies these rules. -/

attribute [safe_rule] Safe.require Safe.uniform Safe.mean Safe.condition Safe.uniformReal
  Safe.atGrade Safe.seq
  Safe.idImage Safe.ofRenamingImage Safe.liftImage Safe.replaceHeadImage
  Safe.renameImage Safe.preRenameImage Safe.assignmentRenameImage

/-- A recursive table's checked read is safe where its masked read is, when
its fallback is safe everywhere. -/
theorem checkedReadOn {key result rankTy : Syntax.Type.Ty} {region : Safe.Region context}
    {order : Syntax.Core.RankType rankTy} {rank : Syntax.Core.Val [key] rankTy}
    {current requested : Syntax.Core.Val context key} {facts : Syntax.Core.PathFacts context}
    {decreases : Syntax.Core.Decreases order rank current requested facts}
    {handle : Syntax.Core.Val context (.arrow key (.sum .unit result))}
    {fallback : Syntax.Core.Val context result}
    (scrutineeSafe : Safe (Syntax.Core.Phrase.app handle requested) region)
    (fallbackSafe : Safe fallback Measure.Set.univ) :
    Safe (Syntax.Core.checkedRead order rank current requested facts decreases handle fallback) region :=
  Safe.valueSumCasesOn scrutineeSafe
    (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.weaken fallbackSafe)) (Safe.var _)

attribute [safe_rule] checkedReadOn

/-- The safety goal's region is everywhere. -/
meta def regionIsUniv (region : Expr) : Bool := region.isAppOf ``Probability.Measure.Set.univ

/-- How a hypothesis indexes among those `safe` tries at a goal: by the head its
phrase exposes by reducible unfolding. -/
inductive HypothesisHead where
  /-- The hypothesis closes no safety goal. -/
  | none
  /-- Its phrase's head is a constant or a variable that is not a `let`. -/
  | head (index : HeadIndex)
  /-- Its phrase's head indexes nothing, so it is tried at every goal. -/
  | any
  deriving Inhabited

/-- The head a phrase exposes by reducible unfolding when it indexes the
hypotheses: a constant, or a variable that is not a `let`. -/
meta def phraseIndex? (phrase : Expr) : MetaM (Option HeadIndex) := do
  let head := (← TacticAttr.phraseForm phrase).getAppFn
  match head with
  | .const name _ => return some (.const name)
  | .fvar fvarId =>
    if (← fvarId.getDecl).isLet then return none
    return some (.fvar fvarId)
  | _ => return none

/-- How `declaration` indexes among the hypotheses, cached in `heads` by its
variable once its type has no metavariables, so it is read once per local
context. A statement `Safe phrase region`, read past annotations, lets and
beta-redexes, indexes by its phrase's head. A hypothesis that is not a
proposition, or that is a proposition under binders, closes no safety goal.
Any other proposition might unfold to one, and indexes nothing. -/
meta def hypothesisHead (heads : IO.Ref (Std.HashMap FVarId HypothesisHead))
    (declaration : LocalDecl) : MetaM HypothesisHead := do
  if let some known := (← heads.get)[declaration.fvarId]? then return known
  let type ← instantiateMVars declaration.type
  let stated := (← whnfCore type.cleanupAnnotations).cleanupAnnotations
  let found ← match TacticAttr.safePhrase? stated with
    | some phrase => pure (match ← phraseIndex? phrase with | some index => .head index | none => .any)
    | none =>
      if stated.getAppFn.isMVar then pure .any
      else if !(← isProp type) then pure .none
      else if (← whnfR type).isForall then pure .none
      else pure .any
  unless type.hasExprMVar do heads.modify (·.insert declaration.fvarId found)
  return found

/-- Close a hypothesis-shaped goal: a hypothesis at the goal's region, or one
everywhere. Only the hypotheses whose phrase has the goal's head (`head`) are
tried, besides those that index nothing; a goal whose phrase indexes nothing
tries them all. A hypothesis at reducible transparency matches only a phrase
with its head, so no other could close the goal. -/
meta def safeFromHypothesis (heads : IO.Ref (Std.HashMap FVarId HypothesisHead))
    (head : Option HeadIndex) (goal : MVarId) (type : Expr) : MetaM Bool := goal.withContext do
  let mut tried := #[]
  for declaration in ← getLCtx do
    if declaration.isImplementationDetail then continue
    let admitted : Bool := match ← hypothesisHead heads declaration, head with
      | .none, _ => false
      | .any, _ | _, none => true
      | .head index, some goalIndex => index == goalIndex
    if admitted then tried := tried.push declaration
  if tried.isEmpty then return false
  for declaration in tried.reverse do
    if ← withReducible (isDefEq declaration.type type) then
      goal.assign declaration.toExpr
      return true
  for declaration in tried do
    let hypothesis ← instantiateMVars declaration.type
    unless (TacticAttr.safePhrase? hypothesis).isSome && regionIsUniv (hypothesis.getArg! 3) do
      continue
    let saved ← saveState
    try
      let proof ← mkAppM ``Safe.of_univ #[declaration.toExpr]
      if ← withReducible (isDefEq (← inferType proof) type) then
        goal.assign proof
        return true
    catch _ => pure ()
    saved.restore
  return false

/-- A safety goal's statement `Safe phrase region`, read past annotations, lets
and beta-redexes (whnfCore); none for any other goal. The one place a safety
goal is recognized. -/
def safeGoalType? (goal : MVarId) : MetaM (Option Expr) := goal.withContext do
  let type ← whnfCore (← instantiateMVars (← goal.getType)).cleanupAnnotations
  let type := type.cleanupAnnotations
  return if (TacticAttr.safePhrase? type).isSome then some type else none

def safeRetarget (goal : MVarId) (type : Expr) : MetaM (MVarId × Expr) := goal.withContext do
  let phrase ← instantiateMVars (type.getArg! 2)
  let exposed ← TacticAttr.phraseForm phrase
  let exposed ← match exposed.getAppFn.constName?, exposed.getAppArgs with
    | some ``RePPL.Ch.Syntax.Core.Phrase.var, #[context, _, boundVar] =>
        do
          let varType ← whnfR (← inferType boundVar)
          pure <|
            if varType.isAppOfArity ``RePPL.Ch.Syntax.Core.Var 2 then
              mkApp3 exposed.getAppFn context (varType.getArg! 1) boundVar
            else exposed
    | _, _ => pure exposed
  let phraseType ← whnfR (← inferType exposed)
  unless phraseType.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do return (goal, type)
  let context := phraseType.getArg! 0
  let judgment := phraseType.getArg! 1
  if context == type.getArg! 0 && judgment == type.getArg! 1 && exposed == phrase then
    return (goal, type)
  let args := type.getAppArgs
  let retargeted := mkAppN type.getAppFn (((args.set! 0 context).set! 1 judgment).set! 2 exposed)
  return (← goal.replaceTargetDefEq retargeted, retargeted)

/-- The phrase of a safety goal `Safe phrase region`; none for any other goal. -/
def safeTarget? (goal : MVarId) : MetaM (Option Expr) :=
  return (← safeGoalType? goal).map (·.getArg! 2)

/-- The registered rules that may close `Safe phrase region`: those at the head
the phrase exposes by reducible unfolding. -/
def safeRuleCandidates (phrase : Expr) : MetaM (Array Name) := do
  let some head ← TacticAttr.phraseHead? phrase | return #[]
  return TacticAttr.safeRules (← getEnv) head

/-- Read a declared program through its body. For a delivered program,
recover the original term only when it agrees with the definition. -/
def declaredBody? (phrase : Expr) : MetaM (Option Expr) := do
  let .const head _ := phrase.getAppFn | return none
  let env ← getEnv
  if Registry.Provenance.chDeclaredAttribute.hasTag env head then
    return ← withDefault (unfoldDefinition? phrase)
  Registry.Provenance.deliveredBody? phrase

def ruleHead (phrase : Expr) : MetaM Expr := do
  let node ← TacticAttr.phraseForm phrase
  unless (← safeRuleCandidates node).isEmpty do return node
  let some body ← declaredBody? node | return node
  TacticAttr.phraseForm body

/-- Whether `pattern`, an application of `node`'s head, takes at each explicit
argument a variable of the rule not taken before, or a constructor that `node`
also has there by reducible unfolding, taking its own explicit arguments in the
same way. The implicit arguments are left out: they are the types and indices
the explicit ones determine. -/
partial def explicitShape (variables : Array Expr) (pattern node : Expr) :
    StateT (Array Expr) MetaM Bool := do
  unless pattern.getAppNumArgs == node.getAppNumArgs do return false
  let info ← getFunInfoNArgs pattern.getAppFn pattern.getAppNumArgs
  for position in [0:pattern.getAppNumArgs] do
    unless info.paramInfo[position]?.all (·.isExplicit) do continue
    let argument := pattern.getArg! position
    if variables.contains argument then
      if (← get).contains argument then return false
      modify (·.push argument)
      continue
    let .const name _ := argument.getAppFn | return false
    unless (← getEnv).isConstructor name do return false
    let other ← ruleHead (node.getArg! position)
    unless other.getAppFn.constName? == some name do return false
    unless ← explicitShape variables argument other do return false
  return true

/-- Whether `rule` concludes at the head of `phrase` in an explicit shape that
`phrase` has (`explicitShape`). A node of that shape then gives every explicit
argument of the conclusion's phrase, and the node is well typed, so matching it
decides nothing beyond the types and indices those arguments determine. -/
def structuralAt (rule phrase : Expr) : MetaM Bool := do
  let .const head _ := phrase.getAppFn | return false
  forallTelescopeReducing (← inferType rule) fun variables conclusion => do
    let some pattern := (← instantiateMVars conclusion).getAppArgs[2]? | return false
    unless pattern.getAppFn.constName? == some head do return false
    (explicitShape variables pattern phrase).run' #[]

/-- A rule read for matching by syntax: each binder's type and whether it is a
proposition, and the conclusion, each stated over the binders before it. -/
structure SafeRuleShape where
  binders : Array Expr
  propositions : Array Bool
  conclusion : Expr

meta initialize safeRuleShapes :
    RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap Name (Option SafeRuleShape))) ←
  RePPL.Meta.Invocation.Cache.new

/-- The shape of a rule; none for a rule with a universe parameter or an
instance binder, or whose conclusion is not written as a safety statement. -/
meta def safeRuleShape? (rule : Name) : MetaM (Option SafeRuleShape) := do
  let shapes ← safeRuleShapes.current (IO.mkRef {})
  if let some known := (← shapes.get).find? rule then return known
  let shape ← (do
    let info ← getConstInfo rule
    unless info.levelParams.isEmpty do return none
    let mut type := info.type
    let mut binders := #[]
    while type.isForall do
      if type.bindingInfo!.isInstImplicit then return none
      binders := binders.push type.bindingDomain!
      type := type.bindingBody!
    unless (TacticAttr.safePhrase? type).isSome do return none
    let propositions ← forallBoundedTelescope info.type binders.size fun bound _ =>
      bound.mapM fun binder => do isProp (← inferType binder)
    unless propositions.size == binders.size do return none
    return some { binders, propositions, conclusion := type : SafeRuleShape })
  shapes.modify (·.insert rule shape)
  return shape

/-- Match a rule's conclusion against a statement by syntax, giving each binder
the conclusion names its value. A binder named twice must take one value. -/
meta partial def matchShape (count : Nat) (pattern statement : Expr) :
    StateT (Array (Option Expr)) Option Unit := do
  match pattern with
  | .bvar index =>
      let binder := count - 1 - index
      match (← get)[binder]! with
      | some value => if value == statement then pure () else failure
      | none => modify (·.set! binder (some statement))
  | .app function argument =>
      let .app function' argument' := statement | failure
      matchShape count function function'
      matchShape count argument argument'
  | _ => if !pattern.hasLooseBVars && pattern == statement then pure () else failure

/-- Apply a rule whose conclusion matches the goal by syntax, without unifying:
the conclusion gives every binder but the rule's premises, which become the new
goals, in the rule's order. None when the conclusion does not match so, or
leaves a binder that is no proposition without a value. -/
meta def applySafeShape (goal : MVarId) (rule : Name) : MetaM (Option (List MVarId)) := goal.withContext do
  let some shape ← safeRuleShape? rule | return none
  let statement ← instantiateMVars (← goal.getType)
  if statement.hasMVar then return none
  let count := shape.binders.size
  let some ((), values) := (matchShape count shape.conclusion statement).run (Array.replicate count none)
    | return none
  let mut arguments := #[]
  let mut premises := []
  for index in [0:count] do
    match values[index]! with
    | some value => arguments := arguments.push value
    | none =>
        unless shape.propositions[index]! do return none
        let premise ← mkFreshExprSyntheticOpaqueMVar (shape.binders[index]!.instantiateRev arguments)
        arguments := arguments.push premise
        premises := premises ++ [premise.mvarId!]
  goal.assign (mkAppN (mkConst rule) arguments)
  return some premises

/-- Apply one rule to a safety goal at reducible transparency, returning its
premises in source order, or none when its conclusion does not match. A
premise another one's type depends on, as a case split's scrutinee safety is
for its branches, comes before them. A rule `structuralAt` the goal's phrase
that fails there is matched again at default transparency, where only the types
and indices of the node's explicit structure are compared: a fold's algebra,
which the fold types through `List.getD` over its results, against the
elaborated algebra's own type, or a match arm that a computation fold types
through `partOf` against the part type its arms spell. The caller saves and
restores state. -/
def applySafeRule (goal : MVarId) (rule : Name) : MetaM (Option (List MVarId)) := do
  let constant ← mkConstWithFreshMVarLevels rule
  try
    return some (← withReducible (goal.apply constant { newGoals := .all }))
  catch _ => pure ()
  let some phrase ← safeTarget? goal | return none
  unless ← structuralAt constant (← instantiateMVars phrase) do return none
  try some <$> goal.apply constant { newGoals := .all }
  catch _ => pure none

/-- Apply one rule to a safety goal: by syntax where its conclusion matches so
(`applySafeShape`), and by unification otherwise (`applySafeRule`). -/
meta def safeRuleAt (goal : MVarId) (rule : Name) : MetaM (Option (List MVarId)) := do
  if let some premises ← applySafeShape goal rule then return some premises
  applySafeRule goal rule

/-- A goal on a search's path: its phrase, region and local context, and
whether the retry everywhere opened it. -/
structure SafeAncestor where
  phrase : Expr
  region : Expr
  context : Array FVarId
  widened : Bool

/-- How a goal comes back to its search's path, so that no rule may reduce it
further. -/
inductive SafeReturn where
  /-- An ancestor states the same goal: a cycle. -/
  | repeated
  /-- The goal's phrase stands on the path a third time other than by the retry
  everywhere, so a rule changed its region a second time on one path. -/
  | rechanged
  deriving Inhabited

/-- How a goal comes back to `path`, if it does. A rule's premises are about the
phrase's parts, so a path that returns to a phrase changes only its region; one
such change is allowed. -/
meta def SafeAncestor.returns? (path : Array SafeAncestor) (goal : SafeAncestor) :
    Option SafeReturn :=
  let same := path.filter fun ancestor =>
    ancestor.phrase == goal.phrase && ancestor.context == goal.context
  if same.any (·.region == goal.region) then some .repeated
  else if (same.filter (!·.widened)).size + (if goal.widened then 0 else 1) > 2 then some .rechanged
  else none

/-- The safety statements a run has closed, each with its proof and, once the
proof is taken again, the declarations it names that no import supplies: the
safety summaries realized and the lemmas added while the file is elaborated,
which a search that is undone takes back with it. -/
structure SafeProved where
  proofs : Lean.PersistentHashMap Expr Expr := {}
  declared : Lean.PersistentHashMap Expr (Array Name) := {}

meta initialize safeProved : RePPL.Meta.Invocation.Cache (IO.Ref SafeProved) ←
  RePPL.Meta.Invocation.Cache.new

/-- How the search for one safety goal ended. -/
inductive SafeSearch where
  /-- Closed, leaving the side conditions that are not safety goals. -/
  | closed (rest : List MVarId)
  /-- No rule closes it. The failure names the innermost head with no rule. -/
  | refused (failure : Exception)
  /-- Every rule that applied came back to the path, first through `rule`, in
  the way `how` says. -/
  | returned (rule : Name) (how : SafeReturn)
  /-- A candidate stopped at a limit, and no other candidate closed the goal. -/
  | stopped (reason : MessageData)
  deriving Inhabited

/-- Run one candidate of a search under its own heartbeat budget: at most
`reppl.safe.candidateHeartbeats`, and at most what remains of the enclosing
limit. A candidate that runs past its budget or the recursion limit is undone
and reported stopped. A heartbeat limit that also binds outside the candidate
belongs to an enclosing candidate or to the search, and passes through, as
does every exception that is not a resource limit. `none` is a rule whose
conclusion does not match. -/
meta def safeCandidate (rule : Name) (action : MetaM (Option SafeSearch)) :
    MetaM (Option SafeSearch) := do
  let saved ← saveState
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let cap := TacticAttr.reppl.safe.candidateHeartbeats.get context.options * 1000
  let left := max 1 (context.maxHeartbeats - (start - context.initHeartbeats))
  let budget :=
    if context.maxHeartbeats == 0 then cap
    else if cap == 0 then left
    else min cap left
  tryCatchRuntimeEx
    (withTheReader Core.Context
      (fun context => { context with initHeartbeats := start, maxHeartbeats := budget }) action)
    fun error => do
      unless error.isRuntime do throw error
      if error.isMaxHeartbeat &&
          context.maxHeartbeats != 0 &&
          (← IO.getNumHeartbeats) - context.initHeartbeats ≥ context.maxHeartbeats then
        throw error
      saved.restore
      return some (.stopped (if error.isMaxHeartbeat then
          m!"`{rule}` ran past its budget of {budget / 1000} thousand heartbeats \
            (`reppl.safe.candidateHeartbeats`)"
        else m!"`{rule}` ran past the recursion limit (`maxRecDepth`)"))

/-- A safety goal stated under binders, with the binders introduced; none when the
goal is no such statement, or closed when a binder is a variable of the empty
context, which has none. -/
meta def safeBeneath? (goal : MVarId) : MetaM (Option MVarId) := do
  let type ← instantiateMVars (← goal.getType)
  unless type.isForall do return none
  let isSafe ← forallTelescopeReducing type fun _ body => do
    return (TacticAttr.safePhrase? (← whnfCore body).cleanupAnnotations).isSome
  unless isSafe do return none
  let (binders, inner) ← goal.intros
  for binder in binders do
    let binderType ← inner.withContext do whnfR (← inferType (.fvar binder))
    unless binderType.isAppOfArity ``Syntax.Core.Var 2 do continue
    let context ← inner.withContext do whnfR (binderType.getArg! 0)
    unless context.isAppOfArity ``List.nil 1 do continue
    if (← inner.cases binder).isEmpty then break
  return some inner

mutual

/-- Search for a safety goal's proof from the rules `rulesAt` gives at the
phrase's head, below the goals on `path`. A complete proof of the exact
statement before unfolding takes priority. The remaining candidates keep
their order and individual budgets (`safeCandidate`). A `ch def` head at
which `rulesAt` gives no rule is read through its definition
(`declaredBody?`). A goal that comes back to its
path (`SafeAncestor.returns?`) ends that candidate, and the next is tried. A goal whose region
is not everywhere and that no rule closes is retried everywhere. A safety goal
stated under binders is searched beneath them (`safeBeneath?`). A candidate
that stopped at a limit makes the goal's outcome stopped unless another one
closes it, so a limit is never read as a refusal. -/
meta partial def safeSearchNode (rulesAt : Name → MetaM (Array Name))
    (summary : Name → MetaM (Option Name))
    (heads : IO.Ref (Std.HashMap FVarId HypothesisHead)) (proved : IO.Ref SafeProved)
    (path : Array SafeAncestor) (widened : Bool) (goal : MVarId) : MetaM SafeSearch :=
  goal.withContext <| withIncRecDepth do
    if ← goal.isAssigned then return .closed []
    let some written ← safeGoalType? goal | do
      let some inner ← safeBeneath? goal | return .closed [goal]
      return ← safeSearch rulesAt summary heads proved path widened inner
    let (goal, type) ← safeRetarget goal written
    let phrase ← instantiateMVars (type.getArg! 2)
    let region ← instantiateMVars (type.getArg! 3)
    let here : SafeAncestor := { phrase, region, context := (← getLCtx).getFVarIds, widened }
    if ← safeFromHypothesis heads (← phraseIndex? phrase) goal type then return .closed []
    if let some how := SafeAncestor.returns? path here then return .returned .anonymous how
    let path := path.push here
    let premises (widened : Bool) (subgoals : List MVarId) : MetaM SafeSearch := do
      let mut rest := []
      for subgoal in subgoals do
        match ← safeSearch rulesAt summary heads proved path widened subgoal with
        | .closed more => rest := rest ++ more
        | outcome => return outcome
      return .closed rest
    -- A rule whose conclusion matches but whose premises fail reports the
    -- premise's failure, which names the innermost head with no rule.
    let mut refusal : Option Exception := none
    let mut back : Option (Name × SafeReturn) := none
    let mut stop : Option MessageData := none
    let candidates ← match ← TacticAttr.phraseHead? phrase with
      | some head => rulesAt head
      | none => pure #[]
    if written.getArg! 2 != phrase then
      let env ← getEnv
      for rule in candidates do
        let some info := env.findConstVal? rule | continue
        if info.levelParams.isEmpty && info.type == written then
          goal.assign (mkConst rule)
          return .closed []
    if candidates.isEmpty then
      if let some body ← declaredBody? phrase then
        if regionIsUniv region then
          if let some rule ← summary phrase.getAppFn.constName! then
            let saved ← saveState
            let outcome ← safeCandidate rule do
              let some subgoals ← safeRuleAt goal rule | return none
              some <$> premises false subgoals
            if let some (.closed rest) := outcome then return .closed rest
            saved.restore
        let read := mkAppN type.getAppFn (type.getAppArgs.set! 2 body)
        return ← safeSearch rulesAt summary heads proved path widened (← goal.replaceTargetDefEq read)
    for rule in candidates do
      let saved ← saveState
      let outcome ← safeCandidate rule do
        let some subgoals ← safeRuleAt goal rule | return none
        some <$> premises false subgoals
      match outcome with
      | some (.closed rest) => return .closed rest
      | some (.refused failure) => refusal := refusal <|> some failure
      | some (.returned _ how) => back := back <|> some (rule, how)
      | some (.stopped reason) => stop := stop <|> some reason
      | none => pure ()
      saved.restore
    unless regionIsUniv region do
      let saved ← saveState
      let outcome ← safeCandidate ``Safe.of_univ do
        let widen : MetaM (Option (List MVarId)) := do
          try some <$> withReducible (goal.apply (← mkConstWithFreshMVarLevels ``Safe.of_univ))
          catch _ => pure none
        let some subgoals ← widen | return none
        some <$> premises true subgoals
      match outcome with
      | some (.closed rest) => return .closed rest
      | some (.refused failure) => refusal := refusal <|> some failure
      | some (.stopped reason) => stop := stop <|> some reason
      | _ => pure ()
      saved.restore
    if let some reason := stop then return .stopped reason
    if let some failure := refusal then return .refused failure
    if let some (rule, how) := back then return .returned rule how
    let message := match ← TacticAttr.phraseHead? phrase with
      | some head => m!"safe: no registered rule closes the safety of a phrase headed by \
        `{head}`; register one with `@[safe_rule]`, proved from the rules"
      | none => m!"safe: the phrase {phrase} exposes no head constant by reducible \
        unfolding; state its safety as a hypothesis or register a rule for its definition"
    return .refused (.error (← getRef) message)

/-- `safeSearchNode` at a goal the run has not closed. A closed safety statement
with no side condition is kept for the run with its proof, and closes each later
goal that states it where the proof's hypotheses and the declarations of this
file it names still stand, so a phrase many nodes share is proved once. -/
meta partial def safeSearch (rulesAt : Name → MetaM (Array Name))
    (summary : Name → MetaM (Option Name))
    (heads : IO.Ref (Std.HashMap FVarId HypothesisHead)) (proved : IO.Ref SafeProved)
    (path : Array SafeAncestor) (widened : Bool) (goal : MVarId) : MetaM SafeSearch := do
  let statement? ← goal.withContext do
    let type ← instantiateMVars (← goal.getType)
    return if type.hasMVar || (TacticAttr.safePhrase? type).isNone then none else some type
  let some statement := statement?
    | safeSearchNode rulesAt summary heads proved path widened goal
  if let some proof := (← proved.get).proofs.find? statement then
    let environment ← getEnv
    let declared ← match (← proved.get).declared.find? statement with
      | some declared => pure declared
      | none =>
          let declared := proof.getUsedConstants.filter fun name =>
            (environment.getModuleIdxFor? name).isNone
          proved.modify fun known =>
            { known with declared := known.declared.insert statement declared }
          pure declared
    let context := (← goal.getDecl).lctx
    if declared.all environment.containsOnBranch &&
        !(proof.hasAnyFVar fun hypothesis => !context.contains hypothesis) then
      goal.assign proof
      return .closed []
  let outcome ← safeSearchNode rulesAt summary heads proved path widened goal
  if let .closed [] := outcome then
    let proof ← instantiateMVars (mkMVar goal)
    unless proof.hasMVar do
      proved.modify fun known =>
        { proofs := known.proofs.insert statement proof, declared := known.declared.erase statement }
  return outcome

end

/-- Close a safety goal from the rules `rulesAt` gives at each head, under the
search budget `reppl.safe.searchHeartbeats`, returning the side conditions that
are not safety goals. A refusal, a search whose rules only come back to its
path, and a search stopped at a limit are three different errors, and the
second names whether the first such rule repeated a goal or changed a phrase's
region a second time. -/
meta def safeGoalWith (rulesAt : Name → MetaM (Array Name)) (goal : MVarId)
    (summary : Name → MetaM (Option Name) := fun _ => pure none) :
    MetaM (List MVarId) := do
  let context ← readThe Core.Context
  let start ← IO.getNumHeartbeats
  let shared := TacticAttr.reppl.safe.searchHeartbeats.get context.options * 1000
  let left := context.maxHeartbeats - (start - context.initHeartbeats)
  let bounded := shared != 0 && (context.maxHeartbeats == 0 || shared < left)
  let proved ← safeProved.current (IO.mkRef {})
  let search := safeSearch rulesAt summary (← IO.mkRef {}) proved #[] false goal
  let outcome ← if !bounded then search
  else
    tryCatchRuntimeEx
      (withTheReader Core.Context
        (fun context => { context with initHeartbeats := start, maxHeartbeats := shared }) search)
      fun error => do
        unless error.isMaxHeartbeat do throw error
        return .stopped m!"the search ran past its budget of {shared / 1000} thousand \
          heartbeats (`reppl.safe.searchHeartbeats`)"
  match outcome with
  | .closed rest => return rest
  | .refused failure => throw failure
  | .returned rule how =>
      let found := match how with
        | .repeated => m!"leads back to a goal the search is already proving"
        | .rechanged => m!"changes the region of a phrase a second time on one path"
      throwError "safe: no rule that applies makes progress; the first, `{rule}`, {found}; \
      register a rule whose premises are about the phrase's parts"
  | .stopped reason =>
      throwError "safe: inconclusive: {reason}, and no other rule closes the \
      goal"

/-- The name of the safety rule realized for the declared program `head`. -/
def summaryName (head : Name) : Name := head ++ `safe_summary

/-- The name of the marker realized for the declared program `head` once its
safety summary has been attempted, whether or not the attempt closed. -/
def attemptName (head : Name) : Name := head ++ `safe_summary_attempt

/-- Attempt the safety summary of the declared program `head` with `search`:
`Safe (head binders) univ` over the head's binders, with the head read through
its definition once. None when the head is no program, when the search leaves
a side condition or a metavariable, or when it fails or stops at a limit. -/
meta def summaryAttempt (search : MVarId → MetaM (List MVarId)) (head : Name) :
    MetaM (Option (List Name × Expr × Expr)) :=
  tryCatchRuntimeEx (do
    let info ← getConstInfo head
    let constant := mkConst head (info.levelParams.map mkLevelParam)
    forallTelescope info.type fun binders _ => do
      let phrase := mkAppN constant binders
      let phraseType ← whnfR (← inferType phrase)
      unless phraseType.isAppOfArity ``Syntax.Core.Phrase 2 do return none
      let some region ← unfoldDefinition? (mkApp (mkConst ``RePPL.Ch.Meaning.Safe.Region) (phraseType.getArg! 0))
        | return none
      let univ ← mkAppOptM ``Probability.Measure.Set.univ #[some region.appArg!]
      let statement ← mkAppM ``Safe #[phrase, univ]
      let some body ← declaredBody? phrase | return none
      let goal ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Safe #[body, univ])
      unless (← search goal.mvarId!).isEmpty do return none
      let proof ← instantiateMVars goal
      if proof.hasMVar then return none
      return some (info.levelParams, ← mkForallFVars binders statement,
        ← mkLambdaFVars binders proof))
    fun _ => return none

/-- Realize the safety summary of the declared program `head` with `search`:
add `head.safe_summary` when the attempt closes, and the marker
`head.safe_summary_attempt : True` either way. -/
meta def realizeAttempt (search : MVarId → MetaM (List MVarId)) (head : Name) : MetaM Unit := do
  if let some (levelParams, type, value) ← summaryAttempt search head then
    addDecl (.thmDecl { name := summaryName head, levelParams, type, value })
  let marker : TheoremVal :=
    { name := attemptName head, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
  addDecl (.thmDecl marker)

mutual

/-- The safety rule of the declared program `head`, realized once from the
registered rules: `head.safe_summary : ∀ binders, Safe (head binders) univ`.
The attempt runs in the environment the head's realizations see, so its
statement is the same in every module that realizes it, and its marker keeps a
failed attempt, so it is not retried at each use. None when the attempt fails
or the head admits no realizations. -/
meta partial def realizeSummary? (head : Name) : MetaM (Option Name) := do
  let name := summaryName head
  let env ← getEnv
  if env.containsOnBranch name then return some name
  if env.containsOnBranch (attemptName head) then return none
  unless env.areRealizationsEnabledForConst head do return none
  realizeConst head (attemptName head) (realizeAttempt safeGoal head)
  return if (← getEnv).containsOnBranch name then some name else none

/-- Close a safety goal from the registered rules, returning the side
conditions that are not safety goals. A declared program with no rule of its
own at a goal everywhere is closed by its realized summary (`realizeSummary?`)
when it has one, and read through its definition otherwise. -/
meta partial def safeGoal (goal : MVarId) : MetaM (List MVarId) :=
  safeGoalWith (fun head => return TacticAttr.safeRules (← getEnv) head) goal realizeSummary?

end

/-- Close `Safe phrase region` from the registered rules, leaving the side
conditions that are not safety goals. A goal that is not a safety goal is an
error. -/
elab "safe" : tactic => do
  let goal ← getMainGoal
  unless (← safeTarget? goal).isSome do
    throwError "safe: the goal is not a safety goal `Safe phrase region`:{indentExpr (← goal.getType)}"
  replaceMainGoal (← safeGoal goal)

end RePPL.Ch.Meaning.Safe.Tactic

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
