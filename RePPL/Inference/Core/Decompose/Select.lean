module

public import RePPL.Ch.Surface.Under
public import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.Core.Rules
public meta import RePPL.Inference.Core.Decompose.Registry
public meta import RePPL.Inference.Core.Rules
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.ForEachExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ForEachExpr
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
import all Lean.Meta.PPGoal
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.PPGoal
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Decompose.Select

open Lean Meta

def selectionCells (environment : Environment) (_ : Name) : Array (Name × Nat) :=
  (Registry.cellExtension.getState environment).map fun cell =>
    let name := Name.str (Name.str cell.construct (reprStr cell.key))
      (reprStr (cell.declaration, cell.builder))
    let status := match cell.status with
      | .rule => 0
      | .absent => 1
      | .waiting => 2
    let policy := if Rules.explicitCutAttribute.hasTag environment cell.declaration then 1 else 0
    (name, status * 2 + policy)

def selectionReadings (environment : Environment) (_ : Name) : Array (Name × Nat) :=
  (Descriptor.readingExtension.getState environment).map fun reading =>
    (Name.str reading.head (reprStr (reading.declaration, reading.kind)), 0)

def selectionRewrites (environment : Environment) (_ : Name) : Array (Name × Nat) :=
  (Registry.lawRewriteExtension.getState environment).map fun rewrite =>
    (Name.str (rewrite.construct.getD .anonymous)
      (reprStr (rewrite.kind, rewrite.declaration, rewrite.producing, rewrite.applies,
        rewrite.compiler, rewrite.discharger, rewrite.priority)), 0)

def selectionBridges (environment : Environment) (_ : Name) : Array (Name × Nat) :=
  (Registry.bridgeExtension.getState environment).map fun bridge =>
    (Name.str bridge.declaration (reprStr (bridge.sources, bridge.target, bridge.premises)), bridge.rank)

initialize
  Ch.Registry.Reads.registerReader `decompose.bridges selectionBridges
  Ch.Registry.Reads.registerReader `decompose.cells selectionCells
  Ch.Registry.Reads.registerReader `decompose.readings selectionReadings
  Ch.Registry.Reads.registerReader `decompose.rewrites selectionRewrites

/-- The code definitions a program names, read through: whether a constant's
type ends in a phrase. -/
def producesPhrase (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ result =>
    return (← whnfR result).isAppOf ``Ch.Syntax.Core.Phrase

/-- The constants a term names outside its proofs: a subterm headed by a
theorem is a proof, which a program may carry but never runs. -/
def programConstants (term : Expr) : MetaM (Array Name) := do
  let found ← IO.mkRef (#[] : Array Name)
  forEachExpr' term fun sub => do
    if let .const name _ := sub then
      unless (← found.get).contains name do found.modify (·.push name)
      return false
    if let .const head _ := sub.getAppFn then
      if let some (.thmInfo _) := (← getEnv).find? head then return false
    return true
  found.get

/-- The constructs among `wanted` that a program mentions, directly or through
the code definitions it names, outside the proofs it carries. -/
partial def mentionedConstructs (wanted : Array Name) (program : Expr) : MetaM (Array Name) := do
  let visited ← IO.mkRef ({} : NameSet)
  let found ← IO.mkRef (#[] : Array Name)
  let rec visit (term : Expr) : MetaM Unit := do
    for name in ← programConstants term do
      if wanted.contains name then
        unless (← found.get).contains name do found.modify (·.push name)
        continue
      if (← visited.get).contains name then continue
      visited.modify (·.insert name)
      let some (.defnInfo definition) := (← getEnv).find? name | continue
      unless ← producesPhrase definition.type do continue
      visit definition.value
  visit (← instantiateMVars program)
  found.get

/-- Whether a rewrite's test holds at a program: the kernel reduces the test
applied to it to `true`. A test whose argument the program does not fit does
not hold, and one the kernel cannot reduce is an error that names it. -/
def holdsAt (test : Name) (program : Expr) (arguments : Array Expr := #[]) : MetaM Bool := do
  let applied ← try mkAppM test (arguments.push program) catch _ => return false
  match Kernel.whnf (← getEnv) (← getLCtx) applied with
  | .ok value => return value.isConstOf ``Bool.true
  | .error error =>
      if error matches .interrupted then throwInterruptException
      throwError "the law rewrite test `{test}` does not reduce at the program: \
        {error.toMessageData (← getOptions)}"

/-- The registered rewrites of the given kinds that apply at a program, in
registration order: a rewrite applies where the program mentions its
construct, if it names one, and where its test holds, if it names one. Only the
rewrites `eligible` admits are considered, so the others' tests never run. -/
def applyingAt (kinds : Array Registry.RewriteKind) (program : Expr)
    (eligible : Registry.LawRewrite → Bool := fun _ => true) :
    MetaM (Array Registry.LawRewrite) := do
  let environment ← getEnv
  Ch.Registry.Reads.record `decompose.rewrites .anonymous fun _ =>
    selectionRewrites environment .anonymous
  let registered := (Registry.lawRewriteExtension.getState environment).filter
    fun rewrite => kinds.contains rewrite.kind && eligible rewrite
  if registered.isEmpty then return #[]
  let mentioned ← mentionedConstructs (registered.filterMap (·.construct)) program
  registered.filterM fun rewrite => do
    if let some construct := rewrite.construct then
      unless mentioned.contains construct do return false
    match rewrite.applies with
    | some test => holdsAt test program
    | none => return true

/-- The rewrites `derive` tries at a program before its rules: exploiting ones
first, then realizing ones, each kind in registration order, among those
`eligible` admits (`applyingAt`). -/
def rewritesAt (program : Expr) (eligible : Registry.LawRewrite → Bool := fun _ => true) :
    MetaM (Array Registry.LawRewrite) := do
  let applying ← applyingAt #[.exploit, .realize] program eligible
  return applying.filter (·.kind == .exploit) ++ applying.filter (·.kind == .realize)

/-- The shape rewrites that apply at a program, in registration order, which
`derive` tries where every rule refuses, among those `eligible` admits
(`applyingAt`). -/
def shapeRewritesAt (program : Expr) (eligible : Registry.LawRewrite → Bool := fun _ => true) :
    MetaM (Array Registry.LawRewrite) :=
  applyingAt #[.shape] program eligible

/-- A phrase in constructor form: its head reduced to a constructor by the
kernel, and each phrase argument in constructor form in turn. A derived form the
registry names keeps its name, as `constructOf?` reads it, and its phrase
arguments are put in constructor form. Host values stay as written. -/
partial def phraseForm (term : Expr) : MetaM Expr := do
  let term ← instantiateMVars term
  let derived := term.getAppFn.constName?.any fun head =>
    Registry.constructs.any (·.2 == head)
  let term ← if derived then pure term
    else ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) term)
  let .const name _ := term.getAppFn | return term
  unless derived || (← getEnv).isConstructor name do return term
  let arguments ← term.getAppArgs.mapM fun argument => do
    if argument.isSort then return argument
    if (← whnfR (← inferType argument)).isAppOf ``Ch.Syntax.Core.Phrase then
      phraseForm argument
    else
      return argument
  return mkAppN term.getAppFn arguments

def isRule (environment : Environment) (declaration : Name) : Bool :=
  (Registry.cellExtension.getState environment).any fun cell =>
    cell.status == .rule && cell.declaration == declaration

def exposeReturnedSource (program : Expr) : MetaM Expr := do
  unless program.isAppOfArity ``Ch.Syntax.Core.Phrase.bind 7 do return program
  let source := program.getArg! 5
  let mut inner := source.consumeMData
  while let some under := Ch.Surface.Under.read? inner do
    inner := under.body.consumeMData
  unless inner != source.consumeMData && (← whnfR inner).isAppOf ``Ch.Syntax.Core.Phrase.ret do
    return program
  return mkApp2 program.appFn!.appFn! (← whnfD source) program.appArg!

/-- The constructs a goal's program reads as for selection, in the order its
head unfolds: at each step the construct `Registry.constructOf?` names, a
derived form's name or a `Phrase` constructor, then the `Phrase` constructor
beneath a derived form, then the program with its head definition unfolded by
one `Registry.unfoldHead?` step, within `Registry.unfoldBound`. A program a
definition names, as a `ch def` is, reads as its body's constructs, and a
derived form reads as the constructs of its definition. Each construct comes
with the form the program was read at, the number of `unfoldHead?` steps
taken to reach it, and the definitions those steps read a field of
(`Registry.namedThrough?`). -/
def readings (program : Expr) : MetaM (Array (Name × Expr × Nat × Array Expr)) := do
  let mut program := program
  let mut wrap : Expr → Expr := id
  let mut found : Array (Name × Expr × Nat × Array Expr) := #[]
  let mut through : Array Expr := #[]
  for step in [0:Registry.unfoldBound] do
    if let some construct ← Registry.constructOf? program then
      unless found.any (·.1 == construct) do
        found := found.push (construct, wrap program, step, through)
    let reduced ← whnfR (← instantiateMVars program).consumeMData
    if let some head := reduced.getAppFn.constName? then
      if Registry.constructs.any (·.2 == head) && !found.any (·.1 == head) then
        found := found.push (head, wrap reduced, step, through)
      if (← getEnv).isConstructor head then return found
    if let some named ← Registry.namedThrough? program then
      unless through.contains named do through := through.push named
    let some unfolded ← Registry.unfoldHead? program | return found
    if reduced.isAppOfArity ``Ch.Syntax.Core.Phrase.weaken 4 then
      if let some construct ← Registry.constructOf? unfolded then
        unless found.any (·.1 == construct) do
          found := found.push (construct, wrap unfolded, step + 1, through)
      let outer := wrap
      wrap := fun inner => outer (mkApp reduced.appFn! inner)
      program := reduced.appArg!
    else
      program ← exposeReturnedSource unfolded
  return found

/-- The constructs a goal's program reads as for selection (`readings`). -/
def constructsAt (program : Expr) : MetaM (Array Name) :=
  return (← readings program).map (·.1)

/-- An identity that marks a goal changed to the view a rule is applied at
(`viewFor`), so a derivation's trace shows the step. -/
def viewed.{u} {Goal : Sort u} (value : Goal) : Goal := value

structure ViewScope where
  context : LocalContext
  instances : LocalInstances
  zetaDeltaSet : FVarIdSet
  reduction : UInt64
  stable : Bool

def ViewScope.capture : MetaM ViewScope := do
  let configuration ← readThe Meta.Context
  let context := configuration.lctx
  let mut stable := configuration.customCanUnfoldPredicate?.isNone && configuration.defEqCtx?.isNone
  for declaration in context do
    if declaration.type.hasMVar || declaration.type.hasLevelMVar ||
        declaration.value?.any (fun value => value.hasMVar || value.hasLevelMVar) then
      stable := false
  return { context, instances := configuration.localInstances, zetaDeltaSet := configuration.zetaDeltaSet, reduction := (← getConfigWithKey).key, stable }

/-- Whether two local declarations are the same: the same free variable, name,
type, value, binder and kind, at the same position. -/
def sameDeclaration : Option LocalDecl → Option LocalDecl → Bool
  | none, none => true
  | some left, some right =>
      left.fvarId == right.fvarId && left.userName == right.userName && left.index == right.index &&
        left.type == right.type && left.value? (allowNondep := true) == right.value? (allowNondep := true) &&
        left.binderInfo == right.binderInfo && left.kind == right.kind
  | _, _ => false

/-- Whether two local contexts declare the same variables in the same order. -/
def sameContext (left right : LocalContext) : Bool :=
  left.decls.size == right.decls.size &&
    (List.range left.decls.size).all fun index =>
      sameDeclaration (left.decls.get! index) (right.decls.get! index)

/-- Whether two instance lists name the same classes at the same variables. -/
def sameInstances (left right : LocalInstances) : Bool :=
  left.size == right.size &&
    (left.zip right).all fun (first, second) =>
      first.className == second.className && first.fvar == second.fvar

/-- Whether two sets hold the same free variables. -/
def sameVariables (left right : FVarIdSet) : Bool :=
  let left : Std.TreeSet FVarId (Name.quickCmp ·.name ·.name) := left
  let right : Std.TreeSet FVarId (Name.quickCmp ·.name ·.name) := right
  left.size == right.size && left.all right.contains

/-- Whether a view read in `scope` still reads the same here. A view lives within
one `derive` invocation, where the environment only grows and a constant keeps
its definition, so the environment is not compared; the local scope and the
reduction policy are, exactly. -/
def ViewScope.current (scope : ViewScope) : MetaM Bool := do
  let configuration ← readThe Meta.Context
  return scope.stable && configuration.customCanUnfoldPredicate?.isNone &&
    configuration.defEqCtx?.isNone && scope.reduction == (← getConfigWithKey).key &&
    sameContext scope.context configuration.lctx &&
    sameInstances scope.instances configuration.localInstances &&
    sameVariables scope.zetaDeltaSet configuration.zetaDeltaSet

structure GoalView where
  scope : ViewScope
  original : Expr
  target : Expr
  correspondence : Option Expr := none

def GoalView.reusableAt (view : GoalView) (target : Expr) : MetaM Bool := do
  unless ← view.scope.current do return false
  if view.original.hasMVar || view.original.hasLevelMVar ||
      view.target.hasMVar || view.target.hasLevelMVar ||
      view.correspondence.any (fun proof => proof.hasMVar || proof.hasLevelMVar) then
    return false
  return view.original == (← instantiateMVars target)

/-- A site as a rule is applied at a reading of its program: the program in the
form it was read at, and each other field of a definition the reading read a
field of unfolded the same way (`Registry.restateFields`), so the request's
indices are stated at what the program is. The site itself at step 0. -/
def readingView (site program form : Expr) (step : Nat) (through : Array Expr) : MetaM Expr := do
  if step == 0 then return site
  let replace (target : Expr) := target.replace fun part => if part == program then some form else none
  let mut restated := replace site
  if restated == site && form != program then restated := replace (← whnfR site)
  for named in through do restated ← Registry.restateFields named restated
  return restated

structure RuleSelection where
  declaration : Name
  rank : Nat
  band : Rules.Band := .rule
  construct : Name
  form : Expr
  step : Nat
  scope : ViewScope
  original : Expr
  program : Expr
  target : Expr

def RuleSelection.view (selection : RuleSelection) : GoalView :=
  { scope := selection.scope, original := selection.original, target := selection.target }

/-- The view a rule is applied at: when selection read the rule's construct in
a site's program only after unfolding its head (`readings`), the site as
`readingView` restates it, and otherwise none. A rule is applied
where it was selected, so a rule stated at a construct matches a program that
reads as that construct only beneath a definition. -/
def viewFor (rule : Name) (site : Expr) : MetaM (Option Expr) := do
  let constructs := (Registry.cellExtension.getState (← getEnv)).filterMap fun cell =>
    if cell.status == .rule && cell.declaration == rule then some cell.construct else none
  if constructs.isEmpty then return none
  let some (_, program) ← Descriptor.answerParts? site | return none
  let some (_, form, step, through) := (← readings program).find? (constructs.contains ·.1)
    | return none
  if step == 0 then return none
  let restated ← readingView site program form step through
  return if restated == site then none else some restated

/-- The rules `derive` may try at a site, one stage per construct the site's
program reads as (`constructsAt`) that has rule cells at the goal's key, in
that order. A derived form is a construct at a key where it has a rule and reads
as its definition everywhere else: `derive` tries a later stage only when every
rule of the earlier ones refuses, so a rule at a derived form adds answers and
removes none. Each rule comes with its rank, and `derive` tries a stage's rules
in tiers of descending rank. A precheck can refuse a candidate at the form
of its construct. A `Registry.RequestPrecheck` can also inspect the request.
Each verdict comes with the rule it was read for. -/
def selectionsChecked (site : Expr) :
    MetaM (Array (Array RuleSelection) × Array (Name × Registry.PrecheckVerdict)) := do
  let site ← instantiateMVars site
  let scope ← ViewScope.capture
  let environment ← getEnv
  Ch.Registry.Reads.record `decompose.cells .anonymous fun _ =>
    selectionCells environment .anonymous
  Ch.Registry.Reads.record `decompose.readings .anonymous fun _ =>
    selectionReadings environment .anonymous
  let some (request, program) ← Descriptor.answerParts? site | return (#[], #[])
  let key? := (← Descriptor.describe request).key?
  let mut stages : Array (Array RuleSelection) := #[]
  let mut verdicts : Array (Name × Registry.PrecheckVerdict) := #[]
  for (construct, form, step, through) in ← readings program do
    let target ← readingView site program form step through
    let mut stage : Array RuleSelection := #[]
    let candidates := match key? with
      | some key => Registry.cellsAt environment construct key ++ Registry.cellsAt environment construct .any
      | none => Registry.cellsAt environment construct .any
    for cell in candidates do
      if cell.status != .rule || stage.any (·.declaration == cell.declaration) ||
          stages.any (·.any (·.declaration == cell.declaration)) ||
          Rules.explicitCutAttribute.hasTag environment cell.declaration then continue
      if let some verdict ← cell.prechecked request form then
        verdicts := verdicts.push (cell.declaration, verdict)
        if verdict matches .refuse _ then continue
      stage := stage.push
        { declaration := cell.declaration, rank := cell.rank, band := cell.band, construct, form,
          step, scope, original := site, program, target }
    unless stage.isEmpty do stages := stages.push stage
  return (stages, verdicts)

def candidatesChecked (site : Expr) :
    MetaM (Array (Array (Name × Nat)) × Array (Name × Registry.PrecheckVerdict)) := do
  let (stages, verdicts) ← selectionsChecked site
  return (stages.map (·.map fun selection => (selection.declaration, selection.rank)), verdicts)

/-- The rules `derive` may try at a site, as `candidatesChecked` gives them. -/
def candidates (site : Expr) : MetaM (Array (Array (Name × Nat))) :=
  return (← candidatesChecked site).1

structure BridgeAttempt where
  bridge : Registry.Bridge
  goal : Registry.CellKey × Expr

def bridges (site : Expr) : MetaM (Array BridgeAttempt) := do
  let environment ← getEnv
  Ch.Registry.Reads.record `decompose.bridges .anonymous fun _ =>
    selectionBridges environment .anonymous
  let some (request, program) ← Descriptor.answerParts? site | return #[]
  let some key := (← Descriptor.describe request).key? | return #[]
  let program ← instantiateMVars program
  return (Registry.bridgesTo environment key).filterMap fun bridge =>
    if Rules.explicitCutAttribute.hasTag environment bridge.declaration then none
    else some { bridge, goal := (key, program) }

partial def bindPrefix? (program : Expr) : MetaM (Option Expr) := do
  let bare ← whnfR (← instantiateMVars program).consumeMData
  if bare.isAppOf ``Ch.Syntax.Core.Phrase.weaken then return ← bindPrefix? bare.appArg!
  if bare.isAppOf ``Ch.Syntax.Core.Phrase.bind && bare.getAppNumArgs ≥ 2 then
    return some bare.appFn!.appArg!
  return none

def restatesPrefix (active site : Expr) : MetaM Bool := do
  let some (_, running) ← Descriptor.answerParts? active | return false
  let some (_, asked) ← Descriptor.answerParts? site | return false
  let some first ← bindPrefix? running | return false
  let some second ← bindPrefix? asked | return false
  return (← instantiateMVars first) == (← instantiateMVars second)

end RePPL.Inference.Core.Decompose.Select

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
