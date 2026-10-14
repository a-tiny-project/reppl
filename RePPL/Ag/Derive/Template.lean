import RePPL.Ag.Derive.Density
import RePPL.Ag.Templates.Registry
import RePPL.Ag.Continuous.Match

/-! Applying a template at a goal, as `refine` applies a term.

A template is an ordinary declaration. Its parameters are the binders that are
data no rule supplies: Church code the caller writes, such as a proposal. Its
other binders are premises and obligations: answers to requests about the
parameters, the model's parts, or programs the template builds, interpretations,
and propositions. A binder with a default, an instance or an automatic argument,
is closed by that default. Its
conclusion is an `Answer`, or a `Refinement` of one, the rule shape of a checked
plan. The contract is the declaration's own proof, checked once.

`cut_with t (name := value)*` elaborates `t`, makes one metavariable per binder,
and unifies the conclusion with the goal, which fills the binders the goal
determines: the source, its context, its result type. Each named value then
fills the binder of that name. Every binder still open becomes a goal tagged
`<goal tag>.<template>.<binder>`, in the declaration's order, and a
`Refinement` conclusion adds one goal per premise of its dependent telescope,
tagged by the name its plan binds that premise under. So an omitted parameter is
a goal the caller can select with `case`, never a default.

`derive` then runs on each goal that is a request, `Answer S r p` for any
request `r` and program `p`, and on each interpretation the goals need: an
interpretation is canonical plumbing, which a template states only to name a
program's kernel. A premise may ask a different request of a different program
than the goal does, such as a sampler of the proposal; `derive` answers it as
it would answer that request at the root. A goal whose type still mentions an
open parameter is left alone, and so is every other goal. The holes `derive`
leaves inside a premise are tagged under that premise.

The goals `cut_with` opens are synthetic opaque, so a later unification never
assigns them: `derive` cannot choose a proposal by matching a cut. A candidate
is transactional. A conclusion that does not match the goal, a parameter the
template does not bind, or a value of the wrong type fails the tactic and
restores the state from before it, so `first | cut_with a | cut_with b` tries
`b` on the untouched goal.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Elab Tactic Meta

/-- The name a template's goals are tagged under: the last component of the
constant it applies, or the local's name. -/
def templateName (head : Expr) : MetaM Name := do
  let name ← match head.getAppFn with
    | .const (.str _ last) _ => pure (Name.mkSimple last)
    | .fvar local_ => local_.getUserName
    | _ => pure `template
  return name.eraseMacroScopes

/-- One named parameter of a template application. -/
syntax cutArgument := "(" ident " := " term ")"

/-- The template a term names: the constant or local it applies, with no
implicit argument inserted, and the name its goals are tagged under. -/
def templateHead (template : Term) : TacticM (Expr × Name) := do
  let head ← elabTermForApply template (mayPostpone := false)
  let head ← instantiateMVars head
  return (head, ← templateName head)

/-- A binder's role: its name, or its position when the declaration left it
anonymous. -/
def binderRole (binder : Name) (index : Nat) : Name :=
  let binder := binder.eraseMacroScopes
  if binder.isAnonymous || binder.hasMacroScopes || binder.isInternal then
    .mkSimple s!"arg{index}"
  else
    binder

/-- The premise of a plan, as a term of its `Premise` type built from one goal
per premise of its dependent telescope. A premise's role is the name the plan
binds it under, `fun role => …`, read before the premise is filled. A plan
spelled through a definition is unfolded until it shows a telescope. Past a
constructor other than `dependent` and `solved`, the rest of the premise is one
goal, `premise`. -/
partial def planPremise (plan : Expr) (tag : Name) : MetaM (Expr × Array MVarId) := do
  let plan := (← instantiateMVars plan).headBeta
  if plan.isAppOfArity ``Refinement.dependent 3 then
    let head := plan.getArg! 1
    let tail := plan.getArg! 2
    let role := match tail with
      | .lam binder .. => binderRole binder 0
      | _ => `premise
    let goal ← mkFreshExprSyntheticOpaqueMVar head (tag ++ role)
    let (rest, goals) ← planPremise (mkApp tail goal) tag
    let family ← withLocalDeclD `head head fun point => do
      mkLambdaFVars #[point] (← mkAppM ``Refinement.Premise #[(mkApp tail point).headBeta])
    let term ← mkAppOptM ``PSigma.mk #[head, family, goal, rest]
    return (term, #[goal.mvarId!] ++ goals)
  if plan.isAppOfArity ``Refinement.solved 2 then
    return (mkConst ``Unit.unit, #[])
  if let .letE _ _ value body _ := plan then
    return ← planPremise (body.instantiate1 value) tag
  if let some unfolded ← unfoldDefinition? plan then
    return ← planPremise unfolded tag
  let premise ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Refinement.Premise #[plan])
    (tag ++ `premise)
  return (premise, #[premise.mvarId!])

/-- Whether a premise asks for an interpretation at every value of its binders,
as a template over a family of programs does. -/
def interpretationFamily (type : Expr) : MetaM Bool := do
  -- A law-side family asks its evidence directly, read before reduction.
  if ← forallTelescope type fun binders body => do
      return !binders.isEmpty &&
        (← Continuous.semanticHead? body).any fun head => head.side == .law && !head.kernel then
    return true
  forallTelescopeReducing type fun binders body => do
    if binders.isEmpty then
      return false
    let some inner := (← whnfR body).app1? ``Nonempty | return false
    return (← Continuous.semanticHead? (← whnfR inner)).any
      fun head => head.side == .kernel && !head.kernel

/-- Whether `derive` runs on a goal `cut_with` opened: a request, an
interpretation, an interpretation at every value of a family's index, the
plumbing a template states to name a program's kernel, or a reference's
s-finiteness at every parameter. -/
def cutDerivable (type : Expr) : MetaM Bool := do
  -- Read before reduction, which unfolds `Interpretable` into its domain.
  if (← Continuous.semanticHead? type).any (!·.kernel) then
    return true
  let type ← whnfR type
  if type.isAppOf ``Answer || (← Continuous.semanticHead? type).any (!·.kernel) then
    return true
  if ← interpretationFamily type then
    return true
  forallTelescopeReducing type fun _ body => do
    return (← whnfR body).isAppOf ``Problib.Measure.Measure.SFinite

/-- A `Nonempty` interpretation premise, which a plan states so that compiled
code erases it, is shown and derived as the interpretation it asks for. The
witness goal keeps the premise's tag. -/
def exposeNonempty (goal : MVarId) : MetaM MVarId := goal.withContext do
  let type ← whnfR (← instantiateMVars (← goal.getType))
  let some inner := type.app1? ``Nonempty | return goal
  unless (← Continuous.semanticHead? (← whnfR inner)).any
      (fun head => head.side == .kernel && !head.kernel) do
    return goal
  let tag ← goal.getTag
  let witness ← mkFreshExprSyntheticOpaqueMVar inner tag
  goal.assign (← mkAppM ``Nonempty.intro #[witness])
  return witness.mvarId!

/-- The tag of a hole `derive` left inside a premise: under the premise's tag,
unless it is already there. -/
def holeTag (premise hole : Name) : Name :=
  if hole.isAnonymous then premise
  else if premise.isPrefixOf hole then hole
  else premise ++ hole

/-- `Expr.eta` through the metadata an implicit lambda carries, repeated
while the result is again an eta-redex. -/
partial def etaThroughMData (expression : Expr) : Expr :=
  match expression.consumeMData with
  | .lam name domain body info =>
    match (etaThroughMData body).consumeMData with
    | .app function argument =>
      if argument.consumeMData == .bvar 0 && !function.hasLooseBVar 0 then
        etaThroughMData (function.lowerLooseBVars 1 1)
      else
        .lam name domain body info
    | _ => .lam name domain body info
  | other => other

/-- Read a binder the goal states but unification leaves open. A binder that
occurs in the conclusion only as a proof, such as a parameter encoding's
measurability, matches the goal's proof by proof irrelevance without being
assigned. Walking the conclusion and the goal side by side, through
applications of one head, assigns each such binder the goal's own term. Where
the heads differ and the conclusion's is a theorem, the walk opens that
theorem's proof once, since a template may state a proof through a lemma the
goal does not name. The goal's own metavariables, `outside`, are never
assigned. The walk stops at `depth` levels. -/
partial def readDetermined (binders : Array Expr) (outside : Array MVarId)
    (pattern target : Expr) (depth : Nat := 32) (opened : Bool := false) : MetaM Unit := do
  if depth == 0 then
    return
  -- A binder of function type, such as a measurability, is stated eta-expanded.
  -- Reducing once can expose an assigned metavariable, so instantiate again.
  let pattern := etaThroughMData (← instantiateMVars (etaThroughMData (← instantiateMVars pattern)))
  let target := etaThroughMData target
  -- Unification may have eta-expanded a binder into a fresh natural
  -- metavariable, which stands for it.
  if let .mvar id := pattern then
    let ours := binders.contains pattern || ((← id.getKind).isNatural && !outside.contains id)
    if ours && !(← id.isAssigned) && !(← id.isDelayedAssigned) then
      if ← isDefEq (← inferType pattern) (← inferType target) then
        id.assign target
    return
  unless pattern.hasMVar do
    return
  let (pattern, target) ← if pattern.getAppFn == target.getAppFn then pure (pattern, target)
    else pure (etaThroughMData (← whnfR pattern), etaThroughMData (← whnfR target))
  let (patternHead, patternArguments) := (pattern.getAppFn, pattern.getAppArgs)
  let (targetHead, targetArguments) := (target.getAppFn, target.getAppArgs)
  if !opened && patternHead != targetHead then
    if let .const name levels := patternHead then
      if let some (.thmInfo info) := (← getEnv).find? name then
        let proof := info.value.instantiateLevelParams info.levelParams levels
        readDetermined binders outside (proof.beta patternArguments) target (depth - 1) true
        return
  unless patternHead.isConst && patternHead == targetHead &&
      patternArguments.size == targetArguments.size do
    return
  for (inner, outer) in patternArguments.zip targetArguments do
    readDetermined binders outside inner outer (depth - 1)

/-- Whether a binder asks for a request's answer or plan, or a family of
them: a hole a template call may fill. -/
def requestPremise (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type.consumeTypeAnnotations fun _ body => do
    let reduced ← whnfR body
    return reduced.isAppOf ``Answer || reduced.isAppOf ``Refinement

/-- The optional hole's value type, when a binder is one: `OptionalHole T`,
under its default. -/
def optionalHole? (type : Expr) : Option Expr :=
  let type := type.consumeTypeAnnotations
  if type.isAppOfArity ``OptionalHole 1 then some type.appArg! else none

/-- What a hole asks for, as the refusals name it. -/
def holeKind (type : Expr) (info : BinderInfo) : MetaM MessageData := do
  if optionalHole? type |>.isSome then return m!"optional"
  if ← requestPremise type then return m!"request"
  if info.isInstImplicit then return m!"obligation"
  if ← forallTelescopeReducing type.consumeTypeAnnotations fun _ body => isProp body then
    return m!"obligation"
  return m!"parameter"

/-- The holes a caller may name: each binder the goal left open, with what it
asks for and its type. -/
def holeListing (binders : Array (Name × Expr)) (infos : Array BinderInfo) :
    TacticM MessageData := do
  let mut lines := m!""
  for ((role, argument), info) in binders.zip infos do
    if (← argument.mvarId!.isAssigned) || (← argument.mvarId!.isDelayedAssigned) then
      continue
    let type ← instantiateMVars (← inferType argument)
    let shown := (optionalHole? type).getD type.consumeTypeAnnotations
    lines := m!"{lines}\n  {role} ({← holeKind type info}): {MessageData.nest 4 m!"{shown}"}"
  return lines

/-- Whether a constant has a template's shape: it concludes in a request, and
an explicit binder asks one, a hole a caller fills by name. -/
def templateShaped (constant : Name) : MetaM Bool := do
  forallTelescopeReducing (← getConstInfo constant).type fun binders body => do
    unless ← requestPremise body do return false
    binders.anyM fun binder => do
      return (← binder.fvarId!.getBinderInfo).isExplicit &&
        (← requestPremise (← inferType binder))

/-- Whether a named value is a tactic block, which runs at its hole's goal when
an arm would. -/
def tacticValue (value : Term) : Bool :=
  value.raw.isOfKind ``Lean.Parser.Term.byTactic

/-- The template call a named value is, when it is one: an identifier naming a
constant, alone or applied to named arguments only, as `importance (proposal :=
drift)`. A local of the same name shadows it. A constant of a template's shape
applied to a positional argument is refused, since a template takes its holes
by name. -/
def nestedCall? (value : Term) : TacticM (Option (Term × Array (Ident × Term))) := do
  let stx := value.raw
  let (head, arguments) :=
    if stx.isIdent then (stx, #[])
    else if stx.getKind == ``Lean.Parser.Term.app then (stx[0], stx[1].getArgs)
    else (Syntax.missing, #[])
  unless head.isIdent do return none
  if (← getLCtx).findFromUserName? head.getId |>.isSome then return none
  let constant? : Option Name ←
    try some <$> realizeGlobalConstNoOverload head catch _ => pure none
  let some constant := constant? | return none
  let mut named : Array (Ident × Term) := #[]
  for argument in arguments do
    if argument.getKind == ``Lean.Parser.Term.namedArgument then
      named := named.push (⟨argument[1]⟩, ⟨argument[3]⟩)
    else
      if ← templateShaped constant then
        throwErrorAt argument "cut_with: name the parameter: \
          `{constant.getString!} (<hole> := …)`"
      return none
  return some (⟨head⟩, named)

/-- Fill one named binder: the value is elaborated at the binder's type and
unified with the binder, which the goal may already have determined. -/
def fillNamed (template : Name) (binders : Array (Name × Expr)) (infos : Array BinderInfo)
    (name : Ident) (value : Term) : TacticM Unit := do
  let wanted := name.getId.eraseMacroScopes
  let some (_, argument) := binders.find? (·.1 == wanted)
    | throwErrorAt name "cut_with: `{template}` has no hole `{wanted}`. Its holes are:\
        {← holeListing binders infos}"
  let type ← instantiateMVars (← inferType argument)
  -- A value of the wrong type fails the application rather than becoming
  -- `sorry`, so a caller, or a lift, can try elsewhere.
  let elaborated ← Term.withoutErrToSorry do
    let elaborated ← Term.elabTermEnsuringType value type
    Term.synthesizeSyntheticMVarsNoPostponing
    pure elaborated
  unless ← isDefEq argument elaborated do
    throwErrorAt value "cut_with: the goal determines `{wanted}` as{indentExpr
      (← instantiateMVars argument)}\nwhich is not{indentExpr elaborated}"

/-- Whether a binder is a premise, which `derive` or its own closer may supply,
rather than a parameter, which only the caller chooses: an answer or a plan, an
interpretation, a reference's s-finiteness, a proposition, or an instance. A family of premises, such as an
answer at every input, is a premise. A default does not make a binder a
premise: a data binder with a default is still a parameter. Only an `autoParam`
may close it, as computation on the goal; an `optParam`'s value is a choice and
is not applied. -/
def isPremise (type : Expr) (info : BinderInfo) : MetaM Bool := do
  if info.isInstImplicit then
    return true
  forallTelescopeReducing type.consumeTypeAnnotations fun _ body => do
    if ← isProp body then
      return true
    let reduced ← whnfR body
    return reduced.isAppOf ``Answer || reduced.isAppOf ``Refinement ||
      (← Continuous.semanticHead? reduced).any (!·.kernel) ||
      reduced.isAppOf ``Problib.Measure.Measure.SFinite

/-- What a binder's default did: nothing, closed a premise, or computed a data
binder by its `autoParam` tactic. -/
inductive DefaultClosure where
  | none
  | premise
  | computed (tactic : Syntax)

/-- Close a binder the template gives a default. A premise closes by its
`optParam` value, its `autoParam` tactic, or instance search. A data binder
closes only by its `autoParam` tactic, which computes it from the goal, as
recognizing a finite block does; an `optParam` value is a choice, so it is
never applied to data. A closer that fails leaves the binder open and changes
nothing. -/
def closeDefault (argument : Expr) (info : BinderInfo) : TacticM DefaultClosure := do
  let goal := argument.mvarId!
  if ← goal.isAssigned then
    return .none
  let type ← instantiateMVars (← goal.getType)
  let premise ← isPremise type info
  if premise then
    if let some value := type.getOptParamDefault? then
      return if ← isDefEq argument value then .premise else .none
  if let some (.const tactic _) := type.getAutoParamTactic? then
    let .ok syntax_ := evalSyntaxConstant (← getEnv) (← getOptions) tactic | return .none
    let saved ← saveState
    let goals ← getGoals
    try
      let bare ← goal.replaceTargetDefEq type.appFn!.appArg!
      setGoals [bare]
      Term.withoutErrToSorry <| withoutRecover <| evalTactic syntax_
      unless (← getGoals).isEmpty do
        throwError "the default left goals"
      setGoals goals
      return if premise then .premise else .computed syntax_
    catch _ =>
      saved.restore
      return .none
  if premise && info.isInstImplicit then
    if let some instance_ ← synthInstance? type then
      return if ← isDefEq argument instance_ then .premise else .none
  return .none

/-- What applying a template did at a goal. -/
structure TemplateApplication where
  /-- The name its goals are tagged under. -/
  template : Name
  /-- The constant it applies, when it is one. -/
  declaration : Option Name
  /-- Each parameter the caller named, with its value. -/
  filled : Array (Name × Expr)
  /-- The binders the goal determined. -/
  determined : Array Name
  /-- The goals it opened, in the declaration's order, each tagged by its role. -/
  opened : Array MVarId
  /-- The open binders that are parameters rather than premises. -/
  parameters : Array Name
  /-- The premises their defaults closed: a value, a tactic, or an instance. -/
  defaulted : Array Name := #[]
  /-- The data binders their `autoParam` tactics computed, with the tactic. -/
  computed : Array (Name × Syntax) := #[]
  /-- The optional holes: each binder's role, the binder, and the goal for its
  value, which `resolveOptional` settles. -/
  optional : Array (Name × MVarId × MVarId) := #[]
  /-- The holes named by a template call or a tactic block, which `cut_with`
  runs at each hole's goal: the role, the goal, and the value. -/
  deferred : Array (Name × MVarId × Term) := #[]

/-- Apply the template `head` at `goal`: make one metavariable per binder, match
the conclusion, or a plan's result, against the goal by syntax
(`Continuous.matchTerms`), read the proof binders the goal states, fill the
`named` parameters, and close the binders a default closes. Every binder still open becomes a goal tagged
`<goal tag>.<template>.<binder>`, and a plan's premises follow, one goal per
premise of its dependent telescope. A `Nonempty` interpretation premise is
opened as the interpretation it asks for. On any failure the state is restored
and the error passes through. -/
def applyTemplate (goal : MVarId) (head : Expr) (name : Name)
    (named : Array (Ident × Term) := #[]) : TacticM TemplateApplication := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let parent ← goal.getTag
  let saved ← saveState
  try
    let type ← instantiateMVars (← inferType head)
    let names ← forallTelescopeReducing type fun binders _ =>
      binders.mapM (·.fvarId!.getUserName)
    let (arguments, infos, conclusion) ← forallMetaTelescopeReducing type
    let binders := (names.mapIdx fun index name => binderRole name index).zip arguments
    let conclusion ← whnfR conclusion
    -- A plan's conclusion is matched at its result, unless the goal is a plan.
    let plan := conclusion.isAppOfArity ``Refinement 1 &&
      !(← whnfR target).isAppOfArity ``Refinement 1
    let stated := if plan then conclusion.appArg! else conclusion
    let .done matched ← Continuous.attemptCandidate goal name
        (try Continuous.matchTerms name stated target
          catch _ => pure (.error (Continuous.Miss.mk name stated.getAppFn target.getAppFn none)))
      | throwError "cut_with: unifying `{name}` with the goal ran past its budget"
    -- A match that took a spelling restates the goal along it, unless every
    -- spelling holds by definition, and the template applies to the result.
    let (goal, read) ← match matched with
      | .error miss => throwError "cut_with: {miss.line}"
      | .ok none => pure (goal, target)
      | .ok (some restated) =>
        if restated.definitional then
          pure (goal, restated.term)
        else
          pure (← goal.replaceTargetEq (← instantiateMVars stated) restated.proof, restated.term)
    readDetermined arguments (← getMVars target) stated read
    let mut determined : Array Name := #[]
    for (role, argument) in binders do
      if (← argument.mvarId!.isAssigned) || (← argument.mvarId!.isDelayedAssigned) then
        determined := determined.push role
    let mut filled : Array (Name × Expr) := #[]
    -- A template call or a tactic block at a request hole, and any value at an
    -- optional hole, waits until the hole's goal is opened.
    let mut later : Array (Ident × Term) := #[]
    let mut seen : Array Name := #[]
    for (parameter, value) in named do
      let wanted := parameter.getId.eraseMacroScopes
      if seen.contains wanted then
        throwErrorAt parameter "cut_with: `{wanted}` is filled twice"
      seen := seen.push wanted
      if let some (_, argument) := binders.find? (·.1 == wanted) then
        let type ← instantiateMVars (← inferType argument)
        let waiting := tacticValue value || (← nestedCall? value).isSome
        if (optionalHole? type).isSome || ((← requestPremise type) && waiting) then
          later := later.push (parameter, value)
          continue
      fillNamed name binders infos parameter value
      if let some (_, argument) := binders.find? (·.1 == wanted) then
        filled := filled.push (wanted, ← instantiateMVars argument)
    -- An encoding is read from the goal or named, never searched for.
    for (role, argument) in binders do
      unless (← argument.mvarId!.isAssigned) || (← argument.mvarId!.isDelayedAssigned) do
        if (← whnfR (← inferType argument)).isAppOf `RePPL.Ag.Continuous.Encoding then
          throwError "template: `{name}` takes an encoding its conclusion does not state; \
            name it with `({role} := …)`"
    let mut defaulted : Array Name := #[]
    let mut computed : Array (Name × Syntax) := #[]
    for ((role, argument), info) in binders.zip infos do
      if optionalHole? (← instantiateMVars (← inferType argument)) |>.isSome then
        continue
      -- A value the caller named is never replaced by the binder's default.
      if later.any (·.1.getId.eraseMacroScopes == role) then
        continue
      match ← closeDefault argument info with
      | .none => pure ()
      | .premise => defaulted := defaulted.push role
      | .computed tactic => computed := computed.push (role, tactic)
    -- Matching a conclusion that names the program's shape unfolds the goal's
    -- program. The premises name it as the goal does, which is the name its
    -- registered facts are keyed by.
    let stated ← instantiateMVars stated
    let target' ← whnfR target
    if stated.isAppOfArity ``Answer 4 && target'.isAppOfArity ``Answer 4 then
      let (program, wanted) := (stated.getArg! 3, target'.getArg! 3)
      unless program == wanted || program.hasExprMVar do
        for argument in arguments do
          let premise := argument.mvarId!
          if (← premise.isAssigned) || (← premise.isDelayedAssigned) then
            continue
          let type ← instantiateMVars (← premise.getType)
          let abstracted ← kabstract type program
          if abstracted.hasLooseBVars then
            premise.setType (abstracted.instantiate1 wanted)
    let tag := parent ++ name
    let mut opened : Array MVarId := #[]
    let mut parameters : Array Name := #[]
    let mut optional : Array (Name × MVarId × MVarId) := #[]
    let mut deferred : Array (Name × MVarId × Term) := #[]
    for ((role, argument), info) in binders.zip infos do
      let opening := argument.mvarId!
      let named? := later.find? (·.1.getId.eraseMacroScopes == role)
      -- A value named for a hole the goal determined must agree with it.
      if (← opening.isAssigned) || (← opening.isDelayedAssigned) then
        if let some (parameter, value) := named? then
          fillNamed name binders infos parameter value
        continue
      let value? := named?.map (·.2)
      -- An optional hole's binder waits for `resolveOptional`; its value is the
      -- goal.
      if let some inner := optionalHole? (← instantiateMVars (← opening.getType)) then
        opening.setKind .syntheticOpaque
        let hole ← mkFreshExprSyntheticOpaqueMVar inner (tag ++ role)
        optional := optional.push (role, opening, hole.mvarId!)
        opened := opened.push hole.mvarId!
        if let some value := value? then
          let nested := (← requestPremise inner) && (← nestedCall? value).isSome
          if tacticValue value || nested then
            deferred := deferred.push (role, hole.mvarId!, value)
          else
            let elaborated ← Term.withoutErrToSorry do
              let elaborated ← Term.elabTermEnsuringType value inner
              Term.synthesizeSyntheticMVarsNoPostponing
              pure elaborated
            hole.mvarId!.assign elaborated
            filled := filled.push (role, ← instantiateMVars elaborated)
        continue
      unless ← isPremise (← instantiateMVars (← opening.getType)) info do
        parameters := parameters.push role
      opening.setKind .syntheticOpaque
      opening.setTag (tag ++ role)
      opened := opened.push opening
      if let some value := value? then
        deferred := deferred.push (role, opening, value)
    let applied ← instantiateMVars (mkAppN head arguments)
    if plan then
      let (premise, premises) ← planPremise applied tag
      goal.assign (← mkAppM ``Refinement.reconstruct #[applied, premise])
      opened := opened ++ premises
    else
      goal.assign applied
    opened ← opened.mapM fun opening => (exposeNonempty opening : MetaM _)
    let declaration := head.getAppFn.constName?
    return { template := name, declaration, filled, determined, opened, parameters, defaulted
             computed, optional, deferred }
  catch error =>
    saved.restore
    throw error

/-- Settle an application's optional holes: a hole whose goal was filled, or
that the caller `named`, passes `some` of its value, and every other passes
`none`. A named hole its value left open stays a goal, so an explicit value is
honored or refused, never dropped. Returns each hole's role with whether it
was filled, and the goals of the holes left empty, which no longer stand for
anything. -/
def resolveOptional (application : TemplateApplication) (named : Array Name := #[]) :
    MetaM (Array (Name × Bool) × Array MVarId) := do
  let mut settled : Array (Name × Bool) := #[]
  let mut empty : Array MVarId := #[]
  for (role, binder, hole) in application.optional do
    let inner ← instantiateMVars (← hole.getType)
    if (← hole.isAssigned) || named.contains role then
      binder.assign (← mkAppOptM ``Option.some #[some inner, some (Expr.mvar hole)])
      settled := settled.push (role, true)
    else
      binder.assign (← mkAppOptM ``Option.none #[some inner])
      settled := settled.push (role, false)
      empty := empty.push hole
  return (settled, empty)

/-- Apply a template at a goal and undo it, returning the parameters it would
leave open, or nothing when it does not apply. -/
def probeTemplate (goal : MVarId) (declaration : Name) : TacticM (Option (Array Name)) := do
  let saved ← saveState
  try
    let head ← mkConstWithFreshMVarLevels declaration
    let application ← applyTemplate goal head (← templateName head)
    saved.restore
    return some application.parameters
  catch _ =>
    saved.restore
    return none

end RePPL.Ag
