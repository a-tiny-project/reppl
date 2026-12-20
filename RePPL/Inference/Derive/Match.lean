module

public import Lean.Meta.Tactic.Replace
public import RePPL.Inference.Derive.Assign
public import RePPL.Ch.Syntax.Type.Grade
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Registry.Spelling
public import RePPL.Inference.Core.Tactic.Abstraction
meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Apply
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Apply
import all Lean.Meta.Transform
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Transform
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Rule matching for `derive`: a rule applies when its statement matches the
goal by syntax.

A rule's statement and a goal match when they unify with only reducible
definitions unfolded. When they do not, the matcher finds the first place they
disagree: it walks both terms from the root, unfolding reducible definitions at
each node, and descends into the first explicit argument whose two sides do not
unify on their own, until the two heads differ. There, and only there, it may take one
registered spelling (`RePPL.Ch.Registry.Spelling`) keyed at the goal's head and one keyed
at the statement's head, and it unifies again at reducible transparency after
each. A match that needs more fails, and the miss names the rule and the two
heads, so a refusal says which head did not match and which spelling would let
it.

Taking a spelling restates the goal along the spelling's equation, so the rule
then applies to a goal its statement matches.

A statement's proofs are side conditions. Each is opened to a hole like a
grade, and once the rest matches, its proposition is checked against the
goal's at default transparency. A proof never decides whether a rule applies. -/

namespace RePPL.Inference.Derive.Match

open Lean Meta

/-- The longest path from the root the matcher walks to find where a statement
and a goal disagree. A path that reaches it ends there, and the match misses at
that node. -/
def matchDepthLimit : Nat := 256

/-- A rule whose statement did not match a goal: the statement's head and the
goal's head at the first place the two disagree, and the spelling the matcher
took there, if one applied without closing the gap. When the two heads are the
same, every argument at that node matches on its own and the arguments do not
match together. -/
structure Miss where
  rule : Name
  stated : Expr
  found : Expr
  spelling : Option Name := none

/-- A head as the refusal prints it: a constant by its name, anything else as
the term. -/
def headLine (head : Expr) : MessageData :=
  match head with
  | .const name _ => MessageData.ofConstName name
  | head => m!"{head}"

/-- A miss as one refusal line. -/
def Miss.line (miss : Miss) : MessageData :=
  let rule := MessageData.ofConstName miss.rule
  let after := match miss.spelling with
    | some spelling => m!", after the spelling `{MessageData.ofConstName spelling}`"
    | none => m!""
  if miss.stated == miss.found then
    m!"`{rule}` does not apply: its arguments at `{headLine miss.stated}` do not match \
      the goal's together{after}"
  else
    m!"`{rule}` does not apply: it is stated at `{headLine miss.stated}`, and the goal has \
      `{headLine miss.found}`{after}"

/-- Where a statement and a goal first disagree. Each side keeps the node it
reached, unfolded at reducible transparency, and the function that rebuilds its
whole term around a replacement for that node. `replaceable` holds when no
binder or result type on the path depends on the argument the path enters, so
rebuilding around any term of the node's type is well typed. -/
structure Mismatch where
  stated : Expr
  found : Expr
  restate : Expr → Expr
  refind : Expr → Expr
  replaceable : Bool

/-- Expand `Phrase.call` to `Phrase.subst ... Assignment.substitution` syntactically
outside proof terms, without unfolding any other definition. -/
partial def expandCalls (term : Expr) : MetaM Expr :=
  Meta.transform term (pre := fun sub => do
    if sub.hasLooseBVars then return .continue
    if (sub.find? (·.isConstOf ``Ch.Syntax.Core.Phrase.call)).isNone then return .done sub
    if ← isProof sub then return .done sub
    match sub.getAppFnArgs with
    | (``Ch.Syntax.Core.Phrase.call, #[source, target, judgment, callee, arguments]) =>
        let callee' ← expandCalls callee
        let arguments' ← expandCalls arguments
        return .done (mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.subst) source judgment
          callee' target
          (mkApp3 (mkConst ``Ch.Syntax.Binding.Assignment.substitution) source target arguments'))
    | _ => return .continue)

/-- Unify two terms at reducible transparency, expanding `Phrase.call` only if
direct unification fails. -/
def isDefEqReducibleCalls (left right : Expr) : MetaM Bool := do
  let saved ← saveState
  if ← withReducible (isDefEq left right) then return true
  saved.restore
  let left ← instantiateMVars left
  let right ← instantiateMVars right
  let hasCall (e : Expr) : Bool := (e.find? (·.isConstOf ``Ch.Syntax.Core.Phrase.call)).isSome
  if hasCall left || hasCall right then
    if ← withReducible (isDefEq (← expandCalls left) (← expandCalls right)) then return true
    saved.restore
  return false

/-- Whether two terms unify at reducible transparency, leaving no assignment. -/
def unifiesAlone (left right : Expr) : MetaM Bool :=
  withoutModifyingState (isDefEqReducibleCalls left right)

/-- A grade's value when it is closed: a `Grade` constructor, or `Grade.join`
of closed grades, evaluated by the join itself. Anything else has none. -/
def gradeValue? : Nat → Expr → Option Ch.Syntax.Type.Grade
  | 0, _ => none
  | fuel + 1, grade =>
      match grade.consumeMData.getAppFnArgs with
      | (``Ch.Syntax.Type.Grade.prob, #[]) => some .prob
      | (``Ch.Syntax.Type.Grade.sfin, #[]) => some .sfin
      | (``Ch.Syntax.Type.Grade.join, #[left, right]) =>
          do return (← gradeValue? fuel left).join (← gradeValue? fuel right)
      | _ => none

/-- Whether a statement's grade agrees with the goal's: by value when both are
closed (`gradeValue?`), and otherwise by definitional equality at default
transparency. The latter reads `Grade.join`'s own definition when a continuation
grade is abstract, so a probability prefix preserves that grade. -/
def gradesAgree (stated found : Expr) : MetaM Bool := do
  let stated ← instantiateMVars stated
  let found ← instantiateMVars found
  match gradeValue? matchDepthLimit stated, gradeValue? matchDepthLimit found with
  | some statedValue, some foundValue => return statedValue == foundValue
  | _, _ => withTransparency .default (isDefEq stated found)

/-- What a match compares after the rest of the statement: a grade, which
`gradesAgree` decides once the program has assigned its parts, or a proof, a
side condition whose proposition is checked at default transparency and never
decides whether the rule applies. Each holds the statement's part and the hole
that stood for it. -/
inductive Deferred where
  | grade (join hole : Expr)
  | proof (stated hole : Expr)

/-- Whether a deferred part agrees with what its hole took. -/
def Deferred.agrees : Deferred → MetaM Bool
  | .grade join hole => gradesAgree join hole
  | .proof stated hole =>
      withTransparency .default do
        let taken ← instantiateMVars hole
        unless ← isDefEq (← inferType stated) (← inferType taken) do return false
        isDefEq stated taken

def openDeferred (stated : Expr) : MetaM (Expr × Array Deferred) :=
  (go matchDepthLimit stated).run #[]
where
  /-- Open the deferred parts of `term`, at most `fuel` applications deep. -/
  go : Nat → Expr → StateRefT (Array Deferred) MetaM Expr
    | 0, term => return term
    | fuel + 1, term => do
      let term := term.consumeMData
      if (← whnfR (← inferType term)).isConstOf ``Ch.Syntax.Type.Grade then
        let hole ← mkFreshExprMVar (mkConst ``Ch.Syntax.Type.Grade)
        modify (·.push (.grade term hole))
        return hole
      if ← isProof term then
        let hole ← mkFreshExprMVar none
        modify (·.push (.proof term hole))
        return hole
      unless term.isApp do
        return term
      return mkAppN term.getAppFn (← term.getAppArgs.mapM (go fuel))

/-- Unify a statement with a term at reducible transparency, comparing the
statement's grades and proofs last: they are opened to holes (`openDeferred`),
the rest unifies, and then each must agree with what its hole took
(`Deferred.agrees`). Leaves no assignment when it fails. -/
def unifyDeferred (stated found : Expr) : MetaM Bool := do
  let saved ← saveState
  if ← isDefEqReducibleCalls stated found then return true
  saved.restore
  let (opened, deferred) ← openDeferred (← instantiateMVars stated)
  if deferred.isEmpty then return false
  if ← isDefEqReducibleCalls opened found then if ← deferred.allM (·.agrees) then return true
  saved.restore
  return false

/-- Whether two terms unify on their own once the statement's grades and proofs
are opened, leaving no assignment: they may disagree only in the parts
`unifyDeferred` compares after the rest. -/
def unifiesOpenAlone (stated found : Expr) : MetaM Bool := withoutModifyingState do
  let (opened, deferred) ← openDeferred (← instantiateMVars stated)
  if deferred.isEmpty then return false
  isDefEqReducibleCalls opened found

/-- Two heads the matcher treats as the same node: one constant, or one local. -/
def sameHead (left right : Expr) : Bool :=
  match left, right with
  | .const leftName _, .const rightName _ => leftName == rightName
  | .fvar leftId, .fvar rightId => leftId == rightId
  | _, _ => false

/-- The first place `stated` and `found` disagree. Returns `none` when the walk
reaches a metavariable of the statement, whose assignment unification decides,
or runs past `matchDepthLimit`. A proof argument is a side condition and is
never where the two disagree. An argument that disagrees only in the
statement's grades or proofs is entered only when no other argument disagrees,
since matching the others may decide them. -/
def firstMismatch (stated found : Expr) : MetaM (Option Mismatch) := do
  let mut stated ← instantiateMVars stated
  let mut found := found
  let mut restate : Expr → Expr := id
  let mut refind : Expr → Expr := id
  let mut replaceable := true
  for _ in [0:matchDepthLimit] do
    -- Lean's implicit lambda writes a constant `c` given where `∀ {x}, …` is
    -- expected as `fun {x} => c x`. Up to eta that is `c`, as unification
    -- already reads it, so its head is compared and its spellings looked up.
    stated := (← whnfR stated).eta
    found := (← whnfR found).eta
    if stated.getAppFn.isMVar then return none
    -- A reducible definition may unfold to a structure's projection. The two
    -- disagree there only if its arguments do; otherwise its structure is
    -- entered, and since a projection's type follows its structure's, the path
    -- is not replaceable.
    if let (.proj statedName statedIndex statedStructure,
        .proj foundName foundIndex foundStructure) := (stated.getAppFn, found.getAppFn) then
      let statedArguments := stated.getAppArgs
      let foundArguments := found.getAppArgs
      unless statedName == foundName && statedIndex == foundIndex &&
          statedArguments.size == foundArguments.size do
        return some { stated, found, restate, refind, replaceable }
      for (statedArgument, foundArgument) in statedArguments.zip foundArguments do
        unless ← unifiesAlone statedArgument foundArgument do
          return some { stated, found, restate, refind, replaceable }
      replaceable := false
      let outerRestate := restate
      let outerRefind := refind
      restate := fun node =>
        outerRestate (mkAppN (.proj statedName statedIndex node) statedArguments)
      refind := fun node => outerRefind (mkAppN (.proj foundName foundIndex node) foundArguments)
      stated := statedStructure
      found := foundStructure
      continue
    if stated.isAppOfArity ``Ch.Syntax.Core.Phrase.subst 5 &&
        found.isAppOfArity ``Ch.Syntax.Core.Phrase.call 5 then
      let fArgs := found.getAppArgs
      found := mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.subst) fArgs[0]! fArgs[2]! fArgs[3]!
        fArgs[1]! (mkApp3 (mkConst ``Ch.Syntax.Binding.Assignment.substitution) fArgs[0]! fArgs[1]! fArgs[4]!)
    else if stated.isAppOfArity ``Ch.Syntax.Core.Phrase.call 5 &&
        found.isAppOfArity ``Ch.Syntax.Core.Phrase.subst 5 then
      let sArgs := stated.getAppArgs
      stated := mkApp5 (mkConst ``Ch.Syntax.Core.Phrase.subst) sArgs[0]! sArgs[2]! sArgs[3]!
        sArgs[1]! (mkApp3 (mkConst ``Ch.Syntax.Binding.Assignment.substitution) sArgs[0]! sArgs[1]! sArgs[4]!)
    let statedHead := stated.getAppFn
    let foundHead := found.getAppFn
    let statedArguments := stated.getAppArgs
    let foundArguments := found.getAppArgs
    unless sameHead statedHead foundHead && statedArguments.size == foundArguments.size do
      return some { stated, found, restate, refind, replaceable }
    -- Unification settles implicit arguments after the explicit ones, so an
    -- explicit argument is where the two disagree whenever one does.
    let parameters := (← getFunInfoNArgs statedHead statedArguments.size).paramInfo
    let mut disagreeing : Option Nat := none
    let mut deferredOnly : Option Nat := none
    for index in [0:statedArguments.size] do
      if parameters[index]?.any (!·.isExplicit) then continue
      let (statedArgument, foundArgument) := (statedArguments[index]!, foundArguments[index]!)
      if ← unifiesAlone statedArgument foundArgument then continue
      if ← isProof statedArgument then continue
      if deferredOnly.isNone && (← unifiesOpenAlone statedArgument foundArgument) then
        deferredOnly := some index
        continue
      disagreeing := some index
      break
    -- When every explicit argument agrees alone, an implicit one is where the
    -- two disagree: a statement whose explicit term is typed at another
    -- spelling of the implicit one, as a plan's interpretation of a named
    -- program is.
    if disagreeing.isNone && deferredOnly.isNone then
      for index in [0:statedArguments.size] do
        unless parameters[index]?.any (!·.isExplicit) do continue
        let (statedArgument, foundArgument) := (statedArguments[index]!, foundArguments[index]!)
        if ← unifiesAlone statedArgument foundArgument then continue
        if ← isProof statedArgument then continue
        disagreeing := some index
        break
    let some index := disagreeing <|> deferredOnly
      | return some { stated, found, restate, refind, replaceable }
    replaceable := replaceable && !(parameters[index]?.any (·.hasFwdDeps))
    let outerRestate := restate
    let outerRefind := refind
    restate := fun node => outerRestate (mkAppN statedHead (statedArguments.set! index node))
    refind := fun node => outerRefind (mkAppN foundHead (foundArguments.set! index node))
    stated := statedArguments[index]!
    found := foundArguments[index]!
  return none

/-- Restate a whole term along an equation at one of its nodes. Given
`node = right` and the function rebuilding the term around its node, returns
the rebuilt term and a proof that the term equals it. The rebuilt term around
`node` is the original term up to reducible unfolding. The caller has checked
that the rebuilding is well typed (`Mismatch.replaceable`). -/
def restateAt (term node : Expr) (rebuild : Expr → Expr) (right equation : Expr) :
    MetaM (Expr × Expr) := do
  let nodeType ← inferType node
  let motive ← withLocalDeclD `node nodeType fun replacement =>
    mkLambdaFVars #[replacement] (rebuild replacement)
  let rebuilt := (mkApp motive right).headBeta
  let proof ← mkExpectedTypeHint (← mkCongrArg motive equation) (← mkEq term rebuilt)
  return (rebuilt, proof)

/-- A term restated along the spellings a match took: the restated term, which
unifies with the statement, and a proof that the original term equals the
statement. `definitional` holds when every spelling taken holds by definition
(`Ch.spellingDefinitional`), so the original term is the statement up to
unfolding. -/
structure Restated where
  term : Expr
  proof : Expr
  definitional : Bool

/-- Match a rule's statement against a term by syntax. On success the
statement's metavariables are assigned, and the result is `none` when the two
unified directly, or the term restated when a spelling was taken. -/
def matchTerms (rule : Name) (stated found : Expr) : MetaM (Except Miss (Option Restated)) := do
  if ← unifyDeferred stated found then return .ok none
  let some mismatch ← firstMismatch stated found
    | return .error
        { rule, stated := (← whnfR stated).eta.getAppFn, found := (← whnfR found).eta.getAppFn }
  -- A path through an argument that later types depend on cannot be rebuilt
  -- around another spelling's node with a proof, so only a spelling that holds
  -- by definition crosses it. It restates every occurrence of the node, which
  -- the dependent types repeat, and the rebuilt term is the original up to
  -- unfolding.
  let spellingsAt (node : Expr) : MetaM (Array Name) := do
    let .const head _ := node.getAppFn | return #[]
    let spellings := Ch.Registry.Spelling.spellingsAt (← getEnv) head
    if mismatch.replaceable then return spellings
    spellings.filterM Ch.Registry.Spelling.spellingDefinitional
  let restate (term node : Expr) (rebuild : Expr → Expr) (right equation : Expr) :
      MetaM (Expr × Expr) := do
    if mismatch.replaceable then return ← restateAt term node rebuild right equation
    let rebuilt := (← withReducible (Core.Tactic.Abstraction.abstract term node)).instantiate1 right
    return (rebuilt, ← mkExpectedTypeHint (← mkEqRefl term) (← mkEq term rebuilt))
  let foundSide ← spellingsAt mismatch.found
  let statedSide ← spellingsAt mismatch.stated
  -- The goal's spelling alone, then the statement's alone, then one of each.
  let mut attempts : Array (Option Name × Option Name) := #[]
  for spelling in foundSide do attempts := attempts.push (some spelling, none)
  for spelling in statedSide do attempts := attempts.push (none, some spelling)
  for goalSpelling in foundSide do
    for ruleSpelling in statedSide do
      attempts := attempts.push (some goalSpelling, some ruleSpelling)
  -- The miss names the first spelling that applied, and where the terms it
  -- restated still disagree.
  let mut miss := Miss.mk rule mismatch.stated.getAppFn mismatch.found.getAppFn none
  for (goalSpelling, ruleSpelling) in attempts do
    let attempt ← saveState
    let mut found' := found
    let mut foundProof ← mkEqRefl found
    if let some spelling := goalSpelling then
      let some (right, equation) ← Ch.Registry.Spelling.spellingEquation? spelling mismatch.found
        | attempt.restore; continue
      let (rebuilt, proof) ← restate found mismatch.found mismatch.refind right equation
      found' := rebuilt
      foundProof := proof
    let mut stated' := stated
    let mut statedProof ← mkEqRefl stated
    if let some spelling := ruleSpelling then
      let some (right, equation) ← Ch.Registry.Spelling.spellingEquation? spelling
          (← instantiateMVars mismatch.stated)
        | attempt.restore; continue
      let (rebuilt, proof) ← restate (← instantiateMVars stated) mismatch.stated
        mismatch.restate right equation
      stated' := rebuilt
      statedProof := proof
    if ← unifyDeferred stated' found' then
      let proof ← mkEqTrans foundProof (← mkEqSymm statedProof)
      let definitional ← [goalSpelling, ruleSpelling].allM fun
        | some spelling => Ch.Registry.Spelling.spellingDefinitional spelling
        | none => pure true
      return .ok (some { term := found', proof, definitional })
    if miss.spelling.isNone then
      let still ← firstMismatch stated' found'
      attempt.restore
      let (stated, found) := match still with
        | some still => (still.stated.getAppFn, still.found.getAppFn)
        | none => (stated'.getAppFn, found'.getAppFn)
      miss := Miss.mk rule stated found (goalSpelling.orElse fun _ => ruleSpelling)
    else
      attempt.restore
  return .error miss

/-- Match a rule's statement against a goal by syntax. On success the
statement's metavariables are assigned and the result is a goal the rule's
term may be assigned to: the goal itself when the two unified directly or the
spellings taken hold by definition, and otherwise the goal restated along them.
A goal whose type carries data, such as a density certificate, is then filled
by the rule's own term, with no cast for later steps to read through. -/
def matchRule (goal : MVarId) (rule : Name) (stated : Expr) : MetaM (Except Miss MVarId) := do
  let target ← goal.getType
  match ← matchTerms rule stated target with
  | .error miss => return .error miss
  | .ok none => return .ok goal
  | .ok (some restated) =>
      if restated.definitional then return .ok goal
      return .ok (← goal.replaceTargetEq (← instantiateMVars stated) restated.proof)

/-- Give a statement's open proofs the proofs a matched term holds at the same
places. Two proofs of one proposition unify by irrelevance, which assigns
nothing, so a proof the rule takes as an argument and the goal already holds
would otherwise stay a premise to prove again. The walk follows applications
of one head and stops wherever the two terms differ in shape. A proof of a
statement with implicit binders is elaborated as a function applying the open
proof, so a function is reduced before it is read. -/
partial def takeProofs (stated found : Expr) (fuel : Nat := matchDepthLimit) : MetaM Unit := do
  if fuel == 0 then return
  let stated := (← instantiateMVars stated).consumeMData
  unless stated.hasExprMVar do return
  let stated ← if stated.isLambda then pure (← Core.betaReduce stated).eta else pure stated
  let found := (← instantiateMVars found).consumeMData
  let found ← if found.isLambda then pure (← Core.betaReduce found).eta else pure found
  if let .mvar hole := stated then
    if found.hasExprMVar then return
    unless ← isProp (← hole.getType) do return
    unless (← hole.getDecl).depth == (← getMCtx).depth do return
    if ← withNewMCtxDepth (withDefault (isDefEq (← hole.getType) (← inferType found))) then
      unless ← hole.isAssigned do discard <| hole.tryAssign found
    return
  unless stated.isApp && found.isApp && stated.getAppNumArgs == found.getAppNumArgs &&
      sameHead stated.getAppFn found.getAppFn do
    return
  for statedArgument in stated.getAppArgs, foundArgument in found.getAppArgs do
    takeProofs statedArgument foundArgument (fuel - 1)

/-- Apply a term to a goal when its conclusion matches by syntax: `MVarId.apply`
with the conclusion decided by `matchRule`, a miss naming `rule`. The term takes
as many arguments as its conclusion has binders beyond the goal's, both counted
through reducible definitions. Instance arguments are synthesized, and every
argument left open becomes a goal, in the term's order and tagged as `apply`
tags it: by its binder under the goal's tag, or by the goal's tag when it is the
only one. A hole the term already held follows them, as `apply` leaves it. -/
def applyMatchedTerm (goal : MVarId) (rule : Name) (ruleTerm : Expr) :
    MetaM (Except Miss (List MVarId)) := goal.withContext do
  let type ← inferType ruleTerm
  let arity := fun (type : Expr) =>
    withReducible (forallTelescopeReducing type fun binders _ => pure binders.size)
  let count := (← arity type) - (← arity (← goal.getType))
  let (arguments, infos, stated) ← withReducible (forallMetaTelescopeReducing type count)
  match ← matchRule goal rule stated with
  | .error miss => return .error miss
  | .ok goal =>
      takeProofs stated (← goal.getType)
      synthAppInstances `apply goal arguments infos true false
      let term ← instantiateMVars (mkAppN ruleTerm arguments)
      goal.assignChecked term
      -- The match compares proofs by irrelevance, so a proof hole in the goal,
      -- such as a template's `FirstOrder` binder, can match and stay open. When
      -- one is left, the term's type is unified with the goal's, as `exact`
      -- checks it, so the hole takes the value only that type settles. The
      -- match has decided; this decides nothing.
      let target ← instantiateMVars (← goal.getType)
      let proofHoles ← (target.collectMVars {}).result.anyM
        fun hole => do return !(← hole.isAssigned) && (← isProp (← hole.getType))
      if proofHoles then
        discard <| withAssignableSyntheticOpaque <| isDefEq target (← inferType term)
      let remaining ← arguments.filterM fun argument => return !(← argument.mvarId!.isAssigned)
      appendParentTag goal remaining infos
      let goals := remaining.map (·.mvarId!)
      let others ← getMVarsNoDelayed (← instantiateMVars ruleTerm)
      let goals := (goals ++ others.filter (!goals.contains ·)).toList
      goals.forM (·.headBetaType)
      return .ok goals

/-- Apply a rule to a goal when its conclusion matches by syntax, as
`applyMatchedTerm` applies the rule's constant. -/
def applyMatched (goal : MVarId) (rule : Name) : MetaM (Except Miss (List MVarId)) := do
  applyMatchedTerm goal rule (← mkConstWithFreshMVarLevels rule)

/-- Whether a rule's conclusion matches a goal by syntax, leaving the goal
and every metavariable as they were. A step that builds the rule's term itself
asks this before it does. -/
def ruleMatches (goal : MVarId) (rule : Name) : MetaM (Except Miss Unit) := withoutModifyingState do
  match ← applyMatched goal rule with
  | .error miss => return .error miss
  | .ok _ => return .ok ()

end RePPL.Inference.Derive.Match

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
