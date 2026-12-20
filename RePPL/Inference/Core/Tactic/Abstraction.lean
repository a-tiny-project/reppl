module

public import Lean.Meta.Tactic.Rewrite
public import Lean.Meta.Tactic.Intro
public import Std.Do.Triple.SpecLemmas
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.InferType
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.InferType
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Meta.Tactic.Apply
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Apply
import all Lean.Meta.Tactic.Rewrite
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Rewrite
import all Lean.MetavarContext
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.MetavarContext
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! `derive`'s abstraction walks, checked against the heartbeat limit.

Core's `kabstract` walks every path through a term. It keeps no memo, so a
shared term costs its tree, not its DAG, and it never checks the heartbeat
limit, so nothing stops the walk until it ends. A reflected term can share one
subterm along many paths: the coin's string data gives a tree of 10⁹ nodes over
a DAG of about 1,100 at eight flips.

Every walk `derive` makes itself goes through `abstract` here. User syntax a
registered cut runs, such as `rw`, still reaches core's.
`abstract` checks the limit that encloses it every `checkEvery` nodes, so
inside a candidate's attempt the attempt's budget binds and outside one the
declaration's does. Under `.all` it also keeps each node's result, so a shared
term costs its DAG. `rewrite` and `generalize` are core's, with `abstract` in
place of `kabstract`, and keep core's proof terms.

Each definition copies the core one it names, from Lean v4.35.0.
Tests/Inference/Core/Tactic/Abstraction.lean checks that they agree. -/

set_option autoImplicit false

namespace RePPL.Inference.Core.Tactic.Abstraction

open Lean Meta

/-- The composite nodes a walk enters between two heartbeat checks. A walk
charges about 26 raw heartbeats per composite node with its memo and 39
without, so one stopped at its limit runs past it by under one heartbeat, 86
and 174 raw at 16 where one heartbeat is 1,000. A check costs about 64 ns,
4 ns per node against about 2 µs per node. -/
def checkEvery : Nat := 16

/-- A walk's state.
- `occurrence` is the index the next match takes, from 1 as in core.
- `entered` counts the composite nodes entered so far.
- `epoch` counts the matches that changed the assignments.
- `memo` holds, under `.all`, each composite node's result at an offset with
  the epoch it was computed in. -/
structure Walk where
  occurrence : Nat := 1
  entered : Nat := 0
  epoch : Nat := 0
  memo : Std.HashMap (ExprStructEq × Nat) (Nat × Expr) := {}

/-- Whether `visit` descends from `e`. A leaf costs constant work, so it is
neither counted toward the check nor kept in the memo. -/
def composite : Expr → Bool
  | .app .. | .mdata .. | .proj .. | .letE .. | .lam .. | .forallE .. => true
  | _ => false

/-- The number of entries in `map`. -/
def size {α β : Type} [BEq α] [Hashable α] (map : PersistentHashMap α β) : Nat :=
  map.foldl (fun count _ _ => count + 1) 0

/-- Whether `after` holds as many expression, level and delayed assignments as
`before`. A map that is one object in both holds the same entries, so the check
costs constant work unless a map changed, and then a count of that map. -/
def sameAssignments (before after : MetavarContext) : Bool :=
  same before.eAssignment after.eAssignment &&
    same before.lAssignment after.lAssignment &&
    same before.dAssignment after.dAssignment
where
  same {α β : Type} [BEq α] [Hashable α] (a b : PersistentHashMap α β) : Bool :=
    withPtrEq a b (fun _ => size a == size b) fun h => by subst h; simp

/-- Abstract the occurrences of `p` in `e` that `occs` selects, as `kabstract`
does, checking the heartbeat limit every `checkEvery` composite nodes. Past
the limit it throws the heartbeat exception, which names `abstraction`, and an
interrupt passes through the same check.

Copies `Lean.Meta.kabstract` (Lean/Meta/KAbstract.lean, Lean v4.35.0): the same
candidate test, `isDefEq` at the caller's transparency, and rollback of an
unselected match. On every input where `kabstract` returns, `abstract` returns
an equal term and leaves the same metavariable context, but for one kind of
candidate: an occurrence of `p` has `p`'s type.

Where neither `p` nor a candidate holds a metavariable, the candidate's type is
compared with `p`'s first, at default transparency or the caller's if that is
higher, and a candidate of another type is no occurrence. Terms that are equal
by definition have types that are, so the comparison refuses only what
`isDefEq` would refuse, or a match whose motive would not be type correct. It
is the cheaper refusal where the two differ in an index: `isDefEq` compares the
explicit arguments first, and unfolds them to tell them apart before it reaches
the index that differs. With a metavariable on either side the test is
`isDefEq` alone, so the order of assignments is core's.

Under `.all` a composite node's result is kept by its structure and offset, so
a shared term costs its DAG, not its tree. The kept result is the one a repeat
visit would compute, for three reasons.
- A node's result depends only on its structure, its offset, the pattern, the
  local context and configuration, and the metavariable context. `isDefEq`,
  `toHeadIndex` and `hasLooseBVars` read structure, never addresses. So a node
  equal under `Expr.equal`, at another address, shares the entry. Under `.all`
  every match is selected, so no occurrence count enters the result.
- The metavariable context changes only through `isDefEq`. It runs under
  `checkpointDefEq`, which restores the saved state when it fails. When it
  succeeds it only adds assignments, and `instantiateMVars` only rewrites an
  assigned value to its instantiation. `.all` never rolls back. So along one
  walk no map of assignments shrinks, and a match whose maps hold as many
  entries after it as before assigned nothing, up to instantiation, which no
  `isDefEq` can tell apart.
- A result is kept with the epoch its visit began in, and only if the epoch is
  the same when the visit ends. It is used only while the epoch is still the
  same. The visit it replaces would start from the same assignments, make the
  same calls with the same answers, and change nothing.

Within an epoch each node and offset is entered once. A new epoch begins only
at a match that assigns, so a closed pattern keeps one epoch however often it
matches. `.pos` and `.neg` keep no memo: whether a match is selected depends on
how many matches came before it in tree order. -/
def abstract (e p : Expr) (occs : Occurrences := .all) : MetaM Expr := do
  let e ← instantiateMVars e
  if p.isFVar && occs == Occurrences.all then return e.abstract #[p]
  let pHeadIdx := p.toHeadIndex
  let pNumArgs := p.headNumArgs
  let shares := occs == Occurrences.all
  let pType? ← if p.hasMVar then pure none else some <$> inferType p
  let typed (e : Expr) : MetaM Bool := do
    let some pType := pType? | return true
    if e.hasMVar then return true
    withAtLeastTransparency .default (isDefEq (← inferType e) pType)
  let rec visit (e : Expr) (offset : Nat) : StateRefT Walk MetaM Expr := do
    let kept := shares && composite e
    let key : ExprStructEq × Nat := (e, offset)
    let start := (← get).epoch
    if kept then
      if let some (epoch, result) := (← get).memo[key]? then
        if epoch == start then
          return result
    if composite e then
      let entered := (← get).entered + 1
      modify fun walk => { walk with entered }
      if entered % checkEvery == 0 then
        checkSystem "abstraction"
    let visitChildren : Unit → StateRefT Walk MetaM Expr := fun _ => do
      match e with
      | .app f a => return e.updateApp! (← visit f offset) (← visit a offset)
      | .mdata _ b => return e.updateMData! (← visit b offset)
      | .proj _ _ b => return e.updateProj! (← visit b offset)
      | .letE _ t v b _ => return e.updateLetE! (← visit t offset) (← visit v offset) (← visit b (offset+1))
      | .lam _ d b _ => return e.updateLambdaE! (← visit d offset) (← visit b (offset+1))
      | .forallE _ d b _ => return e.updateForallE! (← visit d offset) (← visit b (offset+1))
      | e => return e
    -- `pure`, not `return`, in the branches: a `return` would leave `visit`
    -- before the result is kept.
    let result ← do
      if e.hasLooseBVars then
        visitChildren ()
      else if e.toHeadIndex != pHeadIdx || e.headNumArgs != pNumArgs then
        visitChildren ()
      else
        -- Saved so that a match `occs` does not select can be rolled back.
        let mctx ← getMCtx
        if (← (typed e <&&> isDefEq e p : MetaM Bool)) then
          let i := (← get).occurrence
          modify fun walk => { walk with occurrence := i + 1 }
          if occs.contains i then
            if shares && !sameAssignments mctx (← getMCtx) then
              modify fun walk => { walk with epoch := walk.epoch + 1 }
            pure (mkBVar offset)
          else
            setMCtx mctx
            visitChildren ()
        else
          visitChildren ()
    if kept && (← get).epoch == start then
      modify fun walk => { walk with memo := walk.memo.insert key (start, result) }
    return result
  visit e 0 |>.run' {}

/-- Rewrite `e` with the equation or `Iff` `heq`, left to right, as
`goal.rewrite e heq` does, with the occurrences found by `abstract`.

Copies `Lean.MVarId.rewrite` (Lean/Meta/Tactic/Rewrite.lean, Lean v4.35.0) with
`symm := false`. The proof is core's, `congrArg` at the motive
`fun _a => eAbst`. The errors are shorter: a pattern not found is reported
without `addPPExplicitToExposeDiff`, which walks `e` again for a message both
of `derive`'s callers discard. -/
def rewrite (goal : MVarId) (e heq : Expr) (config : Rewrite.Config := {}) : MetaM RewriteResult :=
  goal.withContext do
    goal.checkNotAssigned `rewrite
    let heqIn := heq
    let heqType ← instantiateMVars (← inferType heq)
    let (newMVars, binderInfos, heqType) ← forallMetaTelescopeReducing heqType
    let heq := mkAppN heq newMVars
    let cont (heq heqType : Expr) : MetaM RewriteResult := do
      let some (α, lhs, rhs) ← matchEq? heqType
        | throwTacticEx `rewrite goal m!"equality or iff proof expected{indentExpr heqType}"
      if lhs.getAppFn.isMVar then
        throwTacticEx `rewrite goal m!"the pattern is a metavariable{indentExpr lhs}"
      let e ← instantiateMVars e
      let eAbst ← withConfig (fun oldConfig => { config, oldConfig with }) <|
        abstract e lhs config.occs
      unless eAbst.hasLooseBVars do
        throwTacticEx `rewrite goal m!"did not find an occurrence of the pattern{indentExpr lhs}"
      let eNew := eAbst.instantiate1 rhs
      let eNew ← instantiateMVars eNew
      let eNew ← if rhs.hasBinderNameHint then eNew.resolveBinderNameHint else pure eNew
      let eType ← inferType e
      let motive := Lean.mkLambda `_a BinderInfo.default α eAbst
      try
        check motive
      catch ex =>
        throwTacticEx `rewrite goal m!"motive is not type correct:{indentD motive}\nError: {ex.toMessageData}"
      unless (← withLocalDeclD `_a α fun a => do isDefEq (← inferType (eAbst.instantiate1 a)) eType) do
        throwTacticEx `rewrite goal m!"motive is dependent{indentD motive}"
      let u1 ← getLevel α
      let u2 ← getLevel eType
      let eqPrf := mkApp6 (.const ``congrArg [u1, u2]) α eType lhs rhs motive heq
      postprocessAppMVars `rewrite goal newMVars binderInfos
        (synthAssignedInstances := !tactic.skipAssignedInstances.get (← getOptions))
      let newMVarIds ← newMVars.map Expr.mvarId! |>.filterM fun mvarId => not <$> mvarId.isAssigned
      appendParentTag goal newMVars binderInfos
      let otherMVarIds ← getMVarsNoDelayed heqIn
      let otherMVarIds := otherMVarIds.filter (!newMVarIds.contains ·)
      let newMVarIds := newMVarIds ++ otherMVarIds
      pure { eNew := eNew, eqProof := eqPrf, mvarIds := newMVarIds.toList }
    match heqType.iff? with
    | some (lhs, rhs) =>
        let heqType ← mkEq lhs rhs
        let heq := mkApp3 (mkConst `propext) lhs rhs heq
        cont heq heqType
    | none => cont heq heqType

/-- Generalize `e` in `goal`'s target to a new variable `name`, as
`goal.generalize #[{ expr := e, xName? := name }]` does, with the occurrences
found by `abstract`. The result is the variable and the new goal.

Copies the one-argument path of `generalizeCore`
(Lean/Meta/Tactic/Generalize.lean, Lean v4.35.0) with no equation hypothesis,
at `generalize`'s default `.instances` transparency. The new goal is assigned
as core assigns it. -/
def generalize (goal : MVarId) (e : Expr) (name : Name) : MetaM (FVarId × MVarId) :=
  goal.withContext do
    goal.checkNotAssigned `generalize
    let tag ← goal.getTag
    let target ← instantiateMVars (← goal.getType)
    let value ← instantiateMVars e
    let valueType ← instantiateMVars (← inferType value)
    let targetNew := Lean.mkForall name BinderInfo.default valueType
      (← withTransparency .instances <| abstract target value)
    unless (← isTypeCorrect targetNew) do
      throwTacticEx `generalize goal m!"result is not type correct{indentExpr targetNew}"
    let mvarNew ← mkFreshExprSyntheticOpaqueMVar targetNew tag
    goal.assign (mkApp mvarNew e)
    let (#[fvar], next) ← mvarNew.mvarId!.introNP 1
      | throwTacticEx `generalize goal "expected one variable"
    return (fvar, next)

end RePPL.Inference.Core.Tactic.Abstraction

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
