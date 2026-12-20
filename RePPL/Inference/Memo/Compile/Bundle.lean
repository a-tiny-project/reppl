module

public import RePPL.Inference.Memo.Compile.Hole
public meta import RePPL.Inference.Memo.Compile.Hole
public import RePPL.Inference.Memo.Compile.Safe
public meta import RePPL.Inference.Memo.Compile.Safe
public import RePPL.Inference.Memo.Compile.Terms
public meta import RePPL.Inference.Memo.Compile.Terms
public import RePPL.Inference.Memo.Compile.Walk
public meta import RePPL.Inference.Memo.Compile.Walk
public import RePPL.Inference.Memo.FetchAttr
public meta import RePPL.Inference.Memo.FetchAttr
public import RePPL.Ch.Syntax.FirstOrderDecision
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

/-- One step on a multi-store memo spine. -/
meta inductive SpineStep where
  | mem (slotIdx : Nat)
  | memRec (slotIdx : Nat)
  | pure

/-- Whether a phrase contains any `mem` or `memRec` allocation. -/
meta def hasMemoConstructs (phrase : Expr) : MetaM Bool := do
  let found ← RePPL.Inference.Core.Decompose.Select.mentionedConstructs
    #[``RePPL.Ch.Syntax.Core.Phrase.mem, ``RePPL.Ch.Syntax.Core.Phrase.memRec] phrase
  return !found.isEmpty

/-- Scan a leading spine of `mem`, `memRec`, and table-free `ret` bindings,
returning the committed spine steps and the `(keyTy, resultTy)` pairs of its
memo slots. Trailing `ret` bindings not followed by a memo allocation remain
in the continuation. -/
meta def scanSpine (program : Expr) : MetaM (Array SpineStep × Array (Expr × Expr)) := do
  let hasSupplied := !(RePPL.Inference.Memo.FetchAttr.memoFetches (← getEnv)).isEmpty
  let mut cur := program
  let mut steps : Array SpineStep := #[]
  let mut pendingPure : Array SpineStep := #[]
  let mut pairs : Array (Expr × Expr) := #[]
  let mut isTableStack : Array Bool := #[]
  while true do
    let head := (← evaluate (← openCall cur.consumeMData)).consumeMData
    unless head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.bind do break
    let args := head.getAppArgs
    if args.size < 2 then break
    let first := (← evaluate (← openCall args[args.size - 2]!)).consumeMData
    let rest := args[args.size - 1]!
    if first.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.mem 5 then
      let mArgs := first.getAppArgs
      if ← hasMemoConstructs mArgs[4]! then break
      steps := steps ++ pendingPure
      pendingPure := #[]
      let slotIdx := pairs.size
      pairs := pairs.push (mArgs[1]!, mArgs[2]!)
      steps := steps.push (.mem slotIdx)
      isTableStack := isTableStack.push true
      cur := rest
    else if first.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.memRec 8 then
      if hasSupplied then break
      let mArgs := first.getAppArgs
      if ← hasMemoConstructs mArgs[7]! then break
      steps := steps ++ pendingPure
      pendingPure := #[]
      let slotIdx := pairs.size
      pairs := pairs.push (mArgs[1]!, mArgs[2]!)
      steps := steps.push (.memRec slotIdx)
      isTableStack := isTableStack.push true
      cur := rest
    else if first.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.ret 3 && !pairs.isEmpty then
      let rArgs := first.getAppArgs
      let val := rArgs[2]!
      if ← hasMemoConstructs val then break
      let current ← contextTypes rArgs[0]!
      let mut drops := Array.replicate current.size false
      for i in [0:isTableStack.size] do
        if i < drops.size && isTableStack[isTableStack.size - 1 - i]! then
          drops := drops.set! i true
      let plan := DropPlan.ofDrops current drops
      let kept? ← try (strengthenAt plan val false).run' { pushes := true } catch _ => pure none
      if kept?.isNone then break
      pendingPure := pendingPure.push .pure
      isTableStack := isTableStack.push false
      cur := rest
    else
      break
  return (steps, pairs)

/-- Build a balanced `Bundle.StoreTree` for `pairs[lo..hi]` together with the
`Bundle.Slot` expression for each leaf in order. -/
meta partial def buildBalancedTree (pairs : Array (Expr × Expr)) (lo hi : Nat) :
    Expr × Array (Expr × Expr × Expr) :=
  if lo + 1 >= hi then
    let (k, r) := pairs[lo]!
    let tree := mkApp2 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Bundle.StoreTree.leaf) k r
    let slot := mkApp2 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Slot.here) k r
    (tree, #[(k, r, slot)])
  else
    let mid := (lo + hi) / 2
    let (ltree, lslots) := buildBalancedTree pairs lo mid
    let (rtree, rslots) := buildBalancedTree pairs mid hi
    let tree := mkApp2 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Bundle.StoreTree.node) ltree rtree
    let lslots' := lslots.map fun (k, r, s) =>
      (k, r, mkApp5 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Slot.left) ltree rtree k r s)
    let rslots' := rslots.map fun (k, r, s) =>
      (k, r, mkApp5 (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Slot.right) ltree rtree k r s)
    (tree, lslots' ++ rslots')

/-- Apply a `Bundle.Spine` constructor rule whose `Bundle.Slot` parameter is
instantiated with `slot`, returning its remaining proposition subgoals. -/
meta def applyBundleSlotRule (goal : MVarId) (ruleName : Name) (slot : Expr) :
    MetaM (List MVarId) := do
  let rule ← mkConstWithFreshMVarLevels ruleName
  let (args, _, _) ← forallMetaTelescope (← inferType rule)
  let mut assigned := false
  for arg in args do
    let ty ← whnfR (← inferType arg)
    if ty.isAppOf ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Slot then
      unless ← isDefEq arg slot do
        throwError "memo_compile: failed to assign Bundle.Slot for {ruleName}"
      assigned := true
      break
  unless assigned do
    throwError "memo_compile: no Bundle.Slot parameter in {ruleName}"
  let gs ← goal.apply (mkAppN rule args)
  gs.filterM fun sub => do
    if ← sub.isAssigned then return false
    isProp (← sub.getType)

mutual

/-- Close `Compiled program ?out`, leaving the allocations' safety premises
that `safe` and `derive` do not prove. -/
meta partial def compile (goal : MVarId) : TacticM (List MVarId) :=
  compileWithSafety goal none

meta partial def compileWithSafety (goal : MVarId) (sourceSafe? : Option MVarId) :
    TacticM (List MVarId) := goal.withContext do
  let target ← whnfR (← instantiateMVars (← goal.getType))
  unless target.isAppOfArity ``RePPL.Ch.Meaning.Rewrite.Closure 5 do
    throwError "memo_compile: not a compilation goal{indentExpr target}"
  let goal ← goal.replaceTargetDefEq target
  if !(← hasMemoConstructs (target.getArg! 3)) then
    return ← goal.apply (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Rewrite.Closure.same)
  let (goal, head) ← headAt goal 3
  if head.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.bind then
    let arguments := head.getAppArgs
    let first ← evaluate (← openCall arguments[arguments.size - 2]!)
    if first.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.mem ||
        first.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.memRec then
      let program := mkAppN head.getAppFn (arguments.set! (arguments.size - 2) first)
      let target ← instantiateMVars (← goal.getType)
      let goal ← goal.replaceTargetDefEq (mkAppN target.getAppFn (target.getAppArgs.set! 3 program))
      let (steps, pairs) ← scanSpine program
      let hasRec := steps.any fun s => match s with | .memRec _ => true | _ => false
      if pairs.size >= 2 && (hasRec || pairs.size >= 3) then
        return ← compileBundle goal steps pairs
      return ← if first.isAppOf ``RePPL.Ch.Syntax.Core.Phrase.mem then
        allocate goal (first.getArg! 3) sourceSafe?
      else allocateRec goal
  let rule := (head.getAppFn.constName?.bind (List.lookup · RePPL.Ch.Meaning.Rewrite.Closure.congruences)).getD
    ``RePPL.Ch.Meaning.Rewrite.Closure.same
  let mut open_ := []
  for premise in ← goal.apply (← mkConstWithFreshMVarLevels rule) do
    unless ← premise.isAssigned do open_ := open_ ++ (← compile premise)
  return open_

/-- Compile a multi-table spine in a single pass using one balanced
`Bundle.StoreTree` (`Compiled.bundle` and `Bundle.Spine`). -/
meta partial def compileBundle (goal : MVarId) (steps : Array SpineStep)
    (pairs : Array (Expr × Expr)) : TacticM (List MVarId) := do
  let (tree, slotInfos) := buildBalancedTree pairs 0 pairs.size
  let bundleRule ← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.Compiled.bundle
  let (bArgs, _, _) ← forallMetaTelescope (← inferType bundleRule)
  unless ← isDefEq bArgs[0]! tree do
    throwError "memo_compile: failed to instantiate Bundle.StoreTree"
  let spineGoals ← (← goal.apply (mkAppN bundleRule bArgs)).filterM fun sub => do
    if ← sub.isAssigned then return false
    goalIs sub ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Spine
  let [spineGoal] := spineGoals
    | throwError "memo_compile: Compiled.bundle did not leave one Spine goal"
  let mut curGoal := spineGoal
  let mut open_ : List MVarId := []
  for step in steps do
    let curTarget ← instantiateMVars (← curGoal.getType)
    let rawProg := curTarget.getArg! 9
    let head := (← evaluate (← openCall rawProg.consumeMData)).consumeMData
    let hArgs := head.getAppArgs
    let first := (← evaluate (← openCall hArgs[hArgs.size - 2]!)).consumeMData
    let prog := mkAppN head.getAppFn (hArgs.set! (hArgs.size - 2) first)
    curGoal ← curGoal.replaceTargetDefEq (mkAppN curTarget.getAppFn (curTarget.getAppArgs.set! 9 prog))
    let stepGoals ← match step with
      | .mem slotIdx =>
          applyBundleSlotRule curGoal ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Spine.consMemTranslates
            slotInfos[slotIdx]!.2.2
      | .memRec slotIdx =>
          applyBundleSlotRule curGoal ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Spine.consMemRecTranslates
            slotInfos[slotIdx]!.2.2
      | .pure =>
          let gs ← curGoal.apply (← mkConstWithFreshMVarLevels
            ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Spine.consPureTranslates)
          gs.filterM fun sub => do
            if ← sub.isAssigned then return false
            isProp (← sub.getType)
    let mut nextSpine? : Option MVarId := none
    for premise in stepGoals do
      if ← premise.isAssigned then continue
      if ← goalIs premise ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Spine then
        nextSpine? := some premise
    for premise in stepGoals do
      if ← premise.isAssigned then continue
      if nextSpine? == some premise then continue
      let pTy ← instantiateMVars (← premise.getType)
      if let some (_, renamed, _) := pTy.eq? then
        if renamed.isAppOf ``RePPL.Ch.Syntax.Binding.PartialRenaming.renameOption then
          let dropExpr := peelEta (renamed.getAppArgs[4]!)
          let holeExpr := dropExpr.getAppArgs[4]!
          discard <| closeFound holeExpr premise
          continue
      if ← goalIs premise ``RePPL.Ch.Meaning.Memo.Translate.Translates then
        walkRenamed premise
    for premise in stepGoals do
      if ← premise.isAssigned then continue
      if nextSpine? == some premise then continue
      let pTy ← instantiateMVars (← premise.getType)
      if ← goalIs premise ``RePPL.Ch.Meaning.Safe then
        let saved ← saveState
        try
          closeSafe premise
        catch error =>
          if error.isRuntime then throw error
          saved.restore
          open_ := open_ ++ [premise]
      else
        let rest ← Tactic.run premise (evalTactic (← `(tactic| first | first_order | decide +kernel)))
        unless rest.isEmpty do
          throwError "memo_compile: bundle premise is left open{indentExpr pTy}"
    let some nextSpine := nextSpine?
      | throwError "memo_compile: bundle step did not produce tail Spine goal"
    curGoal := nextSpine
  let finishGoals ← (← curGoal.apply (← mkConstWithFreshMVarLevels
    ``RePPL.Ch.Meaning.Memo.Translate.Bundle.Spine.finishTranslates)).filterM fun sub => do
      if ← sub.isAssigned then return false
      isProp (← sub.getType)
  for premise in finishGoals do
    if ← premise.isAssigned then continue
    if (← whnfR (← instantiateMVars (← premise.getType))).isAppOf ``RePPL.Ch.Meaning.Rewrite.Closure then
      open_ := open_ ++ (← compile premise)
  for premise in finishGoals do
    if ← premise.isAssigned then continue
    if ← goalIs premise ``RePPL.Ch.Meaning.Memo.Translate.Translates then
      walkRenamed premise
  for premise in finishGoals do
    if ← premise.isAssigned then continue
    if ← goalIs premise ``RePPL.Ch.Meaning.Safe then
      let saved ← saveState
      try
        closeSafe premise
      catch error =>
        if error.isRuntime then throw error
        saved.restore
        open_ := open_ ++ [premise]
    else
      let rest ← Tactic.run premise (evalTactic (← `(tactic| first | first_order | decide +kernel)))
      unless rest.isEmpty do
        throwError "memo_compile: bundle finish premise is left open{indentExpr (← premise.getType)}"
  return open_

/-- Close an allocation's premises: compile the rest, walk it from the empty
store, then decide the table's type and ask the safety of the body and the
rest, leaving a safety premise neither `safe` nor `derive` proves. -/
meta partial def allocate (goal : MVarId) (key : Expr) (sourceSafe? : Option MVarId) :
    TacticM (List MVarId) := do
  let goals ← goal.apply
    (mkApp (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Translates.allocate)
      (mkConst ``RePPL.Ch.Meaning.Memo.Translate.Insertion.prepend))
  let [body, rest] ← goals.filterM (goalIs · ``RePPL.Ch.Meaning.Safe)
    | throwError "memo_compile: expected safety premises for the table body and continuation"
  if let some sourceSafe := sourceSafe? then
    let some order ← goals.findM? (goalIs · ``RePPL.Ch.Syntax.FirstOrder)
      | throwError "memo_compile: expected first-order evidence for the table result"
    let mem ← mkAppM ``RePPL.Ch.Meaning.Safe.mem_firstOrder #[key, mkMVar body, mkMVar order]
    let proof ← mkAppM ``RePPL.Ch.Meaning.Safe.bind #[mem, mkMVar rest]
    sourceSafe.assign proof
  let mut open_ := []
  let mut hadInner := false
  for premise in goals do
    if ← premise.isAssigned then continue
    let pTy ← whnfR (← instantiateMVars (← premise.getType))
    if pTy.isAppOf ``RePPL.Ch.Meaning.Rewrite.Closure then
      let before := pTy.getArg! 3
      let after := pTy.getArg! 4
      open_ := open_ ++ (← compileWithSafety premise (some rest))
      let after ← instantiateMVars after
      if after != before then hadInner := true
  for premise in goals do
    if ← premise.isAssigned then continue
    if ← goalIs premise ``RePPL.Ch.Meaning.Memo.Translate.Translates then
      if hadInner then walkRenamed premise
      else
        walk premise
        rest.assign (← mkAppM ``And.left #[mkMVar premise])
  for premise in goals do
    if ← premise.isAssigned then continue
    if ← goalIs premise ``RePPL.Ch.Meaning.Safe then
      let saved ← saveState
      try
        closeSafe premise
      catch error =>
        if error.isRuntime then throw error
        saved.restore
        open_ := open_ ++ [premise]
    else
      let rest ←
        Tactic.run premise (evalTactic (← `(tactic| first | first_order | decide +kernel)))
      unless rest.isEmpty do throwError "memo_compile: an allocation premise is left open"
  return open_

/-- Allocate a recursive table with the first registered supplied fetch
(`@[memo_fetch]`) whose body unifies with the table's, its own premises asked
as an allocation's are. -/
meta partial def allocateSupplied? (goal : MVarId) : TacticM (Option (List MVarId)) := do
  for name in RePPL.Inference.Memo.FetchAttr.memoFetches (← getEnv) do
    let saved ← saveState
    try
      let goals ← goal.apply
        (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.Translates.allocateWith)
      let mut supplied := []
      for premise in goals do
        if ← goalIs premise ``RePPL.Ch.Meaning.Memo.Recursive.Supplies then
          supplied := supplied ++ (← premise.apply (← mkConstWithFreshMVarLevels name))
      return some (← closeAllocation (supplied ++ goals))
    catch _ => saved.restore
  return none

/-- Allocate a recursive table with a supplied fetch when one is registered
for its body (`allocateSupplied?`), and otherwise with the fetch of its own
step. Close a recursive allocation's premises: compile the rest, walk the body
through its fetch and the rest through the outer fetch, swap the body's
translation into `missContext` (`closeSharpens`), and ask the safety of each
part, leaving a safety premise neither `safe` nor `derive` proves. -/
meta partial def allocateRec (goal : MVarId) : TacticM (List MVarId) := do
  if let some open_ ← allocateSupplied? goal then return open_
  closeAllocation (← goal.apply
    (← mkConstWithFreshMVarLevels ``RePPL.Ch.Meaning.Memo.Translate.Translates.allocateRec))

/-- Close a recursive allocation's premises, in the order `allocateRec` gives. -/
meta partial def closeAllocation (goals : List MVarId) : TacticM (List MVarId) := do
  let mut open_ := []
  for premise in goals do
    if ← premise.isAssigned then continue
    if (← whnfR (← instantiateMVars (← premise.getType))).isAppOf ``RePPL.Ch.Meaning.Rewrite.Closure then
      open_ := open_ ++ (← compile premise)
  for premise in goals do
    if ← premise.isAssigned then continue
    if ← goalIs premise ``RePPL.Ch.Meaning.Memo.Translate.Translates then
      walkRenamed premise
  for premise in goals do
    if ← premise.isAssigned then continue
    if ← goalIs premise ``RePPL.Ch.Meaning.Memo.Recursive.Sharpens then
      withTraceNode `RePPL.memo.compile (fun _ => return m!"sharpen") do
        closeSharpens premise
  for premise in goals do
    if ← premise.isAssigned then continue
    let target ← instantiateMVars (← premise.getType)
    if target.isAppOfArity ``Eq 3 && (target.getArg! 2).isConstOf ``Bool.true then
      let rest ←
        Tactic.run premise (evalTactic (← `(tactic| decide +kernel)))
      unless rest.isEmpty do throwError "memo_compile: a decided premise is left open"
  for premise in goals do
    if ← premise.isAssigned then continue
    if ← goalIs premise ``RePPL.Ch.Meaning.Safe then
      let saved ← saveState
      try
        closeSafe premise
      catch error =>
        if error.isRuntime then throw error
        saved.restore
        open_ := open_ ++ [premise]
    else
      let rest ←
        Tactic.run premise (evalTactic (← `(tactic| first | first_order | decide +kernel)))
      unless rest.isEmpty do throwError "memo_compile: an allocation premise is left open"
  return open_

end

end RePPL.Inference.Memo.Compile

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
