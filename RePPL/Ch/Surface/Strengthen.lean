module
public import RePPL.Ch.Syntax.Binding.Call

import RePPL.Ch.Surface.Core
public import RePPL.Ch.Syntax.Binding.Drops.Call
public import RePPL.Ch.Surface.Under
public import RePPL.Meta.Invocation
public meta import RePPL.Meta.Invocation
public meta import Std.Do.Triple.SpecLemmas
public meta import Lean.Meta.AppBuilder
public import Lean.Expr
public meta import RePPL.Ch.Surface.Under
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# Strengthening a phrase by its syntax

A phrase that never reads one variable of its context is a phrase of the
context without it. Partial renaming finds that phrase by evaluation, which
unfolds every named code the phrase calls into its definition. This walk
finds it by syntax instead (`strengthenSyntax`): each context it states becomes
the literal list without the variable, each variable moves past it, and each
named call `f.subst σ` keeps its head `f` with `σ` rebuilt from its
strengthened images. Named codes are closed, so strengthening commutes with
their substitution. A caller states the result against the renaming as an
equation the kernel checks by evaluation, so the walk itself is untrusted.

A map written from `lift`, `weaken`, `comp`, `push` and their like is read at a
variable from the way it is written (`renamingAt`, `substitutionAt`), and by
evaluation only where it is written another way. The contexts a walk meets are
read once in a run (`contextTypes`).

`fix_strengthen` drops a recursion's `again`, and the memo translation drops
its table.

`dropsCertificate` strengthens a phrase beneath a thinning and certifies it at
once: it builds the erased phrase and a `Drops` proof node by node, so the
kernel checks the strengthening by typing the proof rather than by evaluating
the renaming. The thinning is evaluated once to its constructors over literal
contexts, so each context the erased phrase states is literal, each named code
keeps its head, and a substituted code whose source keeps every variable is
related to itself without reading its body. A phrase under an environment is
read by `Surface.Under`, and an environment that is an assignment, in either
spelling, is related one written value at a time and erased as a call.
-/

namespace RePPL.Ch.Surface.Strengthen

open Lean Meta

meta partial def stripHead (e : Expr) : Expr :=
  let e := e.consumeMData
  if e.isApp && e.getAppFn.consumeMData.isLambda then
    stripHead (e.getAppFn.consumeMData.beta e.getAppArgs)
  else
    match e with
    | .lam n d b bi =>
        let b' := b.consumeMData
        if b'.isApp && b'.appArg! == .bvar 0 && !b'.appFn!.hasLooseBVar 0 then
          stripHead b'.appFn!
        else if b' != b then
          stripHead (.lam n d b' bi)
        else e
    | _ => e

/-- A map of a phrase read from the recursor application that reducing the map
at a constructor leaves on the constructor's children: `Phrase.rec` at the
fields of the substitution algebra is `p.subst σ`, and at the fields of the
renaming algebra `p.rename ρ`, and `p` is read the same way where one map was
pushed beneath another. The two are the same term by definition. Any other
term has no reading. -/
meta partial def walkRead? (term : Expr) : MetaM (Option Expr) := do
  let term := term.consumeMData
  unless term.getAppFn.isConstOf ``RePPL.Ch.Syntax.Core.Phrase.rec do return none
  let some (.recInfo info) := (← getEnv).find? ``RePPL.Ch.Syntax.Core.Phrase.rec | return none
  let arguments := term.getAppArgs
  let first := info.numParams + info.numMotives
  let major := first + info.numMinors + info.numIndices
  unless arguments.size == major + 3 do return none
  let mut algebra? : Option Expr := none
  for index in [first:first + info.numMinors] do
    let minor := arguments[index]!
    unless minor.isApp do return none
    match algebra? with
    | none => algebra? := some minor.appArg!
    | some algebra => unless minor.appArg! == algebra do return none
  let some algebra := algebra? | return none
  let head ←
    if algebra.isConstOf ``RePPL.Ch.Syntax.Core.Phrase.substAlgebra then
      pure ``RePPL.Ch.Syntax.Core.Phrase.subst
    else if algebra.isConstOf ``RePPL.Ch.Syntax.Binding.Renaming.renameAlgebra then
      pure ``RePPL.Ch.Syntax.Core.Phrase.rename
    else return none
  let phrase := (← walkRead? arguments[major]!).getD arguments[major]!
  return some (mkApp5 (mkConst head) arguments[major - 2]! arguments[major - 1]! phrase
    arguments[major + 1]! arguments[major + 2]!)

/-- `term` in weak head normal form, reduced by the kernel when it has no
metavariables. -/
meta def reduce (term : Expr) : MetaM Expr := do
  let term ← instantiateMVars term
  if let .const head _ := term.getAppFn then
    if (← getEnv).isConstructor head then return term
  do
    if term.hasMVar then whnfD term
    else ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) term)

/-- `reduce`, for a reader of phrases. Where the reduction pushed a
substitution or a renaming through a constructor, the constructor's children
are written as the maps they are (`walkRead?`), not as the recursor the kernel
left. -/
meta def evaluate (term : Expr) : MetaM Expr := do
  let reduced ← reduce term
  let .const head _ := reduced.getAppFn | return reduced
  unless (← getEnv).isConstructor head do return reduced
  let mut arguments := reduced.getAppArgs
  let mut changed := false
  for index in [0:arguments.size] do
    if let some read ← walkRead? arguments[index]! then
      arguments := arguments.set! index read
      changed := true
  return if changed then mkAppN reduced.getAppFn arguments else reduced

/-- Whether a type is one of object types, grades or judgments, whose terms
state no context and no variable. -/
meta def isIndexType (type : Expr) : Bool :=
  type.isConstOf ``RePPL.Ch.Syntax.Type.Ty || type.isConstOf ``RePPL.Ch.Syntax.Type.Grade ||
    type.isConstOf ``RePPL.Ch.Syntax.Core.Judgment

/-- Whether a type is the type of contexts. -/
meta def isContextType (type : Expr) : Bool :=
  type.isAppOfArity ``List 1 && type.appArg!.isConstOf ``RePPL.Ch.Syntax.Type.Ty

meta initialize contextsRead :
    RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap Expr (Array Expr))) ←
  RePPL.Meta.Invocation.Cache.new

/-- The types of a context, read by evaluation, once in a run for each context
and each of its tails. -/
meta partial def contextTypes (context : Expr) : MetaM (Array Expr) := do
  let read ← contextsRead.current (IO.mkRef {})
  let rec types (context : Expr) : MetaM (Array Expr) := do
    if let some found := (← read.get).find? context then return found
    let written := context.isAppOfArity ``List.nil 1 || context.isAppOfArity ``List.cons 3
    let reduced ← if written then pure context else evaluate context
    let found ←
      if reduced.isAppOfArity ``List.nil 1 then pure #[]
      else if reduced.isAppOfArity ``List.cons 3 then
        pure (#[reduced.appFn!.appArg!] ++ (← types reduced.appArg!))
      else throwError "strengthen: the context is not a list{indentExpr reduced}"
    read.modify (·.insert context found)
    return found
  types context

/-- A context stated as the literal list of its types. -/
meta def literalContext (types : Array Expr) : Expr :=
  let ty := mkConst ``RePPL.Ch.Syntax.Type.Ty
  types.foldr (fun type rest => mkApp3 (mkConst ``List.cons [Level.zero]) ty type rest)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- The position of a variable in its context, read by evaluation. -/
meta partial def variableIndex (position : Expr) : MetaM Nat := do
  let written := position.isAppOf ``RePPL.Ch.Syntax.Core.Var.head ||
    position.isAppOf ``RePPL.Ch.Syntax.Core.Var.tail
  let position ← if written then pure position else evaluate position
  if position.isAppOf ``RePPL.Ch.Syntax.Core.Var.head then return 0
  if position.isAppOf ``RePPL.Ch.Syntax.Core.Var.tail then
    return (← variableIndex position.appArg!) + 1
  throwError "strengthen: the variable is not a position{indentExpr position}"

/-- The variable at a position of a context given by its types. -/
meta def literalVariable (types : Array Expr) (index : Nat) : Expr := Id.run do
  let ty := mkConst ``RePPL.Ch.Syntax.Type.Ty
  let mut context := literalContext (types.extract (index + 1))
  let mut reference := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Var.head) context types[index]!
  for step in [0:index] do
    let position := index - 1 - step
    context := mkApp3 (mkConst ``List.cons [Level.zero]) ty types[position + 1]! context
    reference := mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Var.tail) context types[index]!
      types[position]! reference
  return reference

/-- The position a renaming sends the source variable at `index` to, read
through the renaming's combinators (`lift`, `weaken`, `skip`, `extend`, `id`,
`comp`); any other renaming is applied to the variable and evaluated. -/
meta initialize renAtCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Std.HashMap (ExprStructEq × Array ExprStructEq × Nat) Nat)) ←
  RePPL.Meta.Invocation.Cache.new

meta initialize substAtCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Std.HashMap (ExprStructEq × Array ExprStructEq × Nat) Expr)) ←
  RePPL.Meta.Invocation.Cache.new

meta partial def holeDepth? (hole : Expr) : Option Nat :=
  let h := hole.consumeMData
  match h.getAppFn.constName?, h.getAppNumArgs with
  | some `RePPL.Ch.Meaning.Memo.Translate.Hole.here, 2 => some 0
  | some `RePPL.Ch.Meaning.Memo.Translate.Hole.there, 6 => (holeDepth? h.appArg!).map (· + 1)
  | some `RePPL.Ch.Meaning.Memo.Translate.Hole.reading, 9 => (holeDepth? h.appArg!).map (· + 1)
  | some `RePPL.Ch.Meaning.Memo.Translate.Hole.rankAgain, 7 => (holeDepth? h.appArg!).map (· + 1)
  | some `RePPL.Ch.Meaning.Memo.Translate.Hole.extra, 6 => (holeDepth? h.appArg!).map (· + 1)
  | _, _ => none

meta partial def renamingAtAux (map : Expr) (sources : Array Expr) (srcStart index : Nat) : MetaM Nat := do
  let origMap := stripHead map
  let unwrapped :=
    if origMap.isLambda then
      if h : srcStart + index < sources.size then
        let applied := stripHead (mkApp origMap (sources[srcStart + index]'h))
        if applied.isLambda then origMap else applied
      else origMap
    else origMap
  let arguments := unwrapped.getAppArgs
  match unwrapped.getAppFn.constName?, arguments.size with
  | some ``RePPL.Ch.Syntax.Binding.Renaming.lift, 4
  | some ``RePPL.Ch.Syntax.Binding.Renaming.lift, 5 =>
      if index == 0 then pure 0
      else pure ((← renamingAtAux arguments[3]! sources (srcStart + 1) (index - 1)) + 1)
  | some ``RePPL.Ch.Syntax.Binding.Renaming.weaken, 2
  | some ``RePPL.Ch.Syntax.Binding.Renaming.weaken, 3 => pure (index + 1)
  | some ``RePPL.Ch.Syntax.Binding.Renaming.skip, 4
  | some ``RePPL.Ch.Syntax.Binding.Renaming.skip, 5 =>
      pure ((← renamingAtAux arguments[3]! sources srcStart index) + 1)
  | some ``RePPL.Ch.Syntax.Binding.Renaming.extend, 5
  | some ``RePPL.Ch.Syntax.Binding.Renaming.extend, 6 =>
      if index == 0 then variableIndex arguments[4]!
      else renamingAtAux arguments[3]! sources (srcStart + 1) (index - 1)
  | some ``RePPL.Ch.Syntax.Binding.Renaming.id, 1
  | some ``RePPL.Ch.Syntax.Binding.Renaming.id, 2 => pure index
  | some ``RePPL.Ch.Syntax.Binding.Renaming.comp, 5
  | some ``RePPL.Ch.Syntax.Binding.Renaming.comp, 6 =>
      renamingAtAux arguments[4]! (← contextTypes arguments[1]!) 0
        (← renamingAtAux arguments[3]! sources srcStart index)
  | some `RePPL.Ch.Meaning.Memo.Translate.swapTop, 3
  | some `RePPL.Ch.Meaning.Memo.Translate.swapTop, 4 =>
      pure (if index == 0 then 1 else if index == 1 then 0 else index)
  | _, _ => do
      let curSources := if srcStart == 0 then sources else sources.extract srcStart
      let some srcTy := curSources[index]? | throwError "renamingAtAux: variable index {index} out of bounds ({curSources.size})"
      variableIndex (← whnfD (mkApp2 origMap srcTy (literalVariable curSources index)))

meta partial def renamingAt (map : Expr) (sources : Array Expr) (index : Nat) : MetaM Nat := do
  let closedKey? :=
    if !map.hasFVar && !map.hasMVar && !map.hasLooseBVars &&
        !sources.any (fun s => s.hasFVar || s.hasMVar || s.hasLooseBVars) then
      some (⟨map⟩, sources.map ExprStructEq.mk, index)
    else none
  if let some key := closedKey? then
    let ref ← renAtCache.current (IO.mkRef {})
    if let some hit := (← ref.get)[key]? then return hit
  let res ← renamingAtAux map sources 0 index
  if let some key := closedKey? then
    let ref ← renAtCache.current (IO.mkRef {})
    ref.modify (·.insert key res)
  return res

meta def readImage (term : Expr) : MetaM Expr :=
  withCanUnfoldPred (fun cfg info => do
    let result := info.type.getForallBody
    if info.name != ``RePPL.Ch.Syntax.Binding.Assignment.get &&
        (result.isAppOf ``RePPL.Ch.Syntax.Core.Phrase ||
         result.isAppOf ``RePPL.Ch.Syntax.Core.Val ||
         result.isAppOf ``RePPL.Ch.Syntax.Core.Code) then
      return (← getReducibilityStatus info.name) == .reducible
    canUnfoldDefault cfg info) (whnfD term)

/-- The value a substitution sends the source variable at `index` to, read
through the substitution's combinators (`lift`, `single`, `push`, `id`,
`ofRenaming`, `replaceHead`, `comp`, `rename`, `preRename`), a lifted, composed
or renamed image left under its map; any other substitution is applied to the
variable and unfolded. -/
meta partial def substitutionAtAux (map : Expr) (sources : Array Expr) (srcStart index : Nat) : MetaM Expr := do
  let mut curMap := map
  let mut curStart := srcStart
  let mut curIndex := index
  while curIndex > 0 do
    let unwrapped := stripHead curMap
    let arguments := unwrapped.getAppArgs
    if (unwrapped.isAppOfArity ``RePPL.Ch.Syntax.Binding.Substitution.push 5 ||
        unwrapped.isAppOfArity ``RePPL.Ch.Syntax.Binding.Substitution.push 6) then
      curMap := arguments[3]!
      curStart := curStart + 1
      curIndex := curIndex - 1
    else
      break
  let origMap := stripHead curMap
  let unwrapped :=
    if origMap.isLambda then
      if h : curStart + curIndex < sources.size then
        let applied := stripHead (mkApp origMap (sources[curStart + curIndex]'h))
        if applied.isLambda then origMap else applied
      else origMap
    else origMap
  let arguments := unwrapped.getAppArgs
  let named (types : Array Expr) (position : Nat) : Expr :=
    mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.var) (literalContext types) (types[position]?.getD (mkConst ``RePPL.Ch.Syntax.Type.Ty.unit))
      (literalVariable types position)
  match unwrapped.getAppFn.constName?, arguments.size with
  | some ``RePPL.Ch.Syntax.Binding.Substitution.lift, 4
  | some ``RePPL.Ch.Syntax.Binding.Substitution.lift, 5 => do
      if curIndex == 0 then pure (named (#[arguments[2]!] ++ (← contextTypes arguments[1]!)) 0)
      else
        let inner ← substitutionAtAux arguments[3]! sources (curStart + 1) (curIndex - 1)
        if arguments.size == 4 then
          if h : curStart + curIndex < sources.size then
            pure (mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.weaken)
              arguments[1]! (mkApp (mkConst ``RePPL.Ch.Syntax.Core.Judgment.val) (sources[curStart + curIndex]'h))
              arguments[2]! inner)
          else
            mkAppM ``RePPL.Ch.Syntax.Core.Phrase.weaken #[arguments[2]!, inner]
        else
          mkAppM ``RePPL.Ch.Syntax.Core.Phrase.weaken #[arguments[2]!, inner]
  | some ``RePPL.Ch.Syntax.Binding.Substitution.single, 3
  | some ``RePPL.Ch.Syntax.Binding.Substitution.single, 4 => do
      if curIndex == 0 then pure arguments[2]!
      else pure (named (← contextTypes arguments[0]!) (curIndex - 1))
  | some ``RePPL.Ch.Syntax.Binding.Substitution.push, 5
  | some ``RePPL.Ch.Syntax.Binding.Substitution.push, 6 => do
      if curIndex == 0 then pure arguments[4]!
      else substitutionAtAux arguments[3]! sources (curStart + 1) (curIndex - 1)
  | some ``RePPL.Ch.Syntax.Binding.Substitution.id, 1
  | some ``RePPL.Ch.Syntax.Binding.Substitution.id, 2 => do
      pure (named (← contextTypes arguments[0]!) curIndex)
  | some ``RePPL.Ch.Syntax.Binding.Substitution.ofRenaming, 3
  | some ``RePPL.Ch.Syntax.Binding.Substitution.ofRenaming, 4 => do
      pure (named (← contextTypes arguments[1]!) (← renamingAtAux arguments[2]! sources curStart curIndex))
  | some ``RePPL.Ch.Syntax.Binding.Substitution.replaceHead, 4
  | some ``RePPL.Ch.Syntax.Binding.Substitution.replaceHead, 5 => do
      if curIndex == 0 then pure arguments[3]!
      else pure (named (#[arguments[2]!] ++ (← contextTypes arguments[0]!)) curIndex)
  | some ``RePPL.Ch.Syntax.Binding.Substitution.comp, 5
  | some ``RePPL.Ch.Syntax.Binding.Substitution.comp, 6 => do
      let inner ← substitutionAtAux arguments[3]! sources curStart curIndex
      if arguments.size == 5 then
        if h : curStart + curIndex < sources.size then
          pure (mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst)
            arguments[1]! (mkApp (mkConst ``RePPL.Ch.Syntax.Core.Judgment.val) (sources[curStart + curIndex]'h))
            inner arguments[2]! arguments[4]!)
        else
          mkAppM ``RePPL.Ch.Syntax.Core.Phrase.subst #[inner, arguments[4]!]
      else
        mkAppM ``RePPL.Ch.Syntax.Core.Phrase.subst #[inner, arguments[4]!]
  | some ``RePPL.Ch.Syntax.Binding.Substitution.rename, 5
  | some ``RePPL.Ch.Syntax.Binding.Substitution.rename, 6 => do
      let inner ← substitutionAtAux arguments[3]! sources curStart curIndex
      if arguments.size == 5 then
        if h : curStart + curIndex < sources.size then
          pure (mkApp5 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.rename)
            arguments[1]! (mkApp (mkConst ``RePPL.Ch.Syntax.Core.Judgment.val) (sources[curStart + curIndex]'h))
            inner arguments[2]! arguments[4]!)
        else
          mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename #[inner, arguments[4]!]
      else
        mkAppM ``RePPL.Ch.Syntax.Core.Phrase.rename #[inner, arguments[4]!]
  | some ``RePPL.Ch.Syntax.Binding.Substitution.preRename, 5
  | some ``RePPL.Ch.Syntax.Binding.Substitution.preRename, 6 => do
      substitutionAtAux arguments[4]! (← contextTypes arguments[1]!) 0
        (← renamingAtAux arguments[3]! sources curStart curIndex)
  | some `RePPL.Ch.Meaning.Memo.Translate.unpair, 3
  | some `RePPL.Ch.Meaning.Memo.Translate.unpair, 4 => do
      let curTail := sources.extract (curStart + 2)
      let pairTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) arguments[2]! arguments[0]!
      let targetTypes := #[pairTy, arguments[0]!] ++ curTail
      if curIndex >= 2 then pure (named targetTypes curIndex)
      else
        let tgtCtx := literalContext targetTypes
        let headVar := mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.var) tgtCtx pairTy
          (literalVariable targetTypes 0)
        if curIndex == 0 then
          pure (mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.projectSecond)
            tgtCtx arguments[2]! arguments[0]! headVar)
        else
          pure (mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.projectFirst)
            tgtCtx arguments[2]! arguments[0]! headVar)
  | some `RePPL.Ch.Meaning.Memo.Translate.rankUnpair, 4
  | some `RePPL.Ch.Meaning.Memo.Translate.rankUnpair, 5 => do
      let curTail := sources.extract (curStart + 3)
      let pairTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) arguments[3]! arguments[0]!
      let targetTypes := #[pairTy, arguments[2]!, arguments[0]!] ++ curTail
      if curIndex >= 3 then pure (named targetTypes curIndex)
      else if curIndex == 2 then pure (named targetTypes 1)
      else
        let tgtCtx := literalContext targetTypes
        let headVar := mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.var) tgtCtx pairTy
          (literalVariable targetTypes 0)
        if curIndex == 0 then
          pure (mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.projectSecond)
            tgtCtx arguments[3]! arguments[0]! headVar)
        else
          pure (mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.projectFirst)
            tgtCtx arguments[3]! arguments[0]! headVar)
  | some `RePPL.Ch.Meaning.Memo.Translate.foldSubst, 4
  | some `RePPL.Ch.Meaning.Memo.Translate.foldSubst, 5 => do
      let curTail := sources.extract (curStart + 3)
      let pairTy := mkApp2 (mkConst ``RePPL.Ch.Syntax.Type.Ty.product) arguments[3]! arguments[0]!
      let targetTypes := #[arguments[2]!, pairTy, arguments[0]!] ++ curTail
      if curIndex >= 3 then pure (named targetTypes curIndex)
      else if curIndex == 1 then pure (named targetTypes 0)
      else
        let tgtCtx := literalContext targetTypes
        let pairVar := mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.var) tgtCtx pairTy
          (literalVariable targetTypes 1)
        if curIndex == 0 then
          pure (mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.projectSecond)
            tgtCtx arguments[3]! arguments[0]! pairVar)
        else
          pure (mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.projectFirst)
            tgtCtx arguments[3]! arguments[0]! pairVar)
  | some `RePPL.Ch.Meaning.Memo.Translate.drawSubst, 7
  | some `RePPL.Ch.Meaning.Memo.Translate.drawSubst, 8 => do
      let keyTy := arguments[0]!
      let resultTy := arguments[1]!
      let storeTy := mkApp2 (mkConst `RePPL.Ch.Meaning.Memo.Translate.Store) keyTy resultTy
      let unitTy := mkConst ``RePPL.Ch.Syntax.Type.Ty.unit
      let targetTys ← contextTypes arguments[3]!
      if curIndex == 0 then
        let ctx1 := literalContext (#[storeTy] ++ targetTys)
        let w1 := mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.weaken)
          arguments[3]! (mkApp (mkConst ``RePPL.Ch.Syntax.Core.Judgment.val) keyTy) storeTy arguments[6]!
        pure (mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.weaken)
          ctx1 (mkApp (mkConst ``RePPL.Ch.Syntax.Core.Judgment.val) keyTy) unitTy w1)
      else if let some d := holeDepth? arguments[5]! then
        pure (named (#[unitTy, storeTy] ++ targetTys) (curIndex - 1 + d + 2))
      else
        let curSources := if curStart == 0 then sources else sources.extract curStart
        let some srcTy := curSources[curIndex]? | throwError "substitutionAtAux: variable index {curIndex} out of bounds ({curSources.size})"
        readImage (mkApp2 origMap srcTy (literalVariable curSources curIndex))
  | _, _ => do
      let curSources := if curStart == 0 then sources else sources.extract curStart
      let some srcTy := curSources[curIndex]? | throwError "substitutionAtAux: variable index {curIndex} out of bounds ({curSources.size})"
      readImage (mkApp2 origMap srcTy (literalVariable curSources curIndex))

meta partial def substitutionAtWithKey (closedKeyBase? : Option (ExprStructEq × Array ExprStructEq))
    (map : Expr) (sources : Array Expr) (index : Nat) : MetaM Expr := do
  let key? := closedKeyBase?.map fun (m, s) => (m, s, index)
  if let some key := key? then
    let ref ← substAtCache.current (IO.mkRef {})
    if let some hit := (← ref.get)[key]? then return hit
  let res ← substitutionAtAux map sources 0 index
  if let some key := key? then
    let ref ← substAtCache.current (IO.mkRef {})
    ref.modify (·.insert key res)
  return res

meta partial def substitutionAt (map : Expr) (sources : Array Expr) (index : Nat) : MetaM Expr := do
  let closedKeyBase? :=
    if !map.hasFVar && !map.hasMVar && !map.hasLooseBVars &&
        !sources.any (fun s => s.hasFVar || s.hasMVar || s.hasLooseBVars) then
      some (⟨map⟩, sources.map ExprStructEq.mk)
    else none
  substitutionAtWithKey closedKeyBase? map sources index

meta def exposeImage (image : Expr) (exposed : Bool) : MetaM Expr :=
  if exposed then readImage image else pure image

/-- The image of the source variable at `index` under a map, a variable of
`targets` for a renaming and a value for a substitution, the value unfolded to
its head when `exposed`. -/
meta def imageAt (renames : Bool) (map : Expr) (sources targets : Array Expr) (index : Nat)
    (exposed : Bool := false) : MetaM Expr := do
  if renames then return literalVariable targets (← renamingAt map sources index)
  exposeImage (← substitutionAt map sources index) exposed

meta def mappedImages (renames : Bool) (map : Expr) (sources targets : Array Expr)
    (exposed : Bool := false) : MetaM (Array Expr) := do
  if renames then
    let closedKeyBase? :=
      if !map.hasFVar && !map.hasMVar && !map.hasLooseBVars &&
          !sources.any (fun s => s.hasFVar || s.hasMVar || s.hasLooseBVars) then
        some (⟨map⟩, sources.map ExprStructEq.mk)
      else none
    let mut out : Array Expr := Array.mkEmpty sources.size
    for index in [0:sources.size] do
      let pos ← match closedKeyBase? with
        | some (m, s) => do
            let ref ← renAtCache.current (IO.mkRef {})
            let key := (m, s, index)
            if let some hit := (← ref.get)[key]? then pure hit
            else
              let res ← renamingAtAux map sources 0 index
              ref.modify (·.insert key res)
              pure res
        | none => renamingAtAux map sources 0 index
      out := out.push (literalVariable targets pos)
    return out
  let mut out : Array Expr := Array.mkEmpty sources.size
  let mut cur := stripHead map
  let mut consumed := 0
  while consumed < sources.size do
    let args := cur.getAppArgs
    if cur.isAppOfArity ``RePPL.Ch.Syntax.Binding.Substitution.push 5 ||
        cur.isAppOfArity ``RePPL.Ch.Syntax.Binding.Substitution.push 6 then
      out := out.push (← exposeImage args[4]! exposed)
      cur := stripHead args[3]!
      consumed := consumed + 1
    else
      break
  let tailSources := if consumed == 0 then sources else sources.extract consumed
  let closedKeyBase? :=
    if !cur.hasFVar && !cur.hasMVar && !cur.hasLooseBVars &&
        !tailSources.any (fun s => s.hasFVar || s.hasMVar || s.hasLooseBVars) then
      some (⟨cur⟩, tailSources.map ExprStructEq.mk)
    else none
  for index in [0:tailSources.size] do
    out := out.push (← exposeImage (← substitutionAtWithKey closedKeyBase? cur tailSources index) exposed)
  return out

meta partial def varDeBruijn? : Expr → Option Nat
  | e =>
      let e := e.consumeMData
      if e.isAppOf ``RePPL.Ch.Syntax.Core.Var.head then some 0
      else if e.isAppOf ``RePPL.Ch.Syntax.Core.Var.tail then
        (varDeBruijn? e.appArg!).map (· + 1)
      else none

/-- `types` without the entry at `position`. -/
meta def eraseAt (types : Array Expr) (position : Nat) : Array Expr :=
  types.extract 0 position ++ types.extract (position + 1)

/-- How many binders `types` adds in front of `current`, when it extends it. -/
meta def extension? (current types : Array Expr) : MetaM (Option Nat) := do
  if types.size < current.size then return none
  let offset := types.size - current.size
  for index in [0:current.size] do
    unless types[offset + index]! == current[index]! do
      unless ← isDefEq types[offset + index]! current[index]! do return none
  return some offset

/-- What one walk has read: each context it met, as its types and how many
binders it adds in front of the walk's base when it extends it, and the walk's
result at each term, so a context, a type or a phrase that many nodes share is
read once. `pushes` is whether a strengthening pushes a map into the phrase
beneath it or keeps the map as written. -/
structure Walk (α : Type) where
  contexts : Lean.PersistentHashMap ExprStructEq (Array Expr × Option Nat) := {}
  results : Lean.PersistentHashMap (ExprStructEq × Bool) α := {}
  pushes : Bool := false

/-- The types of a context and its extension of `base`, read once in a walk. -/
meta def extent {α : Type} (base : Array Expr) (context : Expr) :
    StateRefT (Walk α) MetaM (Array Expr × Option Nat) := do
  let key : ExprStructEq := ⟨context⟩
  if let some found := (← get).contexts.find? key then return found
  let types ← contextTypes context
  let found := (types, ← extension? base types)
  modify fun walk => { walk with contexts := walk.contexts.insert key found }
  return found

meta inductive FastArgKind where
  | ctx
  | phrase
  | prop
  | other

meta instance : Inhabited FastArgKind := ⟨.other⟩

meta initialize phraseCtorSpecCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap Name (Option (Array FastArgKind)))) ←
  RePPL.Meta.Invocation.Cache.new

meta partial def ctxExtendsVar? (ctxVar : Expr) (e : Expr) : Bool :=
  let e := e.consumeMData
  if e == ctxVar then true
  else if e.isAppOfArity ``List.cons 3 then ctxExtendsVar? ctxVar e.appArg!
  else false

meta def phraseCtorSpec? (head : Name) : MetaM (Option (Array FastArgKind)) := do
  let ref ← phraseCtorSpecCache.current (IO.mkRef {})
  if let some found := (← ref.get).find? head then return found
  let env ← getEnv
  let spec? ← match env.find? head with
    | some (.ctorInfo info) =>
        if info.induct == ``RePPL.Ch.Syntax.Core.Phrase then
          forallTelescopeReducing info.type fun xs body => do
            let body := body.consumeMData
            if xs.isEmpty || !body.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 ||
                !(body.getArg! 0 == xs[0]!) then
              pure none
            else
              let ctxVar := xs[0]!
              let ctxFVar := ctxVar.fvarId!
              let mut kinds := #[FastArgKind.ctx]
              let mut ok := true
              for i in [1:xs.size] do
                let dom ← whnfR (← inferType xs[i]!)
                if dom.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 &&
                    ctxExtendsVar? ctxVar (dom.getArg! 0) then
                  kinds := kinds.push .phrase
                else if dom.containsFVar ctxFVar then
                  ok := false
                  break
                else if ← Meta.isProp dom then
                  kinds := kinds.push .prop
                else if dom.isAppOf ``RePPL.Ch.Syntax.Core.Phrase ||
                    dom.isAppOf ``RePPL.Ch.Syntax.Core.Val ||
                    dom.isAppOf ``RePPL.Ch.Syntax.Core.Code ||
                    dom.isAppOf ``RePPL.Ch.Syntax.Binding.Assignment ||
                    isContextType dom then
                  ok := false
                  break
                else
                  kinds := kinds.push .other
              pure (if ok then some kinds else none)
        else pure none
    | _ => pure none
  ref.modify (·.insert head spec?)
  return spec?

/-- The source and target contexts of a substitution's type. -/
meta def substitutionContexts? (type : Expr) : MetaM (Option (Expr × Expr)) :=
  forallTelescopeReducing type fun binders body => do
    unless binders.size == 2 do return none
    let body ← whnfR body
    unless body.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do return none
    let variableType ← whnfR (← inferType binders[1]!)
    unless variableType.isAppOfArity ``RePPL.Ch.Syntax.Core.Var 2 do return none
    let source := variableType.getArg! 0
    let target := body.getArg! 0
    if source.hasFVar || target.hasFVar then
      if (source.containsFVar binders[0]!.fvarId!) || (target.containsFVar binders[0]!.fvarId!) then
        return none
    return some (source, target)

/-- The source and target contexts of a map's type, a substitution's or a
renaming's, and whether it renames. -/
meta def mapContexts? (type : Expr) : MetaM (Option (Expr × Expr × Bool)) :=
  forallTelescopeReducing type fun binders body => do
    unless binders.size == 2 do return none
    let body ← whnfR body
    let renames := body.isAppOfArity ``RePPL.Ch.Syntax.Core.Var 2
    unless renames || body.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do return none
    let variableType ← whnfR (← inferType binders[1]!)
    unless variableType.isAppOfArity ``RePPL.Ch.Syntax.Core.Var 2 do return none
    let source := variableType.getArg! 0
    let target := body.getArg! 0
    if (source.containsFVar binders[0]!.fvarId!) || (target.containsFVar binders[0]!.fvarId!) then
      return none
    return some (source, target, renames)

/-- Whether a type mentions any context, phrase, variable, map, or memo hole
that syntactic mapping or strengthening can rewrite. -/
meta def hasContextCarrier (type : Expr) : Bool :=
  (type.find? fun sub =>
    isContextType sub ||
    sub.isConstOf ``RePPL.Ch.Syntax.Core.Ctx ||
    sub.isConstOf ``RePPL.Ch.Syntax.Core.Phrase ||
    sub.isConstOf ``RePPL.Ch.Syntax.Core.Val ||
    sub.isConstOf ``RePPL.Ch.Syntax.Core.Code ||
    sub.isConstOf ``RePPL.Ch.Syntax.Core.Var ||
    sub.isConstOf ``RePPL.Ch.Syntax.Binding.Assignment ||
    sub.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution ||
    sub.isConstOf ``RePPL.Ch.Syntax.Binding.Renaming ||
    sub.isConstOf `RePPL.Ch.Meaning.Memo.Translate.Hole ||
    sub.isConstOf `RePPL.Ch.Meaning.Memo.Translate.Evaluation).isSome

/-- Whether `term` is a closed named phrase: a constant, or a non-reducible
definition applied only to arguments whose types carry no context, phrase,
variable, map, or memo hole (as a Lean-parameterized `ch def` is). -/
meta def isClosedNamedPhrase (term : Expr) : MetaM Bool := do
  let t := term.consumeMData
  if t.isConst then return true
  let .const head _ := t.getAppFn | return false
  let env ← getEnv
  unless env.find? head matches some (.defnInfo _) do return false
  if (← getReducibilityStatus head) == .reducible then return false
  for arg in t.getAppArgs do
    let argType ← whnfR (← inferType arg)
    if hasContextCarrier argType then return false
  return true

/-- Where a variable of the mapped context goes: a position in the new
context, or a value of it. -/
inductive Image where
  | position (index : Nat)
  | value (value : Expr)

mutual

/-- A term beneath a phrase mapped by syntax, from a context of `sources` to one
of `targets`: `image bound index` gives where the source variable at `index`
goes beneath the binders `bound` above it. A context extending the source has
that suffix replaced and becomes literal, a variable moves to its position, a
variable phrase whose variable goes to a value becomes the value, and a map
into such a context is rebuilt from its mapped images. A named
code under a map, `c.rename ρ` or `c.subst σ` for a constant `c`, and a call
keep `c` and their callee and map their map or arguments, a renaming whose
images go to values becoming a substitution; any other phrase under a map has
the walk composed with its map, so the phrase beneath is read once; an applied abstraction is reduced, a constructor maps
its arguments, and any other head is unfolded.
A phrase of a context that does not extend the source is kept. Named codes
reached through a map or a call keep their names, so the safety and laws stated
of them still apply; a caller confirms the result by kernel definitional
equality. -/
meta partial def mapAt (sources targets : Array Expr) (image : Array Expr → Nat → MetaM Image)
    (term : Expr) : StateRefT (Walk Expr) MetaM Expr := do
  let key : ExprStructEq × Bool := (⟨term⟩, false)
  if let some found := (← get).results.find? key then return found
  let result ← mapNode sources targets image term
  modify fun walk => { walk with results := walk.results.insert key result }
  return result

/-- `mapAt` at a term the walk has not met. -/
meta partial def mapNode (sources targets : Array Expr) (image : Array Expr → Nat → MetaM Image)
    (term : Expr) : StateRefT (Walk Expr) MetaM Expr := do
  let recurse := mapAt sources targets image
  let t0 := term.consumeMData.headBeta
  if t0.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
    let arguments := t0.getAppArgs
    let (types, some offset) ← extent sources arguments[0]! | return term
    let index ← variableIndex arguments[2]!
    let mapped := types.extract 0 offset ++ targets
    if index < offset then
      return mkApp3 t0.getAppFn (literalContext mapped) arguments[1]! (literalVariable mapped index)
    match ← image (types.extract 0 offset) (index - offset) with
    | .position position =>
        return mkApp3 t0.getAppFn (literalContext mapped) arguments[1]! (literalVariable mapped position)
    | .value value => return value
  if let some head := t0.getAppFn.constName? then
    let arguments := t0.getAppArgs
    if head == ``RePPL.Ch.Syntax.Core.Phrase.weaken && arguments.size == 4 then
      if (← extent sources arguments[0]!).2.isSome then
        return mkAppN t0.getAppFn
          #[← recurse arguments[0]!, arguments[1]!, arguments[2]!, ← recurse arguments[3]!]
      if sources.size > 1 && !(← isClosedNamedPhrase arguments[3]!) then
        let outerCtx := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty)
          arguments[2]! arguments[0]!
        if (← extent sources outerCtx).2 == some 0 then
          return ← (mapAt (sources.extract 1) targets
            (fun bound index => image bound (index + 1)) arguments[3]!).run' {}
    else if (head == ``RePPL.Ch.Syntax.Core.Phrase.rename || head == ``RePPL.Ch.Syntax.Core.Phrase.subst) &&
        arguments.size == 5 then
      let body := arguments[2]!.consumeMData
      let env ← getEnv
      let callee ← exposeImage body (body.isProj || body.getAppFn.constName?.any env.isProjectionFn)
      if ← isClosedNamedPhrase callee then
        if (← extent sources arguments[3]!).2.isSome then
          try
            return mkAppN t0.getAppFn #[arguments[0]!, arguments[1]!, callee,
              ← recurse arguments[3]!, ← recurse arguments[4]!]
          catch error =>
            unless head == ``RePPL.Ch.Syntax.Core.Phrase.rename do throw error
            let (mapSources, _) ← extent sources arguments[0]!
            let mapped := literalContext (← contextTypes (← recurse arguments[3]!))
            let mut result := mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.empty) mapped
            for index in (List.range mapSources.size).reverse do
              let image ← imageAt true arguments[4]! mapSources (← contextTypes arguments[3]!) index
              let value ← recurse (← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.var #[image])
              result := mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.push)
                #[literalContext (mapSources.extract (index + 1)), mapped, mapSources[index]!, result, value]
            return mkAppN (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst)
              #[arguments[0]!, arguments[1]!, callee, mapped, result]
      else
        let (types, some offset) ← extent sources arguments[3]! | return term
        let (inner, _) ← extent sources arguments[0]!
        let above := types.extract 0 offset
        let outer := above ++ targets
        let renames := head == ``RePPL.Ch.Syntax.Core.Phrase.rename
        let walk ← getThe (Walk Expr)
        let outside ← IO.mkRef walk
        let reads ← IO.mkRef (∅ : Std.HashMap Nat Image)
        let read (index : Nat) : MetaM Image := do
          if let some image := (← reads.get)[index]? then return image
          let image ← (do
            if renames then
              let position ← renamingAt arguments[4]! inner index
              if position < offset then return Image.position position
              image above (position - offset)
            else
              let written ← substitutionAt arguments[4]! inner index
              let (value, walk) ← (recurse written).run (← outside.get)
              outside.set walk
              return Image.value value)
          reads.modify (·.insert index image)
          return image
        let found ← IO.mkRef (∅ : Std.HashMap (Nat × Array Expr) Image)
        let composed (bound : Array Expr) (index : Nat) : MetaM Image := do
          if let some image := (← found.get)[(index, bound)]? then return image
          let here ← read index
          let image ← match here with
            | .position position => pure (Image.position (position + bound.size))
            | .value value =>
                if bound.isEmpty then pure (Image.value value)
                else
                  let raw := value.consumeMData
                  if raw.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
                    if let some pos := varDeBruijn? raw.appArg! then
                      let mappedCtx := bound ++ outer
                      pure (Image.value (mkApp3 raw.getAppFn (literalContext mappedCtx)
                        (raw.getArg! 1) (literalVariable mappedCtx (pos + bound.size))))
                    else
                      pure (Image.value (←
                        renameSyntax outer (bound ++ outer)
                          ((List.range outer.size).toArray.map (· + bound.size)) value))
                  else
                    pure (Image.value (←
                      renameSyntax outer (bound ++ outer)
                        ((List.range outer.size).toArray.map (· + bound.size)) value))
          found.modify (·.insert (index, bound) image)
          return image
        let result ← (mapAt inner outer composed arguments[2]!).run' {}
        set (← outside.get)
        return result
    else if head == ``RePPL.Ch.Syntax.Core.Phrase.call && arguments.size == 5 then
      if (← extent sources arguments[1]!).2.isSome then
        return mkAppN t0.getAppFn #[arguments[0]!, ← recurse arguments[1]!, arguments[2]!, arguments[3]!,
          ← recurse arguments[4]!]
    else if head == ``RePPL.Ch.Syntax.Core.Phrase.rankFix && arguments.size == 8 then
      if (← extent sources arguments[0]!).2.isSome then
        return mkAppN t0.getAppFn #[← recurse arguments[0]!, arguments[1]!, arguments[2]!,
          arguments[3]!, arguments[4]!, arguments[5]!, ← recurse arguments[6]!, ← recurse arguments[7]!]
    else if head == ``RePPL.Ch.Syntax.Core.Phrase.memRec && arguments.size == 8 then
      if (← extent sources arguments[0]!).2.isSome then
        return mkAppN t0.getAppFn #[← recurse arguments[0]!, arguments[1]!, arguments[2]!,
          arguments[3]!, arguments[4]!, arguments[5]!, arguments[6]!, ← recurse arguments[7]!]
    else if head == `RePPL.Ch.Meaning.Memo.Recursive.certifiedFetch && arguments.size == 5 then
      return ← recurse arguments[3]!
    else if head == `RePPL.Ch.Meaning.Memo.Recursive.fetchRank && arguments.size == 4 then
      return term
    else if (head == `RePPL.Ch.Meaning.FirstOrder.MemoCache.Keyed.lookupAt ||
        head == `RePPL.Ch.Meaning.FirstOrder.MemoCache.Keyed.overlayAt) && arguments.size == 6 then
      if (← extent sources arguments[0]!).2.isSome then
        return mkAppN t0.getAppFn #[← recurse arguments[0]!, arguments[1]!, arguments[2]!,
          arguments[3]!, ← recurse arguments[4]!, ← recurse arguments[5]!]
    else if (head == `RePPL.Ch.Meaning.FirstOrder.MemoCache.lookupAt ||
        head == `RePPL.Ch.Meaning.FirstOrder.MemoCache.appendAt ||
        head == `RePPL.Ch.Meaning.FirstOrder.MemoCache.overlayAt) && arguments.size == 4 then
      if (← extent sources arguments[0]!).2.isSome then
        return mkAppN t0.getAppFn #[← recurse arguments[0]!, arguments[1]!,
          ← recurse arguments[2]!, ← recurse arguments[3]!]
    else if head == ``RePPL.Ch.Syntax.Binding.Assignment.cons && arguments.size == 5 then
      if (← extent sources arguments[0]!).2.isSome then
        return mkAppN t0.getAppFn #[← recurse arguments[0]!, arguments[1]!,
          arguments[2]!, ← recurse arguments[3]!, ← recurse arguments[4]!]
    else if head == ``RePPL.Ch.Syntax.Binding.Assignment.base && arguments.size == 3 then
      if (← extent sources arguments[0]!).2.isSome then
        return mkAppN t0.getAppFn #[← recurse arguments[0]!, arguments[1]!,
          ← recurse arguments[2]!]
    else if head != ``RePPL.Ch.Syntax.Core.Phrase.var then
      if let some kinds ← phraseCtorSpec? head then
        if arguments.size == kinds.size then
          let (_, some _) ← extent sources arguments[0]! | return term
          let mut out := #[]
          for i in [0:arguments.size] do
            let arg := arguments[i]!
            match (kinds[i]! : FastArgKind) with
            | .ctx =>
                let (types, some offset) ← extent sources arg | return term
                out := out.push (literalContext (types.extract 0 offset ++ targets))
            | .phrase => out := out.push (← recurse arg)
            | .prop | .other => out := out.push arg
          return mkAppN t0.getAppFn out
      else if head == ``RePPL.Ch.Syntax.Core.Phrase.weaken && arguments.size == 4 then
        let (types, some offset) ← extent sources arguments[0]! | return term
        return mkApp4 t0.getAppFn (literalContext (types.extract 0 offset ++ targets))
          arguments[1]! arguments[2]! (← recurse arguments[3]!)
      else if head == ``RePPL.Ch.Syntax.Core.Phrase.memRec && arguments.size == 8 then
        let (types, some offset) ← extent sources arguments[0]! | return term
        return mkAppN t0.getAppFn #[literalContext (types.extract 0 offset ++ targets),
          arguments[1]!, arguments[2]!, arguments[3]!, arguments[4]!, arguments[5]!, arguments[6]!,
          ← recurse arguments[7]!]
      else if head == ``RePPL.Ch.Syntax.Core.Phrase.rankFix && arguments.size == 9 then
        let (types, some offset) ← extent sources arguments[0]! | return term
        return mkAppN t0.getAppFn #[literalContext (types.extract 0 offset ++ targets),
          arguments[1]!, arguments[2]!, arguments[3]!, arguments[4]!, arguments[5]!, arguments[6]!,
          ← recurse arguments[7]!, ← recurse arguments[8]!]
      else if head == ``RePPL.Ch.Syntax.Core.Phrase.call && arguments.size == 5 then
        let (types, some offset) ← extent sources arguments[1]! | return term
        return mkApp5 t0.getAppFn arguments[0]! (literalContext (types.extract 0 offset ++ targets))
          arguments[2]! arguments[3]! (← recurse arguments[4]!)
      else if head == ``RePPL.Ch.Syntax.Binding.Assignment.cons && arguments.size == 5 then
        let (types, some offset) ← extent sources arguments[0]! | return term
        return mkApp5 t0.getAppFn (literalContext (types.extract 0 offset ++ targets))
          arguments[1]! arguments[2]! (← recurse arguments[3]!) (← recurse arguments[4]!)
      else if head == ``RePPL.Ch.Syntax.Binding.Assignment.base && arguments.size == 3 then
        let (types, some offset) ← extent sources arguments[0]! | return term
        return mkApp3 t0.getAppFn (literalContext (types.extract 0 offset ++ targets))
          arguments[1]! (← recurse arguments[2]!)
      else if (`RePPL.Ch.Syntax.Core.Val).isPrefixOf head || (`RePPL.Ch.Syntax.Core.Code).isPrefixOf head then
        if (← getReducibilityStatus head) == .reducible then
          if let some unfolded ← unfoldDefinition? t0 then
            return ← recurse (← whnfCore unfolded)
  let type ← whnf (← inferType term)
  if isIndexType type then return term
  if isContextType type then
    let (types, some offset) ← extent sources term | return term
    return literalContext (types.extract 0 offset ++ targets)
  if type.isAppOfArity ``RePPL.Ch.Syntax.Core.Var 2 then
    let (types, some offset) ← extent sources (type.getArg! 0) | return term
    let index ← variableIndex term
    let mapped := types.extract 0 offset ++ targets
    if index < offset then return literalVariable mapped index
    match ← image (types.extract 0 offset) (index - offset) with
    | .position position => return literalVariable mapped position
    | .value _ => throwError "map: a variable goes to a value outside a variable phrase{indentExpr term}"
  let isPhrase := type.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2
  unless isPhrase || type.isAppOf ``RePPL.Ch.Syntax.Binding.Assignment do
    if let some (source, target, renames) ← mapContexts? type then
      let (mapTargets, some offset) ← extent sources target | return term
      let (mapSources, _) ← extent sources source
      let mapped := literalContext (mapTargets.extract 0 offset ++ targets)
      let (closed, extend) :=
        if renames then (``RePPL.Ch.Syntax.Binding.Renaming.empty, ``RePPL.Ch.Syntax.Binding.Renaming.extend)
        else (``RePPL.Ch.Syntax.Binding.Substitution.empty, ``RePPL.Ch.Syntax.Binding.Substitution.push)
      let mut result := mkApp (mkConst closed) mapped
      for index in (List.range mapSources.size).reverse do
        let image ← recurse (← imageAt renames term mapSources mapTargets index)
        result := mkAppN (mkConst extend)
          #[literalContext (mapSources.extract (index + 1)), mapped, mapSources[index]!, result, image]
      return result
  let term := t0
  if isPhrase then
    let (types, some offset) ← extent sources (type.getArg! 0) | return term
    if term.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
      let index ← variableIndex term.appArg!
      if offset ≤ index then
        if let .value value ← image (types.extract 0 offset) (index - offset) then return value
  let .const head _ := term.getAppFn | do
    unless isPhrase || type.isAppOf ``RePPL.Ch.Syntax.Binding.Assignment do return term
    let reduced ← evaluate term
    if reduced == term then throwError "map: the phrase has no head to map beneath{indentExpr term}"
    return ← recurse reduced
  let arguments := term.getAppArgs
  if head == ``RePPL.Ch.Syntax.Core.Phrase.weaken && arguments.size == 4 then
    if (← extent sources arguments[0]!).2.isSome then
      return mkAppN term.getAppFn
        #[← recurse arguments[0]!, arguments[1]!, arguments[2]!, ← recurse arguments[3]!]
  match (← getEnv).find? head with
  | some (.ctorInfo _) => return mkAppN term.getAppFn (← arguments.mapM recurse)
  | some (.recInfo _) =>
      let reduced ← evaluate term
      if reduced == term then throwError "map: the phrase does not reduce{indentExpr term}"
      recurse reduced
  | _ =>
      unless isPhrase || type.isAppOf ``RePPL.Ch.Syntax.Binding.Assignment do return term
      let reduced ← whnfCore term
      if reduced != term then return ← recurse reduced
      let some unfolded ← unfoldDefinition? term
        | throwError "map: the phrase has no head to map beneath{indentExpr term}"
      recurse (← whnfCore unfolded)

/-- A term renamed by syntax (`mapSyntax`), the source variable at each
position going to the target position `images` gives. -/
meta partial def renameSyntax (sources targets : Array Expr) (images : Array Nat) (term : Expr) : MetaM Expr :=
  (mapAt sources targets (fun bound index => pure (.position (images[index]! + bound.size))) term).run' {}

/-- A term substituted by syntax (`mapSyntax`), the source variable at each
position going to the value of the target context `values` gives, weakened
past the binders above it. -/
meta partial def substSyntax (sources targets values : Array Expr) (term : Expr) : MetaM Expr := do
  let found ← IO.mkRef (∅ : Std.HashMap (Nat × Array Expr) Expr)
  (mapAt sources targets (fun bound index => do
    if bound.isEmpty then return .value values[index]!
    if let some value := (← found.get)[(index, bound)]? then return .value value
    let raw := values[index]!.consumeMData
    let value ←
      if raw.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
        if let some pos := varDeBruijn? raw.appArg! then
          let mappedCtx := bound ++ targets
          pure (mkApp3 raw.getAppFn (literalContext mappedCtx) (raw.getArg! 1)
            (literalVariable mappedCtx (pos + bound.size)))
        else
          renameSyntax targets (bound ++ targets)
            ((List.range targets.size).toArray.map (· + bound.size)) values[index]!
      else
        renameSyntax targets (bound ++ targets)
          ((List.range targets.size).toArray.map (· + bound.size)) values[index]!
    found.modify (·.insert (index, bound) value)
    return .value value) term).run' {}

/-- A renamed or substituted phrase `p.rename ρ` or `p.subst σ` with the map
pushed into `p` by syntax (`mapSyntax`), the map read at each variable of
`p`'s context. `none` for any other term. -/
meta partial def pushMapAt? (term : Expr) : MetaM (Option Expr) := do
  let term := term.consumeMData
  let renames := term.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.rename 5
  unless renames || term.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.subst 5 do return none
  let arguments := term.getAppArgs
  let sources ← contextTypes arguments[0]!
  let targets ← contextTypes arguments[3]!
  let images ← mappedImages renames arguments[4]! sources targets true
  if renames then
    let positions ← images.mapM variableIndex
    return some (← renameSyntax sources targets positions arguments[2]!)
  return some (← substSyntax sources targets images arguments[2]!)

end

@[inherit_doc mapAt]
meta def mapSyntax (sources targets : Array Expr) (image : Array Expr → Nat → MetaM Image)
    (term : Expr) : MetaM Expr :=
  (mapAt sources targets image term).run' {}

meta initialize pushMapCache :
    RePPL.Meta.Invocation.Cache (IO.Ref (Lean.PersistentHashMap ExprStructEq (Option Expr))) ←
  RePPL.Meta.Invocation.Cache.new

@[inherit_doc pushMapAt?]
meta def pushMap? (term : Expr) : MetaM (Option Expr) := do
  if !term.hasExprMVar && !term.hasFVar && !term.hasLooseBVars && !term.hasLevelParam then
    let ref ← pushMapCache.current (IO.mkRef {})
    let key : ExprStructEq := ⟨term⟩
    if let some found := (← ref.get).find? key then
      return found
    let res ← pushMapAt? term
    ref.modify (·.insert key res)
    return res
  pushMapAt? term

/-- Whether a definition carries a memo `Hole` argument or is applied to a
context that does not extend the walk's base (including an empty context tail
when no context argument extends the base), as a helper stated over the context
beneath a binder it adds is. Such a head is no closed named code, and its
arguments cannot be strengthened apart from its body. -/
meta def opensOutside {α : Type} (current : Array Expr) (term : Expr) :
    StateRefT (Walk α) MetaM Bool := do
  let mut sawContext := false
  let mut sawExtending := false
  for argument in term.getAppArgs do
    let argType ← whnfR (← inferType argument)
    if argType.isAppOf `RePPL.Ch.Meaning.Memo.Translate.Hole then
      return true
    unless isContextType argType do continue
    sawContext := true
    let (types, offset) ← extent current argument
    if offset.isNone then
      if !types.isEmpty then return true
    else
      sawExtending := true
  return sawContext && !sawExtending

meta structure DropPlan where
  current : Array Expr
  drops : Array Bool
  kept : Array Expr
  keptContext : Expr
  newIndex : Array (Option Nat)

meta def DropPlan.ofDrops (current : Array Expr) (drops : Array Bool) : DropPlan := Id.run do
  let mut kept := #[]
  let mut newIndex := Array.mkEmpty current.size
  for i in [0:current.size] do
    if drops[i]! then
      newIndex := newIndex.push none
    else
      newIndex := newIndex.push (some kept.size)
      kept := kept.push current[i]!
  { current, drops, kept, keptContext := literalContext kept, newIndex }

meta def DropPlan.ofPosition (current : Array Expr) (position : Nat) : DropPlan :=
  DropPlan.ofDrops current (Array.ofFn (n := current.size) fun ⟨i, _⟩ => i == position)

meta def DropPlan.applyContext (plan : DropPlan) (types : Array Expr) (offset : Nat) : Expr :=
  if offset == 0 then plan.keptContext
  else literalContext (types.extract 0 offset ++ plan.kept)

meta partial def peelEta (e : Expr) : Expr :=
  let rec go (n : Nat) (cur : Expr) : Option Expr :=
    match cur.consumeMData with
    | .lam _ _ body _ => go (n + 1) body
    | body =>
        if n == 0 then none
        else if body.getAppFn.consumeMData.isLambda then
          let reduced := body.getAppFn.consumeMData.beta body.getAppArgs
          go n reduced
        else
          let args := body.getAppArgs
          if args.size >= n then
            let tail := args.extract (args.size - n) args.size
            let expected := (List.range n).toArray.map fun i => Expr.bvar (n - 1 - i)
            if tail == expected then
              let fn := mkAppN body.getAppFn (args.extract 0 (args.size - n))
              if !fn.hasLooseBVars then some fn else none
            else none
          else none
  let e0 := e.consumeMData
  if let some fn := go 0 e0 then peelEta fn
  else if e0.isApp && e0.getAppFn.consumeMData.isLambda then
    peelEta (e0.getAppFn.consumeMData.beta e0.getAppArgs)
  else e0

mutual

meta partial def definitelyMentionsPred (isBad : Nat → Bool) (depth : Nat) (term : Expr) : Bool :=
  let term := term.consumeMData
  match term.getAppFn with
  | .const name _ =>
      let args := term.getAppArgs
      if name == ``RePPL.Ch.Syntax.Core.Phrase.var && args.size == 3 then
        match varDeBruijn? args[2]! with
        | some idx => idx >= depth && isBad (idx - depth)
        | none => false
      else if name == ``RePPL.Ch.Syntax.Core.Val.var && args.size == 3 then
        match varDeBruijn? args[2]! with
        | some idx => idx >= depth && isBad (idx - depth)
        | none => false
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.ret ||
          name == ``RePPL.Ch.Syntax.Core.Code.ret) && args.size == 3 then
        definitelyMentionsPred isBad depth args[2]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.lam ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.tabulate ||
          name == ``RePPL.Ch.Syntax.Core.Val.lam) && args.size == 4 then
        definitelyMentionsPred isBad (depth + 1) args[3]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.lift ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.thunk ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.projectFirst ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.projectSecond ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.inl ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.inr ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.force ||
          name == ``RePPL.Ch.Syntax.Core.Code.force ||
          name == ``RePPL.Ch.Syntax.Core.Val.fst ||
          name == ``RePPL.Ch.Syntax.Core.Val.snd ||
          name == ``RePPL.Ch.Syntax.Core.Val.inl ||
          name == ``RePPL.Ch.Syntax.Core.Val.inr) && args.size == 4 then
        definitelyMentionsPred isBad depth args[3]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.promote ||
          name == ``RePPL.Ch.Syntax.Core.Code.promote) && args.size == 3 then
        definitelyMentionsPred isBad depth args[2]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.unary ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.roll ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.widen ||
          name == ``RePPL.Ch.Syntax.Core.Val.roll ||
          name == ``RePPL.Ch.Syntax.Core.Val.widen ||
          name == `RePPL.Ch.Surface.Derived.Declared.Term.inject) && args.size == 5 then
        definitelyMentionsPred isBad depth args[4]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.unroll ||
          name == ``RePPL.Ch.Syntax.Core.Val.unroll) && args.size == 7 then
        definitelyMentionsPred isBad depth args[5]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.reduce && args.size == 6 then
        definitelyMentionsPred isBad depth args[5]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.score && args.size == 2 then
        definitelyMentionsPred isBad depth args[1]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.prim && args.size == 3 then
        definitelyMentionsPred isBad depth args[2]!
      else if (name == ``RePPL.Ch.Syntax.Core.Val.natFloor ||
          name == ``RePPL.Ch.Syntax.Core.Val.natToReal) && args.size == 2 then
        definitelyMentionsPred isBad depth args[1]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.atomEq ||
          name == ``RePPL.Ch.Syntax.Core.Val.natAdd ||
          name == ``RePPL.Ch.Syntax.Core.Val.natSub ||
          name == ``RePPL.Ch.Syntax.Core.Val.natMul ||
          name == ``RePPL.Ch.Syntax.Core.Val.natLt ||
          name == ``RePPL.Ch.Syntax.Core.Val.natEq ||
          name == ``RePPL.Ch.Syntax.Core.Val.sub) && args.size == 3 then
        definitelyMentionsPred isBad depth args[1]! || definitelyMentionsPred isBad depth args[2]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.indexEq ||
          name == ``RePPL.Ch.Syntax.Core.Val.lt) && args.size == 4 then
        definitelyMentionsPred isBad depth args[2]! || definitelyMentionsPred isBad depth args[3]!
      else if name == `RePPL.Ch.Syntax.Core.Val.listCons && args.size == 4 then
        definitelyMentionsPred isBad depth args[2]! || definitelyMentionsPred isBad depth args[3]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.indexArith && args.size == 6 then
        definitelyMentionsPred isBad depth args[4]! || definitelyMentionsPred isBad depth args[5]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.pair ||
          name == ``RePPL.Ch.Syntax.Core.Val.pair ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.app ||
          name == ``RePPL.Ch.Syntax.Core.Val.app ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.tensorIndex ||
          name == ``RePPL.Ch.Syntax.Core.Phrase.argsCons) && args.size == 5 then
        definitelyMentionsPred isBad depth args[3]! || definitelyMentionsPred isBad depth args[4]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.binary ||
          name == ``RePPL.Ch.Syntax.Core.Val.add ||
          name == ``RePPL.Ch.Syntax.Core.Val.mul ||
          name == ``RePPL.Ch.Syntax.Core.Val.div) && args.size == 7 then
        definitelyMentionsPred isBad depth args[5]! || definitelyMentionsPred isBad depth args[6]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.ite ||
          name == ``RePPL.Ch.Syntax.Core.Val.ite) && args.size == 5 then
        definitelyMentionsPred isBad depth args[2]! || definitelyMentionsPred isBad depth args[3]! ||
          definitelyMentionsPred isBad depth args[4]!
      else if name == `RePPL.Ch.Syntax.Core.Val.listFold && args.size == 6 then
        definitelyMentionsPred isBad depth args[3]! || definitelyMentionsPred isBad depth args[4]! ||
          definitelyMentionsPred isBad depth args[5]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.fold && args.size == 9 then
        definitelyMentionsPred isBad depth args[6]! || definitelyMentionsPred isBad depth args[7]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.dotGeneral ||
          name == ``RePPL.Ch.Syntax.Core.Val.dotGeneral) && args.size == 10 then
        definitelyMentionsPred isBad depth args[8]! || definitelyMentionsPred isBad depth args[9]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.scatterAdd ||
          name == ``RePPL.Ch.Syntax.Core.Val.scatterAdd) && args.size == 8 then
        definitelyMentionsPred isBad depth args[5]! || definitelyMentionsPred isBad depth args[6]! ||
          definitelyMentionsPred isBad depth args[7]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.instantiate && args.size == 5 then
        definitelyMentionsPred isBad (depth + 1) args[3]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.bind && args.size == 7 then
        definitelyMentionsPred isBad depth args[5]! || definitelyMentionsPred isBad (depth + 1) args[6]!
      else if name == ``RePPL.Ch.Syntax.Core.Code.bind && args.size == 5 then
        definitelyMentionsPred isBad depth args[3]! || definitelyMentionsPred isBad (depth + 1) args[4]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.valueSumCases ||
          name == ``RePPL.Ch.Syntax.Core.Val.sumCases) && args.size == 7 then
        definitelyMentionsPred isBad depth args[4]! || definitelyMentionsPred isBad (depth + 1) args[5]! ||
          definitelyMentionsPred isBad (depth + 1) args[6]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.vmap && args.size == 7 then
        definitelyMentionsPred isBad depth args[5]! || definitelyMentionsPred isBad (depth + 1) args[6]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.sumCases ||
          name == ``RePPL.Ch.Syntax.Core.Code.sumCases) && args.size == 8 then
        definitelyMentionsPred isBad depth args[5]! || definitelyMentionsPred isBad (depth + 1) args[6]! ||
          definitelyMentionsPred isBad (depth + 1) args[7]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.foldM && args.size == 7 then
        definitelyMentionsPred isBad depth args[4]! || definitelyMentionsPred isBad (depth + 2) args[5]! ||
          definitelyMentionsPred isBad depth args[6]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.fix ||
          name == ``RePPL.Ch.Syntax.Core.Code.fix) && args.size == 5 then
        definitelyMentionsPred isBad depth args[3]! || definitelyMentionsPred isBad (depth + 2) args[4]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.memRec ||
          name == ``RePPL.Ch.Syntax.Core.Code.memRec) && args.size == 8 then
        definitelyMentionsPred isBad (depth + 2) args[7]!
      else if (name == ``RePPL.Ch.Syntax.Core.Phrase.rankFix ||
          name == ``RePPL.Ch.Syntax.Core.Code.rankFix) && args.size == 9 then
        definitelyMentionsPred isBad depth args[7]! || definitelyMentionsPred isBad (depth + 2) args[8]!
      else if (name == `RePPL.Ch.Meaning.FirstOrder.MemoCache.Keyed.lookupAt ||
          name == `RePPL.Ch.Meaning.FirstOrder.MemoCache.Keyed.overlayAt) && args.size == 6 then
        definitelyMentionsPred isBad depth args[4]! || definitelyMentionsPred isBad depth args[5]!
      else if (name == `RePPL.Ch.Meaning.FirstOrder.MemoCache.lookupAt ||
          name == `RePPL.Ch.Meaning.FirstOrder.MemoCache.appendAt ||
          name == `RePPL.Ch.Meaning.FirstOrder.MemoCache.overlayAt) && args.size == 4 then
        definitelyMentionsPred isBad depth args[2]! || definitelyMentionsPred isBad depth args[3]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.call && args.size == 5 then
        let rec mentionsAssign : Expr → Bool
          | e =>
              let e := e.consumeMData
              if e.isAppOfArity ``RePPL.Ch.Syntax.Binding.Assignment.cons 5 then
                definitelyMentionsPred isBad depth (e.getArg! 3) || mentionsAssign (e.getArg! 4)
              else false
        mentionsAssign args[4]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.weaken && args.size == 4 then
        definitelyMentionsPred (fun j => j + 1 >= depth && isBad (j + 1 - depth)) 0 args[3]!
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.rename && args.size == 5 then
        let tgtBad := fun j => j >= depth && isBad (j - depth)
        match peelRenPred tgtBad args[4]! with
        | some srcBad => definitelyMentionsPred srcBad 0 args[2]!
        | none => false
      else if name == ``RePPL.Ch.Syntax.Core.Phrase.subst && args.size == 5 then
        let tgtBad := fun j => j >= depth && isBad (j - depth)
        match peelSubstPred tgtBad args[4]! with
        | some srcBad => definitelyMentionsPred srcBad 0 args[2]!
        | none => false
      else if name == `RePPL.Ch.Meaning.Memo.Translate.seq && args.size == 8 then
        let isBadNext := fun i =>
          if i == 0 then depth == 0 && isBad 0
          else if i == 1 then false
          else i - 1 >= depth && isBad (i - 1 - depth)
        definitelyMentionsPred isBad depth args[6]! || definitelyMentionsPred isBadNext 0 args[7]!
      else if name == `RePPL.Ch.Meaning.Memo.Translate.keep && args.size == 5 then
        definitelyMentionsPred (fun k => k + 1 >= depth && isBad (k + 1 - depth)) 0 args[4]!
      else if name == `RePPL.Ch.Meaning.Memo.Translate.callRankAgain && args.size == 6 then
        (depth == 0 && isBad 0) ||
        (varDeBruijn? args[4]!).map (fun k => k + 1 >= depth && isBad (k + 1 - depth)) == some true ||
          definitelyMentionsPred (fun k => k + 1 >= depth && isBad (k + 1 - depth)) 0 args[5]!
      else if name == `RePPL.Ch.Meaning.Memo.Translate.project && args.size == 5 then
        definitelyMentionsPred isBad (depth + 1) args[4]!
      else if (name == `RePPL.Ch.Meaning.Memo.Translate.readCode && args.size == 9) ||
          (name == `RePPL.Ch.Meaning.Memo.Translate.readCodeWith && args.size == 10) then
        (depth == 0 && isBad 0) ||
        definitelyMentionsPred (fun k => k + 1 >= depth && isBad (k + 1 - depth)) 0 args.back!
      else if name == `RePPL.Ch.Meaning.Memo.Translate.heldCode && args.size == 5 then
        (depth == 0 && isBad 0) ||
        definitelyMentionsPred (fun k => k + 1 >= depth && isBad (k + 1 - depth)) 0 args[4]!
      else
        false
  | _ => false

meta partial def peelRenPred (tgtBad : Nat → Bool) (renExpr : Expr) : Option (Nat → Bool) := do
  let r := peelEta renExpr
  let fn := r.getAppFn
  let args := r.getAppArgs
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Renaming.empty && args.size == 1 then
    return fun _ => false
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Renaming.id && args.size == 1 then
    return tgtBad
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Renaming.weaken && args.size == 2 then
    return fun i => tgtBad (i + 1)
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Renaming.lift && args.size == 4 then
    let innerBad ← peelRenPred (fun j => tgtBad (j + 1)) args[3]!
    return fun i => if i == 0 then tgtBad 0 else innerBad (i - 1)
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Renaming.skip && args.size == 4 then
    return ← peelRenPred (fun j => tgtBad (j + 1)) args[3]!
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Renaming.extend && args.size == 5 then
    let restBad ← peelRenPred tgtBad args[3]!
    let vIdx ← varDeBruijn? args[4]!
    return fun i => if i == 0 then tgtBad vIdx else restBad (i - 1)
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Renaming.comp && args.size == 5 then
    let secondBad ← peelRenPred tgtBad args[4]!
    return ← peelRenPred secondBad args[3]!
  if fn.isConstOf `RePPL.Ch.Meaning.Memo.Translate.swapTop && args.size == 3 then
    return fun i => if i == 0 then tgtBad 1 else if i == 1 then tgtBad 0 else tgtBad i
  none

meta partial def peelSubstPred (tgtBad : Nat → Bool) (subExpr : Expr) : Option (Nat → Bool) := do
  let s := peelEta subExpr
  let fn := s.getAppFn
  let args := s.getAppArgs
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.empty && args.size == 1 then
    return fun _ => false
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.id && args.size == 1 then
    return tgtBad
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.ofRenaming && args.size == 3 then
    return ← peelRenPred tgtBad args[2]!
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.push && args.size == 5 then
    let tailBad ← peelSubstPred tgtBad args[3]!
    let headBad := definitelyMentionsPred tgtBad 0 args[4]!
    return fun i => if i == 0 then headBad else tailBad (i - 1)
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.lift && args.size == 4 then
    let innerBad ← peelSubstPred (fun j => tgtBad (j + 1)) args[3]!
    return fun i => if i == 0 then tgtBad 0 else innerBad (i - 1)
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.single && args.size == 3 then
    let headBad := definitelyMentionsPred tgtBad 0 args[2]!
    return fun i => if i == 0 then headBad else tgtBad (i - 1)
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.replaceHead && args.size == 4 then
    let headBad := definitelyMentionsPred tgtBad 0 args[3]!
    return fun i => if i == 0 then headBad else tgtBad i
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.comp && args.size == 5 then
    let secondBad ← peelSubstPred tgtBad args[4]!
    return ← peelSubstPred secondBad args[3]!
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.rename && args.size == 5 then
    let renBad ← peelRenPred tgtBad args[4]!
    return ← peelSubstPred renBad args[3]!
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Substitution.preRename && args.size == 5 then
    let subBad ← peelSubstPred tgtBad args[4]!
    return ← peelRenPred subBad args[3]!
  if fn.isConstOf `RePPL.Ch.Meaning.Memo.Translate.unpair && args.size == 3 then
    return fun i => if i < 2 then tgtBad 0 else tgtBad i
  if fn.isConstOf `RePPL.Ch.Meaning.Memo.Translate.rankUnpair && args.size == 4 then
    return fun i => if i < 2 then tgtBad 0 else if i == 2 then tgtBad 1 else tgtBad i
  if fn.isConstOf `RePPL.Ch.Meaning.Memo.Translate.foldSubst && args.size == 4 then
    return fun i => if i == 0 then tgtBad 1 else if i == 1 then tgtBad 0 else if i == 2 then tgtBad 1 else tgtBad i
  if fn.isConstOf `RePPL.Ch.Meaning.Memo.Translate.drawSubst && args.size == 7 then
    let d ← holeDepth? args[5]!
    let headBad := definitelyMentionsPred (fun j => tgtBad (j + 2)) 0 args[6]!
    return fun i => if i == 0 then headBad else tgtBad (i + d + 1)
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Assignment.substitution && args.size == 3 then
    return ← peelAssignPred tgtBad args[2]!
  none

meta partial def peelAssignPred (tgtBad : Nat → Bool) (assignExpr : Expr) : Option (Nat → Bool) := do
  let a := peelEta assignExpr
  let fn := a.getAppFn
  let args := a.getAppArgs
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Assignment.nil && args.size == 1 then
    return fun _ => false
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Assignment.id && args.size == 1 then
    return tgtBad
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Assignment.cons && args.size == 5 then
    let tailBad ← peelAssignPred tgtBad args[4]!
    let headBad := definitelyMentionsPred tgtBad 0 args[3]!
    return fun i => if i == 0 then headBad else tailBad (i - 1)
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Assignment.base && args.size == 3 then
    return ← peelSubstPred tgtBad args[2]!
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Assignment.subst && args.size == 5 then
    let afterBad ← peelSubstPred tgtBad args[4]!
    return ← peelAssignPred afterBad args[3]!
  if fn.isConstOf ``RePPL.Ch.Syntax.Binding.Assignment.rename && args.size == 5 then
    let renBad ← peelRenPred tgtBad args[4]!
    return ← peelAssignPred renBad args[3]!
  none

end

meta def definitelyMentionsAny (badVars : Array Bool) (depth : Nat) (term : Expr) : Bool :=
  definitelyMentionsPred (fun i => badVars[i]? == some true) depth term

mutual

/-- A term beneath a phrase strengthened past the variables marked in `plan.drops`
in `plan.current`. -/
meta partial def strengthenAt (plan : DropPlan) (term : Expr)
    (inImage : Bool := false) : StateRefT (Walk (Option Expr)) MetaM (Option Expr) := do
  let key : ExprStructEq × Bool := (⟨term⟩, inImage)
  if let some found := (← get).results.find? key then return found
  let result ← strengthenNode plan term inImage
  modify fun walk => { walk with results := walk.results.insert key result }
  return result

/-- `strengthenAt` at a term the walk has not met. In a walk that pushes, a
substitution or a renaming of a phrase that is not a constant, as written or as
the recursor a reduction left (`walkRead?`), is pushed into the phrase by
syntax (`pushMap?`) and the result strengthened, so the result holds a map only
around named code, as a call of it, and no named code is opened. -/
meta partial def strengthenNode (plan : DropPlan) (term : Expr)
    (inImage : Bool) : StateRefT (Walk (Option Expr)) MetaM (Option Expr) := do
  let t0 := term.consumeMData
  if t0.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
    let arguments := t0.getAppArgs
    let (types, some offset) ← extent plan.current arguments[0]!
      | return some term
    let index ← variableIndex arguments[2]!
    let targetIndex ←
      if index < offset then pure index
      else
        match plan.newIndex[index - offset]! with
        | some mapped => pure (offset + mapped)
        | none =>
            if inImage then
              throwError "strengthen: the dropped variable sits beneath a head that may not read it"
            return none
    let keptTypes := types.extract 0 offset ++ plan.kept
    return some (mkApp3 t0.getAppFn (literalContext keptTypes) arguments[1]!
      (literalVariable keptTypes targetIndex))
  if let some head := t0.getAppFn.constName? then
    if head != ``RePPL.Ch.Syntax.Core.Phrase.var then
      if let some kinds ← phraseCtorSpec? head then
        let arguments := t0.getAppArgs
        if arguments.size == kinds.size then
          let (_, some _) ← extent plan.current arguments[0]! | return some term
          let mut out := #[]
          for i in [0:arguments.size] do
            let arg := arguments[i]!
            match (kinds[i]! : FastArgKind) with
            | .ctx =>
                let (types, some offset) ← extent plan.current arg | return some term
                out := out.push (plan.applyContext types offset)
            | .phrase =>
                let some arg' ← strengthenAt plan arg inImage | return none
                out := out.push arg'
            | .prop | .other => out := out.push arg
          return some (mkAppN t0.getAppFn out)
  let type ← whnfR (← inferType term)
  if isIndexType type then return some term
  if isContextType type then
    let (types, some offset) ← extent plan.current term | return some term
    return some (plan.applyContext types offset)
  let isVariable := type.isAppOfArity ``RePPL.Ch.Syntax.Core.Var 2
  if isVariable then
    let (types, some offset) ← extent plan.current (type.getArg! 0)
      | throwError "strengthen: the variable's context does not extend the phrase's"
    let index ← variableIndex term
    let targetIndex ←
      if index < offset then pure index
      else
        match plan.newIndex[index - offset]! with
        | some mapped => pure (offset + mapped)
        | none =>
            if inImage then
              throwError "strengthen: the dropped variable sits beneath a head that may not read it"
            return none
    return some (literalVariable (types.extract 0 offset ++ plan.kept) targetIndex)
  if let some (source, target) ← substitutionContexts? type then
    let (targets, some offset) ← extent plan.current target | return some term
    let (sources, _) ← extent plan.current source
    let erased := plan.applyContext targets offset
    let rawImages ← mappedImages false term sources targets true
    let mut result := mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.empty) erased
    for index in (List.range sources.size).reverse do
      let some image ← strengthenAt plan rawImages[index]! true
        | throwError "strengthen: a substitution image names the dropped variable"
      result := mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.push)
        #[literalContext (sources.extract (index + 1)), erased, sources[index]!, result, image]
    return some result
  let type ←
    if type.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 then pure type
    else if type.isAppOfArity ``RePPL.Ch.Syntax.Core.Val 2 then
      pure (mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Phrase) (type.getArg! 0)
        (mkApp (mkConst ``RePPL.Ch.Syntax.Core.Judgment.val) (type.getArg! 1)))
    else if type.isAppOfArity ``RePPL.Ch.Syntax.Core.Code 3 then
      pure (mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Phrase) (type.getArg! 0)
        (mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Judgment.code) (type.getArg! 1) (type.getArg! 2)))
    else whnf type
  unless type.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do return some term
  let (targetsExt, some targetOffset) ← extent plan.current (type.getArg! 0)
    | return some term
  let term := term.consumeMData.headBeta
  let pushes := (← get).pushes
  let term ← if pushes && term.getAppFn.isConstOf ``RePPL.Ch.Syntax.Core.Phrase.rec then
      pure ((← walkRead? term).getD term)
    else pure term
  unless term.getAppFn.isConst do
    let reduced ← evaluate term
    if reduced == term then
      throwError "strengthen: the phrase has no head{indentExpr term}"
    return ← strengthenAt plan reduced inImage
  let head := term.getAppFn.constName!
  let info? := (← getEnv).find? head
  if let some (.recInfo _) := info? then
    let reduced ← reduce term
    if reduced == term then return none
    return ← strengthenAt plan reduced inImage
  if term.getAppNumArgs == 5 &&
      (head == ``RePPL.Ch.Syntax.Core.Phrase.rename || head == ``RePPL.Ch.Syntax.Core.Phrase.subst) then
    let tArgs := term.getAppArgs
    let tgtBad : Nat → Bool := fun i => i >= targetOffset && (plan.drops[i - targetOffset]? == some true)
    let skip? :=
      if head == ``RePPL.Ch.Syntax.Core.Phrase.subst then
        (peelSubstPred tgtBad tArgs[4]!).map fun srcBad => definitelyMentionsPred srcBad 0 tArgs[2]!
      else
        (peelRenPred tgtBad tArgs[4]!).map fun srcBad => definitelyMentionsPred srcBad 0 tArgs[2]!
    if skip? == some true then
      return none
    if pushes && !(← isClosedNamedPhrase tArgs[2]!) then
      if let some pushed ← try pushMap? term catch _ => pure none then
        unless pushed == term do
          return ← strengthenAt plan pushed inImage
    let mapped? ←
      if head == ``RePPL.Ch.Syntax.Core.Phrase.rename then
        strengthenMappedAt plan term.getAppFn tArgs[0]!
          tArgs[1]! tArgs[2]! tArgs[3]! tArgs[4]! true inImage
          (targetsExt? := some (targetsExt, targetOffset))
      else if let some under := Under.read? term then
        let ext? := if under.target == type.getArg! 0 then some (targetsExt, targetOffset) else none
        strengthenMappedAt plan (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst)
          under.source under.judgment under.body under.target under.environment false inImage
          (targetsExt? := ext?)
      else
        pure none
    if let some mapped := mapped? then
      return mapped
  let reads := info? matches some (.ctorInfo _) ||
    (← getReducibilityStatus head) == .reducible
  if head == ``RePPL.Ch.Syntax.Core.Phrase.weaken && term.getAppNumArgs == 4 then
    let arguments := term.getAppArgs
    if targetOffset > 0 then
      let some ctx' ← strengthenAt plan arguments[0]! inImage | return none
      let some phrase ← strengthenAt plan arguments[3]! inImage | return none
      return some (mkAppN term.getAppFn #[ctx', arguments[1]!, arguments[2]!, phrase])
    let inner := plan.current.extract 1
    let innerDrops := plan.drops.extract 1
    let anyInnerDrop := innerDrops.any id
    let (phrase, innerCtx) ←
      if !anyInnerDrop then
        pure (arguments[3]!, literalContext inner)
      else
        let innerPlan := DropPlan.ofDrops inner innerDrops
        let some next ← (strengthenAt innerPlan arguments[3]! inImage).run' { pushes }
          | return none
        pure (next, innerPlan.keptContext)
    if plan.drops[0]! then return some phrase
    return some (mkAppN term.getAppFn #[innerCtx, arguments[1]!, arguments[2]!, phrase])
  if let some under := Under.read? term then
    let ext? := if under.target == type.getArg! 0 then some (targetsExt, targetOffset) else none
    if let some mapped ← strengthenMappedAt plan (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst)
        under.source under.judgment under.body under.target under.environment false inImage
        (targetsExt? := ext?) then
      return mapped
  if head == ``RePPL.Ch.Syntax.Core.Phrase.rankFix && term.getAppNumArgs == 9 then
    let args := term.getAppArgs
    let some ctx' ← strengthenAt plan args[0]! inImage | return none
    let some init' ← strengthenAt plan args[7]! inImage | return none
    let some body' ← strengthenAt plan args[8]! inImage | return none
    return some (mkAppN term.getAppFn
      #[ctx', args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, init', body'])
  if head == ``RePPL.Ch.Syntax.Core.Phrase.memRec && term.getAppNumArgs == 8 then
    let args := term.getAppArgs
    let some ctx' ← strengthenAt plan args[0]! inImage | return none
    let some body' ← strengthenAt plan args[7]! inImage | return none
    return some (mkAppN term.getAppFn #[ctx', args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, body'])
  if head == `RePPL.Ch.Meaning.Memo.Recursive.certifiedFetch && term.getAppNumArgs == 5 then
    return ← strengthenAt plan (term.getAppArgs[3]!) inImage
  if info? matches some (.defnInfo _) then
    if ← opensOutside plan.current term then
      let some unfolded ← unfoldDefinition? term | return none
      return ← strengthenAt plan (← whnfCore unfolded) inImage
  unless reads do
    if term.getAppArgs.isEmpty then return none
  let mut arguments := #[]
  let mut changed := false
  for argument in term.getAppArgs do
    let argType ← whnfR (← inferType argument)
    if ← Meta.isProp argType then
      arguments := arguments.push argument
    else if !reads && argType.isAppOf `RePPL.Ch.Meaning.Memo.Translate.Hole then
      return none
    else
      let some argument' ← strengthenAt plan argument (inImage || !reads)
        | return none
      if argument' != argument then
        changed := true
      arguments := arguments.push argument'
  if !reads && !changed && plan.drops.any id then
    return none
  let rebuilt := mkAppN term.getAppFn arguments
  if !reads && plan.drops.any id then
    let rebuiltType ← try whnfR (← inferType rebuilt) catch _ => return none
    let rebuiltCtx? ←
      if rebuiltType.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 ||
          rebuiltType.isAppOfArity ``RePPL.Ch.Syntax.Core.Val 2 ||
          rebuiltType.isAppOfArity ``RePPL.Ch.Syntax.Core.Code 3 then
        pure (some (rebuiltType.getArg! 0))
      else
        let unfolded ← try whnf rebuiltType catch _ => return none
        if unfolded.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 then
          pure (some (unfolded.getArg! 0))
        else pure none
    let some rebuiltCtx := rebuiltCtx? | return none
    let rebuiltTypes ← try contextTypes rebuiltCtx catch _ => return none
    unless rebuiltTypes.size == targetOffset + plan.kept.size do
      return none
  return some rebuilt

/-- `p` under a substitution, or `p.rename ρ`, strengthened past the variables in
`plan.drops`, when its target extends `plan.current`. -/
meta partial def strengthenMappedAt (plan : DropPlan) (head : Expr)
    (source judgment body target map : Expr) (renames inImage : Bool)
    (targetsExt? : Option (Array Expr × Nat) := none) :
    StateRefT (Walk (Option Expr)) MetaM (Option (Option Expr)) := do
  let (targets, some offset) ← match targetsExt? with
      | some (targets, offset) => pure (targets, some offset)
      | none => extent plan.current target
    | return none
  let (sources, _) ← extent plan.current source
  let mut sourceDrops := Array.replicate sources.size false
  let mut hasDrops := false
  let mut kept : Array Expr := #[]
  let mut images : Array Expr := #[]
  let mut compoundDrop := false
  let closedBody ← isClosedNamedPhrase body
  let pushes := (← get).pushes
  let rawImages ← mappedImages renames map sources targets true
  for index in [0:sources.size] do
    let image := rawImages[index]!
    let named? :=
      if renames then some image
      else if image.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then some image.appArg!
      else none
    if let some named := named? then
      let varIdx ← variableIndex named
      if varIdx ≥ offset && plan.drops[varIdx - offset]! then
        sourceDrops := sourceDrops.set! index true
        hasDrops := true
        continue
    let image? ← try strengthenAt plan image (!renames) catch _ => pure none
    match image? with
    | some image =>
        kept := kept.push sources[index]!
        images := images.push image
    | none =>
        if renames then
          throwError "strengthen: a map's image names the dropped variable"
        if !pushes && closedBody then
          throwError "strengthen: a map's image names the dropped variable"
        compoundDrop := true
        sourceDrops := sourceDrops.set! index true
        hasDrops := true
  let erased := plan.applyContext targets offset
  let (closed, extend) :=
    if renames then (``RePPL.Ch.Syntax.Binding.Renaming.empty, ``RePPL.Ch.Syntax.Binding.Renaming.extend)
    else (``RePPL.Ch.Syntax.Binding.Substitution.empty, ``RePPL.Ch.Syntax.Binding.Substitution.push)
  let buildMap (keptTypes keptImages : Array Expr) : Expr := Id.run do
    let mut out := mkApp (mkConst closed) erased
    for index in (List.range keptTypes.size).reverse do
      out := mkAppN (mkConst extend)
        #[literalContext (keptTypes.extract (index + 1)), erased, keptTypes[index]!, out, keptImages[index]!]
    out
  if !hasDrops then
    return some (some (mkAppN head #[literalContext kept, judgment, body, erased, buildMap kept images]))
  if closedBody then
    if compoundDrop then
      if pushes then return none
      throwError "strengthen: a map's image names the dropped variable"
    return some none
  if definitelyMentionsAny sourceDrops 0 body then
    return some none
  let bodyPlan := DropPlan.ofDrops sources sourceDrops
  let some phrase ← (strengthenAt bodyPlan body inImage).run' { pushes }
    | if compoundDrop then
        if pushes then return none
        throwError "strengthen: a map's image names the dropped variable"
      else
        return some none
  return some (some (mkAppN head #[bodyPlan.keptContext, judgment, phrase, erased, buildMap kept images]))

end

@[inherit_doc strengthenAt]
meta def strengthenSyntax (current : Array Expr) (position : Nat) (term : Expr)
    (inImage : Bool := false) (pushes : Bool := false) : MetaM (Option Expr) :=
  (strengthenAt (DropPlan.ofPosition current position) term inImage).run' { pushes }

@[inherit_doc strengthenMappedAt]
meta def strengthenMapped (current : Array Expr) (position : Nat) (head : Expr)
    (source judgment body target map : Expr) (renames inImage : Bool) :
    MetaM (Option (Option Expr)) :=
  (strengthenMappedAt (DropPlan.ofPosition current position) head source judgment body target map renames inImage).run' {}

/-- A phrase written as constructors by syntax: its definitions unfolded and
its maps pushed in (`renameSyntax` at the identity), with the named codes it
calls kept. -/
meta def literalSyntax (phrase : Expr) : MetaM Expr := do
  let types ← contextTypes ((← whnfR (← inferType phrase)).getArg! 0)
  renameSyntax types types (List.range types.size).toArray phrase

/-- A named call opened by syntax: a phrase under a substitution, or a call,
whose body is a definition, as the definition's phrase with the substitution's
images substituted by syntax (`substSyntax`). Any other term is kept. -/
meta def openCall (term : Expr) : MetaM Expr := do
  let some under := Under.read? term.consumeMData | return term
  let mut source := under.source
  let target := under.target
  let mut body := under.body
  let mut env := under.environment
  while true do
    let some inner := Under.read? body.consumeMData | break
    env := mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.comp)
      #[inner.source, inner.target, target, inner.environment, env]
    source := inner.source
    body := inner.body
  let .const headName _ := body.consumeMData.getAppFn | return term
  if headName == ``RePPL.Ch.Syntax.Core.Phrase.rename ||
      headName == ``RePPL.Ch.Syntax.Core.Phrase.weaken ||
      headName == ``RePPL.Ch.Syntax.Core.Phrase.walk then
    return term
  let some unfolded ← unfoldDefinition? body.consumeMData | return term
  let sources ← contextTypes source
  let targets ← contextTypes target
  substSyntax sources targets (← mappedImages false env sources targets true) unfolded

/-- The source and target contexts of a thinning. -/
meta def thinContexts (thin : Expr) : MetaM (Expr × Expr) := do
  let type ← whnfR (← inferType thin)
  unless type.isAppOfArity ``RePPL.Ch.Syntax.Binding.Drops.Thin 2 do
    throwError "strengthen: not a thinning{indentExpr type}"
  return (type.getArg! 0, type.getArg! 1)

/-- A thinning as a constructor, by evaluation. -/
meta def thinStep (thin : Expr) : MetaM Expr := whnfD thin

meta def tyConst : Expr := mkConst ``RePPL.Ch.Syntax.Type.Ty

meta def consContext (bound rest : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) tyConst bound rest

meta def emptyContext : Expr := mkApp (mkConst ``List.nil [Level.zero]) tyConst

/-- A thinning as its constructors over literal contexts, by evaluation. -/
meta partial def literalThin (thin : Expr) : MetaM Expr := do
  let step ← thinStep thin
  let arguments := step.getAppArgs
  if step.isAppOfArity ``RePPL.Ch.Syntax.Binding.Drops.Thin.refl 1 then
    return mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.refl)
      (literalContext (← contextTypes arguments[0]!))
  unless arguments.size == 4 do throwError "strengthen: the thinning is not a constructor{indentExpr step}"
  return mkAppN step.getAppFn #[literalContext (← contextTypes arguments[0]!),
    literalContext (← contextTypes arguments[1]!), arguments[2]!, ← literalThin arguments[3]!]

/-- The proof that a thinning built of `refl` and `keep` erases nothing. -/
meta partial def identProof? (thin : Expr) : MetaM (Option Expr) := do
  if thin.isAppOfArity ``RePPL.Ch.Syntax.Binding.Drops.Thin.refl 1 then
    return some (mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Ident.refl) thin.appArg!)
  if thin.isAppOfArity ``RePPL.Ch.Syntax.Binding.Drops.Thin.keep 4 then
    let arguments := thin.getAppArgs
    unless arguments[0]! == arguments[1]! do return none
    let some inner ← identProof? arguments[3]! | return none
    return some (mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Ident.keep)
      #[arguments[0]!, arguments[2]!, arguments[3]!, inner])
  return none

/-- A thinning beneath the binders `bounds`, innermost last. -/
meta def keepUnder (thin source target : Expr) (bounds : List Expr) : Expr × Expr × Expr :=
  bounds.foldr (fun bound (thin, source, target) =>
      (mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.keep) #[source, target, bound, thin],
        consContext bound source, consContext bound target))
    (thin, source, target)

/-- Where a thinning sends a variable, with its `VarDrops` proof; `none` when
it erases the variable. -/
meta partial def thinVariable (thin position : Expr) : MetaM (Option (Expr × Expr)) := do
  let (source, _) ← thinContexts thin
  let ty := (← whnfR (← inferType position)).getArg! 1
  let step ← thinStep thin
  let position ← whnfD position
  if step.isAppOfArity ``RePPL.Ch.Syntax.Binding.Drops.Thin.refl 1 then
    return some (position, mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.VarDrops.refl) #[source, ty, position])
  let arguments := step.getAppArgs
  unless arguments.size == 4 do throwError "strengthen: the thinning is not a constructor{indentExpr step}"
  let (innerSource, innerTarget, bound, inner) := (arguments[0]!, arguments[1]!, arguments[2]!, arguments[3]!)
  let keeps := step.isAppOf ``RePPL.Ch.Syntax.Binding.Drops.Thin.keep
  if position.isAppOf ``RePPL.Ch.Syntax.Core.Var.head then
    unless keeps do return none
    return some (mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Var.head) innerTarget bound,
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.VarDrops.head) #[innerSource, innerTarget, bound, inner])
  let below := position.appArg!
  let some (below', proof) ← thinVariable inner below | return none
  if keeps then
    return some (mkAppN (mkConst ``RePPL.Ch.Syntax.Core.Var.tail) #[innerTarget, ty, bound, below'],
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.VarDrops.keep)
        #[innerSource, innerTarget, bound, ty, inner, below, below', proof])
  return some (below', mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.VarDrops.drop)
    #[innerSource, innerTarget, bound, ty, inner, below, below', proof])

/-- The `VarDropped` proof of a variable a thinning erases. -/
meta partial def droppedVariable? (thin position : Expr) : MetaM (Option Expr) := do
  let ty := (← whnfR (← inferType position)).getArg! 1
  let step ← thinStep thin
  let position ← whnfD position
  let arguments := step.getAppArgs
  unless arguments.size == 4 do return none
  let (innerSource, innerTarget, bound, inner) := (arguments[0]!, arguments[1]!, arguments[2]!, arguments[3]!)
  let keeps := step.isAppOf ``RePPL.Ch.Syntax.Binding.Drops.Thin.keep
  if position.isAppOf ``RePPL.Ch.Syntax.Core.Var.head then
    if keeps then return none
    return some (mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.VarDropped.head)
      #[innerSource, innerTarget, bound, inner])
  let below := position.appArg!
  let some proof ← droppedVariable? inner below | return none
  let rule := if keeps then ``RePPL.Ch.Syntax.Binding.Drops.VarDropped.keep
    else ``RePPL.Ch.Syntax.Binding.Drops.VarDropped.drop
  return some (mkAppN (mkConst rule) #[innerSource, innerTarget, bound, ty, inner, below, proof])

/-- The definitions a phrase's head is not unfolded through: a substitution or
renaming is related through its map, not evaluated. -/
meta def kept : List Name :=
  [``RePPL.Ch.Syntax.Core.Phrase.subst, ``RePPL.Ch.Syntax.Core.Phrase.rename,
    ``RePPL.Ch.Syntax.Core.Phrase.walk]

meta def headStep (term : Expr) : MetaM Expr :=
  withCanUnfoldPred (fun _ info => pure !(kept.contains info.name)) (whnfD term)

abbrev DropsCache := Std.HashMap (Expr × Expr) (Expr × Expr)

mutual

/-- `phrase` beneath `thin`: its erased phrase and the `Drops` proof. -/
meta partial def dropsAt (thin phrase : Expr) : StateRefT DropsCache MetaM (Expr × Expr) := do
  if let some found := (← get)[(thin, phrase)]? then return found
  let result ← dropsNode thin phrase
  modify (·.insert (thin, phrase) result)
  return result

meta partial def dropsNode (thin phrase : Expr) : StateRefT DropsCache MetaM (Expr × Expr) := do
  let (source, target) ← thinContexts thin
  let judgment := (← whnfR (← inferType phrase)).getArg! 1
  if let some ident ← identProof? thin then
    return (phrase, mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.same) #[source, thin, judgment, phrase, ident])
  let phrase := phrase.consumeMData
  let arguments := phrase.getAppArgs
  let some head := phrase.getAppFn.constName? | throwError "strengthen: the phrase has no head{indentExpr phrase}"
  if head == ``RePPL.Ch.Syntax.Core.Phrase.var then
    let some (variable', proof) ← thinVariable thin arguments[2]!
      | throwError "strengthen: the phrase reads an erased variable"
    return (mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.var) target arguments[1]! variable',
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.var) #[source, target, thin, arguments[1]!, arguments[2]!, variable', proof])
  if let some under := Under.read? phrase then
    let (inner, innerTarget, map', mapProof) ← dropsMap thin under.environment
    let (body', bodyProof) ← dropsAt inner under.body
    let erased := match map'.getAppFnArgs with
      | (``RePPL.Ch.Syntax.Binding.Assignment.substitution, #[_, _, assignment']) =>
          mkAppN (mkConst ``RePPL.Ch.Syntax.Core.Phrase.call) #[innerTarget, target, under.judgment, body', assignment']
      | _ => mkAppN (mkConst ``RePPL.Ch.Syntax.Core.Phrase.subst) #[innerTarget, under.judgment, body', target, map']
    return (erased,
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.subst) #[under.source, innerTarget, under.target, target,
        inner, thin, under.judgment, under.body, body', under.environment, map', mapProof, bodyProof])
  if (← getEnv).isConstructor head then
    let ctorType ← inferType phrase.getAppFn
    let .forallE _ ctxDomain _ _ := ctorType
      | throwError "strengthen: {head} is not applied in full"
    return ← withLocalDeclD `_ctx ctxDomain fun ctxFVar => do
      let mut type := ctorType
      let mut abstractType := ctorType
      let mut erasedArguments := #[target]
      let mut dropsArguments := #[source, target, thin]
      let mut proofs := #[]
      for index in [0:arguments.size] do
        let argument := arguments[index]!
        let .forallE _ domain body _ := type | throwError "strengthen: {head} is not applied in full"
        let .forallE _ abstractDomain abstractBody _ := abstractType
          | throwError "strengthen: {head} is not applied in full"
        type := body.instantiate1 argument
        abstractType := abstractBody.instantiate1 (if index == 0 then ctxFVar else argument)
        if index == 0 then continue
        let domain ← whnfR domain
        let abstractDomain ← whnfR abstractDomain
        if domain.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 &&
            abstractDomain.containsFVar ctxFVar.fvarId! then
          let mut bounds := #[]
          let mut context := domain.getArg! 0
          while context != arguments[0]! do
            unless context.isAppOfArity ``List.cons 3 do
              throwError "strengthen: {head}'s child is not beneath its context"
            bounds := bounds.push context.appFn!.appArg!
            context := context.appArg!
          let (childThin, _, _) := keepUnder thin source target bounds.toList
          let (child', proof) ← dropsAt childThin argument
          erasedArguments := erasedArguments.push child'
          dropsArguments := dropsArguments ++ #[argument, child']
          proofs := proofs.push proof
        else
          erasedArguments := erasedArguments.push argument
          dropsArguments := dropsArguments.push argument
      let rule := ``RePPL.Ch.Syntax.Binding.Drops ++ head.componentsRev.head!
      return (mkAppN phrase.getAppFn erasedArguments, mkAppN (mkConst rule) (dropsArguments ++ proofs))
  let unfolded ← headStep phrase
  if unfolded == phrase then throwError "strengthen: {head} does not unfold"
  let moved ← dropsAt thin unfolded
  if arguments.isEmpty || (← isReducible head) then return moved
  try
    let mut rebuilt := #[]
    for argument in arguments do
      let argumentType ← whnfR (← inferType argument)
      if isContextType argumentType then rebuilt := rebuilt.push target
      else if argumentType.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 &&
          argumentType.getArg! 0 == source then
        rebuilt := rebuilt.push (← dropsAt thin argument).1
      else rebuilt := rebuilt.push argument
    let named ← mkAppOptM' phrase.getAppFn (rebuilt.map some)
    if ← withNewMCtxDepth (isDefEq named moved.1) then return (named, moved.2)
  catch error =>
    if error.isRuntime then throw error
  return moved

/-- A call's arguments beneath `thin`: the thinning of the callee's context, its
erased context, the erased arguments and the `AssignmentDrops` proof. A written
variable `thin` erases erases the callee's variable it is written for. -/
meta partial def dropsAssignment (thin assignment : Expr) :
    StateRefT DropsCache MetaM (Expr × Expr × Expr × Expr) := do
  let (target, target') ← thinContexts thin
  let assignment ← whnfR assignment.consumeMData
  match assignment.getAppFnArgs with
  | (``RePPL.Ch.Syntax.Binding.Assignment.base, #[_, source, images]) =>
    let (s, source', images', proof) ← dropsMap thin images
    return (s, source',
      mkApp3 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.base) target' source' images',
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.AssignmentDrops.base)
        #[source, source', target, target', s, thin, images, images', proof])
  | (``RePPL.Ch.Syntax.Binding.Assignment.cons, #[_, bound, source, value, rest]) =>
    let (s, source', rest', restProof) ← dropsAssignment thin rest
    let valueHead := (← whnfR value).consumeMData
    if valueHead.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.var 3 then
      if let some dropped ← droppedVariable? thin valueHead.appArg! then
        return (mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.drop) #[source, source', bound, s],
          source', rest', mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.AssignmentDrops.consDropped)
            #[source, source', target, target', s, thin, bound, valueHead.appArg!, rest, rest', restProof,
              dropped])
    let (value', valueProof) ← dropsAt thin value
    return (mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.keep) #[source, source', bound, s],
      consContext bound source',
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.cons) #[target', bound, source', value', rest'],
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.AssignmentDrops.cons)
        #[source, source', target, target', s, thin, bound, value, value', rest, rest', restProof,
          valueProof])
  | _ => throwError "strengthen: not a call's arguments{indentExpr assignment}"

/-- A map into `thin`'s source beneath `thin`: the thinning of its source, its
erased source, the erased map and the `SubstDrops` proof. -/
meta partial def dropsMap (thin map : Expr) : StateRefT DropsCache MetaM (Expr × Expr × Expr × Expr) := do
  let (target, target') ← thinContexts thin
  let map := (← whnfR map.consumeMData.eta).consumeMData
  let arguments := map.getAppArgs
  let mapType ← whnfR (← inferType map)
  let some (source, _) ← substitutionContexts? mapType | throwError "strengthen: not a map{indentExpr map}"
  if (← whnfR source).isAppOfArity ``List.nil 1 then
    let closed := mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.empty) target'
    return (mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.refl) emptyContext, emptyContext, closed,
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.SubstDrops.closed) #[target, target', thin, map, closed])
  if let some (written, same) := Under.assignment? source target map then
    let (s, source', assignment', proof) ← dropsAssignment thin written
    return (s, source',
      mkApp3 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.substitution) source' target' assignment',
      ← mkAppM ``RePPL.Ch.Syntax.Binding.Drops.SubstDrops.of_assignment #[same, proof])
  match map.getAppFn.constName? with
  | some ``RePPL.Ch.Syntax.Binding.Substitution.id =>
    return (thin, target', mkApp (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.id) target',
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.SubstDrops.id) #[target, target', thin])
  | some ``RePPL.Ch.Syntax.Binding.Substitution.lift =>
    let step ← thinStep thin
    unless step.isAppOfArity ``RePPL.Ch.Syntax.Binding.Drops.Thin.keep 4 do
      throwError "strengthen: a lifted map beneath an erased binder"
    let below := step.getAppArgs[3]!
    let (belowTarget, belowTarget') ← thinContexts below
    let bound := arguments[2]!
    let (s, source', inner', proof) ← dropsMap below arguments[3]!
    return (mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.keep) #[arguments[0]!, source', bound, s],
      consContext bound source',
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.lift) #[source', belowTarget', bound, inner'],
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.SubstDrops.lift)
        #[arguments[0]!, source', belowTarget, belowTarget', bound, s, below, arguments[3]!, inner', proof])
  | some ``RePPL.Ch.Syntax.Binding.Substitution.single =>
    let bound := arguments[1]!
    let (image', proof) ← dropsAt thin arguments[2]!
    return (mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.Thin.keep) #[target, target', bound, thin],
      consContext bound target',
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.single) #[target', bound, image'],
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.SubstDrops.single) #[target, target', bound, thin,
        arguments[2]!, image', proof])
  | some ``RePPL.Ch.Syntax.Binding.Substitution.comp =>
    let (middle, middle', second', secondProof) ← dropsMap thin arguments[4]!
    let (s, source', first', firstProof) ← dropsMap middle arguments[3]!
    return (s, source',
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Substitution.comp) #[source', middle', target', first', second'],
      mkAppN (mkConst ``RePPL.Ch.Syntax.Binding.Drops.SubstDrops.comp)
        #[arguments[0]!, source', arguments[1]!, middle', target, target', s, middle, thin, arguments[3]!, first',
          arguments[4]!, second', firstProof, secondProof])
  | _ => throwError "strengthen: no rule relates the map{indentExpr map}"

end

/-- `phrase` beneath `thin`, with the `Drops` proof that certifies it; `none`
when a node has no rule or reads an erased variable. -/
meta def dropsCertificate? (thin phrase : Expr) : MetaM (Option (Expr × Expr)) := do
  try
    let thin ← literalThin thin
    let (result, _) ← (dropsAt thin phrase).run {}
    return some result
  catch _ => return none

end RePPL.Ch.Surface.Strengthen

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
