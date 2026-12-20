module

public import RePPL.Ch.Surface.Canonical
public import RePPL.Ch.Surface.Derived.Declared.Law
public import RePPL.Ch.Surface.Derived.List.Length
public import Lean.Meta.Tactic.Delta
public meta import RePPL.Ch.Surface.Core
public meta import Lean.Elab.Tactic.Omega
import RePPL.Ch.Syntax.EvalSimp
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Ch.Surface.Recursive
theorem recursive_le_left {point left right : Nat} (below : point ≤ left) : point ≤ left + right := by omega
theorem recursive_le_right {point left right : Nat} (below : point ≤ right) : point ≤ left + right := by omega
theorem recursive_one_lt {point rest : Nat} (below : point ≤ rest) : point < 1 + rest := by omega
syntax "recursive_size_le" : tactic
macro_rules
  | `(tactic| recursive_size_le) => `(tactic|
  first
    | exact Nat.le_refl _
    | (apply recursive_le_left; recursive_size_le)
    | (apply recursive_le_right; recursive_size_le))

theorem recursive_lt_left {point left right : Nat} (below : point < left) : point < left + right := by omega
theorem recursive_lt_right {point left right : Nat} (below : point ≤ right) (positive : 0 < left) : point < left + right := by omega
syntax "recursive_size_lt" : tactic
macro_rules
  | `(tactic| recursive_size_lt) => `(tactic|
      first
        | (apply recursive_one_lt; recursive_size_le)
        | (apply recursive_lt_left; recursive_size_lt)
        | (apply recursive_lt_right <;> (first | recursive_size_le | omega)))

/-- Run `tactic` when the goal mentions one of `names`. A rewrite fires only
at a subterm headed by its left side's constant, and a rewrite that cannot
fire still walks the whole goal once for each equation it tries. -/
syntax "where_mentioned " "[" ident,* "] " tactic : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| where_mentioned [$names,*] $tactic) => do
      let names ← names.getElems.mapM (realizeGlobalConstNoOverload ·)
      let target ← instantiateMVars (← (← getMainGoal).getType)
      if (target.find? fun part => part.isConst && names.contains part.constName!).isSome then
        evalTactic tactic

open Lean Elab Term Meta

partial def rankEvidence? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars ty)).getAppFnArgs with
  | (``Syntax.Type.Ty.nat, _) => return some (Core.const ``Syntax.Core.RankType.nat)
  | (``Syntax.Type.Ty.product, #[left, right]) =>
      let some left ← rankEvidence? left | return none
      let some right ← rankEvidence? right | return none
      return some (← mkAppM ``Syntax.Core.RankType.product #[left, right])
  | _ => return none

/-- The decrease obligation is checked on denotations at every scalar carrier. -/
def proveDecrease (goal : Expr) (proof? : Option Syntax) : TermElabM Expr := do
  let proof ← match proof? with
    | some proof => pure proof
    | none => `(by
        intro base environment facts
        simp only [Syntax.Core.PathFacts.and, Syntax.Core.PathFacts.extend, Syntax.Core.PathFacts.equalTo,
          Syntax.Core.PathFacts.left_condition, Syntax.Core.PathFacts.right_condition,
          Derived.List.evalV_listLength] at *
        simp_all! [Syntax.Core.Decreases, Syntax.Core.PathFacts.all,
          Syntax.Core.PathFacts.and, Syntax.Core.PathFacts.extend,
          Syntax.Core.PathFacts.assigned, Syntax.Core.PathFacts.left,
          Syntax.Core.PathFacts.right, Syntax.Core.PathFacts.condition,
          Syntax.Core.RankType.lt, phrase_eval, Syntax.Core.Var.get,
          Syntax.Core.BinaryOp.eval, Syntax.Core.UnaryOp.eval,
          Syntax.Core.LiteralForm.denote, Syntax.Type.Ty.share,
          Syntax.Core.Phrase.weaken, Syntax.Core.Phrase.evalV_rename,
          Syntax.Core.Phrase.call, Syntax.Core.Phrase.evalV_subst, Syntax.Binding.Substitution.evalV,
          Syntax.Binding.Assignment.substitution, Syntax.Binding.Assignment.get,
          Syntax.Core.JDen.comap, Syntax.Binding.Renaming.eval_weaken,
          Syntax.Binding.Renaming.eval, Syntax.Binding.Renaming.weaken, Syntax.Core.Env.tabulate,
          Derived.Declared.Term.inject, Derived.Declared.Term.cases, Derived.Declared.Term.Arms.select,
          Derived.Declared.Law.Fields.closeLayer_openLayer,
          -Syntax.Type.Fields.closeLayer, -Syntax.Type.Fields.openLayer]
        <;> (try (revert facts; simp only [and_imp]; intros; simp_all only []))
        <;> (try simp_all only [Bool.eq_false_iff, ne_eq, Nat.beq_eq, Nat.blt_eq])
        <;> (where_mentioned [Derived.List.length]
          (repeat (first | erw [Derived.List.length_consLayer] | erw [Derived.List.length_consPart])))
        <;> (where_mentioned [Probability.Tree.fold] (try erw [Probability.Tree.fold_roll]))
        <;> (try simp only [Probability.Tree.Layer.map, Syntax.Type.Fields.algebraAt, Syntax.Type.Fields.closeLayer, Syntax.Type.FieldList.openLayer, Syntax.Type.FieldList.closeLayer, Syntax.Type.Ty.openPart, Syntax.Type.Ty.closePart, Syntax.Type.Ty.share])
        <;> (where_mentioned [Syntax.Type.FieldList.openLayer, Syntax.Type.Ty.openPart]
          (repeat (first | erw [Syntax.Type.FieldList.openLayer] | erw [Syntax.Type.Ty.openPart])))
        <;> (try simp_all! [Syntax.Type.Ty.childrenOf, Syntax.Type.Ty.childrenAt])
        <;> (try dsimp [Syntax.Type.Fields.algebraAt, Syntax.Type.Ty.share, Nat.casesAuxOn])
        <;> (first | omega | recursive_size_lt))
  let env ← getEnv
  let proof ← withoutErrToSorry <| Term.withSynthesize (elabTermEnsuringType proof (some goal))
  let proof ← instantiateMVars proof
  let missingAux ← if env.isExporting then do
    let before := env.setExporting false
    let after := (← getEnv).setExporting false
    pure <| proof.getUsedConstants.any fun name =>
      if before.containsOnBranch name || !after.containsOnBranch name then false
      else match after.find? name with
        | some (.thmInfo info) => info.value.hasSorry
        | _ => false
  else pure false
  if proof.hasSorry || missingAux then throwError "the decrease proof did not close"
  return proof

def checkRead (stx key : Syntax) (name : Name) (description : String) (rank : Expr)
    (goal : Expr → MetaM Expr) (proof? : Option Syntax) : TermElabM Expr := do
  let prove (rank : Expr) := do
    proveDecrease (← instantiateMVars (← goal rank)) proof?
  let saved ← saveState
  try
    let expanded ← if proof?.isSome then pure rank else
      deltaExpand rank (Registry.Provenance.chDeclaredAttribute.hasTag (← getEnv))
    if expanded == rank then prove rank else
      let some proof ← [rank, expanded].findSomeM? (fun rank => Term.commitIfNoErrors? (prove rank))
        | throwError "the decrease proof did not close"
      pure proof
  catch error =>
    saved.restore
    throwErrorAt stx "cannot show that recursive read `{stx}` decreases under rank `{description}`.\n\
      Use `{name}? {key}` to inspect the masked result, or supply \
      `(decreasing := by ...)`.\nDecrease proof: {error.toMessageData}"

def canonicalFallback? (context result : Expr) : MetaM (Option Expr) := do
  let some canonical ← Core.decided? (mkApp (Core.const ``Meaning.Measurable.Canonical.synthesize?) result)
    | return none
  return some (← mkAppM ``Meaning.Measurable.Canonical.inContext #[canonical, context])

def canonicalFallback (name : Name) (ref : Syntax) (context result : Expr) : TermElabM Expr := do
  let result ← instantiateMVars result
  let some fallback ← canonicalFallback? context result
    | throwErrorAt ref "a direct read needs a total fallback at `{← Core.ppTy result}`. \
        Supply `(otherwise := value)` or use the masked read `{name}?`"
  return fallback

def readForm : Core.ValueForm := fun elabs scope stx _ => do
  let some (head, arguments) := Core.appParts? stx | return none
  unless head.isIdent && !arguments.isEmpty do return none
  let name := head.getId.eraseMacroScopes
  let some table := scope.recursiveTables.find? fun table =>
    name == table.name || name == Name.mkSimple (table.name.toString ++ "?")
    | return none
  let handleIndex := scope.binders.length - table.tableLevel - 1
  unless scope.binders[handleIndex]?.map (·.name) == some table.name do return none
  let direct := name == table.name
  if direct && scope.binders.findIdx? (·.name == name) != some handleIndex then return none
  if !direct && scope.binders.any (·.name == name) then return none
  let (requested, _) ← elabs.val scope arguments[0]! (some table.key)
  let (handle, _) ← Core.mkVar scope handleIndex
  if !direct then
    unless arguments.size == 1 do throwErrorAt stx "a masked read takes one key"
    return some (← mkAppM ``Syntax.Core.Val.app #[handle, requested],
      mkApp2 (Core.const ``Syntax.Type.Ty.sum) (Core.const ``Syntax.Type.Ty.unit) table.result)
  let mut proof? := none
  let mut fallback? := none
  for argument in arguments[1:] do
    unless argument.isOfKind ``Parser.Term.namedArgument do
      throwErrorAt argument "a recursive read takes a key and optional `(decreasing := proof)`"
    match argument[1].getId.eraseMacroScopes with
    | `decreasing => proof? := some argument[3]
    | `otherwise => fallback? := some argument[3]
    | _ => throwErrorAt argument "use `(decreasing := proof)` or `(otherwise := value)`"
  let (current, _) ← Core.mkVar scope (scope.binders.length - table.keyLevel - 1)
  let facts ← match scope.pathFacts with
    | some facts => pure facts
    | none => mkAppOptM ``Syntax.Core.PathFacts.all #[some scope.ctx]
  let order := table.order
  let goal (rank : Expr) := mkAppM ``Syntax.Core.Decreases #[order, rank, current, requested, facts]
  let check := checkRead stx arguments[0]! table.name table.rankDescription table.rank goal proof?
  let type ← instantiateMVars (← goal table.rank)
  let proof ← if type.hasExprMVar then Core.deferTerm table.pending type check else check
  let fallback ← match fallback? with
    | some fallback => pure (← elabs.val scope fallback (some table.result)).1
    | none =>
        Core.deferTerm table.pending (← mkAppM ``Syntax.Core.Val #[scope.ctx, table.result])
          (canonicalFallback table.name stx scope.ctx table.result)
  return some (← mkAppM ``Syntax.Core.checkedRead
    #[table.order, table.rank, current, requested, facts, proof, handle, fallback], table.result)

/-- Natural predecessor patterns expose the same arithmetic branch facts as a guard. -/
def natMatch? (stx : Syntax) (code : Bool) : TermElabM (Option Syntax) := do
  match stx with
  | `(match $key:term with | 0 => $zero | $pred:ident + 1 => $successor) =>
      if code then
        return some (← `(if $key == 0 then $zero else do
          let $pred := $key - 1
          $successor:term))
      else return some (← `(if $key == 0 then $zero else let $pred := $key - 1; $successor))
  | _ => return none

def natMatchValue : Core.ValueForm := fun elabs scope stx expected? => do
  let some expanded ← natMatch? stx false | return none
  return some (← elabs.val scope expanded expected?)

def natMatchCode : Core.CodeForm := fun elabs scope stx expected? => do
  let some expanded ← natMatch? stx true | return none
  return some (← elabs.code scope expanded expected?)

def memForm : Core.CodeForm := fun elabs scope stx expected? => do
  let explicitRank := stx.isOfKind ``Expand.memRecRank
  unless explicitRank || stx.isOfKind ``Expand.memRecStructural do return none
  let tableName : Ident := ⟨stx[2]⟩
  let keyName : Ident := ⟨stx[4]⟩
  let annotation := stx[6]
  let rank? : Option (TSyntax `term) := if explicitRank then some ⟨stx[9]⟩ else none
  let body := stx[if explicitRank then 11 else 9]
  let key ← Core.elabScopedValueType scope annotation
  let some evidence ← Core.keyEvidence? key
    | throwErrorAt annotation "`mem rec` requires a countable key type"
  let result ← mkFreshExprMVar (some Core.tyConst)
  let output := mkApp2 (Core.const ``Syntax.Type.Ty.arrow) key result
  if let some expected := expected? then
    unless ← isDefEq expected output do
      throwErrorAt stx "`mem rec` returns a function from `{← Core.ppTy key}`"
  let rankScope ← ({ base := Core.nilCtx } : Core.Scope).push keyName.getId key keyName
  let writtenRank ← match rank? with
    | some rank => pure rank
    | none =>
        if ← isDefEq key (Core.const ``Syntax.Type.Ty.nat) then pure (⟨keyName.raw⟩ : TSyntax `term)
        else `($(keyName).length)
  let (rank, rankTy) ← if rank?.isNone && !(← isDefEq key (Core.const ``Syntax.Type.Ty.nat)) &&
      (← Core.listElement? key).isNone then do
    let some rank ← elabs.valueForm `structuralRank rankScope keyName none
      | throwErrorAt keyName "this type has no structural rank; supply `by rank`"
    pure rank
  else do
    let saved ← saveState
    let inferred ← elabs.val rankScope writtenRank none
    if (← rankEvidence? inferred.2).isSome then pure inferred
    else
      saved.restore
      elabs.val rankScope writtenRank (some (Core.const ``Syntax.Type.Ty.nat))
  let some order ← rankEvidence? rankTy
    | throwErrorAt writtenRank "a recursive memo rank must be ℕ or a tuple of ℕ, ordered lexicographically"
  let pureType ← mkAppM ``Syntax.Core.Pure #[rank]
  unless ← isDefEq pureType (Core.const ``True) do
    let admitted ← instantiateMVars (← mkAppM ``Syntax.Core.Phrase.admitted #[rank])
    let env ← getEnv
    let decided := if admitted.hasMVar || admitted.hasFVar then none
      else (Lean.Kernel.isDefEq env {} admitted (Core.const ``Bool.true)).toOption
    unless ← decided.getDM (isDefEq admitted (Core.const ``Bool.true)) do
      throwErrorAt writtenRank "a recursive memo rank must be a pure total expression of its key"
  let handleTy := mkApp2 (Core.const ``Syntax.Type.Ty.arrow) key
    (mkApp2 (Core.const ``Syntax.Type.Ty.sum) (Core.const ``Syntax.Type.Ty.unit) result)
  let inner ← (← scope.push tableName.getId handleTy tableName).push keyName.getId key keyName
  let pending ← IO.mkRef #[]
  let table : Core.RecursiveTable := {
    name := tableName.getId.eraseMacroScopes, keyLevel := scope.binders.length + 1,
    tableLevel := scope.binders.length, key, result, order, rank,
    rankDescription := match rank? with
      | some rank => rank.raw.reprint.getD "the supplied rank"
      | none => "structural size of " ++ keyName.getId.toString
    pending }
  let inner := { inner with recursiveTables := table :: inner.recursiveTables }
  let (term, grade, bodyTy) ← elabs.code inner body (some result)
  unless ← isDefEq bodyTy result do throwErrorAt body "the recursive body's result type changed"
  unless ← isDefEq grade (Core.const ``Syntax.Type.Grade.prob) do
    throwErrorAt body "`mem rec` requires a probability computation; this body is `{← Core.ppGrade grade}`"
  let result ← instantiateMVars result
  unless ← Core.firstOrderType result do
    throwErrorAt body "`mem rec` requires a first-order result; this body returns `{← Core.ppTy result}`"
  Core.resolvePending (← pending.get) term
  let term := mkMData (KVMap.empty.setName Core.binderKey keyName.getId.eraseMacroScopes) term
  return some (← mkAppM ``Syntax.Core.Code.memRec #[evidence, order, rank, term], grade, output)

end RePPL.Ch.Surface.Recursive

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
