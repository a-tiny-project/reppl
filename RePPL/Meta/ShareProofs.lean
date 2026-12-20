module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.Term
public meta import Lean.Meta.AbstractNestedProofs
public meta import Lean.Meta.Closure
public meta import Lean.Util.CollectFVars
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Closure
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Closure
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.Tactic.AuxLemma
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.AuxLemma
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Meta.ShareProofs

open Lean Meta Elab Tactic

structure Found where
  types : Array Expr := #[]
  values : Array Expr := #[]
  slots : Array FVarId := #[]

abbrev M := MonadCacheT ExprStructEq Expr (StateRefT Found MetaM)

meta def closure (base : LocalContext) (e : Expr) : MetaM (Array Expr) := do
  let lctx ← getLCtx
  let mut seen : FVarIdSet := {}
  let mut todo := (collectFVars {} e).fvarIds
  while !todo.isEmpty do
    let id := todo.back!
    todo := todo.pop
    if seen.contains id || base.contains id then continue
    seen := seen.insert id
    let some decl := lctx.find? id | continue
    let mut more := collectFVars {} decl.type
    if let some value := decl.value? (allowNondep := true) then more := collectFVars more value
    todo := todo ++ more.fvarIds
  let decls := seen.toList.filterMap lctx.find?
  return (decls.toArray.qsort (·.index < ·.index)).map (·.toExpr)

meta def rebind (binders domains : Array Expr) (values : Array (Option Expr)) (index : Nat)
    (e : Expr) : Expr :=
  if index < binders.size then
    let domain := domains[index]!.abstractRange index binders
    match e with
    | .lam name _ body info => .lam name domain (rebind binders domains values (index + 1) body) info
    | .forallE name _ body info =>
        .forallE name domain (rebind binders domains values (index + 1) body) info
    | .letE name _ value body nondep =>
        .letE name domain ((values[index]!.getD value).abstractRange index binders)
          (rebind binders domains values (index + 1) body) nondep
    | _ => e
  else e

mutual

meta partial def visitDomains (base : LocalContext) (binders : Array Expr) :
    M (Array Expr × Array (Option Expr)) := do
  let mut domains : Array Expr := #[]
  let mut values : Array (Option Expr) := #[]
  for binder in binders do
    let decl ← binder.fvarId!.getDecl
    domains := domains.push (← visit base decl.type)
    values := values.push (← (decl.value? (allowNondep := true)).mapM (visit base))
  return (domains, values)

meta partial def visit (base : LocalContext) (e : Expr) : M Expr := do
  if e.isAtomic then return e
  checkCache { val := e : ExprStructEq } fun _ => do
    if (← AbstractNestedProofs.isNonTrivialProof e) && !e.hasSorry then
      let type ← instantiateMVars (← inferType e)
      let binders ← closure base (mkApp e type)
      let arguments ← binders.filterM fun binder => return !(← binder.fvarId!.getDecl).isLet
      let closedType ← mkForallFVars binders type
      let closedValue ← mkLambdaFVars binders e
      let slot ← mkFreshFVarId
      modifyThe Found fun found =>
        { types := found.types.push closedType, values := found.values.push closedValue,
          slots := found.slots.push slot }
      return mkAppN (.fvar slot) arguments
    match e with
    | .lam .. | .letE .. =>
        lambdaLetTelescope e fun binders body => do
          let (domains, values) ← visitDomains base binders
          let rebuilt ← mkLambdaFVars binders (← visit base body) (usedLetOnly := false)
            (generalizeNondepLet := false)
          return rebind binders domains values 0 rebuilt
    | .forallE .. =>
        forallTelescope e fun binders body => do
          let (domains, values) ← visitDomains base binders
          return rebind binders domains values 0 (← mkForallFVars binders (← visit base body))
    | .mdata _ body => return e.updateMData! (← visit base body)
    | .proj _ _ body => return e.updateProj! (← visit base body)
    | .app .. => e.withApp fun f arguments =>
        return mkAppN (← visit base f) (← arguments.mapM (visit base))
    | _ => return e

end

meta inductive ProdTree where
  | leaf (index : Nat) (prop : Expr)
  | branch (type : Expr) (term : Expr) (left right : ProdTree)
  deriving Inhabited

meta def ProdTree.type : ProdTree → Expr
  | .leaf _ _ => mkSort Level.zero
  | .branch type _ _ _ => type

meta def ProdTree.term : ProdTree → Expr
  | .leaf _ prop => prop
  | .branch _ term _ _ => term

meta partial def buildProdTree (types : Array Expr) (lo hi : Nat) : ProdTree :=
  if lo + 1 >= hi then
    .leaf lo types[lo]!
  else
    let mid := (lo + hi) / 2
    let left := buildProdTree types lo mid
    let right := buildProdTree types mid hi
    let levels := [Level.zero, Level.zero]
    let type := mkApp2 (mkConst ``Prod levels) left.type right.type
    let term := mkApp4 (mkConst ``Prod.mk levels) left.type right.type left.term right.term
    .branch type term left right

meta inductive ConjTree where
  | leaf (index : Nat) (prop : Expr) (proof : Expr)
  | branch (prop : Expr) (proof : Expr) (left right : ConjTree)
  deriving Inhabited

meta def ConjTree.prop : ConjTree → Expr
  | .leaf _ prop _ => prop
  | .branch prop _ _ _ => prop

meta def ConjTree.proof : ConjTree → Expr
  | .leaf _ _ proof => proof
  | .branch _ proof _ _ => proof

meta def buildConjTree (values : Array Expr) : ProdTree → Expr → ConjTree
  | .leaf index _, typeRef => .leaf index typeRef values[index]!
  | .branch _ _ left right, typeRef =>
      let leftTree := buildConjTree values left (.proj ``Prod 0 typeRef)
      let rightTree := buildConjTree values right (.proj ``Prod 1 typeRef)
      let prop := mkApp2 (mkConst ``And) leftTree.prop rightTree.prop
      let proof := mkApp4 (mkConst ``And.intro) leftTree.prop rightTree.prop leftTree.proof rightTree.proof
      .branch prop proof leftTree rightTree

meta def extractSlots : ConjTree → Expr → Array Expr → MetaM (Array Expr)
  | .leaf index prop _, proofRef, slots => do
      let slot ← mkAuxTheorem prop proofRef (zetaDelta := true)
      return slots.set! index slot
  | .branch _ _ left right, proofRef, slots => do
      let slots ← extractSlots left (.proj ``And 0 proofRef) slots
      extractSlots right (.proj ``And 1 proofRef) slots

meta def share (value : Expr) : MetaM Expr := do
  let value ← instantiateMVars value
  if value.hasExprMVar then return value
  let (body, found) ← ((visit (← getLCtx) value).run).run {}
  let count := found.values.size
  if count < 2 then return value
  let prodTree := buildProdTree found.types 0 count
  let types ← mkAuxDefinition (← mkAuxDeclName (kind := `_proofTypes)) prodTree.type prodTree.term
    (zetaDelta := true) (compile := false)
  let conjTree := buildConjTree found.values prodTree types
  let all ← mkAuxTheorem conjTree.prop conjTree.proof (zetaDelta := true)
  let slots ← extractSlots conjTree all (Array.replicate count (mkSort Level.zero))
  return body.replaceFVars (found.slots.map .fvar) slots

elab "share_proofs " tactics:tacticSeq : tactic => do
  let goal ← getMainGoal
  let decl ← goal.getDecl
  let inner ← mkFreshExprMVarAt decl.lctx decl.localInstances decl.type
  setGoals [inner.mvarId!]
  withOptions (fun options => options.setBool `backward.proofsInPublic true) do
    evalTactic tactics
  let rest ← getGoals
  unless rest.isEmpty do
    throwError "share_proofs: unsolved goals\n{goalsToMessageData rest}"
  goal.withContext do goal.assign (← share inner)
  setGoals []

end RePPL.Meta.ShareProofs

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
