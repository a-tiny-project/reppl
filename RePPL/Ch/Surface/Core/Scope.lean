module
public import Lean.Elab.Term
public import RePPL.Ch.Registry.Provenance
public meta import RePPL.Ch.Registry.Provenance
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Surface.Core.Syntax
public import RePPL.Ch.Syntax.FirstOrderDecision
public import RePPL.Ch.Syntax.Decrease
public import RePPL.Ch.Surface.Expand
public import RePPL.Ch.Surface.Leaf
public import RePPL.Ch.Surface.Reflect
public meta import RePPL.Ch.Surface.Core.Syntax
public meta import RePPL.Ch.Surface.Expand
public meta import RePPL.Ch.Surface.Leaf
public meta import RePPL.Ch.Surface.Reflect
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Surface.Core

open Lean Elab Term Meta

structure Binder where
  name : Name
  ty : Expr
  ref : Syntax
  slot : Option Nat := none
  deriving Inhabited

structure FoldTail where
  names : List Name
  slots : List Nat
  stateTy : Expr
  grade : Expr
  hole : IO.Ref (Option (Expr × Expr))

structure Recursion where
  name : Name
  arity : Nat
  computation : Option (Expr × Expr) := none

abbrev PendingTerms := IO.Ref (Array (MVarId × TermElabM Expr))

def deferTerm (pending : PendingTerms) (type : Expr) (build : TermElabM Expr) : TermElabM Expr := do
  let slot ← mkFreshExprMVar (some type) .syntheticOpaque
  pending.modify (·.push (slot.mvarId!, build))
  return slot

structure RecursiveTable where
  name : Name
  keyLevel : Nat
  tableLevel : Nat
  key : Expr
  result : Expr
  order : Expr
  rank : Expr
  rankDescription : String
  pending : PendingTerms

structure DomainConflict where
  slot : MVarId
  parameter : MVarId
  source : Syntax.Type.Domain
  target : Syntax.Type.Domain
  operand : Bool
  ref : Syntax

structure InputInference where
  parameters : Array MVarId
  conflicts : IO.Ref (Array DomainConflict)
  overloads : PendingTerms

structure Scope where
  inference : Option InputInference := none
  binders : List Binder := []
  forbidden : List Binder := []
  quotation : Option (List Binder → Syntax → Option Expr → TermElabM Expr) := none
  base : Expr
  depth : Nat := 0
  mutable : List Name := []
  frozen : List Name := []
  loopBody : Bool := false
  foldTail : Option FoldTail := none
  generation : Option (Expr × Expr) := none
  opaqueGrades : Bool := false
  opaqueReached : Option (IO.Ref Bool) := none
  recursion : Option Recursion := none
  operand : Bool := false
  recursiveTables : List RecursiveTable := []
  pathFacts : Option Expr := none

def const (name : Name) (levels : List Level := []) : Expr := Lean.mkConst name levels

def tyConst : Expr := const ``RePPL.Ch.Syntax.Type.Ty
def gradeConst : Expr := const ``RePPL.Ch.Syntax.Type.Grade
def nilCtx : Expr := mkApp (const ``List.nil [Level.zero]) tyConst

def listElement? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars ty)
  unless ty.isMVar || ty.isAppOfArity ``Syntax.Type.Ty.data 3 do return none
  let saved ← saveState
  let element ← mkFreshExprMVar tyConst
  let expected := mkApp (const ``Syntax.Type.Ty.list) element
  if ← isDefEq ty expected then return some (← instantiateMVars element)
  saved.restore
  return none

partial def ppGrade (grade : Expr) : MetaM MessageData := do
  let grade ← whnf (← instantiateMVars grade)
  match grade.getAppFnArgs with
  | (``Syntax.Type.Grade.prob, _) => return m!"prob"
  | (``Syntax.Type.Grade.sfin, _) => return m!"sfin"
  | _ => return m!"{grade}"

partial def shapeTerm (shape : Expr) : MetaM Term := do
  let rec extents (shape : Expr) (fuel : Nat) : MetaM (Option (Array Nat)) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      match (← whnfR (← instantiateMVars shape)).getAppFnArgs with
      | (``List.nil, _) => return some #[]
      | (``List.cons, #[_, extent, rest]) =>
        let some extent := (← instantiateMVars extent).rawNatLit? <|>
            (← instantiateMVars extent).nat? | return none
        return (← extents rest fuel).map (#[extent] ++ ·)
      | _ => return none
  match ← extents shape depthLimit with
  | some extents =>
      let extents := extents.map fun extent => (Syntax.mkNumLit (toString extent) : Term)
      `([$extents,*])
  | none => PrettyPrinter.delab shape

partial def extentList? (shape : Expr) (fuel : Nat := depthLimit) : MetaM (Option (Array Term)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    match (← whnfR (← instantiateMVars shape)).getAppFnArgs with
    | (``List.nil, _) => return some #[]
    | (``List.cons, #[_, extent, rest]) =>
      let extent ← instantiateMVars extent
      let term : Term ← match extent.rawNatLit? <|> extent.nat? with
        | some value => pure (Syntax.mkNumLit (toString value))
        | none => PrettyPrinter.delab extent
      return (← extentList? rest fuel).map (#[term] ++ ·)
    | _ => return none

partial def stringList? (list : Expr) (fuel : Nat := depthLimit) :
    MetaM (Option (List String)) := do
  read (← instantiateMVars list) fuel []
where
  read (list : Expr) (remaining : Nat) (names : List String) : MetaM (Option (List String)) := do
    match list.consumeMData.getAppFnArgs with
    | (``List.nil, _) => return some names.reverse
    | (``List.cons, #[_, head, rest]) =>
        let .lit (.strVal name) := (← instantiateMVars head).consumeMData | return none
        read rest fuel (name :: names)
    | _ =>
        let remaining + 1 := remaining | return none
        let reduced ← whnfR list
        if reduced == list then return none
        read reduced remaining names

partial def recordFields? (ty : Expr) (fuel : Nat := depthLimit) :
    MetaM (Option (Array (String × Expr))) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      let ty ← whnfCore (← instantiateMVars ty)
      if let (``Syntax.Type.Glyph.named, #[names, product]) := ty.getAppFnArgs then
        let some names ← stringList? names | return none
        let mut fields := #[]
        let mut rest := product
        for name in names.dropLast do
          let (``Syntax.Type.Ty.product, #[left, right]) := (← whnfR rest).getAppFnArgs | return none
          fields := fields.push (name, left)
          rest := right
        let some last := names.getLast? | return none
        return some (fields.push (last, rest))
      if ty.getAppFn.isConst && ty.getAppFn.constName!.getPrefix == ``Syntax.Type.Ty then
        return none
      let some unfolded ← unfoldDefinition? ty | return none
      recordFields? unfolded fuel

def ppFields (fields : Array (String × Expr)) : MessageData :=
  MessageData.joinSep (fields.toList.map fun (name, _) => m!"`{name}`") ", "

partial def typeTerm? (ty : Expr) (fuel : Nat := depthLimit) : MetaM (Option Term) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      if let some fields ← recordFields? ty then
        let mut spelled : Array Syntax := #[]
        for (name, field) in fields do
          let some field ← typeTerm? field fuel | return none
          unless spelled.isEmpty do spelled := spelled.push (mkAtom ",")
          spelled := spelled.push (Syntax.node .none ``Syntax.Type.Glyph.recordTypeField
            #[mkIdent (Name.mkSimple name), mkAtom ":", field.raw])
        return some ⟨Syntax.node .none ``Syntax.Type.Glyph.recordType
          #[mkAtom "{", mkNullNode spelled, mkAtom "}"]⟩
      let ty ← whnfR (← instantiateMVars ty)
      let unary (name : Name) (element : Expr) : MetaM (Option Term) := do
        let some element ← typeTerm? element fuel | return none
        return some (← `($(mkIdent name) $element))
      let binary (left right : Expr) (spell : Term → Term → MetaM Term) : MetaM (Option Term) := do
        let some left ← typeTerm? left fuel | return none
        let some right ← typeTerm? right fuel | return none
        return some (← spell left right)
      match ty.getAppFnArgs with
      | (``Syntax.Type.Ty.unit, _) => return mkIdent `Unit
      | (``Syntax.Type.Ty.bool, _) => return mkIdent `𝔹
      | (``Syntax.Type.Ty.nat, _) => return mkIdent `ℕ
      | (``Syntax.Type.Ty.atom, _) => return mkIdent `String
      | (``Syntax.Type.Ty.real, #[domain]) =>
          match domain.constName? with
          | some ``Syntax.Type.Domain.all => return mkIdent `ℝ
          | some ``Syntax.Type.Domain.nonneg => `(ℝ≥0)
          | some ``Syntax.Type.Domain.positive => `(ℝ>0)
          | some ``Syntax.Type.Domain.nonzero => `(ℝ≠0)
          | some ``Syntax.Type.Domain.aboveMinusOne => `(ℝ>-1)
          | some ``Syntax.Type.Domain.unitInterval => return mkIdent `𝕀
          | _ => return none
      | (``Syntax.Type.Ty.index, #[shape]) =>
          match ← extentList? shape with
          | some #[extent] => `($(mkIdent `Fin) [$extent])
          | some extents => `($(mkIdent `Fin) ([$extents,*]))
          | none => `($(mkIdent `Fin) $(← PrettyPrinter.delab shape))
      | (``Syntax.Type.Ty.tensor, #[shape, element]) =>
          match ← extentList? shape with
          | some #[extent] =>
              let mut extents := #[extent]
              let mut entry := element
              repeat
                let (``Syntax.Type.Ty.tensor, #[axis, inner]) ← (·.getAppFnArgs) <$> whnfR entry
                  | break
                let some #[next] ← extentList? axis | break
                extents := extents.push next
                entry := inner
              let some spelled ← typeTerm? entry fuel | return none
              `($spelled ^ [$extents,*])
          | some extents =>
              let some element ← typeTerm? element fuel | return none
              `($element ^ ([$extents,*]))
          | none =>
              let some element ← typeTerm? element fuel | return none
              `($element ^ $(← PrettyPrinter.delab shape))
      | (``Syntax.Type.Ty.product, #[left, right]) =>
          binary left right fun left right => `($left × $right)
      | (``Syntax.Type.Ty.arrow, #[left, right]) =>
          binary left right fun left right => `($left → $right)
      | (``Syntax.Type.Ty.sum, #[left, right]) =>
          if (← whnfR left).isConstOf ``Syntax.Type.Ty.unit then unary `Option right
          else binary left right fun left right => `($left ⊕ $right)
      | (``Syntax.Type.Ty.thunk, #[grade, result]) =>
          let computation ← match (← whnf grade).constName? with
            | some ``Syntax.Type.Grade.prob => pure `Prob
            | some ``Syntax.Type.Grade.sfin => pure `Measure
            | _ => return none
          let some result ← unary computation result | return none
          return some (← `($(mkIdent `Thunk) ($result)))
      | (``Syntax.Type.Ty.data, _) =>
          match ← listElement? ty with
          | some element => unary `List element
          | none => return some (← PrettyPrinter.delab ty)
      | _ => return some (← PrettyPrinter.delab ty)

def ppTy (ty : Expr) : MetaM MessageData := do
  match ← typeTerm? ty with
  | some term => return m!"{← PrettyPrinter.ppTerm term}"
  | none => return m!"{ty}"

partial def ctxEntries? (context : Expr) (fuel : Nat := depthLimit) :
    MetaM (Option (List Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      match (← whnfR (← instantiateMVars context)).getAppFnArgs with
      | (``List.nil, _) => return some []
      | (``List.cons, #[_, ty, rest]) =>
          let some rest ← ctxEntries? rest fuel | return none
          return some (ty :: rest)
      | _ => return none

def ppCtx (context : Expr) : MetaM MessageData := do
  match ← ctxEntries? context with
  | some entries => return m!"[{MessageData.joinSep (← entries.reverse.mapM (ppTy ·)) ", "}]"
  | none => return m!"{context}"

def elabValueType (annotation : Syntax) : TermElabM Expr := do
  let expanded ← liftMacroM (typeSyntax annotation)
  withMacroExpansion annotation expanded <| elabTermEnsuringType expanded (some tyConst)

def consCtx (ty rest : Expr) : Expr := mkApp3 (const ``List.cons [Level.zero]) tyConst ty rest

def ctxOf (binders : List Binder) (base : Expr) : Expr :=
  binders.foldr (fun binder rest => consCtx binder.ty rest) base

def Scope.ctx (scope : Scope) : Expr := ctxOf scope.binders scope.base

def Binder.requireType (binder : Binder) : MetaM Unit := do
  if (← instantiateMVars binder.ty).hasExprMVar then
    let ref := if binder.ref.isOfKind ``chName then binder.ref[0] else binder.ref
    throwErrorAt ref "the body leaves the type of `{binder.name}` open. \
      Write `({binder.name} : τ)`."

def Scope.requireInputType (scope : Scope) (ty : Expr) : MetaM Unit := do
  unless scope.inference.isSome && ty.isMVar do return
  if let some binder := scope.binders.find? (·.ty == ty) then binder.requireType

def refuseReserved (name : Name) (ref : Syntax) : TermElabM Unit := do
  if name.eraseMacroScopes == `π then
    throwErrorAt ref "`π` is the constant π (`Val.pi`), so it cannot name a binder. \
      Choose another name."

def Scope.push (scope : Scope) (name : Name) (ty : Expr) (ref : Syntax) (mutable : Bool := false)
    (slot : Option Nat := none) : TermElabM Scope := do
  refuseReserved name ref
  let name := name.eraseMacroScopes
  let others := scope.mutable.erase name
  let pathFacts ← scope.pathFacts.mapM fun facts =>
    mkAppOptM ``Syntax.Core.PathFacts.extend #[some scope.ctx, some ty, some facts]
  return { scope with
    pathFacts
    binders := { name, ty, ref, slot } :: scope.binders
    forbidden := scope.forbidden.filter (·.name != name)
    mutable := if mutable then name :: others else others
    frozen := scope.frozen.erase name }

def Scope.withFact (scope : Scope) (fact : Expr) : MetaM Scope := do
  if scope.recursiveTables.isEmpty then return scope
  let facts ← match scope.pathFacts with
    | none => pure fact
    | some previous => mkAppM ``Syntax.Core.PathFacts.and #[previous, fact]
  return { scope with pathFacts := some facts }

def Scope.pushAssigned (scope : Scope) (name : Name) (ty value : Expr) (ref : Syntax) :
    TermElabM Scope := do
  let inner ← scope.push name ty ref
  if scope.recursiveTables.isEmpty then return inner
  inner.withFact (← mkAppM ``Syntax.Core.PathFacts.assigned #[value])

def Scope.slotIndex? (scope : Scope) (slot : Nat) : Option Nat :=
  scope.binders.findIdx? (·.slot == some slot)

def Scope.nested (scope : Scope) : Scope :=
  { scope with frozen := scope.mutable, loopBody := false, foldTail := none }

def Scope.descend (scope : Scope) (ref : Syntax) : TermElabM Scope := do
  if scope.depth ≥ depthLimit then
    throwErrorAt ref "this program nests {depthLimit} λCh forms deep, which is the \
      limit `RePPL.Ch.Surface.Core.depthLimit` sets. Name a subprogram and splice it."
  return { scope with depth := scope.depth + 1, operand := false }

def Scope.describe (scope : Scope) : MetaM MessageData := do
  let named := scope.binders.filter (·.name != `_)
  if named.isEmpty then return m!"no λCh variable is in scope here"
  let entries ← named.mapM fun binder => do return m!"{binder.name} : {← ppTy binder.ty}"
  return m!"in scope: {MessageData.joinSep entries ", "}"

def mkVar (scope : Scope) (index : Nat) : MetaM (Expr × Expr) := do
  let binder := scope.binders[index]!
  let below := ctxOf (scope.binders.drop (index + 1)) scope.base
  let mut var := mkApp2 (const ``Syntax.Core.Var.head) below binder.ty
  let mut context := consCtx binder.ty below
  for outer in (scope.binders.take index).reverse do
    var := mkApp4 (const ``Syntax.Core.Var.tail) context binder.ty outer.ty var
    context := consCtx outer.ty context
  return (← mkAppM ``Syntax.Core.Val.var #[var], binder.ty)

inductive View where
  | val (ty : Expr)
  | code (grade ty : Expr)
  | args (types : Expr)
  | other

def viewType (type : Expr) : MetaM (Option (Expr × View)) := do
  let type ← whnfR (← instantiateMVars type)
  let type ← if type.isAppOf ``Syntax.Core.Phrase then pure type else whnfD type
  match type.getAppFnArgs with
  | (``Syntax.Core.Phrase, #[context, judgment]) =>
      let judgment ← whnfR judgment
      let judgment ← if judgment.isAppOf ``Syntax.Core.Judgment.val ||
          judgment.isAppOf ``Syntax.Core.Judgment.code ||
          judgment.isAppOf ``Syntax.Core.Judgment.args then
        pure judgment
      else whnfD judgment
      match judgment.getAppFnArgs with
      | (``Syntax.Core.Judgment.val, #[ty]) => return some (context, .val ty)
      | (``Syntax.Core.Judgment.code, #[grade, ty]) => return some (context, .code grade ty)
      | (``Syntax.Core.Judgment.args, #[types]) => return some (context, .args types)
      | _ => return some (context, .other)
  | _ => return none

def mkCodeType (context grade ty : Expr) : Expr :=
  mkApp2 (const ``Syntax.Core.Phrase) context (mkApp2 (const ``Syntax.Core.Judgment.code) grade ty)

def freshTy : MetaM Expr := mkFreshExprMVar (some tyConst)
def freshGrade : MetaM Expr := mkFreshExprMVar (some gradeConst)

partial def weakeningDepth? (rename : Expr) : Option Nat :=
  let rename := rename.consumeMData.eta
  if rename.isAppOfArity ``Syntax.Binding.Renaming.weaken 2 then some 1
  else if rename.isAppOfArity ``Syntax.Binding.Renaming.skip 4 then
    (weakeningDepth? rename.appArg!).map (· + 1)
  else none

def binderRenaming (base : Expr) (binders : List Binder) (keep : Nat → Bool := fun _ => false) :
    MetaM (Option Expr) := do
  let depth := binders.length
  let mut rename : Option Expr := none
  let mut source := base
  let mut target := base
  for binder in binders.reverse, offset in [0:depth] do
    let index := depth - 1 - offset
    if keep index then
      if let some inner := rename then
        rename := some (← mkAppOptM ``Syntax.Binding.Renaming.lift #[source, target, binder.ty, inner])
      source := consCtx binder.ty source
    else
      rename := some (← match rename with
        | none => mkAppOptM ``Syntax.Binding.Renaming.weaken #[target, binder.ty]
        | some inner => mkAppOptM ``Syntax.Binding.Renaming.skip #[source, target, binder.ty, inner])
    target := consCtx binder.ty target
  return rename

def renamePhrase (phrase : Expr) (rename : Option Expr) : MetaM Expr := do
  match rename with
  | none => return phrase
  | some built =>
      if built.isAppOfArity ``Syntax.Binding.Renaming.weaken 2 then
        return ← mkAppM ``Syntax.Core.Phrase.weaken #[built.appArg!, phrase]
      mkAppM ``Syntax.Core.Phrase.rename #[phrase, built]

def weakenInto (scope : Scope) (ref : Syntax) (phrase context : Expr) : MetaM Expr := do
  if ← isDefEq context scope.ctx then return phrase
  for dropped in [1:scope.binders.length + 1] do
    if ← isDefEq context (ctxOf (scope.binders.drop dropped) scope.base) then
      return ← renamePhrase phrase (← binderRenaming context (scope.binders.take dropped))
  if (← whnfR (← instantiateMVars context)).isAppOf ``List.nil then
    let empty := mkApp (const ``Syntax.Binding.Substitution.empty) scope.ctx
    let assignment := mkApp3 (const ``Syntax.Binding.Assignment.base) scope.ctx nilCtx empty
    return ← mkAppM ``Syntax.Core.Phrase.call #[phrase, assignment]
  throwErrorAt ref "this phrase lives in context {← ppCtx context}, which is not an outer \
    part of the context here, {← ppCtx scope.ctx}"

partial def openEntries? (context base : Expr) (fuel : Nat := depthLimit) :
    MetaM (Option (List Expr)) := do
  if ← isDefEq context base then return some []
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      match (← whnfR (← instantiateMVars context)).getAppFnArgs with
      | (``List.cons, #[_, ty, rest]) =>
          let some rest ← openEntries? rest base fuel | return none
          return some (ty :: rest)
      | _ => return none

def readThroughAlias (value ty : Expr) : MetaM (Expr × Expr) := do
  let reduced ← whnf ty
  let value := match value.getAppFnArgs with
    | (``Syntax.Core.Val.var, #[context, _, var]) =>
        mkApp3 (const ``Syntax.Core.Val.var) context reduced var
    | _ => value
  return (value, reduced)

def tensorParts? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  match (← whnfR (← instantiateMVars ty)).getAppFnArgs with
  | (``Syntax.Type.Ty.tensor, #[shape, element]) => return some (shape, element)
  | _ => return none

def rankOne? (shape : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars shape)).getAppFnArgs with
  | (``List.cons, #[_, extent, rest]) =>
      if (← whnfR rest).isAppOf ``List.nil then return some extent else return none
  | _ => return none

def firstOrderIndexType? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← instantiateMVars type)
  unless type.isAppOfArity ``Syntax.FirstOrder 1 do return none
  return some type.appArg!

def firstOrderEvidence? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  if ty.hasMVar then return none
  let target := mkApp (const ``Syntax.FirstOrder) ty
  for declaration in ← getLCtx do
    if ← withNewMCtxDepth (isDefEq declaration.type target) then return some declaration.toExpr
  let found ← whnf (mkApp (const ``Syntax.FirstOrderDecision.firstOrder?) ty)
  unless found.isAppOfArity ``Option.some 2 do return none
  return some (← mkAppM ``PLift.down #[found.appArg!])

def decided? (decision : Expr) : MetaM (Option Expr) := do
  match (← whnf decision).getAppFnArgs with
  | (``Option.some, #[_, evidence]) => return some evidence
  | _ => return none

def keyEvidence? (ty : Expr) : MetaM (Option Expr) := do
  decided? (mkApp (const ``Syntax.Core.Key.infer) (← instantiateMVars ty))

def firstOrderType (ty : Expr) : MetaM Bool := do
  return (← firstOrderEvidence? ty).isSome

def surfaceNameChildren (scope : Scope) (stx : Syntax) : Array (Scope × Syntax) := Id.run do
  unless stx.getKind == ``chTerm do return (surfaceNameArgs stx).map (scope, ·)
  if scope.quotation.isSome then return #[]
  let bound := chTermBoundNames stx
  let scope :=
    { scope with binders := scope.binders.filter fun binder => !bound.contains binder.name }
  return #[(scope, stx.getArg 2)]

def escapedNameTag : Name := `RePPL.Ch.escapedName

partial def rejectSurfaceNames (scope : Scope) (stx : Syntax) : TermElabM Unit := do
  if stx.isIdent then
    if let some binder := (scope.binders ++ scope.forbidden).find?
        (·.name.isPrefixOf stx.getId.eraseMacroScopes) then
      throwErrorAt stx (MessageData.tagged escapedNameTag
        m!"`{binder.name}` is a λCh variable of type `{← ppTy binder.ty}`. The Lean \
        expression around it is evaluated when the program is built, before `{binder.name}` \
        has a value. Only λCh forms may mention it.")
  for (scope, child) in surfaceNameChildren scope stx do
    rejectSurfaceNames scope child

partial def mentionsSurfaceName (scope : Scope) (stx : Syntax) : Bool :=
  (stx.isIdent &&
      (scope.binders ++ scope.forbidden).any (·.name.isPrefixOf stx.getId.eraseMacroScopes)) ||
    (surfaceNameChildren scope stx).any fun (scope, child) => mentionsSurfaceName scope child

def readsNatMatch (scope : Scope) (stx : Syntax) : Bool :=
  match natMatchKey? stx with
  | some key => !scope.recursiveTables.isEmpty || mentionsSurfaceName scope key
  | none => false

partial def withScopedQuotes {α : Type} (scope : Scope) (stx : Syntax)
    (elaborate : Syntax → TermElabM α) : TermElabM α := do
  let some quotation := scope.quotation | elaborate stx
  if stx.getKind == ``chTerm then
    return ← Term.elabToSyntax (quotation (scope.binders ++ scope.forbidden) stx)
      (fun prepared => elaborate prepared) (ref := stx)
  let .node info kind arguments := stx | elaborate stx
  let rec prepare (remaining : List Syntax) (prepared : Array Syntax) : TermElabM α := do
    match remaining with
    | [] => elaborate (.node info kind prepared)
    | child :: rest =>
      withScopedQuotes scope child fun child => prepare rest (prepared.push child)
  prepare arguments.toList #[]

def elabScopedValueType (scope : Scope) (annotation : Syntax) : TermElabM Expr := do
  rejectSurfaceNames scope annotation
  withScopedQuotes scope annotation elabValueType

def expectTy (ref : Syntax) (what : MessageData) (actual expected : Expr) : MetaM Unit := do
  unless ← isDefEq actual expected do
    throwErrorAt ref "{what} has type `{← ppTy actual}`, but `{← ppTy expected}` is \
      needed here"

def rejectBranching (statement : Syntax) : TermElabM Unit := do
  if statement.isOfKind ``Parser.Term.doUnless then
    throwErrorAt statement "Write `if !flag then …` for a conditional action in λCh."
  if statement.isOfKind ``Parser.Term.doIf then
    throwErrorAt statement "A λCh `if` tests a Boolean. To branch on a pattern, use `match`."

def Scope.shadowsHead (scope : Scope) (stx : Syntax) : Bool :=
  (headName? stx).any fun name => scope.binders.any (·.name.isPrefixOf name)

def expandNotation? (scope : Scope) (kind : SyntaxNodeKind) (stx : Syntax) :
    TermElabM (Option Syntax) := do
  if scope.shadowsHead stx then return none
  let keyword := match kind with
    | ``Expand.valueNotation => "ch_value_notation% "
    | ``Expand.codeNotation => "ch_code_notation% "
    | _ => "ch_statement_notation% "
  let wrapped := Syntax.node (SourceInfo.fromRef stx) kind #[mkAtom keyword, stx]
  withRef stx <| liftMacroM (expandMacro? wrapped)

def ascription? (stx : Syntax) (scope? : Option Scope := none) :
    TermElabM (Option (Syntax × Expr)) := do
  unless stx.getKind == ``Parser.Term.typeAscription && (stx.getArg 3).getNumArgs == 1 do
    return none
  let annotation := (stx.getArg 3).getArg 0
  let elaborate := match scope? with
    | none => elabValueType annotation
    | some scope => elabScopedValueType scope annotation
  let some ty ← observing? (withoutErrToSorryImp elaborate)
    | return none
  return some (stx.getArg 1, ty)

partial def holdKnownPositive (stx : Syntax) : TermElabM Syntax := do
  let stx ← match stx with
    | .node info kind arguments => pure (.node info kind (← arguments.mapM holdKnownPositive))
    | _ => pure stx
  if stx.getKind == ``Parser.Term.typeAscription &&
      (headName? (unparen (stx.getArg 1))).any (fun name => name == `exp || name == `π) then
    if let some (value, ty) ← ascription? stx then
      if Leaf.hasDomain (← whnf ty) .positive then return stx.setArg 1 (holdPositiveHead value)
  return stx

def expandStatement? (scope : Scope) (statement : Syntax) : TermElabM (Option (List Syntax)) := do
  let statement ← holdKnownPositive statement
  let statement := if scope.binders.any (·.name == `exp) then holdName `exp statement else statement
  let some expanded ← expandNotation? scope ``Expand.statementNotation statement | return none
  unless expanded.getKind == ``Parser.Term.do do
    throwErrorAt statement "a statement rule must return a `do` block"
  return some (doElems (expanded.getArg 1))

def recordTaken (term : Expr) : TermElabM Unit := do
  if let some declaration ← getDeclName? then
    let term ← instantiateMVars term
    modifyEnv (Registry.Provenance.takenTerms.addEntry · (declaration, term))

structure Elaborators where
  val : Scope → Syntax → Option Expr → TermElabM (Expr × Expr)
  code : Scope → Syntax → (expected? : Option Expr := none) → TermElabM (Expr × Expr × Expr)
  seq : Scope → List Syntax → (expected? : Option Expr := none) → TermElabM (Expr × Expr × Expr)
  valueForm : Name → Scope → Syntax → Option Expr → TermElabM (Option (Expr × Expr))
  codeForm : Name → Scope → Syntax → Option Expr → TermElabM (Option (Expr × Expr × Expr))
  loopForm : Scope → Syntax → List Syntax → List Syntax → Option Expr →
    TermElabM (Expr × Expr × Expr)
  deriving Inhabited

abbrev ValueForm := Elaborators → Scope → Syntax → Option Expr → TermElabM (Option (Expr × Expr))

abbrev CodeForm :=
  Elaborators → Scope → Syntax → Option Expr → TermElabM (Option (Expr × Expr × Expr))

abbrev LoopForm :=
  Elaborators →
    Scope →
    Syntax →
    List Syntax →
    List Syntax →
    Option Expr →
    TermElabM (Expr × Expr × Expr)

structure Forms where
  value : Name → Option ValueForm := fun _ => none
  code : Name → Option CodeForm := fun _ => none
  loop : Option LoopForm := none

def refuseForm {α : Type} (stx : Syntax) (key : Name) : TermElabM α :=
  throwErrorAt stx "the surface form `{key}` builds a program provider's constant, and this \
    module imports only `RePPL.Ch.Surface.Core`. Import `RePPL.Ch.Surface`, or call that \
    constant as a builder."

partial def Forms.elaborators (forms : Forms)
    (val : Scope → Syntax → Option Expr → TermElabM (Expr × Expr))
    (code : Scope → Syntax → (expected? : Option Expr := none) → TermElabM (Expr × Expr × Expr))
    (seq : Scope →
      List Syntax →
      (expected? : Option Expr := none) →
      TermElabM (Expr × Expr × Expr)) : Elaborators where
  val := val
  code s x e := code s x e
  seq s x e := seq s x e
  valueForm key scope stx expected? := do
    let some form := forms.value key | refuseForm stx key
    form (forms.elaborators val (fun s x e => code s x e) (fun s x e => seq s x e)) scope stx expected?
  codeForm key scope stx expected? := do
    let some form := forms.code key | refuseForm stx key
    form (forms.elaborators val (fun s x e => code s x e) (fun s x e => seq s x e)) scope stx expected?
  loopForm scope statement declarations rest expected? := do
    let some form := forms.loop | refuseForm statement `for
    form (forms.elaborators val (fun s x e => code s x e) (fun s x e => seq s x e)) scope statement declarations rest expected?

def opaqueGrade (grade : Expr) : MetaM Bool := do
  let grade ← whnf (← instantiateMVars grade)
  return !(grade.isMVar || grade.isConstOf ``Syntax.Type.Grade.prob || grade.isConstOf ``Syntax.Type.Grade.sfin)

def readsOpaque (scope : Scope) (grade : Expr) : MetaM Bool := do
  unless ← opaqueGrade grade do return false
  if let some reached := scope.opaqueReached then reached.set true
  return scope.opaqueGrades

def atOpaqueGrade (scope : Scope) (code grade target : Expr) : MetaM (Expr × Expr) := do
  if (← readsOpaque scope target) &&
      (← whnf (← instantiateMVars grade)).isConstOf ``Syntax.Type.Grade.prob then
    return (← mkAppM ``Syntax.Core.Code.atGrade #[target, code], target)
  return (code, grade)

def sequence (scope : Scope) (source left body right : Expr) : MetaM (Expr × Expr) := do
  if ← readsOpaque scope left then
    let (read, grade) ← atOpaqueGrade scope body right left
    if ← isDefEq grade left then return (← mkAppM ``Syntax.Core.Code.seq #[source, read], left)
  return (← mkAppM ``Syntax.Core.Code.bind #[source, body], mkApp2 (const ``Syntax.Type.Grade.join) left right)

def isProb (grade : Expr) : MetaM Bool :=
  withNewMCtxDepth (isDefEq grade (const ``Syntax.Type.Grade.prob))

def stateType : List Expr → Expr
  | [] => const ``Syntax.Type.Ty.unit
  | [ty] => ty
  | ty :: rest => mkApp2 (const ``Syntax.Type.Ty.product) ty (stateType rest)

def stateValue (context : Expr) : List Expr → MetaM Expr
  | [] => mkAppOptM ``Syntax.Core.Val.unit #[some context]
  | [value] => return value
  | value :: rest => do mkAppM ``Syntax.Core.Val.pair #[value, ← stateValue context rest]

def bindingBody (name : Name) (mutable : Bool) (body : Expr) (reassigns? : Option Nat := none)
    (stateAlias := false) : Expr :=
  let data := KVMap.empty.setName binderKey name.eraseMacroScopes
  let data := if stateAlias then data.setBool stateAliasKey true else data
  let data := if mutable then data.setBool mutableKey true else data
  mkMData (match reassigns? with
    | some index => data.setNat reassignsKey index
    | none => data) body

def parameterBody (name : Name) (term : Expr) : Expr :=
  mkMData (KVMap.empty.setName parameterNameKey name.eraseMacroScopes) term

def gradeAdvice (actual expected : Expr) : MetaM MessageData := do
  let actual ← whnf actual
  let expected ← whnf expected
  if actual.isConstOf ``Syntax.Type.Grade.sfin && expected.isConstOf ``Syntax.Type.Grade.prob then
    return m!"This block scores or lifts, so its grade is `sfin`, and the declared type asks \
      for `prob`. `normalize` turns an `sfin` block into a `prob` one."
  if actual.isConstOf ``Syntax.Type.Grade.prob && expected.isConstOf ``Syntax.Type.Grade.sfin then
    return m!"This block has grade `prob`, and the declared type asks for `sfin`. Write `lift` \
      in front of it."
  return m!"This block has grade `{← ppGrade actual}`, and the declared type asks for \
    `{← ppGrade expected}`."

end RePPL.Ch.Surface.Core

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
