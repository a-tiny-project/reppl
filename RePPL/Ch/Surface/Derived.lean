module
import RePPL.Ch.Registry.Provenance

public import RePPL.Ch.Surface.Core
public import RePPL.Ch.Surface.Recursive
public meta import RePPL.Ch.Surface.Recursive
public import RePPL.Ch.Surface.Derived.Fold
public import RePPL.Ch.Surface.Derived.RetryWithin
public import RePPL.Ch.Surface.Derived.Index
public import RePPL.Ch.Surface.Derived.IndexFold
public import RePPL.Ch.Surface.Derived.Memo
public import RePPL.Ch.Surface.Derived.Normalize
public import RePPL.Ch.Surface.Derived.Retry
public import RePPL.Ch.Surface.Derived.Basic
public import RePPL.Ch.Surface.Derived.Complement
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Surface.Derived.Declared.Term
public import RePPL.Ch.Surface.Derived.Declared.Family
public import RePPL.Ch.Surface.Derived.IndexRange
public import RePPL.Ch.Surface.Derived.Recompute
public import RePPL.Ch.Surface.Derived.TensorOps
public meta import RePPL.Ch.Surface.Core
public meta import RePPL.Ch.Surface.Derived.Declared.Family
public meta import RePPL.Ch.Surface.Derived.IndexRange

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived

open Lean Elab Term Meta

/-- Build the `FiniteKey` witness a reified type admits. The finite-key
expansion draws each entry eagerly. The continuous core memoizer also admits
`nat` and finite-shaped tensors of countable elements. -/
partial def finiteKeyEvidence? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars ty)).getAppFnArgs with
  | (``Syntax.Type.Ty.unit, _) => return some (Core.const ``Memo.FiniteKey.unit)
  | (``Syntax.Type.Ty.bool, _) => return some (Core.const ``Memo.FiniteKey.bool)
  | (``Syntax.Type.Ty.index, #[shape]) =>
      return some (mkApp (Core.const ``Memo.FiniteKey.index) shape)
  | (``Syntax.Type.Ty.product, #[left, right]) =>
      let some left ← finiteKeyEvidence? left | return none
      let some right ← finiteKeyEvidence? right | return none
      return some (← mkAppM ``Memo.FiniteKey.product #[left, right])
  | (``Syntax.Type.Ty.sum, #[left, right]) =>
      let some left ← finiteKeyEvidence? left | return none
      let some right ← finiteKeyEvidence? right | return none
      return some (← mkAppM ``Memo.FiniteKey.sum #[left, right])
  -- `FiniteKey` has no other former: a natural, a tensor and a declaration
  -- are countable keys, which `mem` reads through `keyEvidence?`.
  | _ => return none

/-- `loop m` retries the elaborated attempt `m` until it succeeds via
`Code.promote (Retry.retry m)`, and `retry n m` at most `n` times via
`Code.promote (RetryWithin.retryWithin (nat n) m)`. Both preserve `.prob` grade. -/
def loopOf (scope : Core.Scope) (attempt : Syntax) (budget? : Option Syntax)
    (term grade ty : Expr) : TermElabM (Expr × Expr × Expr) := do
  let keyword := if budget?.isSome then "retry" else "loop"
  unless ← isDefEq grade (Core.const ``Syntax.Type.Grade.prob) do
    throwErrorAt attempt "`{keyword}` retries a `prob` attempt, and this one is `{← Core.ppGrade grade}`"
  let payload ← mkFreshExprMVar (some Core.tyConst)
  unless ← isDefEq ty (mkApp2 (Core.const ``Syntax.Type.Ty.sum) (Core.const ``Syntax.Type.Ty.unit) payload) do
    throwErrorAt attempt "`{keyword}` retries an attempt that returns `Option τ`, whose \
      `none` is a failed attempt, and this one returns `{← Core.ppTy ty}`"
  match budget? with
  | none =>
      let retried ← mkAppM ``Retry.retry #[term]
      return (← mkAppM ``Syntax.Core.Code.promote #[retried], Core.const ``Syntax.Type.Grade.prob,
        ← instantiateMVars payload)
  | some budget =>
      if let some binder := scope.binders.find? (fun binder =>
          Core.mentionsSurfaceName { scope with binders := [binder] } budget) then
        throwErrorAt budget "the retry budget is fixed when the program is built, and \
        `{binder.name}` is a λCh variable"
      Core.rejectSurfaceNames scope budget
      let count ← Core.withScopedQuotes scope budget fun budget =>
        elabTermEnsuringType budget (some (Core.const ``Nat))
      let fuel ← mkAppOptM ``Syntax.Core.Phrase.nat #[some scope.ctx, some count]
      let retried ← mkAppM ``RetryWithin.retryWithin #[fuel, term]
      return (← mkAppM ``Syntax.Core.Code.promote #[retried], Core.const ``Syntax.Type.Grade.prob,
        ← instantiateMVars ty)

/-- The canonical state-loop retry builders keep their `sfin` grade. Bounded
retry reads its fuel as a runtime value in the attempt's captured context. -/
def retryOf (attempt : Syntax) (term grade ty : Expr) (fuel? : Option Expr := none) :
    TermElabM (Expr × Expr × Expr) := do
  let keyword := if fuel?.isSome then "retryWithin" else "retry"
  unless ← isDefEq grade (Core.const ``Syntax.Type.Grade.prob) do
    throwErrorAt attempt "`{keyword}` retries a `prob` attempt, and this one is `{← Core.ppGrade grade}`"
  let payload ← mkFreshExprMVar (some Core.tyConst)
  unless ← isDefEq ty (mkApp2 (Core.const ``Syntax.Type.Ty.sum) (Core.const ``Syntax.Type.Ty.unit) payload) do
    throwErrorAt attempt "`{keyword}` retries an attempt that returns `Option τ`, whose \
      `none` is a failed attempt, and this one returns `{← Core.ppTy ty}`"
  match fuel? with
  | none =>
      return (← mkAppM ``Retry.retry #[term], Core.const ``Syntax.Type.Grade.sfin, ← instantiateMVars payload)
  | some fuel =>
      return (← mkAppM ``RetryWithin.retryWithin #[fuel, term], Core.const ``Syntax.Type.Grade.sfin,
        ← instantiateMVars ty)

/-- The attempt of a `loop` or `retry`, read against the `Option τ` its result
type fixes, so an injection such as `some x` inside it needs no ascription. An
attempt that fails against that type is read again without it, so `loopOf` can
say that an attempt must return an option. If that also fails, the first error
stands. -/
def elabAttempt (elabs : Core.Elaborators) (scope : Core.Scope) (attempt : Syntax)
    (expected? : Option Expr) : TermElabM (Expr × Expr × Expr) := do
  let some expected := expected? | elabs.code scope attempt
  let saved ← saveState
  try elabs.code scope attempt (some expected)
  catch error =>
    saved.restore
    let some elaborated ← observing? (elabs.code scope attempt) | throw error
    return elaborated

def elabMem (elabs : Core.Elaborators) (scope : Core.Scope) (ref body : Syntax) :
    TermElabM (Expr × Expr × Expr) := do
  let some (name, annotation?, body) ← liftMacroM (Core.unaryFun? body true)
    | throwErrorAt ref "`mem` takes one function of its bound variable, as in \
        `mem fun x => …`"
  let some annotation := annotation?
    | throwErrorAt ref "`mem` reads its key type from an annotation, as in \
        `mem fun (k : 𝔹) => …`. Nothing else names it."
  let bound ← Core.elabScopedValueType scope annotation
  let (term, grade, ty) ← elabs.code (← scope.push name.getId bound name) body
  unless ← isDefEq grade (Core.const ``Syntax.Type.Grade.prob) do
    throwErrorAt body "`mem` memoizes a `prob` computation, and this body is \
      `{← Core.ppGrade grade}`."
  let some evidence ← Core.keyEvidence? bound
    | throwErrorAt annotation "`mem` keys its table by a countable type, and \
        `{← Core.ppTy bound}` is not one. Countable types are `Unit`, `𝔹`, `ℕ`, an index, \
        products, sums and tensors of them, and declarations whose fields are."
  unless (← finiteKeyEvidence? bound).isSome || (← Core.firstOrderType ty) do
    throwErrorAt body "`mem` at a countable key tabulates first-order results, and \
      `{← Core.ppTy ty}` is not first order."
  let body := Core.parameterBody name.getId term
  return (← mkAppM ``Syntax.Core.Code.mem #[evidence, body], Core.const ``Syntax.Type.Grade.prob,
    mkApp2 (Core.const ``Syntax.Type.Ty.arrow) bound ty)

/-- A declared type read off its `Ty`: its block, parameters, sort, children and
fields. -/
structure DeclaredType where
  block : Syntax.Declared.Store.Block
  parameters : Array Expr
  sort : Nat
  children : Expr
  fields : Expr

def declaredType? (ty : Expr) : MetaM (Option DeclaredType) := do
  let ty ← whnfR (← instantiateMVars ty)
  let (``Syntax.Type.Ty.data, #[children, fields, sort]) := ty.getAppFnArgs | return none
  let some name := children.constName? | return none
  let some block := (Syntax.Declared.Store.blocks.getState (← getEnv)).find? (·.children == name)
    | return none
  unless fields.isAppOf block.fields do return none
  let some sort ← evalNat (← instantiateMVars sort) |>.run | return none
  return some { block, parameters := fields.getAppArgs, sort, children, fields }

/-- The field types of a constructor, one per field it writes. -/
def declaredFieldTypes (children fields : Expr) (constructor : Syntax.Declared.Store.Constructor) :
    MetaM (Array Expr) := do
  let mut list ← whnfD
    (mkApp3 (Core.const ``Syntax.Type.Fields.at) children fields (mkNatLit constructor.sort))
  for _ in [0:constructor.index] do
    let (``Syntax.Type.FieldList.cons, #[_, _, _, tail]) := list.getAppFnArgs
      | throwError "`{Core.declaredName constructor.name}` is not in its declaration's fields"
    list ← whnfD tail
  let (``Syntax.Type.FieldList.cons, #[_, _, field, _]) := list.getAppFnArgs
    | throwError "`{Core.declaredName constructor.name}` is not in its declaration's fields"
  let count := constructor.fieldCount
  if count == 0 then return #[]
  let mut types := #[]
  let mut rest := field
  for _ in [0:count - 1] do
    let (``Syntax.Type.Ty.product, #[left, right]) := (← whnfR rest).getAppFnArgs
      | throwError "`{Core.declaredName constructor.name}`'s fields are not a product"
    types := types.push left
    rest := right
  return types.push rest

/-- The right-nested product of values, with no wrapper on the last, and unit
for none. -/
def productValue (scope : Core.Scope) (values : Array (Expr × Expr)) : MetaM (Expr × Expr) := do
  let some (last, lastTy) := values.back?
    | return (← mkAppOptM ``Syntax.Core.Val.unit #[scope.ctx], Core.const ``Syntax.Type.Ty.unit)
  values.pop.foldrM (init := (last, lastTy)) fun (value, ty) (rest, restTy) => do
    return (← mkAppM ``Syntax.Core.Val.pair #[value, rest], mkApp2 (Core.const ``Syntax.Type.Ty.product) ty restTy)

/-- The right-nested product of types, with no wrapper on the last, and unit for
none. -/
def productType (types : Array Expr) : Expr :=
  match types.back? with
  | none => Core.const ``Syntax.Type.Ty.unit
  | some last =>
      types.pop.foldr (fun ty rest => mkApp2 (Core.const ``Syntax.Type.Ty.product) ty rest) last

/-- A constructor's part type: its fields, then its children typed `child`. -/
def declaredPartType (fieldTypes : Array Expr) (childTypes : Array Expr) : Expr :=
  if childTypes.isEmpty then productType fieldTypes
  else
    mkApp2 (Core.const ``Syntax.Type.Ty.product) (productType fieldTypes) (productType childTypes)

/-- A constructor applied to its arguments. -/
def elabConstructor (elabs : Core.Elaborators) (scope : Core.Scope) (ref : Syntax)
    (block : Syntax.Declared.Store.Block) (constructor : Syntax.Declared.Store.Constructor)
    (arguments : Array Syntax) (expected? : Option Expr) (layerSeed? : Option Expr := none) :
    TermElabM (Expr × Expr) := do
  let sortName := block.sorts[constructor.sort]!
  let (parameters, _, _) ← forallMetaTelescope (← inferType (Core.const sortName))
  let dataTy := mkAppN (Core.const sortName) parameters
  let expectedData? := if layerSeed?.isSome then scope.generation.map Prod.fst else expected?
  if let some expected := expectedData? then
    unless ← isDefEq expected dataTy do
      throwErrorAt ref "`{Core.declaredName constructor.name}` builds a value of \
        `{Core.declaredName sortName}`, and \
        `{← Core.ppTy expected}` is needed here"
  unless arguments.size == constructor.arguments.size do
    throwErrorAt ref "`{Core.declaredName constructor.name}` takes {constructor.arguments.size} \
      {if constructor.arguments.size == 1 then "argument" else "arguments"}, and \
      {arguments.size} {if arguments.size == 1 then "is" else "are"} written here"
  let children := Core.const block.children
  let fields := mkAppN (Core.const block.fields) parameters
  let fieldTypes ← declaredFieldTypes children fields constructor
  let mut fieldValues := #[]
  let mut childValues := #[]
  for (argument, kind) in arguments.zip constructor.arguments do
    let wanted ← instantiateMVars <|
      match kind with
      | some child => layerSeed?.getD (mkAppN (Core.const block.sorts[child]!) parameters)
      | none => fieldTypes[fieldValues.size]!
    let (value, actual) ← elabs.val scope argument (some wanted)
    unless ← isDefEq actual wanted do
      throwErrorAt argument "this argument of `{Core.declaredName constructor.name}` has type \
        `{← Core.ppTy actual}`, \
        and `{← Core.ppTy wanted}` is needed"
    match kind with
    | some _ => childValues := childValues.push (value, wanted)
    | none => fieldValues := fieldValues.push (value, wanted)
  let parameters ← parameters.mapM instantiateMVars
  if parameters.any (·.hasExprMVar) then
    throwErrorAt ref "`{Core.declaredName constructor.name}` does not say which \
      `{Core.declaredName sortName}` it builds. Ascribe \
      it, as in `({ref} : {Core.declaredName sortName} …)`."
  let fields ← instantiateMVars fields
  let (fieldValue, _) ← productValue scope fieldValues
  let part ← if childValues.isEmpty then pure fieldValue else do
    let (childValue, _) ← productValue scope childValues
    mkAppM ``Syntax.Core.Val.pair #[fieldValue, childValue]
  let sort := mkNatLit constructor.sort
  let child := match layerSeed? with
    | none => mkApp2 (Core.const ``Syntax.Type.Ty.data) children fields
    | some seed => mkApp (Core.const ``Declared.Family.seedTypes) seed
  let parts := mkApp4 (Core.const ``Declared.Term.parts) children fields child sort
  let bound := Reflect.natLe (constructor.index + 1) block.constructors[constructor.sort]!.size
  match layerSeed? with
  | none =>
      let term ← mkAppOptM ``Declared.Term.construct
        #[scope.ctx, children, fields, sort, mkNatLit constructor.index, bound, part]
      return (term, mkAppN (Core.const sortName) parameters)
  | some _ =>
      let term ← mkAppOptM ``Declared.Term.inject
        #[scope.ctx, parts, mkNatLit constructor.index, bound, part]
      let result := mkApp (Core.const ``Syntax.Type.Ty.sumOf) parts
      if let some expected := expected? then Core.expectTy ref m!"this layer" result expected
      return (term, result)

def elabLayer (elabs : Core.Elaborators) (scope : Core.Scope) (ref source : Syntax)
    (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  let some (_, seed) := scope.generation
    | throwErrorAt ref "`layer` is only available inside a generation coalgebra"
  let source := if source.getKind == ``Parser.Term.paren then source[1] else source
  let (head, arguments) := (Core.appParts? source).getD (source, #[])
  let some (block, constructor) ← Core.declaredConstructor? head
    | throwErrorAt source "`layer` takes one declared constructor applied to its fields and child seeds"
  elabConstructor elabs scope ref block constructor arguments expected? (some seed)

/-- Projections from a constructor's payload to its arguments in source
order. Each step chooses the first (`true`) or second component. -/
def declaredPaths (constructor : Syntax.Declared.Store.Constructor) : Array (List Bool) := Id.run do
  let fieldCount := constructor.fieldCount
  let childCount := constructor.children.size
  let path (field : Bool) (position count : Nat) :=
    let base := if childCount == 0 then [] else [field]
    let last := if position + 1 < count then [true] else []
    base ++ List.replicate position false ++ last
  let mut paths := #[]
  let mut field := 0
  let mut child := 0
  for kind in constructor.arguments do
    if kind.isSome then
      paths := paths.push (path false child childCount)
      child := child + 1
    else
      paths := paths.push (path true field fieldCount)
      field := field + 1
  return paths

/-- The projection of each argument of a constructor's part, in source order. -/
def declaredComponents (part : Term) (constructor : Syntax.Declared.Store.Constructor) :
    TermElabM (Array Term) :=
  (declaredPaths constructor).mapM fun path =>
    path.foldlM (init := part) fun term first =>
      if first then `(($term).1) else `(($term).2)

/-- `body` with each named binder of an alternative bound to its projection of
`part`, by `let` in a value and by `do let` in a computation. -/
def bindDeclaredParts (part : Term) (constructor : Syntax.Declared.Store.Constructor)
    (binders : Array Syntax) (body : Syntax) (value : Bool) : TermElabM Syntax := do
  let components ← declaredComponents part constructor
  let mut body : Term := ⟨body⟩
  for (binder, term) in (binders.zip components).reverse do
    unless binder.isIdent do continue
    body ← if value then `(let $(⟨binder⟩):ident := $term; $body)
      else `(do let $(⟨binder⟩):ident := $term; $body:term)
  return body

/-- The private name of an alternative's part, which no source identifier writes. -/
def declaredPartName (position : Nat) : Name := .num `ch_part position

/-- The private name of the sum the later alternatives case on. -/
def declaredRestName (position : Nat) : Name := .num `ch_rest position

/-- The alternatives of one sort, ordered by constructor and checked for
coverage, with their constructors. -/
def declaredArms (ref : Syntax) (block : Syntax.Declared.Store.Block) (sort : Nat)
    (alternatives : Array (Syntax.Declared.Store.Constructor × Array Syntax × Syntax)) :
    TermElabM (Array (Syntax.Declared.Store.Constructor × Array Syntax × Syntax)) := do
  let constructors := block.constructors[sort]!
  constructors.mapM fun constructor => do
    let matching := alternatives.filter (·.1.name == constructor.name)
    let some alternative := matching[0]?
      | throwErrorAt ref "this `match` has no alternative for `{Core.declaredName constructor.name}`"
    if matching.size > 1 then
      throwErrorAt ref "this `match` has two alternatives for `{Core.declaredName constructor.name}`"
    let (_, binders, _) := alternative
    unless binders.size == constructor.arguments.size do
      throwErrorAt ref "`{Core.declaredName constructor.name}` takes {constructor.arguments.size} \
        {if constructor.arguments.size == 1 then "argument" else "arguments"}, and its pattern \
        binds {binders.size}"
    return alternative

/-- An elaborator of one value arm in the scope with its part bound, in place of
the arm's body bound to its part. -/
abbrev DeclaredArm :=
  Syntax.Declared.Store.Constructor → Array Syntax → Syntax → Core.Scope → TermElabM (Expr × Expr)

/-- The constructor equation made true by a declared pattern match. -/
def declaredMatchFact (scope : Core.Scope) (tree : Expr) (declared : DeclaredType)
    (constructor : Syntax.Declared.Store.Constructor) : TermElabM Core.Scope := do
  if scope.recursiveTables.isEmpty then return scope
  let (part, _) ← Core.mkVar scope 0
  let bound ← mkDecideProof (← mkAppM ``LT.lt
    #[mkNatLit constructor.index, mkNatLit declared.block.constructors[declared.sort]!.size])
  let constructed ← mkAppOptM ``Declared.Term.construct
    #[some scope.ctx, some declared.children, some declared.fields,
      some (mkNatLit declared.sort), some (mkNatLit constructor.index), some bound, some part]
  scope.withFact (← mkAppM ``Syntax.Core.PathFacts.equalTo #[tree, constructed])

/-- Value arms from `position` on, the first in `scope`. -/
partial def elabDeclaredValueArms (elabs : Core.Elaborators) (scope : Core.Scope) (ref : Syntax)
    (alternatives : Array (Syntax.Declared.Store.Constructor × Array Syntax × Syntax))
    (partTypes : Array Expr) (position : Nat) (expected? : Option Expr)
    (arm? : Option DeclaredArm := none)
    (matched? : Option (Expr × DeclaredType) := none) : TermElabM (Expr × Expr) := do
  let partTy := partTypes[position]!
  let (constructor, binders, body) := alternatives[position]!
  let partName := declaredPartName position
  let armScope ← scope.push partName partTy ref
  let armScope ← match matched? with
    | none => pure armScope
    | some (tree, declared) => declaredMatchFact armScope tree declared constructor
  let (arm, resultTy) ← match arm? with
    | some elabArm => elabArm constructor binders body armScope
    | none =>
        do
          let body ← bindDeclaredParts ⟨mkIdent partName⟩ constructor binders body true
          elabs.val armScope body expected?
  if let some expected := expected? then
    Core.expectTy body m!"this alternative's result" resultTy expected
  if position + 1 == partTypes.size then
    return (← mkAppOptM ``Declared.Term.Arms.last #[resultTy, scope.ctx, partTy, arm], resultTy)
  let restTypes := (partTypes.extract (position + 1) partTypes.size).toList
  let restList ← mkListLit (Core.const ``Syntax.Type.Ty) restTypes
  let restScope ← scope.push (declaredRestName position)
    (mkApp (Core.const ``Syntax.Type.Ty.sumOf) restList) ref
  let (rest, _) ← elabDeclaredValueArms elabs restScope ref alternatives partTypes (position + 1)
    (some resultTy) arm? (← matched?.mapM fun (tree, declared) => do
      return (← mkAppM ``Syntax.Core.Phrase.weaken #[restScope.binders.head!.ty, tree], declared))
  return (← mkAppOptM ``Declared.Term.Arms.cons #[resultTy, scope.ctx, partTy, restTypes[0]!,
    ← mkListLit (Core.const ``Syntax.Type.Ty) restTypes.tail, arm, rest], resultTy)

/-- Computation arms from `position` on, at one grade. -/
partial def elabDeclaredCodeArms (elabs : Core.Elaborators) (scope : Core.Scope) (ref : Syntax)
    (alternatives : Array (Syntax.Declared.Store.Constructor × Array Syntax × Syntax))
    (partTypes : Array Expr) (position : Nat) (expected? : Option Expr) (grade? : Option Expr)
    (matched? : Option (Expr × DeclaredType) := none) :
    TermElabM (Expr × Expr × Expr) := do
  let partTy := partTypes[position]!
  let (constructor, binders, body) := alternatives[position]!
  let partName := declaredPartName position
  let body ← bindDeclaredParts ⟨mkIdent partName⟩ constructor binders body false
  let armScope ← scope.push partName partTy ref
  let armScope ← match matched? with
    | none => pure armScope
    | some (tree, declared) => declaredMatchFact armScope tree declared constructor
  let (arm, grade, resultTy) ← elabs.code armScope body expected?
  if let some expected := expected? then
    Core.expectTy body m!"this alternative's result" resultTy expected
  if let some wanted := grade? then
    unless ← isDefEq grade wanted do
      throwErrorAt ref "the alternatives of this `match` have grades `{← Core.ppGrade wanted}` and \
        `{← Core.ppGrade grade}`. Write `lift` in front of the `prob` one."
  if position + 1 == partTypes.size then
    return (← mkAppOptM ``Declared.Term.CodeArms.last #[grade, resultTy, scope.ctx, partTy, arm],
      grade, resultTy)
  let restTypes := (partTypes.extract (position + 1) partTypes.size).toList
  let restList ← mkListLit (Core.const ``Syntax.Type.Ty) restTypes
  let restScope ← scope.push (declaredRestName position)
    (mkApp (Core.const ``Syntax.Type.Ty.sumOf) restList) ref
  let (rest, _, _) ← elabDeclaredCodeArms elabs restScope ref alternatives partTypes (position + 1)
    (some resultTy) (some grade) (← matched?.mapM fun (tree, declared) => do
      return (← mkAppM ``Syntax.Core.Phrase.weaken #[restScope.binders.head!.ty, tree], declared))
  return (← mkAppOptM ``Declared.Term.CodeArms.cons #[grade, resultTy, scope.ctx, partTy,
    restTypes[0]!, ← mkListLit (Core.const ``Syntax.Type.Ty) restTypes.tail, arm, rest], grade, resultTy)

/-- The part types of a sort's constructors, each child typed `child`. -/
def declaredPartTypes (declared : DeclaredType) (sort : Nat) (child : Nat → Expr) :
    MetaM (Array Expr) := declared.block.constructors[sort]!.mapM fun constructor => do
  let fieldTypes ← declaredFieldTypes declared.children declared.fields constructor
  return declaredPartType fieldTypes (constructor.children.map child)

/-- A `match` on a declared value, in a value or computation position. -/
def elabDeclaredMatch? (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax)
    (expected? : Option Expr) (value : Bool) : TermElabM (Option (Expr × Expr × Option Expr)) := do
  let some (discriminant, alternatives) := Core.declaredMatchParts? stx | return none
  let bindWhole := fun (name body : Syntax) => do
    if value then return (← `(let $(⟨name⟩):ident := $(⟨discriminant⟩); $(⟨body⟩))).raw
    return (← `(do let $(⟨name⟩):ident := $(⟨discriminant⟩); $(⟨body⟩):term)).raw
  let some (_, alternatives) ← Core.declaredAlternativeConstructors alternatives (some bindWhole)
    | return none
  let (tree, treeTy) ← elabs.val scope discriminant none
  let some declared ← declaredType? treeTy
    | throwErrorAt discriminant "this `match` cases on constructors of a declaration, and this \
        value has type `{← Core.ppTy treeTy}`"
  for (constructor, _, _) in alternatives do
    unless constructor.sort == declared.sort do
      throwErrorAt stx "`{Core.declaredName constructor.name}` builds `{Core.declaredName declared.block.sorts[constructor.sort]!}`, \
        and this value is a `{Core.declaredName declared.block.sorts[declared.sort]!}`"
  let ordered ← declaredArms stx declared.block declared.sort alternatives
  let partTypes ← declaredPartTypes declared declared.sort fun child =>
    mkAppN (Core.const declared.block.sorts[child]!) declared.parameters
  if value then
    let (arms, resultTy) ← elabDeclaredValueArms elabs scope stx ordered partTypes 0 expected? none
      (some (tree, declared))
    return some (← mkAppM ``Declared.Term.cases #[tree, arms], resultTy, none)
  let (arms, grade, resultTy) ←
    elabDeclaredCodeArms elabs scope stx ordered partTypes 0 expected? none
      (some (tree, declared))
  return some (← mkAppM ``Declared.Term.casesCode #[tree, arms], resultTy, some grade)

/-- The sorts a sort reaches through its constructors' children, itself included. -/
partial def declaredReach (block : Syntax.Declared.Store.Block) (sort : Nat)
    (seen : Array Nat := #[]) : Array Nat :=
  if seen.contains sort then seen
  else
    (block.constructors[sort]!.flatMap (·.children)).foldl
      (fun seen child => declaredReach block child seen) (seen.push sort)

def generationLayer (declared : DeclaredType) (seed sort : Expr) : Expr :=
  mkApp4 (Core.const ``Declared.Family.seedLayer) declared.children declared.fields seed sort

def generationFallback (declared : DeclaredType) (seed context sort : Expr) (attempt : Bool) :
    TermElabM Expr := do
  let layer := generationLayer declared seed sort
  if attempt then
    let unit ← mkAppOptM ``Syntax.Core.Val.unit #[some context]
    let none ← mkAppOptM ``Syntax.Core.Val.inl
      #[some context, some (Core.const ``Syntax.Type.Ty.unit), some layer, some unit]
    mkAppM ``Syntax.Core.Code.ret #[none]
  else mkAppOptM ``Syntax.Core.Code.fail #[some context, some layer]

partial def generationCases (declared : DeclaredType) (seed context : Expr)
    (bodies : Array (Option Expr)) (attempt : Bool) (offset : Nat := 0) : TermElabM Expr := do
  let flag := Core.const (if attempt then ``Bool.true else ``Bool.false)
  let parameters :=
    #[some declared.children, some declared.fields, some seed, some context, some flag]
  if offset == bodies.size then
    return ← mkAppOptM ``Declared.Family.GenerationPrograms.nil parameters
  let first ← match bodies[offset]! with
    | some body => pure body
    | none => generationFallback declared seed (Core.consCtx seed context) (mkNatLit offset) attempt
  let rest ← generationCases declared seed context bodies attempt (offset + 1)
  mkAppOptM ``Declared.Family.GenerationPrograms.cons
    (parameters ++ #[some (mkNatLit offset), some first, some rest])

def generationArms (ref : Syntax) (declared : DeclaredType) (body : Syntax) :
    TermElabM (Array (Nat × Syntax × Option Syntax × Syntax)) := do
  let reached := declaredReach declared.block declared.sort
  if let some (name, annotation?, body) ← liftMacroM (Core.unaryFun? body true) then
    unless reached.size == 1 do
      throwErrorAt ref "this generation reaches mutually declared sorts; name each seed branch, as in `fun | Rose s => … | Forest s => …`"
    return #[(declared.sort, name, annotation?, body)]
  unless body.getKind == ``Parser.Term.fun && body[1].getKind == ``Parser.Term.matchAlts do
    throwErrorAt body "generation takes one seed function or one named seed branch per reached sort"
  let some alternatives := Core.declaredAlternatives? body[1][0].getArgs
    | throwErrorAt body "each generation branch is one sort name and one seed binder"
  let mut arms := #[]
  for (head, binders, branch) in alternatives do
    unless binders.size == 1 && binders[0]!.isIdent do
      throwErrorAt head "a generation sort branch binds exactly one seed name"
    let mut found : Option Nat := none
    for (name, projections) in ← resolveGlobalName head.getId do
      if projections.isEmpty then
        if let some (block, sort) := Syntax.Declared.Store.sort? (← getEnv) name then
          if block.name == declared.block.name then found := some sort
    let some sort := found
      | throwErrorAt head "this generation branch names a sort of `{declared.block.name}`"
    unless reached.contains sort do throwErrorAt head "this generation does not reach that sort"
    if arms.any (fun arm => arm.1 == sort) then throwErrorAt head "this generation has two branches for this sort"
    arms := arms.push (sort, binders[0]!, none, branch)
  for sort in reached do
    unless arms.any (fun arm => arm.1 == sort) do
      throwErrorAt body "this generation has no seed branch for `{Core.declaredName declared.block.sorts[sort]!}`"
  return arms

def elabGeneration (elabs : Core.Elaborators) (scope : Core.Scope) (ref : Syntax)
    (fuel type initial body : Syntax) (attempt : Bool) (expected? : Option Expr) :
    TermElabM (Expr × Expr × Expr) := do
  let dataTy ← Core.elabScopedValueType scope type
  let some declared ← declaredType? dataTy
    | throwErrorAt type "generation needs a type declared with `ch data`"
  Core.rejectSurfaceNames scope fuel
  let fuel ← Core.withScopedQuotes scope fuel fun fuel =>
    elabTermEnsuringType fuel (some (Core.const ``Nat))
  let arms ← generationArms ref declared body
  let initialHint ← match arms.find? (fun arm => arm.1 == declared.sort) with
    | some (_, _, annotation?, _) => annotation?.mapM (Core.elabScopedValueType scope)
    | none => pure none
  let (initial, seed) ← elabs.val scope initial initialHint
  let mut bodies := declared.block.sorts.map fun _ => none
  for (sort, name, annotation?, branch) in arms do
    if let some annotation := annotation? then
      Core.expectTy annotation m!"this seed" seed (← Core.elabScopedValueType scope annotation)
    let layer := generationLayer declared seed (mkNatLit sort)
    let branchData := mkAppN (Core.const declared.block.sorts[sort]!) declared.parameters
    let inner := { (← scope.push name.getId seed name) with generation := some (branchData, seed) }
    let (term, grade, result) ← elabs.code inner branch (some layer)
    Core.expectTy branch m!"this coalgebra layer" result layer
    let term ← if attempt then do
      unless ← isDefEq grade (Core.const ``Syntax.Type.Grade.prob) do
        throwErrorAt branch "`attemptWithin` takes probability coalgebra layers"
      let returnedScope ← inner.push `_generation layer branch
      let (value, _) ← Core.mkVar returnedScope 0
      let someValue ← mkAppOptM ``Syntax.Core.Val.inr #[some returnedScope.ctx, some (Core.const ``Syntax.Type.Ty.unit), some layer, some value]
      mkAppM ``Syntax.Core.Code.bind #[term, ← mkAppM ``Syntax.Core.Code.ret #[someValue]]
    else if ← isDefEq grade (Core.const ``Syntax.Type.Grade.prob) then mkAppM ``Syntax.Core.Code.lift #[term]
    else if ← isDefEq grade (Core.const ``Syntax.Type.Grade.sfin) then pure term
    else throwErrorAt branch "`generateWithin` takes probability or s-finite coalgebra layers"
    bodies := bodies.set! sort (some term)
  let programs ← generationCases declared seed scope.ctx bodies attempt
  let coalgebra ← mkAppM ``Declared.Family.generationFamily #[programs]
  let term ← mkAppM (if attempt then ``Declared.Attempt.attemptWithin else ``Declared.Generate.generateWithin)
    #[fuel, coalgebra, mkNatLit declared.sort, initial]
  let result := if attempt then mkApp2 (Core.const ``Syntax.Type.Ty.sum) (Core.const ``Syntax.Type.Ty.unit) dataTy else dataTy
  if let some expected := expected? then Core.expectTy ref m!"this generation result" result expected
  return (term, Core.const (if attempt then ``Syntax.Type.Grade.prob else ``Syntax.Type.Grade.sfin), result)

/-- What a `fold` reads before its arms: its value, its declaration, its
alternatives, the sorts the value reaches and each sort's written result. -/
structure DeclaredFold where
  tree : Expr
  declared : DeclaredType
  alternatives : Array (Syntax.Declared.Store.Constructor × Array Syntax × Syntax)
  reached : Array Nat
  results : Array Expr

def declaredFoldHole : Syntax := mkNode ``Parser.Term.hole #[mkAtom "_"]

/-- Read a `fold t fun | c x => … | …`: the root sort's result is `expected?`,
and another sort's is a named argument `(S := τ)`. -/
def readDeclaredFold (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax)
    (arguments : Array Syntax) (expected? : Option Expr) (unwritten? : Option Expr := none) :
    TermElabM DeclaredFold := do
  let named := arguments.filter (·.getKind == ``Parser.Term.namedArgument)
  let positional := arguments.filter (·.getKind != ``Parser.Term.namedArgument)
  unless positional.size == 2 && positional[1]!.getKind == ``Parser.Term.fun &&
      positional[1]![1].getKind == ``Parser.Term.matchAlts do
    throwErrorAt stx "`fold` takes a declared value and its alternatives, as in \
      `fold t fun | leaf x => … | node l r => …`"
  let some alternatives := Core.declaredAlternatives? positional[1]![1][0].getArgs
    | throwErrorAt positional[1]! "each alternative of a `fold` is one constructor pattern"
  let (tree, treeTy) ← elabs.val scope positional[0]! none
  let some declared ← declaredType? treeTy
    | throwErrorAt positional[0]! "`fold` folds a value of a declaration, and this value has \
        type `{← Core.ppTy treeTy}`"
  let block := declared.block
  let some (folded, alternatives) ← Core.declaredAlternativeConstructors alternatives
    | throwErrorAt positional[1]! "each alternative of a `fold` names a constructor"
  unless folded.name == block.name do
    throwErrorAt positional[1]! "these alternatives are constructors of `{folded.name}`, and \
      this value is a `{Core.declaredName block.sorts[declared.sort]!}`"
  let reached := declaredReach block declared.sort
  for alternative in alternatives do
    unless reached.contains alternative.1.sort do
      throwErrorAt stx "`{Core.declaredName alternative.1.name}` builds a sort this value does not \
        reach"
  let mut written : Array (Option Expr) := block.sorts.map fun _ => none
  written := written.set! declared.sort expected?
  for argument in named do
    let name := argument[1].getId.eraseMacroScopes
    let sort ← match (block.sorts.zipIdx.filter fun (sortName, _) => name.isSuffixOf sortName) with
      | #[(_, sort)] => pure sort
      | #[] => throwErrorAt argument "`{name}` is not a sort of `{block.name}`"
      | named => throwErrorAt argument "`{name}` names {named.size} sorts of `{block.name}`: \
          {", ".intercalate (named.toList.map fun (sortName, _) => s!"`{Core.declaredName sortName}`")}. \
          Qualify it."
    written := written.set! sort (some (← Core.elabScopedValueType scope argument[3]))
  let mut results := #[]
  for (sortName, sort) in block.sorts.zipIdx do
    match written[sort]!, reached.contains sort with
    | some result, _ => results := results.push result
    | none, false => results := results.push (Core.const ``Syntax.Type.Ty.unit)
    | none, true =>
      if let some unwritten := unwritten? then
        results := results.push unwritten
        continue
      if sort == declared.sort then
        throwErrorAt stx "this `fold` does not say its result type. Ascribe it, as in \
          `(fold t fun … : τ)`."
      throwErrorAt stx "this `fold` does not say its result at `{Core.declaredName sortName}`. \
        Name it, as in `fold ({sortName.componentsRev.head!} := τ) t fun …`."
  return { tree, declared, alternatives, reached, results }

/-- The fold of `read` with each reached sort's alternatives rewritten by
`rewrite`, at the per-sort results `folds`. -/
def assembleDeclaredFold (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax)
    (read : DeclaredFold) (folds : Array Expr)
    (rewrite : Syntax.Declared.Store.Constructor →
      Array Syntax →
      Syntax →
      TermElabM (Array Syntax × Syntax))
    (arm? : Option DeclaredArm := none) : TermElabM (Expr × Expr) := do
  let declared := read.declared
  let block := declared.block
  let resultsList ← mkListLit (Core.const ``Syntax.Type.Ty) folds.toList
  let mut arrows := #[]
  for sort in [0:block.sorts.size] do
    let partTypes ← declaredPartTypes declared sort fun child => folds[child]!
    let ordered : Array
        (Syntax.Declared.Store.Constructor × Array Syntax × Syntax) ← if read.reached.contains
        sort then do
      let ordered ← declaredArms stx block sort (read.alternatives.filter (·.1.sort == sort))
      ordered.mapM fun (constructor, binders, body) => do
        let (binders, body) ← rewrite constructor binders body
        return (constructor, binders, body)
    else
      block.constructors[sort]!.mapM
        fun constructor => do
          return (constructor, constructor.arguments.map fun _ => declaredFoldHole, (← `(())).raw)
    let layerTy := mkApp (Core.const ``Syntax.Type.Ty.sumOf)
      (← mkListLit (Core.const ``Syntax.Type.Ty) partTypes.toList)
    let layerScope ← scope.push (.num `ch_layer sort) layerTy stx
    let (arms, _) ← elabDeclaredValueArms elabs layerScope stx ordered partTypes 0
      (some folds[sort]!) (if read.reached.contains sort then arm? else none)
    let (layer, _) ← Core.mkVar layerScope 0
    arrows := arrows.push (← mkAppM ``Syntax.Core.Val.lam #[← mkAppM ``Declared.Term.Arms.select #[arms, layer]])
  let some last := arrows.back? | throwErrorAt stx "`{block.name}` has no sorts"
  let algebra ← arrows.pop.foldrM (init := last) fun arrow rest =>
    mkAppM ``Syntax.Core.Val.pair #[arrow, rest]
  let result := folds[declared.sort]!
  let same ← mkAppOptM ``PLift.up #[none, ← mkEqRefl result]
  let term ← mkAppOptM ``Syntax.Core.Val.fold #[scope.ctx, declared.children, declared.fields, resultsList,
    mkNatLit declared.sort, result, algebra, read.tree, same]
  return (term, result)

/-- `fold t fun | c x => v | …`, a fold over a declared value. Children's
binders hold the children's results. -/
def elabDeclaredFold (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax)
    (arguments : Array Syntax) (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  let read ← readDeclaredFold elabs scope stx arguments expected?
  assembleDeclaredFold elabs scope stx read read.results fun _ binders body =>
    return (binders, body)

/-- Structural size is a fold that adds one to the sizes of all children. -/
def structuralRankForm : Core.ValueForm := fun elabs scope stx _ => do
  let (tree, ty) ← elabs.val scope stx none
  let some declared ← declaredType? ty
    | throwErrorAt stx "omit `by` only for ℕ, lists, or `ch data`; otherwise give a natural or lexicographic rank"
  let mut alternatives := #[]
  for constructors in declared.block.constructors do
    for constructor in constructors do
      let binders := constructor.arguments.mapIdx fun index _ => mkIdent (.num `ch_size index)
      let mut body ← `(1)
      for (kind, binder) in constructor.arguments.zip binders do
        if kind.isSome then body ← `($body + $binder:ident)
      alternatives := alternatives.push (constructor, binders.map (·.raw), body.raw)
  let results := declared.block.sorts.map fun _ => Core.const ``Syntax.Type.Ty.nat
  let reached := Array.range declared.block.sorts.size
  let read : DeclaredFold := { tree, declared, alternatives, reached, results }
  return some (← assembleDeclaredFold elabs scope stx read results fun _ binders body =>
    return (binders, body))

/-- The private name of an alternative's part of its children's results. -/
def declaredResultsName (position : Nat) : Name := .num `ch_results position

/-- `fold` in a computation position: a fold into thunks, forced. Each
alternative is `Declared.sequenced`, which forces its children's thunks left to
right and runs its body at the part of their results, lifted when it is `prob`
and the fold is not. A sort
whose result neither the context nor a named argument says has `Unit`, a fold
run for its effects. -/
def elabDeclaredFoldCode (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax)
    (arguments : Array Syntax) (expected? : Option Expr) : TermElabM (Expr × Expr × Expr) := do
  let read ← readDeclaredFold elabs scope stx arguments expected?
    (some (Core.const ``Syntax.Type.Ty.unit))
  let declared := read.declared
  let block := declared.block
  let mut grades : Array (Name × Bool) := #[]
  let saved ← saveState
  for sort in read.reached do
    let partTypes ← declaredPartTypes declared sort fun child => read.results[child]!
    let ordered ← declaredArms stx block sort (read.alternatives.filter (·.1.sort == sort))
    for ((constructor, binders, body), partTy) in ordered.zip partTypes do
      let partName := declaredPartName constructor.index
      let body ← bindDeclaredParts ⟨mkIdent partName⟩ constructor binders body false
      let (_, grade, _) ← elabs.code (← scope.push partName partTy stx) body
        (some read.results[sort]!)
      grades := grades.push (constructor.name, ← isDefEq grade (Core.const ``Syntax.Type.Grade.prob))
  saved.restore
  let prob := grades.all (·.2)
  let grade := Core.const (if prob then ``Syntax.Type.Grade.prob else ``Syntax.Type.Grade.sfin)
  let folds := (read.results.zipIdx).map fun (result, sort) =>
    if read.reached.contains sort then mkApp2 (Core.const ``Syntax.Type.Ty.thunk) grade result
    else result
  let arm : DeclaredArm := fun constructor binders body armScope => do
    let fieldTypes ← declaredFieldTypes declared.children declared.fields constructor
    let childResults := constructor.children.map (read.results[·]!)
    let resultsTy := declaredPartType fieldTypes childResults
    let resultsName := declaredResultsName constructor.index
    let resultsScope ← armScope.push resultsName resultsTy stx
    let body ← bindDeclaredParts ⟨mkIdent resultsName⟩ constructor binders body false
    let lifted := !prob && (grades.find? (·.1 == constructor.name)).any (·.2)
    let body : Syntax ← if lifted then pure (← `(lift $(⟨body⟩))).raw else pure body
    let result := read.results[constructor.sort]!
    let (code, codeGrade, codeTy) ← elabs.code resultsScope body (some result)
    Core.expectTy body m!"this alternative's result" codeTy result
    unless ← isDefEq codeGrade grade do
      throwErrorAt body "this alternative has grade `{← Core.ppGrade codeGrade}` in a fold of grade         `{← Core.ppGrade grade}`"
    let sequenced ← mkAppOptM ``Declared.Term.sequenced
      #[none, result, grade, productType fieldTypes,
        ← mkListLit (Core.const ``Syntax.Type.Ty) childResults.toList, code]
    return (sequenced, mkApp2 (Core.const ``Syntax.Type.Ty.thunk) grade result)
  let (term, _) ← assembleDeclaredFold elabs scope stx read folds
    (fun _ binders body => return (binders, body)) (some arm)
  let forced ← mkAppM ``Syntax.Core.Code.force #[term]
  return (forced, grade, read.results[declared.sort]!)

/-- The fold `for pattern in ys do body` builds, followed by `rest`.
`declarations` are the `let mut` statements that are its initial code, or none,
when the initial code returns the state's current values. -/
def elabLoop (elabs : Core.Elaborators) (scope : Core.Scope) (statement : Syntax)
    (declarations rest : List Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr × Expr) := do
  let some (pattern, list, body) ← Core.forParts? statement | unreachable!
  -- Each variable of the state keeps its slot: the slot its name reaches here,
  -- or, for declarations that are the initial code, a fresh one per variable.
  let (names, slots, initial, initialGrade, stateTy) ← if declarations.isEmpty then do
      let candidates := scope.mutable.reverse.filter (!scope.frozen.contains ·)
      let names := Core.loopState candidates body
      let slots ← names.mapM fun name => do
        let some slot := (scope.binders.find? (·.name == name)).bind (·.slot) |
          throwErrorAt statement "`{name}` is mutable but holds no variable's slot"
        pure slot
      let values ← names.mapM fun name => elabs.val scope (mkIdent name) none
      let value ← Core.stateValue scope.ctx (values.map (·.1))
      pure (names, slots, ← mkAppM ``Syntax.Core.Code.ret #[value], Core.const ``Syntax.Type.Grade.prob,
        Core.stateType (values.map (·.2)))
    else do
      let parts := declarations.filterMap Core.mutableDeclaration?
      let names := parts.map (·.1.getId.eraseMacroScopes)
      let slots := (List.range names.length).map (scope.binders.length + ·)
      let (initial, grade, ty) ← match parts with
        | [(name, annotation?, source, valueBinding)] => do
          let declared? ← annotation?.mapM (Core.elabScopedValueType scope)
          let (initial, grade, ty) ← if valueBinding then do
              let (value, ty) ← elabs.val scope.nested source declared?
              pure (← mkAppM ``Syntax.Core.Code.ret #[value], Core.const ``Syntax.Type.Grade.prob, ty)
            else elabs.code scope.nested source declared?
          if let some declared := declared? then
            Core.expectTy (annotation?.getD name) m!"`{name.getId}`" ty declared
          pure (initial, grade, ty)
        | _ => do
          let statements ← parts.mapM fun (name, annotation?, source, valueBinding) => do
            let name : Ident := ⟨name⟩
            let source : Term := ⟨source⟩
            match annotation?, valueBinding with
            | none, true => `(doElem| let $name:ident := $source:term)
            | some annotation, true => `(doElem| let $name:ident : $(⟨annotation⟩) := $source:term)
            | none, false => `(doElem| let $name:ident ← $source:term)
            | some annotation, false => `(doElem| let $name:ident : $(⟨annotation⟩) ← $source:term)
          let variables : Array Term := parts.toArray.map (⟨·.1⟩)
          let tuple ← `(doElem| return ($(variables[0]!), $(variables.extract 1),*))
          elabs.seq scope.nested (statements.map (·.raw) ++ [tuple.raw]) none
      pure (names, slots, initial, grade, ty)
  let (ys, listTy) ← elabs.val scope.nested list none
  let element ← mkFreshExprMVar (some Core.tyConst)
  unless ← isDefEq listTy (mkApp (Core.const ``Syntax.Type.Ty.list) element) do
    throwErrorAt list "`for` runs over a runtime list, and this value has type \
      `{← Core.ppTy listTy}`. Over a tensor, map with `vmap`."
  let element ← instantiateMVars element
  -- The step: the element over the state over this block's context.
  let grade ← mkFreshExprMVar (some Core.gradeConst)
  let hole ← IO.mkRef (none : Option (Expr × Expr))
  let stateName := Core.stateBinder names
  -- The step unpacks the state after binding the element, so an element that
  -- binds a state variable's name would be shadowed by it.
  if let some name := names.find? (Core.patternNames pattern).contains then
    throwErrorAt pattern "the loop's element binds `{name}`, which the loop also carries as \
      state, so the body could not reassign it. Name the element differently."
  let tail : Core.FoldTail :=
    { names := names, slots := slots, stateTy := stateTy, grade := grade, hole := hole }
  let base : Core.Scope := { scope with mutable := [], loopBody := true, foldTail := some tail }
  let stepScope ← base.push stateName stateTy statement (mutable := names.length == 1)
    (slot := if names.length == 1 then slots.head? else none)
  let (elementName, unpack) ← if pattern.isIdent then
      pure (pattern.getId.eraseMacroScopes, [])
    else if pattern.getKind == ``Parser.Term.hole then pure (`_, [])
    else do
      let elementName := Name.num `element 0
      pure (elementName,
        [(← `(doElem| let $(⟨pattern⟩):term := $(mkIdent elementName):ident)).raw])
  let stepScope ← stepScope.push elementName element pattern
  let statements := unpack ++ (← liftMacroM (Core.stateStatements stateName names slots)) ++
    (← liftMacroM (Core.closeBody (Core.doElems body)))
  let (step, stepGrade, _) ← elabs.seq stepScope statements none
  -- `closeBody` rewrites the body's last statement, so no sequence entry marks it.
  if let some last := (Core.doElems body).getLast? then Core.markForm scope .statement last
  let some (hole, value) ← hole.get | unreachable!
  -- The fold's grade, decided once: `prob` when nothing in it scores or lifts.
  let initialProb ← Core.isProb initialGrade
  let saved ← saveState
  let prob ← pure initialProb <&&> isDefEq grade (Core.const ``Syntax.Type.Grade.prob) <&&> Core.isProb stepGrade
  unless prob do
    saved.restore
    unless ← isDefEq grade (Core.const ``Syntax.Type.Grade.sfin) do
      throwErrorAt statement "this loop's grade is `{← Core.ppGrade grade}`, not `prob` or `sfin`"
  let returned ← mkAppM ``Syntax.Core.Code.ret #[value]
  unless ← isDefEq hole (← if prob then pure returned else mkAppM ``Syntax.Core.Code.lift #[returned]) do
    throwErrorAt statement "this loop body does not return its state"
  let initial ← if !prob && initialProb then mkAppM ``Syntax.Core.Code.lift #[initial] else pure initial
  let grade := Core.const (if prob then ``Syntax.Type.Grade.prob else ``Syntax.Type.Grade.sfin)
  let fold ← mkAppOptM ``Syntax.Core.Code.foldM
    #[none, none, none, some grade, some initial, some (← instantiateMVars step), some ys]
  let element := if elementName.isNum then `element else elementName
  let fold := mkMData (KVMap.empty.setName Core.foldKey
    (Core.foldMark (!declarations.isEmpty) (!prob && initialProb) element names)) fold
  -- What follows reads the state the fold returns.
  match rest with
  | [] =>
    unless names.isEmpty do
      throwErrorAt statement "a block cannot end in a loop that has a state. Return the state \
        after it, as in `return {names.head!}`."
    return (fold, grade, stateTy)
  | [last] =>
    if Core.returnsExactly names last then
      Core.markForm scope .statement last
      return (fold, grade, stateTy)
  | _ => pure ()
  let after ← scope.push stateName stateTy statement (mutable := names.length == 1)
    (slot := if names.length == 1 then slots.head? else none)
  let statements := (← liftMacroM (Core.stateStatements stateName names slots)) ++ rest
  let (body, right, result) ← elabs.seq after statements expected?
  let body := Core.bindingBody stateName (names.length == 1) body (stateAlias := true)
  return (← mkAppM ``Syntax.Core.Code.bind #[fold, body], mkApp2 (Core.const ``Syntax.Type.Grade.join) grade right, result)

def listForm : Core.ValueForm := fun elabs scope stx expected? => do
  match stx with
  | `([$entries,*]) =>
      let elementHint ← match expected? with
        | some ty =>
            let some element ← Core.listElement? ty
              | throwErrorAt stx "a list literal needs a list type, not `{← Core.ppTy ty}`"
            pure (some element)
        | none => pure none
      let mut element? := elementHint
      let mut values : Array Expr := #[]
      for entry in entries.getElems do
        let (value, ty) ← elabs.val scope entry element?
        element? := some ty
        values := values.push value
      let some element := element?
        | throwErrorAt stx "an empty Church list needs an element type, such as `List Bool`"
      let mut result ← mkAppOptM ``Syntax.Core.Val.listNil #[some scope.ctx, some element]
      for value in values.reverse do
        result ← mkAppM ``Syntax.Core.Val.listCons #[value, result]
      return some (result, mkApp (Core.const ``Syntax.Type.Ty.list) element)
  | _ => return none

def consForm : Core.ValueForm := fun elabs scope stx expected? => do
  match stx with
  | `($head :: $tail) =>
      let element? ← match expected? with
        | some ty => Core.listElement? ty
        | none => pure none
      let (head, element) ← elabs.val scope head element?
      let ty := mkApp (Core.const ``Syntax.Type.Ty.list) element
      let (tail, _) ← elabs.val scope tail (some ty)
      return some (← mkAppM ``Syntax.Core.Val.listCons #[head, tail], ty)
  | _ => return none

def declaredMatchValue : Core.ValueForm := fun elabs scope stx expected? => do
  let some (term, ty, _) ← elabDeclaredMatch? elabs scope stx expected? true | return none
  return some (term, ty)

def declaredMatchCode : Core.CodeForm := fun elabs scope stx expected? => do
  let some (term, ty, some grade) ← elabDeclaredMatch? elabs scope stx expected? false
    | return none
  return some (term, grade, ty)

def constructorForm : Core.ValueForm := fun elabs scope stx expected? => do
  let (head, arguments) := (Core.appParts? stx).getD (stx, #[])
  let some (block, constructor) ← Core.declaredConstructor? head | return none
  return some (← elabConstructor elabs scope stx block constructor arguments expected?)

def layerForm : Core.ValueForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  return some (← elabLayer elabs scope stx arguments[0]! expected?)

def foldValue : Core.ValueForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  return some (← elabDeclaredFold elabs scope stx arguments expected?)

def foldCode : Core.CodeForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  return some (← elabDeclaredFoldCode elabs scope stx arguments expected?)

def rangeForm : Core.ValueForm := fun _ scope stx _ => do
  let some (_, arguments) := Core.appParts? stx | return none
  Core.rejectSurfaceNames scope arguments[0]!
  return some (← Core.withScopedQuotes scope arguments[0]! fun dimension =>
    IndexRange.elabIndexRange scope.ctx dimension)

def listViewForm : Core.ValueForm := fun elabs scope stx _ => do
  let some (_, arguments) := Core.appParts? stx | return none
  let (child, ty) ← elabs.val scope arguments[0]! none
  let some element ← Core.listElement? ty
    | throwErrorAt stx "`listView` needs a list, not `{← Core.ppTy ty}`"
  return some (← mkAppM ``Syntax.Core.Val.listView #[child],
    mkApp2 (Core.const ``Syntax.Type.Ty.sum) (Core.const ``Syntax.Type.Ty.unit)
      (mkApp2 (Core.const ``Syntax.Type.Ty.product) element ty))

def foldrForm : Core.ValueForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  let (values, listTy) ← elabs.val scope arguments[2]! none
  let some element ← Core.listElement? listTy
    | throwErrorAt arguments[2]! "`foldr` needs a list, not `{← Core.ppTy listTy}`"
  let arrow := Core.const ``Syntax.Type.Ty.arrow
  let readStep (result : Expr) :=
    elabs.val scope arguments[0]! (some (mkApp2 arrow element (mkApp2 arrow result result)))
  let read : TermElabM (Expr × Expr × Expr) := do
    let (initial, inferred) ← elabs.val scope arguments[1]! expected?
    let result := expected?.getD inferred
    let (step, _) ← readStep result
    return (initial, result, step)
  let (initial, result, step) ← do
    if expected?.isSome then read else
      let saved ← saveState
      try withoutErrToSorry read
      catch error =>
        saved.restore
        let result ← Core.freshTy
        let some (step, _) ← observing? (withoutErrToSorry (readStep result)) | throw error
        let result ← instantiateMVars result
        if result.hasExprMVar then throw error
        let (initial, _) ← elabs.val scope arguments[1]! (some result)
        pure (initial, result, step)
  return some (← mkAppOptM ``Syntax.Core.Val.listFold
    #[some scope.ctx, some element, some result, some step, some initial, some values], result)

/-- The accumulator a list notation's fold binds. Its numeric name component is
one no source identifier can write, so the notation's operands never capture it. -/
def accumulatorName : Name := .num `rest 0

/-- The element a list notation's fold binds when the author named none. -/
def elementName : Name := .num `element 0

/-- `foldr (fun element rest => body) initial values`, the term `foldrForm` builds
for the same step written as a two-argument `fun`. `body` is elaborated in the
scope that binds the element, then the accumulator at `result`, named
`accumulatorBinder`. -/
def listFoldWith (scope : Core.Scope) (ref : Syntax) (values element result : Expr)
    (elementBinder : Name) (body : Core.Scope → TermElabM Expr) (initial : Core.Scope → TermElabM Expr)
    (accumulatorBinder : Name := accumulatorName) : TermElabM Expr := do
  let withElement ← scope.push elementBinder element ref
  let withRest ← withElement.push accumulatorBinder result ref
  let inner ← body withRest
  let inner := mkMData (KVMap.empty.setName Core.binderKey accumulatorBinder.eraseMacroScopes) inner
  let restStep ← mkAppOptM ``Syntax.Core.Val.lam
    #[some withElement.ctx, some result, some result, some inner]
  let restStep := mkMData (KVMap.empty.setName Core.binderKey elementBinder.eraseMacroScopes) restStep
  let arrow := mkApp2 (Core.const ``Syntax.Type.Ty.arrow) result result
  let step ← mkAppOptM ``Syntax.Core.Val.lam #[some scope.ctx, some element, some arrow, some restStep]
  let initial ← initial scope
  instantiateMVars (← mkAppOptM ``Syntax.Core.Val.listFold
    #[some scope.ctx, some element, some result, some step, some initial, some values])

/-- The fold's element and accumulator variables, inside `listFoldWith`'s body. -/
def foldVariables (scope : Core.Scope) : MetaM (Expr × Expr) := do
  return ((← Core.mkVar scope 1).1, (← Core.mkVar scope 0).1)

def listOf (stx : Syntax) (what : MessageData) (ty : Expr) : TermElabM Expr := do
  let some element ← Core.listElement? ty
    | throwErrorAt stx "{what} needs a list, not `{← Core.ppTy ty}`"
  return element

def listTy (element : Expr) : Expr := mkApp (Core.const ``Syntax.Type.Ty.list) element

/-- `xs ++ ys`: `foldr (fun x rest => x :: rest) ys xs`. -/
def appendForm : Core.ValueForm := fun elabs scope stx expected? => do
  let `($front ++ $back) := stx | return none
  let (values, frontTy) ← elabs.val scope front expected?
  let element ← listOf front m!"`++`" frontTy
  let ty := listTy element
  let (initial, _) ← elabs.val scope back (some ty)
  return some (← listFoldWith scope stx values element ty elementName
    (fun inner => do
      let (head, rest) ← foldVariables inner
      mkAppM ``Syntax.Core.Val.listCons #[head, rest])
    (fun _ => pure initial), ty)

/-- `xs.map f`: `foldr (fun x rest => f x :: rest) [] xs`. A written
`fun x => e` binds the fold's element itself, so the step holds `e`, with no
application of a function. `f` is a value: a computation per element is a `for` loop. -/
def mapWith (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax) (values listTy' : Expr)
    (function : Syntax) (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  let element ← listOf stx m!"`map`" listTy'
  let known? ← match expected? with
    | some expected => Core.listElement? expected
    | none => pure none
  let image ← match known? with
    | some image => pure image
    | none => mkFreshExprMVar (some (Core.const ``Syntax.Type.Ty))
  let (binder, annotation?, body) ← match ← liftMacroM (Core.unaryFun? function) with
    | some (name, annotation?, body) => pure (name.getId, annotation?, body)
    | none => pure (elementName, none, Syntax.mkApp ⟨function⟩ #[mkIdent elementName])
  if let some annotation := annotation? then
    let written ← Core.elabScopedValueType scope annotation
    unless ← isDefEq written element do
      throwErrorAt annotation "`map` reads elements of type `{← Core.ppTy element}`, and this \
        function takes `{← Core.ppTy written}`"
  let result := listTy image
  let term ← listFoldWith scope stx values element result binder
    (fun inner => do
      let (head, headTy) ← elabs.val inner body known?
      unless ← isDefEq headTy image do
        throwErrorAt function "`map` gives a list of `{← Core.ppTy image}` here, and this \
          function returns `{← Core.ppTy headTy}`"
      let (_, rest) ← foldVariables inner
      mkAppM ``Syntax.Core.Val.listCons #[head, rest])
    (fun scope => mkAppOptM ``Syntax.Core.Val.listNil #[some scope.ctx, some image])
  return (term, ← instantiateMVars result)

/-- `xs.length`: `foldr (fun _ rest => rest + 1) 0 xs`, a natural. -/
def lengthWith (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax) (values listTy' : Expr) :
    TermElabM (Expr × Expr) := do
  let element ← listOf stx m!"`length`" listTy'
  let nat := Core.const ``Syntax.Type.Ty.nat
  let term ← listFoldWith scope stx values element nat elementName
    (fun inner => do
      let (_, rest) ← foldVariables inner
      let (one, _) ← elabs.val inner (← `(1)) (some nat)
      mkAppM ``Syntax.Core.Val.natAdd #[rest, one])
    (fun scope => return (← elabs.val scope (← `(0)) (some nat)).1)
  return (term, nat)

/-- `xs.repeat f a`: `foldr (fun _ value => f value) a xs`, `f` applied to `a` once
per element of `xs`, as Lean's `Nat.repeat f n a` applies it `n` times. `xs` is
typically a `Count`. A written `fun value => e` names the accumulator itself, so
the step holds `e`, with no application of a function. -/
def repeatWith (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax) (values listTy' : Expr)
    (function initialSyntax : Syntax) (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  let element ← listOf stx m!"`repeat`" listTy'
  let (initial, initialTy) ← elabs.val scope initialSyntax expected?
  let result ← instantiateMVars (expected?.getD initialTy)
  let (binder, annotation?, body) ← match ← liftMacroM (Core.unaryFun? function) with
    | some (name, annotation?, body) => pure (name.getId, annotation?, body)
    | none => pure (accumulatorName, none, Syntax.mkApp ⟨function⟩ #[mkIdent accumulatorName])
  if let some annotation := annotation? then
    let written ← Core.elabScopedValueType scope annotation
    unless ← isDefEq written result do
      throwErrorAt annotation "`repeat` keeps a value of type `{← Core.ppTy result}`, and this \
        function takes `{← Core.ppTy written}`"
  let term ← listFoldWith scope stx values element result elementName
    (fun inner => do
      let (value, valueTy) ← elabs.val inner body (some result)
      unless ← isDefEq valueTy result do
        throwErrorAt function "`repeat` keeps a value of type `{← Core.ppTy result}`, and this \
          function returns `{← Core.ppTy valueTy}`"
      return value)
    (fun _ => pure initial) (accumulatorBinder := binder)
  return (term, result)

def listMethodForm : Core.ValueForm := fun elabs scope stx expected? => do
  let some (receiver, method, arguments) := Core.listMethodParts? stx | return none
  let saved ← saveState
  let some (values, ty) ← observing? (elabs.val scope receiver none) | return none
  unless (← Core.listElement? ty).isSome do
    saved.restore
    return none
  match method with
  | `length => return some (← lengthWith elabs scope stx values ty)
  | `repeat =>
      return some (← repeatWith elabs scope stx values ty arguments[0]! arguments[1]! expected?)
  | _ => return some (← mapWith elabs scope stx values ty arguments[0]! expected?)

/-- `∑ x ∈ xs, e` and `∏ x ∈ xs, e`: `foldr (fun x rest => e + rest) 0 xs` and
`foldr (fun x rest => e * rest) 1 xs`. `∑` has no carrier at `ℝ>0`, which does
not hold the empty sum `0`; `∏` has one, whose empty product is `1`. -/
def bigOverListWith (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax) (product : Bool)
    (binder : Ident) (list body : Syntax) (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  let glyph := if product then "∏" else "∑"
  let (values, ty) ← elabs.val scope list none
  let element ← listOf list m!"`{glyph} {binder.getId} ∈ …`" ty
  let result ← match expected? with
    | some expected => pure expected
    | none => mkFreshExprMVar (some (Core.const ``Syntax.Type.Ty))
  let term ← listFoldWith scope stx values element result binder.getId
    (fun inner => do
      let (term, termTy) ← elabs.val inner body expected?
      unless ← isDefEq termTy result do
        throwErrorAt body "this term has type `{← Core.ppTy termTy}`, and `{glyph}` here \
          {if product then "multiplies" else "adds"} at `{← Core.ppTy result}`"
      let (_, rest) ← foldVariables inner
      let reduced ← whnfR (← instantiateMVars result)
      if !product && reduced.isConstOf ``Syntax.Type.Ty.nat then
        return ← mkAppM ``Syntax.Core.Val.natAdd #[term, rest]
      if let some domain := Leaf.realDomain? reduced then
        if product && (Syntax.Type.Domain.mulRow domain domain).isSome then
          return ← Core.scalarRow ``Syntax.Core.Val.mul #[term, rest]
        if !product && domain == .positive then
          throwErrorAt stx "`∑` over a list has no value at `ℝ>0` for the empty list, whose \
            sum is `0`. Sum at `ℝ≥0`."
        if !product && (Syntax.Type.Domain.addRow domain domain).isSome then
          return ← Core.scalarRow ``Syntax.Core.Val.add #[term, rest]
      throwErrorAt stx "`{glyph}` over a list {if product then "multiplies at `ℝ`, `ℝ≥0` and `ℝ>0`"
        else "adds at `ℝ`, `ℝ≥0` and `ℕ`"}, not at `{← Core.ppTy reduced}`")
    (fun scope => do
      let unit ← if product then `(1) else `(0)
      return (← elabs.val scope unit (some (← instantiateMVars result))).1)
  return (term, ← instantiateMVars result)

def bigOverListForm : Core.ValueForm := fun elabs scope stx expected? => do
  let product := stx.getKind == ``RePPL.bigProductOver
  unless product || stx.getKind == ``RePPL.bigSumOver do return none
  return some (← bigOverListWith elabs scope stx product ⟨stx.getArg 1⟩ (stx.getArg 3)
    (stx.getArg 5) expected?)

/-- The list notation whose builder above made a fold, read back from the fold's
step and initial value: those builders' inverse on shape. Under the element and
the accumulator the step's body is `x :: rest` (`xs ++ ys`, `ys` the initial
value), `h :: rest` from `[]` (`xs.map`, `h` the image), `rest + 1` at ℕ from `0`
(`xs.length`), `e + rest` from `0` (`∑`), or `e * rest` from `1` (`∏`). The
reader supplies its views: a value's constructor and arguments, a variable's de
Bruijn index, and the natural a literal spells. Whether `h` and `e` leave the
accumulator free is the reader's to check, on the names it gives them. -/
inductive ListNotation where
  | append
  | map (head : Expr)
  | length
  | sum (term : Expr)
  | product (term : Expr)

def listNotation? {m : Type → Type} [Monad m]
    (view : Expr → m (Option (String × Array Expr))) (bound : Expr → Option Nat)
    (natural : Expr → m (Option Nat)) (step initial : Expr) : m (Option ListNotation) := do
  let some ("lam", #[_, _, _, restStep]) ← view step | return none
  let some ("lam", #[_, _, _, body]) ← view restStep.consumeMData | return none
  let rest (e : Expr) := bound e == some 0
  match ← view body.consumeMData with
  | some ("listCons", #[_, _, head, tail]) =>
      unless rest tail do return none
      if bound head == some 1 then return some .append
      let some ("listNil", _) ← view initial | return none
      return some (.map head)
  | some ("natAdd", #[_, left, right]) =>
      unless (← natural initial) == some 0 do return none
      if rest left && (← natural right) == some 1 then return some .length
      return if rest right then some (.sum left) else none
  | some ("add", #[_, left, right]) =>
      return if rest right && (← natural initial) == some 0 then some (.sum left) else none
  | some ("mul", #[_, left, right]) =>
      return if rest right && (← natural initial) == some 1 then some (.product left) else none
  | _ => return none

def elabIndexOutcome (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax) (wrap : Bool) :
    TermElabM (Option (Expr × Expr)) := do
  let some (_, arguments) := Core.appParts? stx | return none
  let (value, ty) ← elabs.val scope arguments[0]! none
  let reduced ← whnfR ty
  let (``Syntax.Type.Ty.sum, #[outside, inside]) := reduced.getAppFnArgs
    | throwErrorAt arguments[0]! "`wrap` and `clamp` need a checked index result"
  let (``Syntax.Type.Ty.index, #[shape]) := (← whnfR inside).getAppFnArgs
    | throwErrorAt arguments[0]! "`wrap` and `clamp` need a checked index result"
  let (``List.cons, #[_, n, rest]) := (← whnfR shape).getAppFnArgs
    | throwErrorAt arguments[0]! "`wrap` and `clamp` need a rank-one checked index result"
  unless (← whnfR rest).isAppOf ``List.nil &&
      (← isDefEq outside (mkApp2 (Core.const ``Syntax.Type.Ty.sum) inside inside)) do
    throwErrorAt arguments[0]! "`wrap` and `clamp` need a rank-one checked index result"
  let wrapped ← if wrap then
      mkAppM ``Syntax.Core.Val.wrap #[value]
    else
      try mkAppM ``Syntax.Core.Val.clampIndex #[value]
      catch _ => throwErrorAt stx "`clamp` needs a nonempty index extent, but `{n}` is not known to be positive"
  return some (wrapped, inside)

def wrapForm : Core.ValueForm := fun elabs scope stx _ => elabIndexOutcome elabs scope stx true

def clampForm : Core.ValueForm := fun elabs scope stx _ => elabIndexOutcome elabs scope stx false

def meanForm : Core.ValueForm := fun elabs scope stx _ => do
  let some (_, arguments) := Core.appParts? stx | return none
  let (tensor, tensorTy) ← elabs.val scope arguments[0]! none
  let (numeric, element) ← Core.reductionEvidence stx `mean tensorTy
  return some (← mkAppM ``Syntax.Core.Val.mean #[numeric, tensor], element)

def recomputeForm : Core.ValueForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  let (value, ty) ← elabs.val scope arguments[0]! expected?
  return some (← mkAppOptM ``Recompute.recompute #[some scope.ctx, some ty, some value], ty)

def normalizeForm : Core.CodeForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  let (body, grade, ty) ← elabs.code scope arguments[0]! expected?
  unless ← isDefEq grade (Core.const ``Syntax.Type.Grade.sfin) do
    throwErrorAt arguments[0]! "`normalize` takes an `sfin` computation, and this one is \
      `{← Core.ppGrade grade}`."
  let projected ← mkAppM ``Syntax.Core.Code.normalizeOk #[body]
  return some (← mkAppM ``Syntax.Core.Code.promote #[projected], Core.const ``Syntax.Type.Grade.prob, ty)

def normalizeOkForm : Core.CodeForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  let (body, grade, ty) ← elabs.code scope arguments[0]! expected?
  unless ← isDefEq grade (Core.const ``Syntax.Type.Grade.sfin) do
    throwErrorAt arguments[0]! "`normalizeOk` takes an `sfin` computation, and this one \
      is `{← Core.ppGrade grade}`. Write `lift` inside."
  return some (← mkAppM ``Syntax.Core.Code.normalizeOk #[body], Core.const ``Syntax.Type.Grade.sfin, ty)

def retryForm : Core.CodeForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  if arguments.size == 1 then
    let attempt? := expected?.map (mkApp2 (Core.const ``Syntax.Type.Ty.sum) (Core.const ``Syntax.Type.Ty.unit))
    let (term, grade, ty) ← elabAttempt elabs scope arguments[0]! attempt?
    return some (← retryOf arguments[0]! term grade ty)
  let (term, grade, ty) ← elabAttempt elabs scope arguments[1]! expected?
  return some (← loopOf scope arguments[1]! (some arguments[0]!) term grade ty)

def loopCodeForm : Core.CodeForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  let attempt? := expected?.map (mkApp2 (Core.const ``Syntax.Type.Ty.sum) (Core.const ``Syntax.Type.Ty.unit))
  let (term, grade, ty) ← elabAttempt elabs scope arguments[0]! attempt?
  return some (← loopOf scope arguments[0]! none term grade ty)

def retryWithinForm : Core.CodeForm := fun elabs scope stx expected? => do
  let some (_, arguments) := Core.appParts? stx | return none
  let (fuel, _) ← elabs.val scope arguments[0]! (some (Core.const ``Syntax.Type.Ty.nat))
  let (term, grade, ty) ← elabAttempt elabs scope arguments[1]! expected?
  return some (← retryOf arguments[1]! term grade ty (some fuel))

def memForm : Core.CodeForm := fun elabs scope stx _ => do
  let some (_, arguments) := Core.appParts? stx | return none
  return some (← elabMem elabs scope stx arguments[0]!)

def elabGenerationForm (elabs : Core.Elaborators) (scope : Core.Scope) (stx : Syntax)
    (attempt : Bool) (expected? : Option Expr) : TermElabM (Option (Expr × Expr × Expr)) := do
  let some (_, arguments) := Core.appParts? stx | return none
  return some (← elabGeneration elabs scope stx arguments[0]! arguments[1]! arguments[2]!
    arguments[3]! attempt expected?)

def generateWithinForm : Core.CodeForm :=
  fun elabs scope stx expected? => elabGenerationForm elabs scope stx false expected?

def attemptWithinForm : Core.CodeForm :=
  fun elabs scope stx expected? => elabGenerationForm elabs scope stx true expected?

def derivedForms : Core.Forms where
  value := fun
    | `structuralRank => some structuralRankForm
    | `natMatch => some Recursive.natMatchValue
    | `memRecRead => some Recursive.readForm
    | `list => some listForm
    | `cons => some consForm
    | `declaredMatch => some declaredMatchValue
    | `constructor => some constructorForm
    | `layer => some layerForm
    | `fold => some foldValue
    | `range => some rangeForm
    | `listView => some listViewForm
    | `foldr => some foldrForm
    | `append => some appendForm
    | `listMethod => some listMethodForm
    | `bigOverList => some bigOverListForm
    | `wrap => some wrapForm
    | `clamp => some clampForm
    | `mean => some meanForm
    | `recompute => some recomputeForm
    | _ => none
  code := fun
    | `declaredMatch => some declaredMatchCode
    | `fold => some foldCode
    | `normalize => some normalizeForm
    | `normalizeOk => some normalizeOkForm
    | `retry => some retryForm
    | `loop => some loopCodeForm
    | `retryWithin => some retryWithinForm
    | `mem => some memForm
    | `natMatch => some Recursive.natMatchCode
    | `memRec => some Recursive.memForm
    | `generateWithin => some generateWithinForm
    | `attemptWithin => some attemptWithinForm
    | _ => none
  loop := some elabLoop

@[term_elab Core.chTerm, term_elab Core.chInferred] meta def elabDerivedChTerm : TermElab :=
  Core.elabChTermWith derivedForms.surface

end RePPL.Ch.Surface.Derived
