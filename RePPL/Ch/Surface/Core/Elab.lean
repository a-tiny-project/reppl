module
public import Lean.Util.CollectFVars
public import RePPL.Ch.Surface.Core.Scope
public import RePPL.Ch.Surface.Core.Literals
public import RePPL.Ch.Surface.Core.Calls
public import RePPL.Ch.Syntax.Countable
public import RePPL.Ch.Syntax.KeyCompare
public meta import RePPL.Ch.Surface.Core.Scope
public meta import RePPL.Ch.Surface.Core.Literals
public meta import RePPL.Ch.Surface.Core.Calls
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.AddDecl
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.AddDecl
import all Lean.Elab.DeclModifiers
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.DeclModifiers
import all Lean.Elab.SyntheticMVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.SyntheticMVars
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.ForEachExpr
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.ForEachExpr
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Surface.Core

open Lean Elab Term Meta

def elabInjection (elabs : Elaborators) (scope : Scope) (ref : Syntax) (name : Name)
    (argument : Syntax) (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  let (left, right) ← match expected? with
    | some expected =>
        let expected ← whnfR expected
        let expected ← if expected.isAppOf ``Syntax.Type.Ty.sum then pure expected
        else whnfD expected
        match expected.getAppFnArgs with
        | (``Syntax.Type.Ty.sum, #[left, right]) => pure (left, right)
        | _ =>
            throwErrorAt ref "`{name}` builds a value of a sum type, and `{← ppTy expected}` is \
          needed here"
    | none =>
        throwErrorAt ref "`{name}` does not say which sum type it builds. Ascribe the value, \
        as in `(inr 7 : 𝔹 ⊕ ℕ)`, or name the branch type at a binder."
  let injected := if name == `inl then left else right
  let (value, _) ← elabs.val scope argument (some injected)
  let injection := if name == `inl then ``Syntax.Core.Val.inl else ``Syntax.Core.Val.inr
  let term ← mkAppOptM injection #[some scope.ctx, some left, some right, some value]
  return (term, mkApp2 (const ``Syntax.Type.Ty.sum) left right)

def readsAt (name : Name) (stx : Syntax) : TermElabM (Array Syntax) :=
  liftMacroM (readsAtMacro name stx)

def elabTabulate (elabs : Elaborators) (scope : Scope) (ref : Syntax) (body : Syntax)
    (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  let some (name, annotation?, body) ← liftMacroM (unaryFun? body)
    | throwErrorAt ref "`tabulate` takes one function of the tensor's index, as in \
        `tabulate fun i => …`"
  let expected? ← match expected? with
    | some expected =>
      let expected ← whnfR (← instantiateMVars expected)
      pure (if expected.getAppFn.isMVar then none else some expected)
    | none => pure none
  let (shape, element?) ←
    match expected?, annotation? with
    | some expected, _ =>
      match expected.getAppFnArgs with
      | (``Syntax.Type.Ty.tensor, #[shape, element]) => pure (shape, some element)
      | _ =>
        throwErrorAt ref "`tabulate` builds a tensor, and `{← ppTy expected}` is needed here"
    | none, some annotation =>
      let declared ← elabScopedValueType scope annotation
      match (← whnfR declared).getAppFnArgs with
      | (``Syntax.Type.Ty.index, #[shape]) => pure (shape, none)
      | _ =>
        throwErrorAt annotation "`{name.getId}` indexes a tensor, so its type is a `Fin` \
          of a shape, as in `Fin [3]`, not `{← ppTy declared}`"
    | none, none => pure (← mkFreshExprMVar (some (const ``Syntax.Type.Shape)), none)
  let index := mkApp (const ``Syntax.Type.Ty.index) shape
  if let some annotation := annotation? then
    let declared ← elabScopedValueType scope annotation
    expectTy annotation m!"`{name.getId}`" index declared
  let inner ← scope.push name.getId index name
  let inferred := shape.isMVar
  let (body, element) ← if !inferred then elabs.val inner body element? else
    let saved ← saveState
    try elabs.val inner body element?
    catch error =>
      saved.restore
      let mut named := false
      for tensor in ← readsAt name.getId.eraseMacroScopes body do
        let some (_, ty) ← observing? (elabs.val inner tensor none) | continue
        let (``Syntax.Type.Ty.tensor, #[read, _]) := (← whnfR (← instantiateMVars ty)).getAppFnArgs
          | continue
        if ← isDefEq shape read then
          named := true
          break
      unless named do throw error
      elabs.val inner body element?
  let shape ← instantiateMVars shape
  if inferred && shape.isMVar then
    throwErrorAt ref "nothing here fixes the shape `{name.getId}` ranges over: no tensor is read \
      at it and no tensor type is expected. Annotate the index, as in \
      `fun ({name.getId} : Fin [3]) => …`."
  return (← mkAppM ``Syntax.Core.Val.tabulate #[← instantiateMVars body],
    mkApp2 (const ``Syntax.Type.Ty.tensor) shape (← instantiateMVars element))

def elabSumCases (elabs : Elaborators) (scope : Scope) (ref discriminant : Syntax) (leftName : Name)
    (leftBody : Syntax) (rightName : Name) (rightBody : Syntax) (expected? : Option Expr)
    (value : Bool) : TermElabM (Expr × Expr) := do
  let leftName ← if leftName.isAnonymous then mkFreshId else pure leftName
  let rightName ← if rightName.isAnonymous then mkFreshId else pure rightName
  let (scrutinee, scrutineeTy) ← elabs.val scope discriminant none
  let (left, right) ← match (← whnfR scrutineeTy).getAppFnArgs with
    | (``Syntax.Type.Ty.sum, #[left, right]) => pure (left, right)
    | _ =>
        throwErrorAt discriminant "a λCh `match` cases on a sum, and this value has type \
        `{← ppTy scrutineeTy}`"
  let leftScope ← scope.push leftName left discriminant
  let rightScope ← scope.push rightName right discriminant
  let leftScope ← if scope.recursiveTables.isEmpty then pure leftScope else
    leftScope.withFact (← mkAppM ``Syntax.Core.PathFacts.left #[scrutinee])
  let rightScope ← if scope.recursiveTables.isEmpty then pure rightScope else
    rightScope.withFact (← mkAppM ``Syntax.Core.PathFacts.right #[scrutinee])
  if value then
    let (leftTerm, resultTy) ← elabs.val leftScope leftBody expected?
    let (rightTerm, _) ← elabs.val rightScope rightBody (some resultTy)
    return (← mkAppM ``Syntax.Core.Val.sumCases #[scrutinee, leftTerm, rightTerm], resultTy)
  else
    let (leftTerm, leftGrade, resultTy) ← elabs.code leftScope leftBody expected?
    if rightBody.isOfKind Expand.omittedElse then
      unless ← isDefEq resultTy (const ``Syntax.Type.Ty.unit) do
        throwErrorAt leftBody "this branch returns `{← ppTy resultTy}`. An `if` without an `else` \
          must return `Unit`."
      let unit ← mkAppOptM ``Syntax.Core.Val.unit #[some rightScope.ctx]
      let skip ← mkAppM ``Syntax.Core.Code.ret #[unit]
      let rightTerm ← mkAppM ``Syntax.Core.Code.atGrade #[leftGrade, skip]
      return (← mkAppM ``Syntax.Core.Code.sumCases #[scrutinee, leftTerm, rightTerm], leftGrade)
    let (rightTerm, rightGrade, rightTy) ← elabs.code rightScope rightBody (some resultTy)
    expectTy rightBody m!"this branch's result" rightTy resultTy
    let (leftTerm, leftGrade) ← atOpaqueGrade scope leftTerm leftGrade rightGrade
    let (rightTerm, rightGrade) ← atOpaqueGrade scope rightTerm rightGrade leftGrade
    unless ← isDefEq leftGrade rightGrade do
      throwErrorAt ref "the branches of this `match` have grades `{← ppGrade leftGrade}` and \
        `{← ppGrade rightGrade}`. Write `lift` in front of the `prob` one."
    return (← mkAppM ``Syntax.Core.Code.sumCases #[scrutinee, leftTerm, rightTerm], leftGrade)

def declaredLayer (ref : Syntax) (name : Name) (ty : Expr) :
    TermElabM (Expr × Expr × Expr × Expr) := do
  let (``Syntax.Type.Ty.data, #[children, fields, sort]) :=
      (← whnfR (← instantiateMVars ty)).getAppFnArgs
    | throwErrorAt ref "`{name}` expects a declared data value, got `{← ppTy ty}`"
  return (children, fields, sort, mkApp3 (const ``Syntax.Type.Ty.layer) children fields sort)

def selectOverload (scope : Scope) (ty result : Expr) (build : TermElabM Expr) :
    TermElabM (Expr × Expr) := do
  if let some inference := scope.inference then
    if (← whnfR ty).isMVar then
      let binder? := scope.binders.find? (·.ty == ty)
      let ref ← getRef
      let resolve := withRef ref do
        if let some binder := binder? then binder.requireType
        if (← whnfR ty).isMVar then throwError "annotate the operand to select an overload"
        build
      let slot ← deferTerm inference.overloads (mkApp2 (const ``Syntax.Core.Val) scope.ctx result) resolve
      return (slot, result)
  return (← build, result)

def elabUnaryValForm? (elabs : Elaborators) (scope : Scope) (stx argument : Syntax) (name : Name)
    (expected? : Option Expr) : TermElabM (Option (Expr × Expr)) := do
  match name with
  | `toReal | `toNNReal =>
      let real := name == `toReal
      let target := Leaf.realType (if real then .all else .nonneg)
      let (child, ty) ← show TermElabM _ from do
        if let some (child, ty) ← observing? (elabs.val scope argument none) then
          let input ← whnf ty
          if input.isConstOf ``Syntax.Type.Ty.nat || (scope.inference.isSome && input.isMVar) then
            return (child, ty)
          if real && input.isAppOfArity ``Syntax.Type.Ty.real 1 && !Leaf.hasDomain input .all then
            return (child, ty)
          if !real && Leaf.hasDomain input .positive then return (child, ty)
        elabs.val scope argument (some (Leaf.realType (if real then .unitInterval else .all)))
      return some (← selectOverload scope ty target do
        let input ← whnf ty
        if input.isConstOf ``Syntax.Type.Ty.nat then
          let value ← mkAppM ``Syntax.Core.Val.natToReal #[child]
          if real then return value
          return ← mkAppM ``Syntax.Core.Val.clamp #[value]
        if real && input.isAppOfArity ``Syntax.Type.Ty.real 1 then
          if Leaf.hasDomain input .all then throwErrorAt argument "this value already has type `ℝ`"
          if (Leaf.realDomain? input).isSome then return ← widenValue child .all
          let inclusion ← mkAppM ``Syntax.Type.Domain.le_all #[input.appArg!]
          return ← mkAppM ``Syntax.Core.Val.widen #[inclusion, child]
        let some source := Leaf.realDomain? input
          | throwErrorAt argument "`{name}` needs a natural number or a real, got `{← ppTy ty}`"
        if source == .positive then return ← widenValue child .nonneg
        let value ← if source == .all then pure child else widenValue child .all
        mkAppM ``Syntax.Core.Val.clamp #[value])
  | `roll =>
      let some ty := expected?
        | throwErrorAt stx "Give `roll` a result type, as in `(roll layer : List 𝔹)`."
      let (children, fields, sort, layer) ← declaredLayer stx name ty
      let (value, _) ← elabs.val scope argument (some layer)
      return some (← mkAppOptM ``Syntax.Core.Val.roll #[scope.ctx, children, fields, sort, value], ty)
  | `unroll =>
      let (tree, ty) ← elabs.val scope argument none
      let (children, fields, sort, layer) ← declaredLayer argument name ty
      let same ← mkAppOptM ``PLift.up #[none, ← mkEqRefl layer]
      return some (← mkAppOptM ``Syntax.Core.Val.unroll
        #[scope.ctx, children, fields, sort, layer, tree, same], layer)
  | `natFloor =>
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .all))
      return some (← mkAppM ``Syntax.Core.Val.natFloor #[child], const ``Syntax.Type.Ty.nat)
  | `lgamma =>
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .positive))
      return some (← mkAppM ``Syntax.Core.Val.lgamma #[child], Leaf.realType .all)
  | `toNonzero? | `toAboveMinusOne? | `toNNReal? | `toUnitInterval? | `toPositive? =>
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .all))
      let domain := match name with
        | `toNonzero? => Syntax.Type.Domain.nonzero
        | `toAboveMinusOne? => Syntax.Type.Domain.aboveMinusOne
        | `toUnitInterval? => Syntax.Type.Domain.unitInterval
        | `toPositive? => Syntax.Type.Domain.positive
        | _ => Syntax.Type.Domain.nonneg
      return some (← mkAppM ``Syntax.Core.Val.classify #[toExpr domain, child],
        mkApp2 (const ``Syntax.Type.Ty.sum) (const ``Syntax.Type.Ty.unit) (Leaf.realType domain))
  | `toNonzero =>
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .positive))
      return some (← widenValue child .nonzero, Leaf.realType .nonzero)
  | `log1p =>
      if let some (child, ty) ← carrierOf? elabs scope argument (Leaf.realType .aboveMinusOne) then
        unless Leaf.hasDomain (← whnfR ty) .aboveMinusOne do
          throwErrorAt argument "`log1p` reads `ℝ>-1`, and this argument has type \
            `{← ppTy ty}`. Classify it with `toAboveMinusOne?` and match on the result."
        return some (← mkAppM ``Syntax.Core.Val.log1p #[child], Leaf.realType .all)
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .aboveMinusOne))
      return some (← mkAppM ``Syntax.Core.Val.log1p #[child], Leaf.realType .all)
  | `sin | `cos | `atan =>
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .all))
      let row := match name with
        | `sin => ``Syntax.Core.Val.sin
        | `cos => ``Syntax.Core.Val.cos
        | _ => ``Syntax.Core.Val.atan
      return some (← mkAppM row #[child], Leaf.realType .all)
  | `normalCdf =>
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .all))
      return some (← mkAppM ``Syntax.Core.Val.normalCdf #[child], Leaf.realType .unitInterval)
  | `logNormalCdf =>
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .all))
      return some (← mkAppM ``Syntax.Core.Val.logNormalCdf #[child], Leaf.realType .all)
  | `tanh =>
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .all))
      return some (← mkAppM ``Syntax.Core.Val.tanh #[child], Leaf.realType .all)
  | `logistic =>
      let (child, _) ← elabs.val scope argument (some (Leaf.realType .all))
      return some (← mkAppM ``Syntax.Core.Val.logistic #[child], Leaf.realType .unitInterval)
  | `sqrt =>
      if let some (child, ty) ← carrierOf? elabs scope argument (Leaf.realType .nonneg) then
        if Leaf.hasDomain (← whnfR ty) .nonneg then
          return some (← scalarRow ``Syntax.Core.Val.sqrt #[child], Leaf.realType .nonneg)
      if let some (child, ty) ← observing? (elabs.val scope argument none) then
        if Leaf.hasDomain (← whnfR ty) .positive then
          return some (← scalarRow ``Syntax.Core.Val.sqrt #[child], Leaf.realType .positive)
      throwErrorAt stx "`sqrt` reads `ℝ≥0` or `ℝ>0`, and this argument is not one. Classify it \
        with `toNNReal?` and match on the result."
  | `log =>
      if let some (child, ty) ← carrierOf? elabs scope argument (Leaf.realType .positive) then
        if Leaf.hasDomain (← whnfR ty) .positive then
          return some (← mkAppM ``Syntax.Core.Val.log #[child], Leaf.realType .all)
      throwErrorAt stx "`log` reads `ℝ>0`, and this argument is not one. Classify it with \
        `toPositive?` and match on the result."
  | `exp =>
      if let some expected := expected? then
        if Leaf.hasDomain (← whnf expected) .positive then
          let (child, _) ← elabs.val scope argument (some (Leaf.realType .all))
          return some (← mkAppM ``Syntax.Core.Val.exp #[child], Leaf.realType .positive)
      throwErrorAt stx "`exp` is a value where `ℝ>0` is expected, and the computation `exp` at \
        `ℝ`, which a `let x ← exp …` binds. Here neither reading applies"
  | `sum | `product | `maximum | `minimum =>
      return some (← elabReduction stx name (← elabs.val scope argument none))
  | `inl | `inr =>
      return some (← elabInjection elabs scope stx name argument expected?)
  | `thunk =>
      let result? ← expected?.bindM fun expected => do
        let expected ← whnfR expected
        return if expected.isAppOfArity ``Syntax.Type.Ty.thunk 2 then some expected.appArg! else none
      let (code, grade, ty) ← elabs.code scope argument result?
      let target? ← expected?.bindM fun expected => do
        let expected ← whnfR expected
        return if expected.isAppOfArity ``Syntax.Type.Ty.thunk 2 then some expected.appFn!.appArg! else none
      let (code, grade) ← match target? with
        | some target => atOpaqueGrade scope code grade target
        | none => pure (code, grade)
      return some (← mkAppM ``Syntax.Core.Val.thunk #[code], mkApp2 (const ``Syntax.Type.Ty.thunk) grade ty)
  | `tabulate =>
      return some (← elabTabulate elabs scope stx argument expected?)
  | _ => return none

def elabValApplication? (elabs : Elaborators) (scope : Scope) (stx head : Syntax)
    (arguments : Array Syntax) (expected? : Option Expr) : TermElabM (Option (Expr × Expr)) := do
  if !scope.recursiveTables.isEmpty then
    if let some read ← elabs.valueForm `memRecRead scope stx expected? then return some read
  if scope.shadowsHead head then return ← elabValApp? elabs scope head arguments expected?
  let form := if head.isIdent then head.getId.eraseMacroScopes else .anonymous
  if (form == `layer && arguments.size == 1) || form == `fold then
    return ← elabs.valueForm form scope stx expected?
  if (← declaredConstructor? head).isSome then
    return ← elabs.valueForm `constructor scope stx expected?
  if derivedValueForm form arguments.size then return ← elabs.valueForm form scope stx expected?
  if head.isIdent && arguments.size == 1 then
    if let some result ← elabUnaryValForm? elabs scope stx arguments[0]! form expected? then
      return some result
  if head.isIdent &&
      arguments.size == 2 &&
      form == `reduce &&
      !mentionsSurfaceName scope arguments[0]! then
    let reduction := const ``Syntax.Core.Reduction
    let read := withScopedQuotes scope arguments[0]! fun reductionSyntax =>
      Term.withSynthesize (elabTermEnsuringType reductionSyntax (some reduction))
    if let some op ← observing? (withoutErrToSorry read) then
      return some (← elabHostReduction stx (← instantiateMVars op)
        (← elabs.val scope arguments[1]! none))
  if head.isIdent && arguments.size == 2 && form == `tensorIndex then
    let (tensor, tensorTy) ← elabs.val scope arguments[0]! none
    match (← whnfR tensorTy).getAppFnArgs with
    | (``Syntax.Type.Ty.tensor, #[shape, element]) =>
        let (index, _) ← elabs.val scope arguments[1]!
          (some (mkApp (const ``Syntax.Type.Ty.index) shape))
        return some (← mkAppM ``Syntax.Core.Val.tensorIndex #[tensor, index], element)
    | _ =>
        throwErrorAt arguments[0]! "this value has type `{← ppTy tensorTy}`, \
        which is not a tensor type"
  if head.isIdent && arguments.size == 3 && form == `dotGeneral then
    return some (← elabDotGeneral elabs scope stx arguments[0]! arguments[1]! arguments[2]! expected?)
  if head.isIdent && arguments.size == 3 && form == `scatterAdd then
    return some (← elabScatterAdd elabs scope arguments[0]! arguments[1]! arguments[2]! expected?)
  let argument (stx : Syntax) (ty : Expr) := return (← elabs.val scope stx (some ty)).1
  if let some (term, .val result) ←
      elabCombinator? elabs scope head arguments expected? true (early := true) then
    return some (term, result)
  discard <| selfCall? scope stx head arguments (value := true)
  if let some (term, .val result) ←
      elabCallWith? scope head arguments (value := true) argument then
    return some (term, result)
  elabValApp? elabs scope head arguments expected?

def fieldAccess? (scope : Scope) (stx : Syntax) : TermElabM (Option (Expr × Expr)) := do
  let id := extractMacroScopes stx.getId
  let root :: field :: rest := id.name.components | return none
  let (value, ty) ← match scope.binders.findIdx? (·.name == root) with
    | some index => mkVar scope index
    | none => do
      let name := { id with name := root }.review
      let some decl := (← getLCtx).findFromUserName? name | return none
      let (value, type) ← readReference decl.toExpr
      let some (context, .val ty) ← viewType type | return none
      let some fields ← recordFields? ty | return none
      unless fields.any (·.1 == field.toString (escape := false)) do return none
      addTermInfo' stx decl.toExpr
      recordTaken value
      pure (← weakenInto scope stx value context, ty)
  let mut value := value
  let mut ty := ty
  let mut what := m!"`{root}`"
  for field in field :: rest do
    let field := field.toString (escape := false)
    let (projected, fieldTy) ← recordField stx what value ty field
    value := projected
    ty := fieldTy
    what := m!"field `{field}`"
  return some (value, ty)

def boolCasesOrEscape {α : Type} (scope : Scope) (stx : Syntax)
    (escape : TermElabM α) (read : Syntax → TermElabM α) : TermElabM α := do
  let (condition, onTrue, onFalse) ← match stx with
    | `(match $test:term with | true => $yes | false => $no)
    | `(match $test:term with | false => $no | true => $yes) => pure (test, yes, no)
    | _ => return ← escape
  unless mentionsSurfaceName scope stx do
    if let some result ← commitIfNoErrors? escape then return result
  read (← liftMacroM (Expand.branchOn condition onTrue onFalse))

def elabValOther (elabs : Elaborators) (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr) := do
  if readsNatMatch scope stx then
    if let some result ← elabs.valueForm `natMatch scope stx expected? then return result
  if ← isDeclaredMatch stx then
    if let some result ← elabs.valueForm `declaredMatch scope stx expected? then return result
  if let some (discriminant, leftName, leftBody, rightName, rightBody) := sumMatchParts? stx then
    return ← elabSumCases elabs scope stx discriminant leftName leftBody rightName rightBody
      expected? (value := true)
  if let some record ← elabRecord? elabs scope stx expected? then return record
  if stx.getKind == ``Parser.Term.proj then
    let field := stx.getArg 2
    if field.isOfKind `fieldIdx then
      let name := (field.getArg 0).getAtomVal
      if name == "1" || name == "2" then
        if let some projected ← observing? do
          let (child, childTy) ← elabs.val scope (stx.getArg 0) none
          let (child, reduced) ← readThroughAlias child childTy
          if scope.inference.isSome && reduced.isMVar then
            discard <| isDefEq reduced (mkApp2 (const ``Syntax.Type.Ty.product) (← freshTy) (← freshTy))
          let (``Syntax.Type.Ty.product, #[left, right]) := (← whnfR reduced).getAppFnArgs
            | throwErrorAt stx "this value is not a pair"
          if name == "1" then return (← mkAppM ``Syntax.Core.Val.fst #[child], left)
          return (← mkAppM ``Syntax.Core.Val.snd #[child], right) then
          return projected
    unless mentionsSurfaceName scope stx do
      match ← Term.observing (withoutErrToSorry (elabEscape scope stx expected?)) with
      | result@(.ok ..) => return ← applyResult result
      | .error failure _ =>
          let hostView? ← observing? (withoutErrToSorry do
            let term ← withScopedQuotes scope stx fun stx => elabTerm stx none
            synthesizeSyntheticMVarsNoPostponing
            viewType (← inferType term))
          if hostView?.join.isSome then throw failure
    let (child, childTy) ← elabs.val scope (stx.getArg 0) none
    scope.requireInputType childTy
    let field := stx.getArg 2
    if field.isIdent then
      let mut value := child
      let mut ty := childTy
      for name in field.getId.eraseMacroScopes.components do
        let projected ← recordField field m!"this value" value ty (name.toString (escape := false))
        value := projected.1
        ty := projected.2
      return (value, ty)
    let reduced ← whnfR childTy
    let (child, reduced) ← if reduced.isAppOf ``Syntax.Type.Ty.product then pure (child, reduced)
    else readThroughAlias child childTy
    match reduced.getAppFnArgs, field.isOfKind `fieldIdx with
    | (``Syntax.Type.Ty.product, #[left, right]), true =>
        match (field.getArg 0).getAtomVal with
        | "1" => return (← mkAppM ``Syntax.Core.Val.fst #[child], left)
        | "2" => return (← mkAppM ``Syntax.Core.Val.snd #[child], right)
        | _ => throwErrorAt field "a λCh pair has the fields `.1` and `.2`"
    | _, _ =>
        throwErrorAt stx "this projection reads a value of type `{← ppTy childTy}`, \
        which is not a pair type"
  if let some (head, arguments) := appParts? stx then
    if let some result ← elabValApplication? elabs scope stx head arguments expected? then
      return result
    unless arguments.any (mentionsSurfaceName scope) do
      if let some escaped ← observing? (withoutErrToSorry (elabEscape scope stx expected?)) then
        return escaped
    if let some (term, .val ty) ← elabCombinator? elabs scope head arguments expected? true then
      return (term, ty)
  if stx.isIdent then
    if let some index := scope.binders.findIdx? (·.name == stx.getId.eraseMacroScopes) then
      return ← mkVar scope index
    if let some result ← fieldAccess? scope stx then return result
    if (← declaredConstructor? stx).isSome then
      if let some result ← elabs.valueForm `constructor scope stx expected? then return result
    if stx.getId.eraseMacroScopes == `π then
      if let some expected := expected? then
        if Leaf.hasDomain (← whnf expected) .positive then
          return (← mkAppOptM ``Syntax.Core.Val.pi #[some scope.ctx], Leaf.realType .positive)
      throwErrorAt stx "`π` is a value where `ℝ>0` is expected, and the computation `π` at \
        `ℝ`, which a `let x ← π` binds. Here neither reading applies"
  discard <| selfCall? scope stx stx #[] (value := true)
  boolCasesOrEscape scope stx (elabEscape scope stx expected?) (elabs.val scope · expected?)

def checkValResult (stx : Syntax) (scope : Scope) (expected? : Option Expr)
    (result : Expr × Expr) : TermElabM (Expr × Expr) := do
  if let some expected := expected? then
    unless ← isDefEq result.2 expected do
      if let some widened ← widened? result.1 result.2 expected scope.operand then
        return widened
      if let some deferred ← deferDomainConflict? scope stx result.2 expected then return deferred
      expectTy stx m!"this value" result.2 expected
  return result

def checkCheckedResult (stx : Syntax) (scope : Scope) (expected? : Option Expr)
    (result : Expr × Expr) : TermElabM (Expr × Expr) := do
  if let some expected := expected? then
    if (← whnfR expected).isAppOf ``Syntax.Type.Ty.index then
      throwErrorAt stx "checked index arithmetic returns `below`, `above`, or `inside`. \
        Match on it, or use `wrap` or `clamp`."
  checkValResult stx scope expected? result

def equalityAt? (ctx ty : Expr) : TermElabM (Option (Expr → Expr → TermElabM Expr)) := do
  let reduced ← whnfR ty
  if reduced.isConstOf ``Syntax.Type.Ty.nat then
    return some fun a b => mkAppM ``Syntax.Core.Val.natEq #[a, b]
  if reduced.isAppOf ``Syntax.Type.Ty.index then
    return some (elabIndexComparison ctx ty true)
  if reduced.isConstOf ``Syntax.Type.Ty.bool then
    return some fun a b => do
      let yes ← mkAppOptM ``Syntax.Core.Val.bool #[some ctx, some (toExpr true)]
      let no ← mkAppOptM ``Syntax.Core.Val.bool #[some ctx, some (toExpr false)]
      let opposite ← mkAppM ``Syntax.Core.Val.ite #[b, no, yes]
      mkAppM ``Syntax.Core.Val.ite #[a, b, opposite]
  if reduced.isConstOf ``Syntax.Type.Ty.atom then
    return some fun a b => mkAppM ``Syntax.Core.Val.atomEq #[a, b]
  if let some evidence ← keyEvidence? ty then
    return some fun a b => mkAppM ``Syntax.KeyCompare.keyEq #[evidence, a, b]
  return none

def elabValWith (elabs : Elaborators) (outer : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr) := withRef stx do
  let scope ← outer.descend stx
  let check := checkValResult stx outer expected?
  let checkedResult := checkCheckedResult stx outer expected?
  if let some (base, power) := powParts? stx then
    if let some expected := expected? then
      if (← whnfR expected).isConstOf ``Syntax.Type.Ty.nat then
        return ← check (← elabEscape scope stx expected?)
    unless power.raw.isNatLit? == some 2 do throwErrorAt power "λCh has no power. `x^2` is `x * x`."
    return ← elabs.val scope (← `($base * $base)) expected?
  if let some expanded ← expandNotation? scope ``Expand.valueNotation stx then
    return ← elabs.val scope expanded expected?
  if let some (value, ty) ← ascription? stx (some scope) then
    return ← check ((← elabs.val scope value (some ty)).1, ty)
  if let some units ← countLiteral? elabs scope stx expected? then return ← check units
  if let some literal ← Numeral.numberLiteral? scope.ctx stx expected? (literalAt? scope) rankOne? ppTy then
    return ← check literal
  if let some operand := negationOperand? stx then
    if !mentionsSurfaceName scope operand then
      if let some escaped ← observing? (elabEscape scope stx expected?) then return ← check escaped
    let (value, ty) ← elabs.val scope operand none
    if let some (shape, _) ← tensorParts? ty then
      return ← check (← elabPointwiseOver elabs scope stx #[(operand, some (value, ty))] shape none
        fun entries => `(-$(entries[0]!)))
    return ← check (← negation stx value ty)
  let form ← if isFunction stx then do
      let some (name, annotation?, body) ← liftMacroM (unaryFun? stx) | pure ValSyntax.other
      pure (ValSyntax.funVal name annotation? body)
    else pure (classifyValSyntax stx)
  match form with
  | .paren inner => elabs.val scope inner expected?
  | .bracketList entries =>
      if let some expected := expected? then
        let expected ← whnfR (← instantiateMVars expected)
        if expected.isAppOf ``Syntax.Type.Ty.tensor then
          return ← check (← elabBracketedTensor elabs scope stx entries expected)
      let some result ← elabs.valueForm `list scope stx expected? | refuseForm stx `list
      check result
  | .cons =>
      let some result ← elabs.valueForm `cons scope stx expected? | refuseForm stx `cons
      check result
  | .append =>
      let some result ← elabs.valueForm `append scope stx expected? | refuseForm stx `append
      check result
  | .unit =>
      check (← mkAppOptM ``Syntax.Core.Val.unit #[some scope.ctx], const ``Syntax.Type.Ty.unit)
  | .ite cond left right =>
      let (cond, _) ← elabs.val scope cond (some (const ``Syntax.Type.Ty.bool))
      let leftScope ← if scope.recursiveTables.isEmpty then pure scope else
        scope.withFact (← mkAppM ``Syntax.Core.PathFacts.condition #[cond, toExpr true])
      let rightScope ← if scope.recursiveTables.isEmpty then pure scope else
        scope.withFact (← mkAppM ``Syntax.Core.PathFacts.condition #[cond, toExpr false])
      let (left, ty) ← elabs.val leftScope left expected?
      let (right, _) ← elabs.val rightScope right (some ty)
      return (← mkAppM ``Syntax.Core.Val.ite #[cond, left, right], ty)
  | .lt left right =>
      let (leftTerm, rightTerm, ty) ← elabOperands elabs scope left right
      let ctx := scope.ctx
      check (← selectOverload scope ty (const ``Syntax.Type.Ty.bool) do
        if (← whnfR ty).isConstOf ``Syntax.Type.Ty.nat then
          addConstInfo (stx.getArg 1) ``Syntax.Core.Val.natLt
          return ← mkAppM ``Syntax.Core.Val.natLt #[leftTerm, rightTerm]
        let reduced ← whnfR ty
        if reduced.isAppOfArity ``Syntax.Type.Ty.index 1 then
          if (← rankOne? reduced.appArg!).isSome then
            return ← elabIndexComparison ctx ty false leftTerm rightTerm
        if let some domain := Leaf.comparisonDomain? (← whnfR ty) then
          addConstInfo (stx.getArg 1) ``Syntax.Core.Val.lt
          return ← mkAppM ``Syntax.Core.Val.lt #[toExpr domain, leftTerm, rightTerm]
        throwErrorAt stx "λCh compares with `<` at `ℝ`, `ℝ≥0`, `𝕀`, `ℕ` and rank-one indices, not at `{← ppTy ty}`")
  | .add left right =>
      let (checked?, left?) ← elabIndexArith? elabs scope left right .add expected?
      if let some result := checked? then return ← checkedResult result
      let (pointwise?, left?, right?) ← elabPointwise? elabs scope stx left right expected? left?
        fun left right => `($left + $right)
      if let some result := pointwise? then return ← check result
      if let some (positive, weight) ←
          elabPositivePlusWeight? elabs scope left right expected? left? right? then
        return ← check (← scalarRow ``Syntax.Core.Val.add #[positive, weight], Leaf.realType .positive)
      let (leftTerm, rightTerm, ty) ← elabOperands elabs scope left right expected? left? right?
      check (← selectOverload scope ty ty do
        if (← whnfR ty).isConstOf ``Syntax.Type.Ty.nat then
          addConstInfo (stx.getArg 1) ``Syntax.Core.Val.natAdd
          return ← mkAppM ``Syntax.Core.Val.natAdd #[leftTerm, rightTerm]
        if let some domain := Leaf.realDomain? (← whnfR ty) then
          if (Syntax.Type.Domain.addRow domain domain).isSome then
            return ← scalarRow ``Syntax.Core.Val.add #[leftTerm, rightTerm]
        throwErrorAt stx "λCh adds at `ℝ`, `ℝ≥0`, `ℝ>0` and `ℕ`, not at `{← ppTy ty}`")
  | .mul left right =>
      let (pointwise?, left?, right?) ← elabPointwise? elabs scope stx left right expected? none
        fun left right => `($left * $right)
      if let some result := pointwise? then return ← check result
      let (leftTerm, rightTerm, ty) ← elabOperands elabs scope left right expected? left? right?
      check (← selectOverload scope ty ty do
        if (← whnfR ty).isConstOf ``Syntax.Type.Ty.nat then
          addConstInfo (stx.getArg 1) ``Syntax.Core.Val.natMul
          return ← mkAppM ``Syntax.Core.Val.natMul #[leftTerm, rightTerm]
        if let some domain := Leaf.realDomain? (← whnfR ty) then
          if (Syntax.Type.Domain.mulRow domain domain).isSome then
            return ← scalarRow ``Syntax.Core.Val.mul #[leftTerm, rightTerm]
        throwErrorAt stx "λCh multiplies at `ℝ`, `ℝ≥0`, `ℝ>0` and `ℕ`, not at `{← ppTy ty}`")
  | .sub left right =>
      let (checked?, left?) ← elabIndexArith? elabs scope left right .sub expected?
      if let some result := checked? then return ← checkedResult result
      let (pointwise?, left?, right?) ← elabPointwise? elabs scope stx left right expected? left?
        fun left right => `($left - $right)
      if let some result := pointwise? then return ← check result
      let (leftTerm, rightTerm, ty) ← elabOperands elabs scope left right expected? left? right?
      check (← selectOverload scope ty ty do
        if Leaf.hasDomain (← whnfR ty) .all then
          return ← mkAppM ``Syntax.Core.Val.sub #[leftTerm, rightTerm]
        if (← whnfR ty).isConstOf ``Syntax.Type.Ty.nat then
          addConstInfo (stx.getArg 1) ``Syntax.Core.Val.natSub
          return ← mkAppM ``Syntax.Core.Val.natSub #[leftTerm, rightTerm]
        throwErrorAt stx "λCh subtracts at `ℝ` and `ℕ`, not at `{← ppTy ty}`. \
          A difference of nonnegative rationals need not be nonnegative.")
  | .div left right =>
      let (pointwise?, left?, right?) ← elabPointwise? elabs scope stx left right expected? none
          fun left right => `($left / $right)
      if let some result := pointwise? then return ← check result
      let right? ← if (Numeral.numberSpelling? right).isSome then pure right?
        else inferOperand? elabs scope right right?
      if let some (leftTerm, rightTerm, ty) ←
          elabRefinedDivision? elabs scope left right expected? left? right? then
        return ← check (← scalarRow ``Syntax.Core.Val.div #[leftTerm, rightTerm], ty)
      let (leftTerm, rightTerm, ty) ← elabOperands elabs scope left right expected? left? right?
      check (← selectOverload scope ty ty do
        if (← whnfR ty).isConstOf ``Syntax.Type.Ty.nat then
          addConstInfo (stx.getArg 1) ``Syntax.Core.Val.natDiv
          return ← mkAppM ``Syntax.Core.Val.natDiv #[leftTerm, rightTerm]
        if Leaf.hasDomain (← whnfR ty) .positive then
          return ← scalarRow ``Syntax.Core.Val.div #[leftTerm, rightTerm]
        if Leaf.hasDomain (← whnfR ty) .nonneg then
          throwErrorAt right "λCh divides an `ℝ≥0` only by an `ℝ>0`. Classify the divisor with `toPositive?` \
          and match on the result."
        if Leaf.hasDomain (← whnfR ty) .all then
          throwErrorAt right "λCh divides an `ℝ` only by an `ℝ>0` or an `ℝ≠0`, and this divisor \
          has type `{← ppTy ty}`. Classify it with `toNonzero?` and match on the result."
        throwErrorAt stx "λCh divides at `ℝ`, `ℝ≥0`, `ℝ>0` and `ℕ`, not at `{← ppTy ty}`")
  | .mod left right =>
      let hint := if scope.inference.isSome then some (const ``Syntax.Type.Ty.nat) else expected?
      let (leftTerm, rightTerm, ty) ← elabOperands elabs scope left right hint
      if (← whnfR ty).isConstOf ``Syntax.Type.Ty.nat then
        addConstInfo (stx.getArg 1) ``Syntax.Core.Val.natMod
        return ← check (← mkAppM ``Syntax.Core.Val.natMod #[leftTerm, rightTerm], ty)
      throwErrorAt stx "λCh takes remainders at `ℕ`, not at `{← ppTy ty}`"
  | .eq left right =>
      let saved ← saveState
      let leftNumeral := (Numeral.numberSpelling? left).isSome
      let carrier := if leftNumeral then right else left
      if let some (value, ty) ← observing? (elabs.val scope carrier none) then
        let ctx := scope.ctx
        let result := const ``Syntax.Type.Ty.bool
        if scope.inference.isSome && (← whnfR ty).isMVar then
          if leftNumeral || (Numeral.numberSpelling? right).isSome then
            scope.requireInputType ty
          else
            let (other, _) ← elabs.val scope right (some ty)
            return ← check (← selectOverload scope ty result do
              let some compare ← equalityAt? ctx ty
                | throwErrorAt stx "λCh has no equality test at `{← ppTy ty}`"
              compare value other)
        if let some compare ← equalityAt? ctx ty then
          let (a, _) ← elabs.val scope left (some ty)
          let (b, _) ← elabs.val scope right (some ty)
          return ← check (← compare a b, result)
      saved.restore
      let atom := const ``Syntax.Type.Ty.atom
      let (left, _) ← elabs.val scope left (some atom)
      let (right, _) ← elabs.val scope right (some atom)
      check (← mkAppM ``Syntax.Core.Val.atomEq #[left, right], const ``Syntax.Type.Ty.bool)
  | .pair left right =>
      let (leftExpected, rightExpected) ← match expected? with
        | some expected =>
            match (← whnfR expected).getAppFnArgs with
            | (``Syntax.Type.Ty.product, #[left, right]) => pure (some left, some right)
            | _ => pure (none, none)
        | none => pure (none, none)
      let (left, leftTy) ← elabs.val scope left leftExpected
      let (right, rightTy) ← elabs.val scope right rightExpected
      check (← mkAppM ``Syntax.Core.Val.pair #[left, right],
        mkApp2 (const ``Syntax.Type.Ty.product) leftTy rightTy)
  | .tuple first second rest =>
      elabs.val scope (← `(($first, ($second, $rest,*)))) expected?
  | .letVal name annotation? value body =>
      let (value, argument) ← match annotation? with
        | none => elabs.val scope value none
        | some annotation =>
            let argument ← elabScopedValueType scope annotation
            pure ((← elabs.val scope value (some argument)).1, argument)
      let (body, result) ← elabs.val (← scope.pushAssigned name.getId argument value name) body expected?
      let body := mkMData (KVMap.empty.setName binderKey name.getId.eraseMacroScopes) body
      let function ← mkAppM ``Syntax.Core.Val.lam #[body]
      check (← mkAppM ``Syntax.Core.Val.app #[function, value], result)
  | .funVal name none body =>
      let expected ← match expected? with
        | some expected => pure expected
        | none =>
          if scope.inference.isSome then freshTy
          else throwErrorAt name "this function's argument has no type here. Annotate it, as in \
          `fun (x : ℝ) => …`, or ascribe the function an arrow type."
      if (← whnfR expected).isMVar then
        discard <| isDefEq expected (mkApp2 (const ``Syntax.Type.Ty.arrow) (← freshTy) (← freshTy))
      let (``Syntax.Type.Ty.arrow, #[argument, result]) := (← whnfR expected).getAppFnArgs
        | throwErrorAt stx "this function needs an arrow type, and `{← ppTy expected}` is \
          expected here"
      let (body, _) ← elabs.val (← scope.push name.getId argument name) body (some result)
      let body := mkMData (KVMap.empty.setName binderKey name.getId.eraseMacroScopes) body
      check (← mkAppOptM ``Syntax.Core.Val.lam
        #[some scope.ctx, some argument, some result, some body], expected)
  | .funVal name (some annotation) body =>
      let argument ← elabScopedValueType scope annotation
      let resultExpected ← match expected? with
        | some expected =>
            match (← whnfR expected).getAppFnArgs with
            | (``Syntax.Type.Ty.arrow, #[domain, codomain]) =>
                expectTy annotation m!"this function's argument" argument domain
                pure (some codomain)
            | _ => pure none
        | none => pure none
      let (body, result) ← elabs.val (← scope.push name.getId argument name) body resultExpected
      let body := mkMData (KVMap.empty.setName binderKey name.getId.eraseMacroScopes) body
      let result := resultExpected.getD result
      check
        (← mkAppOptM ``Syntax.Core.Val.lam #[some scope.ctx, some argument, some result, some body],
          mkApp2 (const ``Syntax.Type.Ty.arrow) argument result)
  | .readAlong tensor first rest =>
      let (tensorTerm, tensorTy) ← elabs.val scope tensor none
      let (``Syntax.Type.Ty.tensor, #[shape, element]) :=
          (← whnfR (← instantiateMVars tensorTy)).getAppFnArgs
        | throwErrorAt stx "`{tensor}` has type `{← ppTy tensorTy}`, which is not a tensor type"
      if (← rankOne? shape).isSome then
        let mut current := tensorTerm
        let mut currentTy := tensorTy
        for coord in #[first] ++ rest do
          match (← whnfR (← instantiateMVars currentTy)).getAppFnArgs with
          | (``Syntax.Type.Ty.tensor, #[axisShape, axisElem]) =>
              let (index, _) ← elabs.val scope coord
                (some (mkApp (const ``Syntax.Type.Ty.index) axisShape))
              current ← mkAppM ``Syntax.Core.Val.tensorIndex #[current, index]
              currentTy := axisElem
          | _ =>
              throwErrorAt coord "this tensor read has type `{← ppTy currentTy}`, which is not a \
                tensor type"
        return ← check (current, currentTy)
      let (indexTerm, _) ← elabFlatCoordinates scope stx tensorTy shape (#[first] ++ rest)
      check (← mkAppM ``Syntax.Core.Val.tensorIndex #[tensorTerm, indexTerm], element)
  | .tensorIndex tensor index =>
      let (tensor, tensorTy) ← elabs.val scope tensor none
      match (← whnfR tensorTy).getAppFnArgs with
      | (``Syntax.Type.Ty.tensor, #[shape, element]) =>
          let (index, _) ← elabs.val scope index (some (mkApp (const ``Syntax.Type.Ty.index) shape))
          check (← mkAppM ``Syntax.Core.Val.tensorIndex #[tensor, index], element)
      | _ => throwErrorAt stx "`{tensor}` has type `{← ppTy tensorTy}`, which is not a tensor type"
  | .other =>
      if stx.getKind == ``RePPL.bigSumOver || stx.getKind == ``RePPL.bigProductOver then
        let some result ← elabs.valueForm `bigOverList scope stx expected?
          | refuseForm stx `bigOverList
        return ← check result
      if listMethod? stx then
        if let some result ← elabs.valueForm `listMethod scope stx expected? then
          return ← check result
      if let some (option, fallback) := optionDefaultParts? stx then
        let saved ← saveState
        if let some (_, ty) ← observing? (elabs.val scope option none) then
          saved.restore
          let present ← match (← whnfR ty).getAppFnArgs with
            | (``Syntax.Type.Ty.sum, #[absent, present]) =>
                if (← whnfR absent).isConstOf ``Syntax.Type.Ty.unit then pure (some present)
                else pure none
            | _ => pure none
          if present.isNone then
            throwErrorAt option "`getD` reads an option, and `{option}` has type `{← ppTy ty}`"
          let absentName := Expand.generated `absent 0
          let presentName := Expand.generated `present 0
          return ← elabs.val scope
            (← `(match $(⟨option⟩):term with
              | inl $absentName:ident => $(⟨fallback⟩):term
              | inr $presentName:ident => $presentName:ident)) (expected?.orElse fun _ => present)
        saved.restore
      check (← elabValOther elabs scope stx expected?)

def elabSuperpose (elabs : Elaborators) (scope : Scope) (ref body : Syntax) :
    TermElabM (Expr × Expr × Expr) := do
  let some (name, annotation?, body) ← liftMacroM (unaryFun? body true)
    | throwErrorAt ref "`superpose` takes one function of its bound variable, as in \
        `superpose fun x => …`"
  let some annotation := annotation?
    | throwErrorAt ref "`superpose` reads its index type from an annotation, as in \
        `superpose fun (x : 𝔹) => …`. Nothing else names it."
  let bound ← elabScopedValueType scope annotation
  let some evidence ← keyEvidence? bound
    | throwErrorAt annotation "`superpose` ranges over a countable type, and \
        `{← ppTy bound}` is not one. Countable types are `Unit`, `𝔹`, `ℕ`, an index, \
        products, sums and tensors of them, and declarations whose fields are."
  let (term, grade, ty) ← elabs.code (← scope.push name.getId bound name) body
  unless ← isDefEq grade (const ``Syntax.Type.Grade.sfin) do
    throwErrorAt body "`superpose` sums `sfin` computations, and this body is \
      `{← ppGrade grade}`. Write `lift` in front of it."
  return (← mkAppM ``Syntax.Core.Code.superpose #[evidence, term], const ``Syntax.Type.Grade.sfin, ty)

def elabMemWith (elabs : Elaborators) (scope : Scope) (ref written body : Syntax) :
    TermElabM (Expr × Expr × Expr) := do
  rejectSurfaceNames scope written
  let evidence ← withScopedQuotes scope written fun written => do
    let expected := mkApp (const ``Syntax.Core.Key) (← freshTy)
    Term.withSynthesize (elabTermEnsuringType written (some expected))
  let evidence ← instantiateMVars evidence
  let (``Syntax.Core.Key, #[bound]) := (← whnfR (← inferType evidence)).getAppFnArgs
    | throwErrorAt written "`mem` with two arguments reads a `Key` for its key type first"
  let some (name, annotation?, body) ← liftMacroM (unaryFun? body true)
    | throwErrorAt ref "`mem` takes a function of its key, as in `mem evidence fun k => …`"
  if let some annotation := annotation? then
    expectTy annotation m!"`{name.getId}`" (← elabScopedValueType scope annotation) bound
  let (term, grade, ty) ← elabs.code (← scope.push name.getId bound name) body
  unless ← isDefEq grade (const ``Syntax.Type.Grade.prob) do
    throwErrorAt body "`mem` memoizes a `prob` computation, and this body is `{← ppGrade grade}`."
  let body := parameterBody name.getId term
  return (← mkAppM ``Syntax.Core.Code.mem #[evidence, body], const ``Syntax.Type.Grade.prob,
    mkApp2 (const ``Syntax.Type.Ty.arrow) bound ty)

def elabFix (elabs : Elaborators) (scope : Scope) (ref initial body : Syntax)
    (expected? : Option Expr) : TermElabM (Expr × Expr × Expr) := do
  let some (state, stateAnnotation?, again, againAnnotation?, body) := fixParts? body
    | throwErrorAt ref "`fix` takes an initial state and one function of the state and \
        `again`, as in `fix init fun s again => …`"
  let declared? ← stateAnnotation?.mapM (elabScopedValueType scope)
  let (initial, stateTy) ← elabs.val scope initial declared?
  if let (some annotation, some declared) := (stateAnnotation?, declared?) then
    expectTy annotation m!"`{state.getId}`" stateTy declared
  let result ← expected?.getDM freshTy
  let againTy := mkApp2 (const ``Syntax.Type.Ty.arrow) stateTy
    (mkApp2 (const ``Syntax.Type.Ty.thunk) (const ``Syntax.Type.Grade.sfin) result)
  if let some annotation := againAnnotation? then
    expectTy annotation m!"`{again.getId}`" againTy (← elabScopedValueType scope annotation)
  let inner ← (← scope.push again.getId againTy again).push state.getId stateTy state
  let hint ← instantiateMVars result
  let (term, grade, bodyTy) ← elabs.code inner body (if hint.isMVar then none else some hint)
  unless ← isDefEq grade (const ``Syntax.Type.Grade.sfin) do
    throwErrorAt body "`fix` recurses on `sfin` computations, and this body is \
      `{← ppGrade grade}`. Write `lift` inside it, and `promote (fix …)` for a probability \
      recursion."
  expectTy body m!"this body's result" bodyTy result
  return (← mkAppM ``Syntax.Core.Code.fix #[initial, term], const ``Syntax.Type.Grade.sfin, ← instantiateMVars result)

def elabVmap (elabs : Elaborators) (scope : Scope) (ref values body : Syntax) :
    TermElabM (Expr × Expr × Expr) := do
  let some (name, annotation?, body) ← liftMacroM (unaryFun? body true)
    | throwErrorAt ref "`vmap` takes a tensor and one function of its element, as in \
        `vmap t fun x => …`"
  let (values, valuesTy) ← elabs.val scope values none
  let (shape, argument) ←
    match (← whnfR valuesTy).getAppFnArgs with
    | (``Syntax.Type.Ty.tensor, #[shape, argument]) => pure (shape, argument)
    | _ =>
      throwErrorAt ref "`vmap` maps across a tensor, and this value has type `{← ppTy valuesTy}`"
  if let some annotation := annotation? then
    let declared ← elabScopedValueType scope annotation
    expectTy annotation m!"`{name.getId}`" argument declared
  let (term, grade, ty) ← elabs.code (← scope.push name.getId argument name) body
  return (← mkAppM ``Syntax.Core.Code.vmap #[values, parameterBody name.getId term], grade,
    mkApp2 (const ``Syntax.Type.Ty.tensor) shape ty)

def elabUnaryCodeForm? (elabs : Elaborators) (scope : Scope) (stx argument : Syntax) (name : Name)
    (expected? : Option Expr) : TermElabM (Option (Expr × Expr × Expr)) := do
  match name with
  | `exp | `log | `sqrt =>
      let positive ← match expected? with
        | some ty => pure (Leaf.hasDomain (← whnfR ty) .positive)
        | none => pure false
      if name == `exp && positive then
        let (arg, _) ← elabs.val scope argument (some (Leaf.realType .all))
        return some (← mkAppM ``Syntax.Core.Code.ret #[← mkAppM ``Syntax.Core.Val.exp #[arg]],
          const ``Syntax.Type.Grade.prob, Leaf.realType .positive)
      if name == `sqrt || name == `log then
        let spelled := Leaf.realType (if name == `sqrt then .nonneg else .positive)
        if let some (arg, ty) ← carrierOf? elabs scope argument spelled then
          if name == `sqrt && Leaf.hasDomain (← whnfR ty) .nonneg then
            return some (← mkAppM ``Syntax.Core.Code.ret #[← scalarRow ``Syntax.Core.Val.sqrt #[arg]],
              const ``Syntax.Type.Grade.prob, Leaf.realType .nonneg)
          if Leaf.hasDomain (← whnfR ty) .positive then
            let value ← if name == `sqrt then scalarRow ``Syntax.Core.Val.sqrt #[arg]
            else mkAppM ``Syntax.Core.Val.log #[arg]
            let ty := Leaf.realType (if name == `sqrt then .positive else .all)
            return some (← mkAppM ``Syntax.Core.Code.ret #[value], const ``Syntax.Type.Grade.prob, ty)
        let (carrier, classifier) :=
          if name == `sqrt then ("`ℝ≥0` or `ℝ>0`", "toNNReal?") else ("`ℝ>0`", "toPositive?")
        throwErrorAt argument "`{name}` reads {carrier}, and this argument is not \
        one. Classify it with `{classifier}` and match on the result."
      let (arg, _) ← elabs.val scope argument (some (Leaf.realType .all))
      return some (← mkAppM ``Syntax.Core.Code.ret #[← widenValue (← mkAppM ``Syntax.Core.Val.exp #[arg]) .all],
        const ``Syntax.Type.Grade.prob, Leaf.realType .all)
  | `pure =>
      let (value, ty) ← elabs.val scope argument expected?
      return some (← mkAppM ``Syntax.Core.Code.ret #[value], const ``Syntax.Type.Grade.prob, ty)
  | `score =>
      let (weight, _) ← elabs.val scope argument (some (Leaf.realType .nonneg))
      return some (← mkAppM ``Syntax.Core.Code.score #[weight], const ``Syntax.Type.Grade.sfin, const ``Syntax.Type.Ty.unit)
  | `promote =>
      let (body, grade, ty) ← elabs.code scope argument expected?
      unless ← isDefEq grade (const ``Syntax.Type.Grade.sfin) do
        throwErrorAt argument "`promote` takes an `sfin` computation, and this one is \
        `{← ppGrade grade}`."
      return some (← mkAppM ``Syntax.Core.Code.promote #[body], const ``Syntax.Type.Grade.prob, ty)
  | `normalizeTotal =>
      let body? ← expected?.bindM fun expected => do
        let expected ← whnfR expected
        return if expected.isAppOfArity ``Syntax.Core.Normalized 1 then some expected.appArg! else none
      let (body, grade, ty) ← elabs.code scope argument body?
      unless ← isDefEq grade (const ``Syntax.Type.Grade.sfin) do
        throwErrorAt argument "`normalizeTotal` takes an `sfin` computation, and this one \
        is `{← ppGrade grade}`. Write `lift` inside."
      return some (← mkAppM ``Syntax.Core.Code.normalizeTotal #[body], const ``Syntax.Type.Grade.prob,
        mkApp (const ``Syntax.Core.Normalized) ty)
  | `lift =>
      let (body, grade, ty) ← elabs.code scope argument expected?
      unless ← isDefEq grade (const ``Syntax.Type.Grade.prob) do
        throwErrorAt argument "`lift` takes a `prob` computation, and this one is \
        already `{← ppGrade grade}`. Drop `lift`."
      return some (← mkAppM ``Syntax.Core.Code.lift #[body], const ``Syntax.Type.Grade.sfin, ty)
  | `force =>
      let (value, ty) ← elabs.val scope argument none
      let reduced ← whnfR ty
      let (value, reduced) ← if reduced.isAppOf ``Syntax.Type.Ty.thunk then
        pure (value, reduced)
      else readThroughAlias value ty
      match reduced.getAppFnArgs with
      | (``Syntax.Type.Ty.thunk, #[grade, result]) =>
          return some (← mkAppM ``Syntax.Core.Code.force #[value], grade, result)
      | _ =>
          throwErrorAt argument "`force` runs a thunk, and this value has type \
        `{← ppTy ty}`"
  | `superpose => return some (← elabSuperpose elabs scope stx argument)
  | _ => return none

def elabCodeOther (elabs : Elaborators) (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr × Expr) := do
  if readsNatMatch scope stx then
    if let some result ← elabs.codeForm `natMatch scope stx expected? then return result
  if stx.isOfKind ``Expand.memRecRank || stx.isOfKind ``Expand.memRecStructural then
    let some result ← elabs.codeForm `memRec scope stx expected? | refuseForm stx `memRec
    return result
  if ← isDeclaredMatch stx then
    if let some result ← elabs.codeForm `declaredMatch scope stx expected? then return result
  if let some (discriminant, leftName, leftBody, rightName, rightBody) := sumMatchParts? stx then
    let (term, _) ← elabSumCases elabs scope stx discriminant leftName leftBody rightName rightBody
      expected? (value := false)
    let some (_, .code grade ty) ← viewType (← inferType term) | unreachable!
    return (term, grade, ty)
  if let some (head, arguments) := appParts? stx then
    if head.isIdent && !(scope.shadowsHead head) then
      let name := head.getId.eraseMacroScopes
      if name == `fold then
        if let some result ← elabs.codeForm `fold scope stx expected? then return result
      if name == `prim then return ← elabPrim elabs scope stx arguments
      match Draw.surfaceDraws (← getEnv) name with
      | [] => pure ()
      | [constant] => return ← elabSurfaceDraw elabs scope stx name constant arguments
      | constants => return ← elabOverloadedDraw elabs scope stx head name constants arguments
      if derivedCodeForm name arguments.size then
        if let some result ← elabs.codeForm name scope stx expected? then return result
      if arguments.size == 1 then
        if let some result ← elabUnaryCodeForm? elabs scope stx arguments[0]! name expected? then
          return result
      if arguments.size == 2 && name == `mem && (funParts? arguments[1]!).isSome then
        return ← elabMemWith elabs scope stx arguments[0]! arguments[1]!
      if arguments.size == 2 && name == `vmap then
        return ← elabVmap elabs scope stx arguments[0]! arguments[1]!
      if arguments.size == 2 && name == `fix then
        return ← elabFix elabs scope stx arguments[0]! arguments[1]! expected?
    let argument (stx : Syntax) (ty : Expr) := return (← elabs.val scope stx (some ty)).1
    if let some (term, .code grade result) ←
        elabCombinator? elabs scope head arguments expected? false (early := true) then
      return (term, grade, result)
    if let some call ← selfCall? scope stx head arguments (value := false) then return call
    if let some (term, .code grade result) ←
        elabCallWith? scope head arguments (value := false) argument then
      return (term, grade, result)
    unless arguments.any (mentionsSurfaceName scope) do
      if let some spliced ← observing? (withoutErrToSorry (elabSplice elabs scope stx)) then
        return spliced
    if let some (term, .code grade result) ←
        elabCombinator? elabs scope head arguments expected? false then
      return (term, grade, result)
  if let some call ← selfCall? scope stx stx #[] (value := false) then return call
  boolCasesOrEscape scope stx (elabSplice elabs scope stx) (elabs.code scope · expected?)

def forParts? (statement : Syntax) : TermElabM (Option (Syntax × Syntax × Syntax)) := do
  match parseForParts? statement with
  | .ok parts => return parts
  | .error (ref, message) => throwErrorAt ref "{message}"

def checkReassignable (scope : Scope) (ref : Syntax) (name : Name) : TermElabM Unit := do
  if scope.frozen.contains name then
    throwErrorAt ref "only a statement of a loop body or of the block that declares \
      `{name}` may reassign it. Choose the value here and reassign once: \
      `{name} ← if c then m else pure {name}`."
  unless scope.mutable.contains name do
    if scope.binders.any (fun binder => binder.name == name && binder.slot.isSome) then
      throwErrorAt ref "`{name}` here is a `let` or a loop's element that shadows the mutable \
        `{name}`, so it cannot be reassigned. Name one of them differently."
    throwErrorAt ref "`{name}` is not mutable. Declare it `let mut {name} := …`, or \
      bind a new name."

def refuseLoopForm (scope : Scope) (statement : Syntax) : TermElabM Unit := do
  match classifyLoopRefusal statement with
  | .breakStmt =>
      throwErrorAt statement "λCh loops run once per element and have no `break`. Keep a flag \
      in the state, as in `done := done || c`, and let each step read it."
  | .continueStmt =>
      throwErrorAt statement "λCh has no `continue`. Choose the step's new value in a value, \
      as in `x := if c then x else e`."
  | .whileOrRepeat =>
      throwErrorAt statement "λCh loops only over a runtime list. To retry until an attempt \
      succeeds, write `loop` with an `Option` attempt."
  | .none => pure ()
  if declaresMutable statement && (mutableDeclaration? statement).isNone then
    throwErrorAt statement "declare one mutable variable per `let mut`, by name."
  if let some (name, _, _) := reassignment? statement then
    checkReassignable scope statement name.getId.eraseMacroScopes

def elabFoldReturn (elabs : Elaborators) (scope : Scope) (statement : Syntax)
    (assigned? : Option (Syntax × Syntax)) : TermElabM (Expr × Expr × Expr) := do
  let some tail := scope.foldTail |
    throwErrorAt statement "`ch_fold_return%` closes a loop body, and is not one"
  let assigned ← assigned?.mapM fun (ident, value) => do
    let name := ident.getId.eraseMacroScopes
    checkReassignable scope statement name
    let some binder := scope.binders.find? (·.name == name) | unreachable!
    let (value, ty) ← elabs.val scope.nested value (some binder.ty)
    expectTy ident m!"`{name}`" ty binder.ty
    return (binder.slot, value)
  let values ← tail.slots.mapM fun slot => do
    if let some (some assignedSlot, value) := assigned then
      if assignedSlot == slot then return value
    let some index := scope.slotIndex? slot | unreachable!
    return (← mkVar scope index).1
  let value ← stateValue scope.ctx values
  let hole ← mkFreshExprMVar (some (mkApp3 (const ``Syntax.Core.Code) scope.ctx tail.grade tail.stateTy))
  tail.hole.set (some (hole, value))
  return (hole, tail.grade, tail.stateTy)

def nestedBranchCode (scope : Scope) (condition left leftGrade right rightGrade : Expr) :
    TermElabM (Expr × Expr) := do
  let leftProb ← isProb leftGrade
  let rightProb ← isProb rightGrade
  let grade :=
    const (if leftProb && rightProb then ``Syntax.Type.Grade.prob else ``Syntax.Type.Grade.sfin)
  let left ← if leftProb && !rightProb then mkAppM ``Syntax.Core.Code.lift #[left] else pure left
  let right ← if rightProb && !leftProb then mkAppM ``Syntax.Core.Code.lift #[right] else pure right
  let unitTy := const ``Syntax.Type.Ty.unit
  let unit ← mkAppOptM ``Syntax.Core.Val.unit #[some scope.ctx]
  let yes ← mkAppOptM ``Syntax.Core.Val.inl #[some scope.ctx, some unitTy, some unitTy, some unit]
  let no ← mkAppOptM ``Syntax.Core.Val.inr #[some scope.ctx, some unitTy, some unitTy, some unit]
  let scrutinee ← mkAppM ``Syntax.Core.Val.ite #[condition, yes, no]
  let left ← mkAppM ``Syntax.Core.Phrase.weaken #[unitTy, left]
  let right ← mkAppM ``Syntax.Core.Phrase.weaken #[unitTy, right]
  return (← mkAppM ``Syntax.Core.Code.sumCases #[scrutinee, left, right], grade)

partial def elabEffectfulValue (elabs : Elaborators) (outer : Scope) (stx : Syntax)
    (expected? : Option Expr) (code : Bool) : TermElabM (Expr × Expr × Expr) := withRef stx do
  let scope ← outer.descend stx
  if let some (value, ty) ← observing? (elabs.val scope stx expected?) then
    return (← mkAppM ``Syntax.Core.Code.ret #[value], const ``Syntax.Type.Grade.prob, ty)
  if stx.isOfKind ``Parser.Term.nestedAction then
    match classifyTailStmt (stx.getArg 1) with
    | .actionStmt action => return ← elabs.code scope.nested action expected?
    | _ => throwErrorAt stx "a nested draw needs a computation, as in `(← do …)`"
  let branch (condition onTrue onFalse : Syntax) (trueCode falseCode : Bool) : TermElabM
      (Expr × Expr × Expr) := do
    let (source, sourceGrade, conditionTy) ← elabEffectfulValue elabs scope condition
      (some (const ``Syntax.Type.Ty.bool)) false
    let name := Name.num `ch_effect scope.binders.length
    let inner ← scope.push name conditionTy condition
    let (condition, _) ← mkVar inner 0
    let (left, leftGrade, result) ← elabEffectfulValue elabs inner onTrue expected? trueCode
    let (right, rightGrade, _) ← elabEffectfulValue elabs inner onFalse (some result) falseCode
    let (body, branchGrade) ← nestedBranchCode inner condition left leftGrade right rightGrade
    return (← mkAppM ``Syntax.Core.Code.bind #[source, body],
      mkApp2 (const ``Syntax.Type.Grade.join) sourceGrade branchGrade, result)
  match classifyEffectSyntax stx with
  | .paren inner => return ← elabEffectfulValue elabs scope inner expected? code
  | .ite condition onTrue onFalse => return ← branch condition onTrue onFalse code code
  | .and left right => return ← branch left right (← `(false)) true false
  | .or left right => return ← branch left (← `(true)) right false true
  | .other => pure ()
  if let some path := nestedEffectPath? stx depthLimit then
    let rec read (written : Syntax) : List Nat → Syntax
      | [] => written
      | index :: rest => read (written.getArg index) rest
    let rec replace (written replacement : Syntax) : List Nat → Syntax
      | [] => replacement
      | index :: rest => written.setArg index (replace (written.getArg index) replacement rest)
    let nested := read stx path
    let nestedExpected :=
      if isArithInfix stx && !nested.isOfKind ``Parser.Term.nestedAction then expected? else none
    let (source, sourceGrade, ty) ← elabEffectfulValue elabs scope nested nestedExpected false
    let name := Name.num `ch_effect scope.binders.length
    let inner ← scope.push name ty nested
    let rewritten := replace stx (mkIdentFrom nested name) path
    let (body, bodyGrade, result) ← elabEffectfulValue elabs inner rewritten expected? code
    return (← mkAppM ``Syntax.Core.Code.bind #[source, body],
      mkApp2 (const ``Syntax.Type.Grade.join) sourceGrade bodyGrade, result)
  if containsNestedAction stx &&
      (isFunction stx || stx.isOfKind ``Parser.Term.let) then
    throwErrorAt stx "a nested draw cannot be hoisted across this value binder. \
      Keep it inside a computation body."
  if code then
    if let some result ← observing? (elabs.code scope.nested stx expected?) then return result
  let (value, ty) ← elabs.val scope stx expected?
  return (← mkAppM ``Syntax.Core.Code.ret #[value], const ``Syntax.Type.Grade.prob, ty)

def elabCodeWith (elabs : Elaborators) (outer : Scope) (stx : Syntax)
    (expected? : Option Expr := none) : TermElabM (Expr × Expr × Expr) := withRef stx do
  let scope ← outer.descend stx
  if (nestedEffectPath? stx depthLimit).isSome || isBoolBinOp stx then
    return ← elabEffectfulValue elabs scope stx expected? true
  if let some expanded ← expandNotation? scope ``Expand.codeNotation stx then
    return ← elabs.code scope expanded expected?
  if stx.isIdent && stx.getId.eraseMacroScopes == `π then
    if let some expected := expected? then
      if Leaf.hasDomain (← whnfR expected) .positive then
        return (← mkAppM ``Syntax.Core.Code.ret #[← mkAppOptM ``Syntax.Core.Val.pi #[some scope.ctx]],
          const ``Syntax.Type.Grade.prob, Leaf.realType .positive)
    let value ← mkAppOptM ``Syntax.Core.Val.pi #[some scope.ctx]
    return (← mkAppM ``Syntax.Core.Code.ret #[← widenValue value .all], const ``Syntax.Type.Grade.prob, Leaf.realType .all)
  if stx.isIdent &&
      stx.getId.eraseMacroScopes == `uniform &&
      !(scope.binders.any (·.name == `uniform)) then
    addConstInfo stx ``Syntax.Core.Uniform
    return (← mkAppOptM ``Syntax.Core.Uniform #[some scope.ctx], const ``Syntax.Type.Grade.prob, Leaf.realType .unitInterval)
  if stx.isIdent &&
      stx.getId.eraseMacroScopes == `fail &&
      !(scope.binders.any (·.name == `fail)) then
    let ty ← match expected? with
      | some ty => pure ty
      | none => mkFreshExprMVar (some tyConst)
    return (← mkAppOptM ``Syntax.Core.Code.fail #[some scope.ctx, some ty], const ``Syntax.Type.Grade.sfin, ty)
  match classifyCodeSyntax stx with
  | .paren inner => elabs.code scope inner expected?
  | .doBlock seq => elabs.seq scope (doElems seq) expected?
  | .collect => refuseForm stx `collect
  | .observe =>
      throwErrorAt stx "Use `import RePPL.Density` or `import RePPL` to score an observation with `observe`."
  | .other => elabCodeOther elabs scope stx expected?

def elabSeqWith (elabs : Elaborators) (scope : Scope) (statements : List Syntax)
    (expected? : Option Expr := none) : TermElabM (Expr × Expr × Expr) :=
  match statements with
  | [] => throwError "an empty block has no result"
  | [last] =>
      withRef last do
        refuseLoopForm scope last
        match classifyFoldReturn last with
        | .plain => return ← elabFoldReturn elabs scope last none
        | .assigned name value => return ← elabFoldReturn elabs scope last (some (name, value))
        | .none => pure ()
        if (← forParts? last).isSome then return ← elabs.loopForm scope last [] [] expected?
        if let some replaced ← expandStatement? scope last then
          return ← elabs.seq scope replaced expected?
        rejectBranching last
        if let some term := doMatchTerm? last then return ← elabs.code scope.nested term expected?
        match classifyTailStmt last with
        | .returnStmt value =>
            addConstInfo (last.getArg 0) ``Syntax.Core.Code.ret
            return ← elabEffectfulValue elabs scope.nested value expected? false
        | .actionStmt action => elabs.code scope.nested action expected?
        | .other =>
            if (reassignment? last).isSome then
              throwErrorAt last "a reassignment binds for the statements after it, and none \
          follow. End the block with `return` of the value."
            throwErrorAt last "a block must end in a computation or `return`"
  | statement :: rest =>
      withRef statement do
        refuseLoopForm scope statement
        if (doMatchTerm? statement).isSome && returnsFromBlock statement then
          throwErrorAt statement "`return` in a non-tail `match` leaves the surrounding block. \
        λCh has no early exit."
        let bindTo (name : Name) (ref : Syntax) (annotation? : Option Syntax) (action : Syntax) (valueBinding :
          Bool := false) (mutable : Bool := false) (fixed? : Option Expr := none) (slot : Option
            Nat := none) (reassigns? : Option Nat := none) (stateAlias := false) :
            TermElabM (Expr × Expr × Expr) := do
          if (statement.getArg 0).isAtom && (statement.getArg 0).getAtomVal == "let" then
            addConstInfo (statement.getArg 0) ``Syntax.Core.Code.bind
          let declared? ← match annotation? with
            | some annotation => some <$> elabScopedValueType scope annotation
            | none => pure fixed?
          let (source, left, first) ← if valueBinding then do
            elabEffectfulValue elabs scope.nested action declared? false
          else elabs.code scope.nested action declared?
          if let some declared := declared? then
            expectTy (annotation?.getD ref) m!"`{name}`" first declared
          let inner ← scope.push name first ref mutable slot
          let inner ← if scope.recursiveTables.isEmpty then pure inner else do
            match (← whnfR source).getAppFnArgs with
            | (``Syntax.Core.Phrase.ret, #[_, _, value]) =>
                inner.withFact (← mkAppM ``Syntax.Core.PathFacts.assigned #[value])
            | _ => pure inner
          let (body, right, result) ← elabs.seq inner rest expected?
          if scope.inference.isNone && (← instantiateMVars first).isMVar then
            throwErrorAt ref "an intermediate expression needs a type. Annotate its binding."
          let body := bindingBody name mutable body reassigns? stateAlias
          let (term, grade) ← sequence scope source left body right
          return (term, grade, result)
        if (← forParts? statement).isSome then
          return ← elabs.loopForm scope statement [] rest expected?
        if let some (name, annotation?, source, valueBinding) := mutableDeclaration? statement then
          let run := statements.takeWhile (mutableDeclaration? · |>.isSome)
          if let loop :: following := statements.drop run.length then
            if let some (_, list, body) ← forParts? loop then
              let declared := run.filterMap mutableDeclaration? |>.map (·.1.getId.eraseMacroScopes)
              let candidates := scope.mutable.reverse.filter (!scope.frozen.contains ·) ++ declared
              if loopState candidates body == declared && !mentionsAny declared list then
                let result ← elabs.loopForm scope loop run following expected?
                for read in loop :: run do
                  markForm scope .statement read
                return result
          return ← bindTo name.getId name annotation? source valueBinding (mutable := true)
            (slot := some scope.binders.length)
        if let some (name, source, valueBinding) := reassignment? statement then
          let some index := scope.binders.findIdx? (·.name == name.getId.eraseMacroScopes) |
            unreachable!
          let binder := scope.binders[index]!
          return ← bindTo binder.name name none source valueBinding (mutable := true)
            (fixed? := some binder.ty) (slot := binder.slot) (reassigns? := some index)
        if let some (name, slot, value) := stateAssignParts? statement then
          return ← bindTo name.getId name none value (valueBinding := true) (mutable := true)
            (slot := some slot.getNat) (stateAlias := true)
        if let some replaced ← expandStatement? scope statement then
          return ← elabs.seq scope (replaced ++ rest) expected?
        rejectBranching statement
        if let some term := doMatchTerm? statement then return ← bindTo `_ statement none term
        match classifySeqStmt statement with
        | .letBindDo name annotation? seq =>
            bindTo name.getId name (annotation?.map (·.raw)) (← `(do $seq))
        | .letBind name annotation? action =>
            bindTo name.getId name (annotation?.map (·.raw)) action
        | .letVal name annotation? value =>
            bindTo name.getId name (annotation?.map (·.raw)) value (valueBinding := true)
        | .returnStmt =>
            if scope.loopBody then
              throwErrorAt statement "a loop body has no `return`: each step's result is its state. \
          Reassign the state, and return after the loop."
            throwErrorAt statement "`return` ends a block. λCh has no early exit."
        | .actionStmt action => bindTo `_ statement none action
        | .other =>
            throwErrorAt statement "this `do` form is not part of λCh. A block is a sequence of \
        `let x := v`, `let x ← c`, and `c`, ending in a computation or `return v`."

mutual

partial def elabVal (forms : Forms) (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr) := do
  let result ← elabValWith
    (forms.elaborators (elabVal forms) (fun s x e => elabCode forms s x e)
      (fun s x e => elabSeq forms s x e))
    scope stx expected?
  markForm scope .value stx
  return result

partial def elabCode (forms : Forms) (scope : Scope) (stx : Syntax)
    (expected? : Option Expr := none) : TermElabM (Expr × Expr × Expr) := do
  let result ← elabCodeWith
    (forms.elaborators (elabVal forms) (fun s x e => elabCode forms s x e)
      (fun s x e => elabSeq forms s x e))
    scope stx expected?
  markForm scope .computation stx
  return result

partial def elabSeq (forms : Forms) (scope : Scope) (statements : List Syntax)
    (expected? : Option Expr := none) : TermElabM (Expr × Expr × Expr) := do
  let result ← elabSeqWith
    (forms.elaborators (elabVal forms) (fun s x e => elabCode forms s x e)
      (fun s x e => elabSeq forms s x e))
    scope statements expected?
  if let statement :: _ := statements then markForm scope .statement statement
  return result

end

def Forms.surface (forms : Forms) : Elaborators :=
  forms.elaborators (elabVal forms) (fun s x e => elabCode forms s x e)
    (fun s x e => elabSeq forms s x e)

def selfCallSites (code : Expr) : MetaM (Array Syntax) := do
  let found ← IO.mkRef #[]
  Meta.forEachExpr code fun
    | .mdata data _ => do
        if let some (.ofSyntax site) := data.find selfCallKey then found.modify (·.push site)
    | _ => pure ()
  found.get

def elabDeclarationBody (elabs : Elaborators) (scope : Scope) (parameters : Array Ident)
    (body : Syntax) (ty : Expr) : TermElabM (Expr × Expr × Expr) := do
  if scope.recursion.isNone then return ← elabs.code scope body (some ty)
  let saved ← saveState
  let names ← getDeclNGen
  let result ← elabs.code scope body (some ty)
  let sites ← selfCallSites (← instantiateMVars result.1)
  if sites.isEmpty then return result
  saved.restore (restoreInfo := true)
  setDeclNGen names
  let recursive ← liftMacroM (recursiveBody parameters sites body)
  elabs.code { scope with recursion := none } recursive (some ty)

def resolvePending (pending : Array (MVarId × TermElabM Expr)) (body : Expr) : TermElabM Unit := do
  if pending.isEmpty then return
  let mut live := Std.HashSet.ofArray (← getMVars body)
  for (slot, build) in pending do
    unless live.contains slot do continue
    let value ← slot.withContext build
    slot.assign value
    for id in ← getMVars value do live := live.insert id

def resolveDomains (conflicts : Array DomainConflict) (body : Expr) :
    TermElabM (Array (MVarId × Expr)) := do
  if conflicts.isEmpty then return #[]
  let live := Std.HashSet.ofArray (← getMVars body)
  let mut choices : Std.HashMap MVarId (List Syntax.Type.Domain × Syntax) := {}
  for use in conflicts do
    unless live.contains use.slot do continue
    let (possible, ref) := choices.getD use.parameter (Leaf.realDomains, use.ref)
    let allowed := possible.filter fun d => d.leb use.source && canWiden d use.target use.operand
    if allowed.isEmpty then
      throwErrorAt use.ref "no real domain for `{use.ref}` can serve all its uses. \
        This use needs `{← ppTy (Leaf.realType use.target)}`. Use an explicit conversion."
    choices := choices.insert use.parameter (allowed, ref)
  let mut hints := #[]
  for (key, possible, ref) in choices do
    let some best := possible.find? fun d => possible.all fun e => e.leb d
      | throwErrorAt ref "several real domains fit `{ref}`. Annotate the parameter."
    hints := hints.push (key, Leaf.realType best)
  return hints

def readDeclaration (elabs : Elaborators) (scope : Scope) (body : Syntax) : TermElabM Expr := do
  let form := unparen body
  match classifyCodeSyntax form with
  | .doBlock .. | .collect | .observe => return (← elabs.code scope body none).1
  | _ => pure ()
  if form.isOfKind ``Parser.Term.fun then return (← elabs.val scope body none).1
  match ← Term.observing (elabs.val scope body none) with
  | result@(.ok ..) => return (← applyResult result).1
  | .error valueError _ =>
    match ← Term.observing (elabs.code scope body none) with
    | result@(.ok ..) => return (← applyResult result).1
    | .error codeError _ =>
      if codeError.toMessageData.hasTag (· == escapedNameTag) then throw valueError
      if valueError.toMessageData.hasTag (· == escapedNameTag) then throw codeError
      if codeError.getRef.getPos?.getD 0 > valueError.getRef.getPos?.getD 0 then throw codeError
      throw valueError

def inferDeclaration (scope : Scope) (body : Syntax) (goal expected : Expr)
    (read : Scope → TermElabM Expr) : TermElabM Expr := withoutErrToSorry do
  let saved ← saveState
  let names ← getDeclNGen
  let conflicts ← IO.mkRef #[]
  let readWith (parameters : Array MVarId) := do
    let overloads ← IO.mkRef #[]
    let term ← read { scope with inference := some ⟨parameters, conflicts, overloads⟩ }
    resolvePending (← overloads.get).reverse term
    return term
  let term ← readWith (← getMVars goal)
  let hints ← resolveDomains (← conflicts.get) term
  let term ← if hints.isEmpty then pure term else do
    saved.restore (restoreInfo := true)
    setDeclNGen names
    for (key, ty) in hints do
      unless ← isDefEq (mkMVar key) ty do
        throwErrorAt body "annotate the input shared by these real domains"
    readWith #[]
  synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  for binder in scope.binders.reverse do binder.requireType
  let actual ← inferType term
  unless ← isDefEq goal actual do throwErrorAt body "the inferred type is {actual}, expected {goal}"
  let some (ctx, view) ← viewType goal
    | throwErrorAt body "expected a λCh value or computation"
  let ty ← match view with
    | .code grade result =>
        pure (mkApp3 (const ``Syntax.Core.Code) ctx (← whnfD grade) result)
    | .val result => pure (mkApp2 (const ``Syntax.Core.Val) ctx result)
    | _ => throwErrorAt body "expected a λCh value or computation"
  if ty.hasExprMVar then throwErrorAt body "the declaration needs an input or result type."
  if term.hasExprMVar then
    throwErrorAt body "an intermediate expression needs a type. Annotate its binding."
  unless ← isDefEq expected ty do throwErrorAt body "the inferred type is {ty}, expected {expected}"
  return term

partial def elabChTermWith (elabs : Elaborators) (inherited : List Binder := []) : TermElab :=
  fun stx expectedType? => do
    let inferred := stx.isOfKind ``chInferred
    unless inferred do tryPostponeIfNoneOrMVar expectedType?
    let some expected := expectedType?
      | throwError "`ch%` reads its context from the expected type. Ascribe one: \
        `(ch% … : Code [] .prob .bool)`."
    let expectedType ← if inferred then elabType stx[1] else pure expected
    let some (context, view) ← viewType expectedType
      | throwError "`ch%` builds a `Val` or a `Code`, but the expected type is{indentExpr expectedType}"
    if let .other := view then
      unless inferred do
        let type ← whnfD expectedType
        if let (``Syntax.Core.Phrase, #[_, judgment]) := type.getAppFnArgs then
          tryPostponeIfMVar judgment
    let stx := if inferred then stx[2] else stx
    unless stx.isOfKind ``chTerm do throwErrorAt stx "expected a `ch%` quotation"
    let names ←
      if (stx.getArg 1).isNone then pure #[]
      else
        let form := ((stx.getArg 1).getArg 0).getArg 0
        if form.getKind == ``chNames then
          let written := (form.getArg 1).getSepArgs.reverse.map chNameText
          throwErrorAt form "λCh names a context outermost first, without brackets. Write \
          `ch% {", ".intercalate written.toList} ⊢ …`."
        pure form.getSepArgs.reverse
    let mut base ← whnfR context
    let mut outer : Array Binder := #[]
    for name in names do
      match base.getAppFnArgs with
      | (``List.cons, #[_, ty, rest]) =>
        let id := if (name.getArg 0).isIdent then (name.getArg 0).getId.eraseMacroScopes else `_
        refuseReserved id name
        outer := outer.push { name := id, ty, ref := name }
        base ← whnfR rest
      | _ => throwErrorAt name "the declared context {← ppCtx context} has \
        {if outer.size == 1 then "one entry" else s!"{outer.size} entries"}, so `{name}` names \
        nothing"
    let body := stx.getArg 2
    let reached ← IO.mkRef false
    let declaration := (← getOptions).get recursionKey Name.anonymous
    let recursion : Option Recursion := if declaration.isAnonymous then none else some
      { name := declaration, arity := outer.size
        computation := match view with
          | .code grade ty => some (grade, ty)
          | _ => none }
    let parameters := outer.reverse.map fun binder =>
      if (binder.ref.getArg 0).isIdent then ⟨binder.ref.getArg 0⟩ else mkIdent binder.name
    let check (scope : Scope) : TermElabM Expr := do
      match view with
      | .val ty =>
        let (value, _) ← elabs.val scope body (some ty)
        ensureHasType expectedType value
      | .code grade ty =>
        let (code, actualGrade, actualTy) ← elabDeclarationBody elabs scope parameters body ty
        expectTy body m!"this block's result" actualTy ty
        let (code, actualGrade) ← atOpaqueGrade scope code actualGrade grade
        unless ← isDefEq actualGrade grade do
          throwErrorAt body (← gradeAdvice actualGrade grade)
        ensureHasType expectedType code
      | .args _ =>
        throwError "`ch%` builds a `Val` or a `Code`. An argument tuple is written inside `prim`."
      | .other =>
        if inferred then return ← readDeclaration elabs scope body
        throwError "`ch%` builds a `Val` or a `Code`, and the expected type\
        {indentExpr (← instantiateMVars expectedType)}\ndoes not say which. Ascribe the \
        judgment, as in `(ch% … : Code [] .prob .bool)`."
    let read (opaqueGrades : Bool) : TermElabM Expr :=
      withTheReader Core.Context
        (fun context => { context with options := context.options.erase recursionKey }) do
      let scope : Scope :=
        { binders := outer.toList
          forbidden := inherited.filter fun binder => !outer.any (·.name == binder.name)
          quotation := some (fun inherited => elabChTermWith elabs inherited)
          base, opaqueGrades, opaqueReached := some reached, recursion }
      if inferred then inferDeclaration scope body expectedType expected check
      else check scope
    match ← Term.observing (withoutErrToSorry (read false)) with
    | result@(.ok ..) => applyResult result
    | .error failure _ =>
      unless ← reached.get do throw failure
      match ← Term.observing (withoutErrToSorry (read true)) with
      | result@(.ok ..) => applyResult result
      | .error .. => throw failure

def evidenceClasses : List Name := [``NeZero, ``Syntax.FirstOrder]

def indexType (ty : Expr) : MetaM Bool :=
  [``RePPL.Ch.Syntax.Type.Ty, ``Nat, ``RePPL.Ch.Syntax.Type.Shape].anyM fun name =>
    withReducible (isDefEq ty (const name))

def hostDataDepth : Nat := 16

partial def hostData (ty : Expr) (fuel : Nat := hostDataDepth) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.hasLooseBVars then return false
  if ty.isAppOf ``Fin || (← literalTypeOfLean? ty).isSome then return true
  let some name := ty.getAppFn.constName? | return false
  let env ← getEnv
  if fuel == 0 || isClass env name || !isStructure env name then return false
  withLocalDeclD `value ty fun value => do
    for field in getStructureFields env name do
      let some projection ← observing? (mkProjection value field) | return false
      let fieldTy ← inferType projection
      if ← isProp fieldTy then return false
      unless ← hostData fieldTy (fuel - 1) do return false
    return true

def literalNodes : List Name :=
  [``Syntax.Core.Phrase.literal, ``Syntax.Core.Val.literal, ``Syntax.Core.Phrase.rat,
    ``Syntax.Core.Val.rat, ``Syntax.Core.Phrase.bool, ``Syntax.Core.Val.bool,
    ``Syntax.Core.Phrase.nat, ``Syntax.Core.Val.nat, ``Syntax.Core.Phrase.atom,
    ``Syntax.Core.Val.atom]

partial def strayRead (host : FVarId) (term : Expr) : MetaM Bool := do
  unless term.containsFVar host do return false
  match term with
  | .fvar id => return id == host
  | .mdata _ inner => strayRead host inner
  | .proj _ _ inner => strayRead host inner
  | .lam _ domain body _ | .forallE _ domain body _ =>
      return (← strayRead host domain) || (← strayRead host body)
  | .letE _ ty value body _ =>
      return (← strayRead host ty) || (← strayRead host value) ||
        (← strayRead host body)
  | .app .. =>
      let head := term.getAppFn
      let arguments := term.getAppArgs
      if let some name := head.constName? then
        if literalNodes.contains name && arguments.size > 0 then
          return ← (arguments.pop).anyM (strayRead host)
        if Registry.Provenance.chDeclaredAttribute.hasTag (← getEnv) name then
          for index in [0:arguments.size] do
            let argument := arguments[index]!
            if argument == .fvar host then
              unless ← forwardedHostData head arguments index do return true
            else if ← strayRead host argument then return true
          return false
      if ← strayRead host head then return true
      arguments.anyM (strayRead host)
  | _ => return false
where
  forwardedHostData (head : Expr) (arguments : Array Expr) (index : Nat) : MetaM Bool := do
    let calleeTy ← inferType head
    let ty ← whnfR (← instantiateForall calleeTy (arguments.extract 0 index))
    let .forallE _ domain _ info := ty | return false
    return info.isExplicit && (← hostData domain)

def elabChFamilyImpl : TermElab := fun stx expectedType? => do
  let over := if (stx.getArg 1).isNone then Name.anonymous else ((stx.getArg 1).getArg 0).getId
  let count := (stx.getArg 2).isNatLit?.getD 0
  let locals := (← getLCtx).foldl (init := #[]) fun found decl =>
    if decl.isAuxDecl || decl.isImplementationDetail then found else found.push decl
  let header := locals.extract (locals.size - count) locals.size
  let outside := locals.extract 0 (locals.size - count)
  for index in [0:header.size] do
    let decl := header[index]!
    if !over.isAnonymous && index == 0 then continue
    let ty ← instantiateMVars decl.type
    if ← withReducible (isDefEq ty (const ``RePPL.Ch.Syntax.Core.Ctx)) then
      throwError "`{decl.userName}` is a context. A `ch def` names its outer context \
        once, with `over`: write `over {decl.userName}` after the declaration's name."
    if decl.binderInfo.isInstImplicit then
      let classIs := ty.getAppFn.constName?.any evidenceClasses.contains
      let closed := (Lean.collectFVars {} ty).fvarIds.all fun id => header.any (·.fvarId == id)
      unless (← isProp ty) && classIs && closed do
        throwError "`[{ty}]` is not an index. An index in brackets is proof evidence \
          about the header's indices from {evidenceClasses}. A class can carry a \
          program, and a program is an object parameter `(x : τ)`, not an index."
      continue
    if decl.binderInfo.isExplicit then
      unless ← hostData ty do
        throwError "`{decl.userName} : {ty}` is not host data. A `host` binder takes a \
          literal carrier or a structure of them with no proof field, which the body reads \
          as a literal. A program, a law or a kernel is an object parameter `(x : τ)`."
      continue
    unless ← indexType ty do
      if ← hostData ty then
        throwError "`{decl.userName} : {ty}` is data, not an index. An index is the outer \
          context (`over`), a type `Ty`, a shape number `Nat` or a `Shape`. Lean data the \
          body reads as a literal is a `host` binder, `(host {decl.userName} : {ty})`."
      throwError "`{decl.userName} : {ty}` is not an index. An index is the outer \
        context (`over`), a type `Ty`, a shape number `Nat` or a `Shape`. A value or a \
        program is an object parameter `(x : τ)`."
  let body ← elabTerm (stx.getArg 3) expectedType?
  synthesizeSyntheticMVarsNoPostponing
  let body ← instantiateMVars body
  let declared ← instantiateMVars (← match expectedType? with
  | some expected => pure expected
  | none => inferType body)
  let mut typed := Lean.collectFVars {} declared
  for decl in header do
    typed := Lean.collectFVars typed (← instantiateMVars decl.type)
  let read := Lean.collectFVars {} body
  for decl in header do
    unless decl.binderInfo.isExplicit do continue
    let ty ← instantiateMVars decl.type
    let sized ← indexType ty
    let remedy :=
      if sized then m!"A size is an index: make it one, `\{{decl.userName} : {ty}}`."
      else m!"Only an index sets a size, and a `host` binder is read as a literal."
    if typed.fvarSet.contains decl.fvarId then
      throwError "`{decl.userName}` is a `host` binder that a type in this declaration names, \
        so it sets a size. {remedy}"
    if ← strayRead decl.fvarId body then
      throwError "`{decl.userName}` sets this program's shape: it is read outside a literal. \
        {remedy}"
  let dependents (decl : LocalDecl) : MetaM MessageData := do
    let mut named := m!""
    for other in outside do
      unless read.fvarSet.contains other.fvarId do continue
      let otherTy ← instantiateMVars other.type
      if otherTy.containsFVar decl.fvarId then
        named := named ++ m!" Then `{other.userName}`, whose type names it, goes in the \
          header after it as a host binder, `(host {other.userName} : {otherTy})`."
    return named
  for decl in outside do
    let ty ← instantiateMVars decl.type
    if typed.fvarSet.contains decl.fvarId then
      throwError "`{decl.userName}` is a section variable in this declaration's type, so it \
        is an index. Write it in the header, `\{{decl.userName} : {ty}}`.{← dependents decl}"
    unless read.fvarSet.contains decl.fvarId do continue
    if decl.binderInfo.isInstImplicit then
      throwError "`[{ty}]` is a section instance this declaration reads. Evidence about an \
        index goes in the header, and a class can carry a program."
    unless ← hostData ty do
      throwError "`{decl.userName} : {ty}` is a section variable this declaration reads, and \
        its type is not host data. A section variable is read as a literal only when its \
        type is a literal carrier or a structure of them with no proof field. A program, a \
        law or a kernel is an object parameter `(x : τ)`."
    if ← strayRead decl.fvarId body then
      throwError "`{decl.userName}` sets this program's shape: it is read outside a literal. \
        Write it in the header as an index, `\{{decl.userName} : {ty}}`.{← dependents decl}"
  if count == 0 then return body
  return mkMData (KVMap.empty.setName familyKey over) body

end RePPL.Ch.Surface.Core

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
