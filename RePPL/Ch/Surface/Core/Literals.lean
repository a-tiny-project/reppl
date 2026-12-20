module
public import RePPL.Ch.Surface.Core.Scope
public import RePPL.Ch.Surface.Numeral
public meta import RePPL.Ch.Surface.Core.Scope
public meta import RePPL.Ch.Surface.Numeral
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.DocString.Links
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.DocString.Links
import all Lean.Elab.SyntheticMVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.SyntheticMVars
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

def literalSequence? (value type : Expr) : MetaM (Option Expr) := do
  let (extent, vector) ← match (← whnfR type).getAppFnArgs with
    | (``Array, #[_]) => pure (← whnf (← mkAppM ``Array.size #[value]), false)
    | (``Vector, #[_, extent]) => pure (extent, true)
    | _ => return none
  withLocalDeclD `i (mkApp (const ``Fin) extent) fun index => do
    let entry ← if vector then mkAppM ``Vector.get #[value, index] else
      mkAppM ``Array.getInternal #[value, ← mkAppM ``Fin.val #[index],
        ← mkAppM ``Fin.isLt #[index]]
    return some (← mkLambdaFVars #[index] entry)

partial def literalCarrierAt? (value source target : Expr) : MetaM (Option Expr) := do
  if ← isDefEq source target then return some value
  let source ← whnfR source
  let target ← whnfR target
  if target.isArrow then
    if let some sequence ← literalSequence? value source then
      return ← literalCarrierAt? sequence (← inferType sequence) target
  if source.isAppOfArity ``Fin 1 then
    let entry ← mkAppM ``Prod.mk #[value, const ``Unit.unit]
    unless ← isDefEq (← inferType entry) target do return none
    return some entry
  if source.isConstOf ``Rat &&
      (← isDefEq target
        (mkApp (const ``Syntax.Type.Domain.RatIn) (toExpr Syntax.Type.Domain.all))) then
    let predicate := mkLambda `q BinderInfo.default (const ``Rat)
      (mkApp3 (const ``Eq [1]) (const ``Bool)
        (mkApp2 (const ``Syntax.Type.Domain.HoldsRat) (toExpr Syntax.Type.Domain.all) (mkBVar 0))
        (toExpr true))
    let result ← mkAppOptM ``Subtype.mk
      #[some (const ``Rat), some predicate, some value, some Reflect.boolProof]
    unless ← isDefEq (← inferType result) target do return none
    return some result
  if source.isArrow && target.isArrow then
    unless ← isDefEq source.bindingDomain! target.bindingDomain! do return none
    return ← withLocalDeclD `i source.bindingDomain! fun index => do
      let some entry ← literalCarrierAt? (value.beta #[index])
        (source.bindingBody!.instantiate1 index) (target.bindingBody!.instantiate1 index) | return none
      return some (← mkLambdaFVars #[index] entry)
  if let (``Prod, #[sourceLeft, sourceRight]) := source.getAppFnArgs then
    let (``Prod, #[targetLeft, targetRight]) := target.getAppFnArgs | return none
    let some left ← literalCarrierAt? (← mkAppM ``Prod.fst #[value]) sourceLeft targetLeft | return none
    let some right ← literalCarrierAt? (← mkAppM ``Prod.snd #[value]) sourceRight targetRight | return none
    return some (← mkAppM ``Prod.mk #[left, right])
  return none

def literalType? (ty : Expr) : MetaM (Option Expr) := do
  if Leaf.hasDomain (← whnfR ty) .all then return some (const ``Rat)
  return (Leaf.leafOfTy? (← whnfR ty)).map (·.carrier)

partial def literalTypeOf? (ty : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars ty)).getAppFnArgs with
  | (``Syntax.Type.Ty.index, #[shape]) =>
      return some (mkApp2 (const ``Syntax.Core.LiteralForm.index) (toExpr Syntax.Core.LiteralPlace.entry) shape)
  | (``Syntax.Type.Ty.product, #[left, right]) =>
      let some left ← literalTypeOf? left | return none
      let some right ← literalTypeOf? right | return none
      return some (← mkAppM ``Syntax.Core.LiteralForm.product #[left, right])
  | (``Syntax.Type.Ty.tensor, #[shape, element]) =>
      let some element ← literalTypeOf? element | return none
      return some (← mkAppOptM ``Syntax.Core.LiteralForm.tensor #[some (toExpr Syntax.Core.LiteralPlace.entry), some shape, none, some element])
  | _ =>
      return (Leaf.leafOfTy? (← whnfR ty)).filter (fun leaf => !leaf.ty.isConstOf ``Syntax.Type.Ty.atom) |>.map (fun leaf => Leaf.literalFormAt leaf.form .entry)

partial def literalTypeOfLean? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR (← instantiateMVars type)
  if type.isConstOf ``Rat then
    return some (mkApp2 (const ``Syntax.Core.LiteralForm.real) (toExpr Syntax.Core.LiteralPlace.entry) (toExpr Syntax.Type.Domain.all))
  if let some leaf ← Leaf.leafOfCarrier? type then
    unless leaf.ty.isConstOf ``Syntax.Type.Ty.atom do
      return some (Leaf.literalFormAt leaf.form .entry)
  match type.getAppFnArgs with
  | (``Fin, #[extent]) =>
      let shape ← mkListLit (const ``Nat) [extent]
      return some (mkApp2 (const ``Syntax.Core.LiteralForm.index) (toExpr Syntax.Core.LiteralPlace.entry) shape)
  | (``Syntax.Type.Shape.Index, #[shape]) =>
      return some (mkApp2 (const ``Syntax.Core.LiteralForm.index) (toExpr Syntax.Core.LiteralPlace.entry) shape)
  | (``Prod, #[left, right]) =>
      let some left ← literalTypeOfLean? left | return none
      let some right ← literalTypeOfLean? right | return none
      return some (← mkAppM ``Syntax.Core.LiteralForm.product #[left, right])
  | (``Vector, #[element, extent]) =>
      let some element ← literalTypeOfLean? element | return none
      let shape ← mkListLit (const ``Nat) [extent]
      return some (← mkAppOptM ``Syntax.Core.LiteralForm.tensor
        #[some (toExpr Syntax.Core.LiteralPlace.entry), some shape, none, some element])
  | _ =>
      unless type.isArrow do return none
      let (``Fin, #[extent]) := (← whnfR type.bindingDomain!).getAppFnArgs | return none
      let some element ← literalTypeOfLean? type.bindingBody! | return none
      let shape ← mkListLit (const ``Nat) [extent]
      return some (← mkAppOptM ``Syntax.Core.LiteralForm.tensor #[some (toExpr Syntax.Core.LiteralPlace.entry), some shape, none, some element])

def literalHint? (expected : Expr) : MetaM (Option Expr) := do
  match (← whnfR (← instantiateMVars expected)).getAppFnArgs with
  | (``Syntax.Type.Ty.index, #[shape]) =>
      if let some extent ← rankOne? shape then return some (mkApp (const ``Fin) extent)
      return some (mkApp (const ``Syntax.Type.Shape.Index) shape)
  | (``Syntax.Type.Ty.tensor, _) =>
      let some kind ← literalTypeOf? expected | return none
      return some (← whnfR (mkApp3 (const ``Syntax.Core.LiteralForm.Carrier) (toExpr Syntax.Core.LiteralPlace.entry) expected kind))
  | _ => return none

def literalOf? (scope : Scope) (form value type ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let carrier :=
    mkApp3 (const ``Syntax.Core.LiteralForm.Carrier) (toExpr Syntax.Core.LiteralPlace.top) ty form
  let some value ← literalCarrierAt? value type carrier | return none
  return some (← mkAppOptM ``Syntax.Core.Val.literal #[some scope.ctx, some ty, some form, some value], ty)

def literalAt? (scope : Scope) (term type expected : Expr) : MetaM (Option (Expr × Expr)) := do
  let expected ← whnfR (← instantiateMVars expected)
  match expected.getAppFnArgs with
  | (``Syntax.Type.Ty.index, #[shape]) =>
      let form :=
        mkApp2 (const ``Syntax.Core.LiteralForm.index) (toExpr Syntax.Core.LiteralPlace.top) shape
      literalOf? scope form term type expected
  | (``Syntax.Type.Ty.tensor, #[shape, element]) =>
      let some entries ← literalTypeOf? element | return none
      literalOf? scope (← mkAppOptM ``Syntax.Core.LiteralForm.tensor #[some (toExpr Syntax.Core.LiteralPlace.top), some shape, none, some entries]) term type expected
  | _ => return none

partial def literalCarrier? (value : Expr) : MetaM (Option Expr) := do
  let some head := value.consumeMData.getAppFn.constName? | return none
  let arguments := value.consumeMData.getAppArgs
  if head == ``Syntax.Core.Val.literal || head == ``Syntax.Core.Val.rat || head == ``Syntax.Core.Val.bool || head == ``Syntax.Core.Val.nat || head == ``Syntax.Core.Val.atom then return arguments.back?
  unless head == ``Syntax.Core.Val.pair && arguments.size ≥ 2 do return none
  let some left ← literalCarrier? arguments[arguments.size - 2]! | return none
  let some right ← literalCarrier? arguments.back! | return none
  return some (← mkAppM ``Prod.mk #[left, right])

def literalOfLean? (scope : Scope) (term type : Expr) : MetaM (Option (Expr × Expr)) := do
  let (term, type) ← match ← literalSequence? term type with
    | some sequence => pure (sequence, ← inferType sequence)
    | none => pure (term, type)
  let some kind ← literalTypeOfLean? type | return none
  match kind.getAppFnArgs with
  | (``Syntax.Core.LiteralForm.index, #[_, shape]) => literalAt? scope term type (mkApp (const ``Syntax.Type.Ty.index) shape)
  | (``Syntax.Core.LiteralForm.tensor, #[_, shape, element, _]) =>
    literalAt? scope term type (mkApp2 (const ``Syntax.Type.Ty.tensor) shape element)
  | _ => return none

def widenValue (value : Expr) (domain : Syntax.Type.Domain) : MetaM Expr := do
  let some (_, .val actual) ← viewType (← inferType value) | throwError "a value is needed"
  let some source := Leaf.realDomain? (← whnfR actual) | throwError "a real is needed"
  unless source ≤ domain do throwError "the real domain cannot be widened"
  mkAppOptM ``Syntax.Core.Val.widen #[none, some (toExpr source), some (toExpr domain),
    some (← mkEqRefl (toExpr true)), some value]

def scalarRow (op : Name) (values : Array Expr) : MetaM Expr := do
  let mut domains : Array Syntax.Type.Domain := #[]
  for value in values do
    let some (_, .val ty) ← viewType (← inferType value) | throwError "a value is needed"
    let some domain := Leaf.realDomain? (← whnfR ty) | throwError "a real is needed"
    domains := domains.push domain
  let result ← match op, domains.toList with
    | ``Syntax.Core.Val.add, [d, e] => pure (Syntax.Type.Domain.addRow d e)
    | ``Syntax.Core.Val.mul, [d, e] => pure (Syntax.Type.Domain.mulRow d e)
    | ``Syntax.Core.Val.div, [d, e] => pure (Syntax.Type.Domain.divRow d e)
    | ``Syntax.Core.Val.sqrt, [d] => pure (Syntax.Type.Domain.sqrtRow d)
    | _, _ => throwError "unknown scalar operation"
  let some result := result | throwError "this scalar operation has no domain row"
  let args := #[none] ++ domains.map (some ∘ toExpr) ++
    #[some (toExpr result), some (← mkEqRefl (mkApp2 (const ``Option.some [0]) (const ``Syntax.Type.Domain) (toExpr result)))]
  mkAppOptM op (args ++ values.map some)

def canWiden (source target : Syntax.Type.Domain) (operand : Bool) : Bool :=
  source.leb target && !(operand && source == .positive && source != target)

def deferDomainConflict? (scope : Scope) (ref : Syntax) (actual expected : Expr) :
    TermElabM (Option (Expr × Expr)) := do
  let some inference := scope.inference | return none
  unless ref.isIdent && actual.isMVar && inference.parameters.contains actual.mvarId! do return none
  let some source := Leaf.realDomain? (← whnfR actual) | return none
  let some target := Leaf.realDomain? (← whnfR expected) | return none
  if source.leb target then return none
  let ty := mkApp2 (const ``Syntax.Core.Val) scope.ctx expected
  let slot ← mkFreshExprMVar (some ty) .syntheticOpaque
  inference.conflicts.modify (·.push ⟨slot.mvarId!, actual.mvarId!, source, target, scope.operand, ref⟩)
  return some (slot, expected)

def widened? (value actual expected : Expr) (operand : Bool := false) :
    MetaM (Option (Expr × Expr)) := do
  let some target := Leaf.realDomain? (← whnfR expected) | return none
  let some source := Leaf.realDomain? (← whnfR actual) | return none
  unless source != target && canWiden source target operand do return none
  return some (← widenValue value target, expected)

def negation (ref : Syntax) (value ty : Expr) : TermElabM (Expr × Expr) := do
  unless ← isDefEq ty (Leaf.realType .all) do
    throwErrorAt ref "λCh negates at `{← ppTy (Leaf.realType .all)}` only, not at `{← ppTy ty}`"
  return (← mkAppM ``Syntax.Core.Val.neg #[value], ty)

def numericEvidence (stx : Syntax) (name : Name) (element : Expr) : TermElabM Expr := do
  let some domain := Leaf.realDomain? (← whnfR element)
    | throwErrorAt stx "`{name}` operates on reals or nonnegative reals, not `{← ppTy element}`"
  unless domain.numericRow do
    throwErrorAt stx "`{name}` operates on reals or nonnegative reals, not `{← ppTy element}`"
  mkAppM ``Syntax.Core.Numeric.real #[toExpr domain, ← mkEqRefl (toExpr true)]

def reductionEvidence (stx : Syntax) (name : Name) (tensorTy : Expr) : TermElabM (Expr × Expr) := do
  let (``Syntax.Type.Ty.tensor, #[_, element]) := (← whnfR tensorTy).getAppFnArgs
    | throwErrorAt stx "`{name}` needs a tensor, not `{← ppTy tensorTy}`"
  let some domain := Leaf.realDomain? (← whnfR element)
    | throwErrorAt stx "`{name}` reduces reals or nonnegative reals, not `{← ppTy element}`"
  unless domain.numericRow do
    throwErrorAt stx "`{name}` reduces reals or nonnegative reals, not `{← ppTy element}`"
  return (← mkAppM ``Syntax.Core.Numeric.real #[toExpr domain, ← mkEqRefl (toExpr true)], element)

def elabHostReduction (stx : Syntax) (op : Expr) (tensor : Expr × Expr) :
    TermElabM (Expr × Expr) := do
  let (numeric, element) ← reductionEvidence stx `reduce tensor.2
  return (← mkAppM ``Syntax.Core.Val.reduce #[op, numeric, tensor.1], element)

def elabReduction (stx : Syntax) (name : Name) (tensor : Expr × Expr) :
    TermElabM (Expr × Expr) := do
  let some op := reductionOf? name
    | throwErrorAt stx "`{name}` is not a reduction"
  let (numeric, element) ← reductionEvidence stx name tensor.2
  return (← mkAppM ``Syntax.Core.Val.reduce #[const op, numeric, tensor.1], element)

theorem dotGeneral_bool_and_eq_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]
  rfl

theorem dotGeneral_nat_beq_self (n : Nat) : (n == n) = true := by
  simp

theorem dotGeneral_outputShape?_of_valid (spec : Syntax.Core.DotGeneralSpec)
    (lhsShape rhsShape : Syntax.Type.Shape)
    (h : spec.validShapes lhsShape rhsShape = true) :
    spec.outputShape? lhsShape rhsShape = some (spec.outputShape lhsShape rhsShape) := by
  simp [Syntax.Core.DotGeneralSpec.outputShape?, h]

partial def shapeExtents? (shape : Expr) (fuel : Nat := depthLimit) :
    MetaM (Option (Array Expr)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      match (← whnfR (← instantiateMVars shape)).getAppFnArgs with
      | (``List.nil, _) => return some #[]
      | (``List.cons, #[_, extent, rest]) =>
          return (← shapeExtents? rest fuel).map (#[extent] ++ ·)
      | _ => return none

partial def natList? (list : Expr) (fuel : Nat := depthLimit) :
    MetaM (Option (List Nat)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
      match (← whnf (← instantiateMVars list)).getAppFnArgs with
      | (``List.nil, _) => return some []
      | (``List.cons, #[_, head, rest]) =>
          let some value ← (evalNat (← instantiateMVars head)).run | return none
          return (← natList? rest fuel).map (value :: ·)
      | _ => return none

def evalDotGeneralSpec? (spec : Expr) : MetaM (Option Syntax.Core.DotGeneralSpec) := do
  let reduced ← whnf (← instantiateMVars spec)
  let (``Syntax.Core.DotGeneralSpec.mk, #[lb, rb, lc, rc]) := reduced.getAppFnArgs | return none
  let some lhsBatch ← natList? lb | return none
  let some rhsBatch ← natList? rb | return none
  let some lhsContract ← natList? lc | return none
  let some rhsContract ← natList? rc | return none
  return some { lhsBatch, rhsBatch, lhsContract, rhsContract }

def elabDotGeneral (elabs : Elaborators) (scope : Scope) (stx specStx lhsStx rhsStx : Syntax)
    (expected? : Option Expr) : TermElabM (Expr × Expr) := do
  rejectSurfaceNames scope specStx
  let specExpr ← withScopedQuotes scope specStx fun specSyntax =>
    Term.withSynthesize (elabTermEnsuringType specSyntax (some (const ``Syntax.Core.DotGeneralSpec)))
  let specExpr ← instantiateMVars specExpr
  let (lhsTerm, lhsTy) ← elabs.val scope lhsStx none
  let (``Syntax.Type.Ty.tensor, #[lhsShape, element]) :=
      (← whnfR (← instantiateMVars lhsTy)).getAppFnArgs
    | throwErrorAt lhsStx "`dotGeneral` needs a tensor as its left operand, not `{← ppTy lhsTy}`"
  let numeric ← numericEvidence lhsStx `dotGeneral element
  let (rhsTerm, rhsTy) ← elabs.val scope rhsStx none
  let (``Syntax.Type.Ty.tensor, #[rhsShape, rhsElement]) :=
      (← whnfR (← instantiateMVars rhsTy)).getAppFnArgs
    | throwErrorAt rhsStx "`dotGeneral` needs a tensor as its right operand, not `{← ppTy rhsTy}`"
  expectTy rhsStx m!"the right operand's element type" rhsElement element
  let lhsShape ← instantiateMVars lhsShape
  let rhsShape ← instantiateMVars rhsShape
  let (outShape, validProof) ← match ← evalDotGeneralSpec? specExpr, ← shapeExtents? lhsShape,
      ← shapeExtents? rhsShape with
    | some specVal, some lhsExtents, some rhsExtents =>
        unless Syntax.Core.DotGeneralSpec.axesDistinctIn lhsExtents.size
            (specVal.lhsBatch ++ specVal.lhsContract) do
          throwErrorAt specStx "`dotGeneral` left batch/contract axes are out of bounds or \
            duplicated for shape `{lhsShape}`"
        unless Syntax.Core.DotGeneralSpec.axesDistinctIn rhsExtents.size
            (specVal.rhsBatch ++ specVal.rhsContract) do
          throwErrorAt specStx "`dotGeneral` right batch/contract axes are out of bounds or \
            duplicated for shape `{rhsShape}`"
        let buildMatching (kind : String) (axesL axesR : List Nat) : TermElabM Expr := do
          unless axesL.length == axesR.length do
            throwErrorAt specStx "`dotGeneral` {kind} axes have different lengths \
              ({axesL.length} and {axesR.length})"
          let mut proof ← mkEqRefl (toExpr true)
          for (al, ar) in (axesL.zip axesR).reverse do
            let some el := lhsExtents[al]?
              | throwErrorAt specStx "`dotGeneral` left {kind} axis {al} is out of bounds for \
                  rank {lhsExtents.size}"
            let some er := rhsExtents[ar]?
              | throwErrorAt specStx "`dotGeneral` right {kind} axis {ar} is out of bounds for \
                  rank {rhsExtents.size}"
            unless ← isDefEq el er do
              throwErrorAt stx "`dotGeneral` {kind} axis extent mismatch: left axis {al} has \
                `{el}` and right axis {ar} has `{er}`"
            let eqTrue := mkApp (const ``dotGeneral_nat_beq_self) el
            proof ← mkAppM ``dotGeneral_bool_and_eq_true #[eqTrue, proof]
          return proof
        let pBatch ← buildMatching "batch" specVal.lhsBatch specVal.rhsBatch
        let pContract ← buildMatching "contracting" specVal.lhsContract specVal.rhsContract
        let pValid ← mkAppM ``dotGeneral_bool_and_eq_true #[pBatch, pContract]
        let batchExtents := specVal.lhsBatch.map fun axis => lhsExtents[axis]!
        let lhsFree := Syntax.Core.DotGeneralSpec.freeAxes lhsExtents.size
          (specVal.lhsBatch ++ specVal.lhsContract)
        let rhsFree := Syntax.Core.DotGeneralSpec.freeAxes rhsExtents.size
          (specVal.rhsBatch ++ specVal.rhsContract)
        let outExtents :=
          batchExtents ++ lhsFree.map (lhsExtents[·]!) ++ rhsFree.map (rhsExtents[·]!)
        let outShape ← mkListLit (const ``Nat) outExtents
        let valid ← mkAppM ``dotGeneral_outputShape?_of_valid
          #[specExpr, lhsShape, rhsShape, pValid]
        pure (outShape, valid)
    | _, _, _ =>
        let outShape ← match expected? with
          | some expected =>
              match (← whnfR (← instantiateMVars expected)).getAppFnArgs with
              | (``Syntax.Type.Ty.tensor, #[shape, _]) => pure shape
              | _ => mkFreshExprMVar (some (const ``Syntax.Type.Shape))
          | none => mkFreshExprMVar (some (const ``Syntax.Type.Shape))
        let lhsApp := mkApp3 (const ``Syntax.Core.DotGeneralSpec.outputShape?)
          specExpr lhsShape rhsShape
        let rhsApp := mkApp2 (const ``Option.some [0]) (const ``Syntax.Type.Shape) outShape
        unless ← isDefEq lhsApp rhsApp do
          throwErrorAt stx "`dotGeneral` specification `{specStx}` does not match operand shapes \
            `{lhsShape}` and `{rhsShape}`"
        let outShape ← instantiateMVars outShape
        pure (outShape, ← mkEqRefl (mkApp2 (const ``Option.some [0])
          (const ``Syntax.Type.Shape) outShape))
  let term ← mkAppOptM ``Syntax.Core.Val.dotGeneral
    #[some scope.ctx, some lhsShape, some rhsShape, some outShape, some element,
      some specExpr, some numeric, some validProof, some lhsTerm, some rhsTerm]
  return (term, mkApp2 (const ``Syntax.Type.Ty.tensor) outShape element)

def elabScatterAdd (elabs : Elaborators) (scope : Scope)
    (baseStx indicesStx updatesStx : Syntax) (expected? : Option Expr) :
    TermElabM (Expr × Expr) := do
  let (baseTerm, baseTy) ← elabs.val scope baseStx expected?
  let (``Syntax.Type.Ty.tensor, #[targetShape, element]) :=
      (← whnfR (← instantiateMVars baseTy)).getAppFnArgs
    | throwErrorAt baseStx "`scatterAdd` needs a target tensor as its first argument, not \
        `{← ppTy baseTy}`"
  let numeric ← numericEvidence baseStx `scatterAdd element
  let (indicesTerm, indicesTy) ← elabs.val scope indicesStx none
  let (``Syntax.Type.Ty.tensor, #[updateShape, indexElem]) :=
      (← whnfR (← instantiateMVars indicesTy)).getAppFnArgs
    | throwErrorAt indicesStx "`scatterAdd` needs an index tensor as its second argument, not \
        `{← ppTy indicesTy}`"
  expectTy indicesStx m!"the index tensor's element type" indexElem
    (mkApp (const ``Syntax.Type.Ty.index) targetShape)
  let updatesTy := mkApp2 (const ``Syntax.Type.Ty.tensor) updateShape element
  let (updatesTerm, _) ← elabs.val scope updatesStx (some updatesTy)
  let term ← mkAppOptM ``Syntax.Core.Val.scatterAdd
    #[some scope.ctx, some targetShape, some updateShape, some element,
      some numeric, some baseTerm, some indicesTerm, some updatesTerm]
  return (term, mkApp2 (const ``Syntax.Type.Ty.tensor) targetShape element)

def elabFlatCoordinates (scope : Scope) (stx : Syntax) (tensorTy shape : Expr)
    (coordinates : Array Term) : TermElabM (Expr × Expr) := do
  let some extents ← shapeExtents? shape
    | throwErrorAt stx "multi-axis indexing needs a statically known tensor rank, not `{shape}`"
  unless coordinates.size == extents.size do
    throwErrorAt stx "this flat tensor has rank {extents.size}, and {coordinates.size} \
      {if coordinates.size == 1 then "coordinate is" else "coordinates are"} written here"
  let mut fins : Array Expr := #[]
  for (coord, extent) in coordinates.zip extents do
    if mentionsSurfaceName scope coord then
      throwErrorAt coord "flat tensor `{← ppTy tensorTy}` takes a single `Fin` index of shape \
        `{shape}`, or static host coordinates in `t[r, c]`. For dynamic multi-axis indexing by \
        λCh variables, use a nested tensor `A^[m, n]`."
    let finTy := mkApp (const ``Fin) extent
    let fin ← match Numeral.numberSpelling? coord with
      | some (.error (part, reason)) =>
          throwErrorAt part "`{Numeral.spelled part}` {reason}"
      | some (.ok value) =>
          unless value.den == 1 && 0 ≤ value do
            Numeral.throwNumeral coord value m!"{finTy}" "the natural numbers"
          let index := value.num.toNat
          match ← (evalNat (← instantiateMVars extent)).run with
          | some size =>
              unless index < size do
                Numeral.throwNumeral coord value m!"{finTy}" s!"the naturals below {size}"
              pure (Numeral.coordinateTerm extent index size)
          | none =>
              withScopedQuotes scope coord fun c =>
                Term.withSynthesize (elabTermEnsuringType c (some finTy))
      | none =>
          rejectSurfaceNames scope coord
          let term ← withScopedQuotes scope coord fun c =>
            Term.withSynthesize (elabTermEnsuringType c (some finTy))
          let term ← instantiateMVars term
          Numeral.refuseWrappedCoordinate coord (← whnfR (← inferType term))
          pure term
    fins := fins.push fin
  let packed ← fins.foldrM (init := const ``Unit.unit) fun fin rest =>
    mkAppM ``Prod.mk #[fin, rest]
  let indexTy := mkApp (const ``Syntax.Type.Ty.index) shape
  let form := mkApp2 (const ``Syntax.Core.LiteralForm.index)
    (toExpr Syntax.Core.LiteralPlace.top) shape
  let literal ← mkAppOptM ``Syntax.Core.Val.literal
    #[some scope.ctx, some indexTy, some form, some packed]
  return (literal, indexTy)

def recordIntro (values : Array Expr) : MetaM Expr := do
  let some last := values.back? | throwError "a record has at least one field"
  values.pop.foldrM (init := last) fun left right => mkAppM ``Syntax.Core.Val.pair #[left, right]

def recordSuffix (record : Expr) (distance : Nat) : MetaM Expr := do
  let mut rest := record
  for _ in [:distance] do
    rest ← mkAppM ``Syntax.Core.Val.snd #[rest]
  return rest

def recordElim (record : Expr) (index count : Nat) : MetaM Expr := do
  let rest ← recordSuffix record index
  if index + 1 < count then mkAppM ``Syntax.Core.Val.fst #[rest] else return rest

def recordType (fields : Array (String × Expr)) : MetaM Expr := do
  let some (_, last) := fields.back? | throwError "a record has at least one field"
  let product := fields.pop.foldr (init := last) fun (_, left) right =>
    mkApp2 (const ``Syntax.Type.Ty.product) left right
  let names ← mkListLit (mkConst ``String) (fields.toList.map fun (name, _) => mkStrLit name)
  return mkApp2 (const ``Syntax.Type.Glyph.named) names product

def recordFieldsOf (ref : Syntax) (what : MessageData) (ty : Expr) :
    MetaM (Array (String × Expr)) := do
  if let some fields ← recordFields? ty then return fields
  if (← whnfR ty).isAppOf ``Syntax.Type.Ty.product then
    throwErrorAt ref "{what} has type `{← ppTy ty}`, whose fields have no names here. \
      Field names live in a record type such as `\{x : ℝ, y : ℝ}`: ascribe one, as in \
      `(v : \{x : ℝ, y : ℝ})`, or declare the binder with it."
  throwErrorAt ref "{what} has type `{← ppTy ty}`, which is not a record type"

def recordField (ref : Syntax) (what : MessageData) (value ty : Expr) (name : String) :
    MetaM (Expr × Expr) := do
  let fields ← recordFieldsOf ref what ty
  let some index := fields.findIdx? (·.1 == name)
    | throwErrorAt ref "{what} has type `{← ppTy ty}`, which has no field `{name}`. \
        Its fields are {ppFields fields}."
  return (← recordElim value index fields.size, fields[index]!.2)

def recordEntries (stx : Syntax) : TermElabM (Array (List String × Syntax × Syntax)) := do
  match parseRecordEntries stx with
  | .ok entries => return entries
  | .error (ref, message) => throwErrorAt ref "{message}"

def elabRecordLiteral (elabs : Elaborators) (scope : Scope) (stx : Syntax)
    (entries : Array (List String × Syntax × Syntax)) (expected? : Option Expr) :
    TermElabM (Expr × Expr) := do
  let mut written : Std.HashMap String Syntax := {}
  for (path, value, ref) in entries do
    let [name] := path
      | throwErrorAt ref "a record literal names its fields, not paths; update a nested \
          field with `\{r with {".".intercalate path} := …}`"
    if written.contains name then
      throwErrorAt ref "this record names the field `{name}` twice"
    written := written.insert name value
  let declared? ← match expected? with
    | some expected => recordFields? expected
    | none => pure none
  match declared?, expected? with
  | some declared, some expected =>
      let names := Std.HashSet.ofArray (declared.map (·.1))
      for (path, _, ref) in entries do
        unless names.contains path.head! do
          throwErrorAt ref "`{← ppTy expected}` has no field `{path.head!}`. \
          Its fields are {ppFields declared}."
      let mut values := #[]
      for (name, ty) in declared do
        let some value := written[name]?
          | throwErrorAt stx "this record has no field `{name}`, which `{← ppTy expected}` \
            needs. Its fields are {ppFields declared}."
        values := values.push (← elabs.val scope value (some ty)).1
      return (← recordIntro values, expected)
  | _, _ =>
      let mut values := #[]
      let mut fields := #[]
      for (path, value, _) in entries do
        let (value, ty) ← elabs.val scope value none
        values := values.push value
        fields := fields.push (path.head!, ty)
      return (← recordIntro values, ← recordType fields)

partial def recordUpdate (elabs : Elaborators) (scope : Scope) (ref : Syntax) (what : MessageData)
    (value ty : Expr) (updates : Array (List String × Syntax × Syntax)) : TermElabM Expr := do
  let fields ← recordFieldsOf ref what ty
  let names := Std.HashSet.ofArray (fields.map (·.1))
  let mut grouped : Std.HashMap String (Array (List String × Syntax × Syntax)) := {}
  for entry@(path, _, blame) in updates do
    let name := path.head!
    unless names.contains name do
      throwErrorAt blame "{what} has type `{← ppTy ty}`, which has no field `{name}`. \
        Its fields are {ppFields fields}."
    grouped := grouped.alter name fun current => some ((current.getD #[]).push entry)
  let mut values := #[]
  let mut suffix := value
  let mut suffixIndex := 0
  for index in [:fields.size] do
    let (name, fieldTy) := fields[index]!
    let mine := grouped[name]?.getD #[]
    if let #[([_], replacement, _)] := mine then
      values := values.push (← elabs.val scope replacement (some fieldTy)).1
      continue
    if mine.any (·.1.length == 1) then
      throwErrorAt mine[1]!.2.2 "this update writes the field `{name}` twice"
    suffix ← recordSuffix suffix (index - suffixIndex)
    suffixIndex := index
    let field ← if index + 1 < fields.size then mkAppM ``Syntax.Core.Val.fst #[suffix] else pure suffix
    if mine.isEmpty then
      values := values.push field
    else
      let nested := mine.map fun (path, replacement, blame) => (path.tail!, replacement, blame)
      values := values.push
        (← recordUpdate elabs scope ref m!"field `{name}`" field fieldTy nested)
  recordIntro values

def elabRecord? (elabs : Elaborators) (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Option (Expr × Expr)) := do
  let stx :=
    if stx.getKind == choiceKind then
      (stx.getArgs.find? (·.getKind == ``Parser.Term.structInst)).getD stx
    else stx
  unless stx.getKind == ``Parser.Term.structInst do return none
  let entries ← recordEntries stx
  let sources := stx.getArg 1
  if sources.getNumArgs == 0 then
    return some (← elabRecordLiteral elabs scope stx entries expected?)
  let [source] := (sources.getArg 0).getSepArgs.toList
    | throwErrorAt sources "a λCh record update has one record before `with`"
  let (value, ty) ← elabs.val scope source expected?
  let ty ← if (← recordFields? ty).isNone then
      match expected? with
      | some expected => if (← recordFields? expected).isSome then pure expected else pure ty
      | none => pure ty
    else pure ty
  return some (← recordUpdate elabs scope source m!"this record" value ty entries, ty)

def inferOperand? (elabs : Elaborators) (scope : Scope) (stx : Syntax)
    (known? : Option (Expr × Expr)) : TermElabM (Option (Expr × Expr)) :=
  match known? with
  | some value => pure (some value)
  | none => observing? (elabs.val scope stx none)

def operandAt (elabs : Elaborators) (scope : Scope) (stx : Syntax) (ty : Expr)
    (known? : Option (Expr × Expr)) : TermElabM Expr := do
  if let some (term, actual) := known? then
    if ← isDefEq actual ty then return term
  return (← elabs.val scope stx (some ty)).1

def elabOperands (elabs : Elaborators) (scope : Scope) (left right : Syntax)
    (expected? : Option Expr := none) (left? : Option (Expr × Expr) := none)
    (right? : Option (Expr × Expr) := none) : TermElabM (Expr × Expr × Expr) := do
  let numeral (stx : Syntax) := (Numeral.numberSpelling? stx).isSome
  let infer? (stx : Syntax) (known? : Option (Expr × Expr)) :=
    if numeral stx then pure known? else inferOperand? elabs scope stx known?
  let carrier? (stx : Syntax) (known? : Option (Expr × Expr)) : MetaM (Option Expr) := do
    if numeral stx then return none
    let some (_, ty) := known? | return none
    match (← whnfR ty).getAppFnArgs with
    | (``Syntax.Type.Ty.nat, _) | (``Syntax.Type.Ty.real, _) => return some ty
    | _ => return none
  let hint? ← match expected? with
    | some ty =>
        let carrier ← whnfR ty
        match carrier.getAppFnArgs with
        | (``Syntax.Type.Ty.nat, _) => pure (some ty)
        | (``Syntax.Type.Ty.real, _) =>
            pure (if Leaf.hasDomain carrier .unitInterval then none else some ty)
        | _ => pure none
    | none => pure none
  let (ty, left?, right?) ← show TermElabM _ from do
    if let some ty := hint? then return (ty, left?, right?)
    let left? ← infer? left left?
    if let some leftTy ← carrier? left left? then
      let leftCarrier ← whnfR leftTy
      unless Leaf.hasDomain leftCarrier .unitInterval || Leaf.hasDomain leftCarrier .nonneg do
        return (leftTy, left?, right?)
      let right? ← infer? right right?
      if let some rightTy ← carrier? right right? then
        let rightCarrier ← whnfR rightTy
        if Leaf.hasDomain rightCarrier .all ||
            ((Leaf.hasDomain rightCarrier .unitInterval || Leaf.hasDomain rightCarrier .nonneg) &&
              !(← isDefEq leftCarrier rightCarrier)) then
          return (Leaf.realType .all, left?, right?)
      return (leftTy, left?, right?)
    let right? ← infer? right right?
    if let some rightTy ← carrier? right right? then return (rightTy, left?, right?)
    if let some (_, leftTy) := left? then return (leftTy, left?, right?)
    if numeral left && numeral right then return (Leaf.realType .all, left?, right?)
    let (term, ty) ← elabs.val scope left none
    return (ty, some (term, ty), right?)
  let operand (stx : Syntax) (known? : Option (Expr × Expr)) : TermElabM Expr := do
    try operandAt elabs { scope with operand := true } stx ty known?
    catch error =>
      let some carried ← carrier? stx (← infer? stx known?) | throw error
      unless Leaf.hasDomain (← whnfR carried) .positive do throw error
      let inclusion := if Leaf.hasDomain (← whnfR ty) .nonneg then "toNNReal" else "toReal"
      throwErrorAt stx "this operand is `ℝ>0` and the other is `{← ppTy ty}`. Arithmetic does \
        not mix carriers, so read it at `{← ppTy ty}` with `{inclusion}`"
  let a ← operand left left?
  let b ← operand right right?
  return (a, b, ty)

def elabPointwiseOver (elabs : Elaborators) (scope : Scope) (stx : Syntax)
    (operands : Array (Syntax × Option (Expr × Expr))) (shape : Expr) (element? : Option Expr)
    (combine : Array Term → TermElabM Term) : TermElabM (Expr × Expr) := do
  let index := mkIdentFrom stx (.num `_ch_pointwise operands.size)
  let mut inner := scope
  let mut bound : Array (Expr × Expr) := #[]
  let mut entries : Array Term := #[]
  for (written, operand?) in operands do
    let some (term, ty) := operand?
      | entries := entries.push ⟨written⟩
        continue
    if written.isIdent then
      let name : Term := ⟨written⟩
      entries := entries.push (← if (← tensorParts? ty).isSome then `($name[$index]) else pure name)
      continue
    let name := mkIdentFrom written (.num `_ch_pointwise bound.size)
    let mut term := term
    for (_, outer) in bound do
      term ← mkAppM ``Syntax.Core.Phrase.weaken #[outer, term]
    inner ← inner.push name.getId ty written
    bound := bound.push (term, ty)
    entries := entries.push (← if (← tensorParts? ty).isSome then `($name[$index]) else `($name))
  let indexTy := mkApp (const ``Syntax.Type.Ty.index) shape
  let (body, element) ← elabs.val (← inner.push index.getId indexTy stx) (← combine entries) element?
  let mut result ← mkAppM ``Syntax.Core.Val.tabulate #[body]
  for (term, _) in bound.reverse do
    result ← mkAppM ``Syntax.Core.Val.app #[← mkAppM ``Syntax.Core.Val.lam #[result], term]
  return (result, mkApp2 (const ``Syntax.Type.Ty.tensor) shape element)

def elabPointwise? (elabs : Elaborators) (scope : Scope) (stx left right : Syntax)
    (expected? : Option Expr) (left? : Option (Expr × Expr))
    (combine : Term → Term → TermElabM Term) :
    TermElabM (Option (Expr × Expr) × Option (Expr × Expr) × Option (Expr × Expr)) := do
  let wanted? ← match expected? with
    | some expected => tensorParts? expected
    | none => pure none
  if let some expected := expected? then
    if wanted?.isNone && !(← whnfR (← instantiateMVars expected)).getAppFn.isMVar then
      return (none, left?, none)
  let numeral (stx : Syntax) := (Numeral.numberSpelling? stx).isSome
  let probe (stx : Syntax) (known? : Option (Expr × Expr)) : TermElabM (Option (Expr × Expr)) := do
    if numeral stx then return none
    if known?.isSome then return known?
    if let some result ← observing? (elabs.val scope stx none) then return some result
    let some expected := expected? | return none
    if wanted?.isNone then return none
    return some (← elabs.val scope stx (some expected))
  let left? ← probe left left?
  let right? ← probe right none
  let mut shapes : Array (Syntax × Expr) := #[]
  for (written, operand?) in #[(left, left?), (right, right?)] do
    let some (_, ty) := operand? | continue
    let some (shape, _) ← tensorParts? ty | continue
    shapes := shapes.push (written, shape)
  let some ((first : Syntax), (shape : Expr)) := shapes[0]? | return (none, left?, right?)
  for ((written : Syntax), (other : Expr)) in shapes.extract 1 shapes.size do
    unless ← isDefEq shape other do
      throwErrorAt stx "arithmetic at tensors is read index by index, so its tensors share a \
        shape, and `{first}` has shape `{shape}` where `{written}` has shape `{other}`"
  if let some (wanted, _) := wanted? then
    unless ← isDefEq shape wanted do
      throwErrorAt stx "`{first}` has shape `{shape}`, and a tensor of shape `{wanted}` is \
        needed here"
  let result ← elabPointwiseOver elabs scope stx #[(left, left?), (right, right?)] shape
    (wanted?.map (·.2)) fun entries => combine entries[0]! entries[1]!
  return (some result, left?, right?)

def elabIndexArith? (elabs : Elaborators) (scope : Scope) (left right : Syntax)
    (op : Syntax.Core.IndexArith) (expected? : Option Expr) :
    TermElabM (Option (Expr × Expr) × Option (Expr × Expr)) := do
  if let some expected := expected? then
    match (← whnfR expected).getAppFnArgs with
    | (``Syntax.Type.Ty.real, _) => return (none, none)
    | _ => pure ()
  if (Numeral.numberSpelling? left).isSome then return (none, none)
  let some (leftTerm, leftTy) ← observing? (elabs.val scope left none) | return (none, none)
  let (``Syntax.Type.Ty.index, #[shape]) := (← whnfR leftTy).getAppFnArgs
    | return (none, some (leftTerm, leftTy))
  let (``List.cons, #[_, n, rest]) := (← whnfR shape).getAppFnArgs
    | throwErrorAt left "checked index arithmetic needs a rank-one index"
  unless (← whnfR rest).isAppOf ``List.nil do
    throwErrorAt left "checked index arithmetic needs a rank-one index"
  let offset? := match Numeral.numberSpelling? right with
    | some (.ok value) => if value.den == 1 && 0 ≤ value then some value.num.toNat else none
    | _ => none
  let (rightTerm, rightTy) ← if let some offset := offset? then do
      let shape ← Term.elabTerm (← `([$(quote (offset + 1))])) (some (const ``Syntax.Type.Shape))
      elabs.val scope right (some (mkApp (const ``Syntax.Type.Ty.index) shape))
    else elabs.val scope right none
  let (``Syntax.Type.Ty.index, #[rightShape]) := (← whnfR rightTy).getAppFnArgs
    | throwErrorAt right "checked index arithmetic needs an index offset"
  let (``List.cons, #[_, _, rightRest]) := (← whnfR rightShape).getAppFnArgs
    | throwErrorAt right "checked index arithmetic needs a rank-one offset"
  unless (← whnfR rightRest).isAppOf ``List.nil do
    throwErrorAt right "checked index arithmetic needs a rank-one offset"
  return (some (← mkAppM ``Syntax.Core.Val.indexArith #[toExpr op, leftTerm, rightTerm],
    mkApp (const ``Syntax.Core.Checked) n), none)

def elabRefinedDivision? (elabs : Elaborators) (scope : Scope) (left right : Syntax)
    (expected? : Option Expr) (left? right? : Option (Expr × Expr)) :
    TermElabM (Option (Expr × Expr × Expr)) := do
  let spelling? := Numeral.numberSpelling? right
  if spelling?.isNone then
    let some (divisor, ty) := right? | return none
    let ty ← whnfR ty
    if Leaf.hasDomain ty .nonzero then
      let real := Leaf.realType .all
      return some (← operandAt elabs scope left real left?, divisor, real)
    unless Leaf.hasDomain ty .positive do return none
  let expected? ← expected?.filterM fun ty => do
    return scope.inference.isNone || !(← whnfR ty).isMVar
  let domain ← match expected? with
    | some ty => do
        let some domain := Leaf.realDomain? (← whnfR ty) | return none
        pure domain
    | none => do
        if spelling?.isNone && (Numeral.numberSpelling? left).isSome then return none
        let some (_, ty) ← inferOperand? elabs scope left left? | return none
        let ty ← whnfR ty
        match Leaf.realDomain? ty, spelling? with
        | some .unitInterval, some _ | some .nonneg, some _ => pure .all
        | some domain, _ => pure domain
        | none, some _ => if scope.inference.isSome && ty.isMVar then pure .all else return none
        | _, _ => return none
  unless domain == .all || domain == .nonneg do return none
  let ty := Leaf.realType domain
  let refined := Leaf.realType (if spelling?.isSome && domain == .all then .nonzero else .positive)
  let divisor ← operandAt elabs scope right refined right?
  return some (← operandAt elabs scope left ty left?, divisor, ty)

def elabPositivePlusWeight? (elabs : Elaborators) (scope : Scope) (left right : Syntax)
    (expected? : Option Expr) (left? right? : Option (Expr × Expr) := none) :
    TermElabM (Option (Expr × Expr)) := do
  let positive ← match expected? with
    | some ty => do
        unless Leaf.hasDomain (← whnfR ty) .positive do return none
        pure true
    | none => pure false
  let read (stx : Syntax) (known? : Option (Expr × Expr)) : TermElabM (Option (Expr × Expr)) :=
    if positive && (Numeral.numberSpelling? stx).isSome then
      observing? (elabs.val scope stx (some (Leaf.realType .positive)))
    else inferOperand? elabs scope stx known?
  let some (leftTerm, leftTy) ← read left left? | return none
  let leftCarrier ← whnfR leftTy
  unless Leaf.hasDomain leftCarrier .positive || Leaf.hasDomain leftCarrier .nonneg do
    return none
  let some (rightTerm, rightTy) ← read right right? | return none
  let rightCarrier ← whnfR rightTy
  if Leaf.hasDomain leftCarrier .positive && Leaf.hasDomain rightCarrier .nonneg then
    return some (leftTerm, rightTerm)
  if Leaf.hasDomain leftCarrier .nonneg && Leaf.hasDomain rightCarrier .positive then
    return some (rightTerm, leftTerm)
  return none

def elabBracketedTensor (elabs : Elaborators) (scope : Scope) (stx : Syntax)
    (entries : Array Syntax) (expected : Expr) : TermElabM (Expr × Expr) := do
  let (``Syntax.Type.Ty.tensor, #[shape, element]) := expected.getAppFnArgs | unreachable!
  let (``List.cons, #[_, extent, rest]) := (← whnfR (← instantiateMVars shape)).getAppFnArgs
    | throwErrorAt stx "tensor shape `{shape}` is unresolved or has no axis for these entries. \
        Add a tensor type annotation, such as `(… : ℝ≥0^[2])`."
  if extent.hasExprMVar then
    unless ← isDefEq extent (mkNatLit entries.size) do
      throwErrorAt stx "tensor extent `{extent}` is unresolved. Add a tensor type annotation."
  if let some size ← (evalNat (← instantiateMVars extent)).run then
    unless size == entries.size do
      throwErrorAt stx "this tensor has {entries.size} entries, and `{← ppTy expected}` holds {size}"
  let entryTy := if (← whnfR rest).isAppOf ``List.nil then element
    else mkApp2 (const ``Syntax.Type.Ty.tensor) rest element
  let mut values : Array Expr := #[]
  let mut carriers : Array Expr := #[]
  for entry in entries do
    let (value, _) ← elabs.val scope entry (some entryTy)
    values := values.push value
    if let some data ← literalCarrier? (← instantiateMVars value) then
      carriers := carriers.push data
  if carriers.size == values.size then
    if let some kind ← literalTypeOf? expected then
      let carrier ← whnfR (mkApp3 (const ``Syntax.Core.LiteralForm.Carrier) (toExpr Syntax.Core.LiteralPlace.entry) expected kind)
      if carrier.isArrow then
        let entryCarrier := carrier.bindingBody!
        let term := mkApp2 (const ``Syntax.Type.Shape.row) entryCarrier (Reflect.listExpr entryCarrier carriers.toList)
        let rowType := .forallE .anonymous (mkApp (const ``Fin) (mkNatLit carriers.size)) entryCarrier .default
        let some literal ← literalAt? scope (mkExpectedTypeHintCore term rowType 1) rowType expected
          | throwErrorAt stx "this tensor's entries don't match `{← ppTy expected}`"
        return literal
  let indexTy := mkApp (const ``Syntax.Type.Ty.index) shape
  let inner ← scope.push (← mkFreshUserName `tensorIndex) indexTy stx
  let (index, _) ← mkVar inner 0
  let mut coordinates ← mkAppM ``Syntax.Type.Shape.enumerate #[shape]
  let mut branches : Array (Expr × Expr) := #[]
  repeat
    match (← withTransparency .all (whnf coordinates)).getAppFnArgs with
    | (``List.nil, _) => break
    | (``List.cons, #[_, coordinate, tail]) =>
      let lane ← mkAppM ``Prod.fst #[coordinate]
      let some lane ← (evalNat (← withTransparency .all (whnf (← mkAppM ``Fin.val #[lane])))).run
        | throwErrorAt stx "tensor shape `{shape}` is unresolved. Add a tensor type annotation."
      let some row := values[lane]?
        | throwErrorAt stx "this tensor's entries don't match `{← ppTy expected}`"
      let value ← if (← whnfR rest).isAppOf ``List.nil then pure row else do
        let tailIndex ← mkAppM ``Prod.snd #[coordinate]
        let form := mkApp2 (const ``Syntax.Core.LiteralForm.index) (toExpr Syntax.Core.LiteralPlace.top) rest
        let literal ← mkAppOptM ``Syntax.Core.Val.literal #[some scope.ctx, none, some form, some tailIndex]
        mkAppM ``Syntax.Core.Val.tensorIndex #[row, literal]
      let value ← mkAppM ``Syntax.Core.Phrase.weaken #[indexTy, value]
      let form := mkApp2 (const ``Syntax.Core.LiteralForm.index) (toExpr Syntax.Core.LiteralPlace.top) shape
      let literal ← mkAppOptM ``Syntax.Core.Val.literal #[some inner.ctx, none, some form, some coordinate]
      branches := branches.push (← mkAppM ``Syntax.Core.Val.indexEq #[index, literal], value)
      coordinates := tail
    | _ =>
      throwErrorAt stx "tensor shape `{shape}` is unresolved. Add a tensor type annotation."
  let some (_, last) := branches.back?
    | throwErrorAt stx "an empty tensor of `{← ppTy element}` has no literal form"
  let body ← branches.pop.foldrM (init := last) fun (condition, value) body =>
    mkAppM ``Syntax.Core.Val.ite #[condition, value, body]
  return (← mkAppM ``Syntax.Core.Val.tabulate #[body], expected)

def readReference (term : Expr) : MetaM (Expr × Expr) := do
  let type ← whnfR (← inferType term)
  unless type.isAppOf ``Syntax.Core.Var do return (term, type)
  let value ← mkAppM ``Syntax.Core.Val.var #[term]
  return (value, ← inferType value)

def elabEscape (scope : Scope) (stx : Syntax) (expected? : Option Expr) : TermElabM (Expr × Expr) :=
  withScopedQuotes scope stx fun stx => do
    rejectSurfaceNames scope stx
    if let some message ← Numeral.carrierAscription? stx literalTypeOfLean? ppTy then
      throwErrorAt stx message
    let hint? ← match expected? with
      | some expected => do pure ((← literalType? expected) <|> (← literalHint? expected))
      | none => pure none
    let missingName (failure : Exception) : TermElabM Expr := do
      if stx.isIdent then
        throwErrorAt stx "`{stx.getId}` is neither a λCh variable nor a Lean name; \
        {← scope.describe}"
      throw failure
    let (term, retried?) : Expr × Option (Expr × Exception) ← match hint? with
      | none =>
          match ← Term.observing (withoutErrToSorry (elabTerm stx none)) with
          | result@(.ok ..) => pure (← applyResult result, none)
          | .error failure _ => pure (← missingName failure, none)
      | some hint =>
          match ← Term.observing (withoutErrToSorry (Numeral.elabLiteralTerm stx hint)) with
          | result@(.ok ..) =>
              let (term, mismatch?) ← applyResult result
              pure (term, mismatch?.map (hint, ·))
          | .error hinted _ =>
              match ← Term.observing (withoutErrToSorry (elabTerm stx none)) with
              | result@(.ok ..) => pure (← applyResult result, some (hint, hinted))
              | .error .. => pure (← missingName hinted, none)
    synthesizeSyntheticMVarsNoPostponing
    let (term, type) ← readReference (← instantiateMVars term)
    Numeral.refuseWrappedCoordinate stx type
    if let some (context, view) ← viewType type then
      match view with
      | .val ty =>
          recordTaken term
          return (← weakenInto scope stx term context, ty)
      | _ =>
          throwErrorAt stx "a value is needed here, but this is a computation. Bind it first: \
        `let x ← …`"
    let reading : TermElabM (Expr × Expr) := do
      if let some expected := expected? then
        if let some literal ← literalAt? scope term type expected then return literal
      if type.isConstOf ``Rat then
        let form := mkApp2 (const ``Syntax.Core.LiteralForm.real)
          (toExpr Syntax.Core.LiteralPlace.top) (toExpr Syntax.Type.Domain.all)
        let some literal ← literalOf? scope form term type (Leaf.realType .all) | unreachable!
        return literal
      if let some leaf ← Leaf.leafOfCarrier? type then
        return (← mkAppOptM ``Syntax.Core.Val.literal #[some scope.ctx, some leaf.ty, some leaf.form, some term], leaf.ty)
      if let some literal ← literalOfLean? scope term type then return literal
      throwErrorAt stx "a Lean term of type `{type}` has no λCh literal form. Literals are `Bool`, \
      `Nat`, `Rat`, `RatIn d` and `String`, an index `Fin n`, and a \
      tensor supplied by `Array`, `Vector`, or `Fin n → …` of them."
    let (value, ty) ← reading
    if let (some (hint, hinted), some expected) := (retried?, expected?) then
      unless (← isDefEq ty expected) || (← widened? value ty expected).isSome do
        Numeral.throwRetried stx (← ppTy expected) hint hinted
    return (value, ty)

def elabIndexComparison (context indexType : Expr) (equal : Bool) (left right : Expr) :
    TermElabM Expr := do
  if equal then return ← mkAppM ``Syntax.Core.Val.indexEq #[left, right]
  let cons (ty rest : Expr) := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Syntax.Type.Ty) ty rest
  let outsideType := mkApp2 (mkConst ``Syntax.Type.Ty.sum) indexType indexType
  let outsideContext := cons outsideType context
  let pointContext := cons indexType outsideContext
  let below ← mkAppOptM ``Syntax.Core.Val.bool #[some pointContext, some (toExpr true)]
  let above ← mkAppOptM ``Syntax.Core.Val.bool #[some pointContext, some (toExpr false)]
  let outside ← mkAppOptM ``Syntax.Core.Var.head #[some context, some outsideType]
  let outside ← mkAppM ``Syntax.Core.Val.var #[outside]
  let outside ← mkAppM ``Syntax.Core.Val.sumCases #[outside, below, above]
  let inside ← mkAppOptM ``Syntax.Core.Val.bool
    #[some (cons indexType context), some (toExpr false)]
  let difference ← mkAppM ``Syntax.Core.Val.indexArith
    #[toExpr Syntax.Core.IndexArith.sub, left, right]
  mkAppM ``Syntax.Core.Val.sumCases #[difference, outside, inside]

def countLiteral? (elabs : Elaborators) (scope : Scope) (stx : Syntax) (expected? : Option Expr) :
    TermElabM (Option (Expr × Expr)) := do
  let some expected := expected? | return none
  let expected ← whnfR (← instantiateMVars expected)
  unless expected.isAppOfArity ``Syntax.Type.Ty.data 3 do return none
  let some (.ok value) := Numeral.numberSpelling? stx | return none
  unless value.den == 1 && 0 ≤ value do return none
  let some element ← listElement? expected | return none
  unless (← whnfR element).isConstOf ``Syntax.Type.Ty.unit do return none
  let units ← (Array.range value.num.toNat).mapM fun _ => `(())
  return some (← elabs.val scope (← `([$units,*])) (some expected))

def carrierOf? (elabs : Elaborators) (scope : Scope) (stx : Syntax) (spelled : Expr) :
    TermElabM (Option (Expr × Expr)) := do
  if (Numeral.numberSpelling? stx).isSome then return some (← elabs.val scope stx (some spelled))
  let some (value, ty) ← observing? (elabs.val scope stx none) | return none
  if scope.inference.isSome && ty.isMVar then
    if (← whnfR ty).isMVar then
      discard <| isDefEq ty spelled
    else if let some deferred ← deferDomainConflict? scope stx ty spelled then
      return some deferred
  return some (value, ty)

end RePPL.Ch.Surface.Core

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
