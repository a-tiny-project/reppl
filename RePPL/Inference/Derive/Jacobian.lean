module

public import RePPL.Inference.Density.Densities.Jacobian.Line
public import RePPL.Inference.Core.Tactic.LoadFault
import Lean.Meta.Tactic.Apply
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.SyntheticMVars
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.SyntheticMVars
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
import all Lean.Meta.Tactic.Simp.SimpTheorems
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Tactic.Simp.SimpTheorems
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Inference.Derive.Jacobian

open Lean Elab Tactic Meta
open Ch Ch.Syntax.Core Ch.Syntax.Type

partial def lowerContext (index : Nat) (context : Expr) : MetaM Expr := do
  let context ← whnf context
  let some (_, head, rest) := context.app3? ``List.cons
    | throwError "derive: the context {context} lists no entry {index}"
  match index with
  | 0 => pure rest
  | index + 1 => mkAppM ``List.cons #[head, ← lowerContext index rest]

partial def lowerVar (index : Nat) (boundVar : Expr) : MetaM (Option Expr) := do
  let boundVar ← whnfR boundVar
  let arguments := boundVar.getAppArgs
  match boundVar.getAppFn.constName?, index with
  | some ``Var.head, 0 => return none
  | some ``Var.head, index + 1 =>
      return mkAppN (.const ``Var.head []) #[← lowerContext index arguments[0]!, arguments[1]!]
  | some ``Var.tail, 0 => return arguments[3]!
  | some ``Var.tail, index + 1 =>
      let some inner ← lowerVar index arguments[3]! | return none
      return mkAppN (.const ``Var.tail [])
        #[← lowerContext index arguments[0]!, arguments[1]!, arguments[2]!, inner]
  | _, _ => return none

def phraseContext? (type : Expr) : MetaM (Option Expr) := withNewMCtxDepth do
  let context ← mkFreshExprMVar (mkConst ``Ctx)
  let judgment ← mkFreshExprMVar (mkConst ``Judgment)
  unless ← isDefEq type (mkApp2 (mkConst ``Phrase) context judgment) do return none
  return some (← instantiateMVars context)

def contextBinder? (constructor : Name) : MetaM (Option Nat) := do
  forallTelescopeReducing (← getConstInfo constructor).type fun binders result => do
    let some context ← phraseContext? result | return none
    return binders.findIdx? (· == context)

partial def lowerVariable (index : Nat) (value : Expr) : MetaM (Option Expr) := do
  let value ← whnfR value
  let arguments := value.getAppArgs
  let some name := value.getAppFn.constName? | return none
  if name == ``Phrase.var then
    let some boundVar ← lowerVar index arguments[2]! | return none
    return mkAppN (.const ``Phrase.var [])
      #[← lowerContext index arguments[0]!, arguments[1]!, boundVar]
  let .ctorInfo info ← getConstInfo name | return none
  unless info.induct == ``Phrase do
    return none
  let some position ← contextBinder? name | return none
  let some context := arguments[position]? | return none
  let mut lowered := #[]
  for place in [0:arguments.size] do
    let argument := arguments[place]!
    if place == position then
      lowered := lowered.push (← lowerContext index context)
    else if let some inner ← phraseContext? (← inferType argument) then
      unless ← withNewMCtxDepth (isDefEq inner context) do
        return none
      let some child ← lowerVariable index argument | return none
      lowered := lowered.push child
    else
      lowered := lowered.push argument
  return mkAppN value.getAppFn lowered

structure JacobianRule where
  declName : Name
  namedArgs : Array (Name × Expr) := #[]
  decideSide : Bool := false

def instantiateNamedPrefix (declName : Name) (namedArgs : Array (Name × Expr)) :
    MetaM (Expr × List MVarId) := do
  let info ← getConstInfo declName
  let levels ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut expr := mkConst declName levels
  let mut type := info.instantiateTypeLevelParams levels
  let mut remaining := namedArgs.size
  let mut prefixMVars : Array MVarId := #[]
  while remaining > 0 do
    let .forallE binderName binderType body binderInfo ← whnfD type
      | throwError "derive: `{declName}` has no binder left for named rule argument"
    if let some (_, value) := namedArgs.find? (·.1 == binderName) then
      unless ← withTransparency .default (isDefEq (← inferType value) binderType) do
        throwError "derive: named argument `{binderName}` has mismatched type for `{declName}`"
      expr := mkApp expr value
      type := body.instantiate1 value
      remaining := remaining - 1
    else
      let kind := if binderInfo.isInstImplicit then MetavarKind.synthetic else MetavarKind.natural
      let mvar ← mkFreshExprMVar binderType kind binderName
      prefixMVars := prefixMVars.push mvar.mvarId!
      expr := mkApp expr mvar
      type := body.instantiate1 mvar
  return (expr, prefixMVars.toList)

def attemptMetaRule (rule : JacobianRule) : TacticM Bool := do
  let saved ← saveState
  try
    withMainContext do
      let goal ← getMainGoal
      let (expr, prefixMVars) ← instantiateNamedPrefix rule.declName rule.namedArgs
      let subgoals ← withTransparency .default (goal.apply expr)
      let mut extra : List MVarId := []
      for mvarId in prefixMVars do
        unless ← mvarId.isAssigned do
          extra := extra ++ [mvarId]
      let mut remaining : List MVarId := []
      let mut decided := false
      for subgoal in extra ++ subgoals do
        if ← subgoal.isAssigned then continue
        if rule.decideSide && !decided then
          let subType ← instantiateMVars (← subgoal.getType)
          if !subType.hasExprMVar &&
              (subType.isAppOf ``LT.lt || subType.isAppOf ``LE.le) then
            let left ← Tactic.run subgoal <|
              Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| decide))
            if left.isEmpty then
              decided := true
              continue
        remaining := remaining ++ [subgoal]
      if rule.decideSide && !decided then
        saved.restore
        return false
      replaceMainGoal remaining
      return true
  catch error =>
    Core.Tactic.LoadFault.rethrowLoadFault error
    saved.restore
    return false

def attemptRule (rule : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover <| evalTactic rule
    return true
  catch error =>
    Core.Tactic.LoadFault.rethrowLoadFault error
    saved.restore
    return false

def jacobianCoverage : MessageData :=
  m!"`derive` answers the Jacobian of a scaling by a nonzero literal or a positive value, a \
    translation or subtraction by a real value, negation, an operation with a `LineJacobian` \
    instance, and compositions of these at Lebesgue references, and of an SMCP3 transform that \
    keeps the auxiliary, swaps the two values, or acts on each alone."

def unaryMap? (map : Expr) : MetaM (Option (Expr × Expr)) := do
  let map ← whnfR map
  unless map.isAppOfArity ``Phrase.unary 5 do return none
  return some (map.getArg! 3, map.getArg! 4)

def binaryMap? (map : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let map ← whnfR map
  unless map.isAppOfArity ``Phrase.binary 7 do return none
  return some (← whnfR (map.getArg! 4), map.getArg! 5, map.getArg! 6)

def realBinaryOp (name : Name) (op : Expr) : MetaM Bool := do
  unless op.isAppOf name do return false
  let real := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
  let expected ← mkAppM ``BinaryOp #[real, real, real]
  withoutModifyingState (isDefEq (← inferType op) expected)

def positiveWiden (op : Expr) : MetaM Bool := do
  unless op.isAppOf ``UnaryOp.widen do return false
  let positive := mkApp (mkConst ``Ty.real) (mkConst ``Domain.positive)
  let real := mkApp (mkConst ``Ty.real) (mkConst ``Domain.all)
  let expected ← mkAppM ``UnaryOp #[positive, real]
  withoutModifyingState (isDefEq (← inferType op) expected)

def termRules (map : Expr) : MetaM (Array JacobianRule) := do
  let some (op, left, right) ← binaryMap? map | return #[]
  let bound := (← whnfR right).isAppOf ``Phrase.var
  if ← realBinaryOp ``BinaryOp.mul op then
    let some (cast, positive) ← unaryMap? left | return #[]
    unless ← positiveWiden (← whnfR cast) do
      return #[]
    let some factor ← lowerVariable 0 positive | return #[]
    if bound then
      return #[{ declName := ``Density.Densities.Jacobian.jacobianScaleBy, namedArgs := #[(`factor, factor)] }]
    return #[{ declName := ``Density.Densities.Jacobian.jacobianScaleByOf, namedArgs := #[(`factor, factor)] }]
  if ← realBinaryOp ``BinaryOp.sub op then
    let mut rules : Array JacobianRule := #[]
    if let some shift ← lowerVariable 0 right then
      if (← whnfR left).isAppOf ``Phrase.var then
        rules := rules.push { declName := ``Density.Densities.Jacobian.jacobianSubBy, namedArgs := #[(`shift, shift)] }
      else
        rules := rules.push { declName := ``Density.Densities.Jacobian.jacobianSubByOf, namedArgs := #[(`shift, shift)] }
    if let some shift ← lowerVariable 0 left then
      if bound then
        rules := rules.push { declName := ``Density.Densities.Jacobian.jacobianSubByLeft, namedArgs := #[(`shift, shift)] }
      else
        rules := rules.push { declName := ``Density.Densities.Jacobian.jacobianSubByLeftOf, namedArgs := #[(`shift, shift)] }
    return rules
  unless ← realBinaryOp ``BinaryOp.add op do
    return #[]
  let mut rules : Array JacobianRule := #[]
  if let some shift ← lowerVariable 0 right then
    rules := rules.push { declName := ``Density.Densities.Jacobian.jacobianShiftBy, namedArgs := #[(`shift, shift)] }
      |>.push { declName := ``Density.Densities.Jacobian.jacobianShiftByOf, namedArgs := #[(`shift, shift)] }
  if let some shift ← lowerVariable 0 left then
    rules := rules.push { declName := ``Density.Densities.Jacobian.jacobianShiftByLeft, namedArgs := #[(`shift, shift)] }
      |>.push { declName := ``Density.Densities.Jacobian.jacobianShiftByLeftOf, namedArgs := #[(`shift, shift)] }
  return rules

partial def contextLength (context : Expr) : MetaM (Option Nat) := do
  let context ← whnfR context
  if context.isAppOfArity ``List.nil 1 then return some 0
  unless context.isAppOfArity ``List.cons 3 do return none
  return (← contextLength context.appArg!).map (· + 1)

def variableName? (value : Expr) : MetaM (Option Name) := do
  let value ← whnfR value
  unless value.isAppOf ``Phrase.var do return none
  let mut index ← whnfR value.appArg!
  let some length ← contextLength ((← whnfR (← inferType index)).getArg! 0) | return none
  let mut depth := 0
  while index.isAppOf ``Var.tail do
    index ← whnfR index.appArg!
    depth := depth + 1
  return Name.mkSimple s!"x{length - 1 - depth}"

def refuseMap (map : Expr) : TacticM Unit := do
  if let some (op, _) ← unaryMap? map then
    let line ← mkAppM ``Density.Densities.Jacobian.Line.LineJacobian #[op]
    if let .none ← trySynthInstance line then
      throwError m!"derive: {op} has no `LineJacobian` instance, so no rule answers the \
        Jacobian of{indentExpr map}"
  if let some (op, factor, _) ← binaryMap? map then
    if ← realBinaryOp ``BinaryOp.mul op then
      if (← lowerVariable 0 factor).isSome then
        let named : MessageData := match ← variableName? factor with
          | some name => indentD m!"{name}"
          | none => indentExpr factor
        throwError m!"derive: nothing shows the factor{named}\nnonzero in the \
          scaling{indentExpr map}\nWrite it as a positive value or a nonzero literal."
  throwError m!"derive: no Jacobian rule covers the map{indentExpr map}\n{jacobianCoverage}"

def mapRules (map : Expr) : MetaM (Array JacobianRule) := do
  if (← whnfR map).isAppOf ``Phrase.var then
    return #[{ declName := ``Density.Densities.Jacobian.jacobianIdentity }]
  if let some (op, operand) ← unaryMap? map then
    let op ← whnfR op
    let bound := (← whnfR operand).isAppOf ``Phrase.var
    if op.isConstOf ``UnaryOp.neg then
      if bound then return #[{ declName := ``Density.Densities.Jacobian.jacobianNeg }]
      return #[{ declName := ``Density.Densities.Jacobian.jacobianNegOf }]
    let .some _ ← trySynthInstance (← mkAppM ``Density.Densities.Jacobian.Line.LineJacobian #[op]) | return #[]
    if bound then
      return #[{ declName := ``Density.Densities.Jacobian.Line.jacobianLine, namedArgs := #[(`op, op)] }]
    return #[{ declName := ``Density.Densities.Jacobian.Line.jacobianLineOf, namedArgs := #[(`op, op)] }]
  let some (op, _, right) ← binaryMap? map | return #[]
  let bound := (← whnfR right).isAppOf ``Phrase.var
  let mut literal : Array JacobianRule := #[]
  if ← realBinaryOp ``BinaryOp.mul op then
    if bound then
      literal := #[
        { declName := ``Density.Densities.Jacobian.jacobianScale, decideSide := true },
        { declName := ``Density.Densities.Jacobian.jacobianScaleNegative, decideSide := true }]
    else
      literal := #[
        { declName := ``Density.Densities.Jacobian.jacobianScaleOf, decideSide := true },
        { declName := ``Density.Densities.Jacobian.jacobianScaleNegativeOf, decideSide := true }]
  else if ← realBinaryOp ``BinaryOp.add op then
    literal := #[
      { declName := ``Density.Densities.Jacobian.jacobianTranslate },
      { declName := ``Density.Densities.Jacobian.jacobianTranslateLeft },
      { declName := ``Density.Densities.Jacobian.jacobianTranslateOf },
      { declName := ``Density.Densities.Jacobian.jacobianTranslateLeftOf }]
  else if ← realBinaryOp ``BinaryOp.sub op then
    literal := #[
      { declName := ``Density.Densities.Jacobian.jacobianSubRight },
      { declName := ``Density.Densities.Jacobian.jacobianSubLeft },
      { declName := ``Density.Densities.Jacobian.jacobianSubRightOf },
      { declName := ``Density.Densities.Jacobian.jacobianSubLeftOf }]
  return literal ++ (← termRules map)

def deriveMapJacobian (map : Expr) : TacticM Unit := do
  for rule in ← mapRules map do
    if ← attemptMetaRule rule then return
  refuseMap map

def derivePairJacobian (map : Expr) : TacticM Unit := do
  let refuse : TacticM Unit :=
    throwError m!"derive: no Jacobian rule covers the transform{indentExpr map}\n{jacobianCoverage}"
  let pair ← whnf map
  unless pair.isAppOf ``Phrase.pair do refuse
  let arguments := pair.getAppArgs
  let first := arguments[3]!
  let second := arguments[4]!
  let finite ← `(tactic| first
    | exact fun _ => RePPL.Ch.Carrier.Stock.Real.real.finite
    | exact fun _ => RePPL.Inference.Density.Densities.Jacobian.Line.positiveLebesgueSFinite
    | exact fun _ => RePPL.Inference.Density.Densities.Jacobian.lawSFinite ..)
  let swap ← `(tactic|
    (refine RePPL.Inference.Density.Densities.Jacobian.pairSwap _ ?_ _ ?_ <;> $finite))
  if ← attemptRule swap then return
  if let some kept ← lowerVariable 0 first then
    let kept ← Term.exprToSyntax kept
    let keep ← `(tactic|
      (refine RePPL.Inference.Density.Densities.Jacobian.pairKeep (map := $kept) _ ?_ ?_; $finite))
    if ← attemptRule keep then return
    if let some acted ← lowerVariable 1 second then
      let acted ← Term.exprToSyntax acted
      let diagonal ← `(tactic|
        (refine RePPL.Inference.Density.Densities.Jacobian.pairDiagonal (first := $kept) (second := $acted) ?_ ?_ ?_;
          $finite))
      if ← attemptRule diagonal then return
  refuse

def deriveJacobianStep (target : Expr) : TacticM Bool := do
  let target ← instantiateMVars target
  let arguments := target.getAppArgs
  if target.isAppOf ``Density.Densities.Jacobian.JacobianAnswer then
    deriveMapJacobian arguments[arguments.size - 3]!
    return true
  if target.isAppOf ``Density.Densities.Jacobian.PairJacobianAnswer then
    derivePairJacobian arguments[arguments.size - 5]!
    return true
  return false

end RePPL.Inference.Derive.Jacobian

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
