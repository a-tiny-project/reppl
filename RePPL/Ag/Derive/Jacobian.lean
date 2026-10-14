import Lean
import RePPL.Ag.Continuous.LineJacobian

/-! `derive` at a Jacobian request.

A `JacobianAnswer` goal takes the first rule of
`RePPL/Ag/Continuous/Jacobian.lean` whose map and references unify with the
goal's: a literal scaling of either sign, a translation on either side,
negation and the identity, and then the same rules over an inner map, which
leave the inner map's request as a new goal. The literal rules come first, so
`2 · x` is answered with the literal `2` rather than `2 · 1`. A registered
bijection (`LineJacobian`) is tried next, at the bound value and then over an
inner map. Last come a scaling by a positive value and a translation by a real
value that read only the parameters, which `lowerVariable` finds. A scaling by
any other value is refused with a message that names it, since nothing shows it
nonzero, and so is an operation with no `LineJacobian` instance.

A `PairJacobianAnswer` goal reads the transform's two components. A transform
`(f, u)` that keeps the auxiliary takes `pairKeep`, the swap `(u, x)` takes
`pairSwap`, and any other pair takes `pairDiagonal`. The components are read
beneath the other value, so each is first lowered out of the context it does
not read: `lowerVariable` rewrites a value that never reads one variable into
the context without it, and the rule's statement is checked against the goal
by unification, which undoes the lowering. A component that reads both values
is refused.

Each s-finite premise a rule states is closed by Lebesgue measure's or by a
program law's presentation (`lawSFinite`). A goal no rule covers is refused
with a message that names the map.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Lean Elab Tactic Meta
open Ch

/-- Remove entry `index` from a context, outermost binder first. -/
partial def lowerContext (index : Nat) (context : Expr) : MetaM Expr := do
  let context ← whnf context
  let some (_, head, rest) := context.app3? ``List.cons
    | throwError "derive: the context {context} lists no entry {index}"
  match index with
  | 0 => pure rest
  | index + 1 => mkAppM ``List.cons #[head, ← lowerContext index rest]

/-- A variable of a context without entry `index`, or `none` when the
variable is that entry. -/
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

/-- The value constructors `lowerVariable` descends through: none binds a
variable, so every child shares its parent's context. -/
def lowerableConstructors : List Name :=
  [``Phrase.unit, ``Phrase.bool, ``Phrase.atom, ``Phrase.atomEq, ``Phrase.nat, ``Phrase.real,
    ``Phrase.nnrat, ``Phrase.positive, ``Phrase.interval, ``Phrase.pair, ``Phrase.projectFirst,
    ``Phrase.projectSecond, ``Phrase.inl, ``Phrase.inr, ``Phrase.ite, ``Phrase.nullary,
    ``Phrase.unary, ``Phrase.binary]

/-- The same value in the context without entry `index`, or `none` when the
value reads that entry or holds a binder. -/
partial def lowerVariable (index : Nat) (value : Expr) : MetaM (Option Expr) := do
  let value ← whnfR value
  let arguments := value.getAppArgs
  let some name := value.getAppFn.constName? | return none
  if name == ``Phrase.var then
    let some boundVar ← lowerVar index arguments[2]! | return none
    return mkAppN (.const ``Phrase.var [])
      #[← lowerContext index arguments[0]!, arguments[1]!, boundVar]
  unless lowerableConstructors.contains name do
    return none
  let mut lowered := #[← lowerContext index arguments[0]!]
  for argument in arguments[1:] do
    if (← whnfR (← inferType argument)).isAppOf ``Phrase then
      let some child ← lowerVariable index argument | return none
      lowered := lowered.push child
    else
      lowered := lowered.push argument
  return mkAppN value.getAppFn lowered

/-- Try one rule, undoing everything it did if it fails. -/
private def attemptRule (rule : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    Term.withoutErrToSorry <| withoutRecover <| evalTactic rule
    return true
  catch _ =>
    saved.restore
    return false

/-- What `derive` answers, for the refusal. -/
def jacobianCoverage : MessageData :=
  m!"`derive` answers the Jacobian of a scaling by a nonzero literal or a positive value, a \
    translation by a real value, negation, an operation with a `LineJacobian` instance, and \
    compositions of these at Lebesgue references, and of an SMCP3 transform that keeps the \
    auxiliary, swaps the two values, or acts on each alone."

/-- The operation and operand of a unary map. -/
def unaryMap? (map : Expr) : MetaM (Option (Expr × Expr)) := do
  let map ← whnfR map
  unless map.isAppOfArity ``Phrase.unary 5 do
    return none
  return some (map.getArg! 3, map.getArg! 4)

/-- The operation and operands of a binary map. -/
def binaryMap? (map : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let map ← whnfR map
  unless map.isAppOfArity ``Phrase.binary 7 do
    return none
  return some (← whnfR (map.getArg! 4), map.getArg! 5, map.getArg! 6)

/-- The rules for a scaling or translation by a value that reads only the
parameters, which the value lowered out of the bound one names. -/
def termRules (map : Expr) : TacticM (Array (TSyntax `tactic)) := do
  let some (op, left, right) ← binaryMap? map | return #[]
  let bound := (← whnfR right).isAppOf ``Phrase.var
  if op.isConstOf ``BinaryOp.realMul then
    let some (cast, positive) ← unaryMap? left | return #[]
    unless (← whnfR cast).isConstOf ``UnaryOp.positiveToReal do
      return #[]
    let some factor ← lowerVariable 0 positive | return #[]
    let factor ← Term.exprToSyntax factor
    if bound then
      return #[← `(tactic| refine RePPL.Ag.Continuous.jacobianScaleBy (factor := $factor) ?_)]
    return #[← `(tactic| refine RePPL.Ag.Continuous.jacobianScaleByOf (factor := $factor) ?_ ?_)]
  unless op.isConstOf ``BinaryOp.realAdd do
    return #[]
  let mut rules := #[]
  if let some shift ← lowerVariable 0 right then
    let shift ← Term.exprToSyntax shift
    rules := rules.push (← `(tactic| refine RePPL.Ag.Continuous.jacobianShiftBy
      (shift := $shift) ?_)) |>.push (← `(tactic| refine RePPL.Ag.Continuous.jacobianShiftByOf
      (shift := $shift) ?_ ?_))
  if let some shift ← lowerVariable 0 left then
    let shift ← Term.exprToSyntax shift
    rules := rules.push (← `(tactic| refine RePPL.Ag.Continuous.jacobianShiftByLeft
      (shift := $shift) ?_)) |>.push (← `(tactic| refine RePPL.Ag.Continuous.jacobianShiftByLeftOf
      (shift := $shift) ?_ ?_))
  return rules

/-- The length of a literal context. -/
partial def contextLength (context : Expr) : MetaM (Option Nat) := do
  let context ← whnfR context
  if context.isAppOfArity ``List.nil 1 then
    return some 0
  unless context.isAppOfArity ``List.cons 3 do
    return none
  return (← contextLength context.appArg!).map (· + 1)

/-- The name the surface printer gives a bare variable, `x0` outermost, so a
refusal names it as the printed map does. -/
def variableName? (value : Expr) : MetaM (Option Name) := do
  let value ← whnfR value
  unless value.isAppOf ``Phrase.var do
    return none
  let mut index ← whnfR value.appArg!
  let some length ← contextLength ((← whnfR (← inferType index)).getArg! 0) | return none
  let mut depth := 0
  while index.isAppOf ``Var.tail do
    index ← whnfR index.appArg!
    depth := depth + 1
  return Name.mkSimple s!"x{length - 1 - depth}"

/-- The refusal of a map whose head no rule answers and that `derive` can name:
an operation with no `LineJacobian` instance, or a scaling by a value nothing
shows nonzero. -/
def refuseMap (map : Expr) : TacticM Unit := do
  if let some (op, _) ← unaryMap? map then
    let line ← mkAppM ``Continuous.LineJacobian #[op]
    if let .none ← trySynthInstance line then
      throwError m!"derive: {op} has no `LineJacobian` instance, so no rule answers the \
        Jacobian of{indentExpr map}"
  if let some (op, factor, _) ← binaryMap? map then
    if op.isConstOf ``BinaryOp.realMul then
      if (← lowerVariable 0 factor).isSome then
        let named : MessageData := match ← variableName? factor with
          | some name => indentD m!"{name}"
          | none => indentExpr factor
        throwError m!"derive: nothing shows the factor{named}\nnonzero in the \
          scaling{indentExpr map}\nWrite it as a positive value or a nonzero literal."
  throwError m!"derive: no Jacobian rule covers the map{indentExpr map}\n{jacobianCoverage}"

/-- The rules for a map over one value, chosen by its head so that `refine`
never unifies a rule against a map of another shape: the literal rules, the
same rules over an inner map, the registered bijections, then the rules for
values that read only the parameters. -/
def mapRules (map : Expr) : TacticM (Array (TSyntax `tactic)) := do
  if (← whnfR map).isAppOf ``Phrase.var then
    return #[← `(tactic| refine RePPL.Ag.Continuous.jacobianIdentity _)]
  if let some (op, operand) ← unaryMap? map then
    let op ← whnfR op
    let bound := (← whnfR operand).isAppOf ``Phrase.var
    if op.isConstOf ``UnaryOp.realNeg then
      if bound then
        return #[← `(tactic| refine RePPL.Ag.Continuous.jacobianNeg)]
      return #[← `(tactic| refine RePPL.Ag.Continuous.jacobianNegOf ?_)]
    let .some _ ← trySynthInstance (← mkAppM ``Continuous.LineJacobian #[op]) | return #[]
    let op ← Term.exprToSyntax op
    if bound then
      return #[← `(tactic| refine RePPL.Ag.Continuous.jacobianLine $op)]
    return #[← `(tactic| refine RePPL.Ag.Continuous.jacobianLineOf (op := $op) ?_)]
  let some (op, _, right) ← binaryMap? map | return #[]
  let bound := (← whnfR right).isAppOf ``Phrase.var
  let mut literal := #[]
  if op.isConstOf ``BinaryOp.realMul then
    if bound then
      literal := #[← `(tactic| refine RePPL.Ag.Continuous.jacobianScale _ (by decide)),
        ← `(tactic| refine RePPL.Ag.Continuous.jacobianScaleNegative _ (by decide))]
    else
      literal := #[← `(tactic| refine RePPL.Ag.Continuous.jacobianScaleOf _ (by decide) ?_),
        ← `(tactic| refine RePPL.Ag.Continuous.jacobianScaleNegativeOf _ (by decide) ?_)]
  else if op.isConstOf ``BinaryOp.realAdd then
    literal := #[← `(tactic| refine RePPL.Ag.Continuous.jacobianTranslate _),
      ← `(tactic| refine RePPL.Ag.Continuous.jacobianTranslateLeft _),
      ← `(tactic| refine RePPL.Ag.Continuous.jacobianTranslateOf _ ?_),
      ← `(tactic| refine RePPL.Ag.Continuous.jacobianTranslateLeftOf _ ?_)]
  return literal ++ (← termRules map)

/-- Answer the Jacobian of a map over one value with the first rule that
applies, or refuse it. -/
def deriveMapJacobian (map : Expr) : TacticM Unit := do
  for rule in ← mapRules map do
    if ← attemptRule rule then
      return
  refuseMap map

/-- A rule for an SMCP3 transform `(x, u) ↦ (y, v)`, read from its two
components. -/
def derivePairJacobian (map : Expr) : TacticM Unit := do
  let refuse : TacticM Unit :=
    throwError m!"derive: no Jacobian rule covers the transform{indentExpr map}\n{jacobianCoverage}"
  let pair ← whnf map
  unless pair.isAppOf ``Phrase.pair do
    refuse
  let arguments := pair.getAppArgs
  let first := arguments[3]!
  let second := arguments[4]!
  let finite ← `(tactic| first
    | exact fun _ => Problib.Measure.Real.volumeSFinite
    | exact fun _ => RePPL.Ag.Continuous.positiveLebesgueSFinite
    | exact fun _ => RePPL.Ag.Continuous.lawSFinite ..)
  let swap ← `(tactic|
    (refine RePPL.Ag.Continuous.pairSwap _ ?_ _ ?_ <;> $finite))
  if ← attemptRule swap then
    return
  if let some kept ← lowerVariable 0 first then
    let kept ← Term.exprToSyntax kept
    let keep ← `(tactic|
      (refine RePPL.Ag.Continuous.pairKeep (map := $kept) _ ?_ ?_; $finite))
    if ← attemptRule keep then
      return
    if let some acted ← lowerVariable 1 second then
      let acted ← Term.exprToSyntax acted
      let diagonal ← `(tactic|
        (refine RePPL.Ag.Continuous.pairDiagonal (first := $kept) (second := $acted) ?_ ?_ ?_;
          $finite))
      if ← attemptRule diagonal then
        return
  refuse

/-- The Jacobian steps. Answers `false` when the goal asks no Jacobian. -/
def deriveJacobianStep (target : Expr) : TacticM Bool := do
  let target ← instantiateMVars target
  let arguments := target.getAppArgs
  if target.isAppOf ``Continuous.JacobianAnswer then
    deriveMapJacobian arguments[arguments.size - 3]!
    return true
  if target.isAppOf ``Continuous.PairJacobianAnswer then
    derivePairJacobian arguments[arguments.size - 5]!
    return true
  return false

end RePPL.Ag
