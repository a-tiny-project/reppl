module
import RePPL.Ch.Meaning.Safe.Tactic
public import Lean.Elab.Tactic.Simp

public import RePPL.Inference.Derive.Assign
public import RePPL.Inference.Core.Tactic.Abstraction
public import RePPL.Inference.Density.Registry
public import RePPL.Ch.Meaning.Fix.Generator
public import Probability.Tree.Depth
public meta import RePPL.Ch.Registry.Arguments
public meta import RePPL.Inference.Derive.Assign
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Tactic.Simp
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Simp
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

/-!
# Reading a generator's rows

The closer behind `promote (fix init body)`. It walks the body by constructor
head and applies `Generator`'s rules, so every step of the derivation is a
theorem the kernel checks. It holds the same rows in ℕ beside the proof, solves
`(I - M)·v = 1` over the rationals for the witness, and leaves `check` to the
kernel, so nothing here is trusted.

Where no pin decides a split, as when it branches on a value computed from a
draw, both branches are walked under the split's pins and the split takes the
larger call count of each sort (`casesEither`). That bound holds at every point whichever branch is taken,
so a body is certified when its worse branch is subcritical, and refused by its
rows otherwise.

A `fix` over ℕ, a declared `ch data` type (including `List`, ranked by
`Probability.Tree.depth`), or a product of those (ordered lexicographically via
`Prod.Lex`, trying both component orders on top-level pairs) whose rows are not
subcritical is read once more, at a symbolic rank (`promote_ranked`): each call
must be at a state below the pinned one, discharged from the root pin, pinned
pure `let` bindings (`Ch.Meaning.Fix.Generator.bindRet`, `Ch.Meaning.Fix.Generator.bindLiftRet`), `Data.unroll`
constructor splits (`Probability.Tree.depth_child_lt`), and case-split sides.
That certifies recursions that fan out, whose calls average more than one per
step, when every call lowers the synthesized well-founded rank.

A refusal is one line beginning "no strict certificate". The criterion is strict,
so it refuses programs whose mass is one, such as `F(q) = 1/2 + q²/2`, and no line
says otherwise. Mass one is denotational: it says nothing of a run's success in a
finite arena, or of a scored posterior's normalizability.

The walk reads `Phrase` through `Expr`. `normalForm`, `variablesOf` and `walk` see
the terms as elaborated, and the kernel checks only what they conclude.
-/

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Inference.Derive.Bracket.Generator

open Lean Meta Elab Tactic
open Ch.Registry.Arguments (binderNames)

/-- A row in ℕ: what the proof's row evaluates to. -/
structure Counted where
  calls : Array Nat
  scale : Nat
  deriving Inhabited

namespace Counted

def none (count : Nat) : Counted := ⟨.replicate count 0, 1⟩

def single (count target : Nat) : Counted :=
  ⟨(Array.range count).map fun column => if column == target then 1 else 0, 1⟩

def andThen (first second : Counted) : Counted :=
  ⟨Array.zipWith (fun left right => second.scale * left + first.scale * right) first.calls
      second.calls,
    first.scale * second.scale⟩

def rescaled (row : Counted) (factor : Nat) : Counted :=
  ⟨row.calls.map (factor * ·), factor * row.scale⟩

/-- A flip's row over both sides at one scale. -/
def split (num den : Nat) (onTrue onFalse : Counted) : Counted :=
  ⟨Array.zipWith (fun left right => num * left + (den - num) * right) onTrue.calls onFalse.calls,
    den * onTrue.scale⟩

end Counted

/-- A positive witness with `M·v < v` in every row, or none: `(I - M)·v = 1` has
a positive solution exactly when the spectral radius is below one. -/
def witnessOf (rows : Array Counted) : Option (Array Nat) := Id.run do
  let count := rows.size
  let mut matrix : Array (Array Rat) := rows.mapIdx fun row counted =>
    (Array.range count).map (fun column =>
        (if row == column then (1 : Rat) else 0) -
          ((counted.calls[column]! : Nat) : Rat) / ((counted.scale : Nat) : Rat)) |>.push
      1
  for pivotAt in [0:count] do
    let some row := (Array.range count).find? fun row =>
        pivotAt ≤ row && matrix[row]![pivotAt]! != 0
      | return none
    let pivotRow := matrix[row]!
    matrix := matrix.set! row matrix[pivotAt]!
    let leading := pivotRow[pivotAt]!
    let pivotRow := pivotRow.map (· / leading)
    matrix := matrix.set! pivotAt pivotRow
    for other in [0:count] do
      if other != pivotAt then
        let factor := matrix[other]![pivotAt]!
        matrix := matrix.modify other fun current =>
          Array.zipWith (fun entry pivotEntry => entry - factor * pivotEntry) current pivotRow
  let solution := matrix.map (·[count]!)
  unless solution.all (0 < ·) do return none
  let common := solution.foldl (fun common value => Nat.lcm common value.den) 1
  let whole := solution.map fun value => value.num.toNat * (common / value.den)
  let shared := whole.foldl Nat.gcd 0
  let witness := whole.map (· / shared)
  let below := rows.zipIdx.all fun (counted, row) =>
    let reached := (Array.zipWith (· * ·) counted.calls witness).foldl (· + ·) 0
    reached < counted.scale * witness[row]!
  return if below then some witness else none

/-- What the walk knows of a variable in the body's scope. -/
inductive Known where
  /-- A flip's own variable, with its side and the pin's conjunct holding it. -/
  | flip (side : Bool) (conjunct : Nat)
  | state
  | again
  /-- A drawn or recursive value. -/
  | drawn
  deriving Inhabited, BEq

/-- How a branch's region extends the one above it: by a bound value, or by a
case split's side, whose region also records the scrutinee's value. -/
inductive Trail where
  | extend
  | cases (disc? : Option (Bool × Expr × Expr × Expr) := none)
  | letVal (conjunct : Nat) (disc? : Option (Expr × Expr × Expr) := none)
  deriving Inhabited

/-- Where the walk stands in a body. -/
structure Frame where
  generator : Name
  count : Nat
  sort : Nat
  /-- The sort is a lane's own index, so it decides a split on the state. -/
  lanes : Bool := false
  scope : List Known
  /-- Conjuncts the splits above have added to the root pin. -/
  conjuncts : Nat := 0
  /-- Under the pin `False`, where a row says nothing. -/
  dead : Bool := false
  /-- The regions between the root and here, innermost first. -/
  trail : List Trail := []
  /-- The two sorts below a symbolic rank: every call must lower the rank. -/
  ranked : Bool := false

def Frame.under (frame : Frame) (known : Known := .drawn) (step : Trail := .extend) : Frame :=
  { frame with scope := known :: frame.scope, trail := step :: frame.trail }

def Frame.named (frame : Frame) : MessageData := m!"`{frame.generator}`"

/-- Per-walk memoization state shared across branches of a generator promotion. -/
structure Readings where
  steps : Std.HashMap (Expr × Expr) (Array MVarId) := {}
  pending : Array (Frame × MVarId) := #[]
  discriminators : PersistentHashMap ExprStructEq (Expr × Expr) := {}
  omitted : Std.HashMap (ExprStructEq × ExprStructEq) Bool := {}
  ruleNames : NameMap (Array Name) := {}

/-- Cached binder names for a rule's telescope. -/
def ruleBinderNames (rule : Name) (readings : Option (IO.Ref Readings) := none) :
    MetaM (Array Name) := do
  if let some cache := readings then
    if let some names := (← cache.get).ruleNames.find? rule then return names
  let names := binderNames (← getConstInfo rule).type #[]
  if let some cache := readings then
    cache.modify fun state => { state with ruleNames := state.ruleNames.insert rule names }
  return names

/-- A rule's arguments by binder, once its conclusion unifies with `target`.
`presets` fills binders the reader has already read. -/
def applyRule (goal : MVarId) (rule : Name) (target : Expr) (presets : List (Name × Expr) := [])
    (readings : Option (IO.Ref Readings) := none) : MetaM (Name → MetaM Expr) := do
  let function ← mkConstWithFreshMVarLevels rule
  let (arguments, _, conclusion) ← forallMetaTelescope (← inferType function)
  let names ← ruleBinderNames rule readings
  let argument (binder : Name) : MetaM Expr := do
    let some index := names.idxOf? binder
      | throwError "`{MessageData.ofConstName rule}` has no argument named `{binder}`"
    return arguments[index]!
  for (binder, value) in presets do
    unless ← isDefEq (← argument binder) value do
      throwError "`{MessageData.ofConstName rule}` does not take{indentExpr value}"
  unless ← isDefEq conclusion target do
    throwError "`{MessageData.ofConstName rule}` does not fit{indentExpr target}"
  goal.assignChecked (mkAppN function arguments)
  return argument

/-- A variable's distance from the head of its context. -/
partial def position (reference : Expr) : MetaM (Option Nat) := do
  let reference ← whnfD reference
  match reference.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Var.head => return some 0
  | some ``Ch.Syntax.Core.Var.tail => return (← position reference.appArg!).map (· + 1)
  | _ => return none

/-- A small value in constructor form: the simp lemmas read constructors, and a
value under a call's `subst` or a branch's `weaken` shows none. -/
partial def normalForm (value : Expr) : MetaM Expr := do
  let value ← whnfD value
  let arguments ← value.getAppArgs.mapM fun argument => do
    let type ← whnfD (← inferType argument)
    if type.isAppOf ``Ch.Syntax.Core.Phrase || type.isAppOf ``Ch.Syntax.Core.Var then
      normalForm argument
    else pure argument
  return mkAppN value.getAppFn arguments

/-- The variables a value in constructor form reads. -/
partial def variablesOf (value : Expr) : Array Expr :=
  if value.isAppOf ``Ch.Syntax.Core.Phrase.var then #[value.appArg!]
  else value.getAppArgs.flatMap variablesOf

/-- Prove a side goal by `tactic`, or refuse with `line`. -/
def discharge (goal : MVarId) (tactic : TacticM Unit) (line : MessageData) : TacticM Unit := do
  let others ← getGoals
  setGoals [goal]
  try
    Term.withoutErrToSorry (withoutRecover tactic)
    unless (← getGoals).isEmpty do
      throwError line
  catch _ =>
    throwError line
  setGoals others

/-- Syntactically check whether `phrase` never mentions `again` at De Bruijn index `againAt`. -/
partial def omitsFast? (againAt : Nat) (phrase : Expr) : MetaM (Option Bool) := do
  let fn := phrase.getAppFn
  let args := phrase.getAppArgs
  let checkChild (depth : Nat) (child : Expr) : MetaM (Option Bool) :=
    omitsFast? depth child
  let checkPair (d1 : Nat) (c1 : Expr) (d2 : Nat) (c2 : Expr) : MetaM (Option Bool) := do
    match ← checkChild d1 c1 with
    | some false => return some false
    | some true => checkChild d2 c2
    | none => return none
  let checkTriple (d1 : Nat) (c1 : Expr) (d2 : Nat) (c2 : Expr) (d3 : Nat) (c3 : Expr) :
      MetaM (Option Bool) := do
    match ← checkPair d1 c1 d2 c2 with
    | some false => return some false
    | some true => checkChild d3 c3
    | none => return none
  match fn.constName? with
  | some ``Ch.Syntax.Core.Phrase.var =>
      let some idx ← position args.back! | return none
      return some (idx != againAt)
  | some ``Ch.Syntax.Core.Phrase.unit
  | some ``Ch.Syntax.Core.Phrase.nat
  | some ``Ch.Syntax.Core.Phrase.bool
  | some ``Ch.Syntax.Core.Phrase.atom
  | some ``Ch.Syntax.Core.Phrase.literal
  | some ``Ch.Syntax.Core.Phrase.nullary
  | some ``Ch.Syntax.Core.Phrase.listNil
  | some ``Ch.Syntax.Core.Phrase.argsNil
  | some ``Ch.Syntax.Core.Phrase.fail
  | some ``Ch.Syntax.Core.Code.flip => return some true
  | some ``Ch.Syntax.Core.Phrase.projectFirst
  | some ``Ch.Syntax.Core.Phrase.projectSecond
  | some ``Ch.Syntax.Core.Phrase.inl
  | some ``Ch.Syntax.Core.Phrase.inr
  | some ``Ch.Syntax.Core.Phrase.unary
  | some ``Ch.Syntax.Core.Phrase.reduce
  | some ``Ch.Syntax.Core.Phrase.listView
  | some ``Ch.Syntax.Core.Phrase.ret
  | some ``Ch.Syntax.Core.Phrase.prim
  | some ``Ch.Syntax.Core.Phrase.lift
  | some ``Ch.Syntax.Core.Phrase.score
  | some ``Ch.Syntax.Core.Phrase.thunk
  | some ``Ch.Syntax.Core.Phrase.force
  | some ``Ch.Syntax.Core.Phrase.promote => checkChild againAt args.back!
  | some ``Ch.Syntax.Core.Phrase.unroll =>
      if args.size >= 2 then checkChild againAt args[args.size - 2]! else return none
  | some ``Ch.Syntax.Core.Phrase.roll =>
      if args.size >= 2 then checkChild againAt args[args.size - 2]! else return none
  | some ``Ch.Syntax.Core.Phrase.fold =>
      if args.size >= 2 then
        checkPair againAt args[args.size - 2]! againAt args[args.size - 1]!
      else return none
  | some ``Ch.Syntax.Core.Phrase.listCons =>
      checkPair againAt args[args.size - 2]! againAt args[args.size - 1]!
  | some ``Ch.Syntax.Core.Phrase.atomEq
  | some ``Ch.Syntax.Core.Phrase.indexEq
  | some ``Ch.Syntax.Core.Phrase.indexArith
  | some ``Ch.Syntax.Core.Phrase.pair
  | some ``Ch.Syntax.Core.Phrase.app
  | some ``Ch.Syntax.Core.Phrase.binary
  | some ``Ch.Syntax.Core.Phrase.tensorIndex
  | some ``Ch.Syntax.Core.Phrase.dotGeneral
  | some ``Ch.Syntax.Core.Phrase.argsCons =>
      checkPair againAt args[args.size - 2]! againAt args[args.size - 1]!
  | some ``Ch.Syntax.Core.Phrase.ite
  | some ``Ch.Syntax.Core.Phrase.scatterAdd =>
      checkTriple againAt args[args.size - 3]! againAt args[args.size - 2]!
        againAt args[args.size - 1]!
  | some ``Ch.Syntax.Core.Phrase.lam
  | some ``Ch.Syntax.Core.Phrase.tabulate
  | some ``Ch.Syntax.Core.Phrase.superpose
  | some ``Ch.Syntax.Core.Phrase.mem =>
      checkChild (againAt + 1) args.back!
  | some ``Ch.Syntax.Core.Phrase.bind
  | some ``Ch.Syntax.Core.Phrase.vmap =>
      checkPair againAt args[args.size - 2]! (againAt + 1) args[args.size - 1]!
  | some ``Ch.Syntax.Core.Phrase.valueSumCases
  | some ``Ch.Syntax.Core.Phrase.sumCases =>
      checkTriple againAt args[args.size - 3]! (againAt + 1) args[args.size - 2]!
        (againAt + 1) args[args.size - 1]!
  | some ``Ch.Syntax.Core.Phrase.fix =>
      checkPair againAt args[args.size - 2]! (againAt + 2) args[args.size - 1]!
  | some ``Ch.Syntax.Core.Phrase.foldM =>
      checkTriple againAt args[args.size - 3]! (againAt + 2) args[args.size - 2]!
        againAt args[args.size - 1]!
  | _ => return none

/-- Whether a phrase never names `again`, by the function the rules ask `rfl` of.
The kernel evaluates it, as it will again to check that `rfl`. `whnfD` spends the
closer's whole budget here, over a phrase's `subst` and `rename`. -/
def omits (frame : Frame) (scope phrase : Expr) (readings : Option (IO.Ref Readings) := none) :
    MetaM Bool := do
  let key : ExprStructEq × ExprStructEq := ({ val := scope }, { val := phrase })
  if let some cache := readings then
    if let some answer := (← cache.get).omitted[key]? then return answer
  if let some againAt := frame.scope.idxOf? .again then
    if let some fast ← omitsFast? againAt phrase then
      if let some cache := readings then
        cache.modify fun state =>
          { state with omitted := state.omitted.insert key fast }
      return fast
  let omitted ← instantiateMVars (← mkAppM ``Ch.Meaning.Safe.FixScope.omits #[scope, phrase])
  let answer ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) omitted)
  let result := answer.isConstOf ``Bool.true
  if let some cache := readings then
    cache.modify fun state =>
      { state with omitted := state.omitted.insert key result }
  return result

/-- A goal the kernel evaluates: `scope.omits phrase = value`. -/
def closeOmits (goal : Expr) (value : Bool) : MetaM Unit :=
  goal.mvarId!.assignChecked (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr value))

/-- Syntactically synthesize a `Safe` proof for leaf phrases without invoking tactic search. -/
partial def quickSafe? (phrase region : Expr) : MetaM (Option Expr) := do
  let args := phrase.getAppArgs
  match phrase.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Code.flip =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Fix.Generator.Safe.flip
          #[none, none, some region, some args.back!])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.var =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Safe.var
          #[none, none, some region, some args.back!])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.unit =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Safe.unit #[none, some region])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.nat =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Safe.nat #[none, some region, some args.back!])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.bool =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Safe.bool #[none, some region, some args.back!])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.atom =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Safe.atom #[none, some region, some args.back!])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.literal =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Safe.literal
          #[none, some region, none, some args[args.size - 2]!, some args.back!])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.nullary =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Safe.nullary
          #[none, some region, none, some args.back!])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.argsNil =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Safe.argsNil #[none, some region])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.fail =>
      try
        return some (← mkAppOptM ``Ch.Meaning.Safe.failOn #[none, some region, none])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.ret =>
      let some child ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.ret #[child])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.lift =>
      let some child ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.lift #[child])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.inl =>
      let some child ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.inl #[child])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.inr =>
      let some child ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.inr #[child])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.projectFirst =>
      let some child ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.projectFirst #[child])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.projectSecond =>
      let some child ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.projectSecond #[child])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.unary =>
      let some child ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.unary #[args[args.size - 2]!, child])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.binary =>
      let some first ← quickSafe? args[args.size - 2]! region | return none
      let some second ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.binary #[args[args.size - 3]!, first, second])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.unroll =>
      if args.size < 2 then return none
      let some child ← quickSafe? args[args.size - 2]! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.unroll #[child, args.back!])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.roll =>
      if args.size < 1 then return none
      let some child ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.roll #[child])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.listNil =>
      try return some (← mkAppOptM ``Ch.Meaning.Safe.listNil #[none, some region, none])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.listCons =>
      let some head ← quickSafe? args[args.size - 2]! region | return none
      let some tail ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.listCons #[head, tail])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.pair =>
      let some first ← quickSafe? args[args.size - 2]! region | return none
      let some second ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.pair #[first, second])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.app =>
      let some fnSafe ← quickSafe? args[args.size - 2]! region | return none
      let some argSafe ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.app #[fnSafe, argSafe])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.tensorIndex =>
      let some tSafe ← quickSafe? args[args.size - 2]! region | return none
      let some iSafe ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.tensorIndex #[tSafe, iSafe])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.dotGeneral =>
      let some lSafe ← quickSafe? args[args.size - 2]! region | return none
      let some rSafe ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.dotGeneral #[args[5]!, args[6]!, args[7]!, lSafe, rSafe])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.scatterAdd =>
      let some bSafe ← quickSafe? args[args.size - 3]! region | return none
      let some iSafe ← quickSafe? args[args.size - 2]! region | return none
      let some uSafe ← quickSafe? args.back! region | return none
      try return some (← mkAppM ``Ch.Meaning.Safe.scatterAdd #[args[4]!, bSafe, iSafe, uSafe])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.ite =>
      try
        let domain := (← whnf (← inferType region)).bindingDomain!
        let univ ← mkAppOptM ``Probability.Measure.Set.univ #[some domain]
        let some cSafe ← quickSafe? args[args.size - 3]! univ | return none
        let some lSafe ← quickSafe? args[args.size - 2]! univ | return none
        let some rSafe ← quickSafe? args.back! univ | return none
        let global ← mkAppM ``Ch.Meaning.Safe.ite #[cSafe, lSafe, rSafe]
        if region.consumeMData.isAppOf ``Probability.Measure.Set.univ then
          return some global
        return some (← mkAppOptM ``Ch.Meaning.Safe.of_univ
          #[none, none, some phrase, some region, some global])
      catch _ => return none
  | _ => return none

def closeSafe (frame : Frame) (goal : Expr) : TacticM Unit := do
  let goalType ← instantiateMVars (← goal.mvarId!.getType)
  if let some (program, region) ← Density.Registry.safeGoal? goalType then
    try
      if let some proof ← quickSafe? program region then
        if ← isDefEq (← inferType proof) goalType then
          goal.mvarId!.assignChecked proof
          return
    catch _ => pure ()
  let line :=
    m!"no strict certificate: `safe` does not close a child of {frame.named}{indentExpr goalType}"
  discharge goal.mvarId! (do
      let saved ← saveState
      try
        evalTactic (← `(tactic| safe))
        unless (← getGoals).isEmpty do throwError "a side condition is left"
      catch _ =>
        saved.restore
        let some (program, region) ← Density.Registry.safeGoal? (← goal.mvarId!.getType)
          | throwError "not a safety goal"
        unless ← Density.Registry.closeBuildableSafe program region do
          throwError "neither `safe` nor the builder closes it") line

/-- The term reading a pin's conjunct, or the root pin. -/
def pinPath (pinned : Term) (frame : Frame) (conjunct? : Option Nat) : MacroM Term := do
  let mut path := pinned
  for _ in [0:frame.conjuncts - conjunct?.getD 0] do
    path ← `(($path).1)
  if conjunct?.isSome then path ← `(($path).2)
  return path

/-- Project the proof term reading a pin's conjunct, or the root pin, from `pinned`. -/
def pinExpr (pinned : Expr) (frame : Frame) (conjunct? : Option Nat) : Expr :=
  Id.run do
    let mut path := pinned
    for _ in [0:frame.conjuncts - conjunct?.getD 0] do
      path := Expr.proj ``And 0 path
    if conjunct?.isSome then path := Expr.proj ``And 1 path
    return path

/-- A pin's goal where the pin holds nothing. -/
def closeDead (frame : Frame) (goal : Expr) : TacticM Unit := do
  let goalType ← instantiateMVars (← goal.mvarId!.getType)
  let .forallE _ domain body _ := goalType | throwError "expected point binder"
  let proof ← withLocalDeclD `point domain fun point => do
    let inner := body.instantiate1 point
    let .forallE _ pinType target _ := inner | throwError "expected pin binder"
    withLocalDeclD `pinned pinType fun pinned => do
      let falseProof := pinExpr pinned frame none
      mkLambdaFVars #[point, pinned]
        (← mkAppOptM ``False.elim #[some target, some falseProof])
  goal.mvarId!.assignChecked proof

/-- A mass-one proof of a child that never names `again`. -/
partial def wholeProof (frame : Frame) (phrase : Expr) : MetaM Expr := do
  let phrase ← whnfD phrase
  let (``Ch.Syntax.Core.Phrase, #[_, judgment]) := (← whnfR (← inferType phrase)).getAppFnArgs
    | throwError "no strict certificate: {frame.named} has a child that is not code"
  let grade ← whnfD (judgment.getArg! 0)
  if grade.isConstOf ``Ch.Syntax.Type.Grade.prob then
    return ← mkAppM ``Ch.Meaning.Fix.Generator.whole_prob #[phrase]
  match phrase.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Phrase.lift => mkAppM ``Ch.Meaning.Fix.Generator.whole_lift #[phrase.appArg!]
  | some ``Ch.Syntax.Core.Phrase.bind =>
      let parts := phrase.getAppArgs
      let source ← wholeProof frame parts[parts.size - 2]!
      let body ← wholeProof frame parts[parts.size - 1]!
      mkAppM ``Ch.Meaning.Fix.Generator.whole_bind #[source, body]
  | head =>
      throwError "no strict certificate: `{head.getD `_}` is not a generator form: every child of \
        {frame.named} that makes no call must have mass one"

/-- The literal of a flip, as `Code.flip` or `bernoulli` elaborates. -/
def flipLiteral? (source : Expr) : MetaM (Option Expr) := do
  let source ← whnfD source
  unless source.isAppOf ``Ch.Syntax.Core.Phrase.bind do return none
  let tail ← whnfD source.appArg!
  unless tail.isAppOf ``Ch.Syntax.Core.Phrase.ret do return none
  let compared ← whnfD tail.appArg!
  unless compared.isAppOf ``Ch.Syntax.Core.Phrase.binary do return none
  let threshold ← whnfD compared.appArg!
  let (``Ch.Syntax.Core.Phrase.literal, #[_, _, form, literal]) := threshold.getAppFnArgs
    | return none
  let (``Ch.Syntax.Core.LiteralForm.real, #[_, domain]) := (← whnfD form).getAppFnArgs
    | return none
  unless (← whnfD domain).isConstOf ``Ch.Syntax.Type.Domain.unitInterval do return none
  let mut literal := literal.consumeMData
  unless literal.isAppOfArity ``Ch.Surface.Literal.interval 4 do
    let (``Subtype.mk, #[_, _, value, _]) := literal.getAppFnArgs | return none
    let some p ← getRatValue? value | return none
    unless 0 ≤ p && p ≤ 1 do return none
    let n := p.num.toNat
    let d := p.den
    literal := mkApp4 (mkConst ``Ch.Surface.Literal.interval) (toExpr n) (toExpr d)
      (Ch.Surface.Reflect.natLe 1 d) (Ch.Surface.Reflect.natLe n d)
  let context := (← whnfR (← inferType source)).getArg! 0
  let flip ← mkAppOptM ``Ch.Syntax.Core.Code.flip #[context, literal]
  return if ← isDefEq source flip then some literal else none

/-- `fun column => [c₀, …].getD column.val 0`. -/
def callsTable (calls : Array Nat) : MetaM Expr := do
  let count := toExpr calls.size
  withLocalDeclD `column (mkApp (mkConst ``Fin) count)
    fun column => do
      mkLambdaFVars #[column]
        (mkApp4 (mkConst ``List.getD [Level.zero]) (mkConst ``Nat) (toExpr calls.toList)
          (mkApp2 (mkConst ``Fin.val) count column) (toExpr 0))

/-- A `Steps` goal like `type`, at a fresh row. -/
def freshRowGoal (type : Expr) : MetaM MVarId := do
  let type ← instantiateMVars type
  let arguments := type.getAppArgs
  let row ← mkFreshExprMVar (← inferType arguments.back!)
  let goal ← mkFreshExprMVar (mkAppN type.getAppFn (arguments.set! (arguments.size - 1) row))
  return goal.mvarId!

/-- Settle a walked row on a closed table: `factor` rescales, and the kernel
evaluates that the rows agree. -/
def settle (steps : Expr) (factor : Nat) (row : Counted) (calls : Expr)
    (readings : Option (IO.Ref Readings) := none) : MetaM Expr := do
  let rescaled ← mkAppM ``Ch.Meaning.Fix.Generator.rescale #[steps, toExpr factor]
  let scale := toExpr (factor * row.scale)
  let larger :=
    mkApp3 (mkConst ``Ch.Meaning.Fix.Generator.Row.mk) (toExpr row.calls.size) calls scale
  let function ← mkConstWithFreshMVarLevels ``Ch.Meaning.Fix.Generator.weaken_row
  let (arguments, _, _) ← forallMetaTelescope (← inferType function)
  let names ← ruleBinderNames ``Ch.Meaning.Fix.Generator.weaken_row readings
  let argument (binder : Name) : Expr := arguments[names.idxOf binder]!
  unless ← isDefEq (argument `steps) rescaled do throwError "the walk's row does not rescale"
  unless ← isDefEq (argument `larger) larger do throwError "the walk's row does not fit its table"
  (argument `scaled).mvarId!.assignChecked (← mkEqRefl scale)
  (argument `more).mvarId!.assignChecked
    (← mkDecideProof (← instantiateMVars (← inferType (argument `more))))
  instantiateMVars (mkAppN function arguments)

/-- A `Fin` literal below a literal bound. -/
def finLiteral (count value : Nat) : MetaM Expr := do
  let proof ← mkDecideProof (← mkLt (toExpr value) (toExpr count))
  return mkApp3 (mkConst ``Fin.mk) (toExpr count) (toExpr value) proof

/-- What a case split's pins decide. -/
inductive Decision where
  | flip (side : Bool) (conjunct : Nat)
  | dead
  /-- The split reads only the state, whose sort the root pin fixes. -/
  | sorted
  /-- No pin decides it: both branches are walked and the larger row bounds it. -/
  | undecided

/-- The side a pin decides, or that none does. -/
def decideCase (frame : Frame) (scrutinee : Expr) : MetaM Decision := do
  if frame.dead then return .dead
  if scrutinee.isAppOf ``Ch.Syntax.Core.Phrase.ite then
    let parts := scrutinee.getAppArgs
    let condition := parts[parts.size - 3]!
    if parts[parts.size - 2]!.isAppOf ``Ch.Syntax.Core.Phrase.inl &&
        parts[parts.size - 1]!.isAppOf ``Ch.Syntax.Core.Phrase.inr &&
        condition.isAppOf ``Ch.Syntax.Core.Phrase.var then
      if let some at_ ← position condition.appArg! then
        if let some (.flip side conjunct) := frame.scope[at_]? then return .flip side conjunct
  let mut local_ := false
  let mut drawn := false
  for read in variablesOf scrutinee do
    if let some at_ ← position read then
      local_ := local_ || at_ < frame.scope.length
      drawn := drawn || at_ >= frame.scope.length || frame.scope[at_]? != some .state
    else drawn := true
  if local_ && !drawn && frame.lanes then return .sorted
  return .undecided

/-- Head lookup reduces directly to the first component of the environment. -/
theorem lookup_head_eq {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (input : (Ch.Meaning.Space.Types.environment (ty :: context)).Carrier) :
    Ch.Meaning.Space.Types.lookup
        (Ch.Syntax.Core.Var.head : Ch.Syntax.Core.Var (ty :: context) ty) input =
      input.1 :=
  rfl

/-- Tail lookup steps to the rest of the environment. -/
theorem lookup_tail_eq {context : Ch.Syntax.Core.Ctx} {bound ty : Ch.Syntax.Type.Ty}
    (v : Ch.Syntax.Core.Var context ty)
    (input : (Ch.Meaning.Space.Types.environment (bound :: context)).Carrier) :
    Ch.Meaning.Space.Types.lookup
        (Ch.Syntax.Core.Var.tail v : Ch.Syntax.Core.Var (bound :: context) ty) input =
      Ch.Meaning.Space.Types.lookup v input.2 :=
  rfl

/-- Natural literal phrase evaluation everywhere. -/
theorem nat_literal_eq {context : Ch.Syntax.Core.Ctx} (value : Nat)
    (safe : Ch.Meaning.Safe
      (Ch.Syntax.Core.Phrase.literal (context := context) .nat value) Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    (Ch.Meaning.Safe.Meaning.meaning
        (Ch.Syntax.Core.Phrase.literal (context := context) .nat value) safe input : Nat) =
      value :=
  Ch.Meaning.Safe.Rules.literal_apply .nat value safe input

/-- Natural addition phrase evaluation everywhere. -/
theorem natAdd_eq {context : Ch.Syntax.Core.Ctx}
    (a b : Ch.Syntax.Core.Phrase context (.val .nat))
    (safe : Ch.Meaning.Safe (.binary .natAdd a b) Probability.Measure.Set.univ)
    (aSafe : Ch.Meaning.Safe a Probability.Measure.Set.univ)
    (bSafe : Ch.Meaning.Safe b Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    Ch.Meaning.Safe.Meaning.meaning (.binary .natAdd a b) safe input =
      @HAdd.hAdd Nat Nat Nat instHAdd
        (Ch.Meaning.Safe.Meaning.meaning a aSafe input)
        (Ch.Meaning.Safe.Meaning.meaning b bSafe input) :=
  Ch.Meaning.Safe.Values.binary_apply .natAdd a b safe aSafe bSafe input

/-- Natural subtraction phrase evaluation everywhere. -/
theorem natSub_eq {context : Ch.Syntax.Core.Ctx}
    (a b : Ch.Syntax.Core.Phrase context (.val .nat))
    (safe : Ch.Meaning.Safe (.binary .natSub a b) Probability.Measure.Set.univ)
    (aSafe : Ch.Meaning.Safe a Probability.Measure.Set.univ)
    (bSafe : Ch.Meaning.Safe b Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    Ch.Meaning.Safe.Meaning.meaning (.binary .natSub a b) safe input =
      @HSub.hSub Nat Nat Nat instHSub
        (Ch.Meaning.Safe.Meaning.meaning a aSafe input)
        (Ch.Meaning.Safe.Meaning.meaning b bSafe input) :=
  Ch.Meaning.Safe.Values.binary_apply .natSub a b safe aSafe bSafe input

/-- Natural multiplication phrase evaluation everywhere. -/
theorem natMul_eq {context : Ch.Syntax.Core.Ctx}
    (a b : Ch.Syntax.Core.Phrase context (.val .nat))
    (safe : Ch.Meaning.Safe (.binary .natMul a b) Probability.Measure.Set.univ)
    (aSafe : Ch.Meaning.Safe a Probability.Measure.Set.univ)
    (bSafe : Ch.Meaning.Safe b Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    Ch.Meaning.Safe.Meaning.meaning (.binary .natMul a b) safe input =
      @HMul.hMul Nat Nat Nat instHMul
        (Ch.Meaning.Safe.Meaning.meaning a aSafe input)
        (Ch.Meaning.Safe.Meaning.meaning b bSafe input) :=
  Ch.Meaning.Safe.Values.binary_apply .natMul a b safe aSafe bSafe input

/-- Pure structural beta-reduction of lambdas and `Prod.fst`/`Prod.snd`/`Subtype.val`
on explicit constructors, skipping type and proof arguments of `Subtype.mk`, `Prod.mk`,
`Eq`, and `Prod.Lex` so large `Safe.Region` terms are never traversed. -/
partial def reduceProjOnly (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``Subtype.val 3 then
    let args := e.getAppArgs
    let inner := reduceProjOnly args[2]!
    let c := inner.consumeMData
    if c.isAppOfArity ``Subtype.mk 4 then c.getAppArgs[2]!
    else mkApp3 e.getAppFn args[0]! args[1]! inner
  else if e.isAppOfArity ``Prod.fst 3 then
    let args := e.getAppArgs
    let inner := reduceProjOnly args[2]!
    let c := inner.consumeMData
    if c.isAppOfArity ``Prod.mk 4 then c.getAppArgs[2]!
    else mkApp3 e.getAppFn args[0]! args[1]! inner
  else if e.isAppOfArity ``Prod.snd 3 then
    let args := e.getAppArgs
    let inner := reduceProjOnly args[2]!
    let c := inner.consumeMData
    if c.isAppOfArity ``Prod.mk 4 then c.getAppArgs[3]!
    else mkApp3 e.getAppFn args[0]! args[1]! inner
  else if e.isAppOfArity ``Subtype.mk 4 then
    let args := e.getAppArgs
    mkApp4 e.getAppFn args[0]! args[1]! (reduceProjOnly args[2]!) args[3]!
  else if e.isAppOfArity ``Prod.mk 4 then
    let args := e.getAppArgs
    mkApp4 e.getAppFn args[0]! args[1]! (reduceProjOnly args[2]!) (reduceProjOnly args[3]!)
  else if e.isAppOfArity ``Eq 3 then
    let args := e.getAppArgs
    mkApp3 e.getAppFn args[0]! (reduceProjOnly args[1]!) (reduceProjOnly args[2]!)
  else if e.isAppOfArity ``Prod.Lex 6 then
    let args := e.getAppArgs
    mkApp6 e.getAppFn args[0]! args[1]! args[2]! args[3]! (reduceProjOnly args[4]!) (reduceProjOnly args[5]!)
  else if e.isAppOf ``Ch.Meaning.Safe.Meaning.meaning || e.isAppOf ``Ch.Meaning.Safe.meaningOn then
    e
  else if (e.isAppOf ``Sum.inl || e.isAppOf ``Sum.inr || e.isAppOf ``Probability.Tree.depth) && e.getAppNumArgs >= 1 then
    mkApp e.appFn! (reduceProjOnly e.appArg!)
  else if e.isAppOfArity ``LT.lt 4 then
    let args := e.getAppArgs
    mkApp4 e.getAppFn args[0]! args[1]! (reduceProjOnly args[2]!) (reduceProjOnly args[3]!)
  else
    match e with
    | .proj ``Prod 0 s =>
        let s' := reduceProjOnly s
        let c := s'.consumeMData
        if c.isAppOfArity ``Prod.mk 4 then c.getAppArgs[2]! else .proj ``Prod 0 s'
    | .proj ``Prod 1 s =>
        let s' := reduceProjOnly s
        let c := s'.consumeMData
        if c.isAppOfArity ``Prod.mk 4 then c.getAppArgs[3]! else .proj ``Prod 1 s'
    | .proj ``Subtype 0 s =>
        let s' := reduceProjOnly s
        let c := s'.consumeMData
        if c.isAppOfArity ``Subtype.mk 4 then c.getAppArgs[2]! else .proj ``Subtype 0 s'
    | .app fn arg =>
        let fn' := reduceProjOnly fn
        let arg' := reduceProjOnly arg
        if fn'.consumeMData.isLambda then reduceProjOnly (mkApp fn' arg').headBeta
        else mkApp fn' arg'
    | .proj n i s => .proj n i (reduceProjOnly s)
    | _ => e

/-- Apply `reduceProjOnly` to a single local hypothesis when it changes its type. -/
def reduceHypProjs (goal : MVarId) (fvarId : FVarId) : MetaM MVarId := goal.withContext do
  let ty ← instantiateMVars (← fvarId.getType)
  let ty' := reduceProjOnly ty
  if ty' != ty then goal.replaceLocalDeclDefEq fvarId ty' else return goal

/-- Apply `reduceProjOnly` to the goal target and all `Prop`-typed local hypotheses
(skipping data binders like `point` whose types carry large `Safe.Region` terms). -/
def reduceGoalProjs (goal : MVarId) : MetaM MVarId := goal.withContext do
  let mut g := goal
  let target ← instantiateMVars (← g.getType)
  let target' := reduceProjOnly target
  if target' != target then g ← g.replaceTargetDefEq target'
  for ldecl in ← g.withContext getLCtx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if !(← isProp ty) then continue
    let ty' := reduceProjOnly ty
    if ty' != ty then g ← g.replaceLocalDeclDefEq ldecl.fvarId ty'
  return g

/-- Reduce `Space.Types.lookup v input` to a chain of `Prod.snd`/`Prod.fst` projections. -/
partial def reduceLookup (v input : Expr) : MetaM (Option Expr) := do
  let v ← whnfD v
  match v.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Var.head =>
      try return some (← mkAppM ``lookup_head_eq #[input])
      catch _ => return none
  | some ``Ch.Syntax.Core.Var.tail =>
      let inner := v.appArg!
      try
        let step1 ← mkAppM ``lookup_tail_eq #[inner, input]
        let input2 ← mkAppM ``Prod.snd #[input]
        let some step2 ← reduceLookup inner input2 | return none
        return some (← mkEqTrans step1 step2)
      catch _ => return none
  | _ => return none

/-- Direct proof-term evaluator for variables, projections, pairs, `Nat` constants,
and `Nat` arithmetic against an environment `input`, avoiding `Meta.simp` inside
`readDiscriminator`. On pairs, either component may stay symbolic if the other reduces. -/
partial def quickEvalProof? (phrase safe univ input : Expr) : MetaM (Option Expr) := do
  let p := (← whnfD phrase).consumeMData
  match p.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Phrase.var =>
      let v := p.appArg!
      try
        let h1 ← mkAppM ``Ch.Meaning.Safe.Values.var_apply #[v, safe, input]
        let some h2 ← reduceLookup v input | return none
        return some (← mkEqTrans h1 h2)
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.projectFirst =>
      let child := p.appArg!
      try
        let childSafe ← mkAppM ``Ch.Meaning.Safe.projectFirst_child #[safe]
        let h1 ← mkAppM ``Ch.Meaning.Safe.Rules.projectFirst_apply #[child, safe, childSafe, input]
        let some h2 ← quickEvalProof? child childSafe univ input | return none
        let fstFn := (← inferType h1).appArg!.appFn!
        return some (← mkEqTrans h1 (← mkCongrArg fstFn h2))
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.projectSecond =>
      let child := p.appArg!
      try
        let childSafe ← mkAppM ``Ch.Meaning.Safe.projectSecond_child #[safe]
        let h1 ← mkAppM ``Ch.Meaning.Safe.Rules.projectSecond_apply #[child, safe, childSafe, input]
        let some h2 ← quickEvalProof? child childSafe univ input | return none
        let sndFn := (← inferType h1).appArg!.appFn!
        return some (← mkEqTrans h1 (← mkCongrArg sndFn h2))
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.pair =>
      let args := p.getAppArgs
      let a := args[args.size - 2]!
      let b := args.back!
      try
        let aSafe ← mkAppM ``Ch.Meaning.Safe.pair_first #[safe]
        let bSafe ← mkAppM ``Ch.Meaning.Safe.pair_second #[safe]
        let h1 ← mkAppM ``Ch.Meaning.Safe.Rules.pair_apply #[a, b, safe, aSafe, bSafe, input]
        let hA? ← quickEvalProof? a aSafe univ input
        let hB? ← quickEvalProof? b bSafe univ input
        if hA?.isNone && hB?.isNone then return none
        let rhsPair := (← inferType h1).appArg!
        let mkFn := rhsPair.appFn!.appFn!
        let hA ← match hA? with
          | some h => pure h
          | none => mkEqRefl rhsPair.appFn!.appArg!
        let hB ← match hB? with
          | some h => pure h
          | none => mkEqRefl rhsPair.appArg!
        return some (← mkEqTrans h1 (← mkCongr (← mkCongrArg mkFn hA) hB))
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.binary =>
      let args := p.getAppArgs
      if args.size < 3 then return none
      let opName := args[args.size - 3]!.consumeMData.getAppFn.constName?
      let lemma? := match opName with
        | some ``Ch.Syntax.Core.BinaryOp.natAdd => some ``natAdd_eq
        | some ``Ch.Syntax.Core.BinaryOp.natSub => some ``natSub_eq
        | some ``Ch.Syntax.Core.BinaryOp.natMul => some ``natMul_eq
        | _ => none
      let some lemmaName := lemma? | return none
      let a := args[args.size - 2]!
      let b := args.back!
      try
        let aSafe ← mkAppM ``Ch.Meaning.Safe.binary_left #[safe]
        let bSafe ← mkAppM ``Ch.Meaning.Safe.binary_right #[safe]
        let h1 ← mkAppM lemmaName #[a, b, safe, aSafe, bSafe, input]
        let some hA ← quickEvalProof? a aSafe univ input | return none
        let some hB ← quickEvalProof? b bSafe univ input | return none
        let opFn := (← inferType h1).appArg!.appFn!.appFn!
        return some (← mkEqTrans h1 (← mkCongr (← mkCongrArg opFn hA) hB))
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.nat =>
      try return some (← mkAppM ``Ch.Meaning.Safe.Rules.nat_apply #[p.appArg!, safe, input])
      catch _ => return none
  | some ``Ch.Syntax.Core.Phrase.literal =>
      let args := p.getAppArgs
      if args.size >= 2 && args[args.size - 2]!.consumeMData.isAppOf ``Ch.Syntax.Core.LiteralForm.nat then
        try return some (← mkAppM ``nat_literal_eq #[args.back!, safe, input])
        catch _ => return none
      return none
  | _ => return none

def readDiscriminator (frame : Frame) (scrutinee region : Expr) (readings : Option (IO.Ref Readings)) :
    TacticM (Expr × Expr) := do
  let scrutinee ← instantiateMVars scrutinee
  if let some cache := readings then
    if let some pair := (← cache.get).discriminators.find? ⟨scrutinee⟩ then return pair
  let domain := (← whnf (← inferType region)).bindingDomain!
  let univ ← mkAppOptM ``Probability.Measure.Set.univ #[some domain]
  let safe ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``Ch.Meaning.Safe #[scrutinee, univ])
  closeSafe frame safe
  let safe ← instantiateMVars safe
  let meaning ← mkAppM ``Ch.Meaning.Safe.Meaning.meaning #[scrutinee, safe]
  let proof ← withLocalDeclD `input domain fun input => do
    if let some fastPrf ← quickEvalProof? scrutinee safe univ input then
      return ← mkLambdaFVars #[input] fastPrf
    let lhs ← mkAppM ``Probability.QuasiBorel.Hom.apply #[meaning, input]
    let config ← mkSimpContext (← `(tactic| simp (disch := safe) only [meaning_simps,
      lookup_head_eq, lookup_tail_eq]))
      (eraseLocal := false)
    let (simplified, _) ← config.dischargeWrapper.with fun discharger =>
      Meta.simp lhs config.ctx config.simprocs discharger
    mkLambdaFVars #[input] (← instantiateMVars (← simplified.getProof' lhs))
  if let some cache := readings then
    if !scrutinee.hasMVar && !scrutinee.hasFVar && !proof.hasMVar && !safe.hasMVar &&
        !proof.hasFVar && !safe.hasFVar then
      cache.modify fun state =>
        { state with discriminators := state.discriminators.insert ⟨scrutinee⟩ (safe, proof) }
  return (safe, proof)

def applyDiscriminator (scrutinee globalSafe regionSafe simplified : Expr) : TacticM Unit :=
    withMainContext do
  let goal ← getMainGoal
  let some (_, left, right) := (← whnfR (← instantiateMVars (← goal.getType))).eq?
    | throwError "expected an equation of meanings"
  unless left.isAppOf ``Sum.isLeft do throwError "expected a sum discriminator"
  let point := left.appArg!.appArg!
  let coherent ← mkAppM ``Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning
    #[scrutinee, globalSafe, regionSafe, point]
  let env ← mkAppM ``Subtype.val #[point]
  let reduced ← mkEqTrans coherent (mkApp simplified env).headBeta
  let atPoint ← mkCongrArg left.appFn! reduced
  let next ← mkFreshExprSyntheticOpaqueMVar (← mkEq (← inferType atPoint).appArg! right)
  goal.assign (← mkEqTrans atPoint next)
  replaceMainGoal [next.mvarId!]

def sortedDirection (frame : Frame) (target scrutinee : Expr) (readings : Option (IO.Ref Readings)) :
    TacticM (Bool × Expr × Expr) := do
  let args := target.getAppArgs
  let region := args[args.size - 6]!
  let pins := args[args.size - 5]!
  let (globalSafe, simplified) ← readDiscriminator frame scrutinee region readings
  let safe ← mkAppOptM ``Ch.Meaning.Safe.of_univ #[none, none, some scrutinee, some region, some globalSafe]
  let meaning ← mkAppM ``Ch.Meaning.Safe.meaningOn #[scrutinee, region, safe]
  let domain := (← whnfR (← inferType pins)).bindingDomain!
  try
    let (side, fact) ← withLocalDeclD `point domain fun point => do
      let pinType := (mkApp pins point).headBeta
      withLocalDeclD `pinned pinType fun pinned => do
        let lane := pinExpr pinned frame none
        let laneEq ← mkAppM ``Ch.Meaning.Fix.Generator.Sorts.lane_eq #[lane]
        let laneEqType ← whnf (← inferType laneEq)
        let some (_, statePat, sortVal) := laneEqType.eq?
          | throwError "expected lane equality"
        let coherent ← mkAppM ``Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning
          #[scrutinee, globalSafe, safe, point]
        let env ← mkAppM ``Subtype.val #[point]
        let lhsEq ← mkEqTrans coherent (mkApp simplified env).headBeta
        let sumTerm ← mkAppM ``Probability.QuasiBorel.Hom.apply #[meaning, point]
        let isLeftFn := (← mkAppM ``Sum.isLeft #[sumTerm]).appFn!
        let baseEq ← mkCongrArg isLeftFn lhsEq
        let rhsExpr := (← inferType baseEq).appArg!
        let abstracted ← Core.Tactic.Abstraction.abstract rhsExpr statePat
        let (rwProof, evalExpr) ← if abstracted.hasLooseBVars then
            let fn := Expr.lam `lane (← inferType statePat) abstracted .default
            let instantiated := (abstracted.instantiate1 sortVal).headBeta
            pure (← mkCongrArg fn laneEq, instantiated)
          else
            pure (← mkEqRefl rhsExpr, rhsExpr)
        let sideExpr ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) evalExpr)
        unless sideExpr.isConstOf ``Bool.true || sideExpr.isConstOf ``Bool.false do
          throwError "no strict certificate: the sort does not determine the split in {frame.named}"
        let side := sideExpr.isConstOf ``Bool.true
        let fullEq ← mkEqTrans (← mkEqTrans baseEq rwProof) (← mkEqRefl (toExpr side))
        return (side, ← mkLambdaFVars #[point, pinned] fullEq)
    return (side, fact, safe)
  catch error =>
    if error.isInterrupt || error.isMaxHeartbeat then throw error
    let tag ← mkFreshExprSyntheticOpaqueMVar (mkConst ``Bool)
    let statement ← withLocalDeclD `point domain fun point => do
      let sum ← mkAppM ``Probability.QuasiBorel.Hom.apply #[meaning, point]
      let side ← mkAppM ``Sum.isLeft #[sum]
      mkForallFVars #[point] (← mkArrow (mkApp pins point) (← mkEq side tag))
    let fact ← mkFreshExprSyntheticOpaqueMVar statement
    let path ← liftMacroM (pinPath (mkIdent `pinned) frame none)
    discharge fact.mvarId! (do
      evalTactic (← `(tactic| (
        intro $(mkIdent `point):ident $(mkIdent `pinned):ident
        have $(mkIdent `lane):ident := $path)))
      applyDiscriminator scrutinee globalSafe safe simplified
      evalTactic (← `(tactic| rw [Ch.Meaning.Fix.Generator.Sorts.lane_eq $(mkIdent `lane)] <;> rfl)))
      m!"no strict certificate: {frame.named} has a split on its state that the state's sort does not decide"
    let value ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars tag))
    unless value.isConstOf ``Bool.true || value.isConstOf ``Bool.false do
      throwError "no strict certificate: the sort does not determine the split in {frame.named}"
    return (value.isConstOf ``Bool.true, ← instantiateMVars fact, safe)

/-- Peel a `Fin n` constructor index into concrete natural branches `0, ..., n - 1`. -/
partial def splitFinIndex (valId : FVarId) (ltProof : Expr) (bound : Nat) (goal : MVarId) :
    TacticM (List MVarId) := do
  match bound with
  | 0 =>
      goal.withContext do
        let target ← goal.getType
        let notLt ← mkAppM ``Nat.not_lt_zero #[mkFVar valId]
        let proof ← mkAppOptM ``absurd #[none, some target, some ltProof, some notLt]
        goal.assignChecked proof
      return []
  | k + 1 =>
      let subgoals ← goal.cases valId
      let mut result := []
      for sub in subgoals do
        if sub.ctorName == ``Nat.zero then
          result := result ++ [sub.mvarId]
        else
          let some newVal := sub.fields.findSome? (fun e => match e with | .fvar id => some id | _ => none)
            | throwError "expected Nat.succ predecessor fvar"
          let nextLt ← sub.mvarId.withContext do
            let substLt := sub.subst.apply ltProof
            mkAppM ``Nat.lt_of_succ_lt_succ #[substLt]
          result := result ++ (← splitFinIndex newVal nextLt k sub.mvarId)
      return result

/-- Extract the tree argument from a `Space.Data.unroll` application. -/
def unrollTreeArg? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if let .app fn arg := e then
    let fn := fn.consumeMData
    if let .proj ``Probability.QuasiBorel.Hom 0 hom := fn then
      if hom.consumeMData.isAppOf ``Ch.Meaning.Space.Data.unroll then some arg else none
    else if (e.isAppOf ``Probability.QuasiBorel.Hom.apply ||
        e.isAppOf ``Probability.QuasiBorel.Hom.toFun) && e.getAppNumArgs >= 5 then
      let args := e.getAppArgs
      if args[args.size - 2]!.consumeMData.isAppOf ``Ch.Meaning.Space.Data.unroll then
        some args[args.size - 1]!
      else none
    else none
  else none

/-- Recursively reduce `Prod.mk` layers of a `Data.unroll` payload (unfolding
`Ty.closePartHom` and `Ty.childrenOfHom` to concrete `(field, children 0, ...)` tuples). -/
partial def whnfTuple (e : Expr) : MetaM Expr := do
  let e' ← whnf e
  if e'.isAppOfArity ``Prod.mk 4 then
    let args := e'.getAppArgs
    let a ← whnfTuple args[2]!
    let b ← whnfTuple args[3]!
    return mkApp4 e'.getAppFn args[0]! args[1]! a b
  return e'

/-- Collect distinct `Probability.Tree.node` applications appearing in `e`. -/
partial def collectTreeNodes (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  let acc := if e.isAppOf ``Probability.Tree.node && e.getAppNumArgs >= 3 && !acc.contains e then
      acc.push e
    else acc
  match e with
  | .app fn arg => collectTreeNodes arg (collectTreeNodes fn acc)
  | .lam _ ty body _ | .forallE _ ty body _ => collectTreeNodes body (collectTreeNodes ty acc)
  | .letE _ ty val body _ => collectTreeNodes body (collectTreeNodes val (collectTreeNodes ty acc))
  | .proj _ _ struct => collectTreeNodes struct acc
  | _ => acc

/-- Collect distinct arguments `arg` where `fn arg` appears in `e`. -/
partial def collectAppsOf (fn : Expr) (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  let acc := match e with
    | .app f arg =>
        if f.consumeMData == fn && !acc.contains arg then acc.push arg else acc
    | _ => acc
  match e with
  | .app f arg => collectAppsOf fn arg (collectAppsOf fn f acc)
  | .lam _ ty body _ | .forallE _ ty body _ => collectAppsOf fn body (collectAppsOf fn ty acc)
  | .letE _ ty val body _ =>
      collectAppsOf fn body (collectAppsOf fn val (collectAppsOf fn ty acc))
  | .proj _ _ struct => collectAppsOf fn struct acc
  | _ => acc

/-- Rewrite a `meaningOn` application inside an equality hypothesis (on the left if `onLeft`,
otherwise on the right) using a cached `(scrutinee, globalSafe, simplified)` discriminator proof.
When `isUnroll` is true, `scrutinee` is the child inside `Phrase.unroll` and `unrollOn_apply`
is composed first. -/
def rewriteEqWithDisc (goal : MVarId) (hypName : Name) (scrutinee globalSafe simplified : Expr)
    (onLeft : Bool) (isUnroll : Bool := false) : MetaM (Option MVarId) := goal.withContext do
  let some ldecl := (← getLCtx).findFromUserName? hypName | return none
  let ty ← instantiateMVars ldecl.type
  let some (_, lhs, rhs) := ty.eq? | return none
  let side := (if onLeft then lhs else rhs).consumeMData
  let .app fn outer := side | return none
  let fn := fn.consumeMData
  let meaningOnExpr ← match fn with
    | .proj ``Probability.QuasiBorel.Hom 0 m => pure m.consumeMData
    | _ =>
        if fn.isAppOf ``Probability.QuasiBorel.Hom.apply ||
            fn.isAppOf ``Probability.QuasiBorel.Hom.toFun then
          pure fn.appArg!.consumeMData
        else return none
  unless meaningOnExpr.isAppOf ``Ch.Meaning.Safe.meaningOn do return none
  let regionSafe := meaningOnExpr.appArg!
  let reduced ← if isUnroll then
      let childSafe ← mkAppM ``Ch.Meaning.Safe.unroll_child #[regionSafe]
      let step1 ← mkAppM ``Ch.Meaning.Safe.unrollOn_apply #[scrutinee, regionSafe, childSafe, outer]
      let step2 ← mkAppM ``Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning
        #[scrutinee, globalSafe, childSafe, outer]
      let env ← mkAppM ``Subtype.val #[outer]
      let childReduced ← mkEqTrans step2 (mkApp simplified env).headBeta
      let unrollFn := (← inferType step1).appArg!.appFn!
      mkEqTrans step1 (← mkCongrArg unrollFn childReduced)
    else
      let coherent ← mkAppM ``Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning
        #[scrutinee, globalSafe, regionSafe, outer]
      let env ← mkAppM ``Subtype.val #[outer]
      mkEqTrans coherent (mkApp simplified env).headBeta
  let newExpr := (← inferType reduced).appArg!
  let (newTy, newProof) ← if onLeft then
      pure (← mkEq newExpr rhs, ← mkEqTrans (← mkEqSymm reduced) (mkFVar ldecl.fvarId))
    else
      pure (← mkEq lhs newExpr, ← mkEqTrans (mkFVar ldecl.fvarId) reduced)
  let (_, g1) ← (← goal.assert hypName newTy newProof).intro1P
  let g2 ← try g1.clear ldecl.fvarId catch _ => pure g1
  return some g2

/-- Unpack `Space.Data.unroll fields sort tree = Sum.inl/inr ...` hypotheses in the
local context, splitting the tree node and constructor index and introducing
`Probability.Tree.depth_child_lt` bounds for every child of the matching constructor. -/
partial def unpackUnrolls (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  let mut unrollHyp? : Option (FVarId × Expr) := none
  let lctx0 ← getLCtx
  for ldecl in lctx0 do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if let some tree := unrollTreeArg? lhs then
        if unrollHyp?.isNone then unrollHyp? := some (ldecl.fvarId, tree)
      else if rhs.consumeMData.isAppOf ``Sum.inl || rhs.consumeMData.isAppOf ``Sum.inr then
        let mut gAcc := goal
        let mut rewrote := false
        let lctx ← gAcc.withContext getLCtx
        for ld in lctx do
          if ld.isImplementationDetail || ld.fvarId == ldecl.fvarId then continue
          let oty ← instantiateMVars ld.type
          if let some (_, _, orhs) := oty.eq? then
            if orhs.consumeMData.isAppOf ``Sum.inl || orhs.consumeMData.isAppOf ``Sum.inr then
              try
                let r ← gAcc.withContext do gAcc.rewrite oty (mkFVar ldecl.fvarId)
                gAcc := (← gAcc.replaceLocalDecl ld.fvarId r.eNew r.eqProof).mvarId
                rewrote := true
              catch _ => pure ()
        if rewrote then
          gAcc ← try gAcc.clear ldecl.fvarId catch _ => pure gAcc
          return ← unpackUnrolls gAcc
  let some (hypId, treeExpr) := unrollHyp? | return [goal]
  let hypName ← hypId.getUserName
  let treeName ← mkFreshUserName `rankedTree
  let generalized ← if treeExpr.isFVar then pure (treeExpr.fvarId!, goal)
    else do
      let fastGen? ← try
          let mut propFVars : Array FVarId := #[]
          for ld in ← getLCtx do
            if ld.isImplementationDetail then continue
            let lty ← instantiateMVars ld.type
            if ← isProp lty then propFVars := propFVars.push ld.fvarId
          let (reverted, gRev) ← goal.revert propFVars (preserveOrder := true)
          gRev.withContext do
            let revTy ← instantiateMVars (← gRev.getType)
            let treeTy ← inferType treeExpr
            let abs ← Core.Tactic.Abstraction.abstract revTy treeExpr
            unless abs.hasLooseBVars do return none
            let forallTy := Expr.forallE treeName treeTy abs .default
            let newGoal ← mkFreshExprSyntheticOpaqueMVar forallTy
            gRev.assignChecked (mkApp newGoal treeExpr)
            let (fv, g1) ← newGoal.mvarId!.intro1P
            let (_, g2) ← g1.introNP reverted.size
            pure (some (fv, g2))
        catch _ => pure none
      if let some pair := fastGen? then pure pair
      else do
        let treeStx ← Term.exprToSyntax treeExpr
        let treeIdent := mkIdent treeName
        let [g'] ← Tactic.run goal (evalTactic (← `(tactic| generalize $treeStx = $treeIdent:ident at *)))
          | throwError "generalize did not leave one goal"
        let some decl ← g'.withContext do return (← getLCtx).findFromUserName? treeName
          | throwError "generalize did not introduce tree variable"
        pure (decl.fvarId, g')
  let (treeFVar, g1) := generalized
  let subgoals ← g1.cases treeFVar
  let mut out := []
  for sub in subgoals do
    let gNode := sub.mvarId
    let some (ctorFVar, ctorCount) ← gNode.withContext do
        let mut found : Option (FVarId × Nat) := none
        for f in sub.fields do
          if let .fvar id := f then
            let fTy ← whnfD (← inferType f)
            if fTy.isAppOfArity ``Fin 1 then
              if let some n := (← whnfD fTy.appArg!).rawNatLit? then
                found := some (id, n)
                break
        pure found
      | throwError "expected Fin constructor index in Tree.node"
    let finSubs ← gNode.cases ctorFVar
    for finSub in finSubs do
      let fvars := finSub.fields.filterMap (fun e => match e with | .fvar id => some id | _ => none)
      unless fvars.size >= 2 do throwError "expected Fin val and isLt fvars"
      let valId := fvars[0]!
      let ltId := fvars[1]!
      let finGoal ← finSub.mvarId.withContext do
        finSub.mvarId.replaceLocalDeclDefEq ltId (← mkLt (mkFVar valId) (toExpr ctorCount))
      let branches ← splitFinIndex valId (mkFVar ltId) ctorCount finGoal
      for branch in branches do
        let branchGoals ← Tactic.run branch (do
          let rec peelSum (cur : MVarId) (curHypName : Name) : TacticM (List (MVarId × Name)) :=
            cur.withContext do
              let some ldecl := (← getLCtx).findFromUserName? curHypName | return [(cur, curHypName)]
              let ty ← instantiateMVars ldecl.type
              let some (_, lhs, rhs) := ty.eq? | return [(cur, curHypName)]
              let l := (← whnf lhs).consumeMData
              let r := rhs.consumeMData
              let cur ← cur.replaceLocalDeclDefEq ldecl.fvarId (← mkEq l r)
              if (l.isAppOf ``Sum.inl || l.isAppOf ``Sum.inr) &&
                  (r.isAppOf ``Sum.inl || r.isAppOf ``Sum.inr) then
                if l.getAppFn.constName? != r.getAppFn.constName? then
                  let _ ← cur.cases ldecl.fvarId
                  return []
                let nextName ← mkFreshUserName `unrollEq
                match ← Lean.Meta.injection cur ldecl.fvarId [nextName] with
                | .solved => return []
                | .subgoal nextGoal newFVars _ =>
                    let nextGoal := (← try nextGoal.clear ldecl.fvarId catch _ => pure nextGoal)
                    let actualName ← nextGoal.withContext do
                      if let some fv := newFVars[0]? then fv.getUserName else pure nextName
                    peelSum nextGoal actualName
              else
                return [(cur, curHypName)]
          let mainG ← getMainGoal
          let peeled ← peelSum mainG hypName
          let mut finalGs := []
          for (pg, eqName) in peeled do
            let pg' ← pg.withContext do
              let mut curG := pg
              if let some eqDecl := (← getLCtx).findFromUserName? eqName then
                let eqTy ← instantiateMVars eqDecl.type
                if let some (_, elhs, erhs) := eqTy.eq? then
                  let tupleLhs ← whnfTuple elhs
                  curG ← curG.replaceLocalDeclDefEq eqDecl.fvarId (← mkEq tupleLhs erhs)
                let eqId := eqDecl.fvarId
                let afterRw ← Tactic.run curG (do
                  let cur ← getMainGoal
                  let target ← cur.withContext do instantiateMVars (← cur.getType)
                  let mut nextG ← try
                      let rwRes ← cur.rewrite target (mkFVar eqId) (symm := true)
                      cur.replaceTargetEq rwRes.eNew rwRes.eqProof
                    catch _ => pure cur
                  nextG ← nextG.withContext do
                    let mut gAcc := nextG
                    for ld in ← getLCtx do
                      if ld.isImplementationDetail || ld.fvarId == eqId then continue
                      let lty ← instantiateMVars ld.type
                      if !(← isProp lty) then continue
                      try
                        let r ← gAcc.rewrite lty (mkFVar eqId) (symm := true)
                        gAcc := (← gAcc.replaceLocalDecl ld.fvarId r.eNew r.eqProof).mvarId
                      catch _ => pure ()
                    pure gAcc
                  nextG ← try nextG.clear eqId catch _ => pure nextG
                  nextG ← reduceGoalProjs nextG
                  setGoals [nextG])
                if let [gNext] := afterRw then curG := gNext
              curG.withContext do
                let mut cur := curG
                let gTy ← instantiateMVars (← cur.getType)
                let nodes := collectTreeNodes gTy
                for nodeExpr in nodes do
                  let nArgs := nodeExpr.getAppArgs
                  if nArgs.size >= 7 then
                    let ctorExpr := nArgs[nArgs.size - 3]!
                    let fldExpr := nArgs[nArgs.size - 2]!
                    let chExpr := nArgs[nArgs.size - 1]!
                    let mut idxs := collectAppsOf chExpr gTy
                    if idxs.isEmpty then
                      let chTy ← whnfD (← inferType chExpr)
                      let arity ← match chTy with
                        | .forallE _ dom _ _ =>
                            let dom' ← whnfD dom
                            if dom'.isAppOfArity ``Fin 1 then
                              pure ((← whnfD dom'.appArg!).rawNatLit?.getD 0)
                            else pure 0
                        | _ => pure 0
                      for j in [0:arity] do
                        idxs := idxs.push (← finLiteral arity j)
                    for idxExpr in idxs do
                      let depthProof ← mkAppOptM ``Probability.Tree.depth_child_lt
                        #[some nArgs[0]!, some nArgs[1]!, some nArgs[2]!, some nArgs[3]!,
                          some ctorExpr, some fldExpr, some chExpr, some idxExpr]
                      let depthTy ← inferType depthProof
                      let hName ← mkFreshUserName `childDepth
                      let (_, cur') ← (← cur.assert hName depthTy depthProof).intro1P
                      cur := cur'
                pure cur
            finalGs := finalGs ++ [pg']
          setGoals finalGs)
        for bg in branchGoals do
          out := out ++ (← unpackUnrolls bg)
  return out

/-- Would an equality for this `let` binding help prove a rank bound? We keep
variables, projections, pairs, natural numbers and natural number arithmetic.
`omega` and `unpackUnrolls` cannot use real or opaque expressions here. -/
partial def isPinWorthyLet (e : Expr) : Bool :=
  let e := e.consumeMData
  match e.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Phrase.var
  | some ``Ch.Syntax.Core.Phrase.nat
  | some ``Ch.Syntax.Core.Phrase.literal => true
  | some ``Ch.Syntax.Core.Phrase.projectFirst
  | some ``Ch.Syntax.Core.Phrase.projectSecond => isPinWorthyLet e.appArg!
  | some ``Ch.Syntax.Core.Phrase.pair =>
      let args := e.getAppArgs
      args.size >= 2 && isPinWorthyLet args[args.size - 2]! && isPinWorthyLet args[args.size - 1]!
  | some ``Ch.Syntax.Core.Phrase.binary =>
      let args := e.getAppArgs
      args.size >= 3 &&
        (let op := args[args.size - 3]!.consumeMData.getAppFn.constName?
         op == some ``Ch.Syntax.Core.BinaryOp.natAdd ||
         op == some ``Ch.Syntax.Core.BinaryOp.natSub ||
         op == some ``Ch.Syntax.Core.BinaryOp.natMul) &&
        isPinWorthyLet args[args.size - 2]! && isPinWorthyLet args[args.size - 1]!
  | _ => false

/-- Close an atomic `Nat.lt` or lexicographic `Prod.Lex` rank-decrease goal. -/
partial def solveRankOrder (goal : MVarId) : TacticM Unit := goal.withContext do
  let target ← whnfR (← instantiateMVars (← goal.getType))
  if target.isAppOf ``Prod.Lex then
    let args := target.getAppArgs
    let lhs := args[args.size - 2]!
    let rhs := args[args.size - 1]!
    let l1 ← whnfR (← mkAppM ``Prod.fst #[lhs])
    let r1 ← whnfR (← mkAppM ``Prod.fst #[rhs])
    let sameLeft ← isDefEq l1 r1
    let mut leftErr? : Option MessageData := none
    if !sameLeft then
      let saved ← saveState
      try
        let gs ← goal.apply (← mkConstWithFreshMVarLevels ``Prod.Lex.left)
        for g in gs do solveRankOrder g
        return
      catch err =>
        leftErr? := some err.toMessageData
        saved.restore
    let eqSolved? ← if sameLeft then pure (some (← mkEqRefl l1))
      else do
        let eqGoal ← mkFreshExprSyntheticOpaqueMVar (← mkEq l1 r1)
        try
          let rest ← Tactic.run eqGoal.mvarId! (evalTactic (← `(tactic| (
            first | rfl | omega))))
          if rest.isEmpty then pure (some (← instantiateMVars eqGoal)) else pure none
        catch _ => pure none
    let some eqProof := eqSolved?
      | throwError "Prod.Lex failed (left: {leftErr?.getD m!"skipped"}; right: cannot prove {l1} = {r1})"
    let rightGs ← if sameLeft then
        goal.apply (← mkConstWithFreshMVarLevels ``Prod.Lex.right)
      else do
        let eqName ← mkFreshUserName `lexEq
        let (_, g1) ← (← goal.assert eqName (← inferType eqProof) eqProof).intro1P
        let eqIdent := mkIdent eqName
        Tactic.run g1 (evalTactic (← `(tactic| (
          dsimp only [Prod.fst, Prod.snd, Subtype.val] at $eqIdent:ident ⊢
          try rw [$eqIdent:ident]
          apply Prod.Lex.right))))
    for g in rightGs do solveRankOrder g
    return
  if ← goal.assumptionCore then return
  let rest ← Tactic.run goal (evalTactic (← `(tactic| (
    first
      | omega
      | (try simp only [Ch.Meaning.Space.Operations.binaryValue,
          Ch.Meaning.Space.Operations.unaryValue, Ch.Syntax.Core.BinaryOp.eval,
          Ch.Syntax.Core.UnaryOp.eval, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Prod.fst, Prod.snd,
          Subtype.val, Bool.eq_false_iff, ne_eq, Nat.beq_eq, Nat.blt_eq, decide_eq_true_eq,
          decide_eq_false_iff_not]
         omega)))))
  unless rest.isEmpty do
    throwError "cannot discharge rank decrease"

mutual

/-- Derive a `Steps` goal at a row the walk chooses, and answer that row in ℕ. -/
partial def walk (frame : Frame) (goal : MVarId) (readings : Option (IO.Ref Readings) := none) :
    TacticM Counted := do
  let target ← instantiateMVars (← goal.getType)
  let arguments := target.getAppArgs
  let last := arguments.size
  let scope := arguments[last - 8]!
  let written := arguments[last - 2]!
  if let some cache := readings then
    cache.modify fun state =>
      let goals := state.steps[(scope, written)]?.getD #[]
      { state with steps := state.steps.insert (scope, written) (goals.push goal) }
  if ← omits frame scope written readings then
    let argument ← applyRule goal ``Ch.Meaning.Fix.Generator.own target [(`phrase, written)]
      readings
    closeOmits (← argument `omitted) true
    closeSafe frame (← argument `safe)
    (← argument `whole).mvarId!.assignChecked (← wholeProof frame written)
    return .none frame.count
  let phrase ← whnfD written
  let target := mkAppN target.getAppFn (arguments.set! (last - 2) phrase)
  match phrase.getAppFn.constName? with
  | some ``Ch.Syntax.Core.Phrase.force => walkCall frame goal target phrase readings
  | some ``Ch.Syntax.Core.Phrase.bind =>
      let parts := phrase.getAppArgs
      let source := parts[parts.size - 2]!
      let body := parts[parts.size - 1]!
      if let some literal ← flipLiteral? source then walkFlip frame goal target literal body readings
      else
        let retSpec? ← if frame.ranked then do
            let src ← whnfD source
            if src.isAppOf ``Ch.Syntax.Core.Phrase.ret then
              let val ← normalForm src.appArg!
              if isPinWorthyLet val && (← omits frame scope source readings) then
                pure (some (``Ch.Meaning.Fix.Generator.bindRet, src.appArg!))
              else pure none
            else if src.isAppOf ``Ch.Syntax.Core.Phrase.lift then
              let inner ← whnfD src.appArg!
              if inner.isAppOf ``Ch.Syntax.Core.Phrase.ret then
                let val ← normalForm inner.appArg!
                if isPinWorthyLet val && (← omits frame scope source readings) then
                  pure (some (``Ch.Meaning.Fix.Generator.bindLiftRet, inner.appArg!))
                else pure none
              else pure none
            else pure none
          else pure none
        if let some (ruleName, retVal) := retSpec? then
          let argument ← applyRule goal ruleName target
            [(`value, retVal), (`body, body)] readings
          closeOmits (← argument `named) false
          closeOmits (← argument `omitted) true
          closeSafe frame (← argument `safe)
          let region := target.getAppArgs[target.getAppArgs.size - 6]!
          let disc? ← try
              let (gSafe, simpPrf) ← readDiscriminator frame retVal region readings
              pure (some (retVal, gSafe, simpPrf))
            catch _ => pure none
          let conjunct := frame.conjuncts + 1
          let nextFrame :=
            { frame.under .drawn (.letVal conjunct disc?) with conjuncts := conjunct }
          walk nextFrame (← argument `bodySteps).mvarId! readings
        else
          let argument ← applyRule goal ``Ch.Meaning.Fix.Generator.bind target
            [(`source, source), (`body, body)] readings
          closeOmits (← argument `named) false
          let first ← walk frame (← argument `sourceSteps).mvarId! readings
          let second ← walk frame.under (← argument `bodySteps).mvarId! readings
          return first.andThen second
  | some ``Ch.Syntax.Core.Phrase.sumCases => walkCases frame goal target phrase readings
  | head =>
      throwError "no strict certificate: `{head.getD `_}` is not a generator form in {frame.named}"

/-- A call of `again` at a state of known sort. -/
partial def walkCall (frame : Frame) (goal : MVarId) (target phrase : Expr)
    (readings : Option (IO.Ref Readings) := none) : TacticM Counted := do
  let refused :=
    m!"no strict certificate: {frame.named} forces something other than a call of its \
    own recursion"
  let applied ← whnfD phrase.appArg!
  unless applied.isAppOf ``Ch.Syntax.Core.Phrase.app do throwError refused
  let parts := applied.getAppArgs
  let function ← whnfD parts[parts.size - 2]!
  unless function.isAppOf ``Ch.Syntax.Core.Phrase.var do throwError refused
  let some at_ ← position function.appArg! | throwError refused
  unless frame.scope[at_]? == some .again do throwError refused
  let state ← normalForm parts[parts.size - 1]!
  let own ← if state.isAppOf ``Ch.Syntax.Core.Phrase.var then
      pure ((← position state.appArg!).bind (frame.scope[·]?) == some .state)
    else pure false
  let atTarget (targetSort : Expr) : TacticM Unit := do
    let argument ← applyRule goal ``Ch.Meaning.Fix.Generator.call target
      [(`argument, state), (`target, targetSort)] readings
    closeOmits (← argument `omitted) true
    let safeExpr ← argument `safe
    closeSafe frame safeExpr
    let safeVal ← instantiateMVars safeExpr
    let holdsGoal := (← argument `holds).mvarId!
    let holdsType ← instantiateMVars (← holdsGoal.getType)
    if let .forallE _ domain _ _ := holdsType then
      holdsGoal.assignChecked
        (← withLocalDeclD `point domain fun point => mkLambdaFVars #[point] (mkConst ``True.intro))
    else
      discharge holdsGoal (evalTactic (← `(tactic| exact fun _ => trivial)))
        m!"no strict certificate: {frame.named} calls itself outside its invariant"
    let sorted ← argument `sorted
    if frame.count == 1 then
      let sortedGoal := sorted.mvarId!
      let sortedType ← instantiateMVars (← sortedGoal.getType)
      try
        let .forallE _ domain body _ := sortedType | throwError "expected point binder"
        let proof ← withLocalDeclD `point domain fun point => do
          let inner := body.instantiate1 point
          let .forallE _ pinType eqTarget _ := inner | throwError "expected pin binder"
          withLocalDeclD `pinned pinType fun pinned => do
            let some (_, lhs, _) := eqTarget.eq? | throwError "expected equality"
            mkLambdaFVars #[point, pinned] (← mkEqRefl lhs)
        sortedGoal.assignChecked proof
      catch _ =>
        discharge sortedGoal (evalTactic (← `(tactic| exact fun _ _ => rfl)))
          m!"no strict certificate: {frame.named} calls itself at a state of no known sort"
    else if frame.dead then
      closeDead frame sorted
    else if own then
      let sortedGoal := sorted.mvarId!
      let sortedType ← instantiateMVars (← sortedGoal.getType)
      let sortsExpr := target.getAppArgs[target.getAppArgs.size - 9]!
      let fastOk ← try
          let .forallE _ domain body _ := sortedType | throwError "expected point binder"
          let proof ← withLocalDeclD `point domain fun point => do
            let inner := body.instantiate1 point
            let .forallE _ pinType _ _ := inner | throwError "expected pin binder"
            withLocalDeclD `pinned pinType fun pinned => do
              let pinnedExpr := pinExpr pinned frame none
              let bodyProof ← mkAppM ``Ch.Meaning.Fix.Generator.sort_of_var
                #[sortsExpr, state.appArg!, safeVal, point, pinnedExpr]
              mkLambdaFVars #[point, pinned] bodyProof
          sortedGoal.assignChecked proof
          pure true
        catch _ => pure false
      unless fastOk do
        let path ← liftMacroM (pinPath (mkIdent `pinned) frame none)
        discharge sortedGoal (evalTactic (← `(tactic| (
            intro point $(mkIdent `pinned):ident
            rw [RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning _ (by safe) _ point]
            simp (disch := safe) only [meaning_simps]
            exact $path))))
          m!"no strict certificate: {frame.named} calls itself at a state of no known sort"
    else
      let sortedGoal := sorted.mvarId!
      let sortedType ← instantiateMVars (← sortedGoal.getType)
      let sortsExpr := target.getAppArgs[target.getAppArgs.size - 9]!
      let fastOk ← if state.isAppOfArity ``Ch.Syntax.Core.Phrase.literal 4 then
          try
            let stateArgs := state.getAppArgs
            let form := stateArgs[2]!
            let literal := stateArgs[3]!
            let .forallE _ domain body _ := sortedType | throwError "expected point binder"
            let proof ← withLocalDeclD `point domain fun point => do
              let inner := body.instantiate1 point
              let .forallE _ pinType eqTarget _ := inner | throwError "expected pin binder"
              let some (_, _, rhs) := eqTarget.eq? | throwError "expected equality"
              withLocalDeclD `pinned pinType fun pinned => do
                let eqProof ← mkEqRefl rhs
                let bodyProof ← mkAppM ``Ch.Meaning.Fix.Generator.sort_of_literal
                  #[sortsExpr, form, literal, safeVal, point, eqProof]
                mkLambdaFVars #[point, pinned] bodyProof
            sortedGoal.assignChecked proof
            pure true
          catch _ => pure false
        else pure false
      unless fastOk do
        discharge sortedGoal (evalTactic (← `(tactic| (
            intro point $(mkIdent `pinned):ident
            rw [RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning _ (by safe) _ point]
            try simp (disch := safe) only [meaning_simps]
            try rfl))))
          m!"no strict certificate: {frame.named} calls itself at a state that is neither its own nor \
            a literal"
  let attempt (sort : Nat) : TacticM Unit := do atTarget (← finLiteral frame.count sort)
  if frame.dead then
    attempt 0
    return .single frame.count 0
  if frame.ranked then
    if own then
      throwError "no strict certificate: {frame.named} calls itself at its own state, which does \
        not lower its rank"
    rankedCall frame goal target state readings
    return .single frame.count 0
  if frame.count == 1 then
    attempt 0
    return .single frame.count 0
  if own then
    attempt frame.sort
    return .single frame.count frame.sort
  unless (variablesOf state).isEmpty do
    throwError "no strict certificate: {frame.named} calls itself at a state that is neither its own \
      nor a literal"
  if frame.lanes && state.isAppOfArity ``Ch.Syntax.Core.Phrase.literal 4 then
    let literal := state.getAppArgs[3]!.consumeMData
    if literal.isAppOfArity ``Ch.Surface.Literal.index 2 then
      if let (some countNat, some valNat) :=
          ((← whnfD (literal.getArg! 0)).rawNatLit?, (← whnfD (literal.getArg! 1)).rawNatLit?) then
        if countNat == frame.count && 0 < frame.count then
          let sort := valNat % frame.count
          let saved ← saveState
          try
            attempt sort
            return .single frame.count sort
          catch _ => saved.restore
  let saved ← saveState
  try
    let targetSort ← mkFreshExprMVar (mkApp (mkConst ``Fin) (toExpr frame.count))
    atTarget targetSort
    let value ← whnfD (mkApp2 (mkConst ``Fin.val) (toExpr frame.count)
      (← instantiateMVars targetSort))
    if let some sort := value.rawNatLit? then return .single frame.count sort
  catch error =>
    if error.isInterrupt || error.isMaxHeartbeat then throw error
  saved.restore
  for sort in [0:frame.count] do
    let saved ← saveState
    try
      attempt sort
      return .single frame.count sort
    catch _ => saved.restore
  throwError "no strict certificate: {frame.named} calls itself at a state of no known sort"

/-- A call at a state of lower rank than the pinned one: the decrease is read
from the pin and every case split's side between the root and the call. -/
partial def rankedCall (frame : Frame) (goal : MVarId) (target state : Expr)
    (readings : Option (IO.Ref Readings) := none) : TacticM Unit := do
  let argument ← applyRule goal ``Ch.Meaning.Fix.Generator.call target
    [(`argument, state), (`target, ← finLiteral frame.count 0)] readings
  closeOmits (← argument `omitted) true
  let safeArg ← argument `safe
  closeSafe frame safeArg
  let safeVal ← instantiateMVars safeArg
  let region := target.getAppArgs[target.getAppArgs.size - 6]!
  let stateDisc? ← try
      let (gSafe, simpPrf) ← readDiscriminator frame state region readings
      pure (some (gSafe, simpPrf))
    catch _ => pure none
  discharge (← argument `holds).mvarId! (evalTactic (← `(tactic| exact fun _ => trivial)))
    m!"no strict certificate: {frame.named} calls itself outside its invariant"
  let path ← liftMacroM (pinPath (mkIdent `pinned) frame none)
  let mut value : Term ← `(($(mkIdent `point)).val)
  let mut property : Term ← `(($(mkIdent `point)).property)
  let mut steps : Array (TacticM Unit) := #[]
  let mut letNames : Array Name := #[]
  let mut index := 0
  for step in frame.trail do
    match step with
    | .extend => value ← `(($value).2)
    | .letVal conjunct disc? =>
        let bindName := Name.mkSimple s!"letEq{index}"
        let bindEq := mkIdent bindName
        index := index + 1
        let outer ← `(⟨($value).2, $property⟩)
        let eqPath ← liftMacroM (pinPath (mkIdent `pinned) frame (some conjunct))
        steps := steps.push do
          evalTactic (← `(tactic| have $bindEq:ident := $eqPath))
          let fastOk ← match disc? with
            | some (expr, gSafe, simpPrf) =>
                if let some g' ← rewriteEqWithDisc (← getMainGoal) bindName expr gSafe simpPrf false then
                  replaceMainGoal [g']
                  pure true
                else pure false
            | none => pure false
          unless fastOk do
            evalTactic (← `(tactic| (
              try rw [RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning _ (by safe) _ $outer]
                at $bindEq:ident
              try simp (disch := safe) only [meaning_simps, lookup_head_eq, lookup_tail_eq] at $bindEq:ident)))
          let g ← getMainGoal
          let g' ← g.withContext do
            if let some ld := (← getLCtx).findFromUserName? bindName then
              reduceHypProjs g ld.fvarId
            else pure g
          replaceMainGoal [g']
        letNames := letNames.push bindName
        value ← `(($value).2)
    | .cases disc? =>
        let sideName := Name.mkSimple s!"side{index}"
        let side := mkIdent sideName
        let condition := mkIdent (.mkSimple s!"condition{index}")
        index := index + 1
        let outer ← `(⟨($value).2, ($property).1⟩)
        let propTerm := property
        steps := steps.push do
          evalTactic (← `(tactic| have $side:ident := ($propTerm).2))
          let fastOk ← match disc? with
            | some (isUnroll, scrut, gSafe, simpPrf) =>
                if let some g' ← rewriteEqWithDisc (← getMainGoal) sideName scrut gSafe simpPrf
                    true isUnroll then
                  replaceMainGoal [g']
                  pure true
                else pure false
            | none => pure false
          unless fastOk do
            evalTactic (← `(tactic| (
              try rw [RePPL.Ch.Meaning.Safe.unrollOn_apply _ _ (by safe) $outer] at $side:ident
              try rw [RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning _ (by safe) _ $outer]
                at $side:ident
              try simp (disch := safe) only [meaning_simps, lookup_head_eq, lookup_tail_eq] at $side:ident)))
          let g ← getMainGoal
          let g' ← g.withContext do
            if let some ld := (← getLCtx).findFromUserName? sideName then
              reduceHypProjs g ld.fvarId
            else pure g
          replaceMainGoal [g']
          let isCond ← (← getMainGoal).withContext do
            if let some ld := (← getLCtx).findFromUserName? sideName then
              if let some (_, lhs, _) := (← instantiateMVars ld.type).eq? then
                pure (lhs.consumeMData.isAppOf ``cond)
              else pure false
            else pure false
          if isCond then
            evalTactic (← `(tactic| try first
              | (have $condition:ident := Ch.Meaning.Fix.Generator.cond_left $side
                 try simp only [meaning_simps, Ch.Meaning.Space.Operations.binaryValue,
                   Ch.Meaning.Space.Operations.unaryValue, Ch.Syntax.Core.BinaryOp.eval,
                   Ch.Syntax.Core.UnaryOp.eval, Prod.fst, Prod.snd, Bool.eq_false_iff, ne_eq,
                   Nat.beq_eq, Nat.blt_eq, decide_eq_true_eq, decide_eq_false_iff_not]
                   at $condition:ident
                 try clear $side:ident)
              | (have $condition:ident := Ch.Meaning.Fix.Generator.cond_right $side
                 try simp only [meaning_simps, Ch.Meaning.Space.Operations.binaryValue,
                   Ch.Meaning.Space.Operations.unaryValue, Ch.Syntax.Core.BinaryOp.eval,
                   Ch.Syntax.Core.UnaryOp.eval, Prod.fst, Prod.snd, Bool.eq_false_iff, ne_eq,
                   Nat.beq_eq, Nat.blt_eq, decide_eq_true_eq, decide_eq_false_iff_not]
                   at $condition:ident
                 try clear $side:ident)))
        value ← `(($value).2)
        property ← `(($property).1)
  discharge (← argument `sorted).mvarId! (do
      try
        evalTactic (← `(tactic| (
          intro $(mkIdent `point):ident $(mkIdent `pinned):ident
          have $(mkIdent `ranked):ident := $path)))
        for runStep in steps do runStep
        evalTactic (← `(tactic| (
          try clear $(mkIdent `pinned):ident
          apply ite_eq_left)))
        let goalFast ← match stateDisc? with
          | some (gSafe, simpPrf) => do
              let cur ← getMainGoal
              let res? ← cur.withContext do
                let some ptDecl := (← getLCtx).findFromUserName? `point | return none
                let pt := mkFVar ptDecl.fvarId
                let coherent ← mkAppM ``Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning
                  #[state, gSafe, safeVal, pt]
                let env ← mkAppM ``Subtype.val #[pt]
                let reduced ← mkEqTrans coherent (mkApp simpPrf env).headBeta
                let target ← instantiateMVars (← cur.getType)
                try
                  let rwRes ← cur.rewrite target reduced
                  let nextG ← cur.replaceTargetEq rwRes.eNew rwRes.eqProof
                  return some nextG
                catch _ => return none
              if let some nextG := res? then
                replaceMainGoal [nextG]
                pure true
              else pure false
          | none => pure false
        unless goalFast do
          evalTactic (← `(tactic| (
            rw [RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning _ (by safe) _ $(mkIdent `point)]
            simp (disch := safe) only [meaning_simps, lookup_head_eq, lookup_tail_eq]
            try simp only [Ch.Meaning.Space.Operations.binaryValue,
              Ch.Meaning.Space.Operations.unaryValue, Ch.Syntax.Core.BinaryOp.eval,
              Ch.Syntax.Core.UnaryOp.eval, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Prod.fst, Prod.snd])))
        let cur0 ← reduceGoalProjs (← getMainGoal)
        let cur0 : MVarId ← cur0.withContext do
          let some ptDecl := (← getLCtx).findFromUserName? `point | return cur0
          try
            let ptVal ← mkAppM ``Subtype.val #[mkFVar ptDecl.fvarId]
            let ptValTy ← inferType ptVal
            let mut propFVars : Array FVarId := #[]
            for ld in ← getLCtx do
              if ld.isImplementationDetail then continue
              if ← isProp (← instantiateMVars ld.type) then propFVars := propFVars.push ld.fvarId
            let (reverted, gRev) ← cur0.revert propFVars (preserveOrder := true)
            let cleared ← gRev.withContext do
              let revTy ← instantiateMVars (← gRev.getType)
              let abs ← Core.Tactic.Abstraction.abstract revTy ptVal
              if !abs.hasLooseBVars then return cur0
              let envName ← mkFreshUserName `envVal
              let newGoal ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE envName ptValTy abs .default)
              gRev.assignChecked (mkApp newGoal ptVal)
              let (_, g1) ← newGoal.mvarId!.intro1P
              let (_, g2) ← g1.introNP reverted.size
              try g2.clear ptDecl.fvarId catch _ => pure g2
            pure cleared
          catch _ => pure cur0
        let cur1 ← cur0.withContext do
          let mut g := cur0
          if let some rkDecl := (← getLCtx).findFromUserName? `ranked then
            try
              let r ← g.rewrite (← instantiateMVars (← g.getType)) (mkFVar rkDecl.fvarId) (symm := true)
              g ← g.replaceTargetEq r.eNew r.eqProof
            catch _ => pure ()
          pure g
        let cur2 ← do
          let mut g := cur1
          for nm in letNames do
            g ← g.withContext do
              let some eqDecl := (← getLCtx).findFromUserName? nm | return g
              let eqId := eqDecl.fvarId
              let mut gAcc := g
              try
                let r ← gAcc.rewrite (← instantiateMVars (← gAcc.getType)) (mkFVar eqId)
                gAcc ← gAcc.replaceTargetEq r.eNew r.eqProof
              catch _ => pure ()
              gAcc ← gAcc.withContext do
                let mut ga := gAcc
                for ld in ← getLCtx do
                  if ld.isImplementationDetail || ld.fvarId == eqId then continue
                  let lty ← instantiateMVars ld.type
                  if !(← isProp lty) then continue
                  try
                    let r ← ga.rewrite lty (mkFVar eqId)
                    ga := (← ga.replaceLocalDecl ld.fvarId r.eNew r.eqProof).mvarId
                  catch _ => pure ()
                pure ga
              try gAcc.clear eqId catch _ => pure gAcc
          pure g
        let cur3 ← reduceGoalProjs cur2
        replaceMainGoal [cur3]
        let directOk ← do
          let saved ← saveState
          try
            solveRankOrder cur3
            pure true
          catch _ =>
            saved.restore
            pure false
        unless directOk do
          let goals ← unpackUnrolls cur3
          for g in goals do solveRankOrder g
        setGoals []
      catch error =>
        let goalFmt ← try Meta.ppGoal (← getMainGoal) catch _ => pure (Std.Format.text "<none>")
        trace[RePPL.generatorRows] "rankedCall failed on {frame.named}: {error.toMessageData}\ngoal:\n{goalFmt}"
        throw error)
    m!"no strict certificate: {frame.named} calls itself at a state its pins do not show to be of \
      lower rank"

/-- A flip's two sides over one scale. -/
partial def walkFlip (frame : Frame) (goal : MVarId) (target literal body : Expr)
    (readings : Option (IO.Ref Readings) := none) :
    TacticM Counted := do
  let parts := literal.getAppArgs
  let num := (← whnfD parts[0]!).rawNatLit?.getD 0
  let den := (← whnfD parts[1]!).rawNatLit?.getD 0
  let argument ← applyRule goal ``Ch.Meaning.Fix.Generator.splitFlip target
    [(`num, parts[0]!), (`den, parts[1]!), (`positive, parts[2]!), (`bounded, parts[3]!),
      (`body, body)] readings
  closeOmits (← argument `named) false
  closeOmits (← argument `omitted) true
  closeSafe frame (← argument `safe)
  let onTrue ← argument `onTrue
  let onFalse ← argument `onFalse
  let trueGoal ← freshRowGoal (← inferType onTrue)
  let falseGoal ← freshRowGoal (← inferType onFalse)
  let conjunct := frame.conjuncts + 1
  let side (value : Bool) : Frame :=
    { frame.under (.flip value conjunct) with conjuncts := conjunct }
  let trueRow ← walk (side true) trueGoal readings
  let falseRow ← walk (side false) falseGoal readings
  let scale := Nat.lcm trueRow.scale falseRow.scale
  let trueFactor := scale / trueRow.scale
  let falseFactor := scale / falseRow.scale
  let trueScaled := trueRow.rescaled trueFactor
  let falseScaled := falseRow.rescaled falseFactor
  let trueCalls ← callsTable trueScaled.calls
  let falseCalls ← callsTable falseScaled.calls
  unless (← isDefEq (← argument `trueCalls) trueCalls) &&
      (← isDefEq (← argument `falseCalls) falseCalls) &&
      (← isDefEq (← argument `scale) (toExpr scale)) do
    throwError "the flip's rows do not fit their tables"
  onTrue.mvarId!.assignChecked (← settle (.mvar trueGoal) trueFactor trueRow trueCalls readings)
  onFalse.mvarId!.assignChecked (← settle (.mvar falseGoal) falseFactor falseRow falseCalls readings)
  return .split num den trueScaled falseScaled

/-- A case split no pin decides: each branch's row, at a common scale, and the
larger call count of each sort. -/
partial def walkEither (frame : Frame) (goal : MVarId) (target phrase : Expr) (scrutinee : Expr)
    (readings : Option (IO.Ref Readings) := none) :
    TacticM Counted := do
  let parts := phrase.getAppArgs
  let argument ← applyRule goal ``Ch.Meaning.Fix.Generator.casesEither target
    [(`scrutinee, scrutinee), (`first, parts[parts.size - 2]!), (`second, parts[parts.size - 1]!)]
    readings
  closeOmits (← argument `named) false
  closeOmits (← argument `omitted) true
  closeSafe frame (← argument `safe)
  let firstSteps ← argument `firstSteps
  let secondSteps ← argument `secondSteps
  let firstGoal ← freshRowGoal (← inferType firstSteps)
  let secondGoal ← freshRowGoal (← inferType secondSteps)
  let disc? ← if frame.ranked then do
      let region := target.getAppArgs[target.getAppArgs.size - 6]!
      let (isUnroll, targetPhrase) :=
        if scrutinee.isAppOf ``Ch.Syntax.Core.Phrase.unroll && scrutinee.getAppNumArgs >= 2 then
          (true, scrutinee.getAppArgs[scrutinee.getAppNumArgs - 2]!)
        else (false, scrutinee)
      try
        let (gSafe, simpPrf) ← readDiscriminator frame targetPhrase region readings
        pure (some (isUnroll, targetPhrase, gSafe, simpPrf))
      catch _ => pure none
    else pure none
  let firstRow ← walk (frame.under .drawn (.cases disc?)) firstGoal readings
  let secondRow ← walk (frame.under .drawn (.cases disc?)) secondGoal readings
  let scale := Nat.lcm firstRow.scale secondRow.scale
  let firstFactor := scale / firstRow.scale
  let secondFactor := scale / secondRow.scale
  let larger := Array.zipWith max (firstRow.rescaled firstFactor).calls
    (secondRow.rescaled secondFactor).calls
  let calls ← callsTable larger
  unless ← isDefEq (← argument `row)
      (mkApp3 (mkConst ``Ch.Meaning.Fix.Generator.Row.mk) (toExpr frame.count) calls (toExpr scale)) do
    throwError "the split's row does not fit its table"
  firstSteps.mvarId!.assignChecked (← settle (.mvar firstGoal) firstFactor firstRow calls readings)
  secondSteps.mvarId!.assignChecked
    (← settle (.mvar secondGoal) secondFactor secondRow calls readings)
  return ⟨larger, scale⟩

/-- A case split its pins decide, with the other branch under the pin `False`. -/
partial def walkCases (frame : Frame) (goal : MVarId) (target phrase : Expr)
    (readings : Option (IO.Ref Readings) := none) : TacticM Counted := do
  let parts := phrase.getAppArgs
  let scrutinee ← normalForm parts[parts.size - 3]!
  let decision ← decideCase frame scrutinee
  let (left, prove, safe?) : Bool × (Expr → Expr → TacticM Unit) × Option Expr ← match decision with
    | .undecided => return ← walkEither frame goal target phrase scrutinee readings
    | .dead => pure (true, (fun _ decided => closeDead frame decided), none)
    | .flip side conjunct => do
        let isUnitIte := if scrutinee.isAppOf ``Ch.Syntax.Core.Phrase.ite then
            let sArgs := scrutinee.getAppArgs
            sArgs[sArgs.size - 2]!.appArg!.isAppOf ``Ch.Syntax.Core.Phrase.unit &&
              sArgs[sArgs.size - 1]!.appArg!.isAppOf ``Ch.Syntax.Core.Phrase.unit
          else false
        let prove (safeVal decided : Expr) : TacticM Unit := do
          if isUnitIte then
            let goal := decided.mvarId!
            let goalType ← instantiateMVars (← goal.getType)
            let fastOk ← try
                let .forallE _ domain body _ := goalType | throwError "expected point binder"
                let proof ← withLocalDeclD `point domain fun point => do
                  let inner := body.instantiate1 point
                  let .forallE _ pinType _ _ := inner | throwError "expected pin binder"
                  withLocalDeclD `pinned pinType fun pinned => do
                    let selected := pinExpr pinned frame (some conjunct)
                    let thm := if side then ``Ch.Meaning.Fix.Generator.decided_var_ite_true
                      else ``Ch.Meaning.Fix.Generator.decided_var_ite_false
                    let varArg := scrutinee.getAppArgs[scrutinee.getAppNumArgs - 3]!.appArg!
                    mkLambdaFVars #[point, pinned] (← mkAppM thm #[varArg, safeVal, point, selected])
                goal.assignChecked proof
                pure true
              catch _ => pure false
            if fastOk then return
          let path ← liftMacroM (pinPath (mkIdent `pinned) frame (some conjunct))
          let script ← `(tactic| (
            intro point $(mkIdent `pinned):ident
            have fact := $path
            try dsimp only at fact
            refine ⟨(), ?_⟩
            rw [RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning _ (by safe) _ point]
            simp (disch := safe) only [meaning_simps, fact]
            try rfl))
          discharge decided.mvarId! (evalTactic script)
            m!"no strict certificate: {frame.named} has a split its pin does not decide"
        pure (side, prove, none)
    | .sorted => do
        let (side, tag, safe) ← sortedDirection frame target scrutinee readings
        let prove (_safeVal decided : Expr) : TacticM Unit := do
          let goal := decided.mvarId!
          let goalType ← instantiateMVars (← goal.getType)
          let fastOk ← try
              let .forallE _ domain body _ := goalType | throwError "expected point binder"
              let proof ← withLocalDeclD `point domain fun point => do
                let inner := body.instantiate1 point
                let .forallE _ pinType _ _ := inner | throwError "expected pin binder"
                withLocalDeclD `pinned pinType fun pinned => do
                  let tagApp := mkApp2 tag point pinned
                  let tagType ← inferType tagApp
                  let some (_, sumIsLeft, _) := tagType.eq? | throwError "expected eq"
                  let sumExpr := sumIsLeft.appArg!
                  let witness ← if side then
                      let iffProof ← mkAppM ``Sum.isLeft_iff #[sumExpr]
                      mkAppM ``Iff.mp #[iffProof, tagApp]
                    else
                      let eqFalseIff ← mkAppM ``Sum.isLeft_eq_false #[sumExpr]
                      let isFalse ← mkAppM ``Iff.mp #[eqFalseIff, tagApp]
                      let rightIff ← mkAppM ``Sum.isRight_iff #[sumExpr]
                      mkAppM ``Iff.mp #[rightIff, isFalse]
                  mkLambdaFVars #[point, pinned] witness
              goal.assignChecked proof
              pure true
            catch _ => pure false
          if fastOk then return
          let tagStx ← Term.exprToSyntax tag
          let close ← if side then
              `(tactic| exact fun point pin => Sum.isLeft_iff.mp ($tagStx point pin))
            else
              `(tactic| exact fun point pin => Sum.isRight_iff.mp (Sum.isLeft_eq_false.mp ($tagStx point pin)))
          discharge decided.mvarId! (evalTactic close)
            m!"no strict certificate: the sort does not determine the split in {frame.named}"
        pure (side, prove, some safe)
  let rule := if left then ``Ch.Meaning.Fix.Generator.casesLeft else ``Ch.Meaning.Fix.Generator.casesRight
  let argument ← applyRule goal rule target
    [(`scrutinee, scrutinee), (`first, parts[parts.size - 2]!), (`second, parts[parts.size - 1]!)]
    readings
  closeOmits (← argument `named) false
  closeOmits (← argument `omitted) true
  let safe ← argument `safe
  if let some proof := safe? then safe.mvarId!.assignChecked proof else closeSafe frame safe
  let safeVal ← instantiateMVars safe
  prove safeVal (← argument `decided)
  let otherPins ← argument `otherPins
  let domain := (← whnfD (← inferType otherPins)).bindingDomain!
  unless ← isDefEq otherPins (.lam `point domain (mkConst ``False) .default) do
    throwError "the ruled-out branch does not take the pin `False`"
  let (live, ruledOut) := if left then (`firstSteps, `secondSteps) else (`secondSteps, `firstSteps)
  let row ← walk (frame.under .drawn .cases) (← argument live).mvarId! readings
  let dead := { frame.under .drawn .cases with dead := true, conjuncts := 0 }
  let other := (← argument ruledOut).mvarId!
  if let some cache := readings then
    cache.modify fun state => { state with pending := state.pending.push (dead, other) }
  else
    discard <| walk dead other
  return row

end

def reuseReading (known : Readings) (goal : MVarId) : TacticM Bool := do
  let target ← instantiateMVars (← goal.getType)
  let args := target.getAppArgs
  let key := (args[args.size - 8]!, args[args.size - 2]!)
  for other in known.steps[key]?.getD #[] do
    let saved ← saveState
    try
      let proof ← mkAppM ``Ch.Meaning.Fix.Generator.Steps.unreachable #[.mvar other]
      if ← isDefEq (← inferType proof) target then
        goal.assignChecked proof
        return true
    catch error =>
      if error.isInterrupt || error.isMaxHeartbeat then throw error
    saved.restore
  return false

def finishReadings (cache : IO.Ref Readings) : TacticM Unit := do
  let known ← cache.get
  for (frame, goal) in known.pending do
    unless ← reuseReading known goal do
      discard <| walk frame goal (some cache)

/-- `∀ sort, motive sort` from a proof at each sort, in order. -/
partial def allSorts (count : Nat) (motive : Expr) (proofs : List Expr) : MetaM Expr := do
  match count, proofs with
  | successor + 1, proof :: rest =>
      let size := toExpr successor
      let inner ← withLocalDeclD `sort (mkApp (mkConst ``Fin) size) fun sort =>
        mkLambdaFVars #[sort] (mkApp motive (mkApp2 (mkConst ``Fin.succ) size sort))
      let rest ← allSorts successor inner.headBeta rest
      return mkApp4 (mkConst ``Fin.cases [Level.zero]) size motive proof rest
  | _, _ =>
      withLocalDeclD `sort (mkApp (mkConst ``Fin) (toExpr 0)) fun sort =>
        mkLambdaFVars #[sort]
          (mkApp2 (mkConst ``Fin.elim0 [Level.zero]) (mkApp motive sort).headBeta sort)

/-- A `Rat` as a refusal prints it. -/
def rateText (calls scale : Nat) : String :=
  let shared := Nat.gcd calls scale
  if scale == shared then s!"{calls / shared}" else s!"{calls / shared}/{scale / shared}"

/-- The line for rows with no witness. -/
def refusalLine (generator : Name) (rows : Array Counted) : MessageData :=
  if h : rows.size = 1 then
    let row := rows[0]
    m!"no strict certificate: the rows read from `{generator}` bound its recursive calls per step \
      by {rateText row.calls[0]! row.scale}, and the certificate requires a bound below one."
  else
    let text := rows.toList.map fun row =>
      "[" ++ ", ".intercalate (row.calls.toList.map (rateText · row.scale)) ++ "]"
    m!"no strict certificate: `{generator}` has no positive witness against its bounds on calls per \
      step, row by row: {"; ".intercalate text}."

/-- What the closer answers. -/
inductive Outcome where
  /-- A proof of `Safe (promote program) region`. -/
  | closed (proof : Expr)
  | refused (lines : Array MessageData)
  /-- The goal is not a generator's, and other rules run. -/
  | absent

/-- A lane's count, when the state is a lane `Fin [K]` with K positive. -/
def laneCount? (state : Expr) : MetaM (Option Nat) := do
  unless state.isAppOfArity ``Ch.Syntax.Type.Ty.index 1 do return none
  let shape ← whnfD state.appArg!
  unless shape.isAppOfArity ``List.cons 3 do return none
  let rest ← whnfD shape.appArg!
  unless rest.isAppOf ``List.nil do return none
  let some count := (← whnfD (shape.getArg! 1)).rawNatLit? | return none
  if count == 0 then return none
  return some count

/-- A state's `Sorts`, its count, and whether the sort is a lane's own index: a
lane sorts by its index, and any other state has one sort. -/
def stateSorts (state : Expr) : MetaM (Expr × Nat × Bool) := do
  let state ← whnfD state
  if let some count ← laneCount? state then
    return (← mkAppOptM ``Ch.Meaning.Fix.Generator.Sorts.lane #[toExpr count, none], count, true)
  return (mkApp (mkConst ``Ch.Meaning.Fix.Generator.Sorts.single) state, 1, false)

/-- Whether `program` reads as a `fix`, whose state always has `Sorts`. -/
def isGenerator (program : Expr) : MetaM Bool := do
  return (← whnfD program).isAppOfArity ``Ch.Syntax.Core.Phrase.fix 5

initialize registerTraceClass `RePPL.generatorRows

/-- The bounds on calls per step, row by row, as rational entries. -/
def rowsLine (rows : Array Counted) : String :=
  let row (counted : Counted) : List Rat := counted.calls.toList.map fun (calls : Nat) =>
    ((calls : Nat) : Rat) / ((counted.scale : Nat) : Rat)
  toString (rows.toList.map row)

/-- A well-founded rank candidate for a `Ch` state type: `(α, lt, wellFounded, rank)`. -/
structure RankSpec where
  α : Expr
  lt : Expr
  wf : Expr
  rank : Expr

/-- Combine two rank specs lexicographically as `Prod.Lex`. -/
def RankSpec.lex (first second : RankSpec) (pairCarrier : Expr) (swapped : Bool := false) :
    MetaM RankSpec := do
  let α ← mkAppM ``Prod #[first.α, second.α]
  let lt ← mkAppOptM ``Prod.Lex #[some first.α, some second.α, some first.lt, some second.lt]
  let wfRel1 ← mkAppOptM ``WellFoundedRelation.mk #[some first.α, some first.lt, some first.wf]
  let wfRel2 ← mkAppOptM ``WellFoundedRelation.mk #[some second.α, some second.lt, some second.wf]
  let prodWfRel ← mkAppOptM ``Prod.lex #[some first.α, some second.α, some wfRel1, some wfRel2]
  let wf ← mkAppOptM ``WellFoundedRelation.wf #[some α, some prodWfRel]
  let rank ← withLocalDeclD `pair pairCarrier fun pair => do
    let p1 ← mkAppM ``Prod.fst #[pair]
    let p2 ← mkAppM ``Prod.snd #[pair]
    let (v1, v2) := if swapped then (p2, p1) else (p1, p2)
    let r1 := (mkApp first.rank v1).headBeta
    let r2 := (mkApp second.rank v2).headBeta
    let out ← mkAppM ``Prod.mk #[r1, r2]
    mkLambdaFVars #[pair] out
  return { α, lt, wf, rank }

/-- Synthesize a well-founded rank `(α, lt, wf, rank)` for a `Ch` state type:
`ℕ` by identity, any `ch data` (including `List`) by `Probability.Tree.depth`,
and products by `Prod.Lex` (or projection when only one component carries a rank). -/
partial def rankOf? (state : Expr) : MetaM (Option RankSpec) := do
  let s ← whnfD state
  let natural := mkConst ``Nat
  let natLt ← withLocalDeclD `a natural fun a =>
    withLocalDeclD `b natural fun b => do
      mkLambdaFVars #[a, b] (← mkLt a b)
  let natWf ← mkAppOptM ``WellFoundedRelation.wf #[none, some (mkConst ``Nat.lt_wfRel)]
  if s.isConstOf ``Ch.Syntax.Type.Ty.nat then
    let identity ← withLocalDeclD `value natural fun value => mkLambdaFVars #[value] value
    return some { α := natural, lt := natLt, wf := natWf, rank := identity }
  if s.isAppOfArity ``Ch.Syntax.Type.Ty.data 3 then
    let spaceExpr := mkApp (mkConst ``Ch.Meaning.Space.Types.space) s
    let carrier := Expr.proj ``Probability.QuasiBorel.Space 0 spaceExpr
    let rank ← withLocalDeclD `value carrier fun value => do
      let body ← mkAppM ``Probability.Tree.depth #[value]
      mkLambdaFVars #[value] body
    return some { α := natural, lt := natLt, wf := natWf, rank }
  if s.isAppOfArity ``Ch.Syntax.Type.Ty.product 2 then
    let left := s.getAppArgs[0]!
    let right := s.getAppArgs[1]!
    let spaceExpr := mkApp (mkConst ``Ch.Meaning.Space.Types.space) s
    let pairCarrier := Expr.proj ``Probability.QuasiBorel.Space 0 spaceExpr
    match ← rankOf? left, ← rankOf? right with
    | some r1, some r2 => return some (← RankSpec.lex r1 r2 pairCarrier)
    | some r1, none =>
        let rank ← withLocalDeclD `pair pairCarrier fun pair => do
          let p1 ← mkAppM ``Prod.fst #[pair]
          mkLambdaFVars #[pair] (mkApp r1.rank p1).headBeta
        return some { r1 with rank }
    | none, some r2 =>
        let rank ← withLocalDeclD `pair pairCarrier fun pair => do
          let p2 ← mkAppM ``Prod.snd #[pair]
          mkLambdaFVars #[pair] (mkApp r2.rank p2).headBeta
        return some { r2 with rank }
    | none, none => return none
  return none

/-- Candidate ranks to attempt for a `fix` state type: default left-to-right
rank, plus right-to-left lexicographic order for top-level products when both
components carry ranks. -/
def candidateRanks (state : Expr) : MetaM (Array RankSpec) := do
  let s ← whnfD state
  let some primary ← rankOf? s | return #[]
  let mut candidates := #[primary]
  if s.isAppOfArity ``Ch.Syntax.Type.Ty.product 2 then
    let left := s.getAppArgs[0]!
    let right := s.getAppArgs[1]!
    if let (some r1, some r2) := (← rankOf? left, ← rankOf? right) then
      let spaceExpr := mkApp (mkConst ``Ch.Meaning.Space.Types.space) s
      let pairCarrier := Expr.proj ``Probability.QuasiBorel.Space 0 spaceExpr
      candidates := candidates.push (← RankSpec.lex r2 r1 pairCarrier (swapped := true))
  return candidates

/-- Read a `fix` under a synthesized well-founded rank: one walk at a symbolic
rank, whose calls must all go lower. -/
def closeRankedWith (generator : Name) (parts : Array Expr) (safe region : Expr) (spec : RankSpec)
    (seed : Readings := {}) :
    TacticM Expr := do
  let rule := ``Ch.Meaning.Fix.Generator.promote_ranked
  let function ← mkConstWithFreshMVarLevels rule
  let (arguments, _, _) ← forallMetaTelescope (← inferType function)
  let names := binderNames (← getConstInfo rule).type #[]
  let argument (binder : Name) : Expr := arguments[names.idxOf binder]!
  unless (← isDefEq (argument `init) parts[3]!) && (← isDefEq (argument `body) parts[4]!) &&
      (← isDefEq (argument `region) region) do
    throwError "no strict certificate: `{generator}` does not fit `promote_ranked`"
  unless (← isDefEq (argument `α) spec.α) && (← isDefEq (argument `lt) spec.lt) &&
      (← isDefEq (argument `rank) spec.rank) do
    throwError "no strict certificate: `{generator}` does not fit the synthesized rank"
  (argument `wellFounded).mvarId!.assignChecked spec.wf
  (argument `safe).mvarId!.assignChecked safe
  let stepsType ← instantiateMVars (← inferType (argument `stepsAt))
  let .forallE binder domain _ _ := stepsType
    | throwError "`promote_ranked` steps at every rank"
  let (row, proof) ← withLocalDeclD binder domain fun top => do
    let .forallE _ _ statement _ := stepsType | unreachable!
    let goal ← freshRowGoal (statement.instantiate1 top)
    let cache ← IO.mkRef { seed with steps := {}, pending := #[] }
    let row ← walk { generator, count := 2, sort := 0, ranked := true, scope := [.state, .again] }
      goal (some cache)
    finishReadings cache
    let calls ← callsTable row.calls
    let proof ← settle (.mvar goal) 1 row calls (some cache)
    return (row, ← mkLambdaFVars #[top] proof)
  let calls ← callsTable row.calls
  let table := mkApp3 (mkConst ``Ch.Meaning.Fix.Generator.Row.mk) (toExpr 2) calls (toExpr row.scale)
  let rows ← withLocalDeclD `top spec.α fun top => mkLambdaFVars #[top] table
  unless ← isDefEq (argument `rows) rows do throwError "the rows do not fit `promote_ranked`"
  let lowerType ← instantiateMVars (← inferType (argument `lower))
  (argument `lower).mvarId!.assignChecked (← withLocalDeclD `top spec.α fun top => do
    mkLambdaFVars #[top] (← mkDecideProof (lowerType.bindingBody!.instantiate1 top)))
  let scaledType ← instantiateMVars (← inferType (argument `scaled))
  (argument `scaled).mvarId!.assignChecked (← withLocalDeclD `top spec.α fun top => do
    mkLambdaFVars #[top] (← mkDecideProof (scaledType.bindingBody!.instantiate1 top)))
  (argument `stepsAt).mvarId!.assignChecked proof
  instantiateMVars (mkAppN function arguments)

/-- Read a `fix` over any rankable state type (`ℕ`, `ch data`, `List`, or
lexicographic products thereof) as a ranked recursion. -/
def closeRanked (generator : Name) (parts : Array Expr) (safe region : Expr)
    (seed : Readings := {}) : TacticM Expr := do
  let candidates ← candidateRanks parts[1]!
  if candidates.isEmpty then
    throwError "no strict certificate: `{generator}` has no synthesized rank"
  let mut lastError : Option MessageData := none
  for spec in candidates do
    let saved ← saveState
    try
      return ← closeRankedWith generator parts safe region spec seed
    catch error =>
      if error.isInterrupt || error.isMaxHeartbeat then throw error
      lastError := some error.toMessageData
      saved.restore
  throwError (lastError.getD m!"no strict certificate: `{generator}` does not decrease under any synthesized rank")

/-- Read `program`, whose safety on `region` is `safe`, as a generator. -/
def closeGenerator (generator : Name) (program safe region : Expr) : TacticM Outcome := do
  let fixed ← whnfD program
  unless fixed.isAppOfArity ``Ch.Syntax.Core.Phrase.fix 5 do return .absent
  let parts := fixed.getAppArgs
  let (sorts, count, lanes) ← stateSorts parts[1]!
  try
    let rule := ``Ch.Meaning.Fix.Generator.promote_safe
    let function ← mkConstWithFreshMVarLevels rule
    let (arguments, _, _) ← forallMetaTelescope (← inferType function)
    let names := binderNames (← getConstInfo rule).type #[]
    let argument (binder : Name) : Expr := arguments[names.idxOf binder]!
    unless (← isDefEq (argument `sorts) sorts) && (← isDefEq (argument `init) parts[3]!) &&
        (← isDefEq (argument `body) parts[4]!) && (← isDefEq (argument `region) region) do
      throwError "no strict certificate: `{generator}` does not fit `promote_safe`"
    (argument `safe).mvarId!.assignChecked safe
    let stepsType ← instantiateMVars (← inferType (argument `stepsAt))
    let .forallE binder domain statement info := stepsType
      | throwError "`promote_safe` steps at every sort"
    let cache ← IO.mkRef ({} : Readings)
    let mut rows : Array Counted := #[]
    let mut proofs : Array Expr := #[]
    let mut tables : Array Expr := #[]
    for sort in [0:count] do
      let goal ← freshRowGoal (statement.instantiate1 (← finLiteral count sort))
      let row ← walk { generator, count, sort, lanes, scope := [.state, .again] } goal (some cache)
      let calls ← callsTable row.calls
      rows := rows.push row
      tables := tables.push (mkApp3 (mkConst ``Ch.Meaning.Fix.Generator.Row.mk) (toExpr count)
        calls (toExpr row.scale))
      proofs := proofs.push (← settle (.mvar goal) 1 row calls (some cache))
    finishReadings cache
    trace[RePPL.generatorRows] "{generator}: {rowsLine rows}"
    let some witness := witnessOf rows
      | let refusal := refusalLine generator rows
        if (← candidateRanks parts[1]!).isEmpty then return .refused #[refusal]
        let seed ← cache.get
        try return .closed (← closeRanked generator parts safe region seed)
        catch error => return .refused #[refusal, error.toMessageData]
    let rowType := mkApp (mkConst ``Ch.Meaning.Fix.Generator.Row) (toExpr count)
    let fallback := mkApp (mkConst ``Ch.Meaning.Fix.Generator.Row.none) (toExpr count)
    let table ← mkListLit rowType tables.toList
    let values := toExpr witness.toList
    let (rowsAt, witnessAt) ← withLocalDeclD `sort (mkApp (mkConst ``Fin) (toExpr count))
      fun sort => do
        let index := mkApp2 (mkConst ``Fin.val) (toExpr count) sort
        return (← mkLambdaFVars #[sort]
            (mkApp4 (mkConst ``List.getD [Level.zero]) rowType table index fallback),
          ← mkLambdaFVars #[sort]
            (mkApp4 (mkConst ``List.getD [Level.zero]) (mkConst ``Nat) values index (toExpr 1)))
    unless (← isDefEq (argument `rows) rowsAt) && (← isDefEq (argument `witness) witnessAt) do
      throwError "the rows do not fit `promote_safe`"
    (argument `certified).mvarId!.assignChecked
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr true))
    let statement ← instantiateMVars statement
    let motive := Expr.lam binder domain statement info
    (argument `stepsAt).mvarId!.assignChecked (← allSorts count motive proofs.toList)
    return .closed (← instantiateMVars (mkAppN function arguments))
  catch error =>
    return .refused #[error.toMessageData]

end RePPL.Inference.Derive.Bracket.Generator

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
