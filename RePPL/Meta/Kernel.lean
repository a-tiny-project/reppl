module
import Lean.Meta.AppBuilder
import Lean.Meta.Tactic.AuxLemma

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Cleanup
public meta import Std.Do.Triple.SpecLemmas
public import Lean.Meta.InferType
public import Lean.Meta.WHNF
public import Lean.Meta.Tactic.Util
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! The kernel's reductions, for the steps that must not run in the elaborator.

A value that a row compiler or a reflector computes costs the elaborator's
`whnf` many times what the kernel's reduction costs: about 190 million
heartbeats against one million for the alarm's mass answer.
`kernelNormal` reads a term's data by the kernel's reduction alone, and
`kernelEquation` proves an equation that holds by that reduction, checked by
the kernel and never unified by the elaborator. `kernel_rfl` is that proof as a
tactic. -/

set_option autoImplicit false

namespace RePPL.Meta.Kernel

open Lean Meta Elab Tactic

partial def kernelNormalOnce (term : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some found := (← get)[term]? then return found
  let reduced ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) term)
  let function := reduced.getAppFn
  let normal ← if !function.isConst then pure reduced else do
    let arguments ← reduced.getAppArgs.mapM fun argument => do
      if let some found := (← get)[argument]? then return found
      if (← isProof argument) || (← isType argument) then
        modify (·.insert argument argument)
        return argument
      kernelNormalOnce argument
    pure (mkAppN function arguments)
  modify (·.insert term normal)
  return normal

/-- The kernel's normal form of a closed term. Proofs and types stay as
written, so the form is the term's data. A subterm is normalized once: a
value of syntax names its context at every node, and the contexts are one
shared term. -/
def kernelNormal (term : Expr) : MetaM Expr :=
  (kernelNormalOnce term).run' {}

/-- The kernel's weak head normal form of a term in the local context, or
nothing where the term holds a metavariable, which the kernel does not read, or
where the kernel refuses it. An interrupt is passed on. -/
def kernelWhnf? (term : Expr) : MetaM (Option Expr) := do
  let term ← instantiateMVars term
  if term.hasMVar then return none
  match Kernel.whnf (← getEnv) (← getLCtx) term with
  | .ok reduced => return some reduced
  | .error error =>
      if error matches .interrupted then throwInterruptException
      return none

/-- The branch an `if` takes, when the kernel reduces its decision to `true`
or `false`. A dependent `if` receives the proof its unfolding gives it,
`Decidable.reflects_decide`, so the branch is the term `whnf` reaches. Nothing
where `term` is no `if`, or the kernel leaves the decision open. -/
def decidedBranch? (term : Expr) : MetaM (Option Expr) := do
  let function := term.getAppFn
  let dependent := function.isConstOf ``dite
  unless dependent || function.isConstOf ``ite do return none
  let arguments := term.getAppArgs
  unless arguments.size ≥ 5 do return none
  let condition := arguments[1]!
  let instance_ := arguments[2]!
  let some decision ← kernelWhnf? (mkApp2 (mkConst ``Decidable.decide) condition instance_)
    | return none
  let chosen ←
    if decision.isConstOf ``Bool.true then pure arguments[3]!
    else if decision.isConstOf ``Bool.false then pure arguments[4]!
    else return none
  let branch := if dependent then
      mkApp chosen (mkApp2 (mkConst ``Decidable.reflects_decide) condition instance_)
    else chosen
  return some (mkAppN branch (arguments.extract 5 arguments.size)).headBeta

mutual

/-- `whnfCore`, with each `if` it meets at the head decided by the kernel
(`decidedBranch?`) and each projection's structure read by `decidedWhnf`. -/
partial def decidedCore (term : Expr) : MetaM Expr := do
  let term := term.consumeMData.headBeta
  match term.getAppFn with
  | .proj _ index whole =>
      match ← projectCore? (← decidedWhnf whole) index with
      | some field => decidedCore (mkAppN field term.getAppArgs)
      | none => whnfCore term
  | _ =>
      if let some branch ← decidedBranch? term then return ← decidedCore branch
      let reduced ← whnfCore term
      if reduced == term then return term else decidedCore reduced

/-- `whnfHeadPred`, over `decidedCore`: unfold the head while `proceed` accepts
the term. -/
partial def decidedHead (proceed : Expr → MetaM Bool) (term : Expr) : MetaM Expr := do
  let term ← decidedCore term
  unless ← proceed term do return term
  match ← unfoldDefinition? term with
  | some unfolded => decidedHead proceed unfolded
  | none => return term

/-- `whnf`, with the tests a reflector branches on decided by the kernel. A
reflector such as `buildFixChild?` reads a `Bool` test over program syntax at
each node, and the elaborator's `whnf` computes that test one matcher at a
time; here the kernel computes it, and the elaborator takes only the steps
between tests, so the form is the one `whnf` gives. Each step is a reduction,
so the result is definitionally the term. -/
partial def decidedWhnf (term : Expr) : MetaM Expr := do
  whnf (← decidedHead (fun _ => pure true) term)

end

/-- Close a goal `test = value`, where `value` is a constructor constant, when
the kernel reduces `test` to it. The proof is `Eq.refl test`, the term `rfl`
gives, so the kernel checks the same term; the elaborator's `whnf`, which reads
a test over program syntax one matcher at a time, never runs. `false` leaves the
goal as it was. -/
def reflByKernel? (goal : MVarId) : MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let target ← if target.isAppOfArity ``Eq 3 then pure target else whnfR target
  let some (type, test, value) := target.eq? | return false
  let .const name _ := value | return false
  unless (← getEnv).isConstructor name do return false
  let some reduced ← kernelWhnf? test | return false
  unless reduced.isConstOf name do return false
  goal.assign (mkApp2 (mkConst ``Eq.refl target.getAppFn.constLevels!) type test)
  return true

/-- Close a goal `left = right` when the kernel finds the two sides
definitionally equal. The proof is `Eq.refl left`, the term `rfl` gives, and the
elaborator's unifier never runs. `false` leaves the goal as it was: where it is
no equation, holds a metavariable, or the kernel finds the sides apart or
refuses them. -/
def sameByKernel? (goal : MVarId) : MetaM Bool := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  let some (type, left, right) := target.eq? | return false
  if target.hasMVar then return false
  match Kernel.isDefEq (← getEnv) (← getLCtx) left right with
  | .ok true =>
      goal.assign (mkApp2 (mkConst ``Eq.refl target.getAppFn.constLevels!) type left)
      return true
  | .ok false => return false
  | .error error =>
      if error matches .interrupted then throwInterruptException
      return false

/-- A statement with each `let` among its binders substituted into its
scope, so that the equation beneath the binders is in reach. -/
partial def unlet : Expr → Expr
  | .letE _ _ value body _ => unlet (body.instantiate1 value)
  | .forallE name domain body info => .forallE name domain (unlet body) info
  | other => other

/-- A proof of a closed statement `∀ xs, a = b` by the kernel's reduction:
the kernel checks `fun xs => Eq.refl a` against the statement as an auxiliary
lemma, so it holds exactly when `a` and `b` reduce to one term without reading
the variables. A body that is an application of a definition whose value is
an equation, as `Pure code` is `code.admitted = true`, is read through that
definition. The elaborator never compares the two sides. The lemma is
public unless its statement names a private constant, so a public definition
whose value uses it unfolds in a module that imports it. -/
def kernelEquation (statement : Expr) : MetaM Expr := do
  let statement := unlet (← instantiateMVars statement)
  let proof ← forallTelescope statement fun binders body => do
    let unfolded ← unfoldDefinition? body
    let equation := if body.eq?.isSome then body else unfolded.getD body
    let some (_, left, _) := equation.eq? | throwError "kernel_rfl: the goal is not an equation"
    mkLambdaFVars binders (← mkEqRefl left)
  let exported := !statement.getUsedConstants.any isPrivateName
  let name ← withOptions (Elab.async.set · false) <| withExporting (isExporting := exported) <|
    mkAuxLemma [] statement proof
  return mkConst name

/-- Close an equation by kernel reduction with the goal's free variables
abstracted (`kernelEquation`). A proof by `rfl` has the elaborator reduce both
sides before the kernel checks the term, and on a large exhibit that repeats
the reduction. `decide +kernel` refuses free variables, and its `+revert` asks
a `Decidable` instance over them. -/
elab "kernel_rfl" : tactic => do
  liftMetaTactic1 fun goal => do
    let goal ← goal.cleanup
    let (_, goal) ← goal.revert (clearAuxDeclsInsteadOfRevert := true)
      (← goal.getDecl).lctx.getFVarIds
    return goal
  closeMainGoalUsing `kernel_rfl fun statement _ => kernelEquation statement

end RePPL.Meta.Kernel

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
