module

public import Lean.Meta.Tactic.Simp.Types
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

open Lean Meta

namespace RePPL.Meta.ArmEquations

/-- The constructor at argument `major` of the left side of an arm's
statement `type`, read without instantiating its binders. -/
def armConstructor? (type : Expr) (major : Nat) : Option Name := do
  let (_, lhs, _) ← type.getForallBody.eq?
  let .const ctor _ := (← lhs.getAppArgs[major]?).getAppFn | none
  return ctor

/-- `e` rewritten by `arm`, one of the sealed `declName`'s arm copies, whose
constructor is `phrase`'s head, if it matches. The constructor is matched first,
so the arm's indices take the constructor's own spelling. An index before the
constructor is then compared at default transparency: `e` may spell it through
a definition that unfolds to the constructor's (`FiniteKey.table`, `Row.ty`),
which simp's reducible matching does not unfold. A proof among the left side's
arguments takes `e`'s proof annotated with the arm's type for it: the proof's
own type may still name a definition that unfolds to the constructor, which the
arm's type matches only by unfolding, so it is not unified, and the kernel
checks the annotation by that unfolding. The annotation gives the right side,
which reads the proof at the constructor (`Pure.left`), a well-typed term. The
step is returned only when its proof's type is `e = result` at default
transparency, and its proof is annotated with that type. -/
def rewriteByArm (arm : Name) (e phrase : Expr) (major : Nat) : MetaM (Option Simp.Step) := do
  let armConst ← mkConstWithFreshMVarLevels arm
  let (binders, _, type) ← forallMetaTelescopeReducing (← inferType armConst)
  let some (_, lhs, rhs) := type.eq? | return none
  let args := e.getAppArgs
  let lhsArgs := lhs.getAppArgs
  unless lhsArgs.size ≤ args.size do return none
  unless major < lhsArgs.size do return none
  unless ← withTransparency .default (isDefEq lhsArgs[major]! phrase) do return none
  let mut proofs : Array (Expr × Expr) := #[]
  for h : index in [:lhsArgs.size] do
    if index == major then continue
    let pattern := lhsArgs[index]
    let actual := args[index]!
    if pattern.isMVar && (← isProp (← inferType pattern)) then
      proofs := proofs.push (pattern, actual)
    else if index < major then
      unless ← withTransparency .default (isDefEq pattern actual) do return none
    else unless ← isDefEq pattern actual do
      return none
  -- The other arguments fix the proofs' types first.
  for (pattern, actual) in proofs do
    pattern.mvarId!.assign (← mkExpectedTypeHint actual (← instantiateMVars (← inferType pattern)))
  for binder in binders do
    if (← instantiateMVars binder).hasMVar then return none
  let mut proof ← instantiateMVars (mkAppN armConst binders)
  let mut result ← instantiateMVars rhs
  for extra in args[lhsArgs.size:] do
    proof ← mkCongrFun proof extra
    result := mkApp result extra
  result := result.headBeta
  let stated ← mkEq e result
  unless ← withTransparency .default (isDefEq (← inferType proof) stated) do return none
  return some (.visit { expr := result, proof? := some (← mkExpectedTypeHint proof stated) })

/-- A bound on a definition's equations, far above `Phrase.eval`'s. -/
def maxArms : Nat := 4096

/-- The simproc of a sealed `declName`'s arm copies: at an application whose
argument `major` is a constructor, the arm at that constructor rewrites it,
taking the application's proofs as they are (`rewriteByArm`). -/
def sealedArms (declName : Name) (major : Nat) : Simp.Simproc := fun e => do
  unless e.isAppOf declName do return .continue
  let some phrase := e.getAppArgs[major]? | return .continue
  let phrase ← whnfR phrase
  let .const ctor _ := phrase.getAppFn | return .continue
  let env ← getEnv
  -- `declName.arm_1 … arm_n` are consecutive, one per equation, and the
  -- first missing index ends them.
  for index in [1:maxArms + 1] do
    let some info := env.find? (declName ++ Name.mkSimple s!"arm_{index}") | return .continue
    if armConstructor? info.type major == some ctor then
      if let some step ← withNewMCtxDepth (allowLevelAssignments := true) <|
          rewriteByArm info.name e phrase major then
        return step
  return .continue

end RePPL.Meta.ArmEquations

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
