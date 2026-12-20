module

public meta import RePPL.Inference.Memo.Compile.Output
public import RePPL.Inference.Memo.Compile.Hole
public meta import RePPL.Inference.Memo.Compile.Hole
public import RePPL.Inference.Memo.Compile.Safe
public meta import RePPL.Inference.Memo.Compile.Safe
public import RePPL.Inference.Memo.Compile.Terms
public meta import RePPL.Inference.Memo.Compile.Terms
public import RePPL.Inference.Memo.Compile.CpsMeta
public meta import RePPL.Inference.Memo.Compile.CpsMeta
public import RePPL.Inference.Memo.Compile.Typed
public meta import RePPL.Inference.Memo.Compile.Typed
public import RePPL.Inference.Memo.Compile.Mass
public meta import RePPL.Inference.Memo.Compile.Mass
public import RePPL.Inference.Memo.Compile.Walk
public meta import RePPL.Inference.Memo.Compile.Walk
public import RePPL.Inference.Memo.Compile.Bundle
public meta import RePPL.Inference.Memo.Compile.Bundle
public import RePPL.Ch.Meaning.Rewrite.Prepare
public meta import RePPL.Ch.Meaning.Rewrite.Prepare
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Tactic.ElabTerm
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.ElabTerm
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-! # Compiling store passing into a derivation

`memo_compile` closes `Compiled program ?out`, assigning the translation. It
reads the program's spine by the kernel's head of each node, allocates at each
`bind (mem body) rest`, and walks the rest with `memo_walk`, which closes
`Translates reader guard hole code ?out` one rule at a time. A recursion is read as a
state loop when its body's first computation, strengthened past `again`,
rebuilds it.

The implementation is factored into cohesive submodules under
`RePPL.Inference.Memo.Compile`:
- `Hole`: hole evaluation, strengthening, renaming certification, and fallback closing
- `Safe`: totality checks and safety proof caching/discharge
- `Terms`: phrase inspection, head reduction, read abstraction, and fix materialization
- `CpsMeta`: certified stack translations at the measure grade and under promotion
- `Typed`: latent effect inference and binder synthesis for typed value translation
- `Mass`: mass-preservation proofs for translated promoted state loops (`MassMeta`)
- `Walk`: store passing through terms, values and loops
- `Bundle`: multi-store balanced bundle spine scanning and allocation compilation

The compiler is untrusted: a wrong step leaves a derivation the kernel rejects.
-/

namespace RePPL.Inference.Memo.Compile

open Lean Meta Elab Tactic
open RePPL.Ch.Surface.Strengthen

/-- Close `Compiled program ?out` by `compile`, and assign `?out` the
translation with its grades canonical (`canonicalGrades`). -/
meta def compileCanonical (goal : MVarId) : TacticM (List MVarId) := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Compiled 5 do
    throwError "memo_compile: not a compilation goal{indentExpr target}"
  withOutput goal target compile canonicalGrades

elab "memo_walk" : tactic => RePPL.Meta.Invocation.withinRun <| withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  replaceMainGoal (← withOutput goal target fun inner => do
    walk inner
    return [])

meta def compileRequested (goal : MVarId) (materialize : Bool) : TacticM (List MVarId) :=
    RePPL.Meta.Invocation.withinRun <| goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``RePPL.Ch.Meaning.Memo.Translate.Compiled 5 do
    throwError "memo_compile: not a compilation goal{indentExpr target}"
  let out := target.getArg! 4
  if out.isMVar && !materialize then return ← compileCanonical goal
  let fits (candidate : Expr) := withAssignableSyntheticOpaque (isDefEq out candidate)
  let deliver (candidate : Expr) : MetaM Unit := do
    if out.isMVar then out.mvarId!.assign candidate
    else unless ← fits candidate do
      throwError "memo_compile: the requested output differs"
  let saved ← saveState
  tryCatchRuntimeEx (do
      let raw ← mkFreshExprMVar (← inferType out)
      let innerTy := mkAppN target.getAppFn (target.getAppArgs.set! 4 raw)
      let inner ← mkFreshExprSyntheticOpaqueMVar innerTy
      let open_ ← compile inner.mvarId!
      let raw ← instantiateMVars raw
      unless out.isMVar do
        let compared ← saveState
        if ← fits raw then
          goal.assign inner
          return open_
        compared.restore
      let materialized ← try
          some <$> (RePPL.Ch.Syntax.Binding.Materialize.Cache.certified raw realizationConfig)
        catch error =>
          if error.isRuntime then throw error else pure none
      match materialized with
      | none =>
          deliver (← canonicalGrades raw)
          goal.assign inner
          return open_
      | some (ready, proof) =>
          deliver ready
          let lhsTy := mkAppN target.getAppFn (target.getAppArgs.set! 4 raw)
          let rhsTy := mkAppN target.getAppFn (target.getAppArgs.set! 4 ready)
          let family := mkAppN target.getAppFn (target.getAppArgs.set! 4 (.bvar 0))
          let same ← mkCongrArg (.lam `output (← inferType raw) family .default) proof
          goal.assign (mkApp4 (mkConst ``Eq.mp [Level.zero]) lhsTy rhsTy same inner)
          return open_)
    fun error => do
      saved.restore
      throw error

elab "memo_compile" : tactic => do replaceMainGoal (← compileRequested (← getMainGoal) false)

elab "memo_compile_ready" : tactic => do replaceMainGoal (← compileRequested (← getMainGoal) true)

attribute [law_rewrite realize mem (compiler := memo_compile_ready)] RePPL.Ch.Meaning.Memo.Translate.Compiled.lawRefines

/-- Close `LawRefines program ?prepared` by preparing `program`
(`Rewrite.Prepare`): a bound thunk or abstraction is put for its binder and
what forces it reduces, so a recursive table's fetch stands as a promoted
`fix` at each read. Named codes are leaves, so they keep their names. -/
meta def prepareRequested (goal : MVarId) : MetaM Unit := goal.withContext do
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOf ``RePPL.Ch.Meaning.Rewrite.LawRefines do
    throwError "memo_compile: not a rewrite goal{indentExpr target}"
  let arguments := target.getAppArgs
  let outcome ← RePPL.Ch.Meaning.Rewrite.Prepare.run arguments[arguments.size - 2]!
    (stepNames := #[``RePPL.Ch.Meaning.Rewrite.Pass.returning, ``RePPL.Ch.Meaning.Rewrite.Pass.forcing])
  unless ← withAssignableSyntheticOpaque (isDefEq arguments[arguments.size - 1]! outcome.prepared.phrase) do
    throwError "memo_compile: the prepared program has another type"
  goal.assign outcome.prepared.proof

/-- Close `∃ out, Compiled program out ∧ LawRefines out ?prepared`: compile,
then prepare the compilation. -/
elab "memo_compile_prepared" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← whnfR (← instantiateMVars (← goal.getType))
    let (``Exists, #[type, predicate]) := target.getAppFnArgs
      | throwError "memo_compile: not an existential compilation{indentExpr target}"
    let out ← mkFreshExprMVar type
    let (``And, #[left, right]) := (← whnfR (predicate.beta #[out])).getAppFnArgs
      | throwError "memo_compile: not a compilation and a rewrite{indentExpr target}"
    let compiles ← mkFreshExprSyntheticOpaqueMVar left
    let refines ← mkFreshExprSyntheticOpaqueMVar right
    let open_ ← compileRequested compiles.mvarId! true
    let outVal ← instantiateMVars out
    let usesBundle := !(← RePPL.Inference.Core.Decompose.Select.mentionedConstructs
      #[``RePPL.Ch.Meaning.Memo.Recursive.certifiedFetchCode] outVal).isEmpty
    if usesBundle then
      let refTy ← instantiateMVars (← refines.mvarId!.getType)
      let refArgs := refTy.getAppArgs
      unless ← withAssignableSyntheticOpaque (isDefEq refArgs[refArgs.size - 1]! outVal) do
        throwError "memo_compile: the bundled program has another type"
      refines.mvarId!.assign (← mkAppM ``RePPL.Ch.Meaning.Rewrite.LawRefines.refl #[outVal])
    else
      prepareRequested refines.mvarId!
    let .sort level ← whnf (← inferType type) | throwError "memo_compile: not a type{indentExpr type}"
    goal.assign (mkApp4 (mkConst ``Exists.intro [level]) type predicate out
      (mkApp4 (mkConst ``And.intro) left right compiles refines))
    replaceMainGoal open_

attribute [law_rewrite realize memRec (compiler := memo_compile_prepared) (priority := 2)]
  RePPL.Ch.Meaning.Memo.Translate.Compiled.prepared_lawRefines

attribute [safe_rule] RePPL.Ch.Meaning.Memo.Recursive.certifiedFetch_safe
  RePPL.Ch.Meaning.Memo.Recursive.certifiedFetchCode_safe

attribute [church] RePPL.Ch.Meaning.Memo.Recursive.certifiedFetch_safe
  RePPL.Ch.Meaning.Memo.Recursive.certifiedFetchCode_safe


end RePPL.Inference.Memo.Compile

namespace RePPL.Inference.Memo

open Ch.Syntax.Core Ch.Syntax.Type

/-- Pair the translated code with the derivation that produced it.
The default proof runs `memo_compile_ready`. The caller may also supply
a different derivation of `Compiled source out`. -/
def compile {Γ : Ctx} {grade : Grade} {ty : Ty} (source : Code Γ grade ty) {out : Code Γ grade ty}
    (proof : Ch.Meaning.Memo.Translate.Compiled source out := by memo_compile_ready) :
    {result // Ch.Meaning.Memo.Translate.Compiled source result} :=
  ⟨out, proof⟩

end RePPL.Inference.Memo

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
