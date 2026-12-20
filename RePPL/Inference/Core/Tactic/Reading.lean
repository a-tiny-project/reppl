module

public import Lean.Elab.Tactic.ElabTerm
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Inference.Core.Tactic.ProgramEquality
public meta import Lean.Elab.Tactic.ElabTerm
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Inference.Core.Tactic.Reading

open Lean Meta Elab Tactic

/-- Contract eta wrappers on theorem arguments before instantiation places
beta redexes inside an interpreted program. Formula structure is preserved. -/
def etaReduceLawArguments (proof : Expr) : MetaM Expr :=
  Core.transform proof (post := fun term => do
    let head := term.getAppFn
    let args := term.getAppArgs
    if let .const name _ := head.consumeMData then
      if let some info := (← getEnv).find? name then
        if ← isProp info.type then
          return .done (mkAppN head (args.map Expr.eta))
    return .done term.consumeMData)

/-- The program carried by a first-order interpretation's type. -/
def readingProgram (reading : Expr) : MetaM Expr := do
  let type ← inferType reading
  let (``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation, #[_, _, _, _, _, program]) :=
    type.getAppFnArgs | throwError "expected a first-order interpretation"
  return program

/-- Transport a theorem's kernel property to another reading. Only exact kernel
occurrences are abstracted; the interpretations never meet by conversion. The
optional equality runs from the kept program to the theorem's program. -/
def transportKernelProof (proof built kept : Expr) (same? : Option Expr := none) : MetaM Expr := do
  let built ← instantiateMVars built
  let kept ← instantiateMVars kept
  let proof ← instantiateMVars proof
  if built == kept then return proof
  let conclusion ← instantiateMVars (← inferType proof)
  let builtKernel ← mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel #[built]
  let property ← withLocalDeclD `kernel (← inferType builtKernel) fun kernel => do
    mkLambdaFVars #[kernel] (conclusion.replace fun term =>
      if term == builtKernel then some kernel else none)
  let same ← match same? with
    | some same => pure same
    | none => ProgramEquality.prove (← readingProgram kept) (← readingProgram built)
  mkAppM ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_property
    #[kept, built, same, property, proof]

/-- Apply a law proved at its own reading to the goal's reading. Elaborating the
term without the goal's expected type keeps interpretation normalization out of
the application. `using` supplies the equality of the goal's program with the
law's program; otherwise they must be definitionally equal. -/
syntax (name := exactKernel) "exact_kernel " term (" using " term)? : tactic

@[tactic exactKernel] meta def elabExactKernel : Tactic := fun stx => do
  let `(tactic| exact_kernel $term $[using $same]?) := stx | throwUnsupportedSyntax
  closeMainGoalUsing `exact_kernel fun target _ => do
    let proof ← instantiateMVars (← elabTerm term none)
    let conclusion ← instantiateMVars (← inferType proof)
    let target ← instantiateMVars target
    let kernel := ``Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel
    let some source := conclusion.find? (·.isAppOfArity kernel 7)
      | throwError "exact_kernel: the theorem states no first-order kernel property"
    let some destination := target.find? (·.isAppOfArity kernel 7)
      | throwError "exact_kernel: the goal states no first-order kernel property"
    let same ← same.mapM fun term => do
      let expected ← mkEq (← readingProgram destination.appArg!) (← readingProgram source.appArg!)
      elabTermEnsuringType term expected
    let transported ← transportKernelProof proof source.appArg! destination.appArg! same
    unless ← isDefEq (← inferType transported) target do
      throwError "exact_kernel: the transported law does not prove the goal"
    return transported

/-- Transport a property of a phrase's global meaning across explicit phrase
congruence. The safety proofs stay behind the existing semantic equality. -/
def transportMeaningProof (proof built kept : Expr) (same? : Option Expr := none) : MetaM Expr := do
  let built ← etaReduceLawArguments (← instantiateMVars built)
  let kept ← instantiateMVars kept
  let proof ← etaReduceLawArguments (← instantiateMVars proof)
  if built == kept then return proof
  let conclusion ← instantiateMVars (← inferType proof)
  let property ← withLocalDeclD `meaning (← inferType built) fun meaning => do
    mkLambdaFVars #[meaning] (conclusion.replace fun term =>
      if term == built then some meaning else none)
  let same ← match same? with
    | some same => pure same
    | none => ProgramEquality.prove kept.getAppArgs[2]! built.getAppArgs[2]!
  let equality ← mkAppOptM ``Ch.Meaning.Safe.Meaning.meaning_congr
    #[some kept.getAppArgs[0]!, some kept.getAppArgs[1]!,
      some kept.getAppArgs[2]!, some built.getAppArgs[2]!,
      some kept.getAppArgs[3]!, some built.getAppArgs[3]!, some same]
  let congruence ← mkAppM ``congrArg #[property, equality]
  mkAppM ``Eq.mpr #[congruence, proof]

/-- Apply a law at its own global meaning, transporting the conclusion to the
goal's phrase before comparing their types. `using` supplies phrase equality. -/
syntax (name := exactMeaning) "exact_meaning " term (" using " term)? : tactic

@[tactic exactMeaning] meta def elabExactMeaning : Tactic := fun stx => do
  let `(tactic| exact_meaning $term $[using $same]?) := stx | throwUnsupportedSyntax
  closeMainGoalUsing `exact_meaning fun target _ => do
    let proof ← etaReduceLawArguments (← instantiateMVars (← elabTerm term none))
    let conclusion ← instantiateMVars (← inferType proof)
    let target ← instantiateMVars target
    let meaning := ``Ch.Meaning.Safe.Meaning.meaning
    let some source := conclusion.find? (·.isAppOfArity meaning 4)
      | throwError "exact_meaning: the theorem states no global meaning property"
    let some destination := target.find? (·.isAppOfArity meaning 4)
      | throwError "exact_meaning: the goal states no global meaning property"
    let same ← same.mapM fun term => do
      let expected ← mkEq destination.getAppArgs[2]! source.getAppArgs[2]!
      elabTermEnsuringType term expected
    let transported ← transportMeaningProof proof source destination same
    unless ← isDefEq (← inferType transported) target do
      throwError "exact_meaning: the transported law does not prove the goal"
    return transported

end RePPL.Inference.Core.Tactic.Reading

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
