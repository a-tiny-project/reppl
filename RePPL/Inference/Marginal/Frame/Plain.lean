module

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Elab.SyntheticMVars
public meta import RePPL.Ch.Syntax.Binding.Materialize.Cache
public import RePPL.Ch.Meaning.Safe.Substituted
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Instances
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Instances
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

structure Plain {α : Sort _} (raw plain : α) : Prop where
  eq : raw = plain

theorem Plain.refl {α : Sort _} (raw : α) : Plain raw raw := ⟨rfl⟩

namespace Plain

open Lean Elab Tactic Meta

meta def frameNamespaces : Array Name :=
  #[`RePPL.Inference.Marginal.Frame,
    `RePPL.Inference.Marginal.Marg,
    `RePPL.Inference.Marginal.Case,
    `RePPL.Inference.Marginal.Cell,
    `RePPL.Inference.Marginal.CellCode,
    `RePPL.Inference.Marginal.CellFamily,
    `RePPL.Inference.Marginal.CellRec,
    `RePPL.Inference.Marginal.CellStore,
    `RePPL.Inference.Marginal.CellTable,
    `RePPL.Inference.Marginal.DrawFamily,
    `RePPL.Inference.Marginal.Drawn,
    `RePPL.Inference.Marginal.Family,
    `RePPL.Inference.Marginal.KeyedStore,
    `RePPL.Inference.Marginal.KeyedTable,
    `RePPL.Inference.Marginal.Loop,
    `RePPL.Inference.Marginal.Moment,
    `RePPL.Inference.Marginal.Place,
    `RePPL.Inference.Marginal.Sequence,
    `RePPL.Inference.Marginal.TableLatent,
    `RePPL.Inference.Marginal.RecStat,
    `RePPL.Inference.Marginal.beside,
    `RePPL.Inference.Marginal.grown,
    `RePPL.Inference.Marginal.dropRow,
    `RePPL.Inference.Marginal.carried,
    `RePPL.Inference.Marginal.fixedAt,
    `RePPL.Inference.Marginal.atList,
    `RePPL.Inference.Marginal.atRows,
    ``Sum.elim]

meta def computed (head : Expr) : MetaM Bool := do
  match head with
  | .proj .. => return true
  | .const name _ =>
    return frameNamespaces.any (·.isPrefixOf name) || (← getProjectionFnInfo? name).isSome
  | _ => return false

meta partial def literalType (type : Expr) : MetaM Expr := do
  let type ← whnfCore (← instantiateMVars type)
  if ← computed type.getAppFn then
    let next ← whnf type
    if ← computed next.getAppFn then
      throwError "plain_exhibit: the type does not evaluate to a literal{indentExpr type}"
    literalType next
  else
    let mut arguments := type.getAppArgs
    for position in [0:arguments.size] do
      let argument := arguments[position]!
      if (← whnf (← inferType argument)).isConstOf ``RePPL.Ch.Syntax.Type.Ty then
        arguments := arguments.set! position (← literalType argument)
    return mkAppN type.getAppFn arguments

meta def certifiedFields (raw : Expr) (config : RePPL.Ch.Syntax.Binding.Materialize.Config) :
    MetaM (Option (Expr × Expr)) := do
  let raw ← whnfR raw
  let .const constructor _ := raw.getAppFn | return none
  let some (.ctorInfo information) := (← getEnv).find? constructor | return none
  unless isStructure (← getEnv) information.induct do return none
  let arguments := raw.getAppArgs
  unless arguments.size == information.numParams + information.numFields do return none
  let mut current := arguments
  let mut steps : Array (Nat × Expr × Expr) := #[]
  for position in [information.numParams:arguments.size] do
    let field := arguments[position]!
    let type ← whnf (← inferType field)
    if type.isConstOf ``RePPL.Ch.Syntax.Type.Ty then
      current := current.set! position (← literalType field)
    else if type.isAppOf ``RePPL.Ch.Syntax.Core.Phrase then
      let (ready, proof) ← RePPL.Ch.Syntax.Binding.Materialize.Cache.certified field config
      steps := steps.push (position, ready, proof)
  let mut proof ← mkEqRefl (mkAppN raw.getAppFn current)
  for (position, ready, step) in steps do
    let motive ← withLocalDeclD `field (← inferType ready) fun field =>
      mkLambdaFVars #[field] (mkAppN raw.getAppFn (current.set! position field))
    proof ← mkEqTrans proof (← mkCongrArg motive step)
    current := current.set! position ready
  return some (mkAppN raw.getAppFn current, proof)

syntax (name := plainExhibit) "plain_exhibit" (" unfolding" (ppSpace colGt ident)+)? : tactic

@[tactic plainExhibit] meta def evalPlainExhibit : Tactic := fun stx => do
  let callers : Array Name := match stx with
    | `(tactic| plain_exhibit unfolding $names*) => names.map (·.getId)
    | _ => #[]
  let config : RePPL.Ch.Syntax.Binding.Materialize.Config :=
    { unfoldNamespaces := frameNamespaces ++ callers }
  let mut remaining := #[]
  for goal in ← getGoals do
    if ← goal.isAssigned then continue
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``RePPL.Inference.Marginal.Frame.Plain 3 do
      remaining := remaining.push goal
      continue
    let raw := target.getArg! 1
    let plain := target.getArg! 2
    if raw.hasExprMVar then
      throwError "plain_exhibit: the derivation has not determined the program{indentExpr raw}"
    goal.withContext do
      let (ready, proof) ← match ← certifiedFields raw config with
        | some found => pure found
        | none => RePPL.Ch.Syntax.Binding.Materialize.Cache.certified raw config
      unless ← isDefEq plain ready do
        throwError "plain_exhibit: the evaluated program does not fit its place{indentExpr ready}"
      let certificate ← mkAppM ``RePPL.Inference.Marginal.Frame.Plain.mk #[proof]
      goal.assign (← mkExpectedTypeHint certificate target)
  setGoals (← remaining.filterM fun goal => return !(← goal.isAssigned)).toList

syntax (name := plainTerm) "plain% " term : term

@[term_elab plainTerm] meta def elabPlainTerm : Lean.Elab.Term.TermElab := fun stx expected? => do
  let raw ← Lean.Elab.Term.elabTermEnsuringType stx[1] expected?
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let raw ← instantiateMVars raw
  let (ready, _) ← RePPL.Ch.Syntax.Binding.Materialize.Cache.certified raw
    { unfoldNamespaces := frameNamespaces }
  return ready

end Plain

end RePPL.Inference.Marginal.Frame

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
