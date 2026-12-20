module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Ch.Surface.Derived.Bool
public import RePPL.Ch.Registry.Provenance
public import RePPL.Ch.Surface
public meta import Lean.Elab.Command
public meta import Std.Do.Triple.SpecLemmas
public import Lean.Declaration
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.PatternVar
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.PatternVar
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Admission theorems for a module's programs, each checked once.

`Pure p` holds when `p.admitted` reduces to `true`. A program that names
another holds the callee's body spliced in under `Phrase.rename` or
`Phrase.weaken`, so deciding `Pure p` in the kernel unfolds every program `p`
reaches, once for each place it is named, and computes every renaming. The
traces session's predictive program reaches 112 programs, and deciding it costs
about 240 million heartbeats, nearly all of them the kernel's.

`pure_theorems` states `p.pure : Pure p` for each closed program that `ch def`
declared in this module, callees first. Each proof unfolds `p` and
`Phrase.admitted` along `p`'s own body. At each spliced callee,
`Phrase.admitted_rename` and the callee's theorem close the branch, so no
callee is unfolded. A substitution the surface writes into a body, as an inner
value's table does, is computed there. A program costs its own body once, and every consumer
cites `p.pure`. The predictive program's 112 theorems cost about 86 million
heartbeats once, half of them the kernel's, and its check then about 5 million.

A program that is not admitted, or that names a program without a theorem,
gets none, and a consumer that cites its theorem fails to find it. -/

namespace RePPL.Ch.Surface.Program.Admitted

open Lean Meta Elab Command

/-- The name of a program's admission theorem. -/
def theoremName (program : Name) : Name := program ++ `pure

/-- Whether a constant is a closed program: a definition whose type is a phrase. -/
def isProgram (name : Name) : MetaM Bool := do
  let some (.defnInfo info) := (← getEnv).find? name | return false
  return (← whnfR info.type).isAppOf ``Syntax.Core.Phrase

/-- The programs a program's body names. -/
def callees (program : Name) : MetaM (Array Name) := do
  let some value := (← getEnv).find? program |>.bind (·.value?) | return #[]
  value.getUsedConstants.filterM isProgram

/-- This module's programs that `ch def` declared, each after the ones it names. -/
partial def localPrograms : MetaM (Array Name) := do
  let env ← getEnv
  let declared := env.constants.map₂.toList.filterMap fun (name, _) =>
    if Registry.Provenance.chDeclaredAttribute.hasTag env name then some name else none
  let mut order := #[]
  for name in declared.toArray.qsort Name.lt do
    order ← visit name order
  return order
where
  visit (name : Name) (order : Array Name) : MetaM (Array Name) := do
    if order.contains name || ((← getEnv).getModuleIdxFor? name).isSome then return order
    unless ← isProgram name do return order
    let mut order := order
    for callee in ← callees name do
      order ← visit callee order
    return order.push name

/-- Prove and add `program.pure` from its callees' theorems. A program whose
proof fails gets no theorem. -/
def certify (program : Name) (cited : Array Name) : TermElabM Unit := do
  let state ← saveState
  try
    let statement ← Term.elabType (← `(Syntax.Core.Pure $(mkIdent program)))
    let goal ← Term.elabType (← `(Syntax.Core.Phrase.admitted $(mkIdent program) = true))
    Term.synthesizeSyntheticMVarsNoPostponing
    let statement ← instantiateMVars statement
    let goal ← instantiateMVars goal
    let mut lemmas := #[← `(Parser.Tactic.simpLemma| $(mkIdent program):ident)]
    for callee in cited do
      lemmas := lemmas.push (← `(Parser.Tactic.simpLemma| $(mkIdent (theoremName callee)):ident))
    let proof ← Term.withoutErrToSorry do
      let proof ← Term.elabTermEnsuringType (← `(by
        simp only [$lemmas,*, Syntax.Core.Phrase.admitted, Syntax.Core.Phrase.weaken, Syntax.Core.Phrase.admitted_rename, Syntax.Type.Ty.total_step,
          Syntax.Type.Fields.total_step, Syntax.Type.FieldList.total_step, Syntax.List.Declaration.fields, Derived.List.nilValue,
          Derived.List.consValue, Derived.List.viewValue, Derived.List.foldValue, Derived.List.foldBody,
          Syntax.Type.Ty.layer, Syntax.Type.Ty.layerWith, Syntax.Type.Ty.algebra, Syntax.Type.Fields.layerOver, Syntax.Type.Fields.algebraOver, Syntax.Type.Fields.at,
          Syntax.Type.Ty.sumOf, Syntax.Type.FieldList.parts, Syntax.Type.Ty.part, Syntax.Type.Ty.children, List.getD_cons_zero, List.getD_cons_succ,
          phrase_walk, Syntax.Core.Phrase.call, Syntax.Binding.Assignment.substitution,
          Syntax.Binding.Assignment.get, Syntax.Binding.Assignment.nil,
          Syntax.Binding.Assignment.id, Syntax.Binding.Substitution.empty,
          Syntax.Binding.Substitution.id, Syntax.Binding.Substitution.comp,
          Syntax.Binding.Substitution.lift, Syntax.Binding.Substitution.single,
          Bool.and_self, Bool.and_true, Bool.true_and])) goal
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars proof
    if proof.hasSorry || proof.hasExprMVar then
      state.restore
      return
    addDecl (.thmDecl
      { name := theoremName program, levelParams := [], type := statement, value := proof })
  catch _ =>
    state.restore

/-- `pure_theorems` states and proves `p.pure : Pure p` for each closed program
`ch def` declared in this module, from the theorems of the programs it names. -/
elab "pure_theorems" : command => liftTermElabM do
  for program in ← localPrograms do
    let cited ← callees program
    let env ← getEnv
    unless env.contains (theoremName program) do
      if cited.all fun callee => env.contains (theoremName callee) then
        withCurrHeartbeats <| certify program cited

end RePPL.Ch.Surface.Program.Admitted

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
