module

public import RePPL.Ch.Syntax.Type
public meta import RePPL.Ch.Surface
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Data.NameMap.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.NameMap.Basic
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

namespace RePPL.Choir.Experiment

structure ResultFields (_result : Ch.Syntax.Type.Ty) where
  entries : List (List Nat × String) := []
  deriving Inhabited

open Lean Meta Elab Tactic in
meta partial def ResultFields.resultFieldEntries (type : Expr) (path : List Nat := [])
    (fuel : Nat := Ch.Surface.Core.depthLimit) : MetaM (List (List Nat × String)) := do
  match fuel with
  | 0 => throwError "experiment result fields exceed the type spelling depth"
  | fuel + 1 =>
      if let some fields ← Ch.Surface.Core.recordFields? type then
        let mut entries := []
        for index in [:fields.size] do
          let (name, field) := fields[index]!
          let fieldPath :=
            path ++ List.replicate index 1 ++ (if index + 1 < fields.size then [0] else [])
          entries := entries ++ [(fieldPath, name)] ++
            (← resultFieldEntries field fieldPath fuel)
        return entries
      let type ← whnf (← instantiateMVars type)
      match type.getAppFnArgs with
      | (``Ch.Syntax.Type.Ty.product, #[left, right]) =>
          return (← resultFieldEntries left (path ++ [0]) fuel) ++
            (← resultFieldEntries right (path ++ [1]) fuel)
      | _ => return []

open Lean Meta Elab Tactic in
elab "experiment_fields" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let (``ResultFields, #[result]) := target.getAppFnArgs
    | throwError "experiment_fields expects result field metadata"
  let entries ← ResultFields.resultFieldEntries result
  (← getMainGoal).assign (← mkAppOptM ``ResultFields.mk #[some result, some (toExpr entries.eraseDups)])
  replaceMainGoal []

end RePPL.Choir.Experiment

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
