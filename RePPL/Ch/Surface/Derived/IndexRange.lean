module

public import RePPL.Ch.Syntax.Core
public import Lean.Elab.SyntheticMVars
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.IndexRange

open Lean Elab Term Meta

def elabIndexRange (context : Expr) (extentSyntax : Syntax) : TermElabM (Expr × Expr) := do
  let read (type : Expr) := do
    let value ← elabTermEnsuringType extentSyntax type
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars value
  let shape ← match ← observing? (withoutErrToSorry (read (mkConst ``Nat))) with
    | some extent => mkListLit (mkConst ``Nat) [extent]
    | none => do
      let some shape ← observing? (withoutErrToSorry (read (mkConst ``Syntax.Type.Shape)))
        | throwErrorAt extentSyntax "`range` takes a static extent or shape, as in `range 3` or `range [2, 3]`"
      pure shape
  let element := mkApp (mkConst ``Syntax.Type.Ty.index) shape
  let ty := mkApp (mkConst ``Syntax.Type.Ty.list) element
  let op := mkApp (mkConst ``Syntax.Core.NullaryOp.positions) shape
  return (mkApp3 (mkConst ``Syntax.Core.Phrase.nullary) context ty op, ty)

end RePPL.Ch.Surface.Derived.IndexRange

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
