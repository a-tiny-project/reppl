module

public import RePPL.Inference.Marginal.Frame.Store
public import RePPL.Inference.Marginal.Frame.Select
public meta import RePPL.Inference.Marginal.Frame.Select
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Marginal.Frame.Store.Script

open Lean Elab Tactic Meta
open RePPL.Inference.Marginal.Frame

/-- `store_cell x` restates the root cell the program variable `x` reads as a
cell of its family's store, holding the statistic (`Cells.Stored.same`), and
leaves every other cell as it is. -/
syntax (name := storeCell) "store_cell " ident : tactic

@[tactic storeCell] meta def evalStoreCell : Tactic := fun stx => do
  let name := stx[1].getId
  let read ← Select.reading name
  let position ← (← getMainGoal).withContext (read.latent name)
  let here ← Select.viewHere
  let mut certificate ← `(RePPL.Inference.Marginal.Frame.Store.Cells.Stored.store
    (RePPL.Inference.Marginal.Frame.Store.Cells.Stored.refl _))
  for _ in [0:position] do
    certificate ← `(RePPL.Inference.Marginal.Frame.Store.Cells.Stored.keep $certificate)
  try
    Step.withNames <| withoutRecover <| evalTactic (← `(tactic|
      apply RePPL.Inference.Marginal.Frame.Exchange.J.convert
        (RePPL.Inference.Marginal.Frame.Store.Cells.Stored.same $certificate)))
  catch _ =>
    throwError "store_cell: the cell {name} reads is not a root of a cell family at this step\n{here}"

/-- `hold_cell x in F` puts the residual variable the program variable `x`
reads back among the latents, as a cell of `F`'s store holding that value
(`Frame.hold_same`). After it `x` reads the cell, so a loop whose frame keeps
the cell closes after a turn that drew it. It refuses, with the view, when
`x` does not read one residual variable. -/
syntax (name := holdCell) "hold_cell " ident " in " term : tactic

@[tactic holdCell] meta def evalHoldCell : Tactic := fun stx => do
  let name := stx[1].getId
  let family : Term := ⟨stx[3]⟩
  let held ← Select.residualOf name
  let index ← Term.exprToSyntax held.appArg!
  Step.withNames <| evalTactic (← `(tactic|
    apply RePPL.Inference.Marginal.Frame.Exchange.J.convert
      (RePPL.Inference.Marginal.Frame.Store.Frame.hold_same $family $index _)))

end RePPL.Inference.Marginal.Frame.Store.Script

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
