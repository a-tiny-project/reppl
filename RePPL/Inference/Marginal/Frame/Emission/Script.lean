module

public import RePPL.Inference.Marginal.Frame.Emission
public import RePPL.Inference.Marginal.Frame.Exchange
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

namespace RePPL.Inference.Marginal.Frame.Emission.Script

open Lean Elab Tactic Meta
open RePPL.Inference.Marginal.Frame

/-- `restate_cell x` restates the cell the program variable `x` reads, held at
an emission's conditional, as a root of the emission's family at the moved
statistic (`Emission.rooted`), and leaves every other cell as it is.

`restate_cell x as F` restates a cell whose family's draw is `F`'s draw called
at a value as a cell of `F` at that value (`Cell.Alike.called`); the cell
keeps its place, so its statistic may read other latents. It refuses, with the
view, when the cell's draw is not `F`'s draw called at a value. -/
syntax (name := restateCell) "restate_cell " ident (&" as " term)? : tactic

@[tactic restateCell] meta def evalRestateCell : Tactic := fun stx => do
  let name := stx[1].getId
  let read ← Select.reading name
  let position ← (← getMainGoal).withContext (read.latent name)
  let family : Option (TSyntax `term) :=
    if stx[2].getNumArgs == 0 then none else some ⟨stx[2][1]⟩
  let mut certificate ← match family with
    | none => `(RePPL.Inference.Marginal.Frame.Cells.Alike.cons
        (RePPL.Inference.Marginal.Frame.Emission.Emission.rooted _ _)
        (RePPL.Inference.Marginal.Frame.Cells.Alike.refl _))
    | some family => `(RePPL.Inference.Marginal.Frame.Cells.Alike.cons
        (RePPL.Inference.Marginal.Frame.Cell.Alike.called $family _ _ ?argumentSafe ?calls _ _)
        (RePPL.Inference.Marginal.Frame.Cells.Alike.refl _))
  for _ in [0:position] do
    certificate ← `(RePPL.Inference.Marginal.Frame.Cells.Alike.cons
      (RePPL.Inference.Marginal.Frame.Cell.Alike.refl _) $certificate)
  if family.isNone then
    Step.withNames <| evalTactic (← `(tactic| apply RePPL.Inference.Marginal.Frame.Exchange.J.convert
      (RePPL.Inference.Marginal.Frame.Cells.Alike.same $certificate)))
    return
  let here ← Select.viewHere
  try
    Step.withNames <| withoutRecover <| evalTactic (← `(tactic| (
      apply RePPL.Inference.Marginal.Frame.Exchange.J.convert
        (RePPL.Inference.Marginal.Frame.Cells.Alike.same ?alike)
      case alike =>
        refine' $certificate
        case calls => rfl
        case argumentSafe => value_safe)))
  catch _ =>
    throwError "restate_cell: the cell {name} reads does not draw from the given family called at a value\n{here}"

end RePPL.Inference.Marginal.Frame.Emission.Script

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
