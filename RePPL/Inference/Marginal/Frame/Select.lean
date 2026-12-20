module

public import RePPL.Inference.Marginal.Frame.View
public meta import RePPL.Inference.Marginal.Frame.View
public import RePPL.Inference.Marginal.Frame.ForceAt
public import RePPL.Inference.Marginal.Frame.Front
public import RePPL.Inference.Marginal.Frame.Tactic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Marginal.Frame.Select

open Lean Elab Tactic Meta
open RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.ForceAt
open RePPL.Inference.Marginal.Frame.Exchange
open RePPL.Inference.Marginal.Frame.Front

structure Reading where
  frame : Expr
  source : Expr
  sourceVariable : Expr
  residual : Expr
  residualTypes : Array Expr
  residualTails : Array Expr
  latentTypes : Array Expr
  latentTails : Array Expr
  value : Expr

meta def here : TacticM (Expr × Expr) := do
  let goal ← getMainGoal
  goal.withContext do
    let some judgment ← Step.judgment? goal
      | throwError "the goal is not a marginalization judgment{indentExpr (← goal.getType)}"
    return judgment

meta def readingAt (position : Nat) : TacticM Reading := do
  let (frame, source) ← here
  (← getMainGoal).withContext do
    let type ← whnf (← inferType frame)
    let (residualTypes, residualTails, _) ← View.contextTypes (type.getArg! 0)
    let (sourceTypes, sourceTails, _) ← View.contextTypes (type.getArg! 1)
    let (latentTypes, latentTails, _) ← View.contextTypes (← mkAppM ``Frame.latents #[frame])
    let substitution ← mkAppM ``Reads.subst #[← mkAppM ``Frame.reads #[frame]]
    let value ← Settle.ready
      (mkApp2 substitution sourceTypes[position]! (View.indexAt sourceTypes sourceTails position))
    let sourceVariable := mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.var) (type.getArg! 1)
      sourceTypes[position]! (View.indexAt sourceTypes sourceTails position)
    return { frame, source, sourceVariable, residual := type.getArg! 0, residualTypes, residualTails, latentTypes,
             latentTails, value }

meta def reading (name : Name) : TacticM Reading := do
  let (frame, source) ← here
  let position ← (← getMainGoal).withContext do
    let recorded ← Step.names frame source
    let some level := (List.range recorded.size).reverse.find? (recorded[·]! == name)
      | throwError "no program variable is named {name} at this step\n{← View.view frame source}"
    return recorded.size - 1 - level
  readingAt position

meta def Reading.variable? (read : Reading) : MetaM (Option Nat) := do
  if let some ("var", #[_, _, index]) ← RePPL.Ch.Surface.Print.phraseView? read.value then
    return RePPL.Ch.Surface.Print.varIndex? index
  return none

meta def Reading.latent (name : Name) (read : Reading) : MetaM Nat := do
  if let some index ← read.variable? then
    if index < read.latentTypes.size then return index
  throwError "{name} does not read one latent cell at this step\n{← View.view read.frame read.source}"

meta def cellOf (name : Name) : TacticM Expr := do
  let read ← reading name
  (← getMainGoal).withContext do
    return View.indexAt read.latentTypes read.latentTails (← read.latent name)

meta def placeOf (name : Name) : TacticM Expr := do
  let read ← reading name
  (← getMainGoal).withContext do
    let latent ← read.latent name
    let (cells, _) ← View.cellsOf (← mkAppM ``Frame.cells #[read.frame])
    let cell ← whnf cells[latent]!
    unless cell.isAppOfArity ``Cell.mk 8 do
      throwError "the cell {name} reads is not determined at this step\n{← View.view read.frame read.source}"
    Settle.ready (cell.getArg! 6)

meta def residualOf (name : Name) : TacticM Expr := do
  let read ← reading name
  (← getMainGoal).withContext do
    if let some index ← read.variable? then
      if read.latentTypes.size ≤ index then
        let position := index - read.latentTypes.size
        return mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.var) read.residual
          read.residualTypes[position]! (View.indexAt read.residualTypes read.residualTails position)
    throwError "{name} does not read one residual variable at this step\n{← View.view read.frame read.source}"

meta def keptOf (names : Array Name) : TacticM (List Bool) := do
  let mut kept : Array Nat := #[]
  let mut size := 0
  for name in names do
    let read ← reading name
    kept := kept.push (← (← getMainGoal).withContext (read.latent name))
    size := read.latentTypes.size
  if names.isEmpty then
    let (frame, _) ← here
    size := (← (← getMainGoal).withContext do
      return (← View.contextTypes (← mkAppM ``Frame.latents #[frame])).1.size)
  return (List.range size).map kept.contains

meta def under (bound replacement body : Syntax) : TacticM Unit := do
  let name := bound.getId
  evalTactic (← body.replaceM fun node =>
    pure (if node.isIdent && node.getId == name then some replacement else none))

syntax (name := withCell) "with_cell " ident " := " ident " in " tacticSeq : tactic

@[tactic withCell] meta def evalWithCell : Tactic := fun stx => do
  under stx[1] (← Term.exprToSyntax (← cellOf stx[3].getId)) stx[5]

syntax (name := withPlace) "with_place " ident " := " ident " in " tacticSeq : tactic

@[tactic withPlace] meta def evalWithPlace : Tactic := fun stx => do
  under stx[1] (← Term.exprToSyntax (← placeOf stx[3].getId)) stx[5]

syntax (name := withRead) "with_read " ident " := " ident " in " tacticSeq : tactic

@[tactic withRead] meta def evalWithRead : Tactic := fun stx => do
  under stx[1] (← Term.exprToSyntax (← residualOf stx[3].getId)) stx[5]

syntax (name := withSource) "with_source " ident " := " ident " in " tacticSeq : tactic

@[tactic withSource] meta def evalWithSource : Tactic := fun stx => do
  under stx[1] (← Term.exprToSyntax (← reading stx[3].getId).sourceVariable) stx[5]

syntax (name := withKept) "with_kept " ident " := " ident* " in " tacticSeq : tactic

@[tactic withKept] meta def evalWithKept : Tactic := fun stx => do
  let flags ← keptOf (stx[3].getArgs.map (·.getId))
  let mut thin ← `(.nil)
  for keep in flags.reverse do
    thin ← if keep then `(.keep $thin) else `(.drop $thin)
  under stx[1] thin stx[5]

meta def viewHere : TacticM MessageData := do
  let goal ← getMainGoal
  goal.withContext do
    let some (frame, source) ← Step.judgment? goal | return m!""
    View.view frame source

syntax (name := forceCell) "force_cell " ident : tactic

@[tactic forceCell] meta def evalForceCell : Tactic := fun stx => do
  let name := stx[1].getId
  let index ← Term.exprToSyntax (← cellOf name)
  let here ← viewHere
  try
    Step.withNames <| withoutRecover <| evalTactic (← `(tactic| (
      apply J.force (forces := Cells.Forced.forces (index := $index) ?forcing)
      case forcing => forced_cells)))
  catch _ =>
    throwError "force_cell: the cell {name} reads is not a root at this step, so it cannot be drawn alone\n{here}"

syntax (name := frontCell) "front_cell " ident : tactic

@[tactic frontCell] meta def evalFrontCell : Tactic := fun stx => do
  let name := stx[1].getId
  let index ← Term.exprToSyntax (← cellOf name)
  let here ← viewHere
  try
    Step.withNames <| withoutRecover <| evalTactic (← `(tactic| (
      apply J.convert (Cells.Fronted.same (index := $index) ?fronted)
      case fronted => fronted_cells)))
  catch _ =>
    throwError "front_cell: a cell before the one {name} reads depends on it, so it cannot move to the front\n{here}"

meta def refuseReturn {α : Type} (frame source : Expr) : TacticM α := do
  (← getMainGoal).withContext do
    throwError "return_cell: the value returned here is not a program variable that reads one root cell\n{← View.view frame source}"

/-- `return_cell` ends a block that returns a program variable reading a root
cell: the residual returns that cell's place, the frame after keeps that cell
and drops every other (`J.returnInto`). It refuses, with the view, when the
value returned is not such a variable. -/
syntax (name := returnCell) "return_cell" : tactic

@[tactic returnCell] meta def evalReturnCell : Tactic := fun _ => do
  evalTactic (← `(tactic| settle_frame))
  evalTactic (← `(tactic| try apply RePPL.Inference.Marginal.Frame.Leaves.J.lift))
  let (frame, source) ← here
  let some ("ret", arguments) := RePPL.Ch.Surface.Marks.phraseApp? (Step.dropScope source) | refuseReturn frame source
  let some ("var", #[_, _, index]) := RePPL.Ch.Surface.Marks.phraseApp? arguments.back! | refuseReturn frame source
  let some position := RePPL.Ch.Surface.Print.varIndex? index | refuseReturn frame source
  let read ← readingAt position
  let (place, flags) ← (← getMainGoal).withContext do
    let some latent ← read.variable? | refuseReturn frame source
    unless latent < read.latentTypes.size do refuseReturn frame source
    let (cells, _) ← View.cellsOf (← mkAppM ``Frame.cells #[read.frame])
    let cell ← whnf cells[latent]!
    unless cell.isAppOfArity ``Cell.mk 8 do refuseReturn frame source
    return (← Settle.ready (cell.getArg! 6), (List.range read.latentTypes.size).map (· == latent))
  let place ← Term.exprToSyntax place
  let mut thin ← `(.nil)
  for keep in flags.reverse do
    thin ← if keep then `(.keep $thin) else `(.drop $thin)
  try
    withoutRecover <| evalTactic (← `(tactic| return_into $place keeping $thin))
  catch _ => refuseReturn frame source

end RePPL.Inference.Marginal.Frame.Select

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
