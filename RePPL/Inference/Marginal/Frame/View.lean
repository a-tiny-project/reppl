module

public meta import Lean.Elab.Tactic.Basic
public meta import RePPL.Ch.Surface.Print
public meta import RePPL.Ch.Surface.Call
public meta import RePPL.Ch.Syntax.Binding.Materialize.Cache
public import RePPL.Inference.Marginal.Frame.Step
public meta import RePPL.Inference.Marginal.Frame.Step
public import RePPL.Inference.Marginal.Frame.Plain
public meta import RePPL.Inference.Marginal.Frame.Plain
public import RePPL.Inference.Marginal.Frame.Settle
public meta import RePPL.Inference.Marginal.Frame.Settle
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Marginal.Frame.View

open Lean Elab Tactic Meta

meta partial def contextTypes (context : Expr) : MetaM (Array Expr × Array Expr × Option Expr) := do
  let context ← whnf context
  match context.getAppFnArgs with
  | (``List.nil, _) => return (#[], #[], none)
  | (``List.cons, #[_, ty, rest]) =>
      let (types, tails, opened) ← contextTypes rest
      return (#[ty] ++ types, #[rest] ++ tails, opened)
  | _ => return (#[], #[], some context)

meta def named (stem : String) (count : Nat) : List Name :=
  (List.range count).map fun position => Name.mkSimple s!"{stem}{count - 1 - position}"

meta def indexAt (types tails : Array Expr) (position : Nat) : Expr := Id.run do
  let ty := types[position]!
  let mut index := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Var.head) tails[position]! ty
  for outer in (List.range position).reverse do
    index := mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Var.tail) tails[outer]! ty types[outer]! index
  return index

private meta def printTerm? (expression : Expr) (render : PrettyPrinter.Delaborator.Delab) :
    MetaM (Option Format) := do
  try
    let (some term, _) ← PrettyPrinter.delabCore expression (delab := (some <$> render) <|> pure none)
      | return none
    return some (← PrettyPrinter.ppTerm term)
  catch _ => return none

meta partial def showReady (names : List Name) (value : Expr) : MetaM MessageData := do
  if let some call := RePPL.Ch.Surface.Call.read? value.consumeMData then
    if let some arguments := call.declared? then
      let shown ← arguments.toList.mapM (showReady names)
      return m!"{call.callee}({MessageData.joinSep shown ", "})"
  if (value.find? fun part => (RePPL.Ch.Surface.Under.read? part).isSome).isSome then
    match ← RePPL.Ch.Surface.Print.phraseView? value with
    | some ("pair", #[_, _, _, left, right]) =>
        return m!"({← showReady names left}, {← showReady names right})"
    | some ("projectFirst", #[_, _, _, inner]) => return m!"{← showReady names inner}.1"
    | some ("projectSecond", #[_, _, _, inner]) => return m!"{← showReady names inner}.2"
    | _ => pure ()
  let some shown ← printTerm? value (RePPL.Ch.Surface.Print.printVal names value)
    | return m!"{value}"
  return m!"{shown.pretty 4096}"

meta def showVal (names : List Name) (value : Expr) : MetaM MessageData := do
  showReady names (← Settle.ready value)

meta def showTy (ty : Expr) : MetaM MessageData := do
  RePPL.Ch.Surface.Core.ppTy (← reduce ty)

meta def contextLines (names : List Name) (types : Array Expr) (opened : Option Expr) :
    MetaM (Array MessageData) := do
  let mut lines : Array MessageData := #[]
  for name in names, ty in types do
    lines := lines.push m!"  {name} : {← showTy ty}"
  if let some rest := opened then lines := lines.push m!"  {rest}"
  return lines

meta partial def cellsOf (cells : Expr) : MetaM (Array Expr × Option Expr) := do
  let cells ← whnf cells
  match cells.getAppFnArgs with
  | (``Cells.nil, _) => return (#[], none)
  | (``Cells.cons, #[_, _, _, cell, rest]) =>
      let (more, opened) ← cellsOf rest
      return (#[cell] ++ more, opened)
  | _ => return (#[], some cells)

meta partial def familyOf (family : Expr) : MetaM Expr := do
  let family ← instantiateMVars family
  let held? : Option Expr :=
    if family.isAppOfArity ``Cell.family 4 then some family.appArg!
    else match family with
      | .proj ``Cell 1 held => some held
      | _ => none
  let some held := held? | return family
  let held ← whnf held
  if held.isAppOfArity ``Cell.mk 8 then familyOf (held.getArg! 4) else return family

meta def isRoot (statistic : Expr) : MetaM Bool := do
  match ← RePPL.Ch.Surface.Print.phraseView? statistic with
  | some ("var", #[_, _, index]) => return RePPL.Ch.Surface.Print.varIndex? index == some 0
  | _ => return false

meta def showCell (name : Name) (ty : Expr) (later residual : List Name) (cell : Expr) :
    MetaM MessageData := do
  let cell ← whnf cell
  unless cell.isAppOfArity ``Cell.mk 8 do
    return m!"{name} : {← showTy ty} ~ {cell}"
  let family ← familyOf (cell.getArg! 4)
  let place ← showVal residual (cell.getArg! 6)
  let statistic ← Settle.ready (cell.getArg! 7)
  let head := m!"{name} : {← showTy ty} ~ {family}"
  if ← isRoot statistic then return m!"{head}, root at {place}"
  return m!"{head} at {← showVal (`p :: later) statistic}, p := {place}"

meta def sourceNames (size : Nat) (frame source : Expr) : MetaM (List Name) := do
  let recorded ← Step.names frame source
  if recorded.size == size then return recorded.toList.reverse
  return named "x" size

meta def showCode (names : List Name) (source : Expr) : MetaM MessageData := do
  let source := Step.dropScope source
  if (RePPL.Ch.Surface.Marks.phraseApp? source).isNone then return m!"{source}"
  let some shown ← printTerm? source (RePPL.Ch.Surface.Print.printCode names source)
    | return m!"{source}"
  return m!"{shown}"

meta def view (frame source : Expr) : MetaM MessageData := do
  let type ← whnf (← inferType frame)
  unless type.isAppOfArity ``Frame 2 do
    throwError "frame_view: not a frame{indentExpr frame}"
  let (residualTypes, _, residualOpen) ← contextTypes (type.getArg! 0)
  let (sourceTypes, sourceTails, sourceOpen) ← contextTypes (type.getArg! 1)
  let (latentTypes, _, _) ← contextTypes (← mkAppM ``Frame.latents #[frame])
  let residual := named "r" residualTypes.size
  let latents := named "z" latentTypes.size
  let sources ← sourceNames sourceTypes.size frame source
  let (cells, cellsOpen) ← cellsOf (← mkAppM ``Frame.cells #[frame])
  let mut lines : Array MessageData := #[]
  lines := lines.push m!"source {← showCode sources source}"
  lines := lines.push m!"residual"
  lines := lines ++ (← contextLines residual residualTypes residualOpen)
  lines := lines.push (if cells.isEmpty && cellsOpen.isNone then m!"latents (none)" else m!"latents")
  for position in List.range cells.size do
    lines := lines.push m!"  {← showCell latents[position]! latentTypes[position]!
      (latents.drop (position + 1)) residual cells[position]!}"
  if let some rest := cellsOpen then lines := lines.push m!"  {rest}"
  lines := lines.push m!"reads"
  let substitution ← mkAppM ``Reads.subst #[← mkAppM ``Frame.reads #[frame]]
  for position in List.range sourceTypes.size do
    let value := mkApp2 substitution sourceTypes[position]! (indexAt sourceTypes sourceTails position)
    lines := lines.push m!"  {sources[position]!} := {← showVal (latents ++ residual) value}"
  if let some rest := sourceOpen then lines := lines.push m!"  {rest} (open)"
  return MessageData.joinSep lines.toList "\n"

syntax (name := frameView) "frame_view" : tactic

@[tactic frameView] meta def evalFrameView : Tactic := fun _ => do
  let goal ← getMainGoal
  goal.withContext do
    let some (frame, source) ← Step.judgment? goal
      | throwError "frame_view: the goal is not a marginalization judgment{indentExpr (← goal.getType)}"
    logInfo (← view frame source)

end RePPL.Inference.Marginal.Frame.View

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
