module

public import RePPL.Api
public import RePPL.Graphics.View
public import RePPL.Meta.ShowOption
public import Lean.Elab.Command
public meta import RePPL.Meta.ShowOption
public meta import Lean.Elab.Command
public meta import Lean.Elab.BuiltinEvalCommand
public meta import Lean.Compiler.Options
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.BuiltinEvalCommand
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.BuiltinEvalCommand
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Match
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Match
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! A file shows a value by writing its view beside itself. A page that runs
the file receives what it wrote and draws each view under the cell whose line
showed it. -/

set_option autoImplicit false

namespace RePPL.Graphics

/-- Run an expression and display its plot, interactive figure family, table, or
structured value directly under the current notebook cell (or as text in a
terminal), letting you inspect simulation results, diagnostics, and posterior
summaries live alongside your model.

Accepts a `Grammar.Family`, `Grammar.Figure`, `Grammar.Plot`, any type with a
`View` instance, or an `IO` action returning one.

**Obligations.** The expression must elaborate at a viewable type (checked as
`Grammar.Family` first, then `IO Grammar.Family`, then `Viewing` via `View`,
then `IO` of a `View` type). When `reppl.show.write` is `true`, the view must
encode without rendering errors and writes `NAME.view.json` plus any figure SVG
files beside the document.

**Surface spelling.** `#show expr` or `#show (name := "evidence") (do …)`,
where the optional `name` sets the output file stem (defaulting to the shown
identifier or `show-<line>`). -/
@[api commands]
syntax (name := showView) "#show " (atomic("(" &"name") " := " str ") ")? term : command

open Lean Elab Command Meta in
meta partial def isDoSyntax (stx : Term) : Bool :=
  match stx with
  | `(($inner)) => isDoSyntax inner
  | _ => stx.raw.isOfKind ``Lean.Parser.Term.do

open Lean Elab Command Meta in
/-- `#show VALUE` shows `View.view VALUE`, or the view of what an `IO` action
returns. The value is first read as a figure, so the figure grammar's coercions
and structure notation apply. The files are named by `(name := "NAME")`, else by
the identifier shown, else by the command's line. -/
@[command_elab showView] meta def elabShow : CommandElab := fun stx => withRef stx do
  let writeBool := reppl.show.write.get (← getOptions)
  let row := ((← getFileMap).toPosition (stx.getPos?.getD 0)).line
  let (value, nameStr) ← match stx with
    | `(#show (name := $name:str) $value:term) => pure (value, name.getString)
    | `(#show $value:ident) =>
        pure ((value : Term), toString value.getId.eraseMacroScopes)
    | `(#show $value:term) => pure (value, s!"show-{row}")
    | _ => throwUnsupportedSyntax
  let direct ← `(RePPL.Graphics.Viewing.figure ($value : RePPL.Graphics.Grammar.Family))
  let made ← `(RePPL.Graphics.Viewing.figure <$> ($value : IO RePPL.Graphics.Grammar.Family))
  let viewed ← `((RePPL.Graphics.View.view ($value) : RePPL.Graphics.Viewing))
  let action ← `((do return RePPL.Graphics.View.view (← ($value)) : IO RePPL.Graphics.Viewing))
  let candidates : Array (Term × Bool) :=
    if isDoSyntax value then
      #[(made, true), (action, true), (direct, false), (viewed, false)]
    else
      #[(direct, false), (made, true), (viewed, false), (action, true)]
  withoutModifyingEnv do
    let rawName := Name.mkSimple s!"_reppl_show_eval_{row}"
    let ioUnit := mkApp (mkConst ``IO) (mkConst ``Unit)
    let ok ← runTermElabM fun _ => do
      Term.withDeclName (mkPrivateName (← getEnv) `_show_eval) do
        withSaveInfoContext do
          let tryElab (candidate : Term) : TermElabM (Option Expr) := do
            let saved ← saveState
            let priorMsgs ← Core.getMessageLog
            try
              Core.resetMessageLog
              let expr ← Term.withoutErrToSorry <| Term.withSynthesize <| Term.elabTerm candidate none
              let expr ← instantiateMVars expr
              if !expr.hasSyntheticSorry && !(← Core.getMessageLog).hasErrors then
                let msgs ← Core.getMessageLog
                Core.setMessageLog (priorMsgs ++ msgs)
                return some expr
              saved.restore
              return none
            catch _ =>
              saved.restore
              return none
          let mut chosen : Option (Expr × Bool) := none
          for (cand, isIO) in candidates do
            if let some expr ← tryElab cand then
              chosen := some (expr, isIO)
              break
          let some (viewExpr, isIO) := chosen
            | do
              let _ ← Term.withSynthesize <| Term.elabTerm viewed none
              return false
          if viewExpr.hasSyntheticSorry then throwAbortTerm
          if viewExpr.hasFVar then
            let fvarIds := (Lean.collectFVars {} viewExpr).fvarIds
            let fvarMsg := MessageData.andList (fvarIds.map fun fvarId => m!"`{Expr.fvar fvarId}`").toList
            let plural := if fvarIds.size == 1 then "" else "s"
            throwError m!"Cannot evaluate, contains free variable{plural} {fvarMsg}"
          let nameExpr := mkStrLit nameStr
          let lineExpr := mkNatLit row
          let writeExpr := mkConst (if writeBool then ``Bool.true else ``Bool.false)
          let saveExpr ←
            if isIO then
              let saveCont ← withLocalDeclD `view (mkConst ``RePPL.Graphics.Viewing) fun v => do
                mkLambdaFVars #[v]
                  (mkApp4 (mkConst ``RePPL.Graphics.Viewing.save) v nameExpr lineExpr writeExpr)
              mkAppM ``Bind.bind #[viewExpr, saveCont]
            else
              pure (mkApp4 (mkConst ``RePPL.Graphics.Viewing.save) viewExpr nameExpr lineExpr writeExpr)
          let defView := mkDefViewOfDef { isUnsafe := false, visibility := .private, computeKind := .meta }
            (← `(Parser.Command.definition|
                  def $(mkIdent (`_root_ ++ rawName)) : IO Unit := $(← Term.exprToSyntax saveExpr)))
          withOptions (fun opts =>
              if Elab.inServer.get opts then
                Compiler.compiler.checkMeta.set opts false
              else
                Compiler.compiler.relaxedMetaCheck.set opts true) do
          withOptions (Compiler.compiler.postponeCompile.set · false) do
            Term.elabMutualDef #[] { header := "" } #[defView]
          return true
    if ok then
      elabEvalCore false stx (mkIdent rawName) (some ioUnit)

end RePPL.Graphics

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
