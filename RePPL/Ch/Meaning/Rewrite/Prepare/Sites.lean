module

public import RePPL.Ch.Meaning.Rewrite.Prepare
public import RePPL.Ch.Surface.Sites
public meta import RePPL.Ch.Meaning.Rewrite.Prepare
public meta import RePPL.Ch.Surface.Sites
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Data.NameMap.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.NameMap.Basic
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Eqns
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Eqns
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public meta section

/-! # A `ch def`'s binders across preparation

A script names a binder by the name its author wrote, which resolves to a site
of the stored program (`Surface.Sites.writtenSites`): an origin. Preparation
(`Prepare.run`, with the surface's binder marks as its binder keys and a loop's
mark as a node key) numbers each mark where it starts and moves a binder's mark
where each step sends it, so each origin comes back with the set of its
occurrences in the prepared program. A step may copy a binder, so an origin can
have several occurrences, and a binder preparation removed has none. `moves`
holds that relation for every site of every name the stored program binds. -/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Rewrite.Prepare.Sites

open Lean Meta
open RePPL.Ch.Surface Surface.Sites

/-- A written binder's site in the stored program and its occurrences in the
prepared one, each a site as `Surface.Sites` counts it. -/
structure Move where
  name : Name
  kind : SiteKind
  site : List Nat
  occurrences : Array (List Nat)
  deriving Inhabited

/-- The written names for which a program has binding sites. -/
def binderNames (phrase : Expr) : Array Name :=
  (writtenSites .anonymous phrase).foldl (init := #[]) fun names site =>
    if site.name.isAnonymous || names.contains site.name then names else names.push site.name

/-- The occurrences of the marks that make `site` a site of `name`: a binder's
mark on a slot of the node at `site`, or a loop's mark on that node. -/
def occurrencesAt (origins : Array Origin) (name : Name) (kind : SiteKind) (site : List Nat) :
    Array (List Nat) :=
  origins.foldl (init := #[]) fun found origin =>
    let marks := match origin.carrier, kind with
      | .node, .foldInitial | .node, .foldElement => origin.path == site
      | .slot, .foldInitial | .slot, .foldElement => false
      | .slot, _ => origin.path.dropLast == site &&
          origin.entries.any fun (key, value) => key == Surface.Core.binderKey && value == .ofName name
      | .node, _ => false
    if !marks then found else
    let sites := match origin.carrier with
      | .slot => origin.occurrences.map List.dropLast
      | .node => origin.occurrences
    sites.foldl (init := found) fun found site => if found.contains site then found else found.push site

/-- A declaration's program, prepared, with each of its binders' moves. -/
structure Prepared where
  declaration : Name
  outcome : Outcome
  moves : Array Move

/-- Prepare `declaration`'s program beneath its parameters and relate each
binder's sites to their occurrences. -/
def prepareDeclaration (declaration : Name) : MetaM Prepared := do
  let some info := (← getEnv).find? declaration
    | throwError "`{declaration}` is not a declaration"
  let some value := info.value? (allowOpaque := true)
    | throwError "`{declaration}` has no program to read: it is not a definition"
  lambdaTelescope value fun _ program => do
    let outcome ← run program
      (binderKeys := Surface.Marks.binderKeys)
      (nodeKeys := #[Surface.Core.foldKey])
    let moves := (writtenSites declaration program).map fun binder =>
      let ⟨_, site, kind, name⟩ := binder
      { name, kind, site, occurrences := occurrencesAt outcome.origins name kind site : Move }
    return { declaration, outcome, moves }

/-- The sites a written name has in the stored program, each with its
occurrences in the prepared one. -/
def Prepared.sites (prepared : Prepared) (name : Name) : MetaM (Array Move) := do
  let moves := prepared.moves.filter (·.name == name)
  if moves.isEmpty then
    throwError "`{name}` names no binder in `{prepared.declaration}`"
  return moves

/-- `#prepared_sites d with x, y` prepares the `ch def` `d` and reports each
named binder's sites with their occurrences after preparation. -/
syntax (name := preparedSitesCommand) "#prepared_sites " ident " with " ident,+ : command

open Elab Command in
@[command_elab preparedSitesCommand] def elabPreparedSites : CommandElab := fun stx => do
  let `(#prepared_sites $declaration:ident with $names,*) := stx | throwUnsupportedSyntax
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
  liftTermElabM do
    let prepared ← prepareDeclaration name
    let lines ← names.getElems.mapM fun written => withRef written do
      let binder := written.getId.eraseMacroScopes
      let moves ← prepared.sites binder
      let listed := moves.toList.map fun move =>
        let occurrences := ", ".intercalate (move.occurrences.toList.map toString)
        s!"{move.site} ↦ \{{occurrences}}"
      return s!"{binder}: {"; ".intercalate listed}"
    logInfo m!"{"\n".intercalate lines.toList}"

end RePPL.Ch.Meaning.Rewrite.Prepare.Sites

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
