module

public import RePPL.Ch.Surface.Marks
public meta import RePPL.Ch.Surface.Marks
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Data.NameMap.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.NameMap.Basic
import all Lean.Elab.Command
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Command
import all Lean.Elab.DeclModifiers
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.DeclModifiers
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Check
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Check
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public meta section

set_option autoImplicit false

/-! # Naming a binder of a `ch def` by its written name

A script names a decision about a program by the name its author wrote:
`delay x` for the latent `let x ← …`. `binderSites` resolves the name once,
against the `ch def`'s stored program and before any rule runs, to the sites
that bind it. From then on a derivation carries the site, a position in the
program, and not the name.

A site is the binding node itself, found by its path from the program: the
argument indices of `Code`, `Val` and `Phrase` applications, read through
metadata and below the declaration's Lean binders. The marks the path is read
from are the printer's (`Surface.Marks`). Names are resolved in the
declaration's own program, not inside the declarations it calls.

A loop that starts with one declaration uses its initial code for that
declaration. Several declarations bind their names inside the initial code.
Both forms keep the sites of reassignment in the step. The names used to
unpack or return the state add no sites. A name bound at two declarations
is refused, and the refusal lists them. -/

namespace RePPL.Ch.Surface.Sites

open Lean Meta Marks

open Elab in
/-- Inspect a model or an answer under its own parameters. The applied term
and its result type refer to the same local variables. -/
def withProgramParameters {α : Type} (name : Ident)
    (inspect : Name → Expr → Expr → TermElabM α) : TermElabM α := do
  let constant ← realizeGlobalConstNoOverloadWithInfo name
  let term ← mkConstWithLevelParams constant
  forallTelescope (← inferType term) fun parameters type =>
    inspect constant (mkAppN term parameters) type

/-- How a site binds its name. -/
inductive SiteKind where
  /-- `let x ← m` or `let x := v`: a `bind` whose body is marked `x`. -/
  | bind
  /-- `fun x => …`. -/
  | lambda
  /-- A loop's single declaration, represented by the initial code of `foldM`. -/
  | foldInitial
  /-- A reassignment `x ← m` or `x := v` of a loop's state, in the loop's step. -/
  | foldStep
  /-- A reassignment outside a loop's step. -/
  | reassign
  /-- A loop's element: the `foldM` that binds it. -/
  | foldElement
  /-- Any other construct whose body is marked with the name. -/
  | binder (constructor : String)
  deriving BEq, Inhabited, Repr

/-- A position in a `ch def`'s program that binds a written name. -/
structure Site where
  declaration : Name
  path : List Nat
  kind : SiteKind
  name : Name
  deriving BEq, Inhabited, Repr

def SiteKind.describe : SiteKind → String
  | .bind => "a binding"
  | .lambda => "a `fun`"
  | .foldInitial => "a loop's initial state"
  | .foldStep => "a loop's reassignment"
  | .reassign => "a reassignment"
  | .foldElement => "a loop's element"
  | .binder constructor => s!"a `{constructor}`"

/-- Whether a site declares its name, rather than reassigning it. -/
def SiteKind.declares : SiteKind → Bool
  | .foldStep | .reassign => false
  | _ => true

def Site.describe (site : Site) : String :=
  s!"{site.kind.describe} at {site.path}"

/-- Written declarations and assignments in source order. A loop mark
identifies the element and the single initializer it can declare directly.
Bindings that unpack a loop state have no independent source site. -/
partial def writtenSites (declaration : Name) (e : Expr) (path : Array Nat := #[])
    (states : List Name := []) (sites : Array Site := #[]) : Array Site :=
  match e with
  | .mdata data inner =>
      match data.find Core.foldKey with
      | some (DataValue.ofName mark) =>
          match readFoldMark mark with
          | some (declared, _, element, state) =>
              let sites := sites.push ⟨declaration, path.toList, .foldElement, element⟩
              let sites := match declared, state with
                | true, [name] => sites.push ⟨declaration, path.toList, .foldInitial, name⟩
                | _, _ => sites
              loop inner (state ++ states) sites
          | none => writtenSites declaration inner path states sites
      | _ => writtenSites declaration inner path states sites
  | .lam _ _ body _ => if path.isEmpty then writtenSites declaration body path states sites else sites
  | _ => loop e states sites
where
  loop (e : Expr) (states : List Name) (sites : Array Site) : Array Site := Id.run do
    let some (constructor, arguments) := phraseApp? e | return sites
    let mut sites := sites
    for argument in arguments do
      if let some name := writtenBinder? argument then
        let kind : SiteKind :=
          if reassignment argument then (if states.contains name then .foldStep else .reassign)
          else if constructor == "bind" then .bind
          else if constructor == "lam" then .lambda
          else .binder constructor
        sites := sites.push ⟨declaration, path.toList, kind, name⟩
    for h : index in [:arguments.size] do
      sites := writtenSites declaration arguments[index] (path.push index) states sites
    return sites

/-- The sites under `e` at `path` that bind `name`. A reassignment to a
state of an enclosing loop counts as a step. -/
def collect (name : Name) (e : Expr) (path : Array Nat) (states : Nat)
    (sites : Array (SiteKind × List Nat)) : Array (SiteKind × List Nat) :=
  let enclosing := if states == 0 then [] else [name]
  (writtenSites .anonymous e path enclosing).foldl (init := sites) fun found site =>
    if site.name == name then found.push (site.kind, site.path) else found

/-- The sites in `declaration`'s program that bind `name`. A name no binder
carries, or one two declarations bind, is refused. -/
def binderSites (declaration : Name) (name : Name) : MetaM (Array Site) := do
  let some info := (← getEnv).find? declaration
    | throwError "`{declaration}` is not a declaration"
  let some value := info.value? (allowOpaque := true)
    | throwError "`{declaration}` has no program to read: it is not a definition"
  let sites := (writtenSites declaration value).filter (·.name == name)
  if sites.isEmpty then
    throwError "`{name}` names no binder in `{declaration}`"
  let declared := sites.filter (·.kind.declares)
  if declared.size > 1 then
    let listed := "; ".intercalate (declared.toList.map Site.describe)
    throwError "`{name}` names {declared.size} binders in `{declaration}`: {listed}. A \
      decision names one binder, so rename all but one."
  return sites

/-- A decision a script makes about a program, by the names its author wrote. -/
declare_syntax_cat chDecision

/-- Keep the latent `x` symbolic instead of drawing it; the procedure that reads
the decision places each force itself. -/
syntax "delay " ident : chDecision

/-- A decision resolved to the sites it is about. -/
inductive Decision where
  | delay (sites : Array Site)
  deriving Inhabited, Repr

/-- Resolve a written decision against `declaration`'s program. A name's
refusal is reported at the name. -/
def resolveDecision (declaration : Name) (decision : TSyntax `chDecision) :
    Elab.TermElabM Decision := do
  match decision with
  | `(chDecision| delay $x:ident) =>
      withRef x do return .delay (← binderSites declaration x.getId.eraseMacroScopes)
  | _ => Elab.throwUnsupportedSyntax

def Decision.describe : Decision → String
  | .delay sites => s!"delay {"; ".intercalate (sites.toList.map Site.describe)}"

/-- `#decisions d with delay x, delay y` resolves each decision against the
`ch def` `d` and reports its sites. -/
syntax (name := decisionsCommand) "#decisions " ident " with " chDecision,+ : command

open Elab Command in
@[command_elab decisionsCommand] def elabDecisions : CommandElab := fun stx => do
  let `(#decisions $declaration:ident with $decisions,*) := stx | throwUnsupportedSyntax
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declaration
  liftTermElabM do
    let resolved ← decisions.getElems.mapM (resolveDecision name)
    logInfo m!"{"\n".intercalate (resolved.toList.map Decision.describe)}"

end RePPL.Ch.Surface.Sites

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
