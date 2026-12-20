module

public import Lean.Attributes
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Attributes
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Attributes
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
import all Lean.ResolveName
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.ResolveName
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! What a module's elaboration leaves for a check to read after import: which
programs `ch def` declared, each rule it registered, each Lean term the surface
took into a program, and each term `#deliver` was given.

A `local` registration is gone once its section or file closes, and a term the
surface took from Lean is a tree like any the surface built, so neither can be
read back from the environment. Each registry records at the one place it adds
an entry, whatever the entry's reach, and the surface records each Lean term it
keeps. Both logs are exported, so an importer reads each module's entries. -/

namespace RePPL.Ch.Registry.Provenance

open Lean

/-- Marks the definitions `ch def` declares, so a check can tell a program
written in the surface from a tree built by hand. -/
initialize chDeclaredAttribute : TagAttribute ←
  registerTagAttribute `chDeclared "a program `ch def` declared"

/-- A `chDeclared` written in source is refused, so the tag is `ch def`'s, or a
macro's that expands to one. -/
initialize
  let some implementation := (← attributeMapRef.get)[`chDeclared]?
    | throw (IO.userError "no attribute `chDeclared` is registered")
  attributeMapRef.modify (·.insert `chDeclared { implementation with
    add := fun declaration syntax_ kind => do
      if syntax_.getHeadInfo matches .original .. then
        throwError "`chDeclared` is written by `ch def`: declare `{declaration}` with it"
      implementation.add declaration syntax_ kind })

/-- A rule a module registered: the attribute, the declaration, and its reach. -/
structure Registration where
  attributeName : Name
  declaration : Name
  kind : AttributeKind
  deriving Inhabited

/-- The rules each module registered, in registration order. -/
initialize registrations : SimplePersistentEnvExtension Registration (Array Registration) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
    asyncMode := .sync
  }

/-- Record that `declaration` was registered under `attributeName` with reach `kind`. -/
def record (attributeName declaration : Name) (kind : AttributeKind) : CoreM Unit :=
  modifyEnv (registrations.addEntry · { attributeName, declaration, kind })

/-- Record every registration made through `attributeName`, a registry whose
attribute is the only way to add to it, such as a simp set. Run at
initialization, after the attribute is registered. -/
def recordAttribute (attributeName : Name) : IO Unit := do
  let some implementation := (← attributeMapRef.get)[attributeName]?
    | throw (IO.userError s!"no attribute `{attributeName}` is registered")
  attributeMapRef.modify (·.insert attributeName { implementation with
    add := fun declaration syntax_ kind => do
      implementation.add declaration syntax_ kind
      record attributeName declaration kind })

/-- The package's module roots outside the library: `Tests`, which holds the test
libraries and the test driver, the top-level `Examples`, and the tools and
development scripts under `dev`. -/
def outsideRoots : List Name := [`Tests, `Examples, `dev]

/-- Whether `module` lies outside the library: an example under
`Examples`, or a module under one of `outsideRoots`. -/
def outsideLibrary (module : Name) : Bool :=
  (`Examples).isPrefixOf module || outsideRoots.contains module.getRoot

/-- Whether `module` belongs to the fresh suite, `Tests.Fresh`: models and
requests written for the generality gate. -/
def freshModule (module : Name) : Bool := (`Tests.Fresh).isPrefixOf module

/-- The Lean terms the surface kept, each with the declaration it went into. -/
initialize takenTerms : SimplePersistentEnvExtension (Name × Expr) (Array (Name × Expr)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
    asyncMode := .sync
  }

/-- The terms `#deliver` was given, each with the definition it delivered.
`#deliver` exposes its term, so the definition's value no longer shows what was
written. An entry is a claim: a check reads it only for a definition whose value is
definitionally equal to that term, which shows the two agree and not who wrote
the entry. -/
initialize deliveredTerms : SimplePersistentEnvExtension (Name × Expr) (Array (Name × Expr)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun _ => #[]
    asyncMode := .sync
  }

/-- The position a surface form is read in. -/
inductive FormPosition where
  | value
  | computation
  | statement
  deriving Inhabited, BEq, Hashable, Repr

/-- A surface form as the program wrote it: the position it is read in, its
syntax kind, and, for a named form, its head and argument count. Typed readings
of one spelling share a key, and spellings that build one tree do not. -/
structure FormKey where
  position : FormPosition
  kind : Name
  head : Name := .anonymous
  arity : Nat := 0
  deriving Inhabited, BEq, Hashable, Repr

/-- The head of a form whose name is not what makes it one. No source identifier
has a numeric component, so a program's name never reads as one of these. -/
def FormKey.binderHead : Name := .num `binder 0
@[inherit_doc binderHead] def FormKey.declaredHead : Name := .num `declared 0
@[inherit_doc binderHead] def FormKey.spliceHead : Name := .num `splice 0
@[inherit_doc binderHead] def FormKey.constructorHead : Name := .num `constructor 0
@[inherit_doc binderHead] def FormKey.drawHead : Name := .num `draw 0

/-- A declaration's first use of a form, with the bytes of the source it spans. A
form read outside any declaration, as in a theorem's statement, is marked under
the anonymous name. -/
structure FormMark where
  declaration : Name
  key : FormKey
  start : Nat
  stop : Nat
  deriving Inhabited

/-- The forms each module outside the library used, one mark per declaration and
form. The state answers whether a declaration has marked a form, so a repeat
costs one lookup. An attempt that fails restores the environment, and its marks
with it. -/
initialize formMarks :
    SimplePersistentEnvExtension FormMark (PersistentHashSet (Name × FormKey)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun seen mark => seen.insert (mark.declaration, mark.key)
    addImportedFn := fun _ => {}
    asyncMode := .sync
  }

end RePPL.Ch.Registry.Provenance

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
