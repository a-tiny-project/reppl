import Lean

/-! What a module's elaboration leaves for a check to read after import: which
programs `ch def` declared, each rule it registered, and each Lean term the
surface took into a program.

A `local` registration is gone once its section or file closes, and a term the
surface took from Lean is a tree like any the surface built, so neither can be
read back from the environment. Each registry records at the one place it adds
an entry, whatever the entry's reach, and the surface records each Lean term it
keeps. Both logs are exported, so an importer reads each module's entries. -/

namespace RePPL.Ch.Provenance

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

/-- The package's module roots outside the library: its test libraries `Tests`,
`RunTests`, `WriterTests` and `SlowTests`, the top-level `Examples`, the tools
and development scripts under `Tools` and `dev`, and the two test drivers. -/
def outsideRoots : List Name :=
  [`Tests, `RunTests, `WriterTests, `SlowTests, `Examples, `Tools, `dev, `TestDriver,
    `SlowTestDriver]

/-- Whether `module` lies outside the library: an example under
`RePPL.Examples`, or a module under one of `outsideRoots`. -/
def outsideLibrary (module : Name) : Bool :=
  (`RePPL.Examples).isPrefixOf module || outsideRoots.contains module.getRoot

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

end RePPL.Ch.Provenance
