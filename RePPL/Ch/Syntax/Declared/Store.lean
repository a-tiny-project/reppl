module

public import Lean.EnvExtension
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Declared.Store

open Lean

/-- A constructor of a declaration: its sort and position, and for each argument
in source order, the sort of the child it is or `none` for a field. -/
structure Constructor where
  name : Name
  sort : Nat
  index : Nat
  arguments : Array (Option Nat)
  deriving Inhabited, Repr

/-- A declaration block: its parameter count, the constants for its children and
fields, its sorts' type constants, and each sort's constructors. -/
structure Block where
  name : Name
  parameters : Nat
  children : Name
  fields : Name
  sorts : Array Name
  constructors : Array (Array Constructor)
  deriving Inhabited, Repr

def Constructor.fieldCount (constructor : Constructor) : Nat :=
  (constructor.arguments.filter Option.isNone).size

def Constructor.children (constructor : Constructor) : Array Nat :=
  constructor.arguments.filterMap id

initialize blocks : SimplePersistentEnvExtension Block (Array Block) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
  }

def Block.find? (env : Environment) (name : Name) : Option Block :=
  (blocks.getState env).find? (·.name == name)

/-- The block and constructor a constructor constant names. -/
def constructor? (env : Environment) (name : Name) : Option (Block × Constructor) :=
  (blocks.getState env).findSome? fun block =>
    block.constructors.findSome? fun constructors =>
      (constructors.find? (·.name == name)).map (block, ·)

/-- The block and sort a sort's type constant names. -/
def sort? (env : Environment) (name : Name) : Option (Block × Nat) :=
  (blocks.getState env).findSome? fun block => (block.sorts.findIdx? (· == name)).map (block, ·)

end RePPL.Ch.Syntax.Declared.Store

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
