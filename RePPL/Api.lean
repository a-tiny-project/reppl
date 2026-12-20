module

public import Lean.Attributes
public meta import Lean.Attributes
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Attributes
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Attributes
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

namespace RePPL.Api

open Lean

/-- A declaration grouped by `@[api group]` for the symbol index. -/
meta structure Entry where
  group : Name
  declaration : Name
  deriving Inhabited

meta initialize apiExtension : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

meta initialize registerBuiltinAttribute {
  name := `api
  descr := "use `@[api group]` to group a declaration in the symbol index"
  applicationTime := .afterTypeChecking
  add := fun declaration syntax_ attributeKind => do
    unless attributeKind == .global do
      throwError "{declaration}: `@[api]` is not local or scoped"
    let group ← match syntax_[1].getOptional? with
      | some argument =>
          unless argument.isIdent do
            throwError "{declaration}: `@[api group]` takes the name of a group"
          pure argument.getId
      | none => throwError "{declaration}: `@[api group]` takes the name of a group"
    modifyEnv (apiExtension.addEntry · { group, declaration })
}

/-- The declarations tagged `@[api group]`: modules in import order, and each
module's declarations in the order it tags them. -/
meta def entries (environment : Environment) : Array Entry := apiExtension.getState environment

end RePPL.Api

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
