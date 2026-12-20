module

public import Init
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Declared.Command

/-- A declared constructor, by its sort and its position among the sort's
constructors. `ch data` gives each constructor one such constant. -/
structure ConstructorName where
  sort : Nat
  index : Nat
  deriving DecidableEq, Repr

end RePPL.Ch.Syntax.Declared.Command

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
