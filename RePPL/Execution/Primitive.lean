module

public import RePPL.Execution.Identity
public import RePPL.Execution.Word
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Primitive

structure PrimitiveEvent {owner : Identity.ArtifactInstance} (key : Identity.RunKey owner) where
  ordinal : Nat
  cursorBefore : Nat
  cursorAfter : Nat
  before : Word.WordState
  word : BitVec 64
  after : Word.WordState
  deriving DecidableEq, Repr

end RePPL.Execution.Primitive

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
