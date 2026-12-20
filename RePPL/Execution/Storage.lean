module

public import RePPL.Ch.Syntax.Type
public import RePPL.Execution.Identity
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Storage

structure WideWeight where
  significandBits : UInt64
  exponentBits : UInt64
  deriving DecidableEq, Repr

structure StoredRow (ty : Ch.Syntax.Type.Ty) where
  outcomeWords : Array UInt64
  weight : WideWeight
  traversalOrdinal : Nat
  deriving DecidableEq, Repr

abbrev StoredTable (ty : Ch.Syntax.Type.Ty) := List (StoredRow ty)

structure LayoutEntry where
  owner : Ch.Syntax.Type.Ty
  sort : Nat
  constructor : Nat
  field : Ch.Syntax.Type.Ty
  fieldLanes : Nat
  children : Array Ch.Syntax.Type.Ty
  width : Nat
  deriving DecidableEq, Repr

abbrev LayoutDictionary := Array LayoutEntry

structure OwnedRecord where
  start : Nat
  layoutCode : Nat
  allocationEvent : Nat
  deriving DecidableEq, Repr

abbrev OwnershipMap := Array OwnedRecord

structure TargetKey where
  coreBytes : ByteArray
  cleaning : Identity.CleaningPath
  options : ByteArray
  layouts : LayoutDictionary
  deriving BEq

structure StageSnapshot (owner : Identity.ArtifactInstance) where
  runOrdinal : Nat
  stageSite : UInt64
  activation : UInt64
  root : UInt64
  usedTop : UInt64
  ceiling : UInt64
  commit : UInt64
  nodes : Array UInt64
  layoutAt : Array UInt64
  allocationAt : Array UInt64
  target : TargetKey

inductive AllocationKind where
  | imported
  | rolled
  deriving DecidableEq, Repr

inductive AllocationPublication where
  | unpublished
  | published
  | refused
  deriving DecidableEq, Repr

structure AllocationEvent where
  kind : AllocationKind
  publication : AllocationPublication
  start : Nat
  layoutCode : Nat
  width : Nat
  temporaryTopBefore : Option Nat
  temporaryTopAfter : Option Nat
  publishedTopBefore : Nat
  publishedTopAfter : Option Nat
  deriving DecidableEq, Repr

end RePPL.Execution.Storage

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
