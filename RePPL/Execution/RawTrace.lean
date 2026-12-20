module

public import RePPL.Execution.Storage
public import RePPL.Execution.Primitive
public import RePPL.Execution.Observation
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.RawTrace

structure OperationRef where
  block : Nat
  operation : Nat
  deriving DecidableEq, Repr

inductive RuntimeBoundary where
  | validation
  | importData
  | invocation
  | capture
  | decoding
  | wrapper
  deriving DecidableEq, Repr

inductive EventOrigin where
  | target (operation : OperationRef)
  | runtime (boundary : RuntimeBoundary)
  | unresolved
  deriving DecidableEq, Repr

inductive EventKind where
  | stageEnter
  | stageExit
  | environmentCreated
  | frameCreated
  | callEnter
  | callReturn
  | cutSuspend
  | cutResume
  | caseSelect
  | foldBegin
  | foldSuspend
  | foldBase
  | foldResume
  | foldEnd
  | callbackEnter
  | callbackReturn
  | rowContribution
  | pathClosed
  | allocation
  | allocationRefused
  | loopExhausted
  | statusLatched
  | invalidReferenceRejected
  | chainBorrowBegin
  | chainBorrowEnd
  | primitiveRequest
  | primitiveReturn
  | primitiveRead
  | operation
  deriving DecidableEq, Repr

inductive StoreRegion where
  | argument
  | answer
  | workspace
  | chain
  | arena
  | layoutMetadata
  | allocationMetadata
  | stageSnapshot
  deriving DecidableEq, Repr

structure StoreObservation where
  region : StoreRegion
  offset : Nat
  words : Array UInt64
  ty : Option Ch.Syntax.Type.Ty := none
  stageSnapshot : Option Nat := none
  deriving DecidableEq, Repr

inductive PrimitiveAdapter where
  | rawWord
  | uniform
  deriving DecidableEq, Repr

structure ObservedFields where
  chainBorrow : Option Nat := none
  request : Option Nat := none
  primitiveOrdinal : Option Nat := none
  returnedBits : Option UInt64 := none
  adapter : Option PrimitiveAdapter := none
  stage : Option Nat := none
  activation : Option Nat := none
  parent : Option Nat := none
  pcBefore : Option Nat := none
  pcAfter : Option Nat := none
  environment : Option Nat := none
  continuation : Option Nat := none
  argument : Option Nat := none
  result : Option Nat := none
  secondaryBool : Option Bool := none
  topBefore : Option UInt64 := none
  topAfter : Option UInt64 := none
  ceiling : Option UInt64 := none
  status : Option RePPL.Execution.Observation.Status := none
  deriving DecidableEq, Repr

structure Event {owner : Identity.ArtifactInstance} (key : Identity.RunKey owner) where
  origin : EventOrigin
  occurrence : Nat
  kind : EventKind
  fields : ObservedFields
  primitive : Option (Primitive.PrimitiveEvent key) := none
  allocation : Option Storage.AllocationEvent := none
  stageSnapshot : Option Nat := none

inductive TraceAvailability where
  | unavailable
  | incomplete (recorded capacity : Nat)
  | complete
  deriving DecidableEq, Repr

structure Trace {owner : Identity.ArtifactInstance} (key : Identity.RunKey owner) where
  target : Storage.TargetKey
  events : Array (Event key)
  stores : Array StoreObservation
  stages : Array (Storage.StageSnapshot owner)
  availability : TraceAvailability

end RePPL.Execution.RawTrace

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
