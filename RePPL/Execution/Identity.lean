module

public import Std.Sync.Mutex
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Identity

inductive BackendKey where
  | nativeCPU
  | accyCPU
  | accyCUDA (device : Nat)
  | accyMetal
  deriving DecidableEq, Repr

inductive ScalarPrecision where
  | f64
  | f32
  deriving DecidableEq, Repr

inductive WeightMode where
  | wide
  | linear
  deriving DecidableEq, Repr

inductive NarrowingKey where
  | rounded
  | normal
  deriving DecidableEq, Repr

inductive DrawProtocol where
  | reachedXoshiro
  | deterministicAccyZero
  | modelInvocationPhilox (version : Nat) (addressLayout : ByteArray)
  deriving BEq

inductive CompilationRoute where
  | automatic
  | deterministicAccyFragment
  deriving DecidableEq, Repr

inductive CleaningPath where
  | retained
  | cleaned
  deriving DecidableEq, Repr

structure ProfileKey where
  backend : BackendKey
  drawProtocol : DrawProtocol
  weightMode : WeightMode
  narrowing : NarrowingKey
  scalarContract : String
  rounding : String
  underflow : String
  contraction : String
  reassociation : String
  libraryBinding : ByteArray
  reductionContract : ByteArray
  compilerOptions : ByteArray
  checkMode : UInt32
  scalarPrecision : ScalarPrecision := .f64
  deriving BEq

structure DataPolicyKey where
  words : Nat
  inputWords : Option Nat
  deriving DecidableEq, Repr

structure ArtifactKey where
  bytes : ByteArray
  argumentKey : String
  answerKey : String
  atoms : Array String
  dataPolicy : Option DataPolicyKey
  budget : UInt64
  route : CompilationRoute
  requestedBackend : Option (UInt32 × Int32) := none
  requestedProfile : Option ProfileKey := none
  compilerIdentity : Option ByteArray := none
  toolchainIdentity : Option ByteArray := none
  deriving BEq

structure ArtifactInstance where
  private mk ::
  key : ArtifactKey
  private invocations : Std.Mutex Nat

@[no_expose] def ArtifactInstance.freshWithKey (key : ArtifactKey) :
    BaseIO { owner : ArtifactInstance // owner.key = key } := do
  let invocations ← Std.Mutex.new 0
  return ⟨{ key, invocations }, rfl⟩

@[no_expose] def ArtifactInstance.fresh (key : ArtifactKey) : BaseIO ArtifactInstance := do
  return (← ArtifactInstance.freshWithKey key).val

@[no_expose] def ArtifactInstance.withInvocation {α : Type} (owner : ArtifactInstance)
    (invoke : Nat → IO α) : IO α := owner.invocations.atomically do
  let ordinal ← get
  set (ordinal + 1)
  invoke ordinal

structure EncodedInput where
  lanes : ByteArray
  segment : ByteArray
  atoms : Array String
  deriving BEq

structure EncodedCapture where
  typeKey : String
  codec : ByteArray
  packing : ByteArray
  input : EncodedInput
  deriving BEq

structure Capacities where
  workspaceBytes : Nat
  answerBytes : Nat
  dataWords : Option Nat
  inputWords : Option Nat
  deriving DecidableEq, Repr

structure RunKey (owner : ArtifactInstance) where
  ordinal : Nat
  viewKey : String
  narrowing : NarrowingKey := .rounded
  argument : Option EncodedInput
  capture : Option EncodedCapture
  suppliedAnswer : ByteArray
  suppliedWorkspace : ByteArray
  entryAnswer : Option ByteArray := none
  entryWorkspace : Option ByteArray := none
  initialChain : Option ByteArray
  initialCursor : Option Nat := none
  capacities : Capacities
  observedProfile : Option ProfileKey := none
  observedCleaning : Option CleaningPath := none
  deriving BEq

end RePPL.Execution.Identity

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
