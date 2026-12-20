module
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

namespace RePPL.Execution.Observation

universe u

inductive Phase where
  | compilation
  | validation
  | execution
  | observation
  deriving DecidableEq, Repr, Inhabited

inductive Classification where
  | unclassified
  | sourceFailure
  | budgetExhaustion
  | arenaMissing
  | validationRefusal
  | executionRefusal
  | observationRefusal
  deriving DecidableEq, Repr, Inhabited

structure Provenance where
  module : String
  sourceSite : Option Nat := none
  path : Option (List Nat) := none
  event : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

structure Status where
  phase : Phase
  code : Option UInt32 := none
  tag : Option UInt64 := none
  reason : Option String := none
  first : Option Provenance := none
  classification : Classification := .unclassified
  deriving DecidableEq, Repr, Inhabited

inductive Outcome (Payload : Type u) where
  | held (payload : Payload)
  | lost (status : Status)
  deriving DecidableEq, Repr

end RePPL.Execution.Observation

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
