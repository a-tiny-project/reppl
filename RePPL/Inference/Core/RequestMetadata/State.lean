module
public import RePPL.Inference.Core.RequestMetadata.State.RequestName

public import Lean.ScopedEnvExtension
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.InternalExceptionId
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.InternalExceptionId
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.RequestMetadata.State

open Lean

inductive Category where
  | exactSampler
  | weightedDraw
  | invariant
  | exact
  | qualified
  | obligation
  deriving BEq, Repr, Inhabited

namespace Decompose

inductive Schema where
  | weighted
  | density
  | integral
  deriving BEq, Hashable, Repr, Inhabited

end Decompose

namespace Algorithms.Command

structure RequestForm where
  answer : Name
  programs : Array Name
  observable? : Option Name := none
  reference? : Option Name := none
  count? : Option Name := none
  everywhere? : Option Name := none
  deriving Inhabited

end Algorithms.Command

inductive RequestConstruction where
  | law
  | sampler
  | population
  | move
  | interpreted
  | density
  | observableIntegral
  deriving Inhabited

/-- The programs a construction reads from its request's form, in order. -/
def RequestConstruction.programs : RequestConstruction → Nat
  | .move => 2
  | _ => 1

/-- Whether a construction reads a lane count. -/
def RequestConstruction.counted : RequestConstruction → Bool
  | .population | .move => true
  | _ => false

/-- Whether a construction reads a reference. -/
def RequestConstruction.referenced : RequestConstruction → Bool
  | .density => true
  | _ => false

def RequestConstruction.observed : RequestConstruction → Bool
  | .observableIntegral => true
  | _ => false

/-- What an answer to a request is, written for a reader who knows probability
and has not read the request's definition. A page shows these texts with the
answer. Each may hold `{answer}`, the answer's name, `{program}`, the first
program the request names, `{value}`, the type of that program's values, and
`{NAME}` for an argument the request's form names, such as `{count}`.
`` `code` `` marks code. A text left empty is not shown.

`noun` completes "`{answer}` is …". `run` says what one use of the answer
gives. `returns` names what it gives with its types. `gloss` says what the
guarantee lets the reader do, in sentences.

`characterization?` names a theorem `Sat request target witness ↔ P`. The
page then shows `P` as the statement an answer proves, in place of the
request's proposition unfolded. -/
structure Reading where
  noun : String := ""
  run : String := ""
  returns : String := ""
  gloss : String := ""
  characterization? : Option Name := none
  deriving Inhabited

structure RequestMetadata where
  key : Name
  constant : Name
  form : Algorithms.Command.RequestForm
  construction : RequestConstruction
  lawAnswer? : Option Name := none
  referenceOptional : Bool := false
  printHeads : Array Name := #[]
  explanation : String
  reading : Reading := {}
  deriving Inhabited

structure RequestFacts where
  key : Name
  category : Option Category := none
  schema? : Option Decompose.Schema := none
  plan? : Option Name := none
  deriving Inhabited

def RequestMetadata.conflicts (left right : RequestMetadata) : Bool :=
  (left.constant == right.constant && left.form.count?.isSome == right.form.count?.isSome) ||
    (left.key != right.key &&
      (left.printHeads ++ left.lawAnswer?.toArray).any
        (right.printHeads ++ right.lawAnswer?.toArray).contains)

def importRequestMetadata (rows : Array RequestMetadata) (row : RequestMetadata) :
    ImportM RequestMetadata := do
  if rows.any (·.conflicts row) then
    throw <| IO.userError s!"request_metadata: conflicting imported registration for `{row.key}`"
  return row

initialize requestMetadataExtension :
    ScopedEnvExtension RequestMetadata RequestMetadata (Array RequestMetadata) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := importRequestMetadata
    toOLeanEntry := id
    addEntry := Array.push
  }

def requestMetadata (environment : Environment) : Array RequestMetadata :=
  requestMetadataExtension.getState environment

def requestMetadataAt (environment : Environment) (key : Name) : Array RequestMetadata :=
  (requestMetadata environment).filter (·.key == key)

def requestMetadataFor? (environment : Environment) (key : Name) : Option RequestMetadata :=
  match (requestMetadataAt environment key).toList with
  | [row] => some row
  | _ => none

def requestMetadataFormFor? (environment : Environment) (constant : Name)
    (counted : Bool := false) : Option RequestMetadata :=
  (requestMetadata environment).find? fun row =>
    row.constant == constant && row.form.count?.isSome == counted

def importRequestFacts (rows : Array RequestFacts) (row : RequestFacts) : ImportM RequestFacts := do
  if rows.any (·.key == row.key) then
    throw <| IO.userError s!"request_facts: conflicting imported registration for `{row.key}`"
  return row

initialize requestFactsExtension :
    ScopedEnvExtension RequestFacts RequestFacts (Array RequestFacts) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := importRequestFacts
    toOLeanEntry := id
    addEntry := Array.push
  }

def requestFacts (environment : Environment) : Array RequestFacts :=
  requestFactsExtension.getState environment

def requestFactsFor? (environment : Environment) (key : Name) : Option RequestFacts :=
  (requestFacts environment).find? (·.key == key)

structure QualifiedPlan where
  request : Name
  form : Name
  plan : Name
  readers : Array Name := #[]
  deriving Inhabited

initialize qualifiedPlanExtension :
    SimpleScopedEnvExtension QualifiedPlan (Array QualifiedPlan) ←
  registerSimpleScopedEnvExtension { initial := #[], addEntry := Array.push }

def qualifiedPlans (environment : Environment) : Array QualifiedPlan :=
  qualifiedPlanExtension.getState environment

def qualifiedPlansAt (environment : Environment) (request form : Name) : Array QualifiedPlan :=
  (qualifiedPlans environment).filter fun row => row.request == request && row.form == form

/-- Plain-language Answer Card metadata registered for a direct or qualified
request family that is not part of the surface `Template` elaboration catalog. -/
structure RequestReading where
  key : Name
  answer : Name
  constant : Name
  guarantee? : Option Name := none
  programs : Array Name := #[]
  explanation : String
  reading : Reading
  deriving Inhabited

initialize requestReadingExtension :
    SimpleScopedEnvExtension RequestReading (Array RequestReading) ←
  registerSimpleScopedEnvExtension { initial := #[], addEntry := Array.push }

def requestReadings (environment : Environment) : Array RequestReading :=
  requestReadingExtension.getState environment

def requestReadingsAt (environment : Environment) (key : Name)
    (guarantee? : Option Name := none) : Array RequestReading :=
  (requestReadings environment).filter fun row =>
    row.key == key && (guarantee?.isNone || row.guarantee? == guarantee?)

def requestReadingByAnswer? (environment : Environment) (answer : Name) : Option RequestReading :=
  (requestReadings environment).find? (·.answer == answer)

end RePPL.Inference.Core.RequestMetadata.State

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
