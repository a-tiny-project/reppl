module

public import RePPL.Choir.Writer.Written
public import RePPL.Choir.Run.Schema
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Parser.Types
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Types
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! What a run hands its executor, and what a checker reproduces.

A candidate's manifest holds the exact written module and everything needed
to read its words: its signature, its table of atoms, its list policy, its
parameters, the attempt budget its lowering wrote into it, what its source
claims, and which build produced it. A changed atom table, list policy,
parameter schema or budget is a different artifact even where some bytes
match.

Its wire schema carries those fields under the names `argument` (optional type
key, none for closed code), `atoms` (sorted distinct strings), `claim`
(`checked_code` or `weighted_sampler` with `target` and `request`), `contract`
(`attempt_bounded`, `normalization_present`), `data` (optional policy with
`words < 2^63` and optional `input_words ≤ words`), `lowering_budget`,
`parameters` (clause-ordered controls with distinct names and context slot
`n - 1 - i`, empty when `argument` is none), `producer`, `signature`
(`argument`, `answer`), and non-empty `written` module bytes.

Two manifests agree when every field is equal: the bytes byte for byte and the
doubles bit for bit, never a digest alone (`Manifest.mismatch?`). -/

set_option autoImplicit false

open Lean

namespace RePPL.Choir.Run.Manifest

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- What the source claims of its program. A pair ending in a nonnegative
field is not evidence of a weighted-sampler claim, so the claim is read from
the elaborated source before exposure, and a source that does not say stays a
raw claim (`RePPLRun.Candidate.claimOf`). The claim is the protocol's record and
no more: which answer certified it is the source's provenance
(`RePPL.Choir.Run.Source.answer`), not the artifact's. -/
inductive Claim where
  /-- The checked code of a raw `Code` term, with raw summaries. -/
  | checkedCode
  /-- The exhibit of an answer to `request`, a weighted-sampler request, about
  the program `target`. -/
  | weightedSampler (target request : Name)
  deriving BEq, Repr, Inhabited

/-- The claim's kind in the protocol's manifest. -/
def Claim.kind : Claim → String
  | .checkedCode => "checked_code"
  | .weightedSampler .. => "weighted_sampler"

/-- Source features and execution bounds described by the artifact. Bounded
execution summarises the bounded successful sublaw, never the uncapped target
(`lowerWithin_law`); presence markers supply no additional certificate. -/
structure Contract where
  /-- The module holds a guarded loop whose attempts the budget caps. -/
  attemptBounded : Bool
  /-- The packed source contains total normalization. This conservative syntax
  marker supplies no readiness, probability-promotion or numerical-agreement
  certificate. It remains set even when a separate source proof establishes
  those applicable obligations; it does not claim the total classifier itself
  needs positive finite mass. -/
  normalizationPresent : Bool
  deriving BEq, Repr, Inhabited

/-- One written artifact and its run-manifest wire record. -/
structure _root_.RePPL.Choir.Run.Manifest where
  /-- `Packed.argument`: none for closed code, else the packed context. -/
  argument : Option Ty
  /-- The module's table of atoms, sorted and distinct. -/
  atoms : Array String
  claim : Claim
  contract : Contract
  data : Option Dialect.Limits.DataPolicy
  /-- The attempt bound the lowering wrote into the module. -/
  loweringBudget : Nat
  /-- In clause order, outermost first. -/
  parameters : Array Schema.Parameter
  /-- The build of the Lean code that elaborated, lowered and wrote it. -/
  producer : UInt64
  signature : Dialect.Signature
  /-- `Written.bytes`, exactly. -/
  written : ByteArray

/-- Two parameters are the same when their names, carriers, controls, slots
and spellings are equal and their doubles have equal bits. -/
def _root_.RePPL.Choir.Run.Schema.Parameter.same (left right : Schema.Parameter) : Bool :=
  left.name == right.name &&
    left.carrier == right.carrier &&
    left.control == right.control &&
    left.slot == right.slot &&
    left.sourceText == right.sourceText &&
    left.lower.toBits == right.lower.toBits &&
    left.default.toBits == right.default.toBits &&
    left.upper.toBits == right.upper.toBits

/-- The first field in which `found` differs from `expected`, by its protocol
name, or none when they agree in every field. -/
def mismatch? (expected found : Manifest) : Option String :=
  if expected.argument != found.argument then some "argument"
  else if expected.atoms != found.atoms then some "atoms"
  else if expected.claim != found.claim then some "claim"
  else if expected.contract != found.contract then some "contract"
  else if expected.data != found.data then some "data"
  else if expected.loweringBudget != found.loweringBudget then some "lowering_budget"
  else if expected.parameters.size != found.parameters.size ||
      !(expected.parameters.zip found.parameters).all fun (left, right) => left.same right then
    some "parameters"
  else if expected.producer != found.producer then some "producer"
  else if expected.signature != found.signature then some "signature"
  else if expected.written.data != found.written.data then some "written"
  else none

end RePPL.Choir.Run.Manifest

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
