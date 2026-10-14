import RePPL.Choir.Written
import RePPL.Choir.Run.Schema

/-! What a run hands its executor, and what a checker reproduces.

A candidate's manifest holds the exact written module and everything needed
to read its words: its signature, its table of atoms, its list policy, its
parameters, the attempt budget its lowering wrote into it, what its source
claims, and which build produced it. A changed atom table, list policy,
parameter schema or budget is a different artifact even where some bytes
match. The notebook protocol states the same record field for field
(`notebook/src/protocol/manifest.zig`), and the protocol's codec encodes this
one rather than a copy of it.

Two manifests agree when every field is equal: the bytes byte for byte and the
doubles bit for bit, never a digest alone (`Manifest.mismatch?`). -/

set_option autoImplicit false

open Lean

namespace RePPL.Choir.Run

open RePPL.Ch

/-- What the source claims of its program. A pair ending in a nonnegative
field is not evidence of a weighted-sampler claim, so the claim is read from
the elaborated source before exposure, and a source that does not say stays a
raw claim (`RePPL.Choir.Run.claimOf`). The claim is the protocol's record and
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

/-- What the lowering does not discharge. Bounded execution summarises the
bounded successful sublaw, never the uncapped target (`lowerWithin_law`). -/
structure Contract where
  /-- The module holds a guarded loop whose attempts the budget caps. -/
  attemptBounded : Bool
  /-- The program normalizes, and the lowering's law for it assumes finite,
  positive mass at every input, which nothing here checks. The mark is
  conservative: it is set for every `normalize` in the packed program, whether
  or not a certificate elsewhere discharges that premise. -/
  normalizationUnresolved : Bool
  deriving BEq, Repr, Inhabited

/-- One written artifact, as `notebook/src/protocol/manifest.zig` states it. -/
structure Manifest where
  /-- `Packed.argument`: none for closed code, else the packed context. -/
  argument : Option Ty
  /-- The module's table of atoms, sorted and distinct. -/
  atoms : Array String
  claim : Claim
  contract : Contract
  lists : Option ListPolicy
  /-- The attempt bound the lowering wrote into the module. -/
  loweringBudget : Nat
  /-- In clause order, outermost first. -/
  parameters : Array Parameter
  /-- The build of the Lean code that elaborated, lowered and wrote it. -/
  producer : UInt64
  signature : Signature
  /-- `Written.bytes`, exactly. -/
  written : ByteArray

/-- Two parameters are the same when their names, carriers, controls, slots
and spellings are equal and their doubles have equal bits. -/
def Parameter.same (left right : Parameter) : Bool :=
  left.name == right.name && left.carrier == right.carrier && left.control == right.control &&
    left.slot == right.slot &&
    left.sourceText == right.sourceText && left.lower.toBits == right.lower.toBits &&
    left.default.toBits == right.default.toBits && left.upper.toBits == right.upper.toBits

/-- The first field in which `found` differs from `expected`, by its protocol
name, or none when they agree in every field. -/
def Manifest.mismatch? (expected found : Manifest) : Option String :=
  if expected.argument != found.argument then some "argument"
  else if expected.atoms != found.atoms then some "atoms"
  else if expected.claim != found.claim then some "claim"
  else if expected.contract != found.contract then some "contract"
  else if expected.lists != found.lists then some "lists"
  else if expected.loweringBudget != found.loweringBudget then some "lowering_budget"
  else if expected.parameters.size != found.parameters.size ||
      !(expected.parameters.zip found.parameters).all fun (left, right) => left.same right then
    some "parameters"
  else if expected.producer != found.producer then some "producer"
  else if expected.signature != found.signature then some "signature"
  else if expected.written.data != found.written.data then some "written"
  else none

end RePPL.Choir.Run
