module

public import Std.Do.Triple.SpecLemmas
public import Lean.Environment
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Setup
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Setup
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! What a command's registry searches saw.

`derive` and the surface elaborator find declarations by searching registries:
templates by request, s-finiteness witnesses, continuous summaries, inner
tables and spellings. A search names no constant in the term it produces when
it finds nothing, or when it skips a candidate, so an edit that adds a
registration above a command can change that command's result while leaving
every constant it used unchanged. The notebook driver keeps such a command
current by recording what each search saw, the candidate set with its
priorities, and comparing it with what the same search sees after an edit.

This file is the recording hook and nothing else. A registry calls `record`
with the candidates it is about to search, in the order it searches them, and
returns what it would have returned anyway. With no driver recording, `record`
reads one reference and returns, and never computes the candidate set it is
handed. A registry also registers, once, how to recompute a search's
candidates from an Environment, so the driver can compare without importing
the registry.

Recording is per process and per command: the driver records a command's
elaboration (`recording`) and gets its batch when the elaboration finishes or
throws. A recording retains at most `Limits.reads` searches and
`Limits.candidates` candidates across them. A search that would pass either
limit is not retained, the batch is marked incomplete, and nothing after it
is retained; the search itself runs as it would have. An incomplete batch
never shows its command current, so the driver elaborates it again. -/

set_option autoImplicit false

namespace RePPL.Ch.Registry.Reads

open Lean

/-- One search: the registry, the key it was searched under (anonymous for a
registry with no key), and the candidates it saw, with their priorities. -/
structure Read where
  registry : Name
  key : Name
  candidates : Array (Name × Nat)
  deriving BEq, Inhabited, Repr

/-- What one recording may retain: how many searches, and how many candidates
across them. The candidates are the payload; each is one name and priority. -/
structure Limits where
  reads : Nat := 256
  candidates : Nat := 16384
  deriving Inhabited, Repr

/-- A recording's reads, and whether they are all of them. A recording that
reached a limit keeps what it had and stops retaining; its batch is
incomplete, and an incomplete batch never shows a command current. -/
structure Batch where
  reads : Array Read := #[]
  /-- Candidates retained across `reads`. -/
  retained : Nat := 0
  complete : Bool := true
  deriving Inhabited, Repr

/-- The recording in progress, with its limits, or none when nothing records. -/
structure Recording where
  limits : Limits
  batch : Batch := {}

/-- The recording of the command being elaborated, or none. -/
initialize log : IO.Ref (Option Recording) ← IO.mkRef none

/-- How each registry recomputes a search's candidates. -/
initialize readers : IO.Ref (NameMap (Environment → Name → Array (Name × Nat))) ← IO.mkRef {}

/-- Add a search to `recording`, or mark it incomplete when the search would
take it past a limit. An incomplete recording retains nothing more. -/
def Recording.add (recording : Recording) (read : Read) : Recording :=
  let batch := recording.batch
  if !batch.complete then recording
  else if batch.reads.size + 1 > recording.limits.reads ||
      batch.retained + read.candidates.size > recording.limits.candidates then
    { recording with batch := { batch with complete := false } }
  else
    let retained := batch.retained + read.candidates.size
    { recording with batch := { batch with reads := batch.reads.push read, retained } }

/-- Record a search, when a driver is recording and its batch is still
complete. `candidates` is computed only then, so a registry may pass the
conversion of its own state to a candidate set and pay nothing for it while
nothing records, or once a recording has stopped retaining. -/
@[inline] def record (registry key : Name) (candidates : Unit → Array (Name × Nat)) :
    BaseIO Unit := do
  if let some recording ← log.get then
    if recording.batch.complete then
      let read : Read := { registry, key, candidates := candidates () }
      log.set (some (recording.add read))

/-- Register how `registry` recomputes its candidates. A registry calls it in
its own `initialize`. -/
def registerReader (registry : Name) (read : Environment → Name → Array (Name × Nat)) : IO Unit :=
  readers.modify (·.insert registry read)

/-- Start recording a command's reads within `limits`. -/
def start (limits : Limits := {}) : BaseIO Unit := log.set (some { limits })

/-- Stop recording and return the batch: its reads in the order they
happened, and whether it holds every one. -/
def take : BaseIO Batch := do
  let batch := ((← log.get).map (·.batch)).getD {}
  log.set none
  return batch

/-- Record what `action` reads, within `limits`. The recording stops when the
action finishes, and also when it throws, so nothing records afterwards. -/
def recording {m : Type → Type} {α : Type} [Monad m] [MonadLiftT BaseIO m] [MonadFinally m]
    (action : m α) (limits : Limits := {}) : m (α × Batch) := do
  start limits
  tryFinally' action fun _ => (monadLift take : m Batch)

/-- Whether a read would see the same candidates in `env`: one registry's
observation, which says nothing of the rest of the command's context. A
registry with no reader is never unchanged. -/
def Read.unchangedIn (read : Read) (env : Environment) : BaseIO Bool := do
  let some reader := (← readers.get).find? read.registry | return false
  return reader env read.key == read.candidates

/-- Whether every search a batch holds would see the same candidates in
`env`. An incomplete batch is never current: what it did not retain could
have changed. -/
def Batch.currentIn (batch : Batch) (env : Environment) : BaseIO Bool :=
  if batch.complete then batch.reads.allM (·.unchangedIn env) else pure false

end RePPL.Ch.Registry.Reads

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
