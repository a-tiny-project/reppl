module
public import Lean.Meta.Basic
import RePPL.Ch.Registry.Provenance
public meta import RePPL.Ch.Registry.Provenance
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Supplied fetches for recursive tables

`@[memo_fetch]` registers a theorem concluding
`Ch.Meaning.Memo.Recursive.Supplies keyed order rank body code`: a fetch `code`
that a library supplies for the recursive tables whose body unifies with
`body`. `memo_compile` tries the registered fetches at a recursive table, in
registration order, before it builds the fetch from the body's own step. -/

namespace RePPL.Inference.Memo.FetchAttr

open Lean Meta

/-- The registered supplied fetches, in registration order. -/
initialize memoFetchExtension : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := Array.push
  }

initialize registerBuiltinAttribute {
  name := `memo_fetch
  descr := "register a fetch a library supplies for a recursive table, a theorem \
    `… → Supplies keyed order rank body code`, which `memo_compile` tries before the body's own fetch"
  applicationTime := .afterCompilation
  add := fun declName stx attributeKind => do
    Attribute.Builtin.ensureNoArgs stx
    let type := (← getConstInfo declName).type
    let supplies ← MetaM.run' <| forallTelescope type fun _ conclusion =>
      return conclusion.isAppOf `RePPL.Ch.Meaning.Memo.Recursive.Supplies
    unless supplies do
      throwError "{declName}: `@[memo_fetch]` needs a statement `… → Supplies keyed order rank body code`"
    memoFetchExtension.add declName attributeKind
    RePPL.Ch.Registry.Provenance.record `memo_fetch declName attributeKind
}

/-- The registered supplied fetches, in registration order. -/
def memoFetches (environment : Environment) : Array Name :=
  memoFetchExtension.getState environment

end RePPL.Inference.Memo.FetchAttr

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
