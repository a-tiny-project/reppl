module

public import RePPL.Choir.Dialect.Limits
public import RePPL.Choir.Writer
public import RePPL.Choir.Writer.KeySpan
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! A lowered module checked and written once, against limits its caller names.

A module is checked before it is written, and written once. `Written.admit`
checks its signature, the bounds of the runtime it would compile in
(`RePPL.Choir.Dialect.Module.admit`) and its data policy, then writes it. The bounds are
an argument: Lean checks against the figures a caller states, such as
`Limits.executing` or the figures a running church runtime reports, and the
runtime that compiles the bytes checks its own again. So writing needs no
native code, and a run declaration can be written by ordinary Lake.

One refusal names every phase that can refuse a module on its way to a
program: the four this file checks, then the runtime's (`policy` and `native`),
which `Church.Native` reports. -/

set_option autoImplicit false

namespace RePPL.Choir.Writer

/-- A lowered module checked against its signature, the limits it was admitted
under and its data policy, and written: the bytes the runtime compiles, the
table of atoms their words index, and the data policy they declare. Only
`Written.admit` builds one. That the compiled program behaves as the module
means is shown by the runtime's controls. -/
structure Written (s : Dialect.Signature) where
  private mk ::
  bytes : ByteArray
  atoms : Array String
  data : Option Dialect.Limits.DataPolicy := none
  module : Dialect.Module

/-- The types a written module and its signature hold: where a refused key came
from. -/
def Written.types {s : Dialect.Signature} (written : Written s) : List RePPL.Ch.Syntax.Type.Ty :=
  s.argument :: s.answer :: (collect written.module).types

/-- Why a lowered module did not become a program, by the phase that refused
it. -/
inductive Written.Refusal where
  /-- The module's signature is `found`, and the caller asked for `expected`. -/
  | signature (found expected : Dialect.Signature)
  /-- The module is past a bound of the runtime it would compile in, found
  before it is written. -/
  | bound (refusal : RePPL.Choir.Dialect.Limits.Refusal)
  /-- A tensor literal has missing, wrong, duplicate or extra attributes. -/
  | tensorAttributes
  /-- A type of the module holds a declaration, which the runtime has no
  layout for yet, found before it is written. -/
  | declaration (ty : RePPL.Ch.Syntax.Type.Ty)
  /-- A literal has no image in the container: an integer past 64 bits, or a
  real past the largest finite double. -/
  | wire
  | data (refusal : Dialect.Limits.DataRefusal)
  | dataPolicy (written reported : Option Dialect.Limits.DataPolicy)
  /-- The runtime refused the written module, with its outcome and message. -/
  | native (outcome : UInt32) (message : String)
  /-- The module holds an operation native Choir does not declare yet. -/
  | awaiting (mnemonic : Dialect.Mnemonic)

/-- What refused, in a sentence. -/
def Written.Refusal.describe : Written.Refusal → String
  | .signature found expected =>
      s!"the module's signature is {found.describe} and not {expected.describe}"
  | .bound refusal => refusal.describe
  | .tensorAttributes => "a tensor literal must have exactly one entries attribute"
  | .declaration ty =>
      s!"the type {Dialect.typeKey ty} holds a declaration, which native Choir \
has no layout for yet"
  | .wire =>
      "a literal of the module has no image in the container: \
an integer past 64 bits or a real past the largest finite double"
  | .data refusal => refusal.describe
  | .dataPolicy written reported =>
      s!"the module was written under the data policy {repr written} and the church runtime \
reports {repr reported}"
  | .native _ message => message
  | .awaiting mnemonic =>
      s!"{mnemonic.name} has no native operation yet, so the module is not written"

private inductive WrittenTag where
  | other
  | lam
  | writtenList
  | writtenPair
  | writtenLayer
  deriving DecidableEq

private def lookupTag (env : Std.HashMap Nat WrittenTag) (level : Nat) : WrittenTag :=
  env.getD level .other

private def insertTag (env : Std.HashMap Nat WrittenTag) (level : Nat) (tag : WrittenTag) :
    Std.HashMap Nat WrittenTag :=
  match tag with
  | .other => env
  | _ => env.insert level tag

private def isWrittenTag : WrittenTag → Bool
  | .writtenList | .writtenPair | .writtenLayer => true
  | .other | .lam => false

private def isFlatListType : RePPL.Ch.Syntax.Type.Ty → Bool
  | .data [[[], [0]]] (.cons (.cons .unit (.cons elem .nil)) .nil) 0 => !elem.declared
  | _ => false

mutual

private def regionNeedsDataArena (env : Std.HashMap Nat WrittenTag) (next : Nat) :
    Dialect.Region → Bool × Nat
  | .mk arg body result =>
      let (argNeeds, next') := match arg with
        | some ty => (ty.declared, next + 1)
        | none => (false, next)
      let (bodyNeeds, env'', next'') := opsNeedsDataArena env next' body
      (argNeeds || bodyNeeds || isWrittenTag (lookupTag env'' result), next'')

private def regionsNeedsDataArena (env : Std.HashMap Nat WrittenTag) (next : Nat) :
    List Dialect.Region → Bool × Nat
  | [] => (false, next)
  | r :: rs =>
      let (rNeeds, next') := regionNeedsDataArena env next r
      let (rsNeeds, next'') := regionsNeedsDataArena env next' rs
      (rNeeds || rsNeeds, next'')

private def opsNeedsDataArena (env : Std.HashMap Nat WrittenTag) (next : Nat) :
    List Dialect.Op → Bool × Std.HashMap Nat WrittenTag × Nat
  | [] => (false, env, next)
  | .mk mnemonic operands result _ regions :: rest =>
      let (opNeeds, tag) := match mnemonic, operands with
        | .lam, [] =>
            (result.declared, if result.declared then .other else .lam)
        | .inl, [u] =>
            if isWrittenTag (lookupTag env u) then
              (true, .other)
            else if result.declared then
              match result with
              | .sum .unit (.product elem listTy) =>
                  if !elem.declared && isFlatListType listTy then (false, .writtenLayer)
                  else (true, .other)
              | _ => (true, .other)
            else
              (false, .other)
        | .pair, [a, b] =>
            if isWrittenTag (lookupTag env a) then
              (true, .other)
            else if lookupTag env b == .writtenList then
              match result with
              | .product elem listTy =>
                  if !elem.declared && isFlatListType listTy then (false, .writtenPair)
                  else (true, .other)
              | _ => (true, .other)
            else if isWrittenTag (lookupTag env b) || result.declared then
              (true, .other)
            else
              (false, .other)
        | .inr, [p] =>
            if lookupTag env p == .writtenPair then
              match result with
              | .sum .unit (.product elem listTy) =>
                  if !elem.declared && isFlatListType listTy then (false, .writtenLayer)
                  else (true, .other)
              | _ => (true, .other)
            else if isWrittenTag (lookupTag env p) || result.declared then
              (true, .other)
            else
              (false, .other)
        | .dataRoll, [l] =>
            if lookupTag env l == .writtenLayer && isFlatListType result then
              (false, .writtenList)
            else
              (true, .other)
        | .dataFold, [alg, lst] =>
            if lookupTag env alg == .lam && lookupTag env lst == .writtenList && !result.declared then
              (false, .other)
            else
              (true, .other)
        | .positions, [] => (false, .writtenList)
        | .dataUnroll, _ | .dataChain, _ | .positions, _ | .dataRoll, _ | .dataFold, _ =>
            (true, .other)
        | _, _ =>
            let consumesWritten := operands.any (fun lvl => isWrittenTag (lookupTag env lvl))
            (consumesWritten || result.declared, .other)
      let env' := insertTag env next tag
      let (regNeeds, next') := regionsNeedsDataArena env' (next + 1) regions
      let (restNeeds, env'', next'') := opsNeedsDataArena env' next' rest
      (opNeeds || regNeeds || restNeeds, env'', next'')

end

@[no_expose] def needsDataArena (s : Dialect.Signature) (module : Dialect.Module) : Bool :=
  s.argument.declared || s.answer.declared || (regionNeedsDataArena {} 1 module.entry).1

/-- Check `module` against `s`, `limits` and the data policy, then write it,
once. A caller names `s` when the program's type must be known before the
module is built. -/
@[no_expose] def Written.admit (limits : Dialect.Limits) (s : Dialect.Signature)
    (module : Dialect.Module) (data : Option Dialect.Limits.DataPolicy := none)
    (fields : List (List Nat × String) := []) (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none) : Except Written.Refusal (Written s) := do
  unless module.signature == s do throw (.signature module.signature s)
  if let some mnemonic := module.awaiting? then throw (.awaiting mnemonic)
  match module.admit limits with
  | .error (.bound refusal) => throw (.bound refusal)
  | .error .tensorAttributes => throw .tensorAttributes
  | .ok () => pure ()
  match data with
  | some policy =>
      if let .error refusal := policy.check then throw (.data refusal)
      if s.argument.declared && policy.inputWords.isNone then throw (.data .unbounded)
      let some bytes := writeDataArray module policy.words policy.inputWords fields closureFrameBytes closureHeapBytes | throw .wire
      return { bytes, atoms := module.atoms, data := some policy, module }
  | none =>
      if needsDataArena s module then throw (.data .missing)
      let some bytes := writeArray module fields closureFrameBytes closureHeapBytes | throw .wire
      return ⟨bytes, module.atoms, none, module⟩

def Written.agreesData {s : Dialect.Signature} (written : Written s)
    (reported : Option Dialect.Limits.DataPolicy) : Except Written.Refusal Unit :=
  if written.data = reported then pure () else throw (.dataPolicy written.data reported)

theorem Written.admit_module {limits : Dialect.Limits} {s : Dialect.Signature}
    {module : Dialect.Module} {data : Option Dialect.Limits.DataPolicy}
    {fields : List (List Nat × String)} {closureFrameBytes closureHeapBytes : Option Nat} {written : Written s}
    (admitted : Written.admit limits s module data fields closureFrameBytes closureHeapBytes = .ok written) :
    written.module = module := by
  unfold Written.admit at admitted
  cases hSignature : (module.signature == s) with
  | false => simp [hSignature, Bind.bind, Pure.pure, Except.bind, Except.pure] at admitted
  | true =>
      cases hAwaiting : module.awaiting? with
      | some mnemonic =>
          simp [hSignature, hAwaiting, Bind.bind, Pure.pure, Except.bind, Except.pure] at admitted
      | none =>
          cases hBound : Dialect.Module.admit limits module with
          | error why =>
              cases why <;>
                simp [hSignature, hAwaiting, hBound, Bind.bind, Pure.pure, Except.bind,
                  Except.pure] at admitted
          | ok held =>
              cases held
              cases data with
              | some policy =>
                  cases hPolicy : policy.check with
                  | error why =>
                      simp [hSignature, hAwaiting, hBound, hPolicy, Bind.bind, Pure.pure,
                        Except.bind, Except.pure] at admitted
                  | ok held =>
                      cases held
                      cases hInput : (s.argument.declared && policy.inputWords.isNone) with
                      | true =>
                          simp [hSignature, hAwaiting, hBound, hPolicy, hInput, Bind.bind,
                            Pure.pure, Except.bind, Except.pure] at admitted
                      | false =>
                          cases hWire : writeDataArray module policy.words policy.inputWords fields closureFrameBytes closureHeapBytes with
                          | none =>
                              simp [hSignature, hAwaiting, hBound, hPolicy, hInput,
                                hWire] at admitted
                          | some bytes =>
                              simp [hSignature, hAwaiting, hBound, hPolicy, hInput, hWire,
                                Pure.pure, Except.pure] at admitted
                              cases admitted
                              rfl
              | none =>
                  cases hHolds : needsDataArena s module with
                  | true =>
                      simp [hSignature, hAwaiting, hBound, hHolds, Bind.bind, Pure.pure,
                        Except.bind, Except.pure] at admitted
                  | false =>
                      cases hWire : writeArray module fields closureFrameBytes closureHeapBytes with
                      | none => simp [hSignature, hAwaiting, hBound, hHolds, hWire] at admitted
                      | some bytes =>
                          simp [hSignature, hAwaiting, hBound, hHolds, hWire, Pure.pure,
                            Except.pure] at admitted
                          cases admitted
                          rfl

end RePPL.Choir.Writer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
