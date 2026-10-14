import RePPL.Choir.Limits
import RePPL.Choir.Writer
import RePPL.Choir.BoundedList.Admit

/-! A lowered module checked and written once, against limits its caller names.

A module is checked before it is written, and written once. `Written.admit`
checks its signature, the bounds of the runtime it would compile in
(`RePPL.Choir.Module.admit`) and its list policy, then writes it. The bounds are
an argument: Lean checks against the figures a caller states, such as
`Limits.executing` or the figures a running church runtime reports, and the
runtime that compiles the bytes checks its own again. So writing needs no
native code, and a run declaration can be written by ordinary Lake.

The bytes written are the bytes compiled. Under a list policy they are the
checked writer's and no others, so the module they hold is one the list checker
accepted (`BoundedList.admitted_checked`).

One refusal names every phase that can refuse a module on its way to a
program: the four this file checks, then the runtime's (`policy` and `native`),
which `Church.Native` reports. -/

set_option autoImplicit false

namespace RePPL.Choir

/-- A list policy and the fuel its checker runs on. With no fuel named the
checker runs on `BoundedList.listFuel`, a default that is no bound: a module it
refuses may be accepted at a larger fuel named here. -/
structure ListUse where
  policy : ListPolicy
  fuel : Option Nat := none

/-- A lowered module checked against its signature, the limits it was admitted
under and its list policy, and written: the bytes the runtime compiles, the
table of atoms their words index, and the list policy they declare. Only
`Written.admit` builds one. That the compiled program behaves as the module
means is shown by the runtime's controls. -/
structure Written (s : Signature) where
  private mk ::
  bytes : ByteArray
  atoms : Array String
  lists : Option ListPolicy

/-- Why a lowered module did not become a program, by the phase that refused
it. -/
inductive Written.Refusal where
  /-- The module's signature is `found`, and the caller asked for `expected`. -/
  | signature (found expected : Signature)
  /-- The module is past a bound of the runtime it would compile in, found
  before it is written. -/
  | bound (refusal : RePPL.Choir.Refusal)
  /-- The module's list policy does not cover it, found before it is written. -/
  | lists (refusal : ListRefusal)
  /-- A tensor literal has missing, wrong, duplicate or extra attributes. -/
  | tensorAttributes
  /-- A literal has no image in the container: an integer past 64 bits, or a
  real past the largest finite double. -/
  | wire
  /-- No checked bytes were obtained under the list policy at this fuel. The
  list checker refused the module, ran out of fuel, or the writer refused a
  literal: one result does not say which. -/
  | unchecked (fuel : Nat) (policy : ListPolicy)
  /-- The runtime reports a list policy other than the one the module was
  written under. -/
  | policy (written reported : Option ListPolicy)
  /-- The runtime refused the written module, with its outcome and message. -/
  | native (outcome : UInt32) (message : String)
  /-- The module holds an operation native Choir does not declare yet. -/
  | awaiting (mnemonic : Mnemonic)

/-- What refused, in a sentence. -/
def Written.Refusal.describe : Written.Refusal → String
  | .signature found expected =>
    s!"the module's signature is {found.describe} and not {expected.describe}"
  | .bound refusal => refusal.describe
  | .lists refusal => refusal.describe
  | .tensorAttributes => "a tensor literal must have exactly one entries attribute"
  | .wire => "a literal of the module has no image in the container: \
an integer past 64 bits or a real past the largest finite double"
  | .unchecked fuel declared =>
    s!"no checked bytes were obtained at fuel {fuel}, list capacity {declared.capacity} and \
input bound {declared.inputBound}"
  | .policy written reported =>
    s!"the module was written under the list policy {repr written} and the church runtime \
reports {repr reported}"
  | .native _ message => message
  | .awaiting mnemonic =>
    s!"{mnemonic.name} has no native operation yet, so the module is not written"

/-- Check `module` against `s`, `limits` and the list policy, then write it,
once. A caller names `s` when the program's type must be known before the
module is built. Under `lists` the checked writer writes, once, at the fuel
named or the default. -/
def Written.admit (limits : Limits) (s : Signature) (module : Module)
    (lists : Option ListUse := none) : Except Written.Refusal (Written s) := do
  unless module.signature == s do
    throw (.signature module.signature s)
  if let some mnemonic := module.awaiting? then
    throw (.awaiting mnemonic)
  match module.admit limits (lists.map (·.policy)) with
  | .error (.bound refusal) => throw (.bound refusal)
  | .error (.lists refusal) => throw (.lists refusal)
  | .error .tensorAttributes => throw .tensorAttributes
  | .ok () => pure ()
  match lists with
  | none =>
    let some bytes := write module | throw .wire
    return ⟨⟨bytes.toArray⟩, module.atoms, none⟩
  | some ⟨policy, fuel⟩ =>
    let fuel := fuel.getD (BoundedList.listFuel policy.capacity module)
    let some bytes := BoundedList.admitLists fuel policy.capacity policy.inputBound module
      | throw (.unchecked fuel policy)
    return ⟨⟨bytes.toArray⟩, module.atoms, some policy⟩

/-- Refuse a runtime that reports another list policy than the written one. -/
def Written.agrees {s : Signature} (written : Written s) (reported : Option ListPolicy) :
    Except Written.Refusal Unit :=
  if written.lists = reported then pure () else throw (.policy written.lists reported)

end RePPL.Choir
