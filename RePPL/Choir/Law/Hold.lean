module

public import RePPL.Choir.Law.Open
public import RePPL.Ch.Meaning.Safe.Hold
meta import Trust.Claim

@[expose] public section

/-! The law of a lowered program that holds literals.

A program whose literals are taken out (`Held`) is lowered as its packed body:
a program in one argument, a pair of the literals and the program's own
variables. `lowerWithinAt_held_meaning` composes the packed body's lowering
with the holding law: the module's law, at an argument that pairs the
literals' points with a tupled environment, is the program's meaning at that
environment. It is stated for a packed body in the lowered fragment whose body
is safe everywhere. The other routes of `lowerWithinAt` compose with
`Safe.Hold.packed_meaning` the same way and are not stated here.

This is a result about the module's semantics. That the runtime binds the
literals' points as the argument's first component is the caller's, as every
native call's argument is.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Hold

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Binding.Hold RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open Probability

/-- A program that holds literals, whose packed body is lowered and whose body
is safe everywhere, has a module at every budget, and the module's law at an
argument that pairs the held literals' points with a tupled environment is the
program's meaning at that environment, read as an s-finite law. -/
@[trust_claim] theorem lowerWithinAt_held_meaning [Lower.Fusion.Fusions]
    [Lower.Fusion.Fusions.Lawful] (budget : Dialect.Loops) {context : Ctx} {result : Ty}
    {code : Code context .prob result} (held : Held code)
    (lowered : held.packed.lowered = true)
    (safe : Safe held.body Probability.Measure.Set.univ) :
    Lower.lowerWithinAt budget held.packed = some (Lower.moduleAt budget held.packed) ∧
      ∃ law,
        Dialect.Module.lawAt (.product (tuple (types held.literals)) (tuple context)) result
            (Lower.moduleAt budget held.packed) = some law ∧
          ∀ (input : (environment context).Carrier)
            (argument : (environment
              [.product (tuple (types held.literals)) (tuple context)]).Carrier),
            argument.1 = (Safe.Hold.points held.literals, Safe.Hold.tupled context input) →
              law argument =
                Laws.embed .prob (space result)
                  (meaning code (Safe.Hold.restored held safe) input) := by
  obtain ⟨lowers, law⟩ :=
    Open.lowerWithinAt_meaning budget held.packed lowered (Safe.Hold.packed_safe held safe)
  exact ⟨lowers, _, law, fun input argument reads =>
    congrArg (Laws.embed .prob (space result)).toFun
      (Safe.Hold.packed_meaning held safe input argument reads)⟩

end RePPL.Choir.Law.Hold
