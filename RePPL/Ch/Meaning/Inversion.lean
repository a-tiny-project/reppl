module

public import RePPL.Ch.Carrier.Base

@[expose] public section

/-! # Inverting a value

A program that returns `value` can be weighed against another of its shape
when a value its scope binds can be read back from the result. `Inverts` is
that reading, stated one layer at a time: `current` is the part of the result
an inversion has reached, the whole result at first, and `recover` is the
phrase that reads the bound value from it. A rule about one construct says how
to step inside it, and the rules compose along the value's syntax.

`Outer` says a value does not depend on what its scope binds past the
parameters, by naming the same value above them. A rule that moves a constant
to the other side of an operation asks it.

The rules are in `RePPL.Inference.Density.Inversions`, registered with
`@[church]` at the constructor at the value's head.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Inversion

open Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base

variable {context scope : Ctx} {kept result shape : Ty}

/-- `recover` inverts `value`: wherever `current`, read at a point above the
parameters `outer` of an environment, is `value`'s value there, `recover` reads
`expected` of that environment. -/
def Inverts (value : Phrase scope (.val shape)) (valuePure : Pure value)
    (expected : Env base scope → kept.denote base) (outer : Env base scope → Env base context)
    (current : Phrase (result :: context) (.val shape)) (currentPure : Pure current)
    (recover : Phrase (result :: context) (.val kept)) (pure : Pure recover) : Prop :=
  ∀ input (point : result.denote base),
    current.eval base currentPure (point, outer input) = value.eval base valuePure input →
      recover.eval base pure (point, outer input) = expected input

/-- `shifted`, read above the parameters, is `constant`: a value that does not
depend on what its scope binds past them. -/
def Outer (constant : Phrase scope (.val shape)) (constantPure : Pure constant)
    (outer : Env base scope → Env base context)
    (shifted : Phrase (result :: context) (.val shape)) (shiftedPure : Pure shifted) : Prop :=
  ∀ input (point : result.denote base),
    shifted.eval base shiftedPure (point, outer input) = constant.eval base constantPure input

end RePPL.Ch.Meaning.Inversion
