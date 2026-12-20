module

public import RePPL.Ch.Syntax.Binding.Renaming
import RePPL.Ch.Surface.Core

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch

/-- `t / s` for nonnegative `t` and `s`: the nonnegative quotient where `s` is
positive, and `0` where it is zero. The numerator comes where it was built, with
the renaming `place` that reads it here, and it is renamed once, beneath the
quotient's binder. A caller that would weaken it first passes the weakening as
`place` instead, so the value is walked once however deep it lands. -/
def Syntax.Core.Code.weightQuotient {source context : Ctx} (numerator : Val source (.real .nonneg))
    (place : Binding.Renaming source context) (denominator : Val context (.real .nonneg)) :
    Val context (.real .nonneg) :=
  ch% match toPositive? (toReal denominator) with
    | inl absent => 0
    | inr positive => (numerator.rename (Binding.Renaming.skip _ place)) / positive

end RePPL.Ch
