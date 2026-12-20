module

public import RePPL.Api
public import RePPL.Ch.Surface.Notation

@[expose] public section

/-! The uniform law on an interval as a Church program. The bare `uniform`
inside a program is still the primitive draw on the unit interval; `uniform a b`
with two arguments is the call below, since the primitive takes none. -/

set_option autoImplicit false

namespace RePPL.Distributions.Prelude.Uniform

open RePPL.Ch

/-- `let x ← uniform 0 10` draws a real uniformly between zero and ten. In
general, `uniform a b` takes a unit-interval draw `u` and returns `a + (b - a)
* toReal u`. The endpoints can occur in either order. Equal endpoints give a
point mass at `a`. -/
@[api distributions]
ch def uniform (a : ℝ) (b : ℝ) ⊢ Prob ℝ := do
  let u ← uniform
  return a + (b - a) * toReal u

end RePPL.Distributions.Prelude.Uniform
