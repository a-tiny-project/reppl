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

/-- Draws a continuous real value equally likely anywhere across the interval
between `a` and `b`, representing flat prior uncertainty over a bounded range.

Formed as the affine transform `a + (b - a) * toReal u` (`Prob ℝ`) of the
primitive unit-interval draw `u ← uniform`.

**Obligations.** Defined for all real endpoints `a, b : ℝ` with total mass `1`,
collapsing to a point mass at `a` when `a = b`.

**Surface spelling.** `let x ← uniform 0 10` inside a `ch def` `do`-block
(available under `open RePPL`). The zero-argument `uniform` draws on the unit
interval `𝕀`. -/
@[api distributions]
ch def uniform (a : ℝ) (b : ℝ) ⊢ Prob ℝ := do
  let u ← uniform
  return a + (b - a) * toReal u

end RePPL.Distributions.Prelude.Uniform
