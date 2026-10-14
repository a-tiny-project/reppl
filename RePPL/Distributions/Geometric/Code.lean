import RePPL.Ch.Surface
import RePPL.Ch.HigherOrder.Primitive
import Problib.Analysis.Count.Geometric
import Trust.Claim

/-! # The geometric sampler

`geometric p` counts the failures before the first success of trials that
succeed with probability `p`. It draws `u` from the primitive uniform and
returns `natFloor(log1p(-u) / log1p(-p))`, which is
`natFloor(log(1 - u) / log(1 - p))`. It is loop-free: one uniform draw, two
logarithms, one division and one floor.

At `0 < p < 1` the quotient is the exponential quantile at rate `-log(1 - p)`,
so its floor has Problib's geometric law (`Count.Geometric.law`), which puts
`p(1 - p)^k` on each count `k`. The library logarithm is zero at zero, `log1p`
is zero at `-1`, and division by zero is zero, so at `p = 1` and at `p = 0` the
quotient is zero and the sampler returns zero. At `p = 1` that is the geometric
law. At `p = 0` no trial succeeds and the count has no law on the naturals, so
the law there is the Dirac law at zero, the one the code gives.

Native code keeps both conventions: Choir's division selects zero at a zero
divisor, and `real_log1p` answers zero at `-1`, so the native sampler also
answers zero at `p = 0` and at `p = 1`. The divisor is `log1p(-p)` rather than
`log(1 - p)` because below `p = 2^-54` the float `1 - p` rounds to one, its
logarithm is zero, and the native call would answer zero on every draw where
the law puts only `p` on zero. `log1p(-p)` is correctly rounded and nonzero at
every positive `p`. The numerator is `log1p(-u)` for the same reason: the
native uniform is finer than `2^-53` near zero, where `1 - u` would round.
`natFloor` refuses a quotient at or above `2^64`, which a draw reaches with
probability about `e^(-p 2^64)`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Geometric

open RePPL.Ch RePPL.Ch.HigherOrder

/-- The geometric sampler at a success probability. -/
@[trust_claim] ch def geometric (p : 𝕀) ⊢ Prob ℕ := do
  let u ← uniform
  return natFloor (log1p (-toReal u) / log1p (-toReal p))

end RePPL.Distributions.Geometric
