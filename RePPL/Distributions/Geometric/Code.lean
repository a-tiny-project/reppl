module

public import RePPL.Api
public import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Space.Primitive
public import Probability.Analysis.Count.Geometric
meta import Trust.Claim

@[expose] public section

/-! # The geometric sampler

`geometric p` counts failures before the first success. On the interior
`0 < p < 1`, it draws `u` from Uniform and returns
`natFloor(log1p(-u) / log1p(-p))`. Each logarithm reads a classified operand
above `-1`, and division reads a classified nonzero divisor. The cast of
`-u` fails only at the Uniform-null endpoint `u = 1`.

At `p = 1` the source explicitly returns zero. At `p = 0` it fails: no
finite natural counts failures before a success that never occurs. The raw
s-finite source has zero law there; promotion is safe on positive-parameter
regions and has no global safety claim over the closed unit interval.

The source uses `log1p(-p)` so small positive parameters do not lose their
positive rate when floating `1-p` rounds to one. Native calls still refuse
a count outside the natural word's range. These value laws do not assert a
native outcome contract.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Geometric.Code

open RePPL.Ch RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Space.Types RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Surface.Derived.Retry RePPL.Ch.Surface.Derived.RetryWithin

/-- The sampler after its draw: failure at zero success probability, zero
failures at certain success, and the certified quotient on the interior. -/
@[trust_claim] ch def finish (p : 𝕀) (u : 𝕀) ⊢ Measure ℕ :=
  match (if 0 < toReal p then
      (if toReal p < 1 then inr () else inl ())
    else inl () : Unit ⊕ Unit) with
  | inl boundary =>
      match toPositive? (toReal p) with
      | inl zeroSuccess => fail
      | inr certainSuccess => lift (pure 0)
  | inr interior => do
      let drawn ← (match toAboveMinusOne? (-toReal u) with
        | inl endpoint => fail
        | inr above => lift (pure above))
      let success ← (match toAboveMinusOne? (-toReal p) with
        | inl outside => fail
        | inr above => lift (pure above))
      let divisor ← (match toNonzero? (log1p success) with
        | inl zeroRate => fail
        | inr nonzero => lift (pure nonzero))
      lift (pure (natFloor (log1p drawn / divisor)))

/-- The unpromoted sampler has zero law at `p = 0` and mass one at positive
success parameters. -/
@[trust_claim] ch def rawGeometric (p : 𝕀) ⊢ Measure ℕ := do
  let u ← uniform
  finish

/-- Draws the number of independent failures (`0, 1, 2, ...`) before the first
success when each trial succeeds with probability `p`, modeling waiting counts
or discrete trial-to-criterion durations.

Implemented on natural counts (`Prob ℕ`) by promoting a single uniform inverse-CDF
draw from `rawGeometric`.

**Obligations.** The unpromoted law has total mass `1` only where `p > 0` (at
`p = 0` it carries zero mass), so semantic law theorems require positivity of
`p`.

**Surface spelling.** `let k ← RePPL.Distributions.Geometric.Code.geometric p`
inside a `ch def` `do`-block. -/
@[api distributions, trust_claim] ch def geometric (p : 𝕀) ⊢ Prob ℕ :=
  promote rawGeometric

end RePPL.Distributions.Geometric.Code
