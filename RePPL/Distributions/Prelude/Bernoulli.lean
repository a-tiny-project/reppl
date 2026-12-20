module

public import RePPL.Api
public import RePPL.Ch.Surface.Notation

@[expose] public section

/-! Coins as Church programs: a Bernoulli draw, its count, repetition and
Boolean equality. A model over coins imports this module alone, without the
continuous families the complete `RePPL.Distributions.Prelude` brings. -/

set_option autoImplicit false

namespace RePPL.Distributions.Prelude.Bernoulli

open RePPL.Ch

/-- Simulates a single yes/no event (a biased coin flip) that succeeds (`true`)
with probability `p` and fails (`false`) with probability `1 - p`.

Definitionally equal to `Code.flip p` (`Prob 𝔹`) built by comparing a primitive
`uniform` draw against `p`.

**Obligations.** The parameter `p` must have unit-interval type `𝕀` (`[0, 1]`),
guaranteeing a valid probability law at every input with no extra side
conditions.

**Surface spelling.** `let b ← bernoulli 0.5` or `let b ← bernoulli p` inside a
`ch def` `do`-block (available under `open RePPL`). -/
@[api distributions]
ch def bernoulli (p : 𝕀) ⊢ Prob 𝔹 := do
  let u ← uniform
  return u < p

/-- One for `true` and zero for `false`, so a sum of coins counts their heads. -/
ch def toNat (b : 𝔹) ⊢ ℕ := if b then 1 else 0

/-- The number of `true` entries of a Boolean tensor, so a tensor of coins
counts its heads. -/
ch def countTrue {n : Nat} (flips : 𝔹^[n]) ⊢ ℕ :=
  natFloor (sum ⟨(i : Fin [n]) ↦ (if flips[i] then (1 : ℝ≥0) else 0)⟩)

/-- `n` independent runs of a coin, each `force` drawing again. -/
ch def «repeat» {n : Nat} (coin : Thunk (Prob 𝔹)) ⊢ Prob (𝔹^[n]) :=
  vmap ⟨(i : Fin [n]) ↦ ()⟩ fun (u : Unit) => force coin

ch def boolEq (a : 𝔹) (b : 𝔹) ⊢ 𝔹 := if a then b else !b

end RePPL.Distributions.Prelude.Bernoulli
