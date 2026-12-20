module

public import RePPL.Distributions.Prelude.Bernoulli
meta import RePPL.Distributions.Prelude.Bernoulli

@[expose] public section

namespace Examples.Domains.Causal.Binary

open scoped RePPL

open RePPL.Ch

structure Counts where
  presentEffect : Nat
  presentNoEffect : Nat
  absentEffect : Nat
  absentNoEffect : Nat
  deriving Repr, BEq, Inhabited

def Counts.ofTotals (presentEffect presentTotal absentEffect absentTotal : Nat) : Counts :=
  ⟨presentEffect, presentTotal - presentEffect, absentEffect, absentTotal - absentEffect⟩

ch def power {n : Nat} (p : ℝ≥0) ⊢ ℝ≥0 :=
  ∏ i : Fin [n], p

ch def effect (generative : 𝔹) (background : 𝕀) (strength : 𝕀) ⊢ ℝ≥0 :=
  if generative then
    toNNReal (1 - (1 - toReal background) * (1 - toReal strength))
  else
    toNNReal (toReal background * (1 - toReal strength))

ch def likelihood {a b c d : Nat} (present : ℝ≥0) (absent : ℝ≥0) ⊢ ℝ≥0 :=
  power (n := a) present *
    power (n := b) (toNNReal (1 - toReal present)) *
    power (n := c) absent *
    power (n := d) (toNNReal (1 - toReal absent))

ch def prior : Prob (𝕀 × 𝕀) := do
  let background ← uniform
  let strength ← uniform
  return (background, strength)

ch def alternativeWeight {a b c d : Nat} (generative : 𝔹) (parameters : 𝕀 × 𝕀) ⊢ ℝ≥0 :=
  likelihood (a := a) (b := b) (c := c) (d := d) (effect generative parameters.1 parameters.2)
    (toNNReal (toReal parameters.1))

ch def nullWeight {a b c d : Nat} (background : 𝕀) ⊢ ℝ≥0 :=
  likelihood (a := a) (b := b) (c := c) (d := d) (toNNReal (toReal background)) (toNNReal (toReal background))

ch def alternative {a b c d : Nat} (generative : 𝔹) ⊢ Measure (𝕀 × 𝕀) := do
  let parameters ← prior
  score (alternativeWeight (a := a) (b := b) (c := c) (d := d) generative parameters)
  return parameters

ch def nullModel {a b c d : Nat} : Measure 𝕀 := do
  let background ← uniform
  score (nullWeight (a := a) (b := b) (c := c) (d := d) background)
  return background

ch def outcome (generative : 𝔹) (present : 𝔹) (background : 𝕀) (strength : 𝕀) ⊢ Prob 𝔹 := do
  let backgroundFires ← RePPL.Distributions.Prelude.Bernoulli.bernoulli background
  let causeFires ← RePPL.Distributions.Prelude.Bernoulli.bernoulli strength
  return if generative then backgroundFires || (present && causeFires)
    else backgroundFires && !(present && causeFires)

ch def forward {present absent : Nat} (generative : 𝔹) ⊢
    Prob ((𝕀 × 𝕀) × (𝔹^[present] × 𝔹^[absent])) := do
  let parameters ← prior
  let withCause ← vmap ⟨(i : Fin [present]) ↦ ()⟩ fun (u : Unit) =>
    outcome generative true parameters.1 parameters.2
  let withoutCause ← vmap ⟨(i : Fin [absent]) ↦ ()⟩ fun (u : Unit) =>
    outcome generative false parameters.1 parameters.2
  return (parameters, (withCause, withoutCause))

end Examples.Domains.Causal.Binary
