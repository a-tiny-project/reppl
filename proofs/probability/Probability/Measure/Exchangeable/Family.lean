module

public import Probability.Measure.Kernel.Basic

set_option autoImplicit false

/-!
# Law families

A law family is a Markov kernel: a probability law on its target at every
state.
-/

namespace Probability.Measure.Exchangeable

public section

universe u v

variable {σ : Type u} {τ : Type v}

/-- A parameterized family of normalized probability distributions indexed by a
state or sufficient statistic (for example, the Beta posterior indexed by
pseudo-counts or a Gaussian posterior indexed by precision parameters).

Packages a `Kernel state target` together with a proof `markov` that every
state yields a normalized probability measure (`Measure.IsProbability`). -/
structure LawFamily (state : Space σ) (target : Space τ) where
  kernel : Kernel state target
  markov : ∀ s, Measure.IsProbability (kernel s)

end

end Probability.Measure.Exchangeable
