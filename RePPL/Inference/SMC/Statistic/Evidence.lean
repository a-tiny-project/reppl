module

public import RePPL.Inference.SMC.Statistic.Contract
public import Probability.Analysis.Exponential
meta import Trust.Claim

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-! # The run's means

A statistic filter over `n` rows has a mean weight per row: `mⱼ` is the
population's mean weight after `j` rows, with `m₀ = 1`. A stored run writes
each row's own mean into a tensor at the history's capacity, and `cumulative`
is their running product; entries at `n` and above are never read.

**Extinction.** `extinctAt = some t` exactly when `m_{t+1} = 0` and every
earlier post-row mean is positive; `none` exactly when every post-row mean is
positive (`FirstExtinct`). In Church the index is `𝟙 + ℕ`, `inl ()` for none.
-/

namespace RePPL.Inference.SMC.Statistic.Evidence

open Probability Probability.Measure
open Probability.Real (NNReal ENNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder

variable {context : Ctx} (capacity : Nat)

/-! ### The Church representation -/

/-- The post-row means at the history's capacity. -/
abbrev Means : Ty := .tensor [capacity] (.real .nonneg)

/-- The first extinct row, read from its Church value. -/
def extinctOf : (Ty.sum .unit .nat).denote base → Option Nat
  | .inl _ => none
  | .inr t => some t

variable {capacity}

/-- The post-row mean `m_{j+1}`, read from the means tensor. Rows outside the
capacity read zero and are never reached under `n ≤ capacity`. -/
def after (means : (Means capacity).denote base) (j : Nat) : NNReal :=
  if bound : j < capacity then means (⟨j, bound⟩, ()) else NNReal.zero

/-- The mean before row `j`: `m₀ = 1`, then the previous post-row mean. -/
noncomputable def before (means : (Means capacity).denote base) : Nat → NNReal
  | 0 => NNReal.one
  | j + 1 => after means j

/-- `extinct` is the first of the `n` rows whose post-row mean is zero, with
every earlier post-row mean positive, or `none` when every one is positive. -/
def FirstExtinct (means : (Means capacity).denote base) (n : Nat) : Option Nat → Prop
  | none => ∀ j < n, after means j ≠ NNReal.zero
  | some t => t < n ∧ after means t = NNReal.zero ∧ ∀ j < t, after means j ≠ NNReal.zero

/-- The running product of each row's own mean, `m₀ = 1`. -/
noncomputable def runningMean (own : (Means capacity).denote base) : Nat → NNReal
  | 0 => NNReal.one
  | j + 1 => NNReal.mul (runningMean own j) (after own j)

/-- The post-row means a stored run's own means amount to. -/
noncomputable def cumulative (own : (Means capacity).denote base) : (Means capacity).denote base :=
  fun index => runningMean own (index.1.val + 1)

/-- The cumulative mean after row `j` is the running product through that row. -/
theorem after_cumulative (own : (Means capacity).denote base) {j : Nat} (inside : j < capacity) :
    after (cumulative own) j = runningMean own (j + 1) :=
  dite_eq_left inside

/-- The cumulative mean before row `j` is the running product of the rows before. -/
theorem before_cumulative (own : (Means capacity).denote base) {j : Nat} (within : j ≤ capacity) :
    before (cumulative own) j = runningMean own j := by
  cases j with
  | zero => rfl
  | succ j => exact after_cumulative own (by omega)

end RePPL.Inference.SMC.Statistic.Evidence
