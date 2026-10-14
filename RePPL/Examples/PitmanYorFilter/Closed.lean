import RePPL.Examples.PitmanYorFilter.Step
import RePPL.Ag.Derive
import RePPL.Distributions.Normal.Density

/-! # The seat step at the native run's sizes

The native run's driver reads its observations from one argument, a tensor of
`n` reals, and runs the filter at horizon `n` with both variances one.
`seatStepTwo` and `seatStepFive` are `seatStep` there, at `n = 2` and `n = 5`,
for every item the driver passes: both samplers and the score's evidence are
derived, and no hypothesis is left. The Gaussian loop in the table read is
admitted by the polar attempt's acceptance, which `Normal.Density` registers.
-/

set_option autoImplicit false

namespace RePPL.Examples.PitmanYor

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag RePPL.Ag.Continuous RePPL.Ag.Templates
open Problib.Measure

/-- Variance one. -/
abbrev unitVariance (n : Nat) : Val [.tensor [n] .real] .positive := .positive ⟨1, by decide⟩

/-- Item `i` of the driver's argument. -/
abbrev itemAt {n : Nat} (i : Fin n) : Val [.tensor [n] .real] .real :=
  .tensorIndex (.var .head) (.literal (.index [n]) (i, ()))

/-- The driver's observations, in order. -/
def itemsAt (n : Nat) : List (Val [.tensor [n] .real] .real) := (List.finRange n).map itemAt

theorem itemsAt_interpretable (n : Nat) :
    ∀ observation ∈ itemsAt n, HigherOrder.Interpretable observation := fun _ member => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp member; trivial

variable {α : Type} {source : Space α}

/-- The seat step at every item the driver passes, from the two samplers and
the score's evidence at each index. -/
noncomputable def seatStepAt (n : Nat) {environment : FirstOrderContext [.tensor [n] .real]}
    {encoding : Encoding source environment} (seatSampler : SeatSampler n encoding)
    (readSampler : ReadSampler n (unitVariance n) (unitVariance n) encoding)
    (scoreEvidence : ∀ i : Fin n, ScoreEvidence environment (unitVariance n) (itemAt i)) :
    ∀ observation ∈ itemsAt n, Encoded.ChurchWeightedStepAnswer source environment stateType
      stateType ((chain n (unitVariance n) (unitVariance n)).targetStep observation) encoding :=
  fun observation member => seatStep n observation seatSampler readSampler
    ⟨by obtain ⟨i, -, rfl⟩ := List.mem_map.mp member; exact (scoreEvidence i).1,
      by obtain ⟨i, -, rfl⟩ := List.mem_map.mp member; exact (scoreEvidence i).2⟩

section Two

variable {environment : FirstOrderContext [.tensor [2] .real]}
  {encoding : Encoding source environment}

/-- The seat draw's sampler at `n = 2`. -/
noncomputable def seatSamplerTwo : SeatSampler 2 encoding := by unfold SeatSampler; derive

/-- The cached read's sampler at `n = 2`. -/
noncomputable def readSamplerTwo : ReadSampler 2 (unitVariance 2) (unitVariance 2) encoding := by
  unfold ReadSampler; derive

/-- The score's evidence at each item, at `n = 2`. -/
noncomputable def scoreEvidenceTwo (i : Fin 2) :
    ScoreEvidence environment (unitVariance 2) (itemAt i) := by derive

/-- The seat step at `n = 2` for every item the driver passes. -/
noncomputable def seatStepTwo :=
  seatStepAt 2 (encoding := encoding) seatSamplerTwo readSamplerTwo scoreEvidenceTwo

end Two

section Five

variable {environment : FirstOrderContext [.tensor [5] .real]}
  {encoding : Encoding source environment}

/-- The seat draw's sampler at `n = 5`. -/
noncomputable def seatSamplerFive : SeatSampler 5 encoding := by unfold SeatSampler; derive

/-- The cached read's sampler at `n = 5`. -/
noncomputable def readSamplerFive : ReadSampler 5 (unitVariance 5) (unitVariance 5) encoding := by
  unfold ReadSampler; derive

/-- The score's evidence at each item, at `n = 5`. -/
noncomputable def scoreEvidenceFive (i : Fin 5) :
    ScoreEvidence environment (unitVariance 5) (itemAt i) := by derive

/-- The seat step at `n = 5` for every item the driver passes. -/
noncomputable def seatStepFive :=
  seatStepAt 5 (encoding := encoding) seatSamplerFive readSamplerFive scoreEvidenceFive

end Five

end RePPL.Examples.PitmanYor
