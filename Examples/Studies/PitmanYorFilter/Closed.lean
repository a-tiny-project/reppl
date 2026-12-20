module
public import RePPL.Inference.Density.Distributions.Normal
meta import RePPL.Inference.Density.Distributions.Normal
import RePPL.Inference.Derive.ADEV

public import Examples.Studies.PitmanYorFilter.Step
public import RePPL.Distributions.Normal.Density

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.PitmanYorFilter.Closed

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Space
open RePPL.Inference.Exact.Encoded Probability.Measure

abbrev FilterInputs : Ctx := [.list (.real .all)]

@[reducible] ch def unitVariance (_observations : List ℝ) ⊢ ℝ>0 := 1

@[reducible] ch def items (observations : List ℝ) ⊢ List ℝ := observations

variable {α : Type} {source : Space α}
variable {environment : FirstOrderContext FilterInputs} {encoding : Encoding source environment}

noncomputable def seatSampler (n : Nat) : Step.SeatSampler n encoding := by
  unfold Step.SeatSampler
  derive

noncomputable def readSampler (n : Nat) : Step.ReadSampler n unitVariance unitVariance encoding := by
  unfold Step.ReadSampler
  derive using [Model.chain_targetRead_safe n (priorVariance := unitVariance)
    (likelihoodVariance := unitVariance) (by safe)]

noncomputable def scoreEvidence :
    Step.ScoreEvidence (FirstOrderContext.cons (.real .all) environment)
      (unitVariance.weaken (.real .all)) (.var .head) := by
  derive

noncomputable def seatStep (n : Nat) :=
  Step.seatStep n (encoding := encoding) (priorVariance := unitVariance)
    (likelihoodVariance := unitVariance) (seatSampler n) (readSampler n)
    (scoreEvidence (environment := environment))

noncomputable abbrev seatSamplerTwo := seatSampler 2 (encoding := encoding)
noncomputable abbrev readSamplerTwo := readSampler 2 (encoding := encoding)
noncomputable abbrev scoreEvidenceTwo := scoreEvidence (environment := environment)
noncomputable abbrev seatStepTwo := seatStep 2 (encoding := encoding)

noncomputable abbrev seatSamplerFive := seatSampler 5 (encoding := encoding)
noncomputable abbrev readSamplerFive := readSampler 5 (encoding := encoding)
noncomputable abbrev scoreEvidenceFive := scoreEvidence (environment := environment)
noncomputable abbrev seatStepFive := seatStep 5 (encoding := encoding)

end Examples.Studies.PitmanYorFilter.Closed
