import RePPL.Examples.PitmanYorFilter
import RePPL.Ag.Templates.Prefixes
import RePPL.Ag.Templates.ExactBlock

/-! # One item's step by the prior

`seatStep` answers the chain's target step for one observation by proposing
from the prior: it draws the seat, reads the table through the cache, and
returns the item's score as the weight instead of scoring. It is properly
weighted for the target step given the two samplers it takes, one for the seat
draw and one for the cached read, and the score's evidence. No argument names a
kernel interpretation. Its exhibit holds no `score`, so the lowering takes it.
-/

set_option autoImplicit false

namespace RePPL.Examples.PitmanYor

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag RePPL.Ag.Continuous RePPL.Ag.Templates
open Problib.Measure

variable (n : Nat) {context : Ctx} {α : Type} {source : Space α}
  {environment : FirstOrderContext context} {encoding : Encoding source environment}
  {priorVariance likelihoodVariance : Val context .positive}

/-- What the cached read returns: the mean, then the cache it leaves. -/
theorem readType : FirstOrder (.product .real (HigherOrder.cacheTy .real)) :=
  FirstOrder.of_isSome rfl

/-- The seat draw beneath `choose`'s lift, read from the carried state. -/
abbrev seatDraw : Code (HigherOrder.Carried (.list .nat) .real :: context) .prob
    (.product .nat .unit) :=
  (Phrase.bind (left := .prob) (right := .prob)
    (Distributions.Categorical.code (n + 1) ((seatWeights n).rename seatingScope))
    (.ret (.pair (.tensorIndex (laneLabels n) (.var .head)) .unit))).subst
      HigherOrder.MemoChain.chooseSubst

/-- A sampler for the seat draw at the carried state. -/
abbrev SeatSampler (encoding : Encoding source environment) :=
  Encoded.ChurchSampleAnswer (Space.product source stateType.space)
    (FirstOrderContext.cons stateType environment) (.product .nat .unit) (seatDraw n)
    (Encoding.extend stateType (inner := encoding))

/-- A sampler for the cached read beneath the seat. -/
abbrev ReadSampler (priorVariance likelihoodVariance : Val context .positive)
    (encoding : Encoding source environment) :=
  Encoded.ChurchSampleAnswer
    (Space.product (Space.product source stateType.space)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit).space)
    (FirstOrderContext.cons (.product .nat .unit) (FirstOrderContext.cons stateType environment))
    readType (chain n priorVariance likelihoodVariance).targetRead
    (Encoding.extend (.product .nat .unit) (inner := Encoding.extend stateType (inner := encoding)))

/-- Evidence that the item's score, read beneath the read, is a measurable pure
weight. -/
abbrev ScoreEvidence (environment : FirstOrderContext context)
    (likelihoodVariance : Val context .positive) (observation : Val context .real) :=
  ValueEvidence (FirstOrderContext.cons readType
      (FirstOrderContext.cons (.product .nat .unit) (FirstOrderContext.cons stateType environment)))
    .nnreal ((itemScore likelihoodVariance observation).subst HigherOrder.MemoChain.nextSubst)

/-- One item's step by the prior: the seat drawn, the table read through the
cache, and the item's score returned as the weight. The evidence makes the
score's weight, read at the observation and the likelihood variance, a
measurable pure value. -/
noncomputable def seatStep (observation : Val context .real)
    (seatSampler : SeatSampler n encoding)
    (readSampler : ReadSampler n priorVariance likelihoodVariance encoding)
    (scoreEvidence : ScoreEvidence environment likelihoodVariance observation) :
    Encoded.ChurchWeightedStepAnswer source environment stateType stateType
      ((chain n priorVariance likelihoodVariance).targetStep observation) encoding :=
  weightedBindAnswer (currentType := .product .nat .unit) (liftWeighted seatSampler)
    (weightedBindAnswer (currentType := readType) (unitWeighted readSampler)
      (weightedMapAnswer (currentType := .list .nat)
        (weightedBindAnswer (currentType := .unit) (scoreWeighted ⟨_, scoreEvidence⟩)
          (liftWeighted (by derive)))
        (.pair (.var .head) (.projectSecond (.var (.tail .head))))))

end RePPL.Examples.PitmanYor
