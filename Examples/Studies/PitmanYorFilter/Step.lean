module
public import Examples.Studies.PitmanYor
public import Examples.Studies.PitmanYorFilter.Model
public import RePPL.Ch.Meaning.Memo.Chain
import RePPL.Inference.Derive.ADEV

import Examples.Studies.PitmanYorFilter
public import RePPL.Inference.SMC.Prefixes
public import RePPL.Inference.Weighted.ExactBlock

@[expose] public section

/-! # One item's step by the prior

`seatStep` answers the chain's target step for one observation by proposing
from the prior: it draws the seat, reads the table through the cache, and
returns the item's score as the weight instead of scoring. It is properly
weighted for the target step given the two samplers it takes, one for the seat
draw and one for the cached read, and the score's evidence. No argument names a
kernel interpretation. Its exhibit holds no `score`, so the lowering takes it.
-/

set_option autoImplicit false

namespace Examples.Studies.PitmanYorFilter.Step

open RePPL

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space RePPL.Inference.Core.Agreement RePPL.Inference.Core.Algebra RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.ADEV RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.SMC RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Encoded RePPL.Inference.Exact.Blocks.ExactBlock RePPL.Inference.SMC.Templates RePPL.Inference.SMC.Prefixes
open Probability.Measure

variable (n : Nat) {context : Ctx} {α : Type} {source : Space α}
  {environment : FirstOrderContext context} {encoding : Encoding source environment}
  {priorVariance likelihoodVariance : Val context (.real .positive)}

/-- What the cached read returns: the mean, then the cache it leaves. -/
theorem readType :
    FirstOrder (.product (.real .all) (Meaning.FirstOrder.MemoCache.cacheTy (.real .all))) :=
  FirstOrder.of_isSome rfl

/-- The seat draw beneath `choose`'s lift, read from the carried state. -/
abbrev seatDraw :
    Code (Meaning.Memo.Chain.Carried (.list .nat) (.real .all) :: (.real .all) :: context) .prob
      (.product .nat .unit) :=
  ((ch% seating ⊢ do
      let lane ← Distributions.Categorical.Code.code (n + 1) ((PitmanYor.seatWeights (n := n)).rename Model.seatingScope)
      return ((PitmanYor.laneLabels (n := n))[lane], ()) :
        Code (.list .nat :: context) .prob (.product .nat .unit))).rename
      (Renaming.lift (Renaming.weaken (.real .all))) |>.subst
    Meaning.Memo.Chain.MemoChain.chooseSubst

/-- A sampler for the seat draw at the carried state. -/
abbrev SeatSampler (encoding : Encoding source environment) :=
  RePPL.Inference.Exact.Encoded.SampleAnswer
    (Space.product (Space.product source (FirstOrder.real .all).space) Model.stateType.space)
    (FirstOrderContext.cons Model.stateType (FirstOrderContext.cons (.real .all) environment))
    (seatDraw n)
    (Encoding.extend Model.stateType (inner := Encoding.extend (.real .all) (inner := encoding)))

/-- A sampler for the cached read beneath the runtime row and seat. -/
abbrev ReadSampler (priorVariance likelihoodVariance : Val context (.real .positive))
    (encoding : Encoding source environment) :=
  RePPL.Inference.Exact.Encoded.SampleAnswer
    (Space.product
      (Space.product (Space.product source (FirstOrder.real .all).space) Model.stateType.space)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit).space)
    (FirstOrderContext.cons (.product .nat .unit)
      (FirstOrderContext.cons Model.stateType (FirstOrderContext.cons (.real .all) environment)))
    (Model.chain n priorVariance likelihoodVariance).targetRead
    (Encoding.extend (.product .nat .unit)
      (inner := Encoding.extend Model.stateType
        (inner := Encoding.extend (.real .all) (inner := encoding))))

/-- Evidence that the item's score, read beneath the read, is a measurable pure
weight. -/
abbrev ScoreEvidence (environment : FirstOrderContext context)
    (likelihoodVariance : Val context (.real .positive)) (observation : Val context (.real .all)) :=
  ValueEvidence
    (FirstOrderContext.cons readType
      (FirstOrderContext.cons (.product .nat .unit)
        (FirstOrderContext.cons Model.stateType environment)))
    (.real .nonneg)
    ((Model.itemScore likelihoodVariance observation).subst Meaning.Memo.Chain.MemoChain.nextSubst)

/-- One item's step by the prior: the seat drawn, the table read through the
cache, and the item's score returned as the weight. The evidence makes the
score's weight, read at the observation and the likelihood variance, a
measurable pure value. -/
noncomputable def seatStep (seatSampler : SeatSampler n encoding)
    (readSampler : ReadSampler n priorVariance likelihoodVariance encoding)
    (scoreEvidence : ScoreEvidence (FirstOrderContext.cons (.real .all) environment)
      (likelihoodVariance.weaken (.real .all)) (.var .head)) :
    Encoded.WeightedStepAnswer (Space.product source (FirstOrder.real .all).space)
      (FirstOrderContext.cons (.real .all) environment) Model.stateType
      ((Model.chain n priorVariance likelihoodVariance).targetStep ())
      (Encoding.extend (.real .all) (inner := encoding)) :=
  weightedBind (currentType := .product .nat .unit) (liftWeighted seatSampler)
    (weightedBind (currentType := readType) (unitWeighted readSampler) (weightedMapAnswer
        (currentType := .list .nat) (weightedBind (currentType := .unit)
          (scoreWeighted ⟨_, scoreEvidence.pure⟩) (liftWeighted
            (program := ch% pure ((Model.seatedNext (context := (.real .all) :: context)).subst
              (Substitution.lift Meaning.Memo.Chain.MemoChain.nextSubst)))
            (by derive))) (ch% previous, seating ⊢ (seating, previous.2))))

end Examples.Studies.PitmanYorFilter.Step
