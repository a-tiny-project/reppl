module
public import RePPL.Ch.Surface
public import RePPL.Inference.Weighted.Factor
public meta import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Api

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Core.Rules
import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Inference.Weighted.Law
public import RePPL.Inference.Weighted.ExactBridge
public import RePPL.Ch.Meaning.Safe.Promote
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Unit

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Meaning Ch.Meaning.Space

variable {context : Ctx} {state row : Ty} {environment : FirstOrderContext context}
  {stateType : FirstOrder state} {rowType : FirstOrder row}
  {α : Type} {source : Space α} {encoding : Encoding source environment}

section Rename

open Probability.QuasiBorel (Hom)

structure CoveredEncoding {Y : Core.Law.QSpace} (required : Hom Y (Types.environment context)) where
  parameters : Core.Law.QSpace
  encode : Hom parameters (Types.environment context)
  covers : ∀ y, ∃ x, encode x = required y

abbrev CoveredEncoding.self {Y : Core.Law.QSpace} (required : Hom Y (Types.environment context)) :
    CoveredEncoding required :=
  ⟨_, required, fun y => ⟨y, rfl⟩⟩

@[macro_inline, trust_claim] def renameWeighted {original : Ctx} {result : Ty} {grade : Grade}
    {Y : Core.Law.QSpace} {encode : Hom Y (Types.environment context)}
    {program : Code original grade result}
    {contextMap : Ch.Syntax.Binding.Renaming original context}
    (input : CoveredEncoding
      (Hom.comp (Ch.Meaning.Space.Renaming.renameEnvironment contextMap) encode) := by
        first
        | exact ⟨_, _, RePPL.Inference.Weighted.Law.swap_covers _ _ _⟩
        | exact ⟨_, _, RePPL.Inference.Weighted.Law.swapEncoding_covers _⟩
        | exact ⟨_, _, RePPL.Inference.Weighted.Law.weaken_covers _ _⟩
        | exact ⟨_, _, RePPL.Inference.Weighted.Law.weakenEncoding_covers _ _⟩
        | exact RePPL.Inference.Weighted.Unit.CoveredEncoding.self _)
    (sampler : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt input.encode result) program) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode result) (program.rename contextMap) :=
  Weighted.Law.renameAt contextMap (Weighted.Law.reencode sampler input.covers)

attribute [decompose rename weighted (transport := sampler)] renameWeighted

end Rename

/-! ### The loop's binders exchanged -/

/-- A weighted sampler for a program over the state beneath the row is one for
the program with the two binders exchanged, as a loop step reads them. The
exhibit is the sampler's, renamed the same way. A step written over the state
first, as `Code.keepBlock` writes one, reaches `foldMPopulation` this way. -/
@[macro_inline, trust_claim] def swapWeighted {result : Ty}
    {grade : Grade} {program : Code (state :: row :: context) grade result}
    (sampler : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Space.product (Space.product source rowType.space) stateType.space)
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      program (Encoding.extend stateType (inner := Encoding.extend rowType (inner := encoding)))) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Space.product (Space.product source stateType.space) rowType.space)
      (FirstOrderContext.cons rowType (FirstOrderContext.cons stateType environment))
      (program.rename Laws.swap)
      (Encoding.extend rowType (inner := Encoding.extend stateType (inner := encoding))) :=
  renameWeighted ⟨_, _, Weighted.Law.swap_covers stateType rowType encoding⟩ sampler

/-! ### A score -/
/-- A score is properly weighted for itself: the unit value, carrying the
weight. It is the score at the law (`Requests.Weighted.Law.scoreAt`), at any
encoding of any context: the weight is pure code, so nothing about the
context's carrier is read. -/
@[macro_inline] def scoreWeighted {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}
    (weight : Exact.Law.Continuous.Law.Scalar context) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode .unit) (.score weight.value) :=
  Weighted.Law.scoreAt weight.safe

/-- A score of a pure weight is properly weighted for the score: the unit
value, carrying the weight (`scoreWeighted`). It is the rule at `score` for a
weighted sampler. -/
@[macro_inline] def scoreWeightedSource {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}
    {weight : context ⊢ ℝ≥0} (pure : Pure weight := by rfl) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode .unit) (.score weight) :=
  scoreWeighted ⟨weight, pure⟩

attribute [decompose score weighted] scoreWeightedSource


/-! ### An unscored first target -/
@[macro_inline, trust_claim] def weightedLift {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}
    {program : context ⊢ Prob state}
    (sampler : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) program) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) (.lift program) :=
  sampler.lift

@[macro_inline, trust_claim] def weightedPromote {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}
    {program : context ⊢ Measure state}
    (sampler : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) program)
    (safe : Safe (.promote program) Probability.Measure.Set.univ) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) (.promote program) :=
  sampler.promote safe


attribute [decompose lift weighted (rank := 900) (transport := sampler)] weightedLift
attribute [decompose promote weighted (transport := sampler)] weightedPromote

/-- Unit-weight bridge rule (`WeightedSampler program` for normalized `Prob`
programs): wraps an `ExactSampler program` exhibit by pairing every draw `x`
with constant weight `1`, yielding a properly weighted sampler for `program` at
any parameter encoding, context, and result type.

Takes one `ExactSampler program` (`exactSamplerAt`) premise and adds no extra
obligations because a `Prob` program already has total mass one.

Surface usage: applied automatically by `derive` as a bridge whenever a
`WeightedSampler` goal (or `estimateMarginal` prefix) meets a `Prob` program,
or invoked via `apply_rule unitWeighted`. -/
@[api rules, macro_inline, trust_claim] def unitWeighted {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}
    {program : context ⊢ Prob state}
    (sampler : Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt encode state) program) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) program :=
  Exact.Sampler.Law.weightedAt sampler

@[macro_inline] def liftWeighted {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}
    {program : context ⊢ Prob state}
    (sampler : Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt encode state) program) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt encode state) (.lift program) :=
  weightedLift (unitWeighted sampler)

attribute [decompose lift weighted (rank := 1000)] liftWeighted


attribute [decompose_bridge qualify RePPL.Inference.Exact.Sampler.Law.unitLane → weighted
  (rank := Core.Rules.Rank.weightedUnit)] unitWeighted


/-- The unit density. -/
abbrev unitDensity {ty : Ty} {result : Ch.Syntax.FirstOrder ty} {bound : Ctx}
    (boundEnvironment : FirstOrderContext bound) :
    Exact.Plan.ChurchValue (FirstOrderContext.cons result boundEnvironment) (.real .nonneg) :=
  ⟨(ch% 1), ⟨rfl, Ch.Meaning.Space.ValueMeasurable.literal _ (.real .nonneg) ⟨1, by decide⟩⟩⟩

/-- The unit density is safe everywhere. -/
@[trust_claim] theorem unitDensity_safe {ty : Ty} {result : Ch.Syntax.FirstOrder ty} {bound : Ctx}
    (boundEnvironment : FirstOrderContext bound) :
    Ch.Meaning.Safe (unitDensity (result := result) boundEnvironment).value
      Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.of_pure (unitDensity (result := result) boundEnvironment).evidence.pure (region := _)

end RePPL.Inference.Weighted.Unit
