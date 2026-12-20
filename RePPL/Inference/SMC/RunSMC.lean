module

public import RePPL.Api
public import RePPL.Inference.SMC.Population.Fold
public import RePPL.Inference.SMC.Population.Resample
public import RePPL.Inference.SMC.Population.Bind
public import RePPL.Inference.Exact.Encoded.Law
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Exact.Plan
meta import Trust.Claim

@[expose] public section

/-! # SMC over runtime rows

A sequential model folds a step over a list of rows that is a runtime value:
`Code.foldM initial step rows`. `runSMC` answers it with a weighted
population: a population for `initial`, then at every row a population step
for the loop's body (`ForRows`). The rows are read when the program runs, so
one population program serves every list, including the empty one.

A row's step is usually the bootstrap step: resample, then run a weighted
sampler of the body on every lane (`bootstrapRow`). `bootstrapRowWith` takes
another resampling step, such as `Population.Step.stay` to never resample, and
`runSMCRefreshed` adds a refresh after every row that keeps whatever law the
step reaches. These are front ends: the fold is `Population.Fold.foldAt`, and a
refreshed fold `Population.Fold.absorbedAt`, both at the law.
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.RunSMC

open Probability Probability.QuasiBorel
open Ch Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Space Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types
open Exact.Encoded (Encoding lawEncoding atomicExtension lawEncoding_extend)
open Weighted.Law (extendEncoding)

variable {α : Type} {source : Measure.Space α} {context : Ctx}
  {environment : FirstOrderContext context} {state row : Ty} {stateType : FirstOrder state}
  {rowType : FirstOrder row} {count : Nat} [NeZero count] {encoding : Encoding source environment}

/-- A population step for a loop's body, read with the state beneath the row,
at every row beside the environments an encoding reaches. -/
abbrev ForRows (encoding : Encoding source environment) (count : Nat) [NeZero count]
    (step : Code (row :: state :: context) .sfin state) :=
  SMC.Population.Step.StepAnswer (extendEncoding row (lawEncoding encoding.measurable))
    count count (step.rename Space.Laws.swap)

/-- A state and a row beside a parameter, read at the measurable triple a
twice-extended encoding takes. -/
noncomputable def rowExtension (rowType : FirstOrder row) (stateType : FirstOrder state) :
    Hom (Space.product (space state) (Space.product (space row)
        (Space.ofMeasurable Measure.Real.borel source)))
      (Space.ofMeasurable Measure.Real.borel
        (Measure.Space.product (Measure.Space.product source rowType.space) stateType.space)) :=
  Hom.comp (atomicExtension stateType)
    (Space.productMap (Hom.identity (space state)) (atomicExtension rowType))

/-- An encoded weighted sampler of the body, open in the state beneath the
row, is a law answer at the row and the state beside the law encoding. -/
@[macro_inline] def extendedAt {program : Code (state :: row :: context) .sfin state}
    (extend : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Measure.Space.product (Measure.Space.product source rowType.space) stateType.space)
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      program (Encoding.extend stateType (inner := Encoding.extend rowType (inner := encoding)))) :
    Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt
        (extendEncoding state (extendEncoding row (lawEncoding encoding.measurable))) state)
      program :=
  Weighted.Law.reencode extend fun point =>
    ⟨rowExtension rowType stateType point,
      (lawEncoding_extend stateType (Encoding.extend rowType (inner := encoding)) _).trans
        (congrArg (Prod.mk point.1) (lawEncoding_extend rowType encoding point.2))⟩

variable {step : Code (row :: state :: context) .sfin state}

/-- A row's step from a resampling step and a weighted sampler of the body:
resample, then run the sampler on every lane. -/
@[macro_inline] def bootstrapRowWith
    (resampling : SMC.Population.Step.StepAnswer
      (extendEncoding row (lawEncoding encoding.measurable)) count count
      (Phrase.ret (.var .head) : Code (state :: row :: context) .prob state))
    (extend : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Measure.Space.product (Measure.Space.product source rowType.space) stateType.space)
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      (step.rename Space.Laws.swap)
      (Encoding.extend stateType (inner := Encoding.extend rowType (inner := encoding)))) :
    ForRows encoding count step :=
  SMC.Population.Step.ready resampling
    (SMC.Population.Bind.stepAt count (extendedAt extend))

/-- The bootstrap step at a row: resample every time, then run a weighted
sampler of the body on every lane. -/
@[macro_inline] def bootstrapRow
    (extend : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Measure.Space.product (Measure.Space.product source rowType.space) stateType.space)
      (FirstOrderContext.cons stateType (FirstOrderContext.cons rowType environment))
      (step.rename Space.Laws.swap)
      (Encoding.extend stateType (inner := Encoding.extend rowType (inner := encoding)))) :
    ForRows encoding count step :=
  bootstrapRowWith (SMC.Population.Resample.stepAt count) extend

variable {initial : Code context .sfin state}

/-- Sequential particle-filter rule over runtime observation lists
(`WeightedSampler (Code.foldM initial step rows.value) (count := count)`):
initializes a `count`-particle population for `initial` and folds a per-row
population step `body` (such as `bootstrapRow` with resampling and weighting)
over the runtime list `rows`.

Takes a pure `ChurchValue` list `rows`, an initial `WeightedPopulationAnswer`
premise `first` for `initial`, and a row-indexed population step `body : ForRows encoding count step`,
discharging proper weighting for the folded `Measure` model at every encoded
parameter.

Surface usage inside `request pop : WeightedSampler model (count := n) := by`:
`apply_rule runSMC (first := ...) (body := ...)` for state-space models written
with `foldM`. -/
@[api rules, macro_inline] def runSMC {rows : Exact.Plan.ChurchValue environment (.list rowType)}
    (first : Exact.Encoded.WeightedPopulationAnswer source environment count initial encoding)
    (body : ForRows encoding count step) :
    Exact.Encoded.WeightedPopulationAnswer source environment count
      (Code.foldM initial step rows.value) encoding :=
  SMC.Population.Fold.foldAt (Safe.of_pure rows.evidence.pure _) first body

/-- `runSMC` with a refresh after every row: a population step for a kernel
that keeps, at every row, whatever law the body's step reaches from any start. -/
@[macro_inline] def runSMCRefreshed {rows : Exact.Plan.ChurchValue environment (.list rowType)}
    {other : Grade} {refresh : Code (state :: row :: context) other state}
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (refreshSafe : Safe refresh Measure.Set.univ)
    (first : Exact.Encoded.WeightedPopulationAnswer source environment count initial encoding)
    (body : ForRows encoding count step)
    (refresher : SMC.Population.Step.StepAnswer
      (extendEncoding row (lawEncoding encoding.measurable)) count count refresh)
    (absorbs : ∀ x value (law : SFinite.Law (space state)),
      Ch.Meaning.Square.Carries.Invariant
        (SFinite.bind law (Ch.Meaning.Fold.Rule.Fold.stepKernel step stepSafe
          (lawEncoding encoding.measurable x) value))
        (MCMC.Invariant.Law.sectionLaw (Hom.comp (Space.Monad.Laws.embed other _)
            (meaning refresh refreshSafe))
          (extendEncoding row (lawEncoding encoding.measurable) (value, x)))) :
    Exact.Encoded.WeightedPopulationAnswer source environment count
      (Code.foldM initial step rows.value) encoding :=
  SMC.Population.Fold.absorbedAt initialSafe stepSafe (Safe.of_pure rows.evidence.pure _)
    refreshSafe first body refresher absorbs

end RePPL.Inference.SMC.RunSMC
