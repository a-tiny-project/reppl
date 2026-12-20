module
public import RePPL.Api
public import RePPL.Inference.Exact.Stock

public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Weighted.Estimation.Sample
public import RePPL.Ch.Meaning.FirstOrder.Weight
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import Probability.Inference.Reciprocal
public import Probability.Inference.SPI
public import Probability.Measure.Integral.Density.Ratio
meta import Trust.Claim

@[expose] public section

/-! Density estimates and reciprocal samplers.

The exact density request does not survive marginalization: a density for
`let x ← P in K` that returns only `K`'s result integrates `x` out at every
point. Two stochastic relaxations compose where the exact request does not,
because they draw `x` instead. Both qualify the exact density request
(`densityRequest`), so each holds when some exact density of the program
against the reference exists and the delivered code stands in the stated
relation to it.

* `ChurchDensityEstimateAnswer` asks for random code read at a point the
  caller supplies, whose mean there is the density (`unbiasedDensity`,
  Probability's `UnbiasedEstimate` on the product of parameters and points).
* `ChurchReciprocalAnswer` asks for a weighted sampler whose weighted draws
  are properly weighted for the reference restricted to where the density is
  positive, with the density finite at almost every point of the reference
  (`reciprocallyWeighted`). It promises nothing about the law of the drawn
  point, so it depends on the program only through its density's support.
* `ChurchStrictReciprocalAnswer` also asks the drawn point to follow the
  program's law (`strictReciprocalRequest`). At each parameter it is Probability's
  `StrictReciprocal` (`strictReciprocal_section`), and it forgets to the
  reciprocal answer with the same exhibit (`ChurchStrictReciprocalAnswer.weak`).

* `ChurchPairedAnswer` delivers a weighted sampler and a density estimate
  together, paired in Lew's sense (`pairedRequest`): the estimate is unbiased,
  and the sampler's weighted law is the extended target of the reference and
  the estimator, read at its own estimate. At each parameter it is Probability's
  `Paired` (`paired_section`), which Metropolis–Hastings with a stochastic
  proposal density consumes. No strict reciprocal answer converts to it:
  Probability's `unpaired_strict` gives two strict samplers for one proposal whose
  naive acceptance test breaks invariance.

A consumer that needs only the semantic fact reads it through
`sat_unbiasedDensity`, `unbiasedDensity_section`,
`sat_reciprocallyWeighted` or `paired_section`, and never unfolds an
interface.
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimate

open RePPL.Inference.Exact.Requests
open Exact.Encoded

open Probability.Measure Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax Ch.Carrier.Space

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-! ### Density estimates -/

/-- Density estimates as random Church code whose head variable is the point:
`churchFamily` at weights over the parameters and the point, encoded by the
request's encoding extended by the point. -/
@[implicit_reducible, trust_claim] noncomputable def churchDensityEstimate (source : Space α)
    (environment : FirstOrderContext context) (point : FirstOrder ty)
    (encoding : Encoding source environment) :
    Core.Request.Interface (Kernel (Space.product source point.space) nonnegativeBorel) where
  Exhibit := Code (ty :: context) .prob (.real .nonneg)
  realizes program kernel :=
    ∃ reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons point environment) (.real .nonneg) program,
      (reading.kernel).precomp (Encoding.extend point (inner := encoding)).encode
          (Encoding.extend point (inner := encoding)).measurable = kernel

/-- At every parameter and point, a probability law of finite estimates whose
mean is the density there. -/
@[trust_claim] def unbiasedDensity {β : Type} {target : Space β} :
    Core.Guarantee (α → β → ENNReal) (Kernel (Space.product source target) nonnegativeBorel) :=
  fun density estimator => UnbiasedEstimate (fun pair => density pair.1 pair.2) estimator

/-- Surface request name for an unbiased stochastic density estimator of a λCh
program against a reference measure (defaulting to the result type's stock
reference when omitted): delivers normalized `Prob` λCh code returning a finite
nonnegative number at each parameter and point whose expectation equals a
jointly measurable Radon-Nikodym density of the target.

An answer discharges safe denotation of `program`, existence of a jointly
measurable density reconstructing `program`'s measure against the reference,
and unbiasedness of the delivered random estimator at every parameter and point
(making no finite-variance claim).

Surface syntax: `request e : DensityEstimate p := derive` or
`request e : DensityEstimate p ν := derive` (elaborating to
`Encoded.Estimate.ChurchDensityEstimateAnswer`), used as a premise for
pseudo-marginal and importance rules. -/
@[api requests]
def _root_.RePPL.Inference.Weighted.Estimate.DensityEstimate :
    Core.RequestMetadata.State.Algorithms.Command.RequestName :=
  {}

request_metadata {
  key := ``unbiasedDensity
  constant := `RePPL.Inference.Weighted.Estimate.DensityEstimate
  form := { answer := `RePPL.Inference.Weighted.Estimate.ChurchDensityEstimateAnswer
            programs := #[`program], reference? := some `reference }
  referenceOptional := true
  construction := .density
  lawAnswer? := some `RePPL.Inference.Weighted.Parameters.DensityEstimateAnswer
  printHeads := #[`RePPL.Inference.Weighted.Estimate.ChurchDensityEstimateAnswer]
  explanation := "Random Church code read at each parameter and point, whose mean is a jointly measurable density reconstructing the target against the stated or stock reference."
  reading := {
    noun := "a density estimator for `{program}`"
    run := "each run returns a finite nonnegative number at a point"
    returns := "a finite number `d ≥ 0` at each point `x : {value}`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. This measure has a density against a reference measure ν on \
      `{value}`: the one the request states, or the stock reference of `{value}` when it \
      states none. At each point `x`, the average of `d` over runs of `{answer}` is an \
      unbiased estimate of that density at `x`." } }

request_facts {
  key := ``unbiasedDensity
  category := some .qualified }

/-- Encoded `Answer` type alias behind `DensityEstimate program reference`:
packages `unbiasedDensity`-qualified `densityRequest` over the inferred
`Encoding source environment`, delivering normalized `Prob` code over
`(context, ty)` whose mean equals a jointly measurable density of `program`
against `reference` (defaulting to `stock_reference`).

Discharges safe denotation of `program`, density existence against `reference`,
and unbiasedness of the delivered stochastic estimator at every encoded
parameter and point.

Surface users write `request e : DensityEstimate program := ...` or
`request e : DensityEstimate program ν := ...` rather than passing `source`,
`environment`, `result`, and `encoding` manually. -/
@[api requests]
abbrev ChurchDensityEstimateAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (reference : Kernel source result.space := by stock_reference)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (densityRequest (Exact.Encoded.churchDensityCode environment result encoding) reference)
        (churchDensityEstimate source environment result encoding) unbiasedDensity).pullback
      (Exact.Plan.familyView source environment result encoding.encode encoding.measurable))
    program

/-- The request's satisfaction, unfolded: some jointly measurable density
reconstructs the target against the reference, and the delivered kernel is an
unbiased estimate of it at every parameter and point. -/
@[trust_claim] theorem sat_unbiasedDensity {β : Type} {target : Space β}
    {delivery : Core.Request.Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Core.Request.Interface (Kernel (Space.product source target) nonnegativeBorel)}
    {law : Kernel source target}
    {estimator : Kernel (Space.product source target) nonnegativeBorel} :
    Core.Request.Sat
        (Core.Guarantee.qualify (densityRequest delivery reference) interface unbiasedDensity) law
        estimator ↔
      ∃ density : α → β → ENNReal,
        (ENNRealMeasurable (Space.product source target) (fun pair => density pair.1 pair.2) ∧
            ∀ input, Measure.IsDensity (law input) (reference input) (density input)) ∧
          UnbiasedEstimate (fun pair => density pair.1 pair.2) estimator :=
  Iff.rfl

/-- A satisfied estimate request, read at one parameter: the estimator's
section there is an unbiased estimate of a density of the target's fiber. -/
@[trust_claim] theorem unbiasedDensity_section {β : Type} {target : Space β}
    {delivery : Core.Request.Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Core.Request.Interface (Kernel (Space.product source target) nonnegativeBorel)}
    {law : Kernel source target} {estimator : Kernel (Space.product source target) nonnegativeBorel}
    (satisfied : Core.Request.Sat
      (Core.Guarantee.qualify (densityRequest delivery reference) interface unbiasedDensity) law
      estimator)
    (parameter : α) :
    ∃ density : β → ENNReal,
      Measure.IsDensity (law parameter) (reference parameter) density ∧
        UnbiasedEstimate density
          (estimator.precomp (fun point => (parameter, point))
            (Kernel.pair_left_measurable parameter)) :=
  let ⟨density, ⟨_, isDensity⟩, unbiased⟩ := sat_unbiasedDensity.mp satisfied
  ⟨density parameter, isDensity parameter, unbiased.section parameter⟩

/-! ### Reciprocal samplers -/

/-- Weighted draws properly weighted for the reference restricted to the set
where the program's density is positive. The density must be finite at almost
every point of the reference. -/
@[trust_claim] def reciprocallyWeighted {β : Type} {target : Space β}
    (reference : Kernel source target) :
    Core.Guarantee (α → β → ENNReal) (Kernel source (Space.product target nonnegativeBorel)) :=
  fun density sampler =>
    ∀ parameter,
      (reference parameter).AE (fun point => density parameter point ≠ ENNReal.top) ∧
        ProperlyWeighted
          ((reference parameter).restrict fun point => density parameter point ≠ ENNReal.zero)
          (sampler parameter)

/-- Surface request name for a reciprocal sampler of a λCh program against an
explicit reference measure `ν`: delivers normalized `Prob` weighted-draw code
returning `(x, w)` that is properly weighted for `ν` restricted to the target's
positive-density support.

An answer discharges safe denotation of `program`, existence of a jointly
measurable density against `ν` that is finite `ν`-almost everywhere, and proper
weighting over the positive-density support (a guarantee on weighted averages
`w · f(x)`, not pointwise equality of `w` to `1 / d(x)`).

Surface syntax: `request r : ReciprocalSampler p ν := derive` (elaborating to
`Encoded.Estimate.ChurchReciprocalAnswer`), constructed by `reciprocalOfExact`
or `reciprocalOfWeighted`. -/
@[api requests]
def _root_.RePPL.Inference.Weighted.Estimate.ReciprocalSampler :
    Core.RequestMetadata.State.Algorithms.Command.RequestName :=
  {}

request_metadata {
  key := ``reciprocallyWeighted
  constant := `RePPL.Inference.Weighted.Estimate.ReciprocalSampler
  form := { answer := `RePPL.Inference.Weighted.Estimate.ChurchReciprocalAnswer
            programs := #[`program], reference? := some `reference }
  construction := .density
  lawAnswer? := some `RePPL.Inference.Weighted.Parameters.ReciprocalAnswer
  printHeads := #[`RePPL.Inference.Weighted.Estimate.ChurchReciprocalAnswer]
  explanation := "Weighted Church draws properly weighted for the stated reference restricted to positive-density support, with a jointly measurable density reconstructing the target and finite almost everywhere against that reference."
  reading := {
    noun := "a reciprocal sampler for `{program}`"
    run := "each run returns a value and a nonnegative weight"
    returns := "a value `x : {value}` and a weight `w ≥ 0`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. This measure has a density against the reference measure ν \
      that the request states, finite almost everywhere. Runs of `{answer}` estimate \
      integrals against ν over the points where that density is positive: for any measurable \
      `f ≥ 0`, the average of `w · f(x)` over runs is an unbiased estimate of the integral \
      of f against ν over those points. The guarantee concerns these averages. A single \
      weight need not equal one over the density at its value." } }

request_facts {
  key := ``reciprocallyWeighted
  category := some .qualified }

/-- Encoded `Answer` type alias behind `ReciprocalSampler program reference`:
packages `reciprocallyWeighted`-qualified `densityRequest` over the inferred
`Encoding source environment`, delivering normalized `Prob` weighted-draw code
properly weighted for `reference` restricted to `program`'s positive-density
support.

Discharges safe denotation of `program`, existence of a jointly measurable
density finite `reference`-almost everywhere, and proper weighting over the
positive-density set.

Surface users write `request r : ReciprocalSampler program ν := ...` rather
than instantiating `source`, `environment`, `result`, and `encoding` directly. -/
@[api requests]
abbrev ChurchReciprocalAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (reference : Kernel source result.space)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (densityRequest (Exact.Encoded.churchDensityCode environment result encoding) reference)
        (Exact.Tools.churchWeightedFamily source environment result encoding.encode encoding.measurable)
        (reciprocallyWeighted reference)).pullback
      (Exact.Plan.familyView source environment result encoding.encode encoding.measurable))
    program

/-- The request's satisfaction, unfolded: some jointly measurable density
reconstructs the target against the reference, it is finite at almost every
point of the reference, and the delivered weighted law is properly weighted for
the reference restricted to the density's support. -/
@[trust_claim] theorem sat_reciprocallyWeighted {β : Type} {target : Space β}
    {delivery : Core.Request.Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Core.Request.Interface (Kernel source (Space.product target nonnegativeBorel))}
    {law : Kernel source target} {sampler : Kernel source (Space.product target nonnegativeBorel)} :
    Core.Request.Sat
        (Core.Guarantee.qualify (densityRequest delivery reference) interface
          (reciprocallyWeighted reference))
        law sampler ↔
      ∃ density : α → β → ENNReal,
        (ENNRealMeasurable (Space.product source target) (fun pair => density pair.1 pair.2) ∧
            ∀ input, Measure.IsDensity (law input) (reference input) (density input)) ∧
          ∀ parameter,
            (reference parameter).AE (fun point => density parameter point ≠ ENNReal.top) ∧
              ProperlyWeighted
                ((reference parameter).restrict fun point => density parameter point ≠ ENNReal.zero)
                (sampler parameter) :=
  Iff.rfl

/-! ### Strict reciprocal samplers -/

/-- A reciprocal sampler whose drawn point follows the program's law at every
parameter: the reciprocal request, and the law of the draw's first coordinate.
-/
@[implicit_reducible, trust_claim] def strictReciprocalRequest {β : Type} {target : Space β}
    (delivery : Core.Request.Interface (α → β → ENNReal)) (reference : Kernel source target)
    (interface : Core.Request.Interface (Kernel source (Space.product target nonnegativeBorel))) :
    Core.Request (Kernel source target) :=
  Core.Request.request interface fun law sampler =>
    Core.Request.Sat
        (Core.Guarantee.qualify (densityRequest delivery reference) interface
          (reciprocallyWeighted reference))
        law sampler ∧
      ∀ parameter,
        (sampler parameter).map Prod.fst (Space.first_measurable target nonnegativeBorel) =
          law parameter

/-- A strict reciprocal sampler for a probability program against a stated
reference, delivered as weighted Church code. -/
abbrev ChurchStrictReciprocalAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : Code context .prob ty)
    (reference : Kernel source result.space)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    ((strictReciprocalRequest (Exact.Encoded.churchDensityCode environment result encoding) reference
        (Exact.Tools.churchWeightedFamily source environment result encoding.encode
          encoding.measurable)).pullback
      (Exact.Plan.familyView source environment result encoding.encode encoding.measurable))
    program

/-- The strict request's satisfaction, unfolded: the reciprocal request's, and
at every parameter the drawn point's law is the program's. -/
@[trust_claim] theorem sat_strictReciprocal {β : Type} {target : Space β}
    {delivery : Core.Request.Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Core.Request.Interface (Kernel source (Space.product target nonnegativeBorel))}
    {law : Kernel source target} {sampler : Kernel source (Space.product target nonnegativeBorel)} :
    Core.Request.Sat (strictReciprocalRequest delivery reference interface) law sampler ↔
      Core.Request.Sat
          (Core.Guarantee.qualify (densityRequest delivery reference) interface
            (reciprocallyWeighted reference))
          law sampler ∧
        ∀ parameter,
          (sampler parameter).map Prod.fst (Space.first_measurable target nonnegativeBorel) =
            law parameter :=
  Iff.rfl

/-- A satisfied strict request, read at one parameter, is Probability's strict
reciprocal sampler for the target's fiber. -/
@[trust_claim] theorem strictReciprocal_section {β : Type} {target : Space β}
    {delivery : Core.Request.Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Core.Request.Interface (Kernel source (Space.product target nonnegativeBorel))}
    {law : Kernel source target} {sampler : Kernel source (Space.product target nonnegativeBorel)}
    (satisfied : Core.Request.Sat (strictReciprocalRequest delivery reference interface) law
      sampler)
    (parameter : α) :
    StrictReciprocal (reference parameter) (law parameter) (sampler parameter) := by
  obtain ⟨⟨density, ⟨measurable, isDensity⟩, reciprocal⟩, marginal⟩ := satisfied
  obtain ⟨finite, properlyWeighted⟩ := reciprocal parameter
  exact ⟨⟨density parameter, Kernel.jointly_measurable_slice measurable parameter,
      isDensity parameter, finite, properlyWeighted⟩,
    marginal parameter⟩

/-- A strict reciprocal answer forgets the drawn point's law and keeps its
exhibit. -/
@[macro_inline, trust_claim] def ChurchStrictReciprocalAnswer.weak {source : Space α}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context .prob ty} {reference : Kernel source result.space}
    {encoding : Encoding source environment}
    (answer : ChurchStrictReciprocalAnswer source environment result program reference encoding) :
    ChurchReciprocalAnswer source environment result .prob program reference encoding where
  exhibit := answer.exhibit
  holds :=
    let ⟨target, witness, denotes, ⟨satisfied, _⟩, realizes⟩ := answer.holds
    ⟨target, witness, denotes, satisfied, realizes⟩

/-! ### Paired samplers and estimates -/

/-- Deliver two exhibits together, each realizing its own witness. -/
@[implicit_reducible, trust_claim] def bothInterface {V W : Type} (first : Core.Request.Interface V)
    (second : Core.Request.Interface W) : Core.Request.Interface (V × W) where
  Exhibit := Core.Request.Exh first × Core.Request.Exh second
  realizes exhibit witness := Core.Request.Realizes first exhibit.1 witness.1 ∧
    Core.Request.Realizes second exhibit.2 witness.2

/-- A weighted sampler paired with a density estimator. The estimator is an
s-finite, unbiased estimate of the density at every parameter and point, and at
every parameter the sampler's weighted law is the extended target of the
reference and the estimator's section there, read at its own estimate. -/
@[trust_claim] def pairedWith {β : Type} {target : Space β} (reference : Kernel source target) :
    Core.Guarantee (α → β → ENNReal)
      (Kernel source (Space.product target nonnegativeBorel) ×
        Kernel (Space.product source target) nonnegativeBorel) :=
  fun density delivered =>
    ∃ estimatorFinite : Kernel.IsSFinite delivered.2,
      UnbiasedEstimate (fun pair => density pair.1 pair.2) delivered.2 ∧
        ∀ parameter,
          delivered.1 parameter =
            extendedTarget (reference parameter)
              (delivered.2.precomp (fun point => (parameter, point))
                (Kernel.pair_left_measurable parameter))
              (estimatorFinite.precomp _ (Kernel.pair_left_measurable parameter)) Prod.snd

/-- A weighted sampler and a density estimate for a program against a stated
reference, paired in Lew's sense. -/
@[implicit_reducible, trust_claim] def pairedRequest {β : Type} {target : Space β}
    (delivery : Core.Request.Interface (α → β → ENNReal)) (reference : Kernel source target)
    (interface : Core.Request.Interface (Kernel source (Space.product target nonnegativeBorel) ×
      Kernel (Space.product source target) nonnegativeBorel)) :
    Core.Request (Kernel source target) :=
  Core.Guarantee.qualify (densityRequest delivery reference) interface (pairedWith reference)

/-- A paired sampler and estimate for a probability program against a stated
reference: weighted Church code, and random Church code on the point. -/
abbrev ChurchPairedAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : Code context .prob ty)
    (reference : Kernel source result.space)
    (encoding : Encoding source environment := by infer_encoding) :=
  Core.Law.LawAnswer
    ((pairedRequest (Exact.Encoded.churchDensityCode environment result encoding) reference
        (bothInterface
          (Exact.Tools.churchWeightedFamily source environment result encoding.encode encoding.measurable)
          (churchDensityEstimate source environment result encoding))).pullback
      (Exact.Plan.familyView source environment result encoding.encode encoding.measurable))
    program

/-- The paired request's satisfaction, unfolded: some jointly measurable
density reconstructs the target against the reference, and the delivered pair
is paired against it. -/
@[trust_claim] theorem sat_paired {β : Type} {target : Space β}
    {delivery : Core.Request.Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Core.Request.Interface (Kernel source (Space.product target nonnegativeBorel) ×
      Kernel (Space.product source target) nonnegativeBorel)}
    {law : Kernel source target}
    {delivered : Kernel source (Space.product target nonnegativeBorel) ×
      Kernel (Space.product source target) nonnegativeBorel} :
    Core.Request.Sat (pairedRequest delivery reference interface) law delivered ↔
      ∃ density : α → β → ENNReal,
        (ENNRealMeasurable (Space.product source target) (fun pair => density pair.1 pair.2) ∧
            ∀ input, Measure.IsDensity (law input) (reference input) (density input)) ∧
          pairedWith reference density delivered :=
  Iff.rfl

/-- A satisfied paired request, read at one parameter, is Probability's `Paired`
for the target's fiber. -/
@[trust_claim] theorem paired_section {β : Type} {target : Space β}
    {delivery : Core.Request.Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Core.Request.Interface (Kernel source (Space.product target nonnegativeBorel) ×
      Kernel (Space.product source target) nonnegativeBorel)}
    {law : Kernel source target}
    {delivered : Kernel source (Space.product target nonnegativeBorel) ×
      Kernel (Space.product source target) nonnegativeBorel}
    (satisfied : Core.Request.Sat (pairedRequest delivery reference interface) law delivered)
    (parameter : α) :
    ∃ (density : β → ENNReal) (estimatorFinite : Kernel.IsSFinite delivered.2),
      Paired (reference parameter) (law parameter) density
        (delivered.2.precomp (fun point => (parameter, point))
          (Kernel.pair_left_measurable parameter))
        (estimatorFinite.precomp _ (Kernel.pair_left_measurable parameter))
        (delivered.1 parameter) :=
  let ⟨density, ⟨_, isDensity⟩, estimatorFinite, unbiased, joint⟩ := sat_paired.mp satisfied
  ⟨density parameter, estimatorFinite,
    ⟨isDensity parameter, unbiased.section parameter, joint parameter⟩⟩

end RePPL.Inference.Weighted.Estimate

namespace RePPL.Inference.Weighted.Estimate

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-! ### Weight values

Church has no nonnegative division, so code that divides weights divides their
real readings and clamps once, reading `t / 0` as zero. Importance quotients
and reciprocal weights both read their values this way. -/

/-- The quotient the density code returns for a target value `t` and a
proposal value `s`: `t / s` where `s` classifies as a positive, and the
density ratio's zero where it vanishes. -/
noncomputable def importanceWeightValue (targetValue proposalValue : NNReal) : NNReal :=
  match Ch.Carrier.Base.base.classify .positive proposalValue.val with
  | .inl _ => NNReal.ofRat 0 (by decide)
  | .inr divisor =>
      Ch.Syntax.Core.UnaryOp.eval Ch.Carrier.Base.base .clamp
        (Ch.Syntax.Core.BinaryOp.eval Ch.Carrier.Base.base (.div (d := .all) (e := .positive) rfl)
          ⟨targetValue.val, Ch.Carrier.Base.base.in_all _⟩ divisor)

/-- The quotient is Probability's quotient of the two weights. -/
@[trust_claim] theorem importanceWeightValue_div (targetValue proposalValue : NNReal) :
    importanceWeightValue targetValue proposalValue = NNReal.div targetValue proposalValue := by
  unfold importanceWeightValue
  by_cases positive : lt zero proposalValue.toReal
  · rw [show Ch.Carrier.Base.base.classify .positive proposalValue.val =
        .inr ⟨proposalValue.toReal, positive⟩
        from Ch.Carrier.Uniform.toPositive_of_positive positive]
    apply NNReal.ext
    change (NNReal.ofReal (div targetValue.toReal proposalValue.toReal)).toReal =
      (NNReal.div targetValue proposalValue).toReal
    rw [NNReal.toReal_div]
    exact NNReal.toReal_ofReal (div_nonnegative targetValue.property proposalValue.property)
  · rw [show Ch.Carrier.Base.base.classify .positive proposalValue.val = .inl ()
        from Ch.Carrier.Uniform.toPositive_of_not_positive positive]
    have vanishes : proposalValue = NNReal.zero := by
      rcases NNReal.eq_zero_or_zero_lt proposalValue with zero | above
      · exact zero
      · exact absurd (by rw [← NNReal.toReal_zero]; exact above) positive
    apply NNReal.ext
    change (NNReal.ofRat 0 (by decide)).toReal = (NNReal.div targetValue proposalValue).toReal
    rw [NNReal.toReal_div, vanishes, NNReal.toReal_zero, div_zero, NNReal.ofRat_zero,
      NNReal.toReal_zero]

/-- The quotient is Probability's density ratio of the two finite densities:
zero where the proposal's vanishes, and the quotient elsewhere. -/
theorem importanceWeightValue_eq {β : Type} (targetWeight proposalWeight : β → NNReal) (value : β) :
    importanceWeightValue (targetWeight value) (proposalWeight value) =
      densityRatio (fun point => ENNReal.finite (targetWeight point))
        (fun point => ENNReal.finite (proposalWeight point)) value := by
  classical
  rw [importanceWeightValue_div]
  unfold densityRatio
  by_cases vanishing : proposalWeight value = NNReal.zero
  · have zeroFinite : ENNReal.finite (proposalWeight value) = ENNReal.zero := by
      rw [vanishing]
      rfl
    rw [ite_eq_left zeroFinite]
    show NNReal.div _ _ = NNReal.zero
    apply NNReal.ext
    rw [NNReal.toReal_div, vanishing, NNReal.toReal_zero, div_zero]
  · have nonzero : ENNReal.finite (proposalWeight value) ≠ ENNReal.zero := fun equal =>
      vanishing (ENNReal.finite.inj equal)
    rw [ite_eq_right nonzero]

/-- The value the reciprocal draw returns is the reciprocal of the density
value, read as zero at zero. -/
@[trust_claim] theorem importanceWeightValue_one (value : NNReal) :
    importanceWeightValue (NNReal.ofRat 1 (by decide)) value = NNReal.div NNReal.one value := by
  rw [importanceWeightValue_div, show NNReal.ofRat 1 (by decide) = NNReal.one from NNReal.ofRat_one]

/-! ### Weight values on carriers

Code that divides weights classifies the divisor's real reading as a positive,
divides by it, and clamps once. At a zero divisor it reads an explicit zero,
which is Probability's density ratio there: zero where the proposal vanishes. -/

section LawQBS

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

variable {context : Ctx} {result : Ty} {X Y : Core.Law.QSpace}

/-- The mean of a QBS density estimator, constructed as a QBS morphism into
`SFinite.weightSpace` via scoring its draws (`Weighted.Estimation.Sample.mean_eq_mass`). -/
noncomputable def estimatorMean
    (estimator : Hom (QuasiBorel.Space.product (space result) X)
      (Probability.object (space (.real .nonneg)))) :
    Hom (QuasiBorel.Space.product (space result) X) SFinite.weightSpace :=
  Hom.comp (SFinite.mass (space .unit))
    (Hom.comp (SFinite.extend Ch.Meaning.Space.Primitive.scoreValue)
      (Hom.comp (SFinite.ofProbabilityHom (space (.real .nonneg))) estimator))

/-- The mean morphism evaluates to the Lebesgue integral of the estimator's
finite weight at every point and parameter. -/
@[trust_claim] theorem estimatorMean_apply
    (estimator : Hom (QuasiBorel.Space.product (space result) X)
      (Probability.object (space (.real .nonneg))))
    (value : (space result).Carrier) (x : X.Carrier) :
    estimatorMean estimator (value, x) =
      Measure.lintegral (estimator (value, x)).val.val ENNReal.finite :=
  (Weighted.Estimation.Sample.mean_eq_mass (estimator (value, x))).symm

/-- QBS density-estimate delivery as random probability code over `(result :: context)`,
with no `FirstOrder` premise on `context` or `result`. -/
@[implicit_reducible, trust_claim] noncomputable def densityEstimateInterface
    (encode : Hom X (environment context)) (result : Ty) :
    Core.Request.Interface
      (Hom (QuasiBorel.Space.product (space result) X)
        (Probability.object (space (.real .nonneg)))) where
  Exhibit := Code (result :: context) .prob (.real .nonneg)
  realizes code estimator :=
    ∃ safe : Safe code Measure.Set.univ,
      ∀ x value, Safe.Meaning.meaning code safe (value, encode x) = estimator (value, x)

/-- At every parameter and point, the QBS probability estimator's mean weight
equals the density morphism there. -/
@[trust_claim] def unbiasedDensityAt :
    Core.Guarantee
      (Hom (QuasiBorel.Space.product (space result) X) SFinite.weightSpace)
      (Hom (QuasiBorel.Space.product (space result) X)
        (Probability.object (space (.real .nonneg)))) :=
  fun density estimator =>
    ∀ x value, Measure.lintegral (estimator (value, x)).val.val ENNReal.finite = density (value, x)

/-- Law-level density-estimate request at arbitrary QBS encoding `encode` and
arbitrary result type `result` against any s-finite reference family. -/
@[implicit_reducible, trust_claim] noncomputable def densityEstimateAt
    (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  Core.Guarantee.qualify
    (Density.Law.densityCodeAt encode result reference)
    (densityEstimateInterface encode result)
    unbiasedDensityAt

/-- Unfolded satisfaction of `densityEstimateAt`. -/
@[trust_claim] theorem sat_densityEstimateAt
    {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)}
    {target : Core.Law.LawFamily (environment context) (space result)}
    {estimator : Hom (QuasiBorel.Space.product (space result) X)
      (Probability.object (space (.real .nonneg)))} :
    Core.Request.Sat (densityEstimateAt encode result reference) target estimator ↔
      ∃ density : Hom (QuasiBorel.Space.product (space result) X) SFinite.weightSpace,
        (∀ x, target (encode x) =
            SFinite.weight (Density.Law.sectionWeight density x) (reference x)) ∧
          ∀ x value, Measure.lintegral (estimator (value, x)).val.val ENNReal.finite =
            density (value, x) :=
  Iff.rfl

/-- A law-level density estimate answers against any pointwise equal reference. -/
@[macro_inline, trust_claim] def densityEstimateAt_congrRef
    {encode : Hom X (environment context)}
    {reference other : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (same : ∀ x, reference x = other x)
    (answer : Core.Law.LawAnswer (densityEstimateAt encode result reference) program) :
    Core.Law.LawAnswer (densityEstimateAt encode result other) program where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, estimator, denotes, ⟨density, isDensity, unbiased⟩, realizes⟩ := answer.holds
    exact ⟨target, estimator, denotes,
      ⟨density, fun x => (isDensity x).trans (congrArg (SFinite.weight _) (same x)), unbiased⟩,
      realizes⟩

/-- A law-level density estimate reindexes along any parameter map factoring
through its encoding. -/
@[macro_inline, trust_claim] def densityEstimateAt_reindex (along : Hom Y X)
    {encode : Hom X (environment context)} {encode' : Hom Y (environment context)}
    (same : ∀ y, encode (along y) = encode' y)
    {reference : X.Carrier → SFinite.Law (space result)} {grade : Grade}
    {program : Code context grade result}
    (answer : Core.Law.LawAnswer (densityEstimateAt encode result reference) program) :
    Core.Law.LawAnswer (densityEstimateAt encode' result fun y => reference (along y)) program where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, estimator, denotes, ⟨density, isDensity, unbiased⟩, safe, realized⟩ := answer.holds
    refine ⟨target,
      Hom.comp estimator (QuasiBorel.Space.productMap (Hom.identity (space result)) along),
      denotes,
      ⟨Density.Law.reindexWeight along density,
        Density.Law.reindex_satisfies along same isDensity,
        fun y value => unbiased (along y) value⟩,
      safe, fun y value => ?_⟩
    exact (congrArg (fun env => Safe.Meaning.meaning answer.exhibit safe (value, env))
      (same y)).symm.trans (realized (along y) value)

/-- Law-level reciprocal-weighting guarantee at arbitrary QBS encoding and result
type: density is finite `reference`-almost everywhere, and the sampler's
weighted barycenter equals `reference` restricted to positive density support. -/
@[trust_claim] def reciprocallyWeightedAt (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Guarantee
      (Hom (QuasiBorel.Space.product (space result) X) SFinite.weightSpace)
      (Core.Law.LawFamily (environment context) (space (.product result (.real .nonneg)))) :=
  fun density sampler =>
    ∀ x,
      (reference x).val.AE (fun point => Density.Law.sectionWeight density x point ≠ ENNReal.top) ∧
        (SFinite.bind (sampler (encode x)) (SFinite.weightedLane (space result))).val =
          (reference x).val.restrict fun point =>
            Density.Law.sectionWeight density x point ≠ ENNReal.zero

/-- Law-level reciprocal-sampler request over any QBS encoding and result type. -/
@[implicit_reducible, trust_claim] noncomputable def reciprocalAt
    (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  Core.Guarantee.qualify
    (Density.Law.densityCodeAt encode result reference)
    (Exact.Law.lawInterfaceAt context .prob (.product result (.real .nonneg)))
    (reciprocallyWeightedAt encode result reference)

/-- Law-level strict reciprocal-sampler request: additionally requires the
drawn point's marginal law to equal the target's law at every encoded parameter. -/
@[implicit_reducible, trust_claim] noncomputable def strictReciprocalAt
    (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  Core.Request.request
    (Exact.Law.lawInterfaceAt context .prob (.product result (.real .nonneg)))
    fun target sampler =>
      Core.Request.Sat (reciprocalAt encode result reference) target sampler ∧
        ∀ x, SFinite.map (QuasiBorel.Space.first (space result) (space (.real .nonneg)))
          (sampler (encode x)) = target (encode x)

/-- A strict reciprocal answer at the QBS law forgets its marginal equality and
keeps its exhibit. -/
@[macro_inline, trust_claim] def strictReciprocalAt_weak
    {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space result)}
    {program : Code context .prob result}
    (answer : Core.Law.LawAnswer (strictReciprocalAt encode result reference) program) :
    Core.Law.LawAnswer (reciprocalAt encode result reference) program where
  exhibit := answer.exhibit
  holds :=
    let ⟨target, witness, denotes, ⟨satisfied, _⟩, realizes⟩ := answer.holds
    ⟨target, witness, denotes, satisfied, realizes⟩

/-- The QBS extended target of a reference law and density estimator at one
parameter: draw `y` from `reference x`, draw `w` from `estimator (y, x)`, and
reweight `(y, w)` by `w`. -/
noncomputable def pairedTargetAt (reference : X.Carrier → SFinite.Law (space result))
    (estimator : Hom (QuasiBorel.Space.product (space result) X)
      (Probability.object (space (.real .nonneg))))
    (x : X.Carrier) :
    SFinite.Law (space (.product result (.real .nonneg))) :=
  let pairKernel : Hom (space result)
      (SFinite.object (space (.product result (.real .nonneg)))) :=
    Hom.comp (SFinite.extend (SFinite.unit (space (.product result (.real .nonneg)))))
      (Hom.comp
        (SFinite.strength (space result) (space (.real .nonneg)))
        (QuasiBorel.Space.pair (Hom.identity (space result))
          (Hom.comp (SFinite.ofProbabilityHom (space (.real .nonneg)))
            (Hom.comp estimator
              (QuasiBorel.Space.pair (Hom.identity (space result))
                (Hom.constant (space result) X x))))))
  SFinite.weight
    (Hom.comp finiteWeight (QuasiBorel.Space.second (space result) (space (.real .nonneg))))
    (SFinite.bind (reference x) pairKernel)

/-- Law-level pairing guarantee: the estimator is unbiased for the density and
the sampler's law equals `pairedTargetAt reference estimator x` at every parameter. -/
@[trust_claim] def pairedWithAt (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Guarantee
      (Hom (QuasiBorel.Space.product (space result) X) SFinite.weightSpace)
      (Core.Law.LawFamily (environment context) (space (.product result (.real .nonneg))) ×
        Hom (QuasiBorel.Space.product (space result) X)
          (Probability.object (space (.real .nonneg)))) :=
  fun density delivered =>
    unbiasedDensityAt density delivered.2 ∧
      ∀ x, delivered.1 (encode x) = pairedTargetAt reference delivered.2 x

/-- Law-level paired sampler and density-estimate request at arbitrary QBS
encoding and result type. -/
@[implicit_reducible, trust_claim] noncomputable def pairedAt
    (encode : Hom X (environment context)) (result : Ty)
    (reference : X.Carrier → SFinite.Law (space result)) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  Core.Guarantee.qualify
    (Density.Law.densityCodeAt encode result reference)
    (bothInterface
      (Exact.Law.lawInterfaceAt context .prob (.product result (.real .nonneg)))
      (densityEstimateInterface encode result))
    (pairedWithAt encode result reference)

request_facts {
  key := ``densityEstimateAt
  category := some .qualified }

request_facts {
  key := ``reciprocalAt
  category := some .qualified }

end LawQBS

end RePPL.Inference.Weighted.Estimate

namespace RePPL.Inference.Weighted.Parameters

open Probability Probability.QuasiBorel
open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Types
open Exact.Encoded (LawEncoding)

variable {X : Core.Law.QSpace} {context : Ctx} {ty : Ty} {grade : Grade}

/-- Law-level `Answer` alias behind `DensityEstimate program reference` on
general (including higher-order) contexts. -/
abbrev DensityEstimateAnswer (program : Code context grade ty)
    (reference : X.Carrier → SFinite.Law (space ty)) (encoding : LawEncoding X context) :=
  Core.Law.LawAnswer (Estimate.densityEstimateAt encoding.encode ty reference) program

/-- Law-level `Answer` alias behind `ReciprocalSampler program reference` on
general (including higher-order) contexts. -/
abbrev ReciprocalAnswer (program : Code context grade ty)
    (reference : X.Carrier → SFinite.Law (space ty)) (encoding : LawEncoding X context) :=
  Core.Law.LawAnswer (Estimate.reciprocalAt encoding.encode ty reference) program

end RePPL.Inference.Weighted.Parameters
