import RePPL.Ag.Continuous.Encoding
import Problib.Inference.Reciprocal
import Problib.Inference.SPI
import Problib.Measure.Integral.Density.Ratio
import Trust.Claim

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
  Problib's `UnbiasedEstimate` on the product of parameters and points).
* `ChurchReciprocalAnswer` asks for a weighted sampler whose weighted draws
  are properly weighted for the reference restricted to where the density is
  positive, with the density finite at almost every point of the reference
  (`reciprocallyWeighted`). It promises nothing about the law of the drawn
  point, so it depends on the program only through its density's support.
* `ChurchStrictReciprocalAnswer` also asks the drawn point to follow the
  program's law (`strictReciprocalRequest`). At each parameter it is Problib's
  `StrictReciprocal` (`strictReciprocal_section`), and it forgets to the
  reciprocal answer with the same exhibit and ledger
  (`ChurchStrictReciprocalAnswer.weak`).

* `ChurchPairedAnswer` delivers a weighted sampler and a density estimate
  together, paired in Lew's sense (`pairedRequest`): the estimate is unbiased,
  and the sampler's weighted law is the extended target of the reference and
  the estimator, read at its own estimate. At each parameter it is Problib's
  `Paired` (`paired_section`), which Metropolis–Hastings with a stochastic
  proposal density consumes. No strict reciprocal answer converts to it:
  Problib's `unpaired_strict` gives two strict samplers for one proposal whose
  naive acceptance test breaks invariance.

A consumer that needs only the semantic fact reads it through
`sat_unbiasedDensity`, `unbiasedDensity_section`,
`sat_reciprocallyWeighted` or `paired_section`, and never unfolds an
interface.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Real
open Problib.Inference
open Ch Ch.Semantics

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-! ### Density estimates -/

/-- Density estimates as random Church code whose head variable is the point:
`churchFamily` at weights over the parameters and the point, encoded by the
request's encoding extended by the point. -/
@[implicit_reducible, trust_claim] noncomputable def churchDensityEstimate (source : Space α)
    (environment : FirstOrderContext context) (point : FirstOrder ty)
    (encoding : Encoding source environment) :
    Interface (Kernel (Space.product source point.space) weightSpace) :=
  Encoded.churchFamily (Space.product source point.space)
    (FirstOrderContext.cons point environment) .nnreal .prob
    (Encoding.extend point (inner := encoding))

/-- At every parameter and point, a probability law of finite estimates whose
mean is the density there. -/
@[trust_claim] def unbiasedDensity {β : Type} {target : Space β} :
    Guarantee (α → β → ENNReal) (Kernel (Space.product source target) weightSpace) :=
  fun density estimator => UnbiasedEstimate (fun pair => density pair.1 pair.2) estimator

/-- A density estimate against a stated reference, delivered as random Church
code over the point and the parameters. -/
abbrev ChurchDensityEstimateAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (reference : Kernel source result.space := by stock_reference)
    (encoding : Encoding source environment := by infer_encoding) :=
  Answer (churchLawSubject context grade ty)
    ((qualify (densityRequest (Encoded.churchDensityCode environment result encoding) reference)
      (churchDensityEstimate source environment result encoding) unbiasedDensity).pullback
      (familyView source environment result encoding.encode encoding.measurable))
    program

/-- The request's satisfaction, unfolded: some jointly measurable density
reconstructs the target against the reference, and the delivered kernel is an
unbiased estimate of it at every parameter and point. -/
@[trust_claim] theorem sat_unbiasedDensity {β : Type} {target : Space β}
    {delivery : Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Interface (Kernel (Space.product source target) weightSpace)}
    {law : Kernel source target} {estimator : Kernel (Space.product source target) weightSpace} :
    Sat (qualify (densityRequest delivery reference) interface unbiasedDensity) law estimator ↔
      ∃ density : α → β → ENNReal,
        (ENNRealMeasurable (Space.product source target) (fun pair => density pair.1 pair.2) ∧
          ∀ input, Measure.IsDensity (law input) (reference input) (density input)) ∧
        UnbiasedEstimate (fun pair => density pair.1 pair.2) estimator :=
  Iff.rfl

/-- A satisfied estimate request, read at one parameter: the estimator's
section there is an unbiased estimate of a density of the target's fiber. -/
@[trust_claim] theorem unbiasedDensity_section {β : Type} {target : Space β}
    {delivery : Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Interface (Kernel (Space.product source target) weightSpace)}
    {law : Kernel source target} {estimator : Kernel (Space.product source target) weightSpace}
    (satisfied :
      Sat (qualify (densityRequest delivery reference) interface unbiasedDensity) law estimator)
    (parameter : α) :
    ∃ density : β → ENNReal,
      Measure.IsDensity (law parameter) (reference parameter) density ∧
        UnbiasedEstimate density (estimator.precomp (fun point => (parameter, point))
          (Kernel.pair_left_measurable parameter)) :=
  let ⟨density, ⟨_, isDensity⟩, unbiased⟩ := sat_unbiasedDensity.mp satisfied
  ⟨density parameter, isDensity parameter, unbiased.section parameter⟩

/-! ### Reciprocal samplers -/

/-- Weighted draws properly weighted for the reference restricted to the set
where the program's density is positive. The density must be finite at almost
every point of the reference. -/
@[trust_claim] def reciprocallyWeighted {β : Type} {target : Space β} (reference : Kernel source target) :
    Guarantee (α → β → ENNReal) (Kernel source (Space.product target weightSpace)) :=
  fun density sampler => ∀ parameter,
    (reference parameter).AE (fun point => density parameter point ≠ ENNReal.top) ∧
      ProperlyWeighted ((reference parameter).restrict fun point =>
        density parameter point ≠ ENNReal.zero) (sampler parameter)

/-- A reciprocal sampler for a program against a stated reference, delivered
as weighted Church code. -/
abbrev ChurchReciprocalAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (grade : Grade) (program : Code context grade ty)
    (reference : Kernel source result.space)
    (encoding : Encoding source environment := by infer_encoding) :=
  Answer (churchLawSubject context grade ty)
    ((qualify (densityRequest (Encoded.churchDensityCode environment result encoding) reference)
      (Encoded.churchFamily source environment (.product result .nnreal) .prob encoding)
      (reciprocallyWeighted reference)).pullback
      (familyView source environment result encoding.encode encoding.measurable))
    program

/-- The request's satisfaction, unfolded: some jointly measurable density
reconstructs the target against the reference, it is finite at almost every
point of the reference, and the delivered weighted law is properly weighted for
the reference restricted to the density's support. -/
@[trust_claim] theorem sat_reciprocallyWeighted {β : Type} {target : Space β}
    {delivery : Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Interface (Kernel source (Space.product target weightSpace))}
    {law : Kernel source target} {sampler : Kernel source (Space.product target weightSpace)} :
    Sat (qualify (densityRequest delivery reference) interface (reciprocallyWeighted reference))
        law sampler ↔
      ∃ density : α → β → ENNReal,
        (ENNRealMeasurable (Space.product source target) (fun pair => density pair.1 pair.2) ∧
          ∀ input, Measure.IsDensity (law input) (reference input) (density input)) ∧
        ∀ parameter,
          (reference parameter).AE (fun point => density parameter point ≠ ENNReal.top) ∧
            ProperlyWeighted ((reference parameter).restrict fun point =>
              density parameter point ≠ ENNReal.zero) (sampler parameter) :=
  Iff.rfl

/-! ### Strict reciprocal samplers -/

/-- A reciprocal sampler whose drawn point follows the program's law at every
parameter: the reciprocal request, and the law of the draw's first coordinate.
-/
@[implicit_reducible, trust_claim] def strictReciprocalRequest {β : Type} {target : Space β}
    (delivery : Interface (α → β → ENNReal)) (reference : Kernel source target)
    (interface : Interface (Kernel source (Space.product target weightSpace))) :
    Request (Kernel source target) :=
  request interface fun law sampler =>
    Sat (qualify (densityRequest delivery reference) interface (reciprocallyWeighted reference))
        law sampler ∧
      ∀ parameter, (sampler parameter).map Prod.fst
        (Space.first_measurable target weightSpace) = law parameter

/-- A strict reciprocal sampler for a probability program against a stated
reference, delivered as weighted Church code. -/
abbrev ChurchStrictReciprocalAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : Code context .prob ty)
    (reference : Kernel source result.space)
    (encoding : Encoding source environment := by infer_encoding) :=
  Answer (churchLawSubject context .prob ty)
    ((strictReciprocalRequest (Encoded.churchDensityCode environment result encoding) reference
      (Encoded.churchFamily source environment (.product result .nnreal) .prob encoding)).pullback
      (familyView source environment result encoding.encode encoding.measurable))
    program

/-- The strict request's satisfaction, unfolded: the reciprocal request's, and
at every parameter the drawn point's law is the program's. -/
@[trust_claim] theorem sat_strictReciprocal {β : Type} {target : Space β}
    {delivery : Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Interface (Kernel source (Space.product target weightSpace))}
    {law : Kernel source target} {sampler : Kernel source (Space.product target weightSpace)} :
    Sat (strictReciprocalRequest delivery reference interface) law sampler ↔
      Sat (qualify (densityRequest delivery reference) interface (reciprocallyWeighted reference))
          law sampler ∧
        ∀ parameter, (sampler parameter).map Prod.fst
          (Space.first_measurable target weightSpace) = law parameter :=
  Iff.rfl

/-- A satisfied strict request, read at one parameter, is Problib's strict
reciprocal sampler for the target's fiber. -/
@[trust_claim] theorem strictReciprocal_section {β : Type} {target : Space β}
    {delivery : Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Interface (Kernel source (Space.product target weightSpace))}
    {law : Kernel source target} {sampler : Kernel source (Space.product target weightSpace)}
    (satisfied : Sat (strictReciprocalRequest delivery reference interface) law sampler)
    (parameter : α) :
    StrictReciprocal (reference parameter) (law parameter) (sampler parameter) := by
  obtain ⟨⟨density, ⟨measurable, isDensity⟩, reciprocal⟩, marginal⟩ := satisfied
  obtain ⟨finite, properlyWeighted⟩ := reciprocal parameter
  exact ⟨⟨density parameter, Kernel.jointly_measurable_slice measurable parameter,
    isDensity parameter, finite, properlyWeighted⟩, marginal parameter⟩

/-- A strict reciprocal answer forgets the drawn point's law and keeps its
exhibit and ledger. -/
@[macro_inline, trust_claim] def ChurchStrictReciprocalAnswer.weak {source : Space α}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {program : Code context .prob ty} {reference : Kernel source result.space}
    {encoding : Encoding source environment}
    (answer : ChurchStrictReciprocalAnswer source environment result program reference encoding) :
    ChurchReciprocalAnswer source environment result .prob program reference encoding where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds :=
    let ⟨target, witness, denotes, ⟨satisfied, _⟩, realizes⟩ := answer.holds
    ⟨target, witness, denotes, satisfied, realizes⟩

/-! ### Paired samplers and estimates -/

/-- Deliver two exhibits together, each realizing its own witness. -/
@[implicit_reducible, trust_claim] def bothInterface {V W : Type} (first : Interface V)
    (second : Interface W) : Interface (V × W) where
  Exhibit := Exh first × Exh second
  realizes exhibit witness :=
    Realizes first exhibit.1 witness.1 ∧ Realizes second exhibit.2 witness.2

/-- A weighted sampler paired with a density estimator. The estimator is an
s-finite, unbiased estimate of the density at every parameter and point, and at
every parameter the sampler's weighted law is the extended target of the
reference and the estimator's section there, read at its own estimate. -/
@[trust_claim] def pairedWith {β : Type} {target : Space β} (reference : Kernel source target) :
    Guarantee (α → β → ENNReal)
      (Kernel source (Space.product target weightSpace) ×
        Kernel (Space.product source target) weightSpace) :=
  fun density delivered => ∃ estimatorFinite : Kernel.IsSFinite delivered.2,
    UnbiasedEstimate (fun pair => density pair.1 pair.2) delivered.2 ∧
      ∀ parameter, delivered.1 parameter = extendedTarget (reference parameter)
        (delivered.2.precomp (fun point => (parameter, point))
          (Kernel.pair_left_measurable parameter))
        (estimatorFinite.precomp _ (Kernel.pair_left_measurable parameter)) Prod.snd

/-- A weighted sampler and a density estimate for a program against a stated
reference, paired in Lew's sense. -/
@[implicit_reducible, trust_claim] def pairedRequest {β : Type} {target : Space β}
    (delivery : Interface (α → β → ENNReal)) (reference : Kernel source target)
    (interface : Interface (Kernel source (Space.product target weightSpace) ×
      Kernel (Space.product source target) weightSpace)) :
    Request (Kernel source target) :=
  qualify (densityRequest delivery reference) interface (pairedWith reference)

/-- A paired sampler and estimate for a probability program against a stated
reference: weighted Church code, and random Church code on the point. -/
abbrev ChurchPairedAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (program : Code context .prob ty)
    (reference : Kernel source result.space)
    (encoding : Encoding source environment := by infer_encoding) :=
  Answer (churchLawSubject context .prob ty)
    ((pairedRequest (Encoded.churchDensityCode environment result encoding) reference
      (bothInterface (Encoded.churchFamily source environment (.product result .nnreal) .prob
        encoding) (churchDensityEstimate source environment result encoding))).pullback
      (familyView source environment result encoding.encode encoding.measurable))
    program

/-- The paired request's satisfaction, unfolded: some jointly measurable
density reconstructs the target against the reference, and the delivered pair
is paired against it. -/
@[trust_claim] theorem sat_paired {β : Type} {target : Space β}
    {delivery : Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Interface (Kernel source (Space.product target weightSpace) ×
      Kernel (Space.product source target) weightSpace)}
    {law : Kernel source target}
    {delivered : Kernel source (Space.product target weightSpace) ×
      Kernel (Space.product source target) weightSpace} :
    Sat (pairedRequest delivery reference interface) law delivered ↔
      ∃ density : α → β → ENNReal,
        (ENNRealMeasurable (Space.product source target) (fun pair => density pair.1 pair.2) ∧
          ∀ input, Measure.IsDensity (law input) (reference input) (density input)) ∧
        pairedWith reference density delivered :=
  Iff.rfl

/-- A satisfied paired request, read at one parameter, is Problib's `Paired`
for the target's fiber. -/
@[trust_claim] theorem paired_section {β : Type} {target : Space β}
    {delivery : Interface (α → β → ENNReal)} {reference : Kernel source target}
    {interface : Interface (Kernel source (Space.product target weightSpace) ×
      Kernel (Space.product source target) weightSpace)}
    {law : Kernel source target}
    {delivered : Kernel source (Space.product target weightSpace) ×
      Kernel (Space.product source target) weightSpace}
    (satisfied : Sat (pairedRequest delivery reference interface) law delivered)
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

end RePPL.Ag.Continuous

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-! ### Weight values

Church has no nonnegative division, so code that divides weights divides their
real readings and clamps once, reading `t / 0` as zero. Importance quotients
and reciprocal weights both read their values this way. -/

/-- The quotient the density code returns for a target value `t` and a
proposal value `s`. -/
noncomputable def importanceWeightValue (targetValue proposalValue : NNReal) : NNReal :=
  base.toNNReal (base.realDiv targetValue.toReal proposalValue.toReal)

/-- The quotient is Problib's density ratio of the two finite densities:
zero where the proposal's vanishes, and the quotient elsewhere. -/
theorem importanceWeightValue_eq {β : Type} (targetWeight proposalWeight : β → NNReal)
    (value : β) :
    importanceWeightValue (targetWeight value) (proposalWeight value) =
      densityRatio (fun point => ENNReal.finite (targetWeight point))
        (fun point => ENNReal.finite (proposalWeight point)) value := by
  classical
  unfold densityRatio
  by_cases vanishing : proposalWeight value = NNReal.zero
  · have zeroFinite : ENNReal.finite (proposalWeight value) = ENNReal.zero := by
      rw [vanishing]
      rfl
    rw [ite_eq_left zeroFinite]
    change NNReal.ofReal (div (targetWeight value).toReal (proposalWeight value).toReal) = _
    rw [vanishing]
    change NNReal.ofReal (base.realDiv _ zero) = _
    rw [realDiv_zero]
    exact NNReal.ofReal_toReal NNReal.zero
  · have nonzero : ENNReal.finite (proposalWeight value) ≠ ENNReal.zero := fun equal =>
      vanishing (ENNReal.finite.inj equal)
    rw [ite_eq_right nonzero]
    apply NNReal.ext
    change (NNReal.ofReal (div (targetWeight value).toReal (proposalWeight value).toReal)).toReal =
      (NNReal.div (targetWeight value) (proposalWeight value)).toReal
    rw [NNReal.toReal_div]
    exact NNReal.toReal_ofReal
      (div_nonnegative (targetWeight value).property (proposalWeight value).property)

/-- The value the reciprocal draw returns is the reciprocal of the density
value, read as zero at zero. -/
@[trust_claim] theorem importanceWeightValue_one (value : NNReal) :
    importanceWeightValue (base.nnrealLiteral 1) value = NNReal.div NNReal.one value := by
  have one : base.nnrealLiteral 1 = NNReal.one := NNReal.ofRat_one
  rw [one]
  apply NNReal.ext
  change (NNReal.ofReal (div NNReal.one.toReal value.toReal)).toReal =
    (NNReal.div NNReal.one value).toReal
  rw [NNReal.toReal_div]
  exact NNReal.toReal_ofReal (div_nonnegative NNReal.one.property value.property)

end RePPL.Ch.Semantics
