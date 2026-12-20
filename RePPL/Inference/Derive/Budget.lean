module

public import RePPL.Inference.Weighted.Request
public import RePPL.Inference.SMC.Preserve
public import RePPL.Inference.Weighted.Estimate
public import RePPL.Inference.ADEV.Requests.Directional
public import Probability.Inference.Budget
meta import Trust.Claim

@[expose] public section

/-! No fixed number of calls answers a request about a normalized part.

Probability's `Budget` proves that a builder seeing a part only through a fixed
number of calls to its weighted sampler, with its own randomness, has no readout
whose mean is `2t / (1 + t)` at every `t` in `(0, 1)`, the mass that
`normalize μ_t` puts at `true`. This module reads RePPL's requests about
`normalize μ_t` through that theorem. Each request's satisfaction fixes one
readout's mean, so no fixed-budget builder satisfies:

* a weighted sampler (`weightedSamplerRequest`): `w · 1{y = true}`;
* an invariant population (`populationRequest`): the empirical mass at `true`;
* a density estimate against counting measure (`densityRequest` qualified by
  `unbiasedDensity`): the estimate at `true`;
* a directional derivative (`directionalRequest` qualified by
  `estimatesJet`): the estimator's primal readout, since the request asks for
  the whole jet.

The parameter family is indexed by `Parameter` with every set measurable
(`parameters`). Each request is read one parameter at a time, so the
discrete space loses nothing, and every family over it is a kernel. The
directional request keeps its own parameter space, the valid reals of
`Euclidean.real`, which carry the same points. -/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Derive.Budget

open Probability.Measure Probability.Inference Probability.Inference.Budget
open Probability.Real Probability.Real.Construction.Dedekind
open RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.Weighted.Estimate

/-- The parameters, with every set measurable. -/
abbrev parameters : Space Parameter := Space.discrete Parameter

/-- `normalize μ_t` as a family over the parameters. -/
noncomputable def posteriorFamily : Kernel parameters bools where
  toFun := posterior
  measurable := fun _ _ => True.intro

/-- A builder's output laws over the parameters: its seed and `calls` oracle
draws, mapped through the builder. -/
noncomputable def budgetFamily {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (calls : Nat) {β : Type} {output : Space β} {builder : Ω × Transcript calls → β}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls)) output builder) :
    Kernel parameters output where
  toFun t := (budgetLaw seed t calls).map builder measurable
  measurable := fun _ _ => True.intro

/-- No fixed-budget builder is a weighted sampler of `normalize μ_t` across the
parameters, whatever the delivery interface. -/
@[trust_claim] theorem no_fixed_budget_weightedSampler
    (delivery : Core.Request.Interface (Kernel parameters (Space.product bools nonnegativeBorel)))
    {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace) (calls : Nat)
    {builder : Ω × Transcript calls → Bool × NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls)) drawSpace
      builder) :
    ¬Core.Request.Sat (Weighted.Request.weightedSamplerRequest delivery) posteriorFamily
      (budgetFamily seed calls measurable) :=
  no_fixed_budget_weighted seed calls measurable

/-- No fixed-budget builder delivers populations invariant for `normalize μ_t`
at every parameter. -/
@[trust_claim] theorem no_fixed_budget_populationRequest {ι : Type} (lanes : Lanes ι)
    (interface : Core.Request.Interface (Measure (populationSpace ι bools))) {Ω : Type}
    {seedSpace : Space Ω} (seed : Measure seedSpace) (calls : Nat)
    {builder : Ω × Transcript calls → ι → Bool × NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls))
      (populationSpace ι bools) builder) :
    ¬∀ t : Parameter, Core.Request.Sat (SMC.populationRequest lanes bools interface) (posterior t)
      ((budgetLaw seed t calls).map builder measurable) :=
  no_fixed_budget_population lanes seed calls measurable

/-- An estimator that reads the point it is asked about only through its law
there: at `true`, its law is the builder's. -/
def ReadsAtTrue {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace) (calls : Nat)
    {estimate : Ω × Transcript calls → NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls)) nonnegativeBorel
      estimate)
    (estimator : Kernel (Space.product parameters bools) nonnegativeBorel) : Prop :=
  ∀ t : Parameter, estimator (t, true) = (budgetLaw seed t calls).map estimate measurable

/-- No fixed-budget builder delivers an unbiased estimate of a density of
`normalize μ_t` against counting measure. -/
@[trust_claim] theorem no_fixed_budget_densityEstimate
    (delivery : Core.Request.Interface (Parameter → Bool → ENNReal))
    (interface : Core.Request.Interface (Kernel (Space.product parameters bools) nonnegativeBorel))
    {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace) (calls : Nat)
    {estimate : Ω × Transcript calls → NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls)) nonnegativeBorel
      estimate)
    {estimator : Kernel (Space.product parameters bools) nonnegativeBorel}
    (reads : ReadsAtTrue seed calls measurable estimator) :
    ¬Core.Request.Sat (Core.Guarantee.qualify (Exact.Requests.densityRequest delivery (Kernel.const parameters counting)) interface
      unbiasedDensity) posteriorFamily estimator := by
  intro satisfied
  obtain ⟨density, ⟨_, isDensity⟩, unbiased⟩ := sat_unbiasedDensity.mp satisfied
  exact no_fixed_budget_density seed calls measurable fun t =>
    ⟨density t, isDensity t, by rw [← reads t]; exact unbiased.mean_eq (t, true)⟩

/-- The estimator that ignores the point and runs the builder. -/
noncomputable def pointFree {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace)
    (calls : Nat) {estimate : Ω × Transcript calls → NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls)) nonnegativeBorel
      estimate) : Kernel (Space.product parameters bools) nonnegativeBorel :=
  (budgetFamily seed calls measurable).precomp Prod.fst (Space.first_measurable _ _)

theorem pointFree_reads {Ω : Type} {seedSpace : Space Ω} (seed : Measure seedSpace) (calls : Nat)
    {estimate : Ω × Transcript calls → NNReal}
    (measurable : MeasurableMap (Space.product seedSpace (transcriptSpace calls)) nonnegativeBorel
      estimate) : ReadsAtTrue seed calls measurable (pointFree seed calls measurable) :=
  fun _ => rfl

/-- The valid parameters of a real family: strictly between zero and one. -/
abbrev unitInterval : (ty% ℝ).denote Ch.Carrier.Base.base → Prop :=
  fun θ => lt zero θ.val ∧ lt θ.val one

/-- A valid real read as a parameter of the family. -/
def parameterOf (θ : { θ // unitInterval θ }) : Parameter := ⟨θ.val.val, θ.property⟩

/-- A parameter of the family read as a valid real. -/
def validOf (t : Parameter) : { θ // unitInterval θ } :=
  ⟨Ch.Carrier.Stock.Real.realLift t.val, t.property⟩

/-- No fixed-budget builder's estimators estimate the jet of a real family whose
mean at each parameter is the normalized mass at `true`, such as the indicator
of `true` under `normalize μ_t`. The jet's value is that mean, and it is the
mean of each estimator's primal readout. -/
@[trust_claim] theorem no_fixed_budget_directional
    (delivery : Core.Request.Interface (DirectionalJet unitInterval)) {Ω : Type}
    {seedSpace : Space Ω} (seed : Measure seedSpace) (calls : Nat)
    {estimator : (ty% ℝ).denote Ch.Carrier.Base.base →
      Ω × Transcript calls →
      (ty% ℝ × ℝ).denote Ch.Carrier.Base.base}
    (measurable : ∀ direction,
      MeasurableMap (Space.product seedSpace (transcriptSpace calls)) pair_type.space
        (estimator direction))
    {kernel : Kernel (Euclidean.real.validSpace unitInterval) (Ch.Carrier.Space.realSpace .all)}
    (mean : ∀ t : { θ // unitInterval θ },
      HasRealIntegral (kernel t) (fun sample => sample.val) (normalizedMass (parameterOf t).val)) :
    ¬Core.Request.Sat (Core.Guarantee.qualify (directionalRequest .real unitInterval delivery)
        (churchDirectionalFamily .real unitInterval) estimatesJet) kernel
      (fun t direction =>
        (budgetLaw seed (parameterOf t) calls).map (estimator direction) (measurable direction)) := by
  intro satisfied
  obtain ⟨jet, ⟨expectation, integrals, laws⟩, estimates⟩ := satisfied
  apply no_fixed_budget_estimate seed calls (measurable (Ch.Carrier.Stock.Real.realLift zero))
    (fun pair => pair.1.val) (fun pair => pair.2.val)
  intro t
  have value : jet.value (validOf t) = normalizedMass t.val :=
    (laws (validOf t)).1.trans ((integrals (validOf t)).unique (mean (validOf t)))
  have primal := estimates (validOf t) (Ch.Carrier.Stock.Real.realLift zero)
  rw [value] at primal
  exact ⟨_, primal⟩

theorem normalizedMass_measurable :
    MeasurableMap (Euclidean.real.validSpace unitInterval) Probability.Measure.Real.borel fun t =>
      normalizedMass (parameterOf t).val := by
  have value : MeasurableMap (Euclidean.real.validSpace unitInterval) Probability.Measure.Real.borel
      fun t => t.val.val :=
    MeasurableMap.comp (Ch.Carrier.Scalar.real_inclusion_measurable .all) (Space.comap_map _ _)
  have numerator : MeasurableMap (Euclidean.real.validSpace unitInterval)
      Probability.Measure.Real.borel fun t => mul (selection.ofRat 2) t.val.val :=
    Probability.Measure.Real.measurable_mul (MeasurableMap.constant _ _ _) value
  have denominator : MeasurableMap (Euclidean.real.validSpace unitInterval)
      Probability.Measure.Real.borel fun t => add one t.val.val :=
    Probability.Measure.Real.measurable_add (MeasurableMap.constant _ _ _) value
  exact @Probability.Measure.Real.measurable_div _ _ _ _ numerator denominator

/-- A real family with the normalized mass as its mean: the point mass there. -/
noncomputable def normalizedPoint :
    Kernel (Euclidean.real.validSpace unitInterval) (Ch.Carrier.Space.realSpace .all) :=
  Kernel.deterministic
    (fun t => Ch.Carrier.Stock.Real.realLift (normalizedMass (parameterOf t).val))
    (MeasurableMap.comp Ch.Carrier.Stock.Real.realLift_measurable normalizedMass_measurable)

theorem normalizedPoint_mean (t : { θ // unitInterval θ }) :
    HasRealIntegral (normalizedPoint t) (fun sample => sample.val)
      (normalizedMass (parameterOf t).val) :=
  Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
    (Ch.Carrier.Scalar.real_inclusion_measurable .all)

end RePPL.Inference.Derive.Budget
