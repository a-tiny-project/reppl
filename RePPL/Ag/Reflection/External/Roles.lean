import RePPL.Ag.Reflection.External
import RePPL.Ag.Continuous.Plan
import Problib.Inference.Sequential
import Trust.Claim

set_option autoImplicit false

/-! External contributions by role.

A tactic outside Lean contributes in one of three roles: an exact sub-answer, a
proposal, or a pure search or policy choice. Each role reaches the answer by one
of three routes: a checked artifact, a port proved once, or a named premise.
This file states the named premises, one per request a contribution answers,
and shows each is the contribution contract of its role's spec. So a premise
left open is reported by name, and a checked artifact discharges the same
proposition later without changing its consumer.

- `ExternalIntegralCorrect` is the exact sub-answer contract for an
  expectation. An evidence mass, such as the density-elimination premise
  `z(γ, y) = ∫ b(γ, a, y) A_γ(da)`, is this contract at payoff one: the total
  mass of the scored fragment. A conditional query is the ratio of two such
  counts, and its exhibit is that ratio.
- `ExternalSamplerLaw` is the contract of a sampler: its executable realizes a
  declared probability kernel.
- `ExternalDensityCorrect` is the contract of a density evaluator: it realizes
  a jointly measurable density of the kernel against a reference.

A proposal pairs a sampler with an evaluator of its own density. Their
agreement (`ProposalAgreement`) says nothing about any target. A consumer adds
support, the target vanishing wherever the proposal density does, and then
applies `proposal_importance_sound` for one draw or `proposal_seq_rn` for an
SMC stage. Both weigh by `densityRatio`, which is finite and zero where the
proposal density vanishes.

A pure search or policy adds no premise, since the theorems consuming its
choice quantify over every choice. -/

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference

variable {α β : Type} {source : Space α} {result : Space β}

/-! ### Named premises -/

/-- An exact expectation from outside: the exhibit realizes the integral of
`integrand` under `target` at every input. -/
def ExternalIntegralCorrect (target : Kernel source result)
    (delivery : Interface (α → ENNReal)) (integrand : β → ENNReal)
    (exhibit : delivery.Exhibit) : Prop :=
  ∃ value, (∀ input, lintegral (target input) integrand = value input) ∧
    delivery.realizes exhibit value

/-- A sampler from outside: the executable realizes the declared kernel, and
every fiber of that kernel is a probability. -/
def ExternalSamplerLaw (target : Kernel source result)
    (delivery : Interface (Kernel source result)) (executable : delivery.Exhibit) :
    Prop :=
  (∀ input, Measure.IsProbability (target input)) ∧ delivery.realizes executable target

/-- A density from outside: the evaluator realizes a jointly measurable density
of `target` against `reference` at every input. -/
def ExternalDensityCorrect (target reference : Kernel source result)
    (delivery : Interface (α → β → ENNReal)) (evaluator : delivery.Exhibit) : Prop :=
  ∃ density,
    ENNRealMeasurable (Space.product source result) (fun pair => density pair.1 pair.2) ∧
      (∀ input, Measure.IsDensity (target input) (reference input) (density input)) ∧
      delivery.realizes evaluator density

/-! ### Role specs -/

/-- An exact expectation contribution. The artifact is read into an exhibit,
and `check_sound` proves the named contract for every accepted artifact. -/
def integralSpec (target : Kernel source result) (delivery : Interface (α → ENNReal))
    (integrand : β → ENNReal) (Artifact : Type) (read : Artifact → delivery.Exhibit)
    (check : Artifact → Bool)
    (check_sound : ∀ artifact, check artifact = true →
      ExternalIntegralCorrect target delivery integrand (read artifact)) :
    ContributionSpec (Kernel source result) where
  request := integralRequest delivery integrand
  target := target
  Artifact := Artifact
  read := read
  check := check
  check_sound := check_sound

/-- A sampler contribution for `target`. -/
def samplerSpec (target : Kernel source result)
    (delivery : Interface (Kernel source result)) (Artifact : Type)
    (read : Artifact → delivery.Exhibit) (check : Artifact → Bool)
    (check_sound : ∀ artifact, check artifact = true →
      ExternalSamplerLaw target delivery (read artifact)) :
    ContributionSpec (Kernel source result) where
  request := sampleRequest delivery
  target := target
  Artifact := Artifact
  read := read
  check := check
  check_sound := fun artifact accepted =>
    ⟨target, ⟨rfl, (check_sound artifact accepted).1⟩, (check_sound artifact accepted).2⟩

/-- A density contribution for `target` against `reference`. -/
def densitySpec (target reference : Kernel source result)
    (delivery : Interface (α → β → ENNReal)) (Artifact : Type)
    (read : Artifact → delivery.Exhibit) (check : Artifact → Bool)
    (check_sound : ∀ artifact, check artifact = true →
      ExternalDensityCorrect target reference delivery (read artifact)) :
    ContributionSpec (Kernel source result) where
  request := densityRequest delivery reference
  target := target
  Artifact := Artifact
  read := read
  check := check
  check_sound := fun artifact accepted => by
    obtain ⟨density, measurable, fibers, realizes⟩ := check_sound artifact accepted
    exact ⟨density, ⟨measurable, fibers⟩, realizes⟩

/-! ### Each named premise is its role's contract -/

@[trust_claim] theorem external_integral_iff {target : Kernel source result}
    {delivery : Interface (α → ENNReal)} {integrand : β → ENNReal} {Artifact : Type}
    {read : Artifact → delivery.Exhibit} {check : Artifact → Bool}
    {check_sound : ∀ artifact, check artifact = true →
      ExternalIntegralCorrect target delivery integrand (read artifact)}
    {artifact : Artifact} :
    ExternalIntegralCorrect target delivery integrand (read artifact) ↔
      ContributionSound
        (integralSpec target delivery integrand Artifact read check check_sound) artifact :=
  Iff.rfl

@[trust_claim] theorem external_sampler_iff {target : Kernel source result}
    {delivery : Interface (Kernel source result)} {Artifact : Type}
    {read : Artifact → delivery.Exhibit} {check : Artifact → Bool}
    {check_sound : ∀ artifact, check artifact = true →
      ExternalSamplerLaw target delivery (read artifact)}
    {artifact : Artifact} :
    ExternalSamplerLaw target delivery (read artifact) ↔
      ContributionSound (samplerSpec target delivery Artifact read check check_sound) artifact := by
  constructor
  · intro law
    exact ⟨target, ⟨rfl, law.1⟩, law.2⟩
  · rintro ⟨witness, ⟨same, probability⟩, realizes⟩
    cases same
    exact ⟨probability, realizes⟩

@[trust_claim] theorem external_density_iff {target reference : Kernel source result}
    {delivery : Interface (α → β → ENNReal)} {Artifact : Type}
    {read : Artifact → delivery.Exhibit} {check : Artifact → Bool}
    {check_sound : ∀ artifact, check artifact = true →
      ExternalDensityCorrect target reference delivery (read artifact)}
    {artifact : Artifact} :
    ExternalDensityCorrect target reference delivery (read artifact) ↔
      ContributionSound
        (densitySpec target reference delivery Artifact read check check_sound) artifact := by
  constructor
  · rintro ⟨density, measurable, fibers, realizes⟩
    exact ⟨density, ⟨measurable, fibers⟩, realizes⟩
  · rintro ⟨density, ⟨measurable, fibers⟩, realizes⟩
    exact ⟨density, measurable, fibers, realizes⟩

/-! ### Role plans

Each plan's residual premise is its named contract, and each records that
contract in the answer's ledger. A checked artifact enters instead through
`externalPlan` at the role's spec, which adds no ledger entry. -/

/-- An expectation answer whose only premise is `ExternalIntegralCorrect`. -/
def externalIntegralPlan (target : Kernel source result)
    (delivery : Interface (α → ENNReal)) (integrand : β → ENNReal)
    (exhibit : delivery.Exhibit) (ledger : Ledger := .nil) :
    Refinement (CoreAnswer (integralRequest delivery integrand) target) :=
  Refinement.dependent (ExternalIntegralCorrect target delivery integrand exhibit)
    fun correct => Refinement.solved
      { exhibit := exhibit
        ledger := .cons .prf .externalIntegral ledger
        holds := correct }

/-- A sampling answer whose only premise is `ExternalSamplerLaw`. -/
def externalSamplerPlan (target : Kernel source result)
    (delivery : Interface (Kernel source result)) (executable : delivery.Exhibit)
    (ledger : Ledger := .nil) :
    Refinement (CoreAnswer (sampleRequest delivery) target) :=
  Refinement.dependent (ExternalSamplerLaw target delivery executable)
    fun law => Refinement.solved
      { exhibit := executable
        ledger := .cons .prf .externalSampler ledger
        holds := ⟨target, ⟨rfl, law.1⟩, law.2⟩ }

/-- A density answer whose only premise is `ExternalDensityCorrect`. -/
def externalDensityPlan (target reference : Kernel source result)
    (delivery : Interface (α → β → ENNReal)) (evaluator : delivery.Exhibit)
    (ledger : Ledger := .nil) :
    Refinement (CoreAnswer (densityRequest delivery reference) target) :=
  Refinement.dependent (ExternalDensityCorrect target reference delivery evaluator)
    fun correct => Refinement.solved
      { exhibit := evaluator
        ledger := .cons .prf .externalDensity ledger
        holds := by
          obtain ⟨density, measurable, fibers, realizes⟩ := correct
          exact ⟨density, ⟨measurable, fibers⟩, realizes⟩ }

/-! ### Proposals -/

/-- A proposal from outside: a sampler for `proposal`, and an evaluator that
realizes `q`, a jointly measurable density of `proposal` against `reference`.
Both artifacts concern the same kernel. Nothing here asks the proposal to be
close to any target. -/
structure ProposalAgreement (proposal reference : Kernel source result)
    (samplerDelivery : Interface (Kernel source result))
    (densityDelivery : Interface (α → β → ENNReal))
    (executable : samplerDelivery.Exhibit) (evaluator : densityDelivery.Exhibit)
    (q : α → β → ENNReal) : Prop where
  sampler : ExternalSamplerLaw proposal samplerDelivery executable
  measurable : ENNRealMeasurable (Space.product source result) (fun pair => q pair.1 pair.2)
  density : ∀ input, Measure.IsDensity (proposal input) (reference input) (q input)
  evaluates : densityDelivery.realizes evaluator q

namespace ProposalAgreement

variable {proposal reference : Kernel source result}
  {samplerDelivery : Interface (Kernel source result)}
  {densityDelivery : Interface (α → β → ENNReal)}
  {executable : samplerDelivery.Exhibit} {evaluator : densityDelivery.Exhibit}
  {q : α → β → ENNReal}

/-- The evaluator's half of an agreement is its density contract. -/
@[trust_claim] theorem density_correct
    (agreement : ProposalAgreement proposal reference samplerDelivery densityDelivery
      executable evaluator q) :
    ExternalDensityCorrect proposal reference densityDelivery evaluator :=
  ⟨q, agreement.measurable, agreement.density, agreement.evaluates⟩

/-- Each fiber of the proposal density is measurable. -/
@[trust_claim] theorem density_measurable
    (agreement : ProposalAgreement proposal reference samplerDelivery densityDelivery
      executable evaluator q) (input : α) :
    ENNRealMeasurable result (q input) :=
  ENNRealMeasurable.of_measurableMap
    (MeasurableMap.comp agreement.measurable.measurableMap
      (Kernel.pair_left_measurable (source := source) (target := result) input))

/-- Each fiber of the proposal has finite mass, since it is a probability. -/
@[trust_claim] theorem proposal_finite
    (agreement : ProposalAgreement proposal reference samplerDelivery densityDelivery
      executable evaluator q) (input : α) :
    proposal input Set.univ ≠ ENNReal.top := by
  rw [(agreement.sampler.1 input).univ_eq_one]
  intro equal
  cases equal

/-- The weight `p/q` at one input is a measurable finite weight. -/
@[trust_claim] theorem densityRatio_measurable
    (agreement : ProposalAgreement proposal reference samplerDelivery densityDelivery
      executable evaluator q) {p : α → β → ENNReal}
    (targetMeasurable : ∀ input, ENNRealMeasurable result (p input)) (input : α) :
    MeasurableMap result weightSpace (densityRatio (p input) (q input)) :=
  weight_measurable_of_finite
    (Problib.Measure.densityRatio_measurable (targetMeasurable input)
      (agreement.density_measurable input))

end ProposalAgreement

/-- One importance draw from an external proposal. The proposal's sampler and
density come from its agreement. Support is the consumer's own obligation: the
target density `p` vanishes wherever the proposal density `q` does. Each draw
weighed by `p/q` is then properly weighted for the target. -/
@[trust_claim] theorem proposal_importance_sound {target proposal reference : Kernel source result}
    {samplerDelivery : Interface (Kernel source result)}
    {densityDelivery : Interface (α → β → ENNReal)}
    {executable : samplerDelivery.Exhibit} {evaluator : densityDelivery.Exhibit}
    {p q : α → β → ENNReal}
    (agreement : ProposalAgreement proposal reference samplerDelivery densityDelivery
      executable evaluator q)
    (targetMeasurable : ∀ input, ENNRealMeasurable result (p input))
    (targetDensity : ∀ input, Measure.IsDensity (target input) (reference input) (p input))
    (finite : ∀ input value, p input value ≠ ENNReal.top)
    (support : ∀ input, (reference input)
      (fun value => q input value = ENNReal.zero ∧ p input value ≠ ENNReal.zero) = ENNReal.zero)
    (input : α) :
    ProperlyWeighted (target input)
      ((proposal input).map (fun value => (value, densityRatio (p input) (q input) value))
        (Space.pair_measurable (MeasurableMap.identity result)
          (agreement.densityRatio_measurable targetMeasurable input))) :=
  importance_weighted (agreement.sampler.1 input)
    (agreement.densityRatio_measurable targetMeasurable input)
    (isDensity_densityRatio (targetMeasurable input) (agreement.density_measurable input)
      (targetDensity input) (agreement.density input) (agreement.proposal_finite input)
      (finite input) (support input))

/-- An SMC stage driven by an external proposal, object-wise or grammar-wise.
The stage target is the incoming measure `initial` composed with densities `p`
against `reference`. The increment is `p/q`, zero where `q` vanishes, and the
stage satisfies the sequential equation `SeqRN`. -/
@[trust_claim] theorem proposal_seq_rn {initial : Measure source} {target : Measure result}
    {proposal reference : Kernel source result}
    {samplerDelivery : Interface (Kernel source result)}
    {densityDelivery : Interface (α → β → ENNReal)}
    {executable : samplerDelivery.Exhibit} {evaluator : densityDelivery.Exhibit}
    {p q : α → β → ENNReal}
    (agreement : ProposalAgreement proposal reference samplerDelivery densityDelivery
      executable evaluator q)
    (targetMeasurable : ∀ input, ENNRealMeasurable result (p input))
    (finite : ∀ input value, p input value ≠ ENNReal.top)
    (support : ∀ input, (reference input)
      (fun value => q input value = ENNReal.zero ∧ p input value ≠ ENNReal.zero) = ENNReal.zero)
    (target_eq : ∀ function : β → ENNReal, ENNRealMeasurable result function →
      lintegral target function = lintegral initial (fun input =>
        lintegral (reference input) (fun value => ENNReal.mul (p input value) (function value)))) :
    SeqRN initial target proposal (fun pair => densityRatio (p pair.1) (q pair.1) pair.2) :=
  seq_rn_of_densityRatio targetMeasurable agreement.density_measurable agreement.density
    agreement.proposal_finite finite support target_eq

end RePPL.Ag.Continuous
