import RePPL.Ag.Continuous.Support
import RePPL.Ag.Templates.Importance
import RePPL.Ag.Templates.Reciprocal
import Trust.Claim

/-! Support obligations of importance and RAVI, closed by coverage.

Importance sampling's support obligation asks the model to be absolutely
continuous with respect to the proposal. `Continuous.Support` proves that from
three facts: a support cover of the model, read off its syntax by `supportOf`;
the model's domination by a reference; and the proposal's positivity on the
cover against that reference, read off a density value by `positiveOn`. This
module states those facts at the answers the templates consume:

* `coverage_support` closes the obligation `reciprocalImportance` asks, for
  every pair of interpretations;
* `estimate_dominated` and `densityValue_dominated` read the model's
  domination off a density answer against the reference;
* `densityValue_positiveOn` reads the proposal's positivity off a density
  value `positiveOn` accepts;
* `answerSupport` restates the obligation at two answers' targets, the form
  `ratioDensity` asks;
* `coveredImportance` is `reciprocalImportance` with its obligation closed;
* `coverage_covers` gives `derivativeSupportedQuotient` its premise, that the
  model's law puts no mass where the proposal's density vanishes, and
  `coveredQuotient` divides two density answers with it.

RAVI's support conditions compare two joint measures over a value and a
latent: the mixture's joint `J`, and the mixture `Q` followed by the meta
kernel `R`. Given densities of `Q`, `R` and `J` against one product reference,
`raviForwardSupport_of_densities` proves `Q ⋉ R ≪ J` when `q r ≠ 0` implies
`j ≠ 0`, and `raviReverseSupport_of_densities` proves `J ≪ Q ⋉ R` when
`j ≠ 0` implies `r ≠ 0`. The reverse direction also needs `q ≠ 0`
`J`-almost everywhere; `mixture_joint_ae_density_ne_zero` proves it, because
`J`'s value marginal is the mixture itself. A shared output marginal alone
gives neither direction. The `_pointwise` forms take the implications at every
pair, as a finite check of the strata gives them.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Ch Ch.Semantics
open RePPL.Ag.Continuous

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-! ### Importance -/

/-- A cover of the model, its domination by a reference, and the proposal's
positivity on the cover against that reference give the support obligation at
every pair of interpretations and every parameter whose encoding the regions
describe. -/
@[trust_claim] theorem coverage_support {environment : FirstOrderContext context}
    {result : FirstOrder ty} {grade : Grade} {model : Code context grade ty}
    {proposal : context ⊢ Prob ty} {reference : Kernel source result.space}
    {encode : α → Env base context} {budget : Nat} {regions : Regions context}
    {region : Region ty} (found : supportOf budget model regions = some region)
    (holds : ∀ parameter, regions.Holds (encode parameter))
    (dominated : ∀ (modelMeaning : Interpretation environment result model) parameter,
      Measure.AbsolutelyContinuous (⟦modelMeaning⟧ (encode parameter)) (reference parameter))
    (positive : ∀ (proposalMeaning : Interpretation environment result proposal) parameter,
      PositiveOn (⟦proposalMeaning⟧ (encode parameter)) (reference parameter) region.denote) :
    ∀ (modelMeaning : Interpretation environment result model)
      (proposalMeaning : Interpretation environment result proposal) parameter,
      Measure.AbsolutelyContinuous (⟦modelMeaning⟧ (encode parameter))
        (⟦proposalMeaning⟧ (encode parameter)) :=
  fun modelMeaning proposalMeaning parameter =>
    PositiveOn.absolutelyContinuous (dominated modelMeaning parameter)
      (supportOf_sound budget model regions region found environment result modelMeaning
        (encode parameter) (holds parameter))
      (positive proposalMeaning parameter)

/-- A model with a density estimate against a reference is dominated by the
reference, under every interpretation. -/
@[trust_claim] theorem estimate_dominated {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {model : Code context grade ty} {reference : Kernel source result.space}
    (estimate : ChurchDensityEstimateAnswer source environment result grade model reference
      encoding)
    (modelMeaning : Interpretation environment result model) (parameter : α) :
    Measure.AbsolutelyContinuous (⟦modelMeaning⟧ (encoding.encode parameter))
      (reference parameter) := by
  obtain ⟨_, ⟨_, isDensity⟩, _⟩ :=
    sat_unbiasedDensity.mp ((Request.pullback_sat _ _ _ _).mp estimate.satisfaction)
  have modelAt : ⟦modelMeaning⟧ (encoding.encode parameter) =
      familyView source environment result encoding.encode encoding.measurable estimate.target parameter :=
    (law_target_apply estimate modelMeaning parameter).symm
  rw [modelAt, isDensity parameter]
  apply Measure.absolutelyContinuous_withDensity

/-- A model with a density against a reference, delivered as a value, is
dominated by the reference, under every interpretation. -/
@[trust_claim] theorem densityValue_dominated {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {model : Code context grade ty} {reference : Kernel source result.space}
    (density : ChurchDensityAnswer source environment result encode measurable grade model
      reference)
    (modelMeaning : Interpretation environment result model) (parameter : α) :
    Measure.AbsolutelyContinuous (⟦modelMeaning⟧ (encode parameter)) (reference parameter) := by
  obtain ⟨_, isDensity⟩ := density.satisfaction
  rw [← law_target_apply density modelMeaning parameter, isDensity parameter]
  apply Measure.absolutelyContinuous_withDensity

/-- A program whose density value `positiveOn` accepts over a region is
positive there against the density's reference, under every interpretation,
at every parameter whose encoding the regions describe. -/
@[trust_claim] theorem densityValue_positiveOn {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (density : ChurchDensityAnswer source environment result encode measurable grade program
      reference)
    {region : Region ty} {regions : Regions context}
    (accepted : positiveOn density.exhibit.value region regions = true)
    (meaning : Interpretation environment result program) (parameter : α)
    (holds : regions.Holds (encode parameter)) :
    PositiveOn (⟦meaning⟧ (encode parameter)) (reference parameter) region.denote := by
  obtain ⟨jointMeasurable, isDensity⟩ := density.satisfaction
  rw [← law_target_apply density meaning parameter]
  apply PositiveOn.ofDensity (Kernel.jointly_measurable_slice jointMeasurable parameter)
    (isDensity parameter)
  intro point member
  have reads : ENNReal.finite (density.exhibit.eval (point, encode parameter)) =
      density.witness parameter point :=
    density.realization parameter point
  rw [← reads]
  intro zero
  exact positiveOn_sound density.exhibit.value density.exhibit.evidence.pure region regions
    accepted (encode parameter) holds point member (ENNReal.finite.inj zero)

/-- The support obligation at every pair of interpretations, restated at the
targets of two answers: the form `ratioDensity` asks. -/
@[trust_claim] theorem answerSupport {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {modelRequest proposalRequest : Request (Kernel source result.space)}
    (modelAnswer : Answer (churchLawSubject context grade ty)
      (modelRequest.pullback (familyView source environment result encode measurable)) model)
    (proposalAnswer : Answer (churchLawSubject context .prob ty)
      (proposalRequest.pullback (familyView source environment result encode measurable)) proposal)
    (modelInterpretation : Nonempty (Interpretation environment result model))
    (proposalInterpretation : Nonempty (Interpretation environment result proposal))
    (support : ∀ (modelMeaning : Interpretation environment result model)
      (proposalMeaning : Interpretation environment result proposal) parameter,
      Measure.AbsolutelyContinuous (⟦modelMeaning⟧ (encode parameter))
        (⟦proposalMeaning⟧ (encode parameter)))
    (parameter : α) :
    Measure.AbsolutelyContinuous
      (familyView source environment result encode measurable modelAnswer.target parameter)
      (familyView source environment result encode measurable proposalAnswer.target parameter) := by
  obtain ⟨modelMeaning⟩ := modelInterpretation
  obtain ⟨proposalMeaning⟩ := proposalInterpretation
  rw [law_target_apply modelAnswer modelMeaning, law_target_apply proposalAnswer proposalMeaning]
  exact support modelMeaning proposalMeaning parameter

/-- `reciprocalImportance` with its support obligation closed by coverage: a
cover of the model, the model's density estimate against the reference, and a
density value of the proposal against the same reference that `positiveOn`
accepts over the cover. -/
@[macro_inline, trust_claim] def coveredImportance {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Encoding source environment} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (modelInterpreted : Nonempty (Interpretation environment result model))
    (proposalInterpreted : Nonempty (Interpretation environment result proposal))
    (reciprocal : ChurchReciprocalAnswer source environment result .prob proposal reference
      encoding)
    (estimate : ChurchDensityEstimateAnswer source environment result grade model reference
      encoding)
    (proposalDensity : ChurchDensityAnswer source environment result encoding.encode
      encoding.measurable .prob proposal reference)
    {budget : Nat} {regions : Regions context} {region : Region ty}
    (found : supportOf budget model regions = some region)
    (holds : ∀ parameter, regions.Holds (encoding.encode parameter))
    (accepted : positiveOn proposalDensity.exhibit.value region regions = true) :
    Encoded.ChurchWeightedSamplerAnswer source environment result model encoding :=
  reciprocalImportance modelInterpreted proposalInterpreted reciprocal estimate
    (coverage_support found holds (estimate_dominated estimate) fun meaning parameter =>
      densityValue_positiveOn proposalDensity accepted meaning parameter (holds parameter))

/-! ### Quotients -/

/-- A density answer's witness, as a derivative of its target against the
reference. -/
@[trust_claim] noncomputable def densityDerivative {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (density : ChurchDensityAnswer source environment result encode measurable grade program
      reference) :
    Kernel.RadonNikodymDerivative
      (familyView source environment result encode measurable density.target) reference where
  density := density.witness
  density_measurable := ((Request.pullback_sat _ _ _ _).mp density.satisfaction).1
  reconstruct := ((Request.pullback_sat _ _ _ _).mp density.satisfaction).2

/-- A delivered density is finite: it is read from a nonnegative real. -/
@[trust_claim] theorem densityDerivative_finite {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (density : ChurchDensityAnswer source environment result encode measurable grade program
      reference) (parameter : α) (point : ty.denote base) :
    ENNReal.Finite ((densityDerivative density).density parameter point) := by
  change ENNReal.Finite (density.witness parameter point)
  rw [← density.realization parameter point]
  exact True.intro

/-- Coverage gives the premise `derivativeSupportedQuotient` asks of its
denominator: the model's law puts no mass where the proposal's delivered
density vanishes, because a cover holds the model and `positiveOn` accepts the
density over it. -/
@[trust_claim] theorem coverage_covers {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space} {modelRequest : Request (Kernel source result.space)}
    (modelAnswer : Answer (churchLawSubject context grade ty)
      (modelRequest.pullback (familyView source environment result encode measurable)) model)
    (modelInterpretation : Nonempty (Interpretation environment result model))
    (proposalDensity : ChurchDensityAnswer source environment result encode measurable .prob
      proposal reference)
    {budget : Nat} {regions : Regions context} {region : Region ty}
    (found : supportOf budget model regions = some region)
    (holds : ∀ parameter, regions.Holds (encode parameter))
    (accepted : positiveOn proposalDensity.exhibit.value region regions = true) (parameter : α) :
    (familyView source environment result encode measurable modelAnswer.target parameter).AE
      fun point => (densityDerivative proposalDensity).density parameter point ≠ ENNReal.zero := by
  obtain ⟨modelMeaning⟩ := modelInterpretation
  rw [law_target_apply modelAnswer modelMeaning]
  apply Measure.AE.mono (supportOf_sound budget model regions region found environment result
    modelMeaning (encode parameter) (holds parameter))
  intro point member zero
  apply positiveOn_sound proposalDensity.exhibit.value proposalDensity.exhibit.evidence.pure
    region regions accepted (encode parameter) (holds parameter) point member
  exact ENNReal.finite.inj ((proposalDensity.realization parameter point).trans zero)

/-- The model's derivative against the proposal's law, from the two density
answers against one reference, with the denominator's premise closed by
coverage. The proposal's density may vanish off the cover, where
`derivativeQuotient` would refuse it. -/
@[trust_claim] noncomputable def coveredQuotient {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (modelDensity : ChurchDensityAnswer source environment result encode measurable grade model
      reference)
    (modelInterpretation : Nonempty (Interpretation environment result model))
    (proposalDensity : ChurchDensityAnswer source environment result encode measurable .prob
      proposal reference)
    {budget : Nat} {regions : Regions context} {region : Region ty}
    (found : supportOf budget model regions = some region)
    (holds : ∀ parameter, regions.Holds (encode parameter))
    (accepted : positiveOn proposalDensity.exhibit.value region regions = true) :
    Kernel.RadonNikodymDerivative
      (familyView source environment result encode measurable modelDensity.target)
      (familyView source environment result encode measurable proposalDensity.target) :=
  derivativeSupportedQuotient (densityDerivative modelDensity) (densityDerivative proposalDensity)
    (densityDerivative_finite modelDensity) (densityDerivative_finite proposalDensity)
    (coverage_covers modelDensity modelInterpretation proposalDensity found holds accepted)

/-! ### RAVI -/

section Ravi

variable {β γ : Type} {latentSpace : Space β} {valueSpace : Space γ}

/-- A mixture's joint puts no mass where a density of the mixture vanishes,
because its value marginal is the mixture. This is the fact that makes `q ≠ 0`
hold almost everywhere under the joint in RAVI's reverse direction. -/
@[trust_claim] theorem mixture_joint_ae_density_ne_zero (mixing : Measure latentSpace)
    (component : Kernel latentSpace valueSpace) (componentFinite : Kernel.IsSFinite component)
    {reference : Measure valueSpace} {density : γ → ENNReal}
    (measurable : ENNRealMeasurable valueSpace density)
    (mixture : mixing.bind component = reference.withDensity density) :
    ((mixing.semiproduct component componentFinite).map (fun pair => (pair.2, pair.1))
        (Space.swap_measurable latentSpace valueSpace)).AE
      (fun pair => density pair.1 ≠ ENNReal.zero) :=
  Measure.ae_marginal_density_ne_zero measurable
    ((semiproduct_swap_marginal mixing component componentFinite).trans mixture)

/-- A measure puts no mass where its density vanishes. -/
private theorem withDensity_ae_ne_zero {space : Space γ} {reference : Measure space}
    {density : γ → ENNReal} (measurable : ENNRealMeasurable space density) :
    (reference.withDensity density).AE (fun value => density value ≠ ENNReal.zero) := by
  have vanishing : space.Measurable (fun value => density value = ENNReal.zero) :=
    measurable.eq_set (ENNRealMeasurable.constant space ENNReal.zero)
  have null : (reference.withDensity density) (fun value => density value = ENNReal.zero) =
      ENNReal.zero := by
    apply (Measure.withDensity_apply_eq_zero_iff measurable vanishing).mpr
    apply reference.null_empty.mono
    intro value member
    exact member.2 member.1
  apply Measure.NullSet.mono null
  intro value failure
  exact Classical.byContradiction fun nonzero => failure nonzero

/-- RAVI's forward direction at one parameter, from densities against one
product reference: `Q ⋉ R ≪ J` when, almost everywhere, `q(x) ≠ 0` and
`r(x, u) ≠ 0` give `j(x, u) ≠ 0`. -/
@[trust_claim] theorem ravi_forward_of_densities {reference : Measure valueSpace}
    {auxiliary : Measure latentSpace} (auxiliaryFinite : Measure.SFinite auxiliary)
    {proposal : Measure valueSpace} {metaKernel : Kernel valueSpace latentSpace}
    (metaFinite : Kernel.IsSFinite metaKernel)
    {joint : Measure (Space.product valueSpace latentSpace)}
    {proposalDensity : γ → ENNReal} {metaDensity jointDensity : γ × β → ENNReal}
    (proposalMeasurable : ENNRealMeasurable valueSpace proposalDensity)
    (metaMeasurable : ENNRealMeasurable (Space.product valueSpace latentSpace) metaDensity)
    (jointMeasurable : ENNRealMeasurable (Space.product valueSpace latentSpace) jointDensity)
    (proposalEq : proposal = reference.withDensity proposalDensity)
    (metaEq : ∀ value, metaKernel value =
      auxiliary.withDensity fun latent => metaDensity (value, latent))
    (jointEq : joint = (Measure.prod reference auxiliary auxiliaryFinite).withDensity jointDensity)
    (covers : (Measure.prod reference auxiliary auxiliaryFinite).AE fun pair =>
      proposalDensity pair.1 ≠ ENNReal.zero → metaDensity pair ≠ ENNReal.zero →
        jointDensity pair ≠ ENNReal.zero) :
    Measure.AbsolutelyContinuous (proposal.semiproduct metaKernel metaFinite) joint := by
  rw [proposalEq, Measure.semiproduct_withDensity_prod reference proposalMeasurable auxiliary
    auxiliaryFinite metaKernel metaFinite metaMeasurable metaEq]
  apply Measure.absolutelyContinuous_of_density_support
    (ENNRealMeasurable.mul metaMeasurable
      (proposalMeasurable.comp (Space.first_measurable valueSpace latentSpace)))
    jointMeasurable rfl jointEq
  apply Measure.AE.mono covers
  intro pair implied product
  exact implied (fun zero => product (ENNReal.mul_eq_zero_iff.mpr (Or.inr zero)))
    (fun zero => product (ENNReal.mul_eq_zero_iff.mpr (Or.inl zero)))

/-- RAVI's reverse direction at one parameter, from densities against one
product reference: `J ≪ Q ⋉ R` when, almost everywhere, `j(x, u) ≠ 0` gives
`r(x, u) ≠ 0`, and `q ≠ 0` almost everywhere under `J`. -/
@[trust_claim] theorem ravi_reverse_of_densities {reference : Measure valueSpace}
    {auxiliary : Measure latentSpace} (auxiliaryFinite : Measure.SFinite auxiliary)
    {proposal : Measure valueSpace} {metaKernel : Kernel valueSpace latentSpace}
    (metaFinite : Kernel.IsSFinite metaKernel)
    {joint : Measure (Space.product valueSpace latentSpace)}
    {proposalDensity : γ → ENNReal} {metaDensity jointDensity : γ × β → ENNReal}
    (proposalMeasurable : ENNRealMeasurable valueSpace proposalDensity)
    (metaMeasurable : ENNRealMeasurable (Space.product valueSpace latentSpace) metaDensity)
    (jointMeasurable : ENNRealMeasurable (Space.product valueSpace latentSpace) jointDensity)
    (proposalPositive : joint.AE fun pair => proposalDensity pair.1 ≠ ENNReal.zero)
    (proposalEq : proposal = reference.withDensity proposalDensity)
    (metaEq : ∀ value, metaKernel value =
      auxiliary.withDensity fun latent => metaDensity (value, latent))
    (jointEq : joint = (Measure.prod reference auxiliary auxiliaryFinite).withDensity jointDensity)
    (covers : (Measure.prod reference auxiliary auxiliaryFinite).AE fun pair =>
      jointDensity pair ≠ ENNReal.zero → metaDensity pair ≠ ENNReal.zero) :
    Measure.AbsolutelyContinuous joint (proposal.semiproduct metaKernel metaFinite) := by
  have dominated : Measure.AbsolutelyContinuous joint
      (Measure.prod reference auxiliary auxiliaryFinite) := by
    rw [jointEq]
    apply Measure.absolutelyContinuous_withDensity
  have jointPositive : joint.AE fun pair => jointDensity pair ≠ ENNReal.zero := by
    rw [jointEq]
    exact withDensity_ae_ne_zero jointMeasurable
  rw [proposalEq, Measure.semiproduct_withDensity_prod reference proposalMeasurable auxiliary
    auxiliaryFinite metaKernel metaFinite metaMeasurable metaEq]
  apply Measure.absolutelyContinuous_of_density_positive_ae dominated
    (ENNRealMeasurable.mul metaMeasurable
      (proposalMeasurable.comp (Space.first_measurable valueSpace latentSpace))) rfl
  apply Measure.AE.mono (jointPositive.and ((dominated.ae covers).and proposalPositive))
  intro pair holds product
  exact (ENNReal.mul_eq_zero_iff.mp product).elim (holds.2.1 holds.1) holds.2.2

variable (mixing : Kernel source latentSpace)
  (component : Kernel (Space.product source latentSpace) valueSpace)
  (metaKernel : Kernel (Space.product source valueSpace) latentSpace)

/-- RAVI's forward support condition from densities of the mixture, the meta
kernel and the mixture's joint against one product reference at each
parameter: `Q ⋉ R ≪ J` when `q r ≠ 0` gives `j ≠ 0` almost everywhere. -/
@[trust_claim] theorem raviForwardSupport_of_densities
    (reference : α → Measure valueSpace) (auxiliary : α → Measure latentSpace)
    (auxiliaryFinite : ∀ parameter, Measure.SFinite (auxiliary parameter))
    {proposalDensity : α → γ → ENNReal} {metaDensity jointDensity : α → γ × β → ENNReal}
    (proposalMeasurable : ∀ parameter, ENNRealMeasurable valueSpace (proposalDensity parameter))
    (metaMeasurable : ∀ parameter,
      ENNRealMeasurable (Space.product valueSpace latentSpace) (metaDensity parameter))
    (jointMeasurable : ∀ parameter,
      ENNRealMeasurable (Space.product valueSpace latentSpace) (jointDensity parameter))
    (proposalEq : ∀ parameter, (mixing parameter).bind (component.precomp
        (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter)) =
      (reference parameter).withDensity (proposalDensity parameter))
    (metaEq : ∀ parameter value, metaKernel (parameter, value) =
      (auxiliary parameter).withDensity fun latent => metaDensity parameter (value, latent))
    (jointEq : ∀ parameter componentFinite,
      ((mixing parameter).semiproduct (component.precomp (fun other => (parameter, other))
        (Kernel.pair_left_measurable parameter)) componentFinite).map
          (fun pair => (pair.2, pair.1)) (Space.swap_measurable latentSpace valueSpace) =
        (Measure.prod (reference parameter) (auxiliary parameter)
          (auxiliaryFinite parameter)).withDensity (jointDensity parameter))
    (covers : ∀ parameter, (Measure.prod (reference parameter) (auxiliary parameter)
        (auxiliaryFinite parameter)).AE fun pair =>
      proposalDensity parameter pair.1 ≠ ENNReal.zero →
        metaDensity parameter pair ≠ ENNReal.zero → jointDensity parameter pair ≠ ENNReal.zero) :
    RaviForwardSupport mixing component metaKernel := by
  intro parameter componentFinite metaFinite
  exact ravi_forward_of_densities (auxiliaryFinite parameter) metaFinite
    (proposalMeasurable parameter) (metaMeasurable parameter) (jointMeasurable parameter)
    (proposalEq parameter) (fun value => metaEq parameter value)
    (jointEq parameter componentFinite) (covers parameter)

/-- RAVI's reverse support condition from densities of the mixture, the meta
kernel and the mixture's joint against one product reference at each
parameter: `J ≪ Q ⋉ R` when `j ≠ 0` gives `r ≠ 0` almost everywhere. The
mixture's density is nonzero under the joint by
`mixture_joint_ae_density_ne_zero`, so it asks nothing of `q`. -/
@[trust_claim] theorem raviReverseSupport_of_densities
    (reference : α → Measure valueSpace) (auxiliary : α → Measure latentSpace)
    (auxiliaryFinite : ∀ parameter, Measure.SFinite (auxiliary parameter))
    {proposalDensity : α → γ → ENNReal} {metaDensity jointDensity : α → γ × β → ENNReal}
    (proposalMeasurable : ∀ parameter, ENNRealMeasurable valueSpace (proposalDensity parameter))
    (metaMeasurable : ∀ parameter,
      ENNRealMeasurable (Space.product valueSpace latentSpace) (metaDensity parameter))
    (jointMeasurable : ∀ parameter,
      ENNRealMeasurable (Space.product valueSpace latentSpace) (jointDensity parameter))
    (proposalEq : ∀ parameter, (mixing parameter).bind (component.precomp
        (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter)) =
      (reference parameter).withDensity (proposalDensity parameter))
    (metaEq : ∀ parameter value, metaKernel (parameter, value) =
      (auxiliary parameter).withDensity fun latent => metaDensity parameter (value, latent))
    (jointEq : ∀ parameter componentFinite,
      ((mixing parameter).semiproduct (component.precomp (fun other => (parameter, other))
        (Kernel.pair_left_measurable parameter)) componentFinite).map
          (fun pair => (pair.2, pair.1)) (Space.swap_measurable latentSpace valueSpace) =
        (Measure.prod (reference parameter) (auxiliary parameter)
          (auxiliaryFinite parameter)).withDensity (jointDensity parameter))
    (covers : ∀ parameter, (Measure.prod (reference parameter) (auxiliary parameter)
        (auxiliaryFinite parameter)).AE fun pair =>
      jointDensity parameter pair ≠ ENNReal.zero → metaDensity parameter pair ≠ ENNReal.zero) :
    RaviReverseSupport mixing component metaKernel := by
  intro parameter componentFinite metaFinite
  exact ravi_reverse_of_densities (auxiliaryFinite parameter) metaFinite
    (proposalMeasurable parameter) (metaMeasurable parameter) (jointMeasurable parameter)
    (mixture_joint_ae_density_ne_zero (mixing parameter) _ componentFinite
      (proposalMeasurable parameter) (proposalEq parameter))
    (proposalEq parameter) (fun value => metaEq parameter value)
    (jointEq parameter componentFinite) (covers parameter)

/-- The forward condition from an implication checked at every pair, as a
finite enumeration of the strata gives it. -/
@[trust_claim] theorem raviForwardSupport_of_pointwise
    (reference : α → Measure valueSpace) (auxiliary : α → Measure latentSpace)
    (auxiliaryFinite : ∀ parameter, Measure.SFinite (auxiliary parameter))
    {proposalDensity : α → γ → ENNReal} {metaDensity jointDensity : α → γ × β → ENNReal}
    (proposalMeasurable : ∀ parameter, ENNRealMeasurable valueSpace (proposalDensity parameter))
    (metaMeasurable : ∀ parameter,
      ENNRealMeasurable (Space.product valueSpace latentSpace) (metaDensity parameter))
    (jointMeasurable : ∀ parameter,
      ENNRealMeasurable (Space.product valueSpace latentSpace) (jointDensity parameter))
    (proposalEq : ∀ parameter, (mixing parameter).bind (component.precomp
        (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter)) =
      (reference parameter).withDensity (proposalDensity parameter))
    (metaEq : ∀ parameter value, metaKernel (parameter, value) =
      (auxiliary parameter).withDensity fun latent => metaDensity parameter (value, latent))
    (jointEq : ∀ parameter componentFinite,
      ((mixing parameter).semiproduct (component.precomp (fun other => (parameter, other))
        (Kernel.pair_left_measurable parameter)) componentFinite).map
          (fun pair => (pair.2, pair.1)) (Space.swap_measurable latentSpace valueSpace) =
        (Measure.prod (reference parameter) (auxiliary parameter)
          (auxiliaryFinite parameter)).withDensity (jointDensity parameter))
    (covers : ∀ parameter pair, proposalDensity parameter pair.1 ≠ ENNReal.zero →
      metaDensity parameter pair ≠ ENNReal.zero → jointDensity parameter pair ≠ ENNReal.zero) :
    RaviForwardSupport mixing component metaKernel :=
  raviForwardSupport_of_densities mixing component metaKernel reference auxiliary auxiliaryFinite
    proposalMeasurable metaMeasurable jointMeasurable proposalEq metaEq jointEq
    fun parameter => Measure.ae_of_forall (covers parameter)

/-- The reverse condition from an implication checked at every pair, as a
finite enumeration of the strata gives it. -/
@[trust_claim] theorem raviReverseSupport_of_pointwise
    (reference : α → Measure valueSpace) (auxiliary : α → Measure latentSpace)
    (auxiliaryFinite : ∀ parameter, Measure.SFinite (auxiliary parameter))
    {proposalDensity : α → γ → ENNReal} {metaDensity jointDensity : α → γ × β → ENNReal}
    (proposalMeasurable : ∀ parameter, ENNRealMeasurable valueSpace (proposalDensity parameter))
    (metaMeasurable : ∀ parameter,
      ENNRealMeasurable (Space.product valueSpace latentSpace) (metaDensity parameter))
    (jointMeasurable : ∀ parameter,
      ENNRealMeasurable (Space.product valueSpace latentSpace) (jointDensity parameter))
    (proposalEq : ∀ parameter, (mixing parameter).bind (component.precomp
        (fun other => (parameter, other)) (Kernel.pair_left_measurable parameter)) =
      (reference parameter).withDensity (proposalDensity parameter))
    (metaEq : ∀ parameter value, metaKernel (parameter, value) =
      (auxiliary parameter).withDensity fun latent => metaDensity parameter (value, latent))
    (jointEq : ∀ parameter componentFinite,
      ((mixing parameter).semiproduct (component.precomp (fun other => (parameter, other))
        (Kernel.pair_left_measurable parameter)) componentFinite).map
          (fun pair => (pair.2, pair.1)) (Space.swap_measurable latentSpace valueSpace) =
        (Measure.prod (reference parameter) (auxiliary parameter)
          (auxiliaryFinite parameter)).withDensity (jointDensity parameter))
    (covers : ∀ parameter pair, jointDensity parameter pair ≠ ENNReal.zero →
      metaDensity parameter pair ≠ ENNReal.zero) :
    RaviReverseSupport mixing component metaKernel :=
  raviReverseSupport_of_densities mixing component metaKernel reference auxiliary auxiliaryFinite
    proposalMeasurable metaMeasurable jointMeasurable proposalEq metaEq jointEq
    fun parameter => Measure.ae_of_forall (covers parameter)

end Ravi

end RePPL.Ag.Templates
