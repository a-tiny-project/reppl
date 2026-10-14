import RePPL.Ag.Continuous.Plan
import RePPL.Ag.Guarantee
import RePPL.Ch.Semantics.Substitution
import Problib.Measure.Normalization
import Problib.Measure.Integral.Density.Change
import Trust.Claim

/-! Proper weighting up to a constant is a form of a sampling request. The
delivered program draws a value and a nonnegative weight. Reweighting its
probability law and projecting the value recovers a positive finite multiple of
the requested probability law. The properly weighted, unnormalized law retains
the scale needed to estimate the scored program's mass. -/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Real
open Problib.Inference
open Ch Ch.Semantics

/-! ### Shared weighted-program composition helpers -/

section Composition

variable {context : Ctx} {ty current : Ty} {environment : FirstOrderContext context}

/-- The replacement that reads an integrand at the value of a weighted draw. -/
@[trust_claim] def valueSubstitution : Substitution (ty :: context) (.product ty .nnreal :: context)
  | _, .head => .fst (.var .head)
  | _, .tail boundVar => .var (.tail boundVar)

/-- Every replacement the value substitution makes is pure. -/
@[trust_claim] theorem valueSubstitution_pure (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ∀ {replacement : Ty} (boundVar : Var (ty :: context) replacement),
      Pure (valueSubstitution boundVar)
  | _, .head => by
      change Phrase.admitted _ = true
      simp [valueSubstitution, Phrase.admitted, Ty.total, result.total]
  | _, .tail boundVar => (environment.lookup boundVar).total

/-- Reading a weighted continuation's body at the value of a weighted draw. -/
@[trust_claim] theorem valueSubstitution_measurable (environment : FirstOrderContext context)
    (currentType : FirstOrder current) :
    MeasurableSubstitution (FirstOrderContext.cons currentType environment)
      (FirstOrderContext.cons (.product currentType .nnreal) environment) valueSubstitution where
  pure := valueSubstitution_pure environment currentType
  measurable boundVar := by
    cases boundVar with
    | head =>
        exact ValueMeasurable.fst (rightType := .nnreal) (ValueMeasurable.var
          (FirstOrderContext.cons (.product currentType .nnreal) environment) .head)
    | tail boundVar =>
        exact ValueMeasurable.var (FirstOrderContext.cons (.product currentType .nnreal)
          environment)
          (.tail boundVar)

/-- The value substitution reads a weighted draw's value. -/
@[trust_claim] theorem valueSubstitution_eval
    (images : ∀ {replacement : Ty} (boundVar : Var (current :: context) replacement),
      Pure (valueSubstitution boundVar))
    (draw : current.denote base × NNReal) (input : Env base context) :
    Substitution.eval base valueSubstitution images (draw, input) = (draw.1, input) := by
  apply Env.ext
  intro selected boundVar
  simp only [Substitution.eval, Var.get_tabulate]
  cases boundVar <;> rfl

/-- Pairing a head value with a fixed environment is measurable. -/
@[trust_claim] theorem section_pair_measurable {head : Type} (headSpace : Space head)
    (input : Env base context) :
    MeasurableMap headSpace (Space.product headSpace environment.space)
      (fun value => (value, input)) :=
  Space.pair_measurable (MeasurableMap.identity headSpace)
    (MeasurableMap.constant headSpace environment.space input)

/-- A kernel on a head value and the environment, read at one environment. The
head is the preceding computation's result, while the original context stays
fixed throughout the continuation. -/
@[trust_claim] noncomputable def sectionAt {head : Type} {headSpace : Space head} {β : Type} {target : Space β}
    (kernel : Kernel (Space.product headSpace environment.space) target)
    (input : Env base context) : Kernel headSpace target :=
  kernel.precomp (fun value => (value, input)) (section_pair_measurable headSpace input)

@[trust_claim] theorem sectionAt_apply {head : Type} {headSpace : Space head} {β : Type} {target : Space β}
    (kernel : Kernel (Space.product headSpace environment.space) target)
    (input : Env base context) (value : head) :
    sectionAt kernel input value = kernel (value, input) :=
  Kernel.precomp_apply _ _ (section_pair_measurable headSpace input) _

/-- A section of an s-finite kernel is s-finite. -/
@[trust_claim] noncomputable def sectionAtFinite {head : Type} {headSpace : Space head} {β : Type}
    {target : Space β} {kernel : Kernel (Space.product headSpace environment.space) target}
    (kernelFinite : Kernel.IsSFinite kernel) (input : Env base context) :
    Kernel.IsSFinite (sectionAt kernel input) :=
  kernelFinite.precomp _ (section_pair_measurable headSpace input)

/-- Two pushforwards agree when their laws and maps agree. -/
@[trust_claim] theorem map_congr_fun {γ δ : Type} {space : Space γ} {target : Space δ}
    {left right : Measure space} (before after : γ → δ)
    (beforeMeasurable : MeasurableMap space target before)
    (afterMeasurable : MeasurableMap space target after) (laws : left = right)
    (maps : ∀ value, before value = after value) :
    left.map before beforeMeasurable = right.map after afterMeasurable := by
  subst laws
  obtain rfl : before = after := funext maps
  rfl

end Composition

variable {α β : Type} {source : Space α} {result : Space β}

/-- A probability draw properly weighted, at every input, for a positive finite
multiple of the exact sampler. -/
@[trust_claim] structure WeightedUpToConstant (exact : Kernel source result)
    (weighted : Kernel source (Space.product result weightSpace)) : Prop where
  scaled : ∃ mass : α → NNReal, (∀ input, mass input ≠ NNReal.zero) ∧
    ∀ input, ProperlyWeighted (Measure.smul (ENNReal.finite (mass input)) (exact input))
      (weighted input)

/-- The named qualification of an exact sampler by proper weighting up to a
constant. -/
@[trust_claim] def weightedUpToConstant : Guarantee (Kernel source result)
    (Kernel source (Space.product result weightSpace)) :=
  fun exact weighted => WeightedUpToConstant exact weighted

/-- Positive finite total mass at each parameter encoded by a request. -/
@[trust_claim] structure MassEvidence (scored : Kernel source result) : Type where
  mass : α → NNReal
  positive : ∀ input, mass input ≠ NNReal.zero
  total : ∀ input, scored input Set.univ = ENNReal.finite (mass input)

/-- Each normalizable fiber supplies its own positive finite total. The choice
is evidence only; importance sampling reads its weight from the density. -/
noncomputable def MassEvidence.ofNormalizable (scored : Kernel source result)
    (defined : ∀ input, Measure.IsNormalizable (scored input)) :
    MassEvidence scored where
  mass input := Classical.choose
    (ENNReal.exists_finite_of_finite (defined input).finite.univ_finite)
  positive input vanished := by
    have total := Classical.choose_spec
      (ENNReal.exists_finite_of_finite (defined input).finite.univ_finite)
    rw [vanished] at total
    exact (defined input).nonzero (total.trans rfl)
  total input := Classical.choose_spec
    (ENNReal.exists_finite_of_finite (defined input).finite.univ_finite)

/-- Normalizability on the Church environment yields mass evidence at each
encoded parameter. The encoder changes the fibers, not their total. -/
noncomputable def MassEvidence.ofNormalizablePrecomp
    {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {firstOrder : FirstOrder ty}
    {program : Code context grade ty}
    (interpretation : Interpretation environment firstOrder program)
    (reference : Interpretation environment firstOrder program)
    {α : Type} {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (defined : ∀ input, Measure.IsNormalizable (⟦reference⟧ input)) :
    MassEvidence (⟦interpretation⟧.precomp encode measurable) :=
  MassEvidence.ofNormalizable _ fun input => by
    rw [Kernel.precomp_apply]
    have same : ⟦interpretation⟧ = ⟦reference⟧ :=
      Interpretation.unique interpretation reference
    exact same ▸ defined (encode input)

/-- The encoded total mass makes each scored fiber normalizable. -/
@[trust_claim] theorem MassEvidence.normalizable {scored : Kernel source result}
    (evidence : MassEvidence scored) (input : α) :
    Measure.IsNormalizable (scored input) :=
  .of_finite_mass (evidence.total input) (evidence.positive input)

/-- A properly weighted law is properly weighted up to a constant for the
normalized model. The supplied finite mass is also the exact scale of the
delivered weights. -/
@[trust_claim] theorem weightedUpToConstant_of_properlyWeighted (scored normalized : Kernel source result)
    (weighted : Kernel source (Space.product result weightSpace))
    (law : WeightedSampleLaw scored weighted) (evidence : MassEvidence scored)
    (normalizedLaw : ∀ input,
      normalized input = Measure.normalize (scored input)
        (evidence.normalizable input)) :
    WeightedUpToConstant normalized weighted := by
  refine ⟨evidence.mass, evidence.positive, fun input => ⟨(law input).probability, ?_⟩⟩
  rw [(law input).change, normalizedLaw input, ← evidence.total input]
  exact (Measure.smul_normalize _ _).symm

/-- Weighted sampling, as the sampling request qualified by proper weighting up
to a constant through a weighted delivery. It is a qualification and not a new
request. Satisfaction never reads the anchor's delivery, so the anchor is the
semantic one, and the qualification in `ChurchWeightedUpToConstantAnswer`
unfolds to this request at the Church weighted delivery. -/
@[trust_claim] abbrev weightedUpToConstantRequest (delivery : Interface (Kernel source (Space.product result weightSpace))) :
    Request (Kernel source result) :=
  qualify (sampleRequest (semanticValue (Kernel source result))) delivery weightedUpToConstant

/-- Proper weighting up to a constant for a presentation's joint, returned
through its return map, is proper weighting up to a constant for the presented
kernel with the same mass. -/
@[trust_claim] theorem weightedUpToConstant_project {τ : Type} {trace : Space τ}
    {kernel : Kernel source result} {joint : Kernel source trace} {ret : α × τ → β}
    {retMeasurable : MeasurableMap (Space.product source trace) result ret}
    (presents : Kernel.Presents kernel joint ret retMeasurable)
    {weighted : Kernel source (Space.product trace weightSpace)}
    (weightedFinite : Kernel.IsSFinite weighted) (law : WeightedUpToConstant joint weighted) :
    WeightedUpToConstant kernel ((weighted.attach weightedFinite).map
      (fun draw => (ret (draw.1, draw.2.1), draw.2.2)) (returnDraw_measurable retMeasurable)) := by
  obtain ⟨mass, positive, scaled⟩ := law.scaled
  exact ⟨⟨mass, positive, weighted_project_smul presents weightedFinite scaled⟩⟩

/-- The expected delivered weight equals the scored program's total mass at
each parameter. This reads the properly weighted law before normalization
forgets its scale. -/
@[trust_claim] theorem weighted_mass_unbiased (scored : Kernel source result)
    (weighted : Kernel source (Space.product result weightSpace))
    (law : WeightedSampleLaw scored weighted) (input : α) :
    lintegral (weighted input) drawWeight = scored input Set.univ :=
  properlyWeighted_mass (law input)

/-- The properly weighted draw's expected weight is the finite mass certified
for the scored law. -/
@[trust_claim] theorem weighted_mass_evidence (scored : Kernel source result)
    (weighted : Kernel source (Space.product result weightSpace))
    (law : WeightedSampleLaw scored weighted) (evidence : MassEvidence scored)
    (input : α) :
    lintegral (weighted input) drawWeight = ENNReal.finite (evidence.mass input) := by
  rw [weighted_mass_unbiased scored weighted law input, evidence.total input]

end RePPL.Ag.Continuous
