import RePPL.Ag.Continuous.MonteCarlo
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ch.Semantics.Marginal
import RePPL.Ch.Semantics.Superpose
import Problib.Inference.Population
import Problib.Inference.Resampling
import Problib.Inference.Sequential
import RePPL.Ch.TypeNotation
import Trust.Claim


/-! Populations of weighted draws as Church code.

A population is a tensor of `count` weighted draws, `.tensor [count]
(.product ty .nnreal)`, whose space is problib's `populationSpace` over the
shape's indices. The population form of the sampling request asks that the
population's expected empirical measure be a positive finite multiple of the
requested law (`PopulationWeightedUpToConstant`), which is problib's Inv_N at a
scale.

The population steps are plain Church code:

- `replicateProgram` runs a weighted sampler once per lane. It is
  `monteCarloDraws` at a weighted draw type.
- `laneProgram` runs one lane program per lane, over the population. A
  propagation lane (`propagateLane`) draws from a proposal at the lane's value
  and multiplies the lane's weight by an increment. A rejuvenation lane
  (`rejuvenateLane`) moves the value and keeps the weight.
- `resampleProgram` draws every child's ancestor from the categorical law of
  the parent weights with the `categorical` primitive, and gives each child
  its ancestor's value at the mean weight `W/N`. At total weight zero it
  returns the identity parents.
- `resampleWhenProgram` resamples only when the effective sample size is below
  a threshold, `W² < τ · Σ w²`.
- `pickProgram` draws one lane uniformly.

Their laws discharge problib's hypotheses: `lane_marginals` gives
`LaneMarginals` through `lintegral_vmap_coordinate`, `resample_law` gives the
ancestor kernel with `OffspringUnbiased` and the identity zero-weight policy,
and `pick_law` gives the pick. The plans take a weighted-sampler answer to a
population answer (`replicatePlan`), a population answer to a weighted-sampler
answer (`selectPlan`), and an unnormalized population to an unbiased estimate
of the scored program's integral (`populationUnbiasedPlan`).
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction
open Problib.Inference
open Problib.Analysis (categorical)
open Ch Ch.Semantics

variable {α : Type} {source : Space α} {context : Ctx}

/-! ### Lanes and population types -/

/-- The lanes of a Church population: the indices of shape `[count]`, in the
enumeration order every tensor reduction folds in. -/
@[trust_claim] def churchLanes (count : Nat) [NeZero count] : Lanes (Shape.Index [count]) where
  list := Shape.enumerate [count]
  enumeration := ⟨enumerate_nodup [count], Shape.mem_enumerate [count]⟩
  nonempty := List.ne_nil_of_length_pos (by
    rw [enumerate_length]
    exact Nat.pos_of_neZero count)

/-- The lanes of shape `[count]` are the lanes `Fin count`. -/
@[trust_claim] def laneIndex (count : Nat) :
    Problib.Countable.Bijection (Shape.Index [count]) (Fin count) where
  forward := fun index => index.1
  inverse := fun lane => (lane, ())
  inverse_forward := fun _ => rfl
  forward_inverse := fun _ => rfl

/-- The Church type of a population of weighted draws. -/
@[trust_claim] abbrev populationTy (count : Nat) (ty : Ty) : Ty := ty% (ty × ℝ≥0)^[count]

/-- A population of a first-order type is first-order. -/
@[trust_claim] abbrev populationType (count : Nat) {ty : Ty} (result : FirstOrder ty) :
    FirstOrder (populationTy count ty) :=
  .tensor [count] (.product result .nnreal)

/-- The population's space is problib's. -/
@[trust_claim] theorem populationType_space (count : Nat) {ty : Ty} (result : FirstOrder ty) :
    (populationType count result).space = populationSpace (Shape.Index [count]) result.space :=
  rfl

variable {environment : FirstOrderContext context}

/-! ### The population form of the sampling request -/

section Weighted

variable {β : Type} {result : Space β}

/-- The counted form of `WeightedSampleLaw`: at every input, the population's
expected empirical measure is the target, Inv_N of `EmpiricalInvariant`. -/
@[trust_claim] def PopulationLaw {ι : Type} (lanes : Lanes ι) (target : Kernel source result)
    (population : Kernel source (populationSpace ι result)) : Prop :=
  ∀ input, EmpiricalInvariant lanes (target input) (population input)

/-- At every input, the population's expected empirical measure is a positive
finite multiple of the requested law. By `empirical_invariant_iff_properlyWeighted`
that is a picked lane weighted up to the same constant, which is how it is
stated, so there is one up-to-constant definition. -/
@[trust_claim] abbrev PopulationWeightedUpToConstant {ι : Type} (lanes : Lanes ι)
    (exact : Kernel source result) (population : Kernel source (populationSpace ι result)) :
    Prop :=
  WeightedUpToConstant exact (Kernel.comp population (pick lanes result))

/-- The named qualification of an exact sampler by a weighted population. -/
@[trust_claim] def populationWeightedUpToConstant {ι : Type} (lanes : Lanes ι) :
    Guarantee (Kernel source result) (Kernel source (populationSpace ι result)) :=
  fun exact population => PopulationWeightedUpToConstant lanes exact population

/-- A population invariant for the scored law is weighted for the normalized
law. The supplied finite mass is the scale. -/
@[trust_claim] theorem populationWeightedUpToConstant_of_invariant {ι : Type} {lanes : Lanes ι}
    {scored normalized : Kernel source result}
    {population : Kernel source (populationSpace ι result)}
    (law : PopulationLaw lanes scored population) (evidence : MassEvidence scored)
    (normalizedLaw : ∀ input,
      normalized input = Measure.normalize (scored input) (evidence.normalizable input)) :
    PopulationWeightedUpToConstant lanes normalized population := by
  refine ⟨⟨evidence.mass, evidence.positive, fun input => ?_⟩⟩
  rw [Kernel.comp_apply, normalizedLaw input, ← evidence.total input, Measure.smul_normalize]
  exact empirical_invariant_iff_properlyWeighted.mp (law input)

end Weighted

variable {ty : Ty}

/-- A weighted population for a normalized scored model, delivered as Church
code. The population is a tensor of `count` weighted draws. -/
@[trust_claim] abbrev ChurchPopulationUpToConstantAnswer (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (count : Nat) [NeZero count]
    (scored : context ⊢ Measure ty) :=
  Answer (churchLawSubject context .prob ty)
    ((qualify (sampleRequest (churchFamily source environment result .prob encode measurable))
      (churchFamily source environment (populationType count result) .prob encode measurable)
      (populationWeightedUpToConstant (churchLanes count))).pullback
      (familyView source environment result encode measurable))
    (.normalize scored)

variable {result : FirstOrder ty}

/-! ### Replication -/

/-- `count` independent runs of a weighted sampler, one per lane. -/
@[trust_claim] abbrev replicateProgram (count : Nat) (draw : context ⊢ Prob (ty × ℝ≥0)) :
    context ⊢ Prob (populationTy count ty) :=
  monteCarloDraws count draw

/-- Every lane of the draws has the sampler's kernel, at any first-order
interpretations of the draws and of the sampler. -/
@[trust_claim] theorem draws_lane_kernel (count : Nat) {program : context ⊢ Prob ty}
    (draws : HigherOrder.FirstOrderInterpretation environment (.tensor [count] result)
      (monteCarloDraws count program))
    (sampler : HigherOrder.FirstOrderInterpretation environment result program)
    (index : Shape.Index [count]) (input : Env base context) :
    (draws.kernel input).map (fun table => table index)
        (Space.coordinate_measurable (fun _ : Shape.Index [count] => result.space) index) =
      sampler.kernel input := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [lintegral_map _ _ _ measurable, draws_kernel count draws sampler input]
  exact GradedKernel.lintegral_product_coordinate [count] _ index input function measurable

/-- Every lane of the draws has the sampler's law. -/
@[trust_claim] theorem draws_lane_law (count : Nat) {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program) (index : Shape.Index [count])
    (input : Env base context) :
    (⟦drawsInterpretation count sampler⟧ input).map (fun table => table index)
        (Space.coordinate_measurable (fun _ : Shape.Index [count] => result.space) index) =
      ⟦sampler⟧ input := by
  have law := draws_lane_kernel count (.ofInterpretation (drawsInterpretation count sampler))
    (.ofInterpretation sampler) index input
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

/-- Replicating a sampler whose draw is properly weighted at one input gives a
population invariant for the same target there, at any first-order
interpretations of the population and of the sampler. -/
@[trust_claim] theorem replicate_invariant_kernel (count : Nat) [NeZero count]
    {draw : context ⊢ Prob (ty × ℝ≥0)}
    (population : HigherOrder.FirstOrderInterpretation environment
      (.tensor [count] (.product result .nnreal)) (replicateProgram count draw))
    (sampler : HigherOrder.FirstOrderInterpretation environment (.product result .nnreal) draw)
    {target : Measure result.space} {input : Env base context}
    (properlyWeighted : ProperlyWeighted target (sampler.kernel input)) :
    EmpiricalInvariant (churchLanes count) target (population.kernel input) :=
  empirical_replicate (population.kernel_isProbability input)
    (fun index => draws_lane_kernel count population sampler index input) properlyWeighted

/-- The population read first-order from the sampler's reading is invariant
for the target at an input where the sampler's draw is properly weighted. -/
@[trust_claim] theorem replicate_delivers (count : Nat) [NeZero count]
    {draw : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : HigherOrder.FirstOrderInterpretation environment (.product result .nnreal) draw)
    {target : Measure result.space} {input : Env base context}
    (properlyWeighted : ProperlyWeighted target (sampler.kernel input)) :
    EmpiricalInvariant (churchLanes count) target
      ((drawsFirstOrder count sampler).kernel input) :=
  replicate_invariant_kernel count _ sampler properlyWeighted

/-- Replicating a sampler properly weighted up to a constant gives a weighted
population with the same mass, at any first-order interpretations of the
population and of the sampler. -/
@[trust_claim] theorem replicate_populationWeighted_kernel (count : Nat) [NeZero count]
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {draw : context ⊢ Prob (ty × ℝ≥0)}
    (population : HigherOrder.FirstOrderInterpretation environment
      (.tensor [count] (.product result .nnreal)) (replicateProgram count draw))
    (sampler : HigherOrder.FirstOrderInterpretation environment (.product result .nnreal) draw)
    {exact : Kernel source result.space}
    (law : WeightedUpToConstant exact (sampler.kernel.precomp encode measurable)) :
    PopulationWeightedUpToConstant (churchLanes count) exact
      (population.kernel.precomp encode measurable) := by
  obtain ⟨mass, positive, scaled⟩ := law.scaled
  refine ⟨⟨mass, positive, fun input => ?_⟩⟩
  rw [Kernel.comp_apply]
  apply empirical_invariant_iff_properlyWeighted.mp
  rw [Kernel.precomp_apply]
  have properlyWeighted := scaled input
  rw [Kernel.precomp_apply] at properlyWeighted
  exact replicate_invariant_kernel count population sampler properlyWeighted

/-- The population read first-order from the sampler's reading is weighted up
to a constant with the sampler's mass. -/
@[trust_claim] theorem replicate_populationWeighted_delivers (count : Nat) [NeZero count]
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {draw : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : HigherOrder.FirstOrderInterpretation environment (.product result .nnreal) draw)
    {exact : Kernel source result.space}
    (law : WeightedUpToConstant exact (sampler.kernel.precomp encode measurable)) :
    PopulationWeightedUpToConstant (churchLanes count) exact
      ((drawsFirstOrder count sampler).kernel.precomp encode measurable) :=
  replicate_populationWeighted_kernel count _ sampler law

/-- Replicating a sampler whose draw is properly weighted gives a population
invariant for the same target. -/
@[trust_claim] theorem replicate_invariant (count : Nat) [NeZero count]
    {draw : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : Interpretation environment (.product result .nnreal) draw)
    {target : Measure result.space} {input : Env base context}
    (properlyWeighted : ProperlyWeighted target (⟦sampler⟧ input)) :
    EmpiricalInvariant (churchLanes count) target (⟦drawsInterpretation count sampler⟧ input) := by
  have law := replicate_invariant_kernel count
    (.ofInterpretation (drawsInterpretation count sampler)) (.ofInterpretation sampler)
    (input := input) (target := target) (by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact properlyWeighted)
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

/-- Replicating a sampler properly weighted up to a constant gives a weighted
population with the same mass. -/
@[trust_claim] theorem replicate_populationWeightedUpToConstant (count : Nat) [NeZero count]
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {draw : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : Interpretation environment (.product result .nnreal) draw)
    {exact : Kernel source result.space}
    (law : WeightedUpToConstant exact (⟦sampler⟧.precomp encode measurable)) :
    PopulationWeightedUpToConstant (churchLanes count) exact
      (⟦drawsInterpretation count sampler⟧.precomp encode measurable) := by
  have lifted := replicate_populationWeighted_kernel count
    (.ofInterpretation (drawsInterpretation count sampler)) (.ofInterpretation sampler)
    (encode := encode) (measurable := measurable) (exact := exact) (by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact law)
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at lifted
  exact lifted

/-- A population invariant for a scored model at every encoded parameter is a
weighted population for the model's normalization at the certified mass, at
any first-order interpretations of the three programs. -/
@[trust_claim] theorem normalized_population_kernel (count : Nat) [NeZero count]
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {model : context ⊢ Measure ty} {program : context ⊢ Prob (populationTy count ty)}
    (normalized : HigherOrder.FirstOrderInterpretation environment result (.normalize model))
    (scored : HigherOrder.FirstOrderInterpretation environment result model)
    (population : HigherOrder.FirstOrderInterpretation environment
      (populationType count result) program)
    (mass : MassEvidence (scored.kernel.precomp encode measurable))
    (invariant : PopulationLaw (churchLanes count) (scored.kernel.precomp encode measurable)
      (population.kernel.precomp encode measurable)) :
    PopulationWeightedUpToConstant (churchLanes count)
      (normalized.kernel.precomp encode measurable)
      (population.kernel.precomp encode measurable) :=
  populationWeightedUpToConstant_of_invariant invariant mass
    (normalized_precomp_kernel encode measurable normalized scored mass)

/-! ### Lane programs -/

section Lanes

variable (environment) {current next : Ty} (currentType : FirstOrder current)
  (nextType : FirstOrder next)

/-- Run one lane program per lane of the population. The lane reads its own
draw at its head and the caller's environment behind it, and never the
population. -/
@[trust_claim] def laneProgram (count : Nat)
    (lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)) :
    (context, populationTy count current) ⊢ Prob (populationTy count next) :=
  .vmap (.var .head) (lane.rename (Renaming.lift (Renaming.weaken (populationTy count current))))

/-- The lane program's interpretation: the lane's, renamed under the
population binder, once per lane. -/
@[trust_claim] noncomputable def laneInterpretation (count : Nat)
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (laneMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment)
      (.product nextType .nnreal) lane) :
    Interpretation (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) (laneProgram count lane) :=
  ⟨Meaning.vmap (.product currentType .nnreal) (.var .head)
      (ValueMeasurable.var (FirstOrderContext.cons (populationType count currentType) environment)
        .head)
      (laneMeaning.rename
        (FirstOrderContext.cons (.product currentType .nnreal)
          (FirstOrderContext.cons (populationType count currentType) environment))
        (Renaming.lift (Renaming.weaken (populationTy count current)))).meaning,
    Derivation.vmap (.product currentType .nnreal)
      (ValueMeasurable.var (FirstOrderContext.cons (populationType count currentType) environment)
        .head)
      (laneMeaning.rename
        (FirstOrderContext.cons (.product currentType .nnreal)
          (FirstOrderContext.cons (populationType count currentType) environment))
        (Renaming.lift (Renaming.weaken (populationTy count current)))).derivation⟩

/-- Given the population, each lane of a lane program has the lane's law at
that lane's draw. -/
@[trust_claim] theorem lane_marginals (count : Nat)
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (laneMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment)
      (.product nextType .nnreal) lane) (input : Env base context) :
    LaneMarginals (ι := Shape.Index [count]) (space := currentType.space)
      (result := nextType.space)
      (sectionAt ⟦laneInterpretation environment currentType nextType count laneMeaning⟧ input)
      (sectionAt ⟦laneMeaning⟧ input) := by
  intro draws index
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [lintegral_map _ _ _ measurable, sectionAt_apply, sectionAt_apply]
  refine (Meaning.lintegral_vmap_coordinate (result := .product nextType .nnreal)
    (.product currentType .nnreal) (.var .head)
    (ValueMeasurable.var (FirstOrderContext.cons (populationType count currentType) environment)
      .head) _ index (draws, input) function measurable).trans ?_
  rw [Interpretation.rename_apply, Renaming.eval_lift, Renaming.eval_weaken]
  rfl

/-- A lane program runs a probability at every population. -/
@[trust_claim] theorem lane_markov (count : Nat)
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (laneMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment)
      (.product nextType .nnreal) lane) (input : Env base context) (draws) :
    Measure.IsProbability (sectionAt ⟦laneInterpretation environment currentType nextType count
      laneMeaning⟧ input draws) := by
  rw [sectionAt_apply]
  exact (laneInterpretation environment currentType nextType count laneMeaning).probability (draws,
    input)

/-! #### Propagation -/

/-- Reading an increment at a proposed value and the value of the weighted
draw it continues. -/
@[trust_claim] def incrementSubstitution :
    Substitution (next :: current :: context) (next :: .product current .nnreal :: context)
  | _, .head => .var .head
  | _, .tail .head => .fst (.var (.tail .head))
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

@[trust_claim] theorem incrementSubstitution_measurable (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next) :
    MeasurableSubstitution
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (FirstOrderContext.cons nextType
        (FirstOrderContext.cons (.product currentType .nnreal) environment))
      incrementSubstitution where
  pure boundVar := by
    cases boundVar with
    | head => exact nextType.total
    | tail boundVar =>
        cases boundVar with
        | head =>
            change Phrase.admitted _ = true
            simp [incrementSubstitution, Phrase.admitted, Ty.total, currentType.total]
        | tail boundVar => exact (environment.lookup boundVar).total
  measurable boundVar := by
    cases boundVar with
    | head =>
        exact ValueMeasurable.var (FirstOrderContext.cons nextType
          (FirstOrderContext.cons (.product currentType .nnreal) environment)) .head
    | tail boundVar =>
        cases boundVar with
        | head =>
            exact ValueMeasurable.fst (rightType := .nnreal) (ValueMeasurable.var
              (FirstOrderContext.cons nextType
                (FirstOrderContext.cons (.product currentType .nnreal) environment)) (.tail .head))
        | tail boundVar =>
            exact ValueMeasurable.var (FirstOrderContext.cons nextType
              (FirstOrderContext.cons (.product currentType .nnreal) environment))
              (.tail (.tail boundVar))

/-- The increment substitution reads the proposed value and the value of the
weighted draw. -/
@[trust_claim] theorem incrementSubstitution_eval
    (images : ∀ {replacement : Ty} (boundVar : Var (next :: current :: context) replacement),
      Pure (incrementSubstitution boundVar))
    (value : next.denote base) (draw : current.denote base × NNReal) (input : Env base context) :
    Substitution.eval base incrementSubstitution images (value, draw, input) =
      (value, draw.1, input) := by
  apply Env.ext
  intro selected boundVar
  simp only [Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar => cases boundVar <;> rfl

/-- Lane marginals follow a lane kernel through an equation. -/
@[trust_claim] theorem laneMarginals_congr {ι γ δ : Type} {space : Space γ} {target : Space δ}
    {step : Kernel (populationSpace ι space) (populationSpace ι target)}
    {left right : Kernel (Space.product space weightSpace) (Space.product target weightSpace)}
    (marginals : LaneMarginals step left) (equal : left = right) : LaneMarginals step right :=
  equal ▸ marginals

/-- Reweighted increment kernels agree when their proposals and increments do. -/
@[trust_claim] theorem reweight_increment_congr {γ δ : Type} {space : Space γ} {target : Space δ}
    {proposal other : Kernel space target} {proposalFinite : Kernel.IsSFinite proposal}
    {otherFinite : Kernel.IsSFinite other} {increment otherIncrement : γ × δ → NNReal}
    {incrementMeasurable : MeasurableMap (Space.product space target) weightSpace increment}
    {otherMeasurable : MeasurableMap (Space.product space target) weightSpace otherIncrement}
    (proposals : proposal = other) (increments : increment = otherIncrement) :
    reweight (incrementKernel proposal proposalFinite increment incrementMeasurable)
        (incrementKernelFinite proposalFinite incrementMeasurable) =
      reweight (incrementKernel other otherFinite otherIncrement otherMeasurable)
        (incrementKernelFinite otherFinite otherMeasurable) := by
  subst proposals
  subst increments
  rfl

/-- One propagation lane: draw from the proposal at the lane's value, and
multiply the lane's weight by the increment at the proposed value. -/
@[trust_claim] def propagateLane (proposal : (context, current) ⊢ Prob next)
    (increment : (context, current, next) ⊢ ℝ≥0) :
    (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0) :=
  .bind (proposal.subst valueSubstitution)
    (.ret (.pair (.var .head)
      (.nnrealMul (.snd (.var (.tail .head))) (increment.subst incrementSubstitution))))

/-- The propagation lane's interpretation. -/
@[trust_claim] noncomputable def propagateLaneInterpretation {proposal : (context, current) ⊢ Prob next}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons currentType environment) nextType proposal)
    (increment : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)) .nnreal) :
    Interpretation (FirstOrderContext.cons (.product currentType .nnreal) environment)
      (.product nextType .nnreal) (propagateLane proposal increment.value) :=
  (proposalInterpretation.subst _ valueSubstitution
      (valueSubstitution_measurable environment currentType)).bind
    (Interpretation.ret _ (ValueMeasurable.pair
      (ValueMeasurable.var
        (FirstOrderContext.cons nextType
          (FirstOrderContext.cons (.product currentType .nnreal) environment)) .head)
      (ValueMeasurable.nnrealMul
        (ValueMeasurable.snd (leftType := currentType) (ValueMeasurable.var _ (.tail .head)))
        (ValueMeasurable.subst increment.evidence.measurable incrementSubstitution
          (incrementSubstitution_measurable environment currentType nextType).pure
          (incrementSubstitution_measurable environment currentType nextType).measurable))))

/-- The increment read at one environment, as problib's `α × β → NNReal`. -/
@[trust_claim] noncomputable def incrementAt
    (increment : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)) .nnreal)
    (input : Env base context) : current.denote base × next.denote base → NNReal :=
  fun pair => increment.eval (pair.2, pair.1, input)

@[trust_claim] theorem incrementAt_measurable
    (increment : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)) .nnreal)
    (input : Env base context) :
    MeasurableMap (Space.product currentType.space nextType.space) weightSpace
      (incrementAt environment currentType nextType increment input) :=
  MeasurableMap.comp increment.evidence.measurable
    (Space.pair_measurable (Space.second_measurable _ _)
      (Space.pair_measurable (Space.first_measurable _ _)
        (MeasurableMap.constant _ environment.space input)))

/-- A propagation lane at one environment is problib's reweighting of the
increment kernel. -/
@[trust_claim] theorem propagate_lane_apply {proposal : (context, current) ⊢ Prob next}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons currentType environment) nextType proposal)
    (increment : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)) .nnreal)
    (input : Env base context) :
    sectionAt ⟦propagateLaneInterpretation environment currentType nextType proposalInterpretation
      increment⟧ input =
      reweight (incrementKernel (sectionAt ⟦proposalInterpretation⟧ input)
          (sectionAtFinite proposalInterpretation.meaning.sfinite input)
          (incrementAt environment currentType nextType increment input) (incrementAt_measurable
            environment currentType nextType increment input))
        (incrementKernelFinite _ (incrementAt_measurable environment currentType nextType increment
          input)) := by
  apply Kernel.ext
  intro draw
  refine (sectionAt_apply _ input draw).trans ?_
  show ⟦propagateLaneInterpretation environment currentType nextType proposalInterpretation
    increment⟧ (draw, input) = _
  rw [propagateLaneInterpretation, Interpretation.bind_ret_apply, reweight_apply,
    incrementKernel_apply, Measure.map_comp]
  refine map_congr_fun _ _ _ _
    ((congrArg (fun environmentValue => ⟦proposalInterpretation⟧ environmentValue)
      (valueSubstitution_eval (valueSubstitution_measurable environment currentType).pure draw
        input)).trans (sectionAt_apply _ input draw.1).symm)
    fun value => ?_
  change (value, base.nnrealMul draw.2
      ((increment.value.subst incrementSubstitution).eval base _ (value, draw, input))) =
    (value, NNReal.mul draw.2 (increment.value.eval base increment.evidence.pure
      (value, draw.1, input)))
  rw [eval_subst_pure increment.evidence.pure incrementSubstitution
    (incrementSubstitution_measurable environment currentType nextType).pure,
    incrementSubstitution_eval]
  rfl
  case measurable =>
    exact ValueMeasurable.pair
      (ValueMeasurable.var
        (FirstOrderContext.cons nextType
          (FirstOrderContext.cons (.product currentType .nnreal) environment)) .head)
      (ValueMeasurable.nnrealMul
        (ValueMeasurable.snd (leftType := currentType) (ValueMeasurable.var _ (.tail .head)))
        (ValueMeasurable.subst increment.evidence.measurable incrementSubstitution
          (incrementSubstitution_measurable environment currentType nextType).pure
          (incrementSubstitution_measurable environment currentType nextType).measurable))

/-- Propagation over the population. -/
@[trust_claim] abbrev propagateProgram (count : Nat) (proposal : (context, current) ⊢ Prob next)
    (increment : (context, current, next) ⊢ ℝ≥0) :
    (context, populationTy count current) ⊢ Prob (populationTy count next) :=
  laneProgram count (propagateLane proposal increment)

/-- A propagation stage whose increment is a sequential Radon-Nikodym weight
keeps the population invariant from the source target to the next target. This
is the one place a propagation's `StepInvariant` is proved: a caller supplies
`SeqRN` at the environment. -/
@[trust_claim] theorem propagate_step_invariant (count : Nat) [NeZero count]
    {proposal : (context, current) ⊢ Prob next}
    (proposalInterpretation :
      Interpretation (FirstOrderContext.cons currentType environment) nextType proposal)
    (increment : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)) .nnreal)
    (input : Env base context) {sourceTarget : Measure currentType.space}
    {nextTarget : Measure nextType.space}
    (rn : SeqRN sourceTarget nextTarget (sectionAt ⟦proposalInterpretation⟧ input)
      (incrementAt environment currentType nextType increment input)) :
    StepInvariant (churchLanes count) (churchLanes count) sourceTarget nextTarget
      (sectionAt ⟦laneInterpretation environment currentType nextType count
        (propagateLaneInterpretation environment currentType nextType proposalInterpretation
          increment)⟧ input) := by
  have marginals := laneMarginals_congr (lane_marginals environment currentType nextType count
      (propagateLaneInterpretation environment currentType nextType proposalInterpretation
        increment) input)
    (propagate_lane_apply environment currentType nextType proposalInterpretation increment input)
  exact step_invariant_of_seq_rn (sectionAtFinite proposalInterpretation.meaning.sfinite input)
    (incrementAt_measurable environment currentType nextType increment input) rn (lane_markov
      environment currentType nextType count _ input) marginals

/-! #### Rejuvenation -/

/-- One rejuvenation lane: move the lane's value and keep its weight. -/
@[trust_claim] def rejuvenateLane (move : (context, current) ⊢ Prob current) :
    (context, current × ℝ≥0) ⊢ Prob (current × ℝ≥0) :=
  .bind (move.subst valueSubstitution) (.ret (.pair (.var .head) (.snd (.var (.tail .head)))))

@[trust_claim] noncomputable def rejuvenateLaneInterpretation {move : (context, current) ⊢ Prob current}
    (moveInterpretation :
      Interpretation (FirstOrderContext.cons currentType environment) currentType move) :
    Interpretation (FirstOrderContext.cons (.product currentType .nnreal) environment)
      (.product currentType .nnreal) (rejuvenateLane move) :=
  (moveInterpretation.subst _ valueSubstitution
      (valueSubstitution_measurable environment currentType)).bind
    (Interpretation.ret _ (ValueMeasurable.pair
      (ValueMeasurable.var
        (FirstOrderContext.cons currentType
          (FirstOrderContext.cons (.product currentType .nnreal) environment)) .head)
      (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal)
        (ValueMeasurable.var (FirstOrderContext.cons currentType
          (FirstOrderContext.cons (.product currentType .nnreal) environment)) (.tail .head)))))

/-- A rejuvenation lane at one environment is problib's `keepWeight`. -/
@[trust_claim] theorem rejuvenate_lane_apply {move : (context, current) ⊢ Prob current}
    (moveInterpretation :
      Interpretation (FirstOrderContext.cons currentType environment) currentType move)
    (input : Env base context) :
    sectionAt ⟦rejuvenateLaneInterpretation environment currentType moveInterpretation⟧ input =
      keepWeight (sectionAt ⟦moveInterpretation⟧ input)
        (sectionAtFinite moveInterpretation.meaning.sfinite input) := by
  apply Kernel.ext
  intro draw
  refine (sectionAt_apply _ input draw).trans ?_
  show ⟦rejuvenateLaneInterpretation environment currentType moveInterpretation⟧ (draw, input) = _
  rw [rejuvenateLaneInterpretation, Interpretation.bind_ret_apply, keepWeight, reweight_apply,
    unitWeight_apply,
    Measure.map_comp]
  refine map_congr_fun _ _ _ _
    ((congrArg (fun environmentValue => ⟦moveInterpretation⟧ environmentValue)
      (valueSubstitution_eval (valueSubstitution_measurable environment currentType).pure draw
        input)).trans (sectionAt_apply _ input draw.1).symm)
    fun value => ?_
  change (value, draw.2) = (value, NNReal.mul draw.2 NNReal.one)
  rw [NNReal.mul_one]
  case measurable =>
    exact ValueMeasurable.pair
      (ValueMeasurable.var
        (FirstOrderContext.cons currentType
          (FirstOrderContext.cons (.product currentType .nnreal) environment)) .head)
      (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal)
        (ValueMeasurable.var (FirstOrderContext.cons currentType
          (FirstOrderContext.cons (.product currentType .nnreal) environment)) (.tail .head)))

/-- Rejuvenation over the population. -/
@[trust_claim] abbrev rejuvenateProgram (count : Nat) (move : (context, current) ⊢ Prob current) :
    (context, populationTy count current) ⊢ Prob (populationTy count current) :=
  laneProgram count (rejuvenateLane move)

/-- A rejuvenation by a kernel that leaves the target invariant keeps the
population invariant. -/
@[trust_claim] theorem rejuvenate_step_invariant (count : Nat) [NeZero count]
    {move : (context, current) ⊢ Prob current}
    (moveInterpretation :
      Interpretation (FirstOrderContext.cons currentType environment) currentType move)
    (input : Env base context) {target : Measure currentType.space}
    (invariant : KernelInvariant target (sectionAt ⟦moveInterpretation⟧ input)) :
    StepInvariant (churchLanes count) (churchLanes count) target target
      (sectionAt ⟦laneInterpretation environment currentType currentType count
        (rejuvenateLaneInterpretation environment currentType moveInterpretation)⟧ input) := by
  have marginals := laneMarginals_congr (lane_marginals environment currentType currentType count
      (rejuvenateLaneInterpretation environment currentType moveInterpretation) input)
    (rejuvenate_lane_apply environment currentType moveInterpretation input)
  exact empirical_rejuvenate invariant
    (lane_markov environment currentType currentType count _ input) marginals

/-! #### Mapping every lane -/

/-- Reading a map at one lane's value: the map's head is the value of the lane
the tabulation indexes, and its other variables are the caller's. -/
@[trust_claim] def laneValueSubstitution (count : Nat) :
    Substitution (current :: context) (.index [count] :: populationTy count current :: context)
  | _, .head => .fst (.tensorIndex (.var (.tail .head)) (.var .head))
  | _, .tail boundVar => .var (.tail (.tail boundVar))

/-- Map every lane's value by a pure value and keep its weight. -/
@[trust_claim] def lanewiseProgram (count : Nat) (map : (context, current) ⊢ next) :
    (context, populationTy count current) ⊢ Prob (populationTy count next) :=
  .ret (.tabulate (.pair (map.subst (laneValueSubstitution count))
    (.snd (.tensorIndex (.var (.tail .head)) (.var .head)))))

/-- The map read at one environment. -/
@[trust_claim] noncomputable def mapAt (map : ChurchValue (FirstOrderContext.cons currentType environment)
    nextType)
    (input : Env base context) : current.denote base → next.denote base :=
  fun value => map.eval (value, input)

@[trust_claim] theorem mapAt_measurable
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (input : Env base context) :
    MeasurableMap currentType.space nextType.space (mapAt environment currentType nextType map
      input) :=
  MeasurableMap.comp map.evidence.measurable
    (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ environment.space input))

/-- Every replacement the lane-value substitution makes is pure. -/
@[trust_claim] theorem laneValueSubstitution_pure (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (count : Nat) :
    ∀ {replacement : Ty} (boundVar : Var (current :: context) replacement),
      Pure (laneValueSubstitution (context := context) count boundVar)
  | _, .head => by
      change Phrase.admitted _ = true
      simp [laneValueSubstitution, Phrase.admitted, Ty.total, currentType.total]
  | _, .tail boundVar => (environment.lookup boundVar).total

@[trust_claim] theorem laneValueSubstitution_measurable (count : Nat) :
    MeasurableSubstitution (FirstOrderContext.cons currentType environment)
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count currentType) environment))
      (laneValueSubstitution count) where
  pure := laneValueSubstitution_pure environment currentType count
  measurable boundVar := by
    cases boundVar with
    | head =>
        exact ValueMeasurable.fst (rightType := .nnreal) (ValueMeasurable.tensorIndex
          (ValueMeasurable.var (FirstOrderContext.cons (.index [count])
            (FirstOrderContext.cons (populationType count currentType) environment)) (.tail .head))
          (ValueMeasurable.var _ .head))
    | tail boundVar =>
        exact ValueMeasurable.var (FirstOrderContext.cons (.index [count])
          (FirstOrderContext.cons (populationType count currentType) environment))
          (.tail (.tail boundVar))

/-- The lane-value substitution reads the indexed lane's value. -/
@[trust_claim] theorem laneValueSubstitution_eval (count : Nat)
    (images : ∀ {replacement : Ty} (boundVar : Var (current :: context) replacement),
      Pure (laneValueSubstitution count boundVar))
    (index : Shape.Index [count]) (draws : Shape.Index [count] → current.denote base × NNReal)
    (input : Env base context) :
    Substitution.eval base (laneValueSubstitution count) images (index, draws, input) =
      ((draws index).1, input) := by
  apply Env.ext
  intro selected boundVar
  simp only [Substitution.eval, Var.get_tabulate]
  cases boundVar <;> rfl

/-- The mapped population's interpretation. -/
@[trust_claim] noncomputable def lanewiseInterpretation (count : Nat)
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType) :
    Interpretation (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) (lanewiseProgram count map.value) :=
  Interpretation.ret _ (ValueMeasurable.tabulate (ValueMeasurable.pair
    (ValueMeasurable.subst map.evidence.measurable (laneValueSubstitution count)
      (laneValueSubstitution_measurable environment currentType count).pure
      (laneValueSubstitution_measurable environment currentType count).measurable)
    (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal)
      (ValueMeasurable.tensorIndex
        (ValueMeasurable.var (FirstOrderContext.cons (.index [count])
          (FirstOrderContext.cons (populationType count currentType) environment)) (.tail .head))
        (ValueMeasurable.var _ .head)))))

/-- Mapping every lane is problib's deterministic `lanewise` step. -/
@[trust_claim] theorem lanewise_apply (count : Nat)
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (input : Env base context) :
    sectionAt ⟦lanewiseInterpretation environment currentType nextType count map⟧ input =
      Kernel.deterministic (lanewise (mapAt environment currentType nextType map input))
        (lanewise_measurable (mapAt_measurable environment currentType nextType map input)) := by
  apply Kernel.ext
  intro draws
  refine (sectionAt_apply _ input draws).trans ?_
  refine congrArg (Measure.dirac _) (funext fun index => ?_)
  change ((map.value.subst (laneValueSubstitution count)).eval base _ (index, draws, input),
      (draws index).2) = (map.value.eval base map.evidence.pure ((draws index).1, input),
      (draws index).2)
  rw [eval_subst_pure map.evidence.pure (laneValueSubstitution count)
    (laneValueSubstitution_measurable environment currentType count).pure,
    laneValueSubstitution_eval]

/-- Mapping every lane is problib's deterministic `lanewise` step, at any
first-order interpretation of the mapped program. The map is a pure value the
caller supplies with its evidence, and `lanewise_apply` reads it. -/
@[trust_claim] theorem lanewise_kernel (count : Nat)
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (mapped : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) (lanewiseProgram count map.value))
    (input : Env base context) :
    sectionAt mapped.kernel input =
      Kernel.deterministic (lanewise (mapAt environment currentType nextType map input))
        (lanewise_measurable (mapAt_measurable environment currentType nextType map input)) :=
  (congrArg (fun kernel : Kernel _ _ => sectionAt kernel input)
    (HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation
      (lanewiseInterpretation environment currentType nextType count map))).trans
    (lanewise_apply environment currentType nextType count map input)

/-- Binding a population into the lanewise map pushes the population's kernel
forward along the map, at any first-order interpretations of the bound program
and of the population. -/
@[trust_claim] theorem lanewise_bind_kernel (count : Nat)
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    {program : context ⊢ Prob (populationTy count current)}
    (delivered : HigherOrder.FirstOrderInterpretation environment
      (populationType count nextType) (.bind program (lanewiseProgram count map.value)))
    (population : HigherOrder.FirstOrderInterpretation environment
      (populationType count currentType) program)
    (input : Env base context) :
    delivered.kernel input = (population.kernel input).map
      (lanewise (mapAt environment currentType nextType map input))
      (lanewise_measurable (mapAt_measurable environment currentType nextType map input)) := by
  refine (HigherOrder.FirstOrderInterpretation.kernel_bind_apply
    (populationType count currentType) delivered input).trans ?_
  refine (congrArg (Measure.bind _) (lanewise_kernel environment currentType nextType count map
    ⟨And.right delivered.interpretable⟩ input)).trans ?_
  exact Measure.bind_deterministic _ _ _

/-- The mapped population is first-order interpretable when the population is.
The map's reading comes from the caller's evidence for the pure value. -/
@[trust_claim] theorem lanewiseBoundFirstOrder (count : Nat)
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    {program : context ⊢ Prob (populationTy count current)}
    (population : HigherOrder.FirstOrderInterpretation environment
      (populationType count currentType) program) :
    HigherOrder.FirstOrderInterpretation environment (populationType count nextType)
      (.bind program (lanewiseProgram count map.value)) :=
  population.bind (.ofInterpretation
    (lanewiseInterpretation environment currentType nextType count map))

/-- The mapped population read first-order from the population's reading has
the population's kernel pushed forward along the map. -/
@[trust_claim] theorem lanewise_delivers (count : Nat)
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    {program : context ⊢ Prob (populationTy count current)}
    (population : HigherOrder.FirstOrderInterpretation environment
      (populationType count currentType) program)
    (input : Env base context) :
    (lanewiseBoundFirstOrder environment currentType nextType count map population).kernel
        input = (population.kernel input).map
      (lanewise (mapAt environment currentType nextType map input))
      (lanewise_measurable (mapAt_measurable environment currentType nextType map input)) :=
  lanewise_bind_kernel environment currentType nextType count map _ population input

/-- A population step run after replicated draws carries the draws' invariant
to the step's target at one input, at any first-order interpretations of the
bound program, the sampler and the step. The step's own law is the hypothesis:
its section at the input is invariant from the first target to the second. -/
@[trust_claim] theorem replicate_step_invariant_kernel (count : Nat) [NeZero count]
    {draw : context ⊢ Prob (current × ℝ≥0)}
    {step : (context, populationTy count current) ⊢ Prob (populationTy count next)}
    (delivered : HigherOrder.FirstOrderInterpretation environment
      (populationType count nextType) (.bind (replicateProgram count draw) step))
    (sampler : HigherOrder.FirstOrderInterpretation environment (.product currentType .nnreal)
      draw)
    (stepMeaning : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) step)
    {first : Measure currentType.space} {second : Measure nextType.space}
    {input : Env base context}
    (properlyWeighted : ProperlyWeighted first (sampler.kernel input))
    (invariant : StepInvariant (churchLanes count) (churchLanes count) first second
      (sectionAt stepMeaning.kernel input)) :
    EmpiricalInvariant (churchLanes count) second (delivered.kernel input) := by
  have moved := invariant _
    (replicate_invariant_kernel count (drawsFirstOrder count sampler) sampler properlyWeighted)
  exact (congrArg (EmpiricalInvariant (churchLanes count) second)
    (HigherOrder.FirstOrderInterpretation.kernel_bind_apply (populationType count currentType)
      delivered input)).mpr moved

/-- The draws bound to a step, read first-order from the sampler's reading and
the step's, are invariant for the step's target at an input where the sampler
is properly weighted and the step is invariant. -/
@[trust_claim] theorem replicate_step_delivers (count : Nat) [NeZero count]
    {draw : context ⊢ Prob (current × ℝ≥0)}
    {step : (context, populationTy count current) ⊢ Prob (populationTy count next)}
    (sampler : HigherOrder.FirstOrderInterpretation environment (.product currentType .nnreal)
      draw)
    (stepMeaning : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) step)
    {first : Measure currentType.space} {second : Measure nextType.space}
    {input : Env base context}
    (properlyWeighted : ProperlyWeighted first (sampler.kernel input))
    (invariant : StepInvariant (churchLanes count) (churchLanes count) first second
      (sectionAt stepMeaning.kernel input)) :
    EmpiricalInvariant (churchLanes count) second
      ((HigherOrder.FirstOrderInterpretation.bind (drawsFirstOrder count sampler)
        stepMeaning).kernel input) :=
  replicate_step_invariant_kernel environment currentType nextType count _ sampler stepMeaning
    properlyWeighted invariant

/-! #### Composing population steps -/

/-- Run one population step, then another. The second reads the first's
population at its head and the caller's environment behind it. -/
@[trust_claim] def thenProgram {middle final : Ty} (first : (context, current) ⊢ Prob middle)
    (second : (context, middle) ⊢ Prob final) : (context, current) ⊢ Prob final :=
  .bind first (second.rename (Renaming.lift (Renaming.weaken current)))

@[trust_claim] noncomputable def thenInterpretation {middle final : Ty} {middleType : FirstOrder middle}
    {finalType : FirstOrder final} {first : (context, current) ⊢ Prob middle}
    {second : (context, middle) ⊢ Prob final}
    (firstMeaning : Interpretation (FirstOrderContext.cons currentType environment) middleType
      first)
    (secondMeaning : Interpretation (FirstOrderContext.cons middleType environment) finalType
      second) :
    Interpretation (FirstOrderContext.cons currentType environment) finalType
      (thenProgram first second) :=
  firstMeaning.bind (secondMeaning.rename
    (FirstOrderContext.cons middleType (FirstOrderContext.cons currentType environment))
    (Renaming.lift (Renaming.weaken current)))

/-- Composed steps at one environment compose their sections. -/
@[trust_claim] theorem then_apply {middle final : Ty} {middleType : FirstOrder middle}
    {finalType : FirstOrder final} {first : (context, current) ⊢ Prob middle}
    {second : (context, middle) ⊢ Prob final}
    (firstMeaning : Interpretation (FirstOrderContext.cons currentType environment) middleType
      first)
    (secondMeaning : Interpretation (FirstOrderContext.cons middleType environment) finalType
      second)
    (input : Env base context) :
    sectionAt ⟦thenInterpretation environment currentType firstMeaning secondMeaning⟧ input =
      (sectionAt ⟦firstMeaning⟧ input).comp (sectionAt ⟦secondMeaning⟧ input) := by
  apply Kernel.ext
  intro value
  refine (sectionAt_apply _ input value).trans ?_
  refine (Meaning.bind_apply firstMeaning.meaning (secondMeaning.rename
    (FirstOrderContext.cons middleType (FirstOrderContext.cons currentType environment))
    (Renaming.lift (Renaming.weaken current))).meaning (value, input)).trans ?_
  rw [Kernel.comp_apply]
  congr 1
  apply Kernel.ext
  intro middle
  refine (Kernel.precomp_apply _ _ _ middle).trans ?_
  refine (congrArg (fun environmentValue => ⟦secondMeaning⟧ environmentValue)
    ((Renaming.eval_lift base (Renaming.weaken (context := context) current) middle
        (value, input)).trans
      (congrArg _ (Renaming.eval_weaken base value input)))).trans ?_
  exact (sectionAt_apply _ input middle).symm

/-! #### SMCP3 -/

variable {auxiliary reverse : Ty} (auxiliaryType : FirstOrder auxiliary)
  (reverseType : FirstOrder reverse)

/-- The SMCP3 proposal on the extended space: draw the forward auxiliary, then
transform the value and the auxiliary. -/
@[trust_claim] def smcp3ProposalProgram (forward : (context, current) ⊢ Prob auxiliary)
    (transform : (context, current, auxiliary) ⊢ next × reverse) :
    (context, current) ⊢ Prob (next × reverse) :=
  .bind forward (.ret transform)

/-- The SMCP3 increment: the extended density at the transformed point. It does
not read the lane's value. -/
@[implicit_reducible, trust_claim] def smcp3Increment (density : (context, next × reverse) ⊢ ℝ≥0) :
    (context, current, next × reverse) ⊢ ℝ≥0 :=
  density.rename (Renaming.lift (Renaming.weaken current))

/-- One SMCP3 stage over the population: propagate to the extended point with
the density as the increment, then forget the reverse auxiliary. -/
@[trust_claim] def smcp3Program (count : Nat) (forward : (context, current) ⊢ Prob auxiliary)
    (transform : (context, current, auxiliary) ⊢ next × reverse)
    (density : (context, next × reverse) ⊢ ℝ≥0) :
    (context, populationTy count current) ⊢ Prob (populationTy count next) :=
  thenProgram (propagateProgram count (smcp3ProposalProgram forward transform)
      (smcp3Increment density))
    (lanewiseProgram count (.fst (.var .head)))

/-- The transform read at one environment. -/
@[trust_claim] noncomputable def transformAt
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (input : Env base context) :
    current.denote base × auxiliary.denote base → next.denote base × reverse.denote base :=
  fun pair => transform.eval (pair.2, pair.1, input)

@[trust_claim] theorem transformAt_measurable
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (input : Env base context) :
    MeasurableMap (Space.product currentType.space auxiliaryType.space)
      (Space.product nextType.space reverseType.space) (transformAt environment currentType
        nextType auxiliaryType reverseType transform input) :=
  MeasurableMap.comp transform.evidence.measurable
    (Space.pair_measurable (Space.second_measurable _ _)
      (Space.pair_measurable (Space.first_measurable _ _)
        (MeasurableMap.constant _ environment.space input)))

/-- The extended density read at one environment. -/
@[trust_claim] noncomputable def densityAt
    (density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      .nnreal) (input : Env base context) :
    next.denote base × reverse.denote base → NNReal :=
  fun pair => density.eval (pair, input)

@[trust_claim] theorem densityAt_measurable
    (density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      .nnreal) (input : Env base context) :
    MeasurableMap (Space.product nextType.space reverseType.space) weightSpace
      (densityAt environment nextType reverseType density input) :=
  MeasurableMap.comp density.evidence.measurable
    (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ environment.space input))

/-- The SMCP3 proposal's interpretation: the forward draw, then the transform. -/
@[trust_claim] noncomputable def smcp3ProposalInterpretation
    {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning :
      Interpretation (FirstOrderContext.cons currentType environment) auxiliaryType forward)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType)) :
    Interpretation (FirstOrderContext.cons currentType environment) (.product nextType reverseType)
      (smcp3ProposalProgram forward transform.value) :=
  forwardMeaning.bind (Interpretation.ret transform.value transform.evidence.measurable)

/-- The SMCP3 increment, with the density's evidence renamed beneath the lane's
value. -/
@[implicit_reducible, trust_claim] noncomputable def smcp3IncrementValue
    (density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      .nnreal) :
    ChurchValue (FirstOrderContext.cons (.product nextType reverseType)
      (FirstOrderContext.cons currentType environment)) .nnreal :=
  ⟨smcp3Increment density.value,
    ⟨(density.value.admitted_rename (Renaming.lift (Renaming.weaken current))).trans
        density.evidence.pure,
      ValueMeasurable.rename density.evidence.measurable _
        (Renaming.lift (Renaming.weaken current))⟩⟩

/-- Forget the reverse auxiliary. -/
@[trust_claim] noncomputable def forgetReverse :
    ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment) nextType :=
  ⟨.fst (.var .head),
    ⟨by
        change Phrase.admitted _ = true
        simp [Phrase.admitted, Ty.total, nextType.total, reverseType.total],
      ValueMeasurable.fst (rightType := reverseType) (ValueMeasurable.var
        (FirstOrderContext.cons (.product nextType reverseType) environment) .head)⟩⟩

/-- The SMCP3 proposal at one environment is problib's. -/
@[trust_claim] theorem smcp3ProposalInterpretation_section {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning :
      Interpretation (FirstOrderContext.cons currentType environment) auxiliaryType forward)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (input : Env base context) :
    sectionAt ⟦smcp3ProposalInterpretation environment currentType nextType auxiliaryType
        reverseType forwardMeaning transform⟧ input =
      smcp3Proposal (sectionAt ⟦forwardMeaning⟧ input)
        (sectionAtFinite forwardMeaning.meaning.sfinite input)
        (transformAt environment currentType nextType auxiliaryType reverseType transform input)
        (transformAt_measurable environment currentType nextType auxiliaryType reverseType
          transform input) := by
  apply Kernel.ext
  intro value
  refine (sectionAt_apply _ input value).trans ?_
  refine (Interpretation.bind_ret_apply forwardMeaning transform.value
    transform.evidence.measurable (value, input)).trans ?_
  rw [Problib.Inference.smcp3Proposal_apply]
  exact map_congr_fun _ _ _ _ (sectionAt_apply _ input value).symm fun _ => rfl

/-- The SMCP3 increment reads the density at the proposed point. -/
@[trust_claim] theorem smcp3_increment_eval
    (density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      .nnreal) (input : Env base context) :
    incrementAt environment currentType (.product nextType reverseType)
        (smcp3IncrementValue environment currentType nextType reverseType density) input =
      fun pair => densityAt environment nextType reverseType density input pair.2 := by
  funext pair
  change (density.value.rename (Renaming.lift (Renaming.weaken current))).eval base _
      (pair.2, pair.1, input) = density.value.eval base density.evidence.pure (pair.2, input)
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [Renaming.eval_lift, Renaming.eval_weaken]

@[trust_claim] noncomputable def smcp3Interpretation (count : Nat) {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning :
      Interpretation (FirstOrderContext.cons currentType environment) auxiliaryType forward)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      .nnreal) :
    Interpretation (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) (smcp3Program count forward transform.value density.value) :=
  thenInterpretation environment (populationType count currentType)
    (middleType := populationType count (.product nextType reverseType))
    (finalType := populationType count nextType)
    (laneInterpretation environment currentType (.product nextType reverseType) count
      (propagateLaneInterpretation environment currentType (.product nextType reverseType)
        (smcp3ProposalInterpretation environment currentType nextType auxiliaryType reverseType
          forwardMeaning transform)
        (smcp3IncrementValue environment currentType nextType reverseType density)))
    (lanewiseInterpretation environment (.product nextType reverseType) nextType count
      (forgetReverse environment nextType reverseType))

/-- An SMCP3 stage at one environment is its propagation, then the lanewise
first projection. -/
@[trust_claim] theorem smcp3_apply (count : Nat) {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning :
      Interpretation (FirstOrderContext.cons currentType environment) auxiliaryType forward)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      .nnreal) (input : Env base context) :
    sectionAt ⟦smcp3Interpretation environment currentType nextType auxiliaryType reverseType
        count forwardMeaning transform density⟧ input =
      (sectionAt ⟦laneInterpretation environment currentType (.product nextType reverseType) count
          (propagateLaneInterpretation environment currentType (.product nextType reverseType)
            (smcp3ProposalInterpretation environment currentType nextType auxiliaryType
              reverseType forwardMeaning transform)
            (smcp3IncrementValue environment currentType nextType reverseType density))⟧
          input).comp
        (Kernel.deterministic (lanewise (mapAt environment (.product nextType reverseType) nextType
            (forgetReverse environment nextType reverseType) input))
          (lanewise_measurable (mapAt_measurable environment (.product nextType reverseType)
            nextType (forgetReverse environment nextType reverseType) input))) :=
  (then_apply environment (populationType count currentType)
    (middleType := populationType count (.product nextType reverseType))
    (finalType := populationType count nextType) _ _ input).trans
    (congrArg (Kernel.comp _) (lanewise_apply environment (.product nextType reverseType) nextType
      count (forgetReverse environment nextType reverseType) input))

/-- An SMCP3 stage whose extended target is the density times the pushed-forward
proposal keeps the population invariant from the source target to the next
target. This is the one place an SMCP3 stage's `StepInvariant` is proved: a
caller supplies the density answer at the environment. -/
@[trust_claim] theorem smcp3_step_invariant (count : Nat) [NeZero count]
    {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning :
      Interpretation (FirstOrderContext.cons currentType environment) auxiliaryType forward)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      .nnreal)
    (input : Env base context) {sourceTarget : Measure currentType.space}
    {nextTarget : Measure nextType.space} {backward : Kernel nextType.space reverseType.space}
    (backwardMarkov : ∀ value, Measure.IsProbability (backward value))
    (backwardFinite : Kernel.IsSFinite backward)
    (answer : nextTarget.semiproduct backward backwardFinite =
      ((sourceTarget.semiproduct (sectionAt ⟦forwardMeaning⟧ input)
          (sectionAtFinite forwardMeaning.meaning.sfinite input)).map
        (transformAt environment currentType nextType auxiliaryType reverseType transform input)
          (transformAt_measurable environment currentType nextType auxiliaryType reverseType
          transform input)).withDensity
        (fun pair => ENNReal.finite (densityAt environment nextType reverseType density input
          pair))) :
    StepInvariant (churchLanes count) (churchLanes count) sourceTarget nextTarget
      (sectionAt ⟦smcp3Interpretation environment currentType nextType auxiliaryType reverseType
        count forwardMeaning transform density⟧ input) := by
  refine (congrArg (StepInvariant (churchLanes count) (churchLanes count) sourceTarget nextTarget)
    (smcp3_apply environment currentType nextType auxiliaryType reverseType count forwardMeaning
      transform density input)).mpr ?_
  exact step_invariant_of_smcp3 backwardMarkov (sectionAtFinite forwardMeaning.meaning.sfinite
    input)
    backwardFinite
    (transformAt_measurable environment currentType nextType auxiliaryType reverseType transform
      input)
    (densityAt_measurable environment nextType reverseType density input) answer
    (lane_markov environment currentType (.product nextType reverseType) count _ input)
    (laneMarginals_congr
      (lane_marginals environment currentType (.product nextType reverseType) count
        (propagateLaneInterpretation environment currentType (.product nextType reverseType)
          (smcp3ProposalInterpretation environment currentType nextType auxiliaryType reverseType
            forwardMeaning transform)
          (smcp3IncrementValue environment currentType nextType reverseType density)) input)
      ((propagate_lane_apply environment currentType (.product nextType reverseType) _ _
          input).trans
        (reweight_increment_congr
          (smcp3ProposalInterpretation_section environment currentType nextType auxiliaryType
            reverseType forwardMeaning transform input)
          (smcp3_increment_eval environment currentType nextType reverseType density input))))

end Lanes

/-! ### Resampling

The ancestor of every child is drawn from the categorical law of the parent
weights. The draw is `normalize (superpose i. score s_i; ret i)`, where the
score `s_i` is the weight `w_i` when the total `W` is positive and one when it
is zero. The superposition's mass is then `W` or the lane count, so the draw is
normalizable at every population: categorical at positive `W`, and uniform over
the lanes at `W = 0`. At `W = 0` a `sumCases` on `0 < W` returns the identity
parents instead, which is the declared zero-weight policy, so the uniform draw
is never reached there. Each child takes its ancestor's value at the mean
weight `W/N`. -/

section Resampling

variable (count : Nat)

/-- The weights of the population at the head, as a tensor. -/
@[trust_claim] def weightsValue : (context, populationTy count ty) ⊢ ℝ≥0^[count] :=
  .tabulate (.snd (.tensorIndex (.var (.tail .head)) (.var .head)))

/-- The total weight `W = Σ_i w_i`. -/
@[trust_claim] def totalWeightValue : (context, populationTy count ty) ⊢ ℝ≥0 :=
  .reduce .sum .nnreal (weightsValue count)

/-- The mean weight `W/N`. -/
@[trust_claim] def meanWeightValue : (context, populationTy count ty) ⊢ ℝ≥0 :=
  Val.mean .nnreal (weightsValue count)

/-- `inr ()` when the total weight is positive, and `inl ()` when it is zero. -/
@[trust_claim] def positiveTotalValue : (context, populationTy count ty) ⊢ Option Unit :=
  .ite (.realLt (.real 0) (.nnrealToReal (totalWeightValue count))) (.inr .unit) (.inl .unit)

/-- Every child takes its ancestor's value at the mean weight. The context is
the ancestors, then the population. -/
@[trust_claim] def gatherValue :
    (context, populationTy count ty, Fin [count]^[count]) ⊢ populationTy count ty :=
  .tabulate (.pair
    (.fst (.tensorIndex (.var (.tail (.tail .head))) (.tensorIndex (.var (.tail .head)) (.var
      .head))))
    ((meanWeightValue count).rename
      (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
        (Renaming.weaken (.index [count])))))

variable [NeZero count]

/-- One child's ancestor: the `categorical` primitive at the parent weights.
At zero total weight the draw is uniform over the lanes, and
`ancestorsProgram`'s guard never reaches it. The context is the child's index,
then the population. -/
@[trust_claim] def ancestorDraw :
    (context, populationTy count ty, Fin [count]) ⊢ Prob (Fin [count]) :=
  Code.categorical ((weightsValue count).rename (Renaming.weaken (.index [count])))

/-- Every child's ancestor. At zero total weight the parents are the identity.
Both branches bind the unit payload of the guard. -/
@[trust_claim] def ancestorsProgram :
    (context, populationTy count ty) ⊢ Prob (Fin [count]^[count]) :=
  .sumCases (positiveTotalValue count)
    (.ret (.tabulate (.var .head)))
    (.vmap (.tabulate (.var .head))
      ((ancestorDraw count).rename (Renaming.lift (Renaming.weaken .unit))))

/-- Resampling: draw the ancestors, then gather. -/
@[trust_claim] def resampleProgram :
    (context, populationTy count ty) ⊢ Prob (populationTy count ty) :=
  .bind (ancestorsProgram count) (.ret (gatherValue count))

/-- The population's weights, as a measurable tensor. -/
@[trust_claim] noncomputable def weightsEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment)
      (.tensor [count] .nnreal) (weightsValue count) :=
  ⟨_, ValueMeasurable.tabulate (ValueMeasurable.snd (leftType := result) (rightType := .nnreal)
    (ValueMeasurable.tensorIndex
      (ValueMeasurable.var (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count result) environment)) (.tail .head))
      (ValueMeasurable.var _ .head)))⟩

/-- The guard on a positive total weight. -/
@[trust_claim] noncomputable def positiveTotalEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment)
      (.sum .unit .unit) (positiveTotalValue count) :=
  ⟨_, ValueMeasurable.ite (result := .sum .unit .unit)
    (ValueMeasurable.realLt
      (ValueMeasurable.real (FirstOrderContext.cons (populationType count result) environment) 0)
      (ValueMeasurable.nnrealToReal (ValueMeasurable.reduce (elementType := .nnreal) .sum .nnreal
        (weightsEvidence count environment result).measurable)))
    (ValueMeasurable.inr (rightType := .unit) .unit
      (ValueMeasurable.unit (FirstOrderContext.cons (populationType count result) environment)))
    (ValueMeasurable.inl (leftType := .unit) .unit
      (ValueMeasurable.unit (FirstOrderContext.cons (populationType count result) environment)))⟩

/-- The mean weight, as a measurable value. -/
@[trust_claim] noncomputable def meanWeightEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment) .nnreal
      (meanWeightValue count) :=
  ⟨_, ValueMeasurable.nnrealMul
    (ValueMeasurable.nnrat (FirstOrderContext.cons (populationType count result) environment) _)
    (ValueMeasurable.reduce (elementType := .nnreal) .sum .nnreal
      (weightsEvidence count environment result).measurable)⟩

/-- A superposition's terms over an enumerated index sum to the finite sum over
a list that enumerates the index. -/
@[trust_claim] theorem sum_decode_eq_listSum {ι γ : Type} {space : Space γ} (enumeration : Enumeration ι)
    {list : List ι} (finite : Problib.FiniteEnumeration list) (measures : ι → Measure space)
    (terms : Nat → Measure space)
    (decoded : ∀ position value, enumeration.decode position = some value →
      terms position = measures value)
    (refused : ∀ position, enumeration.decode position = none →
      terms position = Measure.zero space) :
    Measure.sum terms = Measure.listSum (list.map measures) := by
  classical
  apply Measure.ext
  intro region regionMeasurable
  rw [Measure.sum_apply _ regionMeasurable, Measure.listSum_apply _ regionMeasurable]
  have restricted : ∀ sublist : List ι, sublist.Nodup →
      ENNReal.tsum (fun position => (enumeration.decode position).elim ENNReal.zero
        fun value => if value ∈ sublist then measures value region else ENNReal.zero) =
        ENNReal.additiveLaws.listSum ((sublist.map measures).map fun measure => measure
          region) := by
    intro sublist
    induction sublist with
    | nil =>
        intro _
        refine (ENNReal.tsum_congr fun position => ?_).trans ENNReal.tsum_zero
        cases enumeration.decode position with
        | none => rfl
        | some value => exact ite_eq_right (t := measures value region) (List.not_mem_nil (a := value))
    | cons head tail induction =>
        intro nodup
        have fresh : head ∉ tail := (List.nodup_cons.mp nodup).1
        have split : ∀ position, (enumeration.decode position).elim ENNReal.zero
            (fun value => if value ∈ head :: tail then measures value region else ENNReal.zero) =
            ENNReal.add (ENNReal.single (enumeration.encode head) (measures head region) position)
              ((enumeration.decode position).elim ENNReal.zero
                fun value => if value ∈ tail then measures value region else ENNReal.zero) := by
          intro position
          cases selected : enumeration.decode position with
          | none =>
              have away : position ≠ enumeration.encode head := by
                intro equal
                rw [equal, enumeration.decode_encode] at selected
                cases selected
              simp only [Option.elim, ENNReal.single, ite_eq_right away, ENNReal.add_zero]
          | some value =>
              have encoded := enumeration.encode_decode position value selected
              by_cases same : value = head
              · subst same
                simp only [Option.elim, ENNReal.single, ← encoded, ite_eq_left (List.mem_cons_self),
                  ite_eq_right fresh, ENNReal.add_zero]
                exact (ite_eq_left trivial).symm
              · have away : position ≠ enumeration.encode head := by
                  intro equal
                  rw [equal, enumeration.decode_encode] at selected
                  exact same (Option.some.inj selected).symm
                simp only [Option.elim, ENNReal.single, ite_eq_right away, ENNReal.zero_add,
                  List.mem_cons, same, false_or]
        rw [ENNReal.tsum_congr split, ENNReal.tsum_add, ENNReal.tsum_single,
          induction (List.nodup_cons.mp nodup).2]
        rfl
  refine (ENNReal.tsum_congr fun position => ?_).trans (restricted list finite.nodup)
  cases selected : enumeration.decode position with
  | none => rw [refused position selected]; exact Measure.zero_apply region
  | some value =>
      rw [decoded position value selected]
      exact (ite_eq_left (finite.complete value)).symm

/-- Scaling a finite sum of measures scales each term. -/
@[trust_claim] theorem smul_listSum {γ : Type} {space : Space γ} (factor : ENNReal) :
    (measures : List (Measure space)) →
      Measure.smul factor (Measure.listSum measures) =
        Measure.listSum (measures.map (Measure.smul factor))
  | [] => by
      apply Measure.ext
      intro region regionMeasurable
      rw [Measure.smul_apply_measurable _ _ regionMeasurable]
      change ENNReal.mul factor (Measure.zero space region) = Measure.zero space region
      rw [Measure.zero_apply, ENNReal.mul_zero]
  | measure :: measures => by
      rw [Measure.listSum, Measure.smul_add, smul_listSum factor measures]
      rfl

/-- Pushing a finite sum of measures forward pushes each term. -/
@[trust_claim] theorem map_listSum {γ δ : Type} {space : Space γ} {target : Space δ} (function : γ → δ)
    (measurable : MeasurableMap space target function) :
    (measures : List (Measure space)) →
      (Measure.listSum measures).map function measurable =
        Measure.listSum (measures.map fun measure => measure.map function measurable)
  | [] => Measure.map_zero function measurable
  | measure :: measures => by
      rw [Measure.listSum, Measure.map_add, map_listSum function measurable measures]
      rfl

/-- A normalizable measure that a factor scales to mass one normalizes to that
scaling. -/
@[trust_claim] theorem normalize_eq_smul {γ : Type} {space : Space γ} (measure : Measure space)
    (defined : Measure.IsNormalizable measure) (factor : NNReal)
    (unit : ENNReal.mul (ENNReal.finite factor) (measure Set.univ) = ENNReal.one) :
    Measure.normalize measure defined = Measure.smul (ENNReal.finite factor) measure := by
  obtain ⟨mass, total⟩ := ENNReal.exists_finite_of_finite defined.finite.univ_finite
  rw [Measure.normalize_eq_of_total_eq measure defined total]
  have nonzero : mass ≠ NNReal.zero := fun zero => defined.nonzero (by rw [total, zero]; rfl)
  rw [total, ENNReal.finite_mul_finite] at unit
  have scaled : NNReal.mul factor mass = NNReal.one := ENNReal.finite_injective unit
  have inverse : NNReal.div NNReal.one mass = factor :=
    NNReal.mul_right_cancel nonzero ((NNReal.div_mul_cancel _ nonzero).trans scaled.symm)
  rw [inverse]

/-- The Church sum over a population's lanes is problib's lane sum. -/
@[trust_claim] theorem nnrealReduce_sum (values : Shape.Index [count] → NNReal) :
    base.nnrealReduce (shape := [count]) .sum values =
      NNReal.additiveLaws.listSum ((churchLanes count).list.map values) :=
  Shape.fold_eq_listSum NNReal.additiveLaws values

/-- The reciprocal count of the lanes is problib's share. -/
@[trust_claim] theorem reciprocalCount_share :
    NNReal.ofRat (Shape.reciprocalCount [count]).val (Shape.reciprocalCount [count]).nonnegative =
      (churchLanes count).share := by
  unfold Lanes.share
  congr 1
  change Rat.divInt 1 ((Shape.enumerate [count]).length : Int) =
    (((Shape.enumerate [count]).length : Nat) : Rat)⁻¹
  rw [Rat.divInt_eq_div, Rat.intCast_one, Rat.intCast_natCast, Rat.div_def, Rat.one_mul]

/-- The total weight the Church value computes is problib's. -/
@[trust_claim] theorem totalWeight_eval (pure : Pure (totalWeightValue (ty := ty) (context := context) count))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    (totalWeightValue count).eval base pure (draws, input) = totalWeight (churchLanes count) draws
      :=
  nnrealReduce_sum count _

/-- The mean weight the Church value computes is problib's. -/
@[trust_claim] theorem meanWeight_eval (pure : Pure (meanWeightValue (ty := ty) (context := context) count))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    (meanWeightValue count).eval base pure (draws, input) = meanWeight (churchLanes count) draws :=
      by
  change NNReal.mul (NNReal.ofRat (Shape.reciprocalCount [count]).val
      (Shape.reciprocalCount [count]).nonnegative)
      (base.nnrealReduce .sum fun index => (draws index).2) =
    NNReal.mul (churchLanes count).share
      (NNReal.additiveLaws.listSum ((churchLanes count).list.map fun index => (draws index).2))
  rw [nnrealReduce_sum, reciprocalCount_share]

/-- The comparison `0 < W` is false at zero total weight. -/
@[trust_claim] theorem positiveTotal_test_zero (draws : Shape.Index [count] → ty.denote base × NNReal)
    (zero : totalWeight (churchLanes count) draws = NNReal.zero) :
    base.realLt (base.realLiteral 0)
      (base.nnrealToReal (totalWeight (churchLanes count) draws)) = false := by
  show boolIndicator (fun value => Dedekind.lt value
    (NNReal.toReal (totalWeight (churchLanes count) draws))) (Dedekind.selection.ofRat 0) = false
  simp only [boolIndicator, decide_eq_false_iff_not]
  rw [zero, NNReal.toReal_zero, Dedekind.ofRat_zero]
  exact Dedekind.lt_irrefl _

/-- The comparison `0 < W` is true at positive total weight. -/
@[trust_claim] theorem positiveTotal_test_positive (draws : Shape.Index [count] → ty.denote base × NNReal)
    (positive : totalWeight (churchLanes count) draws ≠ NNReal.zero) :
    base.realLt (base.realLiteral 0)
      (base.nnrealToReal (totalWeight (churchLanes count) draws)) = true := by
  show boolIndicator (fun value => Dedekind.lt value
    (NNReal.toReal (totalWeight (churchLanes count) draws))) (Dedekind.selection.ofRat 0) = true
  simp only [boolIndicator, decide_eq_true_eq]
  rw [Dedekind.ofRat_zero, ← NNReal.toReal_zero]
  exact (NNReal.zero_lt_iff_ne_zero _).mpr positive

/-- At zero total weight the guard selects the identity parents. -/
@[trust_claim] theorem positiveTotal_eval_zero
    (pure : Pure (positiveTotalValue (ty := ty) (context := context) count))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context)
    (zero : totalWeight (churchLanes count) draws = NNReal.zero) :
    (positiveTotalValue count).eval base pure (draws, input) = Sum.inl () := by
  unfold positiveTotalValue
  simp only [Phrase.eval, BinaryOp.eval, UnaryOp.eval]
  rw [totalWeight_eval count, positiveTotal_test_zero count draws zero]

/-- At positive total weight the guard selects the categorical draw. -/
@[trust_claim] theorem positiveTotal_eval_positive
    (pure : Pure (positiveTotalValue (ty := ty) (context := context) count))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context)
    (positive : totalWeight (churchLanes count) draws ≠ NNReal.zero) :
    (positiveTotalValue count).eval base pure (draws, input) = Sum.inr () := by
  unfold positiveTotalValue
  simp only [Phrase.eval, BinaryOp.eval, UnaryOp.eval]
  rw [totalWeight_eval count, positiveTotal_test_positive count draws positive]

omit [NeZero count] in
/-- The weights the Church value reads are the population's. -/
@[trust_claim] theorem weights_eval (pure : Pure (weightsValue (ty := ty) (context := context) count))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    (weightsValue count).eval base pure (draws, input) = fun lane => (draws lane).2 :=
  rfl

/-- One child's ancestor draw: the categorical primitive at the population's
weights. -/
@[trust_claim] noncomputable def ancestorDrawInterpretation (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    Interpretation (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count result) environment))
      (.index [count]) (ancestorDraw count) :=
  Interpretation.categorical count _ _
    (ValueMeasurable.rename (weightsEvidence count environment result).measurable
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count result) environment))
      (Renaming.weaken (.index [count])))

/-- One child's ancestor draw is the lane draw at the parent weights: the
categorical law of the weights, and uniform at total weight zero. -/
@[trust_claim] theorem ancestorDraw_law (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) (child : Shape.Index [count]) :
    ⟦ancestorDrawInterpretation count environment result⟧ (child, draws, input) =
      laneDraw count fun lane => (draws lane).2 := by
  change laneDraw count (((weightsValue (ty := ty) (context := context) count).rename
    (Renaming.weaken (.index [count]))).eval base _ (child, draws, input)) = _
  rw [Phrase.eval_rename]
  rfl

/-- The ancestors' interpretation. -/
@[trust_claim] noncomputable def ancestorsInterpretation (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    Interpretation (FirstOrderContext.cons (populationType count result) environment)
      (.tensor [count] (.index [count])) (ancestorsProgram count) :=
  let guarded := FirstOrderContext.cons .unit
    (FirstOrderContext.cons (populationType count result) environment)
  let renamed := (ancestorDrawInterpretation count environment result).rename
    (FirstOrderContext.cons (.index [count]) guarded) (Renaming.lift (Renaming.weaken .unit))
  Interpretation.sumCases .unit .unit _ (positiveTotalEvidence count environment result).measurable
    (Interpretation.ret _ (index_tensor_measurable (environment := guarded) count))
    ⟨Meaning.vmap (.index [count]) (.tabulate (.var .head))
        (index_tensor_measurable (environment := guarded) count) renamed.meaning,
      Derivation.vmap (.index [count]) (index_tensor_measurable (environment := guarded) count)
        renamed.derivation⟩

/-- The gather, as a measurable value: each child takes its ancestor's value at
the mean weight. -/
@[trust_claim] noncomputable def gatherEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (.tensor [count] (.index [count]))
        (FirstOrderContext.cons (populationType count result) environment))
      (populationType count result) (gatherValue count) :=
  let childEnvironment := FirstOrderContext.cons (.index [count])
    (FirstOrderContext.cons (.tensor [count] (.index [count]))
      (FirstOrderContext.cons (populationType count result) environment))
  ⟨_, ValueMeasurable.tabulate (ValueMeasurable.pair
    (ValueMeasurable.fst (leftType := result) (rightType := .nnreal)
      (ValueMeasurable.tensorIndex (elementType := .product result .nnreal)
        (ValueMeasurable.var childEnvironment (.tail (.tail .head)))
        (ValueMeasurable.tensorIndex (elementType := .index [count])
          (ValueMeasurable.var childEnvironment (.tail .head))
          (ValueMeasurable.var childEnvironment .head))))
    (ValueMeasurable.rename (meanWeightEvidence count environment result).measurable
      childEnvironment
      (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
        (Renaming.weaken (.index [count])))))⟩

/-- The resampler's interpretation. -/
@[trust_claim] noncomputable def resampleInterpretation (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    Interpretation (FirstOrderContext.cons (populationType count result) environment)
      (populationType count result) (resampleProgram count) :=
  (ancestorsInterpretation count environment result).bind
    (Interpretation.ret _ (gatherEvidence count environment result).measurable)

/-- The ancestor kernel at one environment. -/
@[implicit_reducible, trust_claim] noncomputable def ancestorKernel (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context) :
    Kernel (populationSpace (Shape.Index [count]) result.space)
      (ancestorSpace (Shape.Index [count]) (Shape.Index [count])) :=
  sectionAt ⟦ancestorsInterpretation count environment result⟧ input

/-- At zero total weight the parents are the identity. -/
@[trust_claim] theorem ancestors_zero (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) :
    ZeroWeightPolicy (churchLanes count) (ancestorKernel count environment result input)
      (fun child => child) := by
  intro draws zero
  refine (sectionAt_apply _ input draws).trans ?_
  refine (Meaning.sumCases_apply .unit .unit (positiveTotalValue count)
    (positiveTotalEvidence count environment result).measurable _ _ (draws, input)).trans ?_
  rw [positiveTotal_eval_zero count _ draws input zero]
  rfl

/-- At positive total weight, one child's ancestor draw is categorical. -/
@[trust_claim] theorem ancestorDraw_apply (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) (child : Shape.Index [count])
    (positive : totalWeight (churchLanes count) draws ≠ NNReal.zero) :
    ⟦ancestorDrawInterpretation count environment result⟧ (child, draws, input) =
      categorical (churchLanes count).list fun lane => (draws lane).2 :=
  (ancestorDraw_law count environment result input draws child).trans
    (laneDraw_positive count _ positive)

/-- At positive total weight, every child's ancestor is categorical. -/
@[trust_claim] theorem ancestors_marginal (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) (draws : Shape.Index [count] → ty.denote base × NNReal)
    (child : Shape.Index [count]) (positive : totalWeight (churchLanes count) draws ≠ NNReal.zero) :
    (ancestorKernel count environment result input draws).map (fun parents => parents child)
        (Space.coordinate_measurable (fun _ : Shape.Index [count] =>
          Space.discrete (Shape.Index [count])) child) =
      categorical (churchLanes count).list fun lane => (draws lane).2 := by
  apply Measure.ext
  intro region regionMeasurable
  rw [apply_eq_lintegral_indicator _ regionMeasurable,
    apply_eq_lintegral_indicator _ regionMeasurable, lintegral_map _ _ _ (fun _ => True.intro)]
  refine (congrArg (fun measure => lintegral measure _) ((sectionAt_apply _ input draws).trans
    (Meaning.sumCases_apply .unit .unit (positiveTotalValue count)
      (positiveTotalEvidence count environment result).measurable _ _ (draws, input)))).trans ?_
  rw [positiveTotal_eval_positive count _ draws input positive]
  refine (Meaning.lintegral_vmap_coordinate (result := .index [count]) (.index [count])
    (.tabulate (.var .head)) (index_tensor_measurable (environment := FirstOrderContext.cons .unit
      (FirstOrderContext.cons (populationType count result) environment)) count) _ child
    ((), draws, input) _ (fun _ => True.intro)).trans ?_
  refine congrArg (fun measure => lintegral measure _) ?_
  refine (congrArg (fun environmentValue =>
    ⟦ancestorDrawInterpretation count environment result⟧ environmentValue)
    ((Renaming.eval_lift base (bound := .index [count])
      (Renaming.weaken (context := populationTy count ty :: context) .unit)
      child ((), draws, input)).trans
      (congrArg _ (Renaming.eval_weaken base (context := populationTy count ty :: context)
        (bound := .unit) () (draws, input))))).trans ?_
  exact ancestorDraw_apply count environment result input draws child positive

/-- The resampler at one environment is problib's `resample` at the ancestor
kernel. -/
@[trust_claim] theorem resample_apply_church (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) :
    sectionAt ⟦resampleInterpretation count environment result⟧ input =
      resample (churchLanes count) (ancestorKernel count environment result input)
        (sectionAtFinite (ancestorsInterpretation count environment result).meaning.sfinite
          input) := by
  apply Kernel.ext
  intro draws
  refine (sectionAt_apply _ input draws).trans ?_
  refine (Interpretation.bind_ret_apply (ancestorsInterpretation count environment result)
    (gatherValue count) (gatherEvidence count environment result).measurable
    (draws, input)).trans ?_
  rw [resample_apply]
  refine map_congr_fun _ _ _ _ (sectionAt_apply _ input draws).symm
    fun parents => funext fun child => ?_
  have environmentValue : Renaming.eval base
      (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
        (Renaming.weaken (.index [count])))
      ((child, parents, draws, input) :
        Env base (.index [count] :: .tensor [count] (.index [count]) ::
          populationTy count ty :: context)) = (draws, input) := by
    apply Env.ext
    intro selected boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar <;> rfl
  change ((draws (parents child)).1, ((meanWeightValue count).rename
      (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
        (Renaming.weaken (.index [count])))).eval base _ (child, parents, draws, input)) =
    ((draws (parents child)).1, meanWeight (churchLanes count) draws)
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [environmentValue, meanWeight_eval count (meanWeightEvidence count environment result).pure]

/-- `resample_law`: the resampler is problib's `resample` at an ancestor
kernel whose offspring are unbiased and whose zero-weight parents are the
identity. The proof is symbolic: it needs neither finite reflection nor a
finite product. -/
@[trust_claim] theorem resample_law (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) :
    sectionAt ⟦resampleInterpretation count environment result⟧ input =
        resample (churchLanes count) (ancestorKernel count environment result input)
          (sectionAtFinite (ancestorsInterpretation count environment result).meaning.sfinite
            input) ∧
      OffspringUnbiased (churchLanes count) (churchLanes count)
        (ancestorKernel count environment result input) ∧
      ZeroWeightPolicy (churchLanes count) (ancestorKernel count environment result input)
        (fun child => child) :=
  ⟨resample_apply_church count environment result input,
    offspring_unbiased_of_marginals fun draws child positive =>
      ancestors_marginal count environment result input draws child positive,
    ancestors_zero count environment result input⟩

/-- Resampling keeps every target invariant. -/
@[trust_claim] theorem resample_step_invariant (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) (target : Measure result.space) :
    StepInvariant (churchLanes count) (churchLanes count) target target
      (sectionAt ⟦resampleInterpretation count environment result⟧ input) := by
  obtain ⟨equal, unbiased, _⟩ := resample_law count environment result input
  have markov : ∀ draws, Measure.IsProbability
      (sectionAt ⟦resampleInterpretation count environment result⟧ input draws) := fun draws => by
    rw [sectionAt_apply]
    exact (resampleInterpretation count environment result).probability (draws, input)
  exact step_invariant_of_resample markov (equal ▸ empirical_resample unbiased)

/-! #### Adaptive resampling -/

/-- The sum of squared weights `Σ w_i²`. -/
@[trust_claim] def squaredWeightValue : (context, populationTy count ty) ⊢ ℝ≥0 :=
  .reduce .sum .nnreal (.tabulate (.nnrealMul
    (.snd (.tensorIndex (.var (.tail .head)) (.var .head)))
    (.snd (.tensorIndex (.var (.tail .head)) (.var .head)))))

/-- `inr ()` when the effective sample size is below the threshold,
`W² < τ · Σ w²`, and `inl ()` otherwise. At zero total weight both sides are
zero, so the population is kept. -/
@[trust_claim] def lowEssValue (threshold : Problib.Probability.NNRat) :
    (context, populationTy count ty) ⊢ Option Unit :=
  .ite (.realLt
      (.realMul (.nnrealToReal (totalWeightValue count)) (.nnrealToReal (totalWeightValue count)))
      (.realMul (.nnrealToReal (.nnrat threshold)) (.nnrealToReal (squaredWeightValue count))))
    (.inr .unit) (.inl .unit)

/-- Resample only when the effective sample size is below the threshold. -/
@[trust_claim] def resampleWhenProgram (threshold : Problib.Probability.NNRat) :
    (context, populationTy count ty) ⊢ Prob (populationTy count ty) :=
  .sumCases (lowEssValue count threshold)
    (.ret (.var (.tail .head)))
    ((resampleProgram count).rename (Renaming.weaken .unit))

/-- The sum of squared weights, as a measurable value. -/
@[trust_claim] noncomputable def squaredWeightEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment) .nnreal
      (squaredWeightValue count) :=
  let laneEnvironment := FirstOrderContext.cons (.index [count])
    (FirstOrderContext.cons (populationType count result) environment)
  ⟨_, ValueMeasurable.reduce (elementType := .nnreal) .sum .nnreal
    (ValueMeasurable.tabulate (ValueMeasurable.nnrealMul
      (ValueMeasurable.snd (leftType := result) (rightType := .nnreal)
        (ValueMeasurable.tensorIndex (ValueMeasurable.var laneEnvironment (.tail .head))
          (ValueMeasurable.var laneEnvironment .head)))
      (ValueMeasurable.snd (leftType := result) (rightType := .nnreal)
        (ValueMeasurable.tensorIndex (ValueMeasurable.var laneEnvironment (.tail .head))
          (ValueMeasurable.var laneEnvironment .head)))))⟩

/-- The guard on a low effective sample size. -/
@[trust_claim] noncomputable def lowEssEvidence (threshold : Problib.Probability.NNRat)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment)
      (.sum .unit .unit) (lowEssValue count threshold) :=
  let populationEnvironment := FirstOrderContext.cons (populationType count result) environment
  ⟨_, ValueMeasurable.ite (result := .sum .unit .unit)
    (ValueMeasurable.realLt
      (ValueMeasurable.realMul
        (ValueMeasurable.nnrealToReal (ValueMeasurable.reduce (elementType := .nnreal)
          .sum .nnreal (weightsEvidence count environment result).measurable))
        (ValueMeasurable.nnrealToReal (ValueMeasurable.reduce (elementType := .nnreal)
          .sum .nnreal (weightsEvidence count environment result).measurable)))
      (ValueMeasurable.realMul
        (ValueMeasurable.nnrealToReal (ValueMeasurable.nnrat populationEnvironment threshold))
        (ValueMeasurable.nnrealToReal (squaredWeightEvidence count environment result).measurable)))
    (ValueMeasurable.inr (rightType := .unit) .unit (ValueMeasurable.unit populationEnvironment))
    (ValueMeasurable.inl (leftType := .unit) .unit (ValueMeasurable.unit populationEnvironment))⟩

/-- Adaptive resampling's interpretation: keep the population, or resample it. -/
@[trust_claim] noncomputable def resampleWhenInterpretation (threshold : Problib.Probability.NNRat)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    Interpretation (FirstOrderContext.cons (populationType count result) environment)
      (populationType count result) (resampleWhenProgram count threshold) :=
  let guarded := FirstOrderContext.cons .unit
    (FirstOrderContext.cons (populationType count result) environment)
  Interpretation.sumCases .unit .unit _ (lowEssEvidence count threshold environment
    result).measurable
    (Interpretation.ret _ (ValueMeasurable.var guarded (.tail .head)))
    ((resampleInterpretation count environment result).rename guarded (Renaming.weaken .unit))

/-- Adaptive resampling keeps every population's empirical measure: each
branch does, whichever the guard selects. -/
@[trust_claim] theorem resample_when_invariant (threshold : Problib.Probability.NNRat)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) :
    ResampleInvariant (churchLanes count) (churchLanes count)
      (sectionAt ⟦resampleWhenInterpretation count threshold environment result⟧ input) := by
  have resampled : ResampleInvariant (churchLanes count) (churchLanes count)
      (sectionAt ⟦resampleInterpretation count environment result⟧ input) :=
    (congrArg (ResampleInvariant (churchLanes count) (churchLanes count))
      (resample_apply_church count environment result input)).mpr
      (empirical_resample (resample_law count environment result input).2.1)
  apply Kernel.ext
  intro draws
  rw [Kernel.comp_apply]
  refine (congrArg (fun measure => Measure.bind measure _) ((sectionAt_apply _ input draws).trans
    (Meaning.sumCases_apply .unit .unit (lowEssValue count threshold)
      (lowEssEvidence count threshold environment result).measurable _ _ (draws, input)))).trans ?_
  cases (lowEssValue count threshold).eval base
    (lowEssEvidence count threshold environment result).pure (draws, input) with
  | inl _ =>
      change (Measure.dirac _ draws).bind _ = _
      exact Measure.dirac_bind draws _
  | inr _ =>
      refine (congrArg (fun measure => Measure.bind measure _)
        ((congrArg (fun environmentValue =>
          ⟦resampleInterpretation count environment result⟧ environmentValue)
          (Renaming.eval_weaken base (context := populationTy count ty :: context)
            (bound := .unit) () (draws, input))).trans
        (sectionAt_apply _ input draws).symm)).trans ?_
      rw [← Kernel.comp_apply]
      exact congrArg (fun kernel => kernel draws) resampled

/-- Adaptive resampling keeps every target invariant. -/
@[trust_claim] theorem resample_when_step_invariant (threshold : Problib.Probability.NNRat)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) (target : Measure result.space) :
    StepInvariant (churchLanes count) (churchLanes count) target target
      (sectionAt ⟦resampleWhenInterpretation count threshold environment result⟧ input) :=
  step_invariant_of_resample (fun draws => by
      rw [sectionAt_apply]
      exact (resampleWhenInterpretation count threshold environment result).probability
        (draws, input))
    (resample_when_invariant count threshold environment result input)

/-! ### Picking a lane -/

/-- A uniform lane: the categorical draw at one weight per index. -/
@[trust_claim] def uniformLane : (context, populationTy count ty) ⊢ Prob (Fin [count]) :=
  Code.categorical (.tabulate (.nnrat 1))

/-- Pick a lane uniformly and return its weighted draw. -/
@[trust_claim] def pickProgram : (context, populationTy count ty) ⊢ Prob (ty × ℝ≥0) :=
  .bind (uniformLane count) (.ret (.tensorIndex (.var (.tail .head)) (.var .head)))

/-- The superposition of every lane at mass one. -/
@[trust_claim] noncomputable def uniformSuperposeInterpretation (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    Interpretation (FirstOrderContext.cons (populationType count result) environment)
      (.index [count]) (.superpose (.index [count]) (.lift (.ret (.var .head)))) :=
  Interpretation.superpose _ (Countable.index [count])
    (Interpretation.lift (Interpretation.ret _ (ValueMeasurable.var
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count result) environment)) .head)))

/-- The superposition of every lane is the sum of their Dirac masses. -/
@[trust_claim] theorem uniformSuperpose_apply (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) :
    ⟦uniformSuperposeInterpretation count environment result⟧ (draws, input) =
      Measure.listSum ((churchLanes count).list.map
        (Measure.dirac (Space.discrete (Shape.Index [count])))) := by
  refine (Interpretation.superpose_apply
    (FirstOrderContext.cons (populationType count result) environment)
    (Countable.index [count]) _ (draws, input)).trans ?_
  refine sum_decode_eq_listSum (Countable.enumeration base (Countable.index [count]))
    (churchLanes count).enumeration _ _ (fun position lane decoded => ?_)
    (fun position refused => ?_)
  · simp only [decoded]
    rfl
  · simp only [refused]

/-- The superposition of every lane has the lane count as its mass. -/
@[trust_claim] theorem uniformSuperpose_mass (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) :
    ⟦uniformSuperposeInterpretation count environment result⟧ (draws, input) Set.univ =
      ENNReal.finite (NNReal.ofRat ((churchLanes count).count : Rat) Rat.natCast_nonneg) := by
  rw [uniformSuperpose_apply]
  refine (Measure.listSum_apply _ (Space.discrete_measurable _)).trans ?_
  refine (congrArg ENNReal.additiveLaws.listSum (List.map_map.trans
    (List.map_congr_left (g := fun _ => ENNReal.one) fun lane _ => ?_))).trans ?_
  · exact Measure.dirac_apply_univ _ lane
  · rw [ENNReal.listSum_map_const]
    exact ENNReal.mul_one _

/-- The superposition of every lane is normalizable at every population. -/
@[trust_claim] theorem uniformSuperpose_normalizable (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    (uniformSuperposeInterpretation count environment result).meaning.NormalizeReady := by
  intro value
  obtain ⟨draws, input⟩ := value
  refine Measure.IsNormalizable.of_finite_mass
    (uniformSuperpose_mass count environment result input draws) fun zero => ?_
  have one := (churchLanes count).share_mul_count
  rw [zero, NNReal.mul_zero] at one
  exact NNReal.one_ne_zero one.symm

/-- The uniform lane's interpretation. -/
@[trust_claim] noncomputable def uniformLaneInterpretation (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    Interpretation (FirstOrderContext.cons (populationType count result) environment)
      (.index [count]) (uniformLane count) :=
  Interpretation.categorical count _ (.tabulate (.nnrat 1))
    (ValueMeasurable.tabulate (ValueMeasurable.nnrat _ 1))

/-- A lane's weighted draw, as a measurable value. -/
@[trust_claim] noncomputable def laneDrawEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count result) environment))
      (.product result .nnreal) (.tensorIndex (.var (.tail .head)) (.var .head)) :=
  let laneEnvironment := FirstOrderContext.cons (.index [count])
    (FirstOrderContext.cons (populationType count result) environment)
  ⟨_, ValueMeasurable.tensorIndex (elementType := .product result .nnreal)
    (ValueMeasurable.var laneEnvironment (.tail .head)) (ValueMeasurable.var laneEnvironment .head)⟩

/-- The pick's interpretation: a uniform lane, then its weighted draw. -/
@[trust_claim] noncomputable def pickInterpretation (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    Interpretation (FirstOrderContext.cons (populationType count result) environment)
      (.product result .nnreal) (pickProgram count) :=
  (uniformLaneInterpretation count environment result).bind
    (Interpretation.ret _ (laneDrawEvidence count environment result).measurable)

/-- The uniform lane is the lanes' share of each Dirac mass. -/
@[trust_claim] theorem uniformLane_apply (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) :
    ⟦uniformLaneInterpretation count environment result⟧ (draws, input) =
      Measure.smul (ENNReal.finite (churchLanes count).share)
        (Measure.listSum ((churchLanes count).list.map
          (Measure.dirac (Space.discrete (Shape.Index [count]))))) := by
  let lanes := churchLanes count
  have total : NNReal.additiveLaws.listSum (lanes.list.map fun _ => NNReal.one) =
      NNReal.ofRat (lanes.count : Rat) Rat.natCast_nonneg := by
    apply NNReal.ext
    rw [NNReal.additiveLaws.listSum_map_hom Dedekind.additiveLaws NNReal.toReal rfl
      (fun _ _ => rfl), Dedekind.listSum_map_const, NNReal.toReal_ofRat]
    simp only [NNReal.toReal_one, Dedekind.mul_one]
  have countNonzero :
      NNReal.ofRat (lanes.count : Rat) Rat.natCast_nonneg ≠ NNReal.zero := by
    intro zero
    have one := lanes.share_mul_count
    rw [zero, NNReal.mul_zero] at one
    exact NNReal.one_ne_zero one.symm
  have share : ∀ lane, Problib.Analysis.categoricalShare lanes.list
      (fun _ => NNReal.one) lane = ENNReal.finite lanes.share := by
    intro lane
    unfold Problib.Analysis.categoricalShare
    rw [total]
    apply congrArg ENNReal.finite
    apply NNReal.mul_right_cancel countNonzero
    rw [NNReal.div_mul_cancel _ countNonzero, lanes.share_mul_count]
  rw [uniformLaneInterpretation, Interpretation.categorical,
    Meaning.categorical_apply]
  change laneDraw count (fun _ => NNReal.one) = _
  have positive : laneTotal count (fun _ => NNReal.one) ≠ NNReal.zero := by
    change NNReal.additiveLaws.listSum (lanes.list.map fun _ => NNReal.one) ≠ NNReal.zero
    rw [total]
    exact countNonzero
  rw [laneDraw_positive count _ positive]
  apply Measure.ext
  intro set measurable
  rw [Problib.Analysis.categorical_apply, Measure.smul_apply_measurable _ _ measurable,
    Measure.listSum_apply _ measurable, List.map_map]
  change ENNReal.additiveLaws.listSum (lanes.list.map fun lane =>
      ENNReal.mul (Problib.Analysis.categoricalShare lanes.list (fun _ => NNReal.one) lane)
        (Measure.dirac (Space.discrete (Shape.Index [count])) lane set)) =
    ENNReal.mul (ENNReal.finite lanes.share)
      (ENNReal.additiveLaws.listSum (lanes.list.map fun lane =>
        Measure.dirac (Space.discrete (Shape.Index [count])) lane set))
  calc
    _ = ENNReal.additiveLaws.listSum (lanes.list.map fun lane =>
        ENNReal.mul (ENNReal.finite lanes.share)
          (Measure.dirac (Space.discrete (Shape.Index [count])) lane set)) := by
      exact congrArg ENNReal.additiveLaws.listSum
        (List.map_congr_left fun lane _ => by rw [share lane])
    _ = _ := ENNReal.semiring.listSum_map_mul_left lanes.list (ENNReal.finite lanes.share)
      (fun lane => Measure.dirac (Space.discrete (Shape.Index [count])) lane set)

/-- Pushing a scaled sum of Dirac masses forward moves each mass. -/
@[trust_claim] theorem map_smul_listSum_dirac {γ δ : Type} {space : Space γ} {target : Space δ}
    (function : γ → δ) (measurable : MeasurableMap space target function) (factor : ENNReal)
    (points : List γ) :
    (Measure.smul factor (Measure.listSum (points.map (Measure.dirac space)))).map function
        measurable =
      Measure.smul factor (Measure.listSum (points.map fun point =>
        Measure.dirac target (function point))) := by
  rw [Measure.map_smul, map_listSum, List.map_map]
  refine congrArg (fun measures => Measure.smul factor (Measure.listSum measures))
    (List.map_congr_left fun point _ => ?_)
  exact Measure.map_dirac function measurable point

/-- `pick_law`: the pick at one environment is problib's `pick`. -/
@[trust_claim] theorem pick_law (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) :
    sectionAt ⟦pickInterpretation count environment result⟧ input =
      pick (churchLanes count) result.space := by
  apply Kernel.ext
  intro draws
  refine (sectionAt_apply _ input draws).trans ?_
  refine (Interpretation.bind_ret_apply (uniformLaneInterpretation count environment result) _
    (laneDrawEvidence count environment result).measurable (draws, input)).trans ?_
  exact (congrArg (fun measure => Measure.map measure _ _)
    (uniformLane_apply count environment result input draws)).trans
    (map_smul_listSum_dirac _ _ _ _)

end Resampling

/-! ### Plans -/

section Plans

variable (source : Space α) (environment : FirstOrderContext context) (result : FirstOrder ty)
  (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
  (count : Nat) [NeZero count]

/-- The population answer a weighted-sampler answer gives: run the delivered
sampler once per lane. The exhibit is Church code and computable. -/
@[macro_inline, trust_claim] def replicateAnswer {scored : context ⊢ Measure ty}
    (weighted : ChurchWeightedUpToConstantAnswer source environment result encode measurable scored) :
    ChurchPopulationUpToConstantAnswer source environment result encode measurable count scored where
  exhibit := replicateProgram count weighted.exhibit
  ledger := weighted.ledger
  holds := by
    obtain ⟨target, candidate, denotation, ⟨exact, satisfied, guarantee⟩,
      ⟨sampler, realizes⟩⟩ := weighted.holds
    subst realizes
    exact ⟨target, ⟦drawsInterpretation count sampler⟧.precomp encode measurable, denotation,
      ⟨exact, satisfied, replicate_populationWeightedUpToConstant count sampler guarantee⟩,
      ⟨drawsInterpretation count sampler, rfl⟩⟩

/-- `replicatePlan`: a weighted-sampler answer, replicated over the lanes. -/
@[trust_claim] def replicatePlan (scored : context ⊢ Measure ty) :
    Refinement (ChurchPopulationUpToConstantAnswer source environment result encode measurable count scored) :=
  Refinement.dependent (ChurchWeightedUpToConstantAnswer source environment result encode measurable scored)
    fun weighted =>
      Refinement.solved (replicateAnswer source environment result encode measurable count weighted)

/-- Picking a lane of the population at one input is the bind of the
population's kernel there with problib's `pick`, at any first-order
interpretations of the picked program and of the population. -/
@[trust_claim] theorem pick_bind_kernel {program : context ⊢ Prob (populationTy count ty)}
    (picked : HigherOrder.FirstOrderInterpretation environment (.product result .nnreal)
      (.bind program (pickProgram count)))
    (population : HigherOrder.FirstOrderInterpretation environment
      (populationType count result) program)
    (input : Env base context) :
    picked.kernel input =
      Measure.bind (population.kernel input) (pick (churchLanes count) result.space) := by
  refine (HigherOrder.FirstOrderInterpretation.kernel_bind_apply (populationType count result)
    picked input).trans ?_
  exact congrArg (Measure.bind _)
    ((congrArg (fun kernel : Kernel _ _ => sectionAt kernel input)
      (HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation
        (pickInterpretation count environment result))).trans
      (pick_law count environment result input))

/-- The picked program is first-order interpretable when the population is.
The pick is a fixed program, so its reading needs nothing from the population. -/
@[trust_claim] theorem pickedFirstOrder {program : context ⊢ Prob (populationTy count ty)}
    (population : HigherOrder.FirstOrderInterpretation environment
      (populationType count result) program) :
    HigherOrder.FirstOrderInterpretation environment (.product result .nnreal)
      (.bind program (pickProgram count)) :=
  population.bind (.ofInterpretation (pickInterpretation count environment result))

/-- The picked program read first-order from the population's reading is the
bind of the population's kernel with `pick` at every input. -/
@[trust_claim] theorem pick_delivers {program : context ⊢ Prob (populationTy count ty)}
    (population : HigherOrder.FirstOrderInterpretation environment
      (populationType count result) program)
    (input : Env base context) :
    (pickedFirstOrder environment result count population).kernel input =
      Measure.bind (population.kernel input) (pick (churchLanes count) result.space) :=
  pick_bind_kernel environment result count _ population input

/-- Picking a lane of the population at every encoded parameter is the bind of
the population with problib's `pick`. -/
@[trust_claim] theorem pick_bind_precomp {program : context ⊢ Prob (populationTy count ty)}
    (population : Interpretation environment (populationType count result) program) :
    ⟦population.bind (pickInterpretation count environment result)⟧.precomp encode measurable =
      Kernel.comp (⟦population⟧.precomp encode measurable) (pick (churchLanes count) result.space)
        := by
  apply Kernel.ext
  intro parameter
  rw [Kernel.precomp_apply, Kernel.comp_apply, Kernel.precomp_apply]
  have law := pick_bind_kernel environment result count
    (.ofInterpretation (population.bind (pickInterpretation count environment result)))
    (.ofInterpretation population) (encode parameter)
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation,
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

/-- The weighted-sampler answer a population answer gives: pick one lane. -/
@[macro_inline, trust_claim] def selectAnswer {scored : context ⊢ Measure ty}
    (population : ChurchPopulationUpToConstantAnswer source environment result encode measurable count scored) :
    ChurchWeightedUpToConstantAnswer source environment result encode measurable scored where
  exhibit := .bind population.exhibit (pickProgram count)
  ledger := population.ledger
  holds := by
    obtain ⟨target, candidate, denotation, ⟨exact, satisfied, guarantee⟩,
      ⟨populationInterpretation, realizes⟩⟩ := population.holds
    subst realizes
    refine ⟨target,
      ⟦populationInterpretation.bind (pickInterpretation count environment result)⟧.precomp
        encode measurable, denotation, ⟨exact, satisfied, ?_⟩,
      ⟨populationInterpretation.bind (pickInterpretation count environment result), rfl⟩⟩
    rw [pick_bind_precomp]
    exact guarantee

/-- `selectPlan`: a population answer, read through one picked lane. -/
@[trust_claim] def selectPlan (scored : context ⊢ Measure ty) :
    Refinement (ChurchWeightedUpToConstantAnswer source environment result encode measurable scored) :=
  Refinement.dependent
      (ChurchPopulationUpToConstantAnswer source environment result encode measurable count scored)
    fun population =>
      Refinement.solved (selectAnswer source environment result encode measurable count population)

/-- A picked lane of a population invariant for the scored kernel at every
encoded parameter is properly weighted for that kernel, at its own scale. It is
the law `selfNormalizedPlan` takes for a picked particle. -/
@[trust_claim] theorem picked_weighted_law {program : context ⊢ Prob (populationTy count ty)}
    (population : Interpretation environment (populationType count result) program)
    {scored : Kernel source result.space}
    (invariant : PopulationLaw (churchLanes count) scored (⟦population⟧.precomp encode measurable)) :
    WeightedSampleLaw scored
      (⟦population.bind (pickInterpretation count environment result)⟧.precomp
        encode measurable) := by
  intro parameter
  rw [pick_bind_precomp, Kernel.comp_apply]
  exact pick_properlyWeighted (invariant parameter)

/-- An unbiased estimate of an integrand's integral under a scored model, read
off a population of weighted draws, delivered as Church code. -/
@[trust_claim] abbrev ChurchPopulationUnbiasedAnswer (scored : context ⊢ Measure ty)
    (integrand : (context, ty) ⊢ ℝ) (integrandPure : Pure integrand := by rfl) :=
  Answer (churchLawSubject context .sfin ty)
    ((qualify (realIntegralRequest (churchRealScalarFamily environment encode)
      fun parameter sample => integrand.eval base integrandPure (sample, encode parameter))
      (churchEstimatorFamily source environment (populationType count result) encode measurable)
      unbiased).pullback (familyView source environment result encode measurable))
    scored

/-- The unnormalized estimate over a population, `(1/N) Σ_j f(x_j) w_j`, as
Church code. -/
@[trust_claim] abbrev populationEstimate (integrand : (context, ty) ⊢ ℝ) :
    (context, populationTy count ty) ⊢ ℝ :=
  monteCarloEstimate count (weightedIntegrand integrand)

/-- The Church estimate is problib's `unnormalizedEstimate`. -/
@[trust_claim] theorem populationEstimate_eval {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) (weightedPure : Pure (weightedIntegrand integrand))
    (pure : Pure (populationEstimate count integrand))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    (populationEstimate count integrand).eval base pure (draws, input) =
      unnormalizedEstimate (churchLanes count)
        (fun value => integrand.eval base integrandPure (value, input)) draws := by
  rw [monteCarloEstimate_eval count weightedPure, realReduce_sum_eq_listSum]
  unfold unnormalizedEstimate Lanes.realAverage
  rw [← reciprocalCount_share count]
  simp only [weightedIntegrand_eval integrandPure weightedPure]
  rfl

/-- `populationUnbiasedPlan`: a population whose expected empirical measure is
the scored law answers the scored program's real-integral request with the
unbiased estimate `(1/N) Σ_j f(x_j) w_j`. -/
@[trust_claim] def populationUnbiasedPlan (scored : context ⊢ Measure ty)
    (population : context ⊢ Prob (populationTy count ty))
    (integrand : (context, ty) ⊢ ℝ) (integrandPure : Pure integrand) :
    Refinement (ChurchPopulationUnbiasedAnswer source environment result encode measurable count
      scored integrand integrandPure) :=
  Refinement.dependent (Nonempty (Interpretation environment result scored))
    fun scoredInterpretation =>
  Refinement.dependent (Nonempty (Interpretation environment (populationType count result)
    population))
    fun populationInterpretation =>
  Refinement.dependent (PopulationLaw (churchLanes count)
      (⟦chosen scoredInterpretation⟧.precomp encode measurable)
      (⟦chosen populationInterpretation⟧.precomp encode measurable))
    fun invariant =>
  Refinement.dependent (ValueEvidence (FirstOrderContext.cons result environment) .real integrand)
    fun evidence =>
  Refinement.dependent ((value : α → Carrier) ×' ∀ parameter,
      HasRealIntegral ((⟦chosen scoredInterpretation⟧.precomp encode measurable) parameter)
        (fun sample => integrand.eval base integrandPure (sample, encode parameter))
        (value parameter))
    fun law =>
  Refinement.dependent (Realizer (churchRealScalarFamily environment encode) law.1)
    fun implementation =>
  Refinement.solved (Answer.ofView (familyView source environment result encode measurable)
    (lawFamilyDenotation source environment result encode measurable (chosen scoredInterpretation))
    (unbiasedEstimateAnswer rfl
    (estimator := ⟨⟦chosen populationInterpretation⟧.precomp encode measurable,
      fun parameter table => (populationEstimate count integrand).eval base
        (monteCarloEstimate_pure count environment (.product result .nnreal)
          (weightedIntegrand_pure environment result integrandPure)) (table, encode parameter)⟩)
    (value := law.1)
    law.2
    (fun parameter => by
      have unbiased := empirical_estimate_unbiased (invariant parameter) (law.2 parameter)
      refine unbiased.congr fun draws => ?_
      exact (populationEstimate_eval count integrandPure
        (weightedIntegrand_pure environment result integrandPure)
        (monteCarloEstimate_pure count environment (.product result .nnreal)
          (weightedIntegrand_pure environment result integrandPure)) draws
        (encode parameter)).symm)
    (anchorDelivery := churchRealScalarFamily environment encode)
    (delivery := churchEstimatorFamily source environment (populationType count result) encode
      measurable)
    ⟨⟨population, ⟨populationEstimate count integrand,
        ⟨monteCarloEstimate_pure count environment (.product result .nnreal)
            (weightedIntegrand_pure environment result integrandPure),
          monteCarloEstimate_measurable (environment := environment)
            (result := .product result .nnreal) count
            (integrandPure := weightedIntegrand_pure environment result integrandPure)
            (weightedIntegrand_measurable (environment := environment) (result := result)
              evidence.measurable)⟩⟩⟩,
      ⟨⟨chosen populationInterpretation, rfl⟩, fun _ _ => rfl⟩⟩))

end Plans

end RePPL.Ag.Continuous
