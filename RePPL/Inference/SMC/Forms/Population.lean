module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.MCMC.Then
public import RePPL.Ch.Syntax.Core
public import RePPL.Distributions.Categorical.Call
public import RePPL.Inference.Exact.Forms.MonteCarlo
public import RePPL.Ch.Carrier.Kernel.Marginal
public import Probability.Inference.Population
public import Probability.Inference.Resampling
public import Probability.Inference.Sequential
public import RePPL.Ch.Meaning.Safe.Normalize
meta import Trust.Claim
import all RePPL.Ch.Carrier.Kernel
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Populations of weighted draws as Church code.

A population is a tensor of `count` weighted draws, `.tensor [count]
(.product ty (.real .nonneg))`, whose space is probability's `populationSpace` over the
shape's indices. The population form of the sampling request asks that the
population's expected empirical measure be a positive finite multiple of the
requested law (`PopulationWeightedUpToConstant`), which is probability's Inv_N at a
scale.

The population steps are plain Church code:

- `replicateProgram` runs a weighted sampler once per lane. It is
  `monteCarloDraws` at a weighted draw type.
- `laneProgram` runs one lane program per lane, over the population. A
  propagation lane (`propagateLane`) draws from a proposal at the lane's value
  and multiplies the lane's weight by an increment. A rejuvenation lane
  (`rejuvenateLane`) moves the value and keeps the weight.
- `resampleProgram` draws every child's ancestor from the categorical law of
  the parent weights with the derived categorical call, and gives each child
  its ancestor's value at the mean weight `W/N`. At total weight zero it
  returns the identity parents.
- `resampleWhenProgram` resamples only when the effective sample size is below
  a threshold, `W² < τ · Σ w²`.
- `pickProgram` draws one lane uniformly.

Their laws discharge probability's hypotheses: `lane_marginals` gives
`LaneMarginals` through `lintegral_vmap_coordinate`, `resample_law` gives the
ancestor kernel with `OffspringUnbiased` and the identity zero-weight policy,
and `pick_law` gives the pick. The plans take a weighted-sampler answer to a
population answer (`replicatePlan`), and a population answer to a
weighted-sampler answer (`selectPlan`).
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Forms.Population

open Exact Exact.Forms

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction
open Probability.Inference
open Probability.Analysis (categorical)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Countable Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Kernel Ch.Carrier.Reduce Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open RePPL.Ch.Syntax.Type.Domain hiding positive
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx}

/-! ### Lanes and population types -/

/-- The lanes of a Church population: the indices of shape `[count]`, in the
enumeration order every tensor reduction folds in. -/
@[trust_claim] def churchLanes (count : Nat) [NeZero count] : Lanes (Shape.Index [count]) where
  list := Shape.enumerate [count]
  enumeration := ⟨Syntax.Shape.enumerate_nodup [count], Shape.mem_enumerate [count]⟩
  nonempty := List.ne_nil_of_length_pos (by
    rw [MonteCarlo.enumerate_length]
    exact Nat.pos_of_neZero count)

/-- The lanes of shape `[count]` are the lanes `Fin count`. -/
@[trust_claim] def laneIndex (count : Nat) :
    Probability.Countable.Bijection (Shape.Index [count]) (Fin count) where
  forward := fun index => index.1
  inverse := fun lane => (lane, ())
  inverse_forward := fun _ => rfl
  forward_inverse := fun _ => rfl

/-- The Church type of a population of weighted draws. -/
@[trust_claim] abbrev populationTy (count : Nat) (ty : Ty) : Ty := ty% (ty × ℝ≥0)^[count]

/-- A population of a first-order type is first-order. -/
@[trust_claim] abbrev populationType (count : Nat) {ty : Ty} (result : FirstOrder ty) :
    FirstOrder (populationTy count ty) :=
  .tensor [count] (.product result (.real .nonneg))

/-- The population's space is probability's. -/
@[trust_claim] theorem populationType_space (count : Nat) {ty : Ty} (result : FirstOrder ty) :
    (populationType count result).space = populationSpace (Shape.Index [count]) result.space := by
  change (Space.pi fun _ : Shape.Index [count] =>
    Space.product result.space (realSpace .nonneg)) = _
  rfl

@[implicit_reducible, trust_claim] def churchPopulationFamily (source : Space α) {context : Ctx}
    {ty : Ty} (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (count : Nat) :
    Core.Request.Interface
      (Kernel source (populationSpace (Shape.Index [count]) result.space)) where
  Exhibit := context ⊢ Prob (populationTy count ty)
  realizes program kernel :=
    ∃ reading : FirstOrderInterpretation environment
      (populationType count result) program,
      (reading.kernel).precomp encode measurable = kernel

variable {environment : FirstOrderContext context}

/-! ### The population form of the sampling request -/

section Weighted

variable {β : Type} {result : Space β}

/-- The counted form of `WeightedSampleLaw`: at every input, the population's
expected empirical measure is the target, Inv_N of `EmpiricalInvariant`.
Its law authority is `Probability.QuasiBorel.SFinite.ProperlyWeightedLaw`,
which `RePPL.Inference.SMC.LawWeighting.weightedPopulation_properlyWeightedLaw` reads
from a weighted population's answer. -/
@[trust_claim] def PopulationLaw {ι : Type} (lanes : Lanes ι) (target : Kernel source result)
    (population : Kernel source (populationSpace ι result)) : Prop :=
  ∀ input, EmpiricalInvariant lanes (target input) (population input)

/-- At every input, the population's expected empirical measure is a positive
finite multiple of the requested law. By `empirical_invariant_iff_properlyWeighted`
that is a picked lane weighted up to the same constant, which is how it is
stated, so there is one up-to-constant definition. -/
@[trust_claim] abbrev PopulationWeightedUpToConstant {ι : Type} (lanes : Lanes ι)
    (exact : Kernel source result) (population : Kernel source (populationSpace ι result)) : Prop :=
  Weighting.WeightedUpToConstant exact (Kernel.comp population (pick lanes result))

/-- The named qualification of an exact sampler by a weighted population. -/
@[trust_claim] def populationWeightedUpToConstant {ι : Type} (lanes : Lanes ι) :
    Core.Guarantee (Kernel source result) (Kernel source (populationSpace ι result)) :=
  fun exact population => PopulationWeightedUpToConstant lanes exact population

/-- A population invariant for the scored law is weighted for the normalized
law. The supplied finite mass is the scale. -/
@[trust_claim] theorem populationWeightedUpToConstant_of_invariant {ι : Type} {lanes : Lanes ι}
    {scored normalized : Kernel source result}
    {population : Kernel source (populationSpace ι result)}
    (law : PopulationLaw lanes scored population) (evidence : Exact.Weighting.MassEvidence scored)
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
@[trust_claim] abbrev ChurchPopulationUpToConstantAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (count : Nat) [NeZero count] (scored : context ⊢ Measure ty) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (Exact.Plan.sampleRequest (Exact.Church.churchFamily source environment result .prob encode measurable))
        (churchPopulationFamily source environment result encode measurable count)
        (populationWeightedUpToConstant (churchLanes count))).pullback
      (Exact.Plan.familyView source environment result encode measurable))
    (.promote (Code.normalizeOk scored))

variable {result : FirstOrder ty}

/-! ### Replication -/

/-- `count` independent runs of a weighted sampler, one per lane. -/
@[trust_claim] abbrev replicateProgram (count : Nat) (draw : context ⊢ Prob (ty × ℝ≥0)) :
    context ⊢ Prob (populationTy count ty) :=
  MonteCarlo.monteCarloDraws count draw

/-- Every lane of the draws has the sampler's kernel, at any safe readings of
the draws and of the sampler. -/
@[trust_claim] theorem draws_lane_kernel (count : Nat) {program : context ⊢ Prob ty}
    (draws : FirstOrderInterpretation environment (.tensor [count] result)
      (MonteCarlo.monteCarloDraws count program))
    (sampler : FirstOrderInterpretation environment result program) (index : Shape.Index [count])
    (input : Env base context) :
    (draws.kernel input).map (fun table => table index)
        (Space.coordinate_measurable (fun _ : Shape.Index [count] => result.space) index) =
      sampler.kernel input := by
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [lintegral_map _ _ _ measurable, MonteCarlo.draws_kernel count draws sampler input]
  exact GradedKernel.lintegral_product_coordinate [count] _ index input function measurable

/-- The population read from the sampler's safe reading is invariant for the
target at an input where the sampler's draw is properly weighted. -/
@[trust_claim] theorem replicate_delivers (count : Nat) [NeZero count]
    {draw : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : FirstOrderInterpretation environment (.product result (.real .nonneg)) draw)
    {target : Measure result.space} {input : Env base context}
    (properlyWeighted : ProperlyWeighted target ((sampler.kernel) input)) :
    EmpiricalInvariant (churchLanes count) target
      (((MonteCarlo.drawsFirstOrder count sampler).kernel) input) := by
  apply empirical_replicate ((MonteCarlo.drawsFirstOrder count sampler).kernel_isProbability input)
      _ properlyWeighted
  intro index
  exact draws_lane_kernel count (MonteCarlo.drawsFirstOrder count sampler) sampler index input

/-- The population read from the sampler's safe reading is weighted up to a
constant with the sampler's mass. -/
@[trust_claim] theorem replicate_populationWeighted_delivers (count : Nat) [NeZero count]
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {draw : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : FirstOrderInterpretation environment (.product result (.real .nonneg)) draw)
    {exact : Kernel source result.space}
    (law : Weighting.WeightedUpToConstant exact ((sampler.kernel).precomp encode measurable)) :
    PopulationWeightedUpToConstant (churchLanes count) exact
      (((MonteCarlo.drawsFirstOrder count sampler).kernel).precomp encode measurable) := by
  obtain ⟨mass, positive, scaled⟩ := law.scaled
  refine ⟨⟨mass, positive, fun input => ?_⟩⟩
  rw [Kernel.comp_apply]
  apply empirical_invariant_iff_properlyWeighted.mp
  rw [Kernel.precomp_apply]
  have properlyWeighted := scaled input
  rw [Kernel.precomp_apply] at properlyWeighted
  exact replicate_delivers count sampler properlyWeighted

/-- A population invariant for a scored model at every encoded parameter is a
weighted population for the model's normalization at the certified mass, at any
safe readings of the three programs. The normalization is
`promote (normalizeOk model)`: its reading is the model's kernel normalized at
each encoded parameter, where `mass` makes it normalizable. -/
@[trust_claim] theorem normalized_population_kernel (count : Nat) [NeZero count]
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {model : context ⊢ Measure ty} {program : context ⊢ Prob (populationTy count ty)}
    (normalized : FirstOrderInterpretation environment result (.promote (Code.normalizeOk model)))
    (scored : FirstOrderInterpretation environment result model)
    (population : FirstOrderInterpretation environment (populationType count result) program)
    (mass : Exact.Weighting.MassEvidence (scored.kernel.precomp encode measurable))
    (invariant : PopulationLaw (churchLanes count) (scored.kernel.precomp encode measurable)
      ((population.kernel).precomp encode measurable)) :
    PopulationWeightedUpToConstant (churchLanes count) (normalized.kernel.precomp encode measurable)
      ((population.kernel).precomp encode measurable) :=
  populationWeightedUpToConstant_of_invariant invariant mass fun parameter =>
    FirstOrderInterpretation.kernel_promoteNormalizeOk_apply normalized scored (encode parameter)
      (mass.normalizable parameter)

/-! #### Replication from safe readings

The replication laws at safe readings (`HigherOrder.FirstOrderInterpretation`).
Each reading is an argument, so a sampler that uses `promote`, `fail`, `fix` or
`normalizeTotal` replicates. A normalized model is `promote (normalizeOk model)`,
whose safe reading exists only where the model's mass is finite and nonzero at
every environment. -/

/-! ### Lane programs -/

section Lanes

variable (environment) {current next : Ty} (currentType : FirstOrder current)
  (nextType : FirstOrder next)

/-- Run one lane program per lane of the population. The lane reads its own
draw at its head and the caller's environment behind it, and never the
population. -/
@[trust_claim] def laneProgram (count : Nat) (lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)) :
    (context, populationTy count current) ⊢ Prob (populationTy count next) :=
  ch% draws ⊢ vmap draws fun entry => lane.rename (Renaming.lift (Renaming.weaken (populationTy count current)))

/-- The lane program is safe everywhere when its lane is. -/
@[trust_claim] theorem laneProgramFirstOrder (count : Nat)
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (laneReading : FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product nextType (.real .nonneg)) lane) :
    FirstOrderInterpretation (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) (laneProgram count lane) :=
  .vmap (.product currentType (.real .nonneg)) (values := .var .head)
    (populationType count currentType).total
    (laneReading.rename (Renaming.lift (Renaming.weaken (populationTy count current)))
      (FirstOrderContext.cons (.product currentType (.real .nonneg))
        (FirstOrderContext.cons (populationType count currentType) environment)))

/-- Given the population, each lane of a lane program, at any safe reading of
it and of its lane, has the lane's law at that lane's draw. -/
@[trust_claim] theorem lane_marginals_reading (count : Nat)
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (reading : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) (laneProgram count lane))
    (laneReading : FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product nextType (.real .nonneg)) lane)
    (input : Env base context) :
    LaneMarginals (ι := Shape.Index [count]) (space := currentType.space) (result := nextType.space)
      (Weighting.sectionAt reading.kernel input)
      ((Weighting.sectionAt laneReading.kernel input)) := by
  have laneRenamed : FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg))
        (FirstOrderContext.cons (populationType count currentType) environment))
      (.product nextType (.real .nonneg))
      (lane.rename (Renaming.lift (Renaming.weaken (populationTy count current)))) :=
    laneReading.rename _ _
  intro draws index
  have native : (reading.kernel (draws, input)).map (fun table => table index)
        (Space.coordinate_measurable
          (fun _ : Shape.Index [count] => (FirstOrder.product nextType (.real .nonneg)).space)
          index) = laneReading.kernel (draws index, input) := by
    refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
    rw [lintegral_map _ _ _ measurable]
    refine (congrArg (fun law => lintegral law fun table => function (table index))
        (FirstOrderInterpretation.kernel_vmap_apply (.product currentType (.real .nonneg)) reading
          laneRenamed (populationType count currentType).total (draws, input))).trans
      ?_
    refine (GradedKernel.lintegral_product_coordinate [count] _ index (draws, input) function
        measurable).trans
      ?_
    simp only [GradedKernel.precomp, FirstOrderInterpretation.graded, phrase_eval, Var.get]
    change lintegral (laneRenamed.kernel (draws index, draws, input)) function = _
    rw [FirstOrderInterpretation.kernel_rename_apply laneRenamed laneReading]
    exact congrArg
      (fun environmentValue => lintegral (laneReading.kernel environmentValue) function)
      ((Renaming.eval_lift base (bound := .product current (.real .nonneg))
          (Renaming.weaken (populationTy count current)) (draws index) (draws, input)).trans
        (congrArg (fun tail => (draws index, tail))
          (Renaming.eval_weaken base (bound := populationTy count current) draws input)))
  exact native

/-- A lane program runs a probability at every population. -/
@[trust_claim] theorem lane_markov (count : Nat)
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (laneMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product nextType (.real .nonneg)) lane)
    (input : Env base context) (draws) :
    Measure.IsProbability (Weighting.sectionAt
      (laneProgramFirstOrder environment currentType nextType count laneMeaning).kernel input
      draws) :=
  ((laneProgramFirstOrder environment currentType nextType count laneMeaning).kernel_isProbability
    (draws, input))

/-! #### Propagation -/

/-- Reading an increment at a proposed value and the value of the weighted
draw it continues. -/
@[trust_claim] def incrementSubstitution :
    Substitution (next :: current :: context) (next :: .product current (.real .nonneg) :: context)
  | _, .head => ch% lane, proposed ⊢ proposed
  | _, .tail .head => ch% lane, proposed ⊢ lane.1
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

@[trust_claim] theorem incrementSubstitution_measurable (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next) :
    MeasurableSubstitution
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (FirstOrderContext.cons nextType
        (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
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
        exact ValueMeasurable.var
          (FirstOrderContext.cons nextType
            (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
          .head
    | tail boundVar =>
        cases boundVar with
        | head =>
            exact ValueMeasurable.fst (rightType := (.real .nonneg))
              (ValueMeasurable.var
                (FirstOrderContext.cons nextType
                  (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
                (.tail .head))
        | tail boundVar =>
            exact ValueMeasurable.var
              (FirstOrderContext.cons nextType
                (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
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
  | head =>
      change Phrase.eval base (Val.var .head) _ _ = _
      simp only [phrase_eval, Var.get]
  | tail boundVar =>
      cases boundVar with
      | head =>
          change Phrase.eval base (Val.fst (Val.var (.tail .head))) _ _ = _
          simp only [phrase_eval, Var.get]
      | tail boundVar =>
          change Phrase.eval base (Val.var (.tail (.tail boundVar))) _ _ = _
          simp only [phrase_eval, Var.get]

/-- Lane marginals follow a lane kernel through an equation. -/
@[trust_claim] theorem laneMarginals_congr {ι γ δ : Type} {space : Space γ} {target : Space δ}
    {step : Kernel (populationSpace ι space) (populationSpace ι target)}
    {left right : Kernel (Space.product space nonnegativeBorel)
      (Space.product target nonnegativeBorel)}
    (marginals : LaneMarginals step left) (equal : left = right) : LaneMarginals step right :=
  equal ▸ marginals

/-- Reweighted increment kernels agree when their proposals and increments do. -/
@[trust_claim] theorem reweight_increment_congr {γ δ : Type} {space : Space γ} {target : Space δ}
    {proposal other : Kernel space target} {proposalFinite : Kernel.IsSFinite proposal}
    {otherFinite : Kernel.IsSFinite other} {increment otherIncrement : γ × δ → NNReal}
    {incrementMeasurable : MeasurableMap (Space.product space target) nonnegativeBorel increment}
    {otherMeasurable : MeasurableMap (Space.product space target) nonnegativeBorel otherIncrement}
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
    (increment : (context, current, next) ⊢ ℝ≥0) : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0) :=
  ch% lane ⊢ do
    let proposed ← proposal.subst Weighting.valueSubstitution
    pure (proposed, lane.2 * (increment.subst incrementSubstitution))

private noncomputable def propagateValueEvidence
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg)) :
    ValueEvidence
      (FirstOrderContext.cons nextType
        (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
      (.product nextType (.real .nonneg))
      (.pair (.var .head)
        (.mul rfl (.snd (.var (.tail .head))) (increment.value.subst incrementSubstitution))) :=
  ⟨_,
    (ValueMeasurable.pair
      (ValueMeasurable.var
        (FirstOrderContext.cons nextType
          (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
        .head)
      (ValueMeasurable.binary (resultType := .real .nonneg) (.mul rfl)
        (ValueMeasurable.snd (leftType := currentType) (rightType := .real .nonneg)
          (ValueMeasurable.var _ (.tail .head)))
        (ValueMeasurable.subst increment.evidence.measurable incrementSubstitution
          (incrementSubstitution_measurable environment currentType nextType).pure
          (incrementSubstitution_measurable environment currentType nextType).measurable)))⟩

/-- Every image of the increment substitution is safe everywhere. -/
@[trust_claim] theorem incrementSubstitution_safe :
    ∀ {replacement : Ty} (boundVar : Var (next :: current :: context) replacement),
      Meaning.Safe (incrementSubstitution boundVar) Set.univ
  | _, .head => Meaning.Safe.var _
  | _, .tail .head => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail (.tail _) => Meaning.Safe.var _

/-- The return that ends a propagation lane is safe everywhere when its
increment is. -/
private theorem propagateRetReading
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (incrementSafe : Meaning.Safe increment.value Set.univ) :
    FirstOrderInterpretation
      (FirstOrderContext.cons nextType
        (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
      (.product nextType (.real .nonneg))
      (.ret (.pair (.var .head)
        (.mul rfl (.snd (.var (.tail .head))) (increment.value.subst incrementSubstitution)))) :=
  ⟨Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _)
    (Meaning.Safe.binary _ (Meaning.Safe.projectSecond (Meaning.Safe.var _))
      (Meaning.Safe.subst increment.value incrementSubstitution incrementSubstitution_safe
        incrementSafe)))⟩

/-- The propagation lane is safe everywhere when its proposal and its
increment are. -/
@[trust_claim] theorem propagateLaneFirstOrder {proposal : (context, current) ⊢ Prob next}
    (proposalInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) nextType proposal)
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (incrementSafe : Meaning.Safe increment.value Set.univ) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product nextType (.real .nonneg)) (propagateLane proposal increment.value) :=
  (proposalInterpretation.subst _ Weighting.valueSubstitution Weighting.valueSubstitution_safe).bind
    (propagateRetReading environment currentType nextType increment incrementSafe)

/-- The increment read at one environment, as probability's `α × β → NNReal`. -/
@[trust_claim] noncomputable def incrementAt
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (input : Env base context) : current.denote base × next.denote base → NNReal :=
  fun pair => increment.eval (pair.2, pair.1, input)

@[trust_claim] theorem incrementAt_measurable
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (input : Env base context) :
    MeasurableMap (Space.product currentType.space nextType.space) nonnegativeBorel
      (incrementAt environment currentType nextType increment input) :=
  MeasurableMap.comp (increment.evidence.measurable)
    (Space.pair_measurable (Space.second_measurable _ _)
      (Space.pair_measurable (Space.first_measurable _ _)
        (MeasurableMap.constant _ environment.space input)))

/-- A propagation lane at one environment is probability's reweighting of the
increment kernel. -/
@[trust_claim] theorem propagate_lane_apply {proposal : (context, current) ⊢ Prob next}
    (proposalInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) nextType proposal)
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (incrementSafe : Meaning.Safe increment.value Set.univ) (input : Env base context) :
    (Weighting.sectionAt
        (propagateLaneFirstOrder environment currentType nextType proposalInterpretation increment
          incrementSafe).kernel
        input) =
      reweight
        (incrementKernel (Weighting.sectionAt proposalInterpretation.kernel input)
          (Weighting.sectionAtFinite proposalInterpretation.kernel_isSFinite input)
          (incrementAt environment currentType nextType increment input)
          (incrementAt_measurable environment currentType nextType increment input))
        (incrementKernelFinite _
          (incrementAt_measurable environment currentType nextType increment input)) := by
  apply Kernel.ext
  intro draw
  change ((propagateLaneFirstOrder environment currentType nextType proposalInterpretation
    increment incrementSafe).kernel (draw, input)) = _
  unfold propagateLane
  rw [FirstOrderInterpretation.kernel_bind_ret nextType
      (propagateValueEvidence environment currentType nextType increment).pure
      (propagateLaneFirstOrder environment currentType nextType proposalInterpretation increment
        incrementSafe)
      (propagateRetReading environment currentType nextType increment incrementSafe) (draw, input)
      (MeasurableMap.comp
        (propagateValueEvidence environment currentType nextType increment).measurable
        (Weighting.section_pair_measurable
          (environment := FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
          nextType.space (draw, input))),
    FirstOrderInterpretation.kernel_subst_apply _ proposalInterpretation
      (Weighting.valueSubstitution_measurable environment currentType).pure
      Weighting.valueSubstitution_safe,
    reweight_apply, incrementKernel_apply, Measure.map_comp]
  refine Weighting.map_congr_fun _ _ _ _
    ((congrArg (fun environmentValue => proposalInterpretation.kernel environmentValue)
        (Weighting.valueSubstitution_eval
          (Weighting.valueSubstitution_measurable environment currentType).pure draw input)).trans
      (Weighting.sectionAt_apply _ input draw.1).symm)
    fun value => ?_
  simp only [phrase_eval, Var.get]
  change (value, BinaryOp.eval base (.mul (d := .nonneg) (e := .nonneg) rfl) draw.2
      ((increment.value.subst incrementSubstitution).eval base _ (value, draw, input))) =
    (value, NNReal.mul draw.2 (increment.value.eval base increment.evidence.pure
      (value, draw.1, input)))
  rw [eval_subst_pure increment.evidence.pure incrementSubstitution
      (incrementSubstitution_measurable environment currentType nextType).pure,
    incrementSubstitution_eval]
  rfl
/-- Propagation over the population. -/
@[trust_claim] abbrev propagateProgram (count : Nat) (proposal : (context, current) ⊢ Prob next)
    (increment : (context, current, next) ⊢ ℝ≥0) :
    (context, populationTy count current) ⊢ Prob (populationTy count next) :=
  laneProgram count (propagateLane proposal increment)

/-- A propagation step whose increment is a sequential Radon-Nikodym weight
keeps the population invariant from the source target to the next target, at
safe readings of its proposal and increment. -/
@[trust_claim] theorem propagate_step_invariant (count : Nat) [NeZero count]
    {proposal : (context, current) ⊢ Prob next}
    (proposalInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) nextType proposal)
    (increment : Exact.Plan.ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (incrementSafe : Meaning.Safe increment.value Set.univ) (input : Env base context)
    {sourceTarget : Measure currentType.space} {nextTarget : Measure nextType.space}
    (rn : SeqRN sourceTarget nextTarget (Weighting.sectionAt proposalInterpretation.kernel input)
      (incrementAt environment currentType nextType increment input)) :
    StepInvariant (churchLanes count) (churchLanes count) sourceTarget nextTarget
      (Weighting.sectionAt
        (laneProgramFirstOrder environment currentType nextType count
          (propagateLaneFirstOrder environment currentType nextType proposalInterpretation increment
            incrementSafe)).kernel
        input) := by
  let lane := propagateLaneFirstOrder environment currentType nextType proposalInterpretation
    increment incrementSafe
  have marginals := laneMarginals_congr
    (lane_marginals_reading environment currentType nextType count
      (laneProgramFirstOrder environment currentType nextType count lane) lane input)
    (propagate_lane_apply environment currentType nextType proposalInterpretation increment
      incrementSafe input)
  exact step_invariant_of_seq_rn
    (Weighting.sectionAtFinite proposalInterpretation.kernel_isSFinite input)
    (incrementAt_measurable environment currentType nextType increment input) rn
    (lane_markov environment currentType nextType count lane input) marginals

/-! #### Rejuvenation -/

/-- One rejuvenation lane: move the lane's value and keep its weight. -/
@[trust_claim] def rejuvenateLane (move : (context, current) ⊢ Prob next) :
    (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0) :=
  ch% lane ⊢ do
    let moved ← move.subst Weighting.valueSubstitution
    pure (moved, lane.2)

private noncomputable def rejuvenateValueEvidence :
    ValueEvidence
      (FirstOrderContext.cons currentType
        (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
      (.product currentType (.real .nonneg)) (.pair (.var .head) (.snd (.var (.tail .head)))) :=
  ⟨_,
    (ValueMeasurable.pair
      (ValueMeasurable.var
        (FirstOrderContext.cons currentType
          (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
        .head)
      (ValueMeasurable.snd (leftType := currentType) (rightType := (.real .nonneg))
        (ValueMeasurable.var
          (FirstOrderContext.cons currentType
            (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment))
          (.tail .head))))⟩

/-- The rejuvenation lane is safe everywhere when its move is. -/
@[trust_claim] theorem rejuvenateLaneFirstOrder {move : (context, current) ⊢ Prob current}
    (moveInterpretation : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      currentType move) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
      (.product currentType (.real .nonneg)) (rejuvenateLane move) :=
  (moveInterpretation.subst _ Weighting.valueSubstitution Weighting.valueSubstitution_safe).bind
    (FirstOrderInterpretation.ret (rejuvenateValueEvidence environment currentType).pure)

/-- A rejuvenation lane at one environment is probability's `keepWeight`. -/
@[trust_claim] theorem rejuvenate_lane_apply {move : (context, current) ⊢ Prob current}
    (moveInterpretation : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      currentType move)
    (input : Env base context) :
    (Weighting.sectionAt
        (rejuvenateLaneFirstOrder environment currentType moveInterpretation).kernel input) =
      keepWeight (Weighting.sectionAt moveInterpretation.kernel input)
        (Weighting.sectionAtFinite moveInterpretation.kernel_isSFinite input) := by
  apply Kernel.ext
  intro draw
  change (rejuvenateLaneFirstOrder environment currentType moveInterpretation).kernel
    (draw, input) = _
  unfold rejuvenateLane
  rw [FirstOrderInterpretation.kernel_bind_ret currentType
      (rejuvenateValueEvidence environment currentType).pure
      (rejuvenateLaneFirstOrder environment currentType moveInterpretation)
      (FirstOrderInterpretation.ret (rejuvenateValueEvidence environment currentType).pure)
      (draw, input)
      (MeasurableMap.comp (rejuvenateValueEvidence environment currentType).measurable
        (Weighting.section_pair_measurable
          (environment := FirstOrderContext.cons (.product currentType (.real .nonneg)) environment)
          currentType.space (draw, input))),
    FirstOrderInterpretation.kernel_subst_apply _ moveInterpretation
      (Weighting.valueSubstitution_measurable environment currentType).pure
      Weighting.valueSubstitution_safe,
    keepWeight, reweight_apply, unitWeight_apply, Measure.map_comp]
  refine Weighting.map_congr_fun _ _ _ _
    ((congrArg (fun environmentValue => moveInterpretation.kernel environmentValue)
        (Weighting.valueSubstitution_eval
          (Weighting.valueSubstitution_measurable environment currentType).pure draw input)).trans
      (Weighting.sectionAt_apply _ input draw.1).symm)
    fun value => ?_
  simp only [phrase_eval, Var.get]
  change (value, draw.2) = (value, NNReal.mul draw.2 NNReal.one)
  rw [NNReal.mul_one]
/-- Rejuvenation over the population. -/
@[trust_claim] abbrev rejuvenateProgram (count : Nat) (move : (context, current) ⊢ Prob next) :
    (context, populationTy count current) ⊢ Prob (populationTy count next) :=
  laneProgram count (rejuvenateLane move)

/-- A rejuvenation by a kernel that leaves the target invariant keeps the
population invariant, at a safe reading of the move. -/
@[trust_claim] theorem rejuvenate_step_invariant (count : Nat) [NeZero count]
    {move : (context, current) ⊢ Prob current}
    (moveInterpretation : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      currentType move)
    (input : Env base context) {target : Measure currentType.space}
    (invariant : KernelInvariant target (Weighting.sectionAt moveInterpretation.kernel input)) :
    StepInvariant (churchLanes count) (churchLanes count) target target
      (Weighting.sectionAt
        (laneProgramFirstOrder environment currentType currentType count
          (rejuvenateLaneFirstOrder environment currentType moveInterpretation)).kernel
        input) := by
  let lane := rejuvenateLaneFirstOrder environment currentType moveInterpretation
  have marginals := laneMarginals_congr
    (lane_marginals_reading environment currentType currentType count
      (laneProgramFirstOrder environment currentType currentType count lane) lane input)
    (rejuvenate_lane_apply environment currentType moveInterpretation input)
  exact empirical_rejuvenate invariant
    (lane_markov environment currentType currentType count lane input) marginals

/-! #### Mapping every lane -/

/-- Reading a map at one lane's value: the map's head is the value of the lane
the tabulation indexes, and its other variables are the caller's. -/
@[trust_claim] def laneValueSubstitution (count : Nat) :
    Substitution (current :: context) (.index [count] :: populationTy count current :: context)
  | _, .head => ch% draws, index ⊢ (draws[index]).1
  | _, .tail boundVar => .var (.tail (.tail boundVar))

/-- Map every lane's value by a pure value and keep its weight. -/
@[trust_claim] def lanewiseProgram (count : Nat) (map : (context, current) ⊢ next) :
    (context, populationTy count current) ⊢ Prob (populationTy count next) :=
  ch% draws ⊢ pure (tabulate fun index =>
    (map.subst (laneValueSubstitution count), (draws[index]).2))

/-- The map read at one environment. -/
@[trust_claim] noncomputable def mapAt
    (map : Exact.Plan.ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (input : Env base context) : current.denote base → next.denote base :=
  fun value => map.eval (value, input)

@[trust_claim] theorem mapAt_measurable
    (map : Exact.Plan.ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (input : Env base context) :
    MeasurableMap currentType.space nextType.space
      (mapAt environment currentType nextType map input) :=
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
        exact ValueMeasurable.fst (rightType := (.real .nonneg))
          (ValueMeasurable.tensorIndex
            (ValueMeasurable.var
              (FirstOrderContext.cons (.index [count])
                (FirstOrderContext.cons (populationType count currentType) environment))
              (.tail .head))
            (ValueMeasurable.var _ .head))
    | tail boundVar =>
        exact ValueMeasurable.var
          (FirstOrderContext.cons (.index [count])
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
  cases boundVar with
  | head =>
      change Phrase.eval base (Val.fst (Val.tensorIndex (Val.var (.tail .head)) (Val.var .head))) _ _ = _
      simp only [phrase_eval, Var.get]
  | tail boundVar =>
      change Phrase.eval base (Val.var (.tail (.tail boundVar))) _ _ = _
      simp only [phrase_eval, Var.get]

private noncomputable def lanewiseValueEvidence (count : Nat)
    (map : Exact.Plan.ChurchValue (FirstOrderContext.cons currentType environment) nextType) :=
  (show ValueEvidence (FirstOrderContext.cons (populationType count currentType) environment)
    (populationType count nextType) _
    from ⟨_,
      (ValueMeasurable.tabulate (ValueMeasurable.pair
        (ValueMeasurable.subst map.evidence.measurable (laneValueSubstitution count)
          (laneValueSubstitution_measurable environment currentType count).pure
          (laneValueSubstitution_measurable environment currentType count).measurable)
        (ValueMeasurable.snd (leftType := currentType) (rightType := (.real .nonneg))
          (ValueMeasurable.tensorIndex
            (ValueMeasurable.var
              (FirstOrderContext.cons (.index [count])
                (FirstOrderContext.cons (populationType count currentType) environment))
              (.tail .head))
            (ValueMeasurable.var _ .head)))))⟩)

/-- Every image of the lane-value substitution is safe everywhere. -/
@[trust_claim] theorem laneValueSubstitution_safe (count : Nat) :
    ∀ {replacement : Ty} (boundVar : Var (current :: context) replacement),
      Meaning.Safe (laneValueSubstitution (context := context) count boundVar) Set.univ
  | _, .head =>
      Meaning.Safe.projectFirst (Meaning.Safe.tensorIndex (Meaning.Safe.var _) (Meaning.Safe.var _))
  | _, .tail _ => Meaning.Safe.var _

/-- The mapped population is safe everywhere when its map is. -/
@[trust_claim] theorem lanewiseFirstOrder (count : Nat)
    (map : Exact.Plan.ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (mapSafe : Meaning.Safe map.value Set.univ) :
    FirstOrderInterpretation (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) (lanewiseProgram count map.value) :=
  ⟨Meaning.Safe.ret (Meaning.Safe.tabulate (Meaning.Safe.pair
    (Meaning.Safe.subst map.value (laneValueSubstitution count) (laneValueSubstitution_safe count)
      mapSafe)
    (Meaning.Safe.projectSecond
      (Meaning.Safe.tensorIndex (Meaning.Safe.var _) (Meaning.Safe.var _)))))⟩

@[trust_claim] theorem population_bind_kernel (count : Nat)
    {program : context ⊢ Prob (populationTy count current)}
    {step : (context, populationTy count current) ⊢ Prob (populationTy count next)}
    (population : FirstOrderInterpretation environment (populationType count currentType) program)
    (stepMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) step)
    (input : Env base context) :
    ((population.bind stepMeaning).kernel) input =
      ((population.kernel) input).bind (Weighting.sectionAt stepMeaning.kernel input) :=
  FirstOrderInterpretation.kernel_bind_apply (populationType count currentType)
    (population.bind stepMeaning) stepMeaning input

@[trust_claim] theorem population_weighted_bind_kernel (count : Nat)
    {program : context ⊢ Prob (populationTy count current)}
    {step : (context, populationTy count current) ⊢ Prob (next × ℝ≥0)}
    (population : FirstOrderInterpretation environment (populationType count currentType) program)
    (stepMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count currentType) environment)
      (.product nextType (.real .nonneg)) step)
    (input : Env base context) :
    ((population.bind stepMeaning).kernel) input =
      ((population.kernel) input).bind ((Weighting.sectionAt stepMeaning.kernel input)) :=
  FirstOrderInterpretation.kernel_bind_apply (populationType count currentType)
    (population.bind stepMeaning) stepMeaning input

/-- Mapping every lane is probability's deterministic `lanewise` step, at any safe
reading of the mapped program. -/
@[trust_claim] theorem lanewise_apply (count : Nat)
    (map : Exact.Plan.ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (mapped : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) (lanewiseProgram count map.value))
    (input : Env base context) :
    Weighting.sectionAt mapped.kernel input =
      Kernel.deterministic (lanewise (mapAt environment currentType nextType map input))
        (lanewise_measurable (mapAt_measurable environment currentType nextType map input)) := by
  apply Kernel.ext
  intro draws
  have native : mapped.kernel (draws, input) =
      Measure.dirac (populationType count nextType).space
        (lanewise (mapAt environment currentType nextType map input) draws) := by
    refine (FirstOrderInterpretation.kernel_ret_eval
        (lanewiseValueEvidence environment currentType nextType count map).pure mapped
        (draws, input)).trans
      ?_
    refine congrArg (Measure.dirac _) (funext fun index => ?_)
    simp only [phrase_eval, Var.get]
    change ((map.value.subst (laneValueSubstitution count)).eval base _ (index, draws, input),
        (draws index).2) = (map.value.eval base map.evidence.pure ((draws index).1, input),
        (draws index).2)
    rw [eval_subst_pure map.evidence.pure (laneValueSubstitution count)
        (laneValueSubstitution_measurable environment currentType count).pure,
      laneValueSubstitution_eval]

  exact native
/-- The mapped population is safe everywhere when the population and the map
are. -/
@[trust_claim] theorem lanewiseBoundFirstOrder (count : Nat)
    (map : Exact.Plan.ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (mapSafe : Meaning.Safe map.value Set.univ)
    {program : context ⊢ Prob (populationTy count current)}
    (population : FirstOrderInterpretation environment (populationType count currentType) program) :
    FirstOrderInterpretation environment (populationType count nextType)
      (.bind program (lanewiseProgram count map.value)) :=
  population.bind (lanewiseFirstOrder environment currentType nextType count map mapSafe)

/-- The mapped population read from the population's safe reading has the
population's kernel pushed forward along the map. -/
@[trust_claim] theorem lanewise_delivers (count : Nat)
    (map : Exact.Plan.ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (mapSafe : Meaning.Safe map.value Set.univ)
    {program : context ⊢ Prob (populationTy count current)}
    (population : FirstOrderInterpretation environment (populationType count currentType) program)
    (input : Env base context) :
    ((lanewiseBoundFirstOrder environment currentType nextType count map mapSafe population).kernel)
        input =
      ((population.kernel) input).map (lanewise (mapAt environment currentType nextType map input))
        (lanewise_measurable (mapAt_measurable environment currentType nextType map input)) := by
  let mapped := lanewiseFirstOrder environment currentType nextType count map mapSafe
  rw [population_bind_kernel environment currentType nextType count population mapped input,
    lanewise_apply environment currentType nextType count map mapped input]
  exact Measure.bind_deterministic _ _ _

/-- The draws bound to a step, read from the sampler's and the step's safe
readings, are invariant for the step's target at an input where the sampler is
properly weighted and the step is invariant. -/
@[trust_claim] theorem replicate_step_delivers (count : Nat) [NeZero count]
    {draw : context ⊢ Prob (current × ℝ≥0)}
    {step : (context, populationTy count current) ⊢ Prob (populationTy count next)}
    (sampler : FirstOrderInterpretation environment (.product currentType (.real .nonneg)) draw)
    (stepMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) step)
    {first : Measure currentType.space} {second : Measure nextType.space} {input : Env base context}
    (properlyWeighted : ProperlyWeighted first ((sampler.kernel) input))
    (invariant : StepInvariant (churchLanes count) (churchLanes count) first second
      (Weighting.sectionAt stepMeaning.kernel input)) :
    EmpiricalInvariant (churchLanes count) second
      (((FirstOrderInterpretation.bind (MonteCarlo.drawsFirstOrder count sampler)
          stepMeaning).kernel)
        input) := by
  have moved := invariant _
    (replicate_delivers count sampler properlyWeighted)
  exact (congrArg (EmpiricalInvariant (churchLanes count) second)
      (population_bind_kernel environment currentType nextType count
        (MonteCarlo.drawsFirstOrder count sampler) stepMeaning input)).mpr
    moved

export RePPL.Inference.MCMC.Then (thenProgram thenFirstOrder then_kernel)

/-! #### SMCP3 -/

variable {auxiliary reverse : Ty} (auxiliaryType : FirstOrder auxiliary)
  (reverseType : FirstOrder reverse)

/-- The SMCP3 proposal on the extended space: draw the forward auxiliary, then
transform the value and the auxiliary. -/
@[trust_claim] def smcp3ProposalProgram (forward : (context, current) ⊢ Prob auxiliary)
    (transform : (context, current, auxiliary) ⊢ next × reverse) :
    (context, current) ⊢ Prob (next × reverse) :=
  ch% do
    let auxiliaryValue ← forward
    pure transform

/-- The SMCP3 increment: the extended density at the transformed point. It does
not read the lane's value. -/
@[implicit_reducible, trust_claim] def smcp3Increment (density : (context, next × reverse) ⊢ ℝ≥0) :
    (context, current, next × reverse) ⊢ ℝ≥0 :=
  density.rename (Renaming.lift (Renaming.weaken current))

/-- One SMCP3 step over the population: propagate to the extended point with
the density as the increment, then forget the reverse auxiliary. -/
@[trust_claim] def smcp3Program (count : Nat) (forward : (context, current) ⊢ Prob auxiliary)
    (transform : (context, current, auxiliary) ⊢ next × reverse)
    (density : (context, next × reverse) ⊢ ℝ≥0) :
    (context, populationTy count current) ⊢ Prob (populationTy count next) :=
  thenProgram
    (propagateProgram count (smcp3ProposalProgram forward transform) (smcp3Increment density))
    (lanewiseProgram count (ch% extended ⊢ extended.1))

/-- The transform read at one environment. -/
@[trust_claim] noncomputable def transformAt
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (input : Env base context) :
    current.denote base × auxiliary.denote base → next.denote base × reverse.denote base :=
  fun pair => transform.eval (pair.2, pair.1, input)

@[trust_claim] theorem transformAt_measurable
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (input : Env base context) :
    MeasurableMap (Space.product currentType.space auxiliaryType.space)
      (Space.product nextType.space reverseType.space)
      (transformAt environment currentType nextType auxiliaryType reverseType transform input) :=
  MeasurableMap.comp transform.evidence.measurable
    (Space.pair_measurable (Space.second_measurable _ _)
      (Space.pair_measurable (Space.first_measurable _ _)
        (MeasurableMap.constant _ environment.space input)))

/-- The extended density read at one environment. -/
@[trust_claim] noncomputable def densityAt
    (density : Exact.Plan.ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      (.real .nonneg))
    (input : Env base context) : next.denote base × reverse.denote base → NNReal :=
  fun pair => density.eval (pair, input)

@[trust_claim] theorem densityAt_measurable
    (density : Exact.Plan.ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      (.real .nonneg))
    (input : Env base context) :
    MeasurableMap (Space.product nextType.space reverseType.space) nonnegativeBorel
      (densityAt environment nextType reverseType density input) :=
  MeasurableMap.comp (density.evidence.measurable)
    (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ environment.space input))

/-- The SMCP3 proposal is safe everywhere when its forward draw and its
transform are. -/
@[trust_claim] theorem smcp3ProposalFirstOrder {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      auxiliaryType forward)
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (transformSafe : Meaning.Safe transform.value Set.univ) :
    FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      (.product nextType reverseType) (smcp3ProposalProgram forward transform.value) :=
  forwardMeaning.bind ⟨Meaning.Safe.ret transformSafe⟩

/-- The SMCP3 increment, with the density's evidence renamed beneath the lane's
value. -/
@[implicit_reducible, trust_claim] noncomputable def smcp3IncrementValue
    (density : Exact.Plan.ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      (.real .nonneg)) :
    Exact.Plan.ChurchValue
      (FirstOrderContext.cons (.product nextType reverseType)
        (FirstOrderContext.cons currentType environment))
      (.real .nonneg) :=
  ⟨smcp3Increment density.value,
    ⟨(density.value.admitted_rename (Renaming.lift (Renaming.weaken current))).trans
        density.evidence.pure,
      ValueMeasurable.rename density.evidence.measurable _
        (Renaming.lift (Renaming.weaken current))⟩⟩

/-- Forget the reverse auxiliary. -/
@[trust_claim] noncomputable def forgetReverse :
    Exact.Plan.ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      nextType :=
  ⟨ch% extended ⊢ extended.1, ⟨by
        change Phrase.admitted _ = true
        simp [Phrase.admitted, Ty.total, nextType.total, reverseType.total],
      ValueMeasurable.fst (rightType := reverseType)
        (ValueMeasurable.var (FirstOrderContext.cons (.product nextType reverseType) environment)
          .head)⟩⟩

/-- Forgetting the reverse auxiliary reads the first component. -/
@[trust_claim] theorem mapAt_forgetReverse (input : Env base context) :
    mapAt environment (.product nextType reverseType) nextType
        (forgetReverse environment nextType reverseType) input = Prod.fst := funext fun value => by
  show Phrase.eval base (Val.fst (Val.var .head)) _ (value, input) = value.1
  simp only [phrase_eval, Var.get]

/-- The SMCP3 proposal at one environment is probability's. -/
@[trust_claim] theorem smcp3ProposalFirstOrder_section
    {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      auxiliaryType forward)
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (transformSafe : Meaning.Safe transform.value Set.univ) (input : Env base context) :
    Weighting.sectionAt
        (smcp3ProposalFirstOrder environment currentType nextType auxiliaryType reverseType
          forwardMeaning transform transformSafe).kernel
        input =
      smcp3Proposal (Weighting.sectionAt forwardMeaning.kernel input)
        (Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input)
        (transformAt environment currentType nextType auxiliaryType reverseType transform input)
        (transformAt_measurable environment currentType nextType auxiliaryType reverseType transform
          input) := by
  apply Kernel.ext
  intro value
  refine (Weighting.sectionAt_apply _ input value).trans ?_
  refine (FirstOrderInterpretation.kernel_bind_ret auxiliaryType transform.evidence.pure
      (smcp3ProposalFirstOrder environment currentType nextType auxiliaryType reverseType
        forwardMeaning transform transformSafe)
      ⟨Meaning.Safe.ret transformSafe⟩ (value, input)
      (MeasurableMap.comp transform.evidence.measurable
        (Weighting.section_pair_measurable
          (environment := FirstOrderContext.cons currentType environment) auxiliaryType.space
          (value, input)))).trans
    ?_
  rw [Probability.Inference.smcp3Proposal_apply]
  exact Weighting.map_congr_fun _ _ _ _ (Weighting.sectionAt_apply _ input value).symm fun _ => rfl

/-- The SMCP3 increment reads the density at the proposed point. -/
@[trust_claim] theorem smcp3_increment_eval
    (density : Exact.Plan.ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      (.real .nonneg))
    (input : Env base context) :
    incrementAt environment currentType (.product nextType reverseType)
        (smcp3IncrementValue environment currentType nextType reverseType density) input =
      fun pair => densityAt environment nextType reverseType density input pair.2 := by
  funext pair
  change (density.value.rename (Renaming.lift (Renaming.weaken current))).eval base _
      (pair.2, pair.1, input) = density.value.eval base density.evidence.pure (pair.2, input)
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [Renaming.eval_lift, Renaming.eval_weaken]

/-- The SMCP3 increment is safe everywhere when its density is. -/
@[trust_claim] theorem smcp3Increment_safe
    (density : Exact.Plan.ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ) :
    Meaning.Safe (smcp3IncrementValue environment currentType nextType reverseType density).value
      Set.univ :=
  Meaning.Safe.rename density.value _ densitySafe

/-- Forgetting the reverse auxiliary is safe everywhere. -/
@[trust_claim] theorem forgetReverse_safe :
    Meaning.Safe (forgetReverse environment nextType reverseType).value Set.univ :=
  Meaning.Safe.projectFirst (Meaning.Safe.var _)

/-- One SMCP3 step is safe everywhere when its forward draw, transform and
density are. -/
@[trust_claim] theorem smcp3FirstOrder (count : Nat) {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      auxiliaryType forward)
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (transformSafe : Meaning.Safe transform.value Set.univ)
    (density : Exact.Plan.ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ) :
    FirstOrderInterpretation (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count nextType) (smcp3Program count forward transform.value density.value) :=
  thenFirstOrder environment (populationType count currentType)
    (middleType := populationType count (.product nextType reverseType))
    (finalType := populationType count nextType)
    (laneProgramFirstOrder environment currentType (.product nextType reverseType) count
      (propagateLaneFirstOrder environment currentType (.product nextType reverseType)
        (smcp3ProposalFirstOrder environment currentType nextType auxiliaryType reverseType
          forwardMeaning transform transformSafe)
        (smcp3IncrementValue environment currentType nextType reverseType density)
        (smcp3Increment_safe environment currentType nextType reverseType density densitySafe)))
    (lanewiseFirstOrder environment (.product nextType reverseType) nextType count
      (forgetReverse environment nextType reverseType)
      (forgetReverse_safe environment nextType reverseType))

/-- An SMCP3 step at one environment is its propagation, then the lanewise
first projection. -/
@[trust_claim] theorem smcp3_apply (count : Nat) {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      auxiliaryType forward)
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (transformSafe : Meaning.Safe transform.value Set.univ)
    (density : Exact.Plan.ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ) (input : Env base context) :
    Weighting.sectionAt
        (smcp3FirstOrder environment currentType nextType auxiliaryType reverseType count
          forwardMeaning transform transformSafe density densitySafe).kernel
        input =
      (Weighting.sectionAt
          (laneProgramFirstOrder environment currentType (.product nextType reverseType) count
            (propagateLaneFirstOrder environment currentType (.product nextType reverseType)
              (smcp3ProposalFirstOrder environment currentType nextType auxiliaryType reverseType
                forwardMeaning transform transformSafe)
              (smcp3IncrementValue environment currentType nextType reverseType density)
              (smcp3Increment_safe environment currentType nextType reverseType density
                densitySafe))).kernel
          input).comp
        (Kernel.deterministic
          (lanewise (mapAt environment (.product nextType reverseType) nextType
            (forgetReverse environment nextType reverseType) input))
          (lanewise_measurable (mapAt_measurable environment (.product nextType reverseType)
            nextType (forgetReverse environment nextType reverseType) input))) :=
  (then_kernel environment (populationType count currentType)
      (middleType := populationType count (.product nextType reverseType))
      (finalType := populationType count nextType) _ _ _ input).trans
    (congrArg (Kernel.comp _)
      (lanewise_apply environment (.product nextType reverseType) nextType count
        (forgetReverse environment nextType reverseType)
        (lanewiseFirstOrder environment (.product nextType reverseType) nextType count
          (forgetReverse environment nextType reverseType)
          (forgetReverse_safe environment nextType reverseType))
        input))

/-- An SMCP3 step whose extended target is the density times the
pushed-forward proposal keeps the population invariant from the source target
to the next target, at safe readings of its parts. -/
@[trust_claim] theorem smcp3_step_invariant (count : Nat) [NeZero count]
    {forward : (context, current) ⊢ Prob auxiliary}
    (forwardMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      auxiliaryType forward)
    (transform : Exact.Plan.ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (transformSafe : Meaning.Safe transform.value Set.univ)
    (density : Exact.Plan.ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
      (.real .nonneg))
    (densitySafe : Meaning.Safe density.value Set.univ) (input : Env base context)
    {sourceTarget : Measure currentType.space} {nextTarget : Measure nextType.space}
    {backward : Kernel nextType.space reverseType.space}
    (backwardMarkov : ∀ value, Measure.IsProbability (backward value))
    (backwardFinite : Kernel.IsSFinite backward)
    (answer : nextTarget.semiproduct backward backwardFinite =
      ((sourceTarget.semiproduct (Weighting.sectionAt forwardMeaning.kernel input)
            (Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input)).map
          (transformAt environment currentType nextType auxiliaryType reverseType transform input)
          (transformAt_measurable environment currentType nextType auxiliaryType reverseType
            transform input)).withDensity
        (fun pair =>
          ENNReal.finite (densityAt environment nextType reverseType density input pair))) :
    StepInvariant (churchLanes count) (churchLanes count) sourceTarget nextTarget
      (Weighting.sectionAt
        (smcp3FirstOrder environment currentType nextType auxiliaryType reverseType count
          forwardMeaning transform transformSafe density densitySafe).kernel
        input) := by
  let proposal := smcp3ProposalFirstOrder environment currentType nextType auxiliaryType reverseType
    forwardMeaning transform transformSafe
  let incrementSafe :=
    smcp3Increment_safe environment currentType nextType reverseType density densitySafe
  let lane := propagateLaneFirstOrder environment currentType (.product nextType reverseType)
    proposal (smcp3IncrementValue environment currentType nextType reverseType density)
    incrementSafe
  refine (congrArg (StepInvariant (churchLanes count) (churchLanes count) sourceTarget nextTarget)
      (smcp3_apply environment currentType nextType auxiliaryType reverseType count forwardMeaning
        transform transformSafe density densitySafe input)).mpr
    ?_
  simp only [mapAt_forgetReverse]
  exact step_invariant_of_smcp3 backwardMarkov
    (Weighting.sectionAtFinite forwardMeaning.kernel_isSFinite input) backwardFinite
    (transformAt_measurable environment currentType nextType auxiliaryType reverseType transform
      input)
    (densityAt_measurable environment nextType reverseType density input) answer
    (lane_markov environment currentType (.product nextType reverseType) count lane input)
    (laneMarginals_congr
      (lane_marginals_reading environment currentType (.product nextType reverseType) count
        (laneProgramFirstOrder environment currentType (.product nextType reverseType) count lane)
        lane input)
      ((propagate_lane_apply environment currentType (.product nextType reverseType) proposal
          (smcp3IncrementValue environment currentType nextType reverseType density) incrementSafe
          input).trans
        (reweight_increment_congr
          (smcp3ProposalFirstOrder_section environment currentType nextType auxiliaryType
            reverseType forwardMeaning transform transformSafe input)
          (smcp3_increment_eval environment currentType nextType reverseType density input))))

/-! #### Lane programs from safe readings

The lane laws at safe readings. A pure value the caller supplies to a lane (an
increment, a map, a transform or a density) comes with its safety everywhere;
the lane's fixed values are safe by their syntax. -/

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
  ch% draws ⊢ tabulate fun index => (draws[index]).2

/-- The total weight `W = Σ_i w_i`. -/
@[trust_claim] def totalWeightValue : (context, populationTy count ty) ⊢ ℝ≥0 :=
  ch% sum (weightsValue count)

/-- The mean weight `W/N`. -/
@[trust_claim] def meanWeightValue : (context, populationTy count ty) ⊢ ℝ≥0 :=
  ch% mean (weightsValue count)

/-- `inr ()` when the total weight is positive, and `inl ()` when it is zero. -/
@[trust_claim] def positiveTotalValue : (context, populationTy count ty) ⊢ Option Unit :=
  ch% if (0 : ℝ) < toReal (totalWeightValue count) then inr () else inl ()

/-- Every child takes its ancestor's value at the mean weight. The context is
the ancestors, then the population. -/
@[trust_claim] def gatherValue :
    (context, populationTy count ty, Fin [count]^[count]) ⊢ populationTy count ty :=
  ch% draws, ancestors ⊢ tabulate fun lane =>
    ((draws[ancestors[lane]]).1, (meanWeightValue count).rename
      (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
        (Renaming.weaken (.index [count]))))

variable [NeZero count]

/-- One child's ancestor: the derived categorical call at the parent weights.
At zero total weight the draw is uniform over the lanes, and
`ancestorsProgram`'s guard never reaches it. The context is the child's index,
then the population. -/
@[trust_claim] def ancestorDraw :
    (context, populationTy count ty, Fin [count]) ⊢ Prob (Fin [count]) :=
  ch% draws, child ⊢
    Distributions.Categorical.Code.code count (weightsValue count draws)

/-- Every child's ancestor. At zero total weight the parents are the identity.
Both branches bind the unit payload of the guard. -/
@[trust_claim] def ancestorsProgram :
    (context, populationTy count ty) ⊢ Prob (Fin [count]^[count]) :=
  ch% match positiveTotalValue count with
    | inl absent => pure (tabulate fun index => index)
    | inr positive => vmap (tabulate fun (index : Fin [count]) => index) fun index =>
        (ancestorDraw count).rename (Renaming.lift (Renaming.weaken .unit))

/-- Resampling: draw the ancestors, then gather. -/
@[trust_claim] def resampleProgram :
    (context, populationTy count ty) ⊢ Prob (populationTy count ty) :=
  ch% do
    let ancestors ← ancestorsProgram count
    pure (gatherValue count)

/-- The population's weights, as a measurable tensor. -/
@[trust_claim] noncomputable def weightsEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment)
      (.tensor [count] (.real .nonneg)) (weightsValue count) :=
  ⟨_,
    ValueMeasurable.tabulate (ValueMeasurable.snd (leftType := result)
      (rightType := (.real .nonneg))
      (ValueMeasurable.tensorIndex
        (ValueMeasurable.var
          (FirstOrderContext.cons (.index [count])
            (FirstOrderContext.cons (populationType count result) environment))
          (.tail .head))
        (ValueMeasurable.var _ .head)))⟩

/-- The guard on a positive total weight. -/
@[trust_claim] noncomputable def positiveTotalEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment)
      (.sum .unit .unit) (positiveTotalValue count) :=
  ⟨_,
    ValueMeasurable.ite (result := .sum .unit .unit)
      (ValueMeasurable.binary (.lt .all) (ValueMeasurable.literal _ (.real .all) ⟨0, rfl⟩)
        (ValueMeasurable.unary (.widen (e := .all)
            (by decide))
          (ValueMeasurable.reduce (elementType := (.real .nonneg)) .sum (.real .nonneg rfl)
            (weightsEvidence count environment result).measurable)))
      (ValueMeasurable.inr (rightType := .unit) .unit
        (ValueMeasurable.unit (FirstOrderContext.cons (populationType count result) environment)))
      (ValueMeasurable.inl (leftType := .unit) .unit
        (ValueMeasurable.unit (FirstOrderContext.cons (populationType count result) environment)))⟩

/-- The mean weight, as a measurable value. -/
@[trust_claim] noncomputable def meanWeightEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment) (.real .nonneg)
      (meanWeightValue count) :=
  ⟨_,
    ValueMeasurable.binary (resultType := .real .nonneg) (.mul rfl)
      (ValueMeasurable.literal _ (.real .nonneg)
        ⟨Shape.reciprocalCount [count], Shape.reciprocalCount_nonneg [count]⟩)
      (ValueMeasurable.reduce (elementType := (.real .nonneg)) .sum (.real .nonneg rfl)
        (weightsEvidence count environment result).measurable)⟩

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
@[trust_claim] theorem map_listSum {γ δ : Type} {space : Space γ} {target : Space δ}
    (function : γ → δ) (measurable : MeasurableMap space target function) :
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

/-- The Church sum over a population's lanes is probability's lane sum. -/
@[trust_claim] theorem nnrealReduce_sum (values : Shape.Index [count] → NNReal) :
    base.reduceAt (shape := [count]) .sum .nonneg rfl values =
      NNReal.additiveLaws.listSum ((churchLanes count).list.map values) := by
  show Shape.fold NNReal.add (NNReal.ofRat 0 (by decide)) values = _
  rw [NNReal.ofRat_zero]
  exact Shape.fold_eq_listSum NNReal.additiveLaws values

/-- The reciprocal count of the lanes is probability's share. -/
@[trust_claim] theorem reciprocalCount_share :
    NNReal.ofRat (Shape.reciprocalCount [count])
        (Domain.holdsRat_nonneg (Shape.reciprocalCount_nonneg [count])) =
      (churchLanes count).share := by
  unfold Lanes.share
  congr 1
  change Rat.divInt 1 ((Shape.enumerate [count]).length : Int) =
    (((Shape.enumerate [count]).length : Nat) : Rat)⁻¹
  rw [Rat.divInt_eq_div, Rat.intCast_one, Rat.intCast_natCast, Rat.div_def, Rat.one_mul]

/-- The total weight the Church value computes is probability's. -/
@[trust_claim] theorem totalWeight_eval
    (pure : Pure (totalWeightValue (ty := ty) (context := context) count))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    (totalWeightValue count).eval base pure (draws, input) =
      totalWeight (churchLanes count) draws := by
  simp only [totalWeightValue, weightsValue, phrase_eval, Var.get]
  exact nnrealReduce_sum count _

/-- The mean weight the Church value computes is probability's. -/
@[trust_claim] theorem meanWeight_eval
    (pure : Pure (meanWeightValue (ty := ty) (context := context) count))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    (meanWeightValue count).eval base pure (draws, input) =
      meanWeight (churchLanes count) draws := by
  simp only [meanWeightValue, Val.mean, weightsValue, phrase_eval, Var.get]
  change NNReal.mul (NNReal.ofRat (Shape.reciprocalCount [count])
      (Domain.holdsRat_nonneg (Shape.reciprocalCount_nonneg [count])))
      (base.reduceAt .sum .nonneg rfl fun index => (draws index).2) =
    NNReal.mul (churchLanes count).share
      (NNReal.additiveLaws.listSum ((churchLanes count).list.map fun index => (draws index).2))
  rw [nnrealReduce_sum, reciprocalCount_share]

/-- The comparison `0 < W` is false at zero total weight. -/
@[trust_claim] theorem positiveTotal_test_zero
    (draws : Shape.Index [count] → ty.denote base × NNReal)
    (zero : totalWeight (churchLanes count) draws = NNReal.zero) :
    boolIndicator
        (fun value => Dedekind.lt value (NNReal.toReal (totalWeight (churchLanes count) draws)))
        (base.rat 0) = false := by
  show boolIndicator
      (fun value => Dedekind.lt value (NNReal.toReal (totalWeight (churchLanes count) draws)))
      (Dedekind.selection.ofRat 0) = false
  simp only [boolIndicator, decide_eq_false_iff_not]
  rw [zero, NNReal.toReal_zero, Dedekind.ofRat_zero]
  exact Dedekind.lt_irrefl _

/-- The comparison `0 < W` is true at positive total weight. -/
@[trust_claim] theorem positiveTotal_test_positive
    (draws : Shape.Index [count] → ty.denote base × NNReal)
    (positive : totalWeight (churchLanes count) draws ≠ NNReal.zero) :
    boolIndicator
        (fun value => Dedekind.lt value (NNReal.toReal (totalWeight (churchLanes count) draws)))
        (base.rat 0) = true := by
  show boolIndicator
      (fun value => Dedekind.lt value (NNReal.toReal (totalWeight (churchLanes count) draws)))
      (Dedekind.selection.ofRat 0) = true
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
  simp only [phrase_eval, BinaryOp.eval, UnaryOp.eval, LiteralForm.denote]
  rw [totalWeight_eval count]
  have tested : base.lt (base.rat 0) (totalWeight (churchLanes count) draws).val = false := by
    simpa only [base, NNReal.toReal] using positiveTotal_test_zero count draws zero
  rw [tested]

/-- At positive total weight the guard selects the categorical draw. -/
@[trust_claim] theorem positiveTotal_eval_positive
    (pure : Pure (positiveTotalValue (ty := ty) (context := context) count))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context)
    (positive : totalWeight (churchLanes count) draws ≠ NNReal.zero) :
    (positiveTotalValue count).eval base pure (draws, input) = Sum.inr () := by
  unfold positiveTotalValue
  simp only [phrase_eval, BinaryOp.eval, UnaryOp.eval, LiteralForm.denote]
  rw [totalWeight_eval count]
  have tested : base.lt (base.rat 0) (totalWeight (churchLanes count) draws).val = true := by
    simpa only [base, NNReal.toReal] using positiveTotal_test_positive count draws positive
  rw [tested]

omit [NeZero count] in
/-- The weights the Church value reads are the population's. -/
@[trust_claim] theorem weights_eval
    (pure : Pure (weightsValue (ty := ty) (context := context) count))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    (weightsValue count).eval base pure (draws, input) = fun lane => (draws lane).2 := by
  simp only [weightsValue, phrase_eval, Var.get] <;> rfl

omit [NeZero count] in
/-- The population's weights are safe everywhere. -/
@[trust_claim] theorem weightsValue_safe :
    Meaning.Safe (weightsValue (ty := ty) (context := context) count) Set.univ :=
  Meaning.Safe.tabulate (Meaning.Safe.projectSecond
    (Meaning.Safe.tensorIndex (Meaning.Safe.var _) (Meaning.Safe.var _)))

/-- One child's ancestor draw is safe everywhere. -/
@[trust_claim] theorem ancestorDrawFirstOrder (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    FirstOrderInterpretation
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count result) environment))
      (.index [count]) (ancestorDraw count) :=
  ⟨Distributions.Categorical.Law.code_safe
      (Meaning.Safe.rename _ (Renaming.weaken (.index [count])) (weightsValue_safe count))⟩

/-- One child's ancestor draw is the lane draw at the parent weights: the
categorical law of the weights, and uniform at total weight zero. -/
@[trust_claim] theorem ancestorDraw_law (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) (child : Shape.Index [count]) :
    (ancestorDrawFirstOrder count environment result).kernel (child, draws, input) =
      laneDraw count fun lane => (draws lane).2 := by
  unfold ancestorDraw
  rw [Distributions.Categorical.Law.code_reading
      (((weightsValue (ty := ty) (context := context) count).admitted_rename
          (Renaming.weaken (.index [count]))).trans
        (weightsEvidence count environment result).pure)
      (ancestorDrawFirstOrder count environment result)]
  change laneDraw count (((weightsValue (ty := ty) (context := context) count).rename
    (Renaming.weaken (.index [count]))).eval base _ (child, draws, input)) = _
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [Renaming.eval_weaken, weights_eval]

omit [NeZero count] in
/-- The identity parents the ancestors return at zero total weight are safe
everywhere. -/
@[trust_claim] theorem ancestorsIdentity (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    FirstOrderInterpretation
      (FirstOrderContext.cons .unit
        (FirstOrderContext.cons (populationType count result) environment))
      (.tensor [count] (.index [count])) (.ret (.tabulate (.var .head))) :=
  FirstOrderInterpretation.ret (value := _)
    (show ValueEvidence _ _ _
      from ⟨_,
        MonteCarlo.index_tensor_measurable
          (environment := FirstOrderContext.cons .unit
            (FirstOrderContext.cons (populationType count result) environment))
          count⟩).pure

/-- Every child's categorical ancestor draw, at positive total weight, is safe
everywhere. -/
@[trust_claim] theorem ancestorsDraws (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    FirstOrderInterpretation
      (FirstOrderContext.cons .unit
        (FirstOrderContext.cons (populationType count result) environment))
      (.tensor [count] (.index [count]))
      (.vmap (.tabulate (.var .head))
        ((ancestorDraw count).rename (Renaming.lift (Renaming.weaken .unit)))) :=
  FirstOrderInterpretation.vmap (.index [count]) (FirstOrder.index [count]).total
    ((ancestorDrawFirstOrder count environment result).rename
      (Renaming.lift (Renaming.weaken .unit))
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons .unit
          (FirstOrderContext.cons (populationType count result) environment))))

/-- The ancestors are safe everywhere. -/
@[trust_claim] theorem ancestorsFirstOrder (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    FirstOrderInterpretation (FirstOrderContext.cons (populationType count result) environment)
      (.tensor [count] (.index [count])) (ancestorsProgram count) :=
  FirstOrderInterpretation.sumCases .unit .unit (scrutinee := _)
    (positiveTotalEvidence count environment result).pure
    (ancestorsIdentity count environment result) (ancestorsDraws count environment result)

/-- The gather, as a measurable value: each child takes its ancestor's value at
the mean weight. -/
@[trust_claim] noncomputable def gatherEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence
      (FirstOrderContext.cons (.tensor [count] (.index [count]))
        (FirstOrderContext.cons (populationType count result) environment))
      (populationType count result) (gatherValue count) :=
  let childEnvironment := FirstOrderContext.cons (.index [count])
    (FirstOrderContext.cons (.tensor [count] (.index [count]))
      (FirstOrderContext.cons (populationType count result) environment))
  ⟨_,
    ValueMeasurable.tabulate (ValueMeasurable.pair
      (ValueMeasurable.fst (leftType := result) (rightType := (.real .nonneg))
        (ValueMeasurable.tensorIndex (elementType := .product result (.real .nonneg))
          (ValueMeasurable.var childEnvironment (.tail (.tail .head)))
          (ValueMeasurable.tensorIndex (elementType := .index [count])
            (ValueMeasurable.var childEnvironment (.tail .head))
            (ValueMeasurable.var childEnvironment .head))))
      (ValueMeasurable.rename (meanWeightEvidence count environment result).measurable
        childEnvironment
        (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
          (Renaming.weaken (.index [count])))))⟩

/-- The resampler is safe everywhere. -/
@[trust_claim] theorem resampleFirstOrder (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    FirstOrderInterpretation (FirstOrderContext.cons (populationType count result) environment)
      (populationType count result) (resampleProgram count) :=
  (ancestorsFirstOrder count environment result).bind
    (FirstOrderInterpretation.ret (value := _) (gatherEvidence count environment result).pure)

/-- The ancestor kernel at one environment, read from the ancestors' safe
reading. -/
@[implicit_reducible, trust_claim] noncomputable def ancestorKernel
    (environment : FirstOrderContext context) (result : FirstOrder ty) (input : Env base context) :
    Kernel (populationSpace (Shape.Index [count]) result.space)
      (ancestorSpace (Shape.Index [count]) (Shape.Index [count])) :=
  Weighting.sectionAt (ancestorsFirstOrder count environment result).kernel input

/-- At zero total weight the parents are the identity. -/
@[trust_claim] theorem ancestors_zero (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context) :
    ZeroWeightPolicy (churchLanes count) (ancestorKernel count environment result input)
      (fun child => child) := by
  intro draws zero
  refine (show ancestorKernel count environment result input draws = _ from rfl).trans ?_
  refine (FirstOrderInterpretation.kernel_sumCases_apply .unit .unit
      (ancestorsFirstOrder count environment result) (ancestorsIdentity count environment result)
      (ancestorsDraws count environment result)
      (positiveTotalEvidence count environment result).pure (draws, input)).trans
    ?_
  rw [positiveTotal_eval_zero count _ draws input zero]
  change (ancestorsIdentity count environment result).kernel ((), draws, input) = _
  rw [FirstOrderInterpretation.kernel_ret_eval (show Pure (.tabulate (.var .head) :
    (context, populationTy count ty, Ty.unit) ⊢ (Fin [count])^[count])
    from rfl)]
  simp only [phrase_eval, Var.get] <;> rfl

/-- At positive total weight, one child's ancestor draw is categorical. -/
@[trust_claim] theorem ancestorDraw_apply (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) (child : Shape.Index [count])
    (positive : totalWeight (churchLanes count) draws ≠ NNReal.zero) :
    (ancestorDrawFirstOrder count environment result).kernel (child, draws, input) =
      categorical (churchLanes count).list fun lane => (draws lane).2 :=
  (ancestorDraw_law count environment result input draws child).trans
    (laneDraw_positive count _ positive)

/-- At positive total weight, every child's ancestor is categorical. -/
@[trust_claim] theorem ancestors_marginal (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) (child : Shape.Index [count])
    (positive : totalWeight (churchLanes count) draws ≠ NNReal.zero) :
    (ancestorKernel count environment result input draws).map (fun parents => parents child)
        (Space.coordinate_measurable
          (fun _ : Shape.Index [count] => Space.discrete (Shape.Index [count])) child) =
      categorical (churchLanes count).list fun lane => (draws lane).2 := by
  apply Measure.ext
  intro region regionMeasurable
  rw [apply_eq_lintegral_indicator _ regionMeasurable,
    apply_eq_lintegral_indicator _ regionMeasurable, lintegral_map _ _ _ (fun _ => True.intro)]
  refine (congrArg (fun measure => lintegral measure _)
      ((show ancestorKernel count environment result input draws = _ from rfl).trans
        (FirstOrderInterpretation.kernel_sumCases_apply .unit .unit
          (ancestorsFirstOrder count environment result)
          (ancestorsIdentity count environment result) (ancestorsDraws count environment result)
          (positiveTotalEvidence count environment result).pure (draws, input)))).trans
    ?_
  rw [positiveTotal_eval_positive count _ draws input positive]
  let guarded :=
    FirstOrderContext.cons .unit (FirstOrderContext.cons (populationType count result) environment)
  let lane := (ancestorDrawFirstOrder count environment result).rename
    (Renaming.lift (Renaming.weaken .unit)) (FirstOrderContext.cons (.index [count]) guarded)
  change lintegral ((ancestorsDraws count environment result).kernel ((), draws, input)) _ = _
  rw [FirstOrderInterpretation.kernel_vmap_apply (.index [count]) _ lane (show Pure
        (.tabulate (.var .head) :
          (context, populationTy count ty, Ty.unit) ⊢ (Fin [count])^[count])
        from rfl)]
  refine (GradedKernel.lintegral_product_coordinate [count] _ child ((), draws, input) _
      (fun _ => True.intro)).trans
    ?_
  simp only [phrase_eval, Var.get]
  change lintegral (lane.kernel (child, (), draws, input)) _ = _
  rw [FirstOrderInterpretation.kernel_rename_apply lane
      (ancestorDrawFirstOrder count environment result),
    Renaming.eval_lift, Renaming.eval_weaken]
  exact congrArg (fun measure => lintegral measure _)
    (ancestorDraw_apply count environment result input draws child positive)

/-- The resampler at one environment is probability's `resample` at the ancestor
kernel. -/
@[trust_claim] theorem resample_apply_church (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context) :
    Weighting.sectionAt (resampleFirstOrder count environment result).kernel input =
      resample (churchLanes count) (ancestorKernel count environment result input)
        ((ancestorsFirstOrder count environment result).kernel_isSFinite.precomp _
          (Weighting.section_pair_measurable _ input)) := by
  apply Kernel.ext
  intro draws
  have native := FirstOrderInterpretation.kernel_bind_ret (.tensor [count] (.index [count]))
    (gatherEvidence count environment result).pure (resampleFirstOrder count environment result)
    (FirstOrderInterpretation.ret (value := _) (gatherEvidence count environment result).pure)
    (draws, input)
    (MeasurableMap.comp (gatherEvidence count environment result).measurable
      (Weighting.section_pair_measurable
        (environment := FirstOrderContext.cons (populationType count result) environment)
        (FirstOrder.tensor [count] (.index [count])).space (draws, input)))
  refine native.trans ?_
  refine Eq.trans ?_
    (resample_apply (churchLanes count) (ancestorKernel count environment result input) _
      draws).symm
  refine Weighting.map_congr_fun _ _ _ _
    (show ancestorKernel count environment result input draws = _ from rfl).symm fun parents =>
      funext fun child => ?_
  have environmentValue : Renaming.eval base
        (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
          (Renaming.weaken (.index [count])))
        ((child, parents, draws, input) : Env base
          (.index [count] ::
            .tensor [count] (.index [count]) ::
            populationTy count ty ::
            context)) = (draws, input) := by
    apply Env.ext
    intro selected boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar <;> rfl
  simp only [gatherValue, phrase_eval, Var.get]
  change ((draws (parents child)).1, ((meanWeightValue count).rename
      (Renaming.comp (Renaming.weaken (.tensor [count] (.index [count])))
        (Renaming.weaken (.index [count])))).eval base _ (child, parents, draws, input)) =
    ((draws (parents child)).1, meanWeight (churchLanes count) draws)
  rw [Phrase.eval_rename]
  simp only [JDen.comap]
  rw [environmentValue]
  exact congrArg (fun weight => ((draws (parents child)).1, weight))
    (meanWeight_eval count (meanWeightEvidence count environment result).pure draws input)

/-- The λCh resampling program has the measure-level resampling law,
with unbiased offspring counts and an explicit policy for zero total weight.
The population has `count` particles, with `NeZero count` requiring a positive
count. `environment` and `result` provide first-order interpretations, and
`input` fixes the original environment through `Weighting.sectionAt`.

The first conclusion identifies the program's kernel with `resample`: each
child copies the value selected by `ancestorKernel` and receives the mean
parent weight `W / count`, where `W` is the sum of parent weights.
`OffspringUnbiased` states the first-moment equation
`W * E[number of children of parent i] / count = w_i` for each fixed input
population. Because it does not divide by `W`, this equation also covers zero
total weight.
`ZeroWeightPolicy` says that at zero total weight each child selects the parent
with the same index, so the returned values are unchanged and all weights are
zero. These conclusions are about the program's mathematical kernel. -/
@[trust_claim] theorem resample_law (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context) :
    Weighting.sectionAt (resampleFirstOrder count environment result).kernel input =
        resample (churchLanes count) (ancestorKernel count environment result input)
          ((ancestorsFirstOrder count environment result).kernel_isSFinite.precomp _
            (Weighting.section_pair_measurable _ input)) ∧
      OffspringUnbiased (churchLanes count) (churchLanes count)
        (ancestorKernel count environment result input) ∧
      ZeroWeightPolicy (churchLanes count) (ancestorKernel count environment result input)
        (fun child => child) :=
  ⟨resample_apply_church count environment result input,
    offspring_unbiased_of_marginals fun draws child positive =>
      ancestors_marginal count environment result input draws child positive,
    ancestors_zero count environment result input⟩

/-- Resampling preserves the expected weighted empirical measure for
any target measure. The population count is positive by `NeZero count`.
`environment` and `result` provide first-order interpretations, and `input`
fixes the original environment. No finiteness or normalization condition is
imposed on `target`.

`StepInvariant` means that every probability law of input populations whose
expected empirical measure is `target` is mapped to a probability law with
the same expected empirical measure. For particles `(x_i, w_i)`, that empirical
measure is `(1 / count) * Σ_i w_i δ_{x_i}`. Thus this is preservation of a
first-moment guarantee, allowing dependent particles, rather than preservation
of the whole distribution of populations. The result follows from the
resampler's probability law and the unbiased-offspring equation in
`resample_law`. -/
@[trust_claim] theorem resample_step_invariant (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context) (target : Measure result.space) :
    StepInvariant (churchLanes count) (churchLanes count) target target
      (Weighting.sectionAt (resampleFirstOrder count environment result).kernel input) := by
  obtain ⟨equal, unbiased, _⟩ := resample_law count environment result input
  have markov : ∀ draws,
      Measure.IsProbability (Weighting.sectionAt
        (resampleFirstOrder count environment result).kernel input draws) := fun draws =>
          ((resampleFirstOrder count environment result).kernel_isProbability (draws, input))
  exact step_invariant_of_resample markov (equal ▸ empirical_resample unbiased)

/-! #### Adaptive resampling -/

/-- The sum of squared weights `Σ w_i²`. -/
@[trust_claim] def squaredWeightValue : (context, populationTy count ty) ⊢ ℝ≥0 :=
  ch% draws ⊢ sum (tabulate fun (index : Fin [count]) =>
    (draws[index]).2 * (draws[index]).2)

/-- `inr ()` when the effective sample size is below the threshold,
`W² < τ · Σ w²`, and `inl ()` otherwise. At zero total weight both sides are
zero, so the population is kept. -/
@[trust_claim] def lowEssValue (threshold : Probability.Discrete.NNRat) :
    (context, populationTy count ty) ⊢ Option Unit :=
  let thresholdValue : RatIn .nonneg := ⟨threshold.val, decide_eq_true threshold.nonnegative⟩
  ch% if toReal (totalWeightValue count) * toReal (totalWeightValue count) <
      toReal thresholdValue * toReal (squaredWeightValue count)
    then inr () else inl ()

/-- Resample only when the effective sample size is below the threshold. -/
@[trust_claim] def resampleWhenProgram (threshold : Probability.Discrete.NNRat) :
    (context, populationTy count ty) ⊢ Prob (populationTy count ty) :=
  ch% draws ⊢ match lowEssValue count threshold with
    | inl sufficient => pure draws
    | inr insufficient => (resampleProgram count).rename (Renaming.weaken .unit)

/-- The sum of squared weights, as a measurable value. -/
@[trust_claim] noncomputable def squaredWeightEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment) (.real .nonneg)
      (squaredWeightValue count) :=
  let laneEnvironment := FirstOrderContext.cons (.index [count])
    (FirstOrderContext.cons (populationType count result) environment)
  ⟨_,
    ValueMeasurable.reduce (elementType := (.real .nonneg)) .sum (.real .nonneg rfl)
      (ValueMeasurable.tabulate (elementType := .real .nonneg)
        (ValueMeasurable.binary (resultType := .real .nonneg) (.mul rfl)
          (ValueMeasurable.snd (leftType := result) (rightType := (.real .nonneg))
            (ValueMeasurable.tensorIndex (ValueMeasurable.var laneEnvironment (.tail .head))
              (ValueMeasurable.var laneEnvironment .head)))
          (ValueMeasurable.snd (leftType := result) (rightType := (.real .nonneg))
            (ValueMeasurable.tensorIndex (ValueMeasurable.var laneEnvironment (.tail .head))
              (ValueMeasurable.var laneEnvironment .head)))))⟩

/-- The guard on a low effective sample size. -/
@[trust_claim] noncomputable def lowEssEvidence (threshold : Probability.Discrete.NNRat)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ValueEvidence (FirstOrderContext.cons (populationType count result) environment)
      (.sum .unit .unit) (lowEssValue count threshold) :=
  let populationEnvironment := FirstOrderContext.cons (populationType count result) environment
  ⟨_,
    ValueMeasurable.ite (result := .sum .unit .unit)
      (ValueMeasurable.binary (.lt .all)
        (ValueMeasurable.binary (resultType := .real .all) (.mul rfl)
          (ValueMeasurable.unary (.widen (e := .all)
              (by decide))
            (ValueMeasurable.reduce (elementType := (.real .nonneg)) .sum (.real .nonneg rfl)
              (weightsEvidence count environment result).measurable))
          (ValueMeasurable.unary (.widen (e := .all)
              (by decide))
            (ValueMeasurable.reduce (elementType := (.real .nonneg)) .sum (.real .nonneg rfl)
              (weightsEvidence count environment result).measurable)))
        (ValueMeasurable.binary (resultType := .real .all) (.mul rfl)
          (ValueMeasurable.unary (.widen (e := .all)
              (by decide))
            (ValueMeasurable.literal populationEnvironment (.real .nonneg)
              ⟨threshold.val, decide_eq_true threshold.nonnegative⟩))
          (ValueMeasurable.unary (.widen (e := .all)
              (by decide)) (squaredWeightEvidence count environment result).measurable)))
      (ValueMeasurable.inr (rightType := .unit) .unit (ValueMeasurable.unit populationEnvironment))
      (ValueMeasurable.inl (leftType := .unit) .unit (ValueMeasurable.unit populationEnvironment))⟩

omit [NeZero count] in
/-- The kept population adaptive resampling returns above the threshold is
safe everywhere. -/
private theorem resampleWhenKept (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    FirstOrderInterpretation
      (FirstOrderContext.cons .unit
        (FirstOrderContext.cons (populationType count result) environment))
      (populationType count result) (.ret (.var (.tail .head))) :=
  FirstOrderInterpretation.ret (value := _)
    (show ValueEvidence _ _ _
      from ⟨_,
        ValueMeasurable.var
          (FirstOrderContext.cons .unit
            (FirstOrderContext.cons (populationType count result) environment))
          (.tail .head)⟩).pure

/-- Adaptive resampling is safe everywhere. -/
@[trust_claim] theorem resampleWhenFirstOrder (threshold : Probability.Discrete.NNRat)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    FirstOrderInterpretation (FirstOrderContext.cons (populationType count result) environment)
      (populationType count result) (resampleWhenProgram count threshold) :=
  FirstOrderInterpretation.sumCases .unit .unit (scrutinee := _)
    (lowEssEvidence count threshold environment result).pure
    (resampleWhenKept count environment result)
    ((resampleFirstOrder count environment result).rename (Renaming.weaken .unit)
      (FirstOrderContext.cons .unit
        (FirstOrderContext.cons (populationType count result) environment)))

/-- Adaptive resampling keeps every population's empirical measure: each branch
does, whichever the guard selects. -/
@[trust_claim] theorem resample_when_invariant (threshold : Probability.Discrete.NNRat)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (input : Env base context) :
    ResampleInvariant (churchLanes count) (churchLanes count)
      (Weighting.sectionAt (resampleWhenFirstOrder count threshold environment result).kernel
        input) := by
  let guarded :=
    FirstOrderContext.cons .unit (FirstOrderContext.cons (populationType count result) environment)
  let resampled :=
    (resampleFirstOrder count environment result).rename (Renaming.weaken .unit) guarded
  have invariant : ResampleInvariant (churchLanes count) (churchLanes count)
      (Weighting.sectionAt (resampleFirstOrder count environment result).kernel input) :=
    (congrArg (ResampleInvariant (churchLanes count) (churchLanes count))
        (resample_apply_church count environment result input)).mpr
      (empirical_resample (resample_law count environment result input).2.1)
  refine Probability.Inference.resampleInvariant_iff.mpr
    (Probability.Measure.Over.select (Probability.Inference.intertwines_stay _ _)
      (Probability.Inference.resampleInvariant_iff.mp invariant) fun draws => ?_)
  have split := FirstOrderInterpretation.kernel_sumCases_apply .unit .unit
    (resampleWhenFirstOrder count threshold environment result)
    (resampleWhenKept count environment result) resampled
    (lowEssEvidence count threshold environment result).pure (draws, input)
  refine Or.imp split.trans split.trans ?_
  cases (lowEssValue count threshold).eval base
    (lowEssEvidence count threshold environment result).pure (draws, input) with
  | inl value =>
      cases value
      simp only [Sum.elim_inl]
      refine Or.inl ((FirstOrderInterpretation.kernel_ret_eval (show Pure (.var (.tail .head) :
        (context, populationTy count ty, Ty.unit) ⊢ populationTy count ty)
          from (populationType count result).total) (resampleWhenKept count environment result)
        ((), draws, input)).trans ?_)
      simp only [phrase_eval, Var.get]
      rfl
  | inr value =>
      cases value
      simp only [Sum.elim_inr]
      refine Or.inr ((FirstOrderInterpretation.kernel_rename_apply resampled
        (resampleFirstOrder count environment result) ((), draws, input)).trans ?_)
      rw [Renaming.eval_weaken]
      rfl

/-- Adaptive resampling keeps every target invariant. -/
@[trust_claim] theorem resample_when_step_invariant (threshold : Probability.Discrete.NNRat)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (input : Env base context)
    (target : Measure result.space) :
    StepInvariant (churchLanes count) (churchLanes count) target target
      (Weighting.sectionAt (resampleWhenFirstOrder count threshold environment result).kernel
        input) :=
  step_invariant_of_resample
    (fun draws =>
      ((resampleWhenFirstOrder count threshold environment result).kernel_isProbability
        (draws, input)))
    (resample_when_invariant count threshold environment result input)

/-! ### Picking a lane -/

/-- A uniform lane: the categorical draw at one weight per index. -/
@[trust_claim] def uniformLane : (context, populationTy count ty) ⊢ Prob (Fin [count]) :=
  ch% Distributions.Categorical.Code.code count (tabulate fun (index : Fin [count]) => (1 : ℝ≥0))

/-- Pick a lane uniformly and return its weighted draw. -/
@[trust_claim] def pickProgram : (context, populationTy count ty) ⊢ Prob (ty × ℝ≥0) :=
  ch% draws ⊢ do
    let index ← uniformLane count
    pure draws[index]

/-- The uniform lane is safe everywhere. -/
@[trust_claim] theorem uniformLaneFirstOrder (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    FirstOrderInterpretation (FirstOrderContext.cons (populationType count result) environment)
      (.index [count]) (uniformLane count) :=
  ⟨Distributions.Categorical.Law.code_safe (Meaning.Safe.tabulate (Meaning.Safe.literal _ _))⟩

/-- A lane's weighted draw, as a measurable value. -/
@[trust_claim] noncomputable def laneDrawEvidence (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueEvidence
      (FirstOrderContext.cons (.index [count])
        (FirstOrderContext.cons (populationType count result) environment))
      (.product result (.real .nonneg)) (.tensorIndex (.var (.tail .head)) (.var .head)) :=
  let laneEnvironment := FirstOrderContext.cons (.index [count])
    (FirstOrderContext.cons (populationType count result) environment)
  ⟨_,
    ValueMeasurable.tensorIndex (elementType := .product result (.real .nonneg))
      (ValueMeasurable.var laneEnvironment (.tail .head))
      (ValueMeasurable.var laneEnvironment .head)⟩

/-- The pick is safe everywhere: a uniform lane, then its weighted draw. -/
@[trust_claim] theorem pickFirstOrder (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    FirstOrderInterpretation (FirstOrderContext.cons (populationType count result) environment)
      (.product result (.real .nonneg)) (pickProgram count) :=
  (uniformLaneFirstOrder count environment result).bind
    (FirstOrderInterpretation.ret (value := _) (laneDrawEvidence count environment result).pure)

/-- The uniform lane is the lanes' share of each Dirac mass. -/
@[trust_claim] theorem uniformLane_apply (environment : FirstOrderContext context)
    (result : FirstOrder ty) (input : Env base context)
    (draws : Shape.Index [count] → ty.denote base × NNReal) :
    (uniformLaneFirstOrder count environment result).kernel (draws, input) =
      Measure.smul (ENNReal.finite (churchLanes count).share)
        (Measure.listSum ((churchLanes count).list.map
          (Measure.dirac (Space.discrete (Shape.Index [count]))))) := by
  let lanes := churchLanes count
  have total : NNReal.additiveLaws.listSum (lanes.list.map fun _ => NNReal.one) =
      NNReal.ofRat (lanes.count : Rat) Rat.natCast_nonneg := by
    apply NNReal.ext
    rw [NNReal.additiveLaws.listSum_map_hom Dedekind.additiveLaws NNReal.toReal rfl
        (fun _ _ => rfl),
      Dedekind.listSum_map_const, NNReal.toReal_ofRat]
    simp only [NNReal.toReal_one, Dedekind.mul_one]
  have countNonzero : NNReal.ofRat (lanes.count : Rat) Rat.natCast_nonneg ≠ NNReal.zero := by
    intro zero
    have one := lanes.share_mul_count
    rw [zero, NNReal.mul_zero] at one
    exact NNReal.one_ne_zero one.symm
  have share : ∀ lane,
      Probability.Analysis.categoricalShare lanes.list (fun _ => NNReal.one) lane =
        ENNReal.finite lanes.share := by
    intro lane
    unfold Probability.Analysis.categoricalShare
    rw [total]
    apply congrArg ENNReal.finite
    apply NNReal.mul_right_cancel countNonzero
    rw [NNReal.div_mul_cancel _ countNonzero, lanes.share_mul_count]
  unfold uniformLane
  rw [Distributions.Categorical.Law.code_reading
      (show Pure
        (.tabulate (.rat .nonneg ⟨1, rfl⟩) : (context, populationTy count ty) ⊢ ℝ≥0^[count])
        from rfl)
      (uniformLaneFirstOrder count environment result)]
  simp only [phrase_eval]
  change laneDraw count (fun _ => NNReal.ofRat 1 (by decide)) = _
  rw [show NNReal.ofRat 1 (by decide) = NNReal.one from NNReal.ofRat_one]
  have positive : laneTotal count (fun _ => NNReal.one) ≠ NNReal.zero := by
    change NNReal.additiveLaws.listSum (lanes.list.map fun _ => NNReal.one) ≠ NNReal.zero
    rw [total]
    exact countNonzero
  rw [laneDraw_positive count _ positive]
  apply Measure.ext
  intro set measurable
  rw [Probability.Analysis.categorical_apply, Measure.smul_apply_measurable _ _ measurable,
    Measure.listSum_apply _ measurable, List.map_map]
  change ENNReal.additiveLaws.listSum (lanes.list.map fun lane =>
      ENNReal.mul (Probability.Analysis.categoricalShare lanes.list (fun _ => NNReal.one) lane)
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
    _ = _ :=
      ENNReal.semiring.listSum_map_mul_left lanes.list (ENNReal.finite lanes.share)
        (fun lane => Measure.dirac (Space.discrete (Shape.Index [count])) lane set)

/-- Pushing a scaled sum of Dirac masses forward moves each mass. -/
@[trust_claim] theorem map_smul_listSum_dirac {γ δ : Type} {space : Space γ} {target : Space δ}
    (function : γ → δ) (measurable : MeasurableMap space target function) (factor : ENNReal)
    (points : List γ) :
    (Measure.smul factor (Measure.listSum (points.map (Measure.dirac space)))).map function
        measurable =
      Measure.smul factor
        (Measure.listSum (points.map fun point => Measure.dirac target (function point))) := by
  rw [Measure.map_smul, map_listSum, List.map_map]
  refine congrArg (fun measures => Measure.smul factor (Measure.listSum measures))
    (List.map_congr_left fun point _ => ?_)
  exact Measure.map_dirac function measurable point

/-- `pick_law` at safe readings: the pick at one environment is probability's
`pick`. -/
@[trust_claim] theorem pick_law (environment : FirstOrderContext context) (result : FirstOrder ty)
    (input : Env base context) :
    (Weighting.sectionAt (pickFirstOrder count environment result).kernel input) =
      pick (churchLanes count) result.space := by
  apply Kernel.ext
  intro draws
  have native := FirstOrderInterpretation.kernel_bind_ret (.index [count])
    (laneDrawEvidence count environment result).pure (pickFirstOrder count environment result)
    (FirstOrderInterpretation.ret (value := _) (laneDrawEvidence count environment result).pure)
    (draws, input)
    (MeasurableMap.comp (laneDrawEvidence count environment result).measurable
      (Weighting.section_pair_measurable
        (environment := FirstOrderContext.cons (populationType count result) environment)
        (FirstOrder.index [count]).space (draws, input)))
  change ((pickFirstOrder count environment result).kernel (draws, input)).map
    (fun draw => (draw.1, draw.2)) _ = _
  have projection : MeasurableMap (FirstOrder.product result (.real .nonneg)).space
      (Space.product result.space nonnegativeBorel) (fun draw => (draw.1, draw.2)) := by
    change MeasurableMap (Space.product result.space (realSpace .nonneg))
      (Space.product result.space nonnegativeBorel) (fun draw => draw)

    exact MeasurableMap.identity _
  refine (congrArg
      (fun measure : Measure (FirstOrder.product result (.real .nonneg)).space =>
        measure.map (fun draw => (draw.1, draw.2)) projection)
      native).trans
    ?_
  refine (Measure.map_comp _ _ _ _ _).trans ?_
  exact (congrArg (fun measure => Measure.map measure _ _)
      (uniformLane_apply count environment result input draws)).trans
    ((map_smul_listSum_dirac _ _ _ _).trans (by simp only [phrase_eval, Var.get] <;> rfl))

end Resampling

/-! ### Plans -/

section Plans

variable (source : Space α) (environment : FirstOrderContext context) (result : FirstOrder ty)
  (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
  (count : Nat) [NeZero count]

/-- The population answer a weighted-sampler answer gives: run the delivered
sampler once per lane. The exhibit is Church code and computable. -/
@[macro_inline, trust_claim] def replicateAnswer {scored : context ⊢ Measure ty}
    (weighted : Tools.ChurchWeightedUpToConstantAnswer source environment result encode measurable
      scored) :
    ChurchPopulationUpToConstantAnswer source environment result encode measurable count
      scored where
  exhibit := replicateProgram count weighted.exhibit
  holds := by
    obtain ⟨target, candidate, denotation, ⟨exact, satisfied, guarantee⟩,
      ⟨sampler, realizes⟩⟩ := weighted.holds
    subst realizes
    exact ⟨target, ((MonteCarlo.drawsFirstOrder count sampler).kernel).precomp encode measurable,
      denotation, ⟨exact, satisfied, replicate_populationWeighted_delivers count sampler guarantee⟩,
      ⟨MonteCarlo.drawsFirstOrder count sampler, rfl⟩⟩

/-- `replicatePlan`: a weighted-sampler answer, replicated over the lanes. -/
@[trust_claim] def replicatePlan (scored : context ⊢ Measure ty) :
    Refinement (ChurchPopulationUpToConstantAnswer source environment result encode measurable count
      scored) :=
  Refinement.dependent
    (Tools.ChurchWeightedUpToConstantAnswer source environment result encode measurable scored)
    fun weighted =>
      Refinement.solved (replicateAnswer source environment result encode measurable count weighted)

/-- The picked program is safe everywhere when the population is. -/
@[trust_claim] theorem pickedFirstOrder {program : context ⊢ Prob (populationTy count ty)}
    (population : FirstOrderInterpretation environment (populationType count result) program) :
    FirstOrderInterpretation environment (.product result (.real .nonneg))
      (.bind program (pickProgram count)) :=
  population.bind (pickFirstOrder count environment result)

/-- The picked program read from the population's safe reading is the bind of
the population's kernel with `pick` at every input. -/
@[trust_claim] theorem pick_delivers {program : context ⊢ Prob (populationTy count ty)}
    (population : FirstOrderInterpretation environment (populationType count result) program)
    (input : Env base context) :
    ((pickedFirstOrder environment result count population).kernel) input =
      Measure.bind ((population.kernel) input) (pick (churchLanes count) result.space) := by
  rw [population_weighted_bind_kernel environment result result count population
      (pickFirstOrder count environment result) input,
    pick_law count environment result input]

/-- Picking a lane of the population at every encoded parameter is the bind of
the population with probability's `pick`. -/
@[trust_claim] theorem pick_bind_precomp {program : context ⊢ Prob (populationTy count ty)}
    (population : FirstOrderInterpretation environment (populationType count result) program) :
    ((population.bind (pickFirstOrder count environment result)).kernel).precomp encode measurable =
      Kernel.comp ((population.kernel).precomp encode measurable)
        (pick (churchLanes count) result.space) := by
  apply Kernel.ext
  intro parameter
  rw [Kernel.precomp_apply, Kernel.comp_apply, Kernel.precomp_apply]
  exact pick_delivers environment result count population (encode parameter)

/-- The weighted-sampler answer a population answer gives: pick one lane. -/
@[macro_inline, trust_claim] def selectAnswer {scored : context ⊢ Measure ty}
    (population : ChurchPopulationUpToConstantAnswer source environment result encode measurable
      count scored) :
    Tools.ChurchWeightedUpToConstantAnswer source environment result encode measurable scored where
  exhibit :=
    let sampler : Code context .prob (populationTy count ty) := population.exhibit
    (ch% do
      let draws ← sampler
      pickProgram count : context ⊢ Prob (ty × ℝ≥0))
  holds := by
    obtain ⟨target, candidate, denotation, ⟨exact, satisfied, guarantee⟩,
      ⟨populationInterpretation, realizes⟩⟩ := population.holds
    subst realizes
    refine ⟨target,
      ((pickedFirstOrder environment result count populationInterpretation).kernel).precomp encode
        measurable,
      denotation, ⟨exact, satisfied, ?_⟩,
      ⟨pickedFirstOrder environment result count populationInterpretation, rfl⟩⟩
    have picked :
        ((pickedFirstOrder environment result count populationInterpretation).kernel).precomp encode
              measurable =
            Kernel.comp ((populationInterpretation.kernel).precomp encode measurable)
              (pick (churchLanes count) result.space) := by
      apply Kernel.ext
      intro parameter
      rw [Kernel.precomp_apply, Kernel.comp_apply, Kernel.precomp_apply]
      exact pick_delivers environment result count populationInterpretation (encode parameter)
    rw [picked]
    exact guarantee

/-- `selectPlan`: a population answer, read through one picked lane. -/
@[trust_claim] def selectPlan (scored : context ⊢ Measure ty) :
    Refinement
      (Tools.ChurchWeightedUpToConstantAnswer source environment result encode measurable scored) :=
  Refinement.dependent
    (ChurchPopulationUpToConstantAnswer source environment result encode measurable count scored)
    fun population =>
      Refinement.solved (selectAnswer source environment result encode measurable count population)

/-- A picked lane of a population invariant for the scored kernel at every
encoded parameter is properly weighted for that kernel, at its own scale. -/
@[trust_claim] theorem picked_weighted_law {program : context ⊢ Prob (populationTy count ty)}
    (population : FirstOrderInterpretation environment (populationType count result) program)
    {scored : Kernel source result.space}
    (invariant : PopulationLaw (churchLanes count) scored
      ((population.kernel).precomp encode measurable)) :
    Exact.Plan.WeightedSampleLaw scored
      (((population.bind (pickFirstOrder count environment result)).kernel).precomp encode
        measurable) := by
  intro parameter
  rw [pick_bind_precomp source environment result encode measurable count population,
    Kernel.comp_apply]
  exact pick_properlyWeighted (invariant parameter)

/-- The unnormalized estimate over a population, `(1/N) Σ_j f(x_j) w_j`, as
Church code. -/
@[trust_claim] abbrev populationEstimate (integrand : (context, ty) ⊢ ℝ) :
    (context, populationTy count ty) ⊢ ℝ :=
  MonteCarlo.monteCarloEstimate count (MonteCarlo.weightedIntegrand integrand)

/-- The Church estimate is probability's `unnormalizedEstimate`. -/
@[trust_claim] theorem populationEstimate_eval {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) (weightedPure : Pure (MonteCarlo.weightedIntegrand integrand))
    (pure : Pure (populationEstimate count integrand))
    (draws : Shape.Index [count] → ty.denote base × NNReal) (input : Env base context) :
    ((populationEstimate count integrand).eval base pure (draws, input)).val =
      unnormalizedEstimate (churchLanes count)
        (fun value => (integrand.eval base integrandPure (value, input)).val) draws := by
  change ((MonteCarlo.monteCarloEstimate count (MonteCarlo.weightedIntegrand integrand)).eval base pure
    (draws, input)).val = _
  refine (MonteCarlo.monteCarloEstimate_eval count weightedPure pure draws input).trans ?_
  refine (congrArg (base.mul (base.rat (Shape.reciprocalCount [count])))
      (reduceAt_sum_eq_listSum (domain := .all) rfl (fun index =>
        (MonteCarlo.weightedIntegrand integrand).eval base weightedPure
          (draws index, input)))).trans
    ?_
  unfold unnormalizedEstimate Lanes.realAverage
  rw [← reciprocalCount_share count]
  change Dedekind.mul (base.rat (Shape.reciprocalCount [count])) _ =
    Dedekind.mul (base.rat (Shape.reciprocalCount [count])) _
  apply congrArg (Dedekind.mul (base.rat (Shape.reciprocalCount [count])))
  apply congrArg Dedekind.additiveLaws.listSum
  apply List.map_congr_left
  intro index _
  exact MonteCarlo.weightedIntegrand_eval integrandPure weightedPure (draws index) input

/-! #### Picking from safe readings

The pick laws the plans read, at safe readings. The plans themselves deliver
answers of the law subject, and move to safe readings with it. -/

end Plans

end RePPL.Inference.SMC.Forms.Population

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
