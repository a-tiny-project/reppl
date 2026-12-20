module
public import RePPL.Api
meta import Trust.Claim

public import RePPL.Ch.Surface

public import RePPL.Inference.SMC.Population.Map
public import RePPL.Inference.SMC.Population.Resample
public import RePPL.Inference.SMC.Population.Rejuvenate
public import RePPL.Inference.SMC.Population.Fold
public import RePPL.Inference.SMC.Population.Filter
public import RePPL.Inference.SMC.Population.Block
public import RePPL.Inference.SMC.Population.Kernel
public import RePPL.Inference.SMC.Population.Replicate
public import RePPL.Inference.SMC.Population.Target
public import RePPL.Inference.SMC.Population.Bind
public import RePPL.Inference.SMC.Population.Priority
public import RePPL.Ch.Meaning.Retry.Kernel
public import RePPL.Inference.Core.Algebra
public import RePPL.Inference.SMC.Forms.Population
public import RePPL.Inference.Exact.Tools
public import RePPL.Inference.Weighted.Compose
public import RePPL.Inference.Weighted.Request
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.MCMC.Sequence
public import RePPL.Inference.MCMC.Invariant.Kernel
public meta import RePPL.Inference.Core.RequestMetadata
public import RePPL.Inference.Weighted.Estimators.Importance
public import RePPL.Ch.Syntax.Notation
public import RePPL.Inference.MCMC.Request
public import RePPL.Inference.SMC.Encoded

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # SMC as a composition of moves over target programs

A sequential Monte Carlo sampler carries a population of weighted draws from
one target to the next. Here every target is a Church program, and every step
between two targets is an answer to one request about that pair of programs:
a `MoveAnswer π π'` exhibits a population program and proves, at every encoded
parameter, Probability's `StepInvariant` from `π`'s kernel to `π'`'s. Moves compose
by `step_invariant_comp` (`MoveAnswer.andThen`, written `≫`), and an SMC sampler is an
initial properly weighted draw per lane followed by one composed move whose last
target is the model (`smcAnswer`).

The move templates take Church code as parameters and answers about code as
premises. None takes a weight from its caller. The proofs two of them take are
named obligations about the caller's code: `PriorityLawAt` for a priority, and
SMCP3's support condition:

| template     | premise                                            | contract                    |
|--------------|----------------------------------------------------|-----------------------------|
| `propagate`  | a weighted sampler and its sequential equation     | `propagate_lane_law`        |
| `extend` | a properly weighted sampler for the step program | `propagate` |
| `importanceStep` | a proposal and the step's density against it   | `importance_law`            |
| `rejuvenate` | an invariant-kernel answer for the target          | `rejuvenate_step_invariant` |
| `resample`   | that the target has a law                          | `resample_step_invariant`   |
| `smcp3Move`  | densities of both targets and of `K` and `L`       | `propagate`                 |

`priorityResample` takes the target's safety and a `PriorityLawAt`, and its
contract is `Requests.Population.Priority.priority_unbiased`. `smcp3Move` is in `SMC/SMCP3.lean`.

`extend` moves `π` to `bind π step`. The prefix targets of a sequential
model are these binds, so the model's own steps are the step programs, and the
weight a lane gains is the weight the step's sampler returns. A bootstrap
particle filter answers the step's sampler premise with `importanceStep` at the
step's unscored body, whose density `derive` reads off the scored step.
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.SMC

open Probability.Measure Probability.Inference
open Exact.Presentation Exact.Plan Exact.Requests Exact.Deterministic SMC.Forms.Population Exact.Weighting Exact.Tools Exact.Encoded Exact.Forms.MonteCarlo

section Move

variable {α β : Type} {ι : Type}

/-- Populations invariant for a target, delivered through `interface`. -/
@[implicit_reducible] def populationRequest (lanes : Lanes ι) (space : Space α)
    (interface : Core.Request.Interface (Measure (populationSpace ι space))) :
    Core.Request (Measure space) :=
  Core.Request.request interface (EmpiricalInvariant lanes)

/-- A step acts on a population law by binding. -/
@[implicit_reducible] noncomputable def bindAction {space : Space α} {result : Space β}
    (step : Kernel space result) (population : Measure space) : Measure result :=
  population.bind step

end Move

/-- A pair of target kernels read at one parameter. Named so that the pullback
through it has a stable head. -/
noncomputable def kernelsAt {α β γ : Type} {source : Space α} {left : Space β} {right : Space γ}
    (targets : Kernel source left × Kernel source right) (parameter : α) :
    Measure left × Measure right :=
  (targets.1 parameter, targets.2 parameter)

end RePPL.Inference.SMC

namespace RePPL.Inference.SMC.Templates

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open RePPL.Inference.SMC.Continuous RePPL.Inference.Exact.Presentation RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Deterministic RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded RePPL.Inference.Exact.Forms.MonteCarlo
open RePPL.Inference.SMC.Population.Priority (priorityResampleProgram)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-! ### Programs under one more binder -/

/-- The encoding of a program under one more binder: the parameter, with the
bound value at the head of the environment. It is `densityEncode`, the encoding
a request at the extended program reads, so a step answer and a request's
answer at the extended program meet. -/
abbrev extendEncode {current : Ty} (encode : α → Env base context) :
    α × current.denote base → Env base (current :: context) :=
  densityEncode encode

abbrev extendEncode_measurable {current : Ty} (currentType : FirstOrder current)
    {encode : α → Env base context} (measurable : MeasurableMap source environment.space encode) :
    MeasurableMap (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment).space (extendEncode encode) :=
  stepInput_measurable currentType encode measurable

/-- A section of a kernel on the extended environment, at an encoded parameter,
is the kernel read through the extended encoding. -/
theorem sectionAt_extend {current : Ty} (currentType : FirstOrder current)
    {encode : α → Env base context} (measurable : MeasurableMap source environment.space encode)
    {β : Type} {target : Space β}
    (kernel : Kernel (FirstOrderContext.cons currentType environment).space target) (parameter : α)
    (value : current.denote base) :
    sectionAt (environment := environment) kernel (encode parameter) value =
      (kernel.precomp (extendEncode encode) (extendEncode_measurable currentType measurable))
        (parameter, value) := by
  rw [sectionAt_apply, Kernel.precomp_apply]
  rfl

/-! ### The move request -/

section Move

variable (source environment) {current next : Ty}

variable (encode : α → Env base context)
  (measurable : MeasurableMap source environment.space encode)

/-- Surface request name for a properly weighted population transition from
`first` to `second` over `n > 0` particles: delivers normalized `Prob` λCh code
mapping a population of `n` weighted particles for `first` into a population of
`n` weighted particles for `second`.

An answer discharges safe denotation of both targets, safe `Prob` realization of
the population transition, and preservation of expected weighted empirical
measure from `first`'s unnormalized law to `second`'s unnormalized law
(including absolute scales).

Surface syntax: `request m : Move first second (count := n) := ...` (elaborating
to `SMC.Templates.Encoded.MoveAnswer`), composed sequentially with `≫` and
consumed by `smc`. -/
@[api requests]
def Move : Core.RequestMetadata.State.Algorithms.Command.RequestName := {}

/-- A move between two target programs, delivered as a population program.
Its subject pairs the two programs' law meanings at the encoded parameters. -/
abbrev MoveAnswer (count : Nat) [NeZero count] {left right : Grade}
    (first : Code context left current) (second : Code context right next) :=
  SMC.Population.Target.MoveAnswer (Exact.Encoded.lawEncoding measurable) count count
    first second

/-- Encoded `Answer` type alias behind `Move first second (count := n)`: wraps
`Requests.Population.Target.MoveAnswer` over the inferred `Encoding source environment`,
delivering normalized `Prob` population transition code of size `count > 0`
carrying proper weighting from `first` to `second`.

Discharges safe denotation of `first` and `second`, `Prob` realization of the
transition exhibit, and preservation of expected weighted empirical measures
across every encoded parameter.

Surface users write `request m : Move first second (count := n) := ...` and
chain moves with `m₁ ≫ m₂`, letting elaboration infer `source`, `environment`,
and `encoding`. -/
@[api requests]
abbrev Encoded.MoveAnswer (count : Nat) [NeZero count] {left right : Grade}
    (first : Code context left current) (second : Code context right next)
    (encoding : Encoding source environment := by infer_encoding) :=
  Templates.MoveAnswer source environment encoding.encode encoding.measurable
    count first second

end Move

variable {current middle next : Ty} {currentType : FirstOrder current}
  {middleType : FirstOrder middle} {nextType : FirstOrder next} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment} {count : Nat} [NeZero count]

/-- What a move program must satisfy between two targets: some safe
interpretation of it whose step, at every reached environment, carries every
population law whose expected empirical law is the first target's to one for
the second's. It is `moveOf`'s premise and, by `move_answers_iff`
(`SMC.MoveAgreement`), the move request's agreement. -/
abbrev MoveLaw {X : Core.Law.QSpace} {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    (firstSafe : Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Meaning.Safe second Probability.Measure.Set.univ)
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (program : (context, populationTy count current) ⊢ Prob (populationTy count next)) : Prop :=
  ∃ stepSafe : Meaning.Safe program Probability.Measure.Set.univ, ∀ x
    (population : Probability.QuasiBorel.SFinite.Law
      (Ch.Meaning.Space.Types.space (populationTy count current))),
    Probability.QuasiBorel.SFinite.bind population
        (SMC.Population.Law.laneEmpirical count current) =
        Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
          (Ch.Meaning.Safe.Meaning.meaning first firstSafe (encode x)) →
      Probability.QuasiBorel.SFinite.bind
          (Probability.QuasiBorel.SFinite.bind population
            (MCMC.Invariant.Law.sectionLaw
              (Probability.QuasiBorel.Hom.comp
                (Ch.Meaning.Space.Monad.Laws.embed .prob _)
                (Ch.Meaning.Safe.Meaning.meaning program stepSafe))
              (encode x)))
          (SMC.Population.Law.laneEmpirical count next) =
        Ch.Meaning.Space.Monad.Laws.embed right (Ch.Meaning.Space.Types.space next)
          (Ch.Meaning.Safe.Meaning.meaning second secondSafe (encode x))

/-- A move from a population program whose step carries populations between the
two targets' laws, at an arbitrary QBS encoding without first-order carrier
restrictions. -/
@[macro_inline] def moveOfAt {X : Core.Law.QSpace} {current next : Ty}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (count : Nat) [NeZero count] {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    (program : (context, populationTy count current) ⊢ Prob (populationTy count next))
    (firstSafe : Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Meaning.Safe second Probability.Measure.Set.univ)
    (law : MoveLaw firstSafe secondSafe encode program) :
    SMC.Population.Target.MoveAnswer encode count count first second where
  exhibit := program
  holds := by
    obtain ⟨stepSafe, invariant⟩ := law
    exact ⟨(_, _), _, ⟨⟨firstSafe, rfl⟩, ⟨secondSafe, rfl⟩⟩, invariant, ⟨stepSafe, rfl⟩⟩

/-- A move from a population program whose step carries populations between the
two targets' laws. -/
@[macro_inline] def moveOf {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    (program : (context, populationTy count current) ⊢ Prob (populationTy count next))
    (firstSafe : Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Meaning.Safe second Probability.Measure.Set.univ)
    (law : MoveLaw firstSafe secondSafe (Exact.Encoded.lawEncoding encoding.measurable) program) :
    Encoded.MoveAnswer source environment count first second encoding :=
  moveOfAt (Exact.Encoded.lawEncoding encoding.measurable) count program firstSafe secondSafe law

/-- Moves compose: the first move's population program, then the second's. -/
@[macro_inline] def MoveAnswer.andThen {left betweenGrade right : Grade}
    {first : Code context left current} {between : Code context betweenGrade middle}
    {last : Code context right next}
    (move : Encoded.MoveAnswer source environment count first between encoding)
    (rest : Encoded.MoveAnswer source environment count between last encoding) :
    Encoded.MoveAnswer source environment count first last encoding :=
  SMC.Population.Target.andThen move rest

/-! ### Resampling -/

/-- Constructs a resampling move at an arbitrary QBS encoding without
first-order carrier restrictions. -/
@[macro_inline] def resampleAt {X : Core.Law.QSpace} {current : Ty}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (count : Nat) [NeZero count] {grade : Grade} {target : Code context grade current}
    (targetSafe : Meaning.Safe target Probability.Measure.Set.univ) :
    SMC.Population.Target.MoveAnswer encode count count target target :=
  let step := SMC.Population.Resample.stepAt (context := context) (result := current)
    (encode := encode) (count := count)
  SMC.Population.Target.ofStepAt step ⟨targetSafe, rfl⟩ ⟨targetSafe, rfl⟩ fun _ => by
    have stayReads := (Core.Law.sem_churchLaw_iff _ step.target).mp step.denotation
    rw [stayReads.choose_spec, SMC.Population.Step.sectionLaw_stay]
    exact Probability.QuasiBorel.SFinite.bind_unit _

/-- Constructs a resampling move that preserves the population's
first-moment guarantee for the same target program at any type whose target
is safe. -/
@[macro_inline] def resample {grade : Grade} {target : Code context grade current}
    (targetSafe : Meaning.Safe target Probability.Measure.Set.univ) :
    Encoded.MoveAnswer source environment count target target encoding :=
  resampleAt (Exact.Encoded.lawEncoding encoding.measurable) count targetSafe

/-- `priorityResampleAt`: priority resampling at an arbitrary QBS encoding
without first-order carrier restrictions. -/
@[macro_inline] def priorityResampleAt {X : Core.Law.QSpace} {current : Ty}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (count : Nat) [NeZero count] {grade : Grade} {target : Code context grade current}
    (targetSafe : Meaning.Safe target Probability.Measure.Set.univ)
    (priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0)
    (priorityLaw : SMC.Population.Priority.PriorityLawAt priority) :
    SMC.Population.Target.MoveAnswer encode count count target target :=
  let step := SMC.Population.Priority.stepAt (count := count) (encode := encode) priorityLaw
  SMC.Population.Target.ofStepAt step ⟨targetSafe, rfl⟩ ⟨targetSafe, rfl⟩ fun _ => by
    have stayReads := (Core.Law.sem_churchLaw_iff _ step.target).mp step.denotation
    rw [stayReads.choose_spec, SMC.Population.Step.sectionLaw_stay]
    exact Probability.QuasiBorel.SFinite.bind_unit _

/-- `priorityResample`: draw every child's parent by a priority rather than by
weight, and give the child its parent's weight over its priority, times the
mean priority. Its premise is `PriorityLawAt`: the code is deterministic, and
its point is zero only where the lane's weight is zero. -/
@[macro_inline] def priorityResample {grade : Grade} {target : Code context grade current}
    (targetSafe : Meaning.Safe target Probability.Measure.Set.univ)
    (priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0)
    (priorityLaw : SMC.Population.Priority.PriorityLawAt priority) :
    Encoded.MoveAnswer source environment count target target encoding :=
  priorityResampleAt (Exact.Encoded.lawEncoding encoding.measurable) count targetSafe priority priorityLaw

/-! ### Rejuvenation -/

/-- `rejuvenateAt`: rejuvenation by an invariant kernel at an arbitrary QBS
encoding without first-order carrier restrictions. -/
@[macro_inline] def rejuvenateAt {X : Core.Law.QSpace} {current : Ty}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (count : Nat) [NeZero count] {grade : Grade} {target : Code context grade current}
    (kernel : Core.Law.LawAnswer (MCMC.Invariant.Law.invariantAt encode current) target) :
    SMC.Population.Target.MoveAnswer encode count count target target :=
  let step := SMC.Population.Rejuvenate.kernelStepAt (count := count) (encode := encode)
    (Classical.choose kernel.realization)
  SMC.Population.Target.ofStepAt step kernel.denotation kernel.denotation fun x => by
    obtain ⟨kernelSafe, kernelReading⟩ := kernel.realization
    obtain ⟨stepSafe, stepReads⟩ :=
      (Core.Law.sem_churchLaw_iff (kernel.exhibit : Code (current :: context) .prob current)
        step.target).mp step.denotation
    have fixed := kernel.satisfaction x
    rw [kernelReading] at fixed
    rw [stepReads]
    exact fixed

/-- `rejuvenate`: move every lane by a kernel that leaves the target invariant,
keeping its weight. -/
@[macro_inline] def rejuvenate {grade : Grade} {target : Code context grade current}
    (kernel : MCMC.Request.Encoded.InvariantAnswer source environment target encoding) :
    Encoded.MoveAnswer source environment count target target encoding :=
  rejuvenateAt (Exact.Encoded.lawEncoding encoding.measurable) count kernel

/-! ### Extension by a step program -/

section Extend

variable (source environment) (currentType)

/-- A properly weighted sampler for a step program under the current value:
at every parameter and value, its weighted draws are properly weighted for the
step's unnormalized law there. It is a properly weighted answer for the step at
the encoding one value deeper, so a properly weighted template's conclusion
meets it at `Encoding.extend`. -/
abbrev Encoded.WeightedStepAnswer (step : (context, current) ⊢ Measure next)
    (encoding : Encoding source environment := by infer_encoding) :=
  Weighted.Answer.Encoded.WeightedSamplerAnswer (Space.product source currentType.space)
    (FirstOrderContext.cons currentType environment) step
    (Encoding.extend currentType (inner := encoding))

end Extend

/-- `propagateAt`: law-level population step propagation at an arbitrary QBS
encoding without first-order carrier restrictions. -/
@[macro_inline] def propagateAt {X : Core.Law.QSpace} {current next : Ty}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (count : Nat) [NeZero count]
    {left right : Grade} {first : Code context left current} {second : Code context right next}
    (sampler : (context, current) ⊢ Prob (next × ℝ≥0))
    (firstSafe : Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Meaning.Safe second Probability.Measure.Set.univ)
    (law : ∃ samplerSafe : Meaning.Safe sampler Probability.Measure.Set.univ, ∀ x,
      Probability.QuasiBorel.SFinite.bind
          (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
            (Ch.Meaning.Safe.Meaning.meaning first firstSafe (encode x)))
          (Probability.QuasiBorel.SFinite.stepBarycenter
            (Weighted.ComposeQBS.weightedSteps samplerSafe (encode x))) =
        Ch.Meaning.Space.Monad.Laws.embed right (Ch.Meaning.Space.Types.space next)
          (Ch.Meaning.Safe.Meaning.meaning second secondSafe (encode x))) :
    SMC.Population.Target.MoveAnswer encode count count first second where
  exhibit := laneProgram count (Weighted.Compose.reweightCode sampler)
  holds := by
    obtain ⟨samplerSafe, moves⟩ := law
    refine ⟨(_, _), _, ⟨⟨firstSafe, rfl⟩, ⟨secondSafe, rfl⟩⟩, fun x population proper => ?_,
      ⟨SMC.Population.Bind.laneProgram_safe count
        (Weighted.ComposeQBS.reweight_safe samplerSafe), rfl⟩⟩
    have pasted := Ch.Meaning.Square.Carries.Commutes.under population
      (fun draws => SMC.Population.Bind.weighted_square count samplerSafe (encode x) draws)
    rw [proper] at pasted
    exact pasted.symm.trans (moves x)

/-- `propagate`: continue every lane by a weighted sampler at its value and
multiply its weight by the returned weight. The obligation is the sequential
equation in bind form at the quasi-Borel s-finite law. -/
@[macro_inline] def propagate {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    (sampler : (context, current) ⊢ Prob (next × ℝ≥0))
    (firstSafe : Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Meaning.Safe second Probability.Measure.Set.univ)
    (law : ∃ samplerSafe : Meaning.Safe sampler Probability.Measure.Set.univ, ∀ x,
      Probability.QuasiBorel.SFinite.bind
          (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
            (Ch.Meaning.Safe.Meaning.meaning first firstSafe
              (Exact.Encoded.lawEncoding encoding.measurable x)))
          (Probability.QuasiBorel.SFinite.stepBarycenter
            (Weighted.ComposeQBS.weightedSteps samplerSafe
              (Exact.Encoded.lawEncoding encoding.measurable x))) =
        Ch.Meaning.Space.Monad.Laws.embed right (Ch.Meaning.Space.Types.space next)
          (Ch.Meaning.Safe.Meaning.meaning second secondSafe
            (Exact.Encoded.lawEncoding encoding.measurable x))) :
    Encoded.MoveAnswer source environment count first second encoding :=
  propagateAt (Exact.Encoded.lawEncoding encoding.measurable) count sampler firstSafe secondSafe law

theorem barycenter_stepBarycenter {current next : Ty}
    (currentType : FirstOrder current) (nextType : FirstOrder next)
    {sampler : (context, current) ⊢ Prob (.product next (.real .nonneg))}
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment)
      (.product nextType (.real .nonneg)) sampler)
    {left right : Grade} {first : Code context left current} {second : Code context right next}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType first)
    (secondMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment nextType second)
    (law : ∀ parameter,
      (firstMeaning.kernel (encoding.encode parameter)).bind
          (barycenterKernel (sectionAt samplerMeaning.kernel (encoding.encode parameter))) =
        secondMeaning.kernel (encoding.encode parameter)) :
    ∀ x,
      Probability.QuasiBorel.SFinite.bind
          (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
            (Ch.Meaning.Safe.Meaning.meaning first firstMeaning.safe
              (Exact.Encoded.lawEncoding encoding.measurable x)))
          (Probability.QuasiBorel.SFinite.stepBarycenter
            (Weighted.ComposeQBS.weightedSteps samplerMeaning.safe
              (Exact.Encoded.lawEncoding encoding.measurable x))) =
        Ch.Meaning.Space.Monad.Laws.embed right (Ch.Meaning.Space.Types.space next)
          (Ch.Meaning.Safe.Meaning.meaning second secondMeaning.safe
            (Exact.Encoded.lawEncoding encoding.measurable x)) := by
  intro x
  apply Ch.Meaning.FirstOrder.Values.lawMeasure_injective .sfin nextType
  have rhs :
      Ch.Meaning.FirstOrder.Values.lawMeasure .sfin nextType
          (Ch.Meaning.Space.Monad.Laws.embed right (Ch.Meaning.Space.Types.space next)
            (Ch.Meaning.Safe.Meaning.meaning second secondMeaning.safe
              (Exact.Encoded.lawEncoding encoding.measurable x))) =
        secondMeaning.kernel (encoding.encode x) := by
    rw [Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
    exact (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply secondMeaning
      (encoding.encode x)).symm
  rw [rhs, ← law x]
  refine (Ch.Meaning.Retry.Kernel.lawMeasure_bind_reading currentType nextType
      (Ch.Meaning.Space.Monad.Laws.embed left (Ch.Meaning.Space.Types.space current)
        (Ch.Meaning.Safe.Meaning.meaning first firstMeaning.safe
          (Exact.Encoded.lawEncoding encoding.measurable x)))
      (Probability.QuasiBorel.SFinite.stepBarycenter
        (Weighted.ComposeQBS.weightedSteps samplerMeaning.safe
          (Exact.Encoded.lawEncoding encoding.measurable x)))
      (barycenterKernel (sectionAt samplerMeaning.kernel (encoding.encode x)))
      fun value => ?_).trans ?_
  · refine (Probability.Measure.Measure.eq_iff_lintegral _ _).mpr fun integrand integrandM => ?_
    erw [barycenterKernel_apply, lintegral_barycenter _ integrandM, sectionAt_apply,
      Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
      Ch.Meaning.FirstOrder.Values.lawMeasure_eq .prob,
      Probability.Measure.lintegral_map _ _ _ (weighted_integrand_measurable integrandM),
      Ch.Meaning.FirstOrder.Values.lawMeasure_eq .sfin,
      Probability.Measure.lintegral_map _ _ _ integrandM]
    let lifted := Probability.QuasiBorel.SFinite.measurableTest
      (integrandM.comp (Ch.Meaning.FirstOrder.Values.toAtomic_measurable nextType))
    change _ = Probability.Measure.lintegral
        (Probability.QuasiBorel.SFinite.bind
          (Probability.QuasiBorel.SFinite.ofProbability
            (Ch.Meaning.Safe.Meaning.meaning sampler samplerMeaning.safe
              (Ch.Meaning.Space.Comparison.ofAtomic currentType value,
                Exact.Encoded.lawEncoding encoding.measurable x)))
          (Probability.QuasiBorel.SFinite.weightedLane
            (Ch.Meaning.Space.Types.space next))).val lifted
    rw [Probability.QuasiBorel.SFinite.bind_val,
      Probability.Measure.Measure.lintegral_bind _ _
        (Probability.QuasiBorel.SFinite.weight_measurable lifted),
      Probability.QuasiBorel.SFinite.ofProbability_val]
    apply Probability.Measure.lintegral_congr
    intro draw
    exact (Probability.QuasiBorel.SFinite.lintegral_weightedLane lifted draw).symm
  · rw [Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
    have lhs :
        Ch.Meaning.FirstOrder.Values.lawMeasure left currentType
            (Ch.Meaning.Safe.Meaning.meaning first firstMeaning.safe
              (Exact.Encoded.lawEncoding encoding.measurable x)) =
          firstMeaning.kernel (encoding.encode x) :=
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply firstMeaning
        (encoding.encode x)).symm
    rw [lhs]

private theorem incrementSubstitution_safe {current next : Ty} :
    ∀ {ty : Ty} (boundVar : Var (next :: current :: context) ty),
      Meaning.Safe
        (SMC.Forms.Population.incrementSubstitution (context := context) (current := current)
          (next := next) boundVar)
        Probability.Measure.Set.univ
  | _, .head => Ch.Meaning.Safe.var .head
  | _, .tail .head => Ch.Meaning.Safe.projectFirst (Ch.Meaning.Safe.var (.tail .head))
  | _, .tail (.tail outer) => Ch.Meaning.Safe.var (.tail (.tail outer))

theorem propagateLane_safe {current next : Ty}
    {proposal : (context, current) ⊢ Prob next}
    {increment : (context, current, next) ⊢ ℝ≥0}
    (proposalSafe : Meaning.Safe proposal Probability.Measure.Set.univ)
    (incrementSafe : Meaning.Safe increment Probability.Measure.Set.univ) :
    Meaning.Safe (propagateLane proposal increment) Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.bind
    (Ch.Meaning.Safe.subst proposal Exact.Weighting.valueSubstitution
      Exact.Weighting.valueSubstitution_safe proposalSafe)
    (Ch.Meaning.Safe.ret
      (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.var .head)
        (Ch.Meaning.Safe.binary (.mul rfl)
          (Ch.Meaning.Safe.projectSecond (Ch.Meaning.Safe.var (.tail .head)))
          (Ch.Meaning.Safe.subst increment SMC.Forms.Population.incrementSubstitution
            incrementSubstitution_safe incrementSafe))))

def propagateSampler {current next : Ty}
    (proposal : (context, current) ⊢ Prob next)
    (increment : (context, current, next) ⊢ ℝ≥0) :
    (context, current) ⊢ Prob (next × ℝ≥0) :=
  ch% do
    let value ← proposal
    return (value, increment)

theorem propagateSampler_safe {current next : Ty}
    {proposal : (context, current) ⊢ Prob next}
    {increment : (context, current, next) ⊢ ℝ≥0}
    (proposalSafe : Meaning.Safe proposal Probability.Measure.Set.univ)
    (incrementSafe : Meaning.Safe increment Probability.Measure.Set.univ) :
    Meaning.Safe (propagateSampler proposal increment) Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.bind proposalSafe
    (Ch.Meaning.Safe.ret (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.var .head) incrementSafe))

theorem propagateLane_law {current next : Ty}
    {proposal : (context, current) ⊢ Prob next}
    {increment : (context, current, next) ⊢ ℝ≥0}
    (proposalSafe : Meaning.Safe proposal Probability.Measure.Set.univ)
    (incrementSafe : Meaning.Safe increment Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier)
    (lane : (Probability.QuasiBorel.SFinite.Lane (Ch.Meaning.Space.Types.space current)).Carrier) :
    Ch.Meaning.Safe.Meaning.meaning (propagateLane proposal increment)
        (propagateLane_safe proposalSafe incrementSafe) (lane, input) =
      Probability.QuasiBorel.SFinite.bindStep
        (Weighted.ComposeQBS.weightedSteps
          (propagateSampler_safe proposalSafe incrementSafe) input)
        lane := by
  let subPropSafe := Ch.Meaning.Safe.subst proposal Exact.Weighting.valueSubstitution
    Exact.Weighting.valueSubstitution_safe proposalSafe
  let subIncSafe := Ch.Meaning.Safe.subst increment SMC.Forms.Population.incrementSubstitution
    incrementSubstitution_safe incrementSafe
  let pairSafe := Ch.Meaning.Safe.pair (Ch.Meaning.Safe.var .head)
    (Ch.Meaning.Safe.binary (.mul rfl)
      (Ch.Meaning.Safe.projectSecond (Ch.Meaning.Safe.var (.tail .head))) subIncSafe)
  erw [Ch.Meaning.Safe.Meaning.bind_apply_everywhere _ _ _ subPropSafe
      (Ch.Meaning.Safe.ret pairSafe),
    Ch.Meaning.Space.Monad.Laws.sequence_apply]
  have propRead := Ch.Meaning.Safe.Meaning.subst_at proposal proposalSafe
    Exact.Weighting.valueSubstitution Exact.Weighting.valueSubstitution_safe subPropSafe
    (lane, input) (lane.1, input) fun boundVar => by
      cases boundVar with
      | head =>
          exact (Ch.Meaning.Safe.Rules.projectFirst_apply
            (.var (.head : Var (.product current (.real .nonneg) :: context)
              (.product current (.real .nonneg)))) _ (Ch.Meaning.Safe.var _) (lane, input)).trans
            (congrArg Prod.fst
              (Ch.Meaning.Safe.Values.var_apply
                (.head : Var (.product current (.real .nonneg) :: context)
                  (.product current (.real .nonneg)))
                (Ch.Meaning.Safe.var _) (lane, input)))
      | tail outer => exact Ch.Meaning.Safe.Values.var_apply (.tail outer) _ _
  change Probability.QuasiBorel.Probability.bind
      (Ch.Meaning.Safe.Meaning.meaning (proposal.subst Exact.Weighting.valueSubstitution)
        subPropSafe (lane, input)) _ = _
  rw [propRead]
  have rhsBind :
      Probability.QuasiBorel.SFinite.bindStep
          (Weighted.ComposeQBS.weightedSteps
            (propagateSampler_safe proposalSafe incrementSafe) input)
          lane =
        Probability.QuasiBorel.Probability.bind
          (Ch.Meaning.Safe.Meaning.meaning proposal proposalSafe (lane.1, input))
          (Probability.QuasiBorel.Hom.comp
            (Probability.QuasiBorel.Hom.comp
              (Probability.QuasiBorel.Probability.map
                (Probability.QuasiBorel.SFinite.reweightLane (Ch.Meaning.Space.Types.space next)))
              (Probability.QuasiBorel.Probability.map
                (Probability.QuasiBorel.Space.pairLeft
                  Probability.QuasiBorel.SFinite.finiteWeightSpace
                  (Probability.QuasiBorel.SFinite.Lane (Ch.Meaning.Space.Types.space next))
                  lane.2)))
            (Probability.QuasiBorel.Hom.comp
              (Ch.Meaning.Safe.Meaning.meaning
                (.ret (.pair (.var .head) increment))
                (Ch.Meaning.Safe.ret (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.var .head) incrementSafe)))
              (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Hom.identity _)
                (Probability.QuasiBorel.Hom.constant _ _ (lane.1, input))))) := by
    change (Probability.QuasiBorel.Hom.comp
        (Probability.QuasiBorel.Probability.map
          (Probability.QuasiBorel.SFinite.reweightLane (Ch.Meaning.Space.Types.space next)))
        (Probability.QuasiBorel.Probability.map
          (Probability.QuasiBorel.Space.pairLeft
            Probability.QuasiBorel.SFinite.finiteWeightSpace
            (Probability.QuasiBorel.SFinite.Lane (Ch.Meaning.Space.Types.space next))
            lane.2)))
        (Ch.Meaning.Safe.Meaning.meaning (propagateSampler proposal increment)
          (propagateSampler_safe proposalSafe incrementSafe) (lane.1, input)) = _
    erw [Ch.Meaning.Safe.Meaning.bind_apply_everywhere _ _ _ proposalSafe
        (Ch.Meaning.Safe.ret (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.var .head) incrementSafe)),
      Ch.Meaning.Space.Monad.Laws.sequence_apply]
    change Probability.QuasiBorel.Probability.map _
      (Probability.QuasiBorel.Probability.map _
        (Probability.QuasiBorel.Probability.bind _ _)) = _
    rw [Probability.QuasiBorel.Probability.map_bind, Probability.QuasiBorel.Probability.map_bind]
    rfl
  rw [rhsBind]
  apply congrArg
    (Probability.QuasiBorel.Probability.bind
      (Ch.Meaning.Safe.Meaning.meaning proposal proposalSafe (lane.1, input)))
  apply Probability.QuasiBorel.Hom.ext
  intro proposed
  change Ch.Meaning.Safe.Meaning.meaning (.ret _) (Ch.Meaning.Safe.ret pairSafe)
      (proposed, lane, input) =
    Probability.QuasiBorel.Probability.map _
      (Probability.QuasiBorel.Probability.map _
        (Ch.Meaning.Safe.Meaning.meaning (.ret (.pair (.var .head) increment))
          (Ch.Meaning.Safe.ret (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.var .head) incrementSafe))
          (proposed, lane.1, input)))
  erw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ pairSafe,
    Ch.Meaning.Safe.Rules.ret_everywhere_of _ _
      (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.var .head) incrementSafe),
    Probability.QuasiBorel.Probability.map_pure, Probability.QuasiBorel.Probability.map_pure]
  have incRead := Ch.Meaning.Safe.Meaning.subst_at increment incrementSafe
    SMC.Forms.Population.incrementSubstitution incrementSubstitution_safe subIncSafe
    (proposed, lane, input) (proposed, lane.1, input) fun boundVar => by
      cases boundVar with
      | head => exact Ch.Meaning.Safe.Values.var_apply .head _ _
      | tail inner =>
          cases inner with
          | head =>
              exact (Ch.Meaning.Safe.Rules.projectFirst_apply
                (.var (.tail .head : Var (next :: .product current (.real .nonneg) :: context)
                  (.product current (.real .nonneg))))
                _ (Ch.Meaning.Safe.var _) (proposed, lane, input)).trans
                (congrArg Prod.fst
                  (Ch.Meaning.Safe.Values.var_apply
                    (.tail .head : Var (next :: .product current (.real .nonneg) :: context)
                      (.product current (.real .nonneg)))
                    (Ch.Meaning.Safe.var _) (proposed, lane, input)))
          | tail outer => exact Ch.Meaning.Safe.Values.var_apply (.tail (.tail outer)) _ _
  erw [Ch.Meaning.Safe.Rules.pair_apply _ _ _ (Ch.Meaning.Safe.var .head)
      (Ch.Meaning.Safe.binary (.mul rfl)
        (Ch.Meaning.Safe.projectSecond (Ch.Meaning.Safe.var (.tail .head))) subIncSafe),
    Ch.Meaning.Safe.Rules.pair_apply _ _ _ (Ch.Meaning.Safe.var .head) incrementSafe,
    Ch.Meaning.Safe.Values.binary_apply _ _ _ _
      (Ch.Meaning.Safe.projectSecond (Ch.Meaning.Safe.var (.tail .head))) subIncSafe,
    Ch.Meaning.Safe.Rules.projectSecond_apply _ _ (Ch.Meaning.Safe.var (.tail .head)),
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply,
    Ch.Meaning.Safe.Values.var_apply]
  apply congrArg (Probability.QuasiBorel.Probability.pure
    (Probability.QuasiBorel.SFinite.Lane (Ch.Meaning.Space.Types.space next)))
  apply Prod.ext
  · rfl
  · rw [incRead]
    exact NNReal.ext (by unfold Ch.Meaning.Space.Operations.binaryValue; rfl)

theorem propagateSampler_section {current next : Ty}
    (currentType : FirstOrder current) (nextType : FirstOrder next)
    {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) nextType proposal)
    (increment : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (input : Env base context) :
    sectionAt
        (⟨propagateSampler_safe proposalMeaning.safe
          (Meaning.Safe.of_pure increment.evidence.pure (region := Set.univ))⟩ :
          Meaning.Safe.FirstOrder.FirstOrderInterpretation
            (FirstOrderContext.cons currentType environment)
            (.product nextType (.real .nonneg))
            (propagateSampler proposal increment.value)).kernel
        input =
      incrementKernel (sectionAt proposalMeaning.kernel input)
        (sectionAtFinite proposalMeaning.kernel_isSFinite input)
        (incrementAt environment currentType nextType increment input)
        (incrementAt_measurable environment currentType nextType increment input) := by
  let samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment)
      (.product nextType (.real .nonneg))
      (propagateSampler proposal increment.value) :=
    ⟨propagateSampler_safe proposalMeaning.safe
      (Meaning.Safe.of_pure increment.evidence.pure (region := Set.univ))⟩
  let retValue : Val (next :: current :: context) (.product next (.real .nonneg)) :=
    .pair (.var .head) increment.value
  have retEvidence : Ch.Meaning.Measurable.ValueEvidence
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.product nextType (.real .nonneg)) retValue :=
    ⟨_, Ch.Meaning.Space.ValueMeasurable.pair
      (Ch.Meaning.Space.ValueMeasurable.var _ .head) increment.evidence.measurable⟩
  apply Kernel.ext
  intro value
  rw [sectionAt_apply, incrementKernel_apply, sectionAt_apply]
  have bindEq := Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret nextType
    retEvidence.pure samplerMeaning (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
      (value := retValue) retEvidence.pure)
    (value, input)
    (MeasurableMap.comp retEvidence.measurable
      (section_pair_measurable (environment := FirstOrderContext.cons currentType environment)
        nextType.space (value, input)))
  refine bindEq.trans ?_
  exact map_congr_fun _ _ _ _ rfl fun proposed => by
    simp only [incrementAt, ChurchValue.eval, phrase_eval, Var.get]

@[macro_inline, trust_claim] def propagateProgramMove {left right : Grade}
    {first : Code context left current} {second : Code context right next}
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType first)
    (secondMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment nextType second)
    (proposal : (context, current) ⊢ Prob next)
    (increment : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (law : ∃ reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) nextType proposal,
      ∀ parameter,
        SeqRN (firstMeaning.kernel (encoding.encode parameter))
          (secondMeaning.kernel (encoding.encode parameter))
          (sectionAt reading.kernel (encoding.encode parameter))
          (incrementAt environment currentType nextType increment (encoding.encode parameter))) :
    Encoded.MoveAnswer source environment count first second encoding where
  exhibit := propagateProgram count proposal increment.value
  holds := by
    obtain ⟨reading, equation⟩ := law
    have incSafe := Meaning.Safe.of_pure increment.evidence.pure (region := Set.univ)
    let laneSafe := propagateLane_safe reading.safe incSafe
    let samplerSafe := propagateSampler_safe reading.safe incSafe
    let samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment)
        (.product nextType (.real .nonneg))
        (propagateSampler proposal increment.value) := ⟨samplerSafe⟩
    refine ⟨(_, _), _, ⟨⟨firstMeaning.safe, rfl⟩, ⟨secondMeaning.safe, rfl⟩⟩,
      fun x population proper => ?_, ⟨SMC.Population.Bind.laneProgram_safe count laneSafe, rfl⟩⟩
    have pasted := Ch.Meaning.Square.Carries.Commutes.under population
      (fun draws => SMC.Population.Bind.lane_square count laneSafe samplerSafe
        (Exact.Encoded.lawEncoding encoding.measurable x)
        (propagateLane_law reading.safe incSafe
          (Exact.Encoded.lawEncoding encoding.measurable x))
        draws)
    rw [proper] at pasted
    refine pasted.symm.trans ?_
    exact barycenter_stepBarycenter (encoding := encoding) currentType nextType samplerMeaning
      firstMeaning secondMeaning (fun parameter => by
        rw [propagateSampler_section (environment := environment) currentType nextType reading
          increment (encoding.encode parameter)]
        exact (seq_rn_iff_bind
          (sectionAtFinite reading.kernel_isSFinite (encoding.encode parameter))
          (incrementAt_measurable environment currentType nextType increment
            (encoding.encode parameter))).mp (equation parameter)) x

/-- `extendAt`: propagate by the step's properly weighted sampler at an
arbitrary QBS encoding without first-order carrier restrictions. -/
@[macro_inline] def extendAt {X : Core.Law.QSpace} {current next : Ty}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (count : Nat) [NeZero count] {grade : Grade} {stepGrade : Grade}
    {target : Code context grade current}
    {step : Code (current :: context) stepGrade next}
    (targetSafe : Meaning.Safe target Probability.Measure.Set.univ)
    (sampler : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding current encode) next)
      step) :
    SMC.Population.Target.MoveAnswer encode count count target (.bind target step) :=
  let stepAnswer := SMC.Population.Bind.stepAt count sampler
  let stepSafe : Meaning.Safe step Probability.Measure.Set.univ :=
    ((Core.Law.sem_churchLaw_iff step stepAnswer.target).mp stepAnswer.denotation).choose
  SMC.Population.Target.ofStepAt stepAnswer ⟨targetSafe, rfl⟩
    ⟨Meaning.Safe.bind targetSafe stepSafe, rfl⟩ fun x => by
      obtain ⟨stepSafe', stepReads⟩ :=
        (Core.Law.sem_churchLaw_iff step stepAnswer.target).mp stepAnswer.denotation
      show Probability.QuasiBorel.SFinite.bind
          (Ch.Meaning.Space.Monad.Laws.embed grade (Ch.Meaning.Space.Types.space current)
            (Ch.Meaning.Safe.Meaning.meaning target targetSafe (encode x)))
          (MCMC.Invariant.Law.sectionLaw stepAnswer.target (encode x)) =
        Ch.Meaning.Space.Monad.Laws.embed (Grade.join grade stepGrade)
          (Ch.Meaning.Space.Types.space next)
          (Ch.Meaning.Safe.Meaning.meaning (.bind target step)
            (Meaning.Safe.bind targetSafe stepSafe) (encode x))
      rw [stepReads,
        Ch.Meaning.Safe.Meaning.bind_embed_everywhere target step
          (Meaning.Safe.bind targetSafe stepSafe) targetSafe stepSafe' (encode x)]
      rfl

/-- `extend`: propagate by the step's properly weighted sampler. The population
moves from `π` to `bind π step`, and the weight is the premise's exhibit. -/
@[macro_inline] def extend {grade : Grade} {target : Code context grade current}
    {step : (context, current) ⊢ Measure next}
    (targetSafe : Meaning.Safe target Probability.Measure.Set.univ)
    (sampler : Encoded.WeightedStepAnswer source environment currentType step
      encoding) :
    Encoded.MoveAnswer source environment count target (.bind target step)
      encoding :=
  extendAt (Exact.Encoded.lawEncoding encoding.measurable) count targetSafe
    (Weighted.Law.reencode sampler
      (Weighted.Law.extend_covers currentType encoding))

/-! ### Importance for a step -/

section Importance

variable {β : Type} {parameters : Space β} {ty : Ty} {result : FirstOrder ty}
  {encoding : Encoding parameters environment}

/-- `importanceStep`: a properly weighted sampler for a scored program, from
a proposal and the program's density against it. It is `importance` with the
proposal as its own sampler and the density's value returned as code. -/
@[macro_inline] def importanceStep {program : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result proposal)
    (density : Exact.Encoded.ChurchDensityAnswer parameters environment result .sfin program
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment program
      encoding :=
  Weighted.Estimators.Importance.importance proposal proposalMeaning.safe
    (Weighted.Estimators.Importance.selfSampler proposalMeaning.safe)
    (Weighted.Estimators.Estimate.estimateOfDensity (Density.Code.densityCodeOfValue density))

end Importance

/-- `importanceStep` at a step program: the proposal and the density live under
the current value, read through the extended encoding. -/
@[macro_inline] def importanceStepAt {step : (context, current) ⊢ Measure next}
    {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) nextType proposal)
    (density : Exact.Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) nextType .sfin step
      (proposalMeaning.kernel.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable)
      (Encoding.extend currentType (inner := encoding))) :
    Encoded.WeightedStepAnswer source environment currentType step encoding :=
  importanceStep proposalMeaning density

/-! ### SMC -/

/-- Law-level population replication at an arbitrary QBS encoding without
first-order carrier restrictions. -/
@[macro_inline] def populationOfWeightedAt {X : Core.Law.QSpace} {current : Ty}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (count : Nat) [NeZero count] {grade : Grade} {target : Code context grade current}
    (initial : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode current) target) :
    Core.Law.LawAnswer (SMC.Population.Law.weightedPopulationAt encode current count) target :=
  SMC.Population.Replicate.replicateAt count initial

/-- Inference rule lifting a single-particle properly weighted sampler
(`WeightedSampler target`) into an independent `count`-particle properly
weighted population (`WeightedSampler target (count := count)`) by replicating
the sampler across all `count` lanes.

Takes one `WeightedSamplerAnswer` premise for `target` and discharges the
`WeightedPopulationAnswer` guarantee at the same unnormalized law without
additional semantic assumptions.

Surface usage: applied automatically by `derive` or explicitly via
`apply_rule populationOfWeighted` inside a `request ... : WeightedSampler target (count := n)` script. -/
@[api rules, macro_inline] def populationOfWeighted {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context)}
    {target : context ⊢ Measure current}
    (initial : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode current) target) :
    Core.Law.LawAnswer (SMC.Population.Law.weightedPopulationAt encode current count) target :=
  populationOfWeightedAt encode count initial

/-- Law-level Sequential Monte Carlo composition at an arbitrary QBS encoding
without first-order carrier restrictions. -/
@[macro_inline] def smcAt {X : Core.Law.QSpace} {current ty : Ty}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (count : Nat) [NeZero count] {left right : Grade}
    {first : Code context left current} {model : Code context right ty}
    (initial : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode current) first)
    (moves : SMC.Population.Target.MoveAnswer encode count count first model) :
    Core.Law.LawAnswer (SMC.Population.Law.weightedPopulationAt encode ty count) model :=
  SMC.Population.Target.runAt (SMC.Population.Replicate.replicateAt count initial) moves

/-- Sequential Monte Carlo composition rule: replicates an initial
single-particle weighted sampler for `first` across `count` lanes and applies a
population `Move` from `first` to `model`, delivering a `count`-particle
properly weighted population for `model`.

Produces two subrequest obligations: an initial `WeightedSampler first` answer
and a `Move first model (count := count)` transition answer, discharging proper
weighting for `model`'s unnormalized `Measure` law at every encoded parameter.

Surface usage inside `request ... : WeightedSampler model (count := n) := by`:
`apply_rule smc (initial := ...) (moves := ...)` (chaining intermediate moves
with `≫`). -/
@[api rules, macro_inline] def smc {ty : Ty} {left right : Grade}
    {first : Code context left current} {model : Code context right ty}
    (initial : Weighted.Answer.Encoded.WeightedSamplerAnswer source environment
      first encoding)
    (moves : Encoded.MoveAnswer source environment count first model encoding) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count model encoding :=
  smcAt (Exact.Encoded.lawEncoding encoding.measurable) count initial moves

/-- Law-level pushforward rule for weighted populations at an arbitrary QBS
encoding without first-order carrier restrictions. -/
@[macro_inline] def observedAt {X : Core.Law.QSpace} {current next : Ty}
    (encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context))
    (count : Nat) [NeZero count] {grade : Grade} {target : Code context grade current}
    {map : (context, current) ⊢ next}
    (mapSafe : Meaning.Safe map Probability.Measure.Set.univ)
    (population : Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode current count) target) :
    Core.Law.LawAnswer
      (SMC.Population.Law.weightedPopulationAt encode next count)
      (.bind target (.ret map)) :=
  SMC.Population.Map.mapAt count mapSafe population

/-- Pushforward rule for weighted populations: maps a pure λCh value `map` over
every lane's particle value while keeping all lane weights and particle count
unchanged, turning a population for `target` into one for
`target >>= fun x => ret (map x)`.

Takes a pure `ChurchValue` (`map`) and a `WeightedPopulationAnswer` premise for
`target`, discharging proper weighting for the post-composed target without
reweighting.

Surface usage: applied automatically by `derive` or explicitly via
`apply_rule observed` when a `WeightedSampler (count := n)` target ends with a
pure projection or transformation. -/
@[api rules, macro_inline, trust_claim] def observed {target : context ⊢ Measure current}
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (population : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count target
      encoding) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count
      (.bind target (.ret map.value)) encoding :=
  observedAt (Exact.Encoded.lawEncoding encoding.measurable) count
    (Meaning.Safe.of_pure map.evidence.pure (region := _)) population

/-- A properly weighted population for a scored model is a weighted population
for its normalization, at the certified mass. -/
@[macro_inline] def smcNormalized {ty : Ty} {result : FirstOrder ty} {model : context ⊢ Measure ty}
    (normalized : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk model)))
    (scored : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result model)
    (mass : MassEvidence (scored.kernel.precomp encoding.encode encoding.measurable))
    (population : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count model
      encoding) :
    RePPL.Inference.Exact.Encoded.ChurchPopulationUpToConstantAnswer source environment result count model encoding where
  exhibit := population.exhibit
  holds := by
    obtain ⟨_, delivered, invariant, ⟨populationMeaning, populationLaw⟩⟩ :=
      SMC.Population.Kernel.view result population
    subst populationLaw
    refine law_view_of normalized
      ⟨(populationMeaning.kernel).precomp encoding.encode encoding.measurable,
        ⟨normalized.kernel.precomp encoding.encode encoding.measurable,
          ⟨rfl, fun parameter => normalized.kernel_isProbability (encoding.encode parameter)⟩, ?_⟩,
        ⟨populationMeaning, rfl⟩⟩
    exact populationWeightedUpToConstant_of_invariant (weightedPopulation_law invariant) mass
      (normalized_precomp_kernel encoding.encode encoding.measurable normalized scored mass)

end RePPL.Inference.SMC.Templates

namespace RePPL

/-- `first ≫ rest` runs the move `first`, then the move `rest`: `first.andThen
rest`, for a move between targets (`MoveAnswer.andThen`) and for a conditional
move (`ConditionalMoveAnswer.andThen`). It associates to the right, so a chain
of moves, one per line, builds the right-nested composition. The notation is
scoped to `RePPL`, so it is in force inside every `RePPL` namespace and after
`open RePPL`. -/

scoped syntax:80 (name := moveThen) term:81 " ≫ " term:80 : term

macro_rules (kind := moveThen)
  | `($first ≫ $rest) => `(($first).andThen $rest)

end RePPL
