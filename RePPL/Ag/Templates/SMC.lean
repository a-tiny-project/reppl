import RePPL.Ag.Continuous.SMC
import RePPL.Ag.Continuous.Priority
import RePPL.Ag.Continuous.Tools
import RePPL.Ag.Weighted.Compose
import RePPL.Ag.Weighted.Finite
import RePPL.Ag.Templates.Requests
import RePPL.Ag.Templates.Importance
import RePPL.Ch.TypeNotation

/-! # SMC as a composition of moves over target programs

A sequential Monte Carlo sampler carries a population of weighted draws from
one target to the next. Here every target is a Church program, and every step
between two targets is an answer to one request about that pair of programs:
a `MoveAnswer π π'` exhibits a population program and proves, at every encoded
parameter, Problib's `StepInvariant` from `π`'s kernel to `π'`'s. Moves compose
by `step_invariant_comp` (`MoveAnswer.andThen`, written `≫`), and an SMC sampler is an
initial properly weighted draw per lane followed by one composed move whose last
target is the model (`smcAnswer`).

The move templates take Church code as parameters and answers about code as
premises. None takes a weight from its caller. The proofs two of them take are
named obligations about the caller's code: `PriorityLaw` for a priority, and
SMCP3's support condition:

| template     | premise                                            | contract                    |
|--------------|----------------------------------------------------|-----------------------------|
| `propagate`  | a weighted sampler and its sequential equation     | `stageLane_law`             |
| `extend` | a properly weighted sampler for the step program | `propagate` |
| `importanceStep` | a proposal and the step's density against it   | `importance_law`            |
| `rejuvenate` | an invariant-kernel answer for the target          | `stageLane_law`             |
| `resample`   | that the target has a law                          | `resample_step_invariant`   |
| `smcp3Move`  | densities of both targets and of `K` and `L`       | `propagate`                 |

`priorityResample` takes the target's interpretation and a `PriorityLaw`, and its
contract is `priority_resample_invariant`. `smcp3Move` is in `Templates/SMCP3.lean`.

`extend` moves `π` to `bind π step`. The prefix targets of a sequential
model are these binds, so the model's own steps are the step programs, and the
weight a lane gains is the weight the step's sampler returns. A bootstrap
particle filter answers the step's sampler premise with `importanceStep` at the
step's unscored body, whose density `derive` reads off the scored step.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open RePPL.Ag.Continuous
open Ch Ch.Semantics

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
    (kernel : Kernel (FirstOrderContext.cons currentType environment).space target)
    (parameter : α) (value : current.denote base) :
    sectionAt (environment := environment) kernel (encode parameter) value =
      (kernel.precomp (extendEncode encode) (extendEncode_measurable currentType measurable))
        (parameter, value) := by
  rw [sectionAt_apply, Kernel.precomp_apply]
  rfl

/-! ### The move request -/

section Move

variable (source environment) {current next : Ty} (currentType : FirstOrder current)
  (nextType : FirstOrder next) (encode : α → Env base context)
  (measurable : MeasurableMap source environment.space encode)

/-- Population steps delivered as Church code over the population: a program
whose section at every encoded parameter is the requested step. -/
@[implicit_reducible] def churchPopulationStepFamily (count : Nat) :
    Interface (α → Kernel (populationType count currentType).space
      (populationType count nextType).space) where
  Exhibit := (context, populationTy count current) ⊢ Prob (populationTy count next)
  realizes program step :=
    ∃ interpretation : Interpretation
        (FirstOrderContext.cons (populationType count currentType) environment)
        (populationType count nextType) program,
      ∀ parameter, sectionAt ⟦interpretation⟧ (encode parameter) = step parameter

/-- A move from one target to the next: at every parameter, the step carries
every population invariant for the first target to one invariant for the
second. -/
@[implicit_reducible] def moveRequest (count : Nat) [NeZero count]
    (delivery : Interface (α → Kernel (populationType count currentType).space
      (populationType count nextType).space)) :
    Request (Kernel source currentType.space × Kernel source nextType.space) :=
  request delivery fun targets step => ∀ parameter,
    StepInvariant (churchLanes count) (churchLanes count) (targets.1 parameter)
      (targets.2 parameter) (step parameter)

/-- A move between two target programs, delivered as a population program.
Its subject pairs the two programs' law meanings, each read as its kernel at
the encoded parameters. -/
abbrev MoveAnswer (count : Nat) [NeZero count] (first : context ⊢ Measure current)
    (second : context ⊢ Measure next) :=
  Answer ((churchLawSubject context .sfin current).product (churchLawSubject context .sfin next))
    ((moveRequest source currentType nextType count
      (churchPopulationStepFamily environment currentType nextType encode count)).pullback
      fun laws => (familyView source environment currentType encode measurable laws.1,
        familyView source environment nextType encode measurable laws.2))
    (first, second)

/-- The class form of `MoveAnswer`. -/
abbrev Encoded.MoveAnswer (count : Nat) [NeZero count] (first : context ⊢ Measure current)
    (second : context ⊢ Measure next)
    (encoding : Encoding source environment := by infer_encoding) :=
  Templates.MoveAnswer source environment currentType nextType encoding.encode encoding.measurable
    count
    first second

end Move

variable {current middle next : Ty} {currentType : FirstOrder current}
  {middleType : FirstOrder middle} {nextType : FirstOrder next}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment} {count : Nat} [NeZero count]

/-- The pair form of `law_view_of`: a request about two kernels, satisfied at
the first-order kernels of two programs, is satisfied at the two programs' law
meanings. -/
theorem lawPair_holds_of {first : context ⊢ Measure current} {second : context ⊢ Measure next}
    (firstMeaning : HigherOrder.FirstOrderInterpretation environment currentType first)
    (secondMeaning : HigherOrder.FirstOrderInterpretation environment nextType second)
    {request : Request (Kernel source currentType.space × Kernel source nextType.space)}
    {exhibit : RequestExh request}
    (holds : ∃ witness,
      Sat request (firstMeaning.kernel.precomp encode measurable,
        secondMeaning.kernel.precomp encode measurable) witness ∧
      Realizes (Iface request) exhibit witness) :
    ∃ laws witness,
      Sem ((churchLawSubject context .sfin current).product (churchLawSubject context .sfin next))
        (first, second) laws ∧
      Sat (request.pullback fun laws =>
        (familyView source environment currentType encode measurable laws.1,
          familyView source environment nextType encode measurable laws.2)) laws witness ∧
      Realizes (Iface request) exhibit witness := by
  obtain ⟨witness, satisfied, realized⟩ := holds
  exact ⟨(_, _), witness,
    ⟨lawDenotation first firstMeaning.interpretable,
      lawDenotation second secondMeaning.interpretable⟩,
    satisfied, realized⟩

/-- A move from a population program whose step is invariant between the
first-order kernels of the two targets. The two meanings say the targets have
laws, and they only prove the answer, so the exhibit is the program. The
ledger carries the premises' ledgers. -/
@[macro_inline] def moveOf {first : context ⊢ Measure current}
    {second : context ⊢ Measure next}
    (program : (context, populationTy count current) ⊢ Prob (populationTy count next))
    (firstMeaning : HigherOrder.FirstOrderInterpretation environment currentType first)
    (secondMeaning : HigherOrder.FirstOrderInterpretation environment nextType second)
    (law : ∃ step : Interpretation (FirstOrderContext.cons (populationType count currentType)
        environment) (populationType count nextType) program,
      ∀ parameter, StepInvariant (churchLanes count) (churchLanes count)
        (firstMeaning.kernel (encoding.encode parameter))
        (secondMeaning.kernel (encoding.encode parameter))
        (sectionAt ⟦step⟧ (encoding.encode parameter)))
    (ledger : Ledger := .nil) :
    Encoded.MoveAnswer source environment currentType nextType count first second encoding where
  exhibit := program
  ledger := ledger
  holds := by
    obtain ⟨step, invariant⟩ := law
    refine lawPair_holds_of firstMeaning secondMeaning
      ⟨fun parameter => sectionAt ⟦step⟧ (encoding.encode parameter), fun parameter => ?_,
        ⟨step, fun _ => rfl⟩⟩
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    exact invariant parameter

/-- Moves compose: the first move's population program, then the second's.
`step_invariant_comp` is the whole contract. -/
@[macro_inline] def MoveAnswer.andThen {first : context ⊢ Measure current}
    {between : context ⊢ Measure middle} {last : context ⊢ Measure next}
    (move : Encoded.MoveAnswer source environment currentType middleType count first
      between encoding)
    (rest : Encoded.MoveAnswer source environment middleType nextType count between
      last encoding) :
    Encoded.MoveAnswer source environment currentType nextType count first last encoding where
  exhibit := thenProgram move.exhibit rest.exhibit
  ledger := move.ledger.append rest.ledger
  holds := by
    obtain ⟨⟨firstLaw, betweenLaw⟩, step, ⟨firstDenotes, betweenDenotes⟩, invariant,
      ⟨stepMeaning, stepRealizes⟩⟩ := move.holds
    obtain ⟨⟨betweenLaw', lastLaw⟩, restStep, ⟨betweenDenotes', lastDenotes⟩,
      restInvariant, ⟨restMeaning, restRealizes⟩⟩ := rest.holds
    have same : betweenLaw = betweenLaw' :=
      (churchLawSubject context .sfin middle).functional betweenDenotes betweenDenotes'
    subst same
    refine ⟨(firstLaw, lastLaw), fun parameter => sectionAt
        ⟦thenInterpretation environment (populationType count currentType) stepMeaning
          restMeaning⟧ (encoding.encode parameter),
      ⟨firstDenotes, lastDenotes⟩, fun parameter => ?_,
      ⟨thenInterpretation environment (populationType count currentType) stepMeaning
        restMeaning, fun _ => rfl⟩⟩
    dsimp only
    rw [then_apply, stepRealizes, restRealizes]
    exact step_invariant_comp (invariant parameter) (restInvariant parameter)

/-! ### Resampling -/

/-- `resample`: every target is invariant under multinomial resampling, so the
move needs only that the target has a law. -/
@[macro_inline] def resample {target : context ⊢ Measure current}
    (targetMeaning : HigherOrder.FirstOrderInterpretation environment currentType target) :
    Encoded.MoveAnswer source environment currentType currentType count target
      target encoding :=
  moveOf (resampleProgram count) targetMeaning targetMeaning
    ⟨resampleInterpretation count environment currentType, fun parameter =>
      resample_step_invariant count environment currentType (encoding.encode parameter) _⟩

/-- `priorityResample`: draw every child's parent by a priority rather than by
weight, and give the child its parent's weight over its priority, times the
mean priority. The priority is Church code of a lane's value and weight, such
as `sqrtWeightPriority`. Its premise is `PriorityLaw`: the code is
deterministic, and its point is zero only where the lane's weight is zero. -/
@[macro_inline] def priorityResample {target : context ⊢ Measure current}
    (targetMeaning : Nonempty (Interpretation environment currentType target))
    (priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0)
    (priorityLaw : PriorityLaw environment currentType priority) :
    Encoded.MoveAnswer source environment currentType currentType count target
      target encoding :=
  moveOf (priorityResampleProgram count priority)
    (targetMeaning.elim HigherOrder.FirstOrderInterpretation.ofInterpretation)
    (targetMeaning.elim HigherOrder.FirstOrderInterpretation.ofInterpretation) (by
    obtain ⟨priorityMeaning, _, points, positive⟩ := priorityLaw
    exact ⟨priorityResampleInterpretation environment currentType count priorityMeaning,
      fun parameter => priority_resample_step_invariant environment count priorityMeaning points
        positive (encoding.encode parameter) _⟩)

/-! ### Rejuvenation -/

/-- `rejuvenate`: move every lane by a kernel that leaves the target invariant,
keeping its weight. Its lane is the stage at the move's unit-weight draws
(`rejuvenate_refines`), so `stageLane_law` is the contract. -/
@[macro_inline] def rejuvenate {target : context ⊢ Measure current}
    (kernel : Encoded.ChurchInvariantAnswer source environment currentType target encoding) :
    Encoded.MoveAnswer source environment currentType currentType count target
      target encoding :=
  moveOf (ledger := kernel.ledger) (rejuvenateProgram count kernel.exhibit)
    (law_meaning kernel) (law_meaning kernel)
    ((rejuvenate_facts kernel).elim fun _ facts =>
      stageLane_law (rejuvenate_refines kernel.exhibit) facts)

/-! ### Observation -/

/-- `observeMove`: map every lane's value by a pure value and keep its weight. -/
@[macro_inline, trust_claim] def observeMove {target : context ⊢ Measure current}
    (targetMeaning : Nonempty (Interpretation environment currentType target))
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType) :
    Encoded.MoveAnswer source environment currentType nextType count target
      (.bind target (.ret map.value)) encoding :=
  moveOf (lanewiseProgram count map.value)
    (targetMeaning.elim HigherOrder.FirstOrderInterpretation.ofInterpretation)
    (targetMeaning.elim fun meaning => HigherOrder.FirstOrderInterpretation.ofInterpretation
      (meaning.bind (Interpretation.ret _ map.evidence.measurable)))
    (targetMeaning.elim fun meaning =>
      ⟨lanewiseInterpretation environment currentType nextType count map, fun parameter => by
        show StepInvariant _ _
          ((HigherOrder.FirstOrderInterpretation.ofInterpretation meaning).kernel _)
          ((HigherOrder.FirstOrderInterpretation.ofInterpretation
            (meaning.bind (Interpretation.ret _ map.evidence.measurable))).kernel _) _
        rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation meaning,
          HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation
            (meaning.bind (Interpretation.ret _ map.evidence.measurable)),
          lanewise_apply, Interpretation.bind_ret_apply]
        exact step_invariant_lanewise
          (mapAt_measurable environment currentType nextType map (encoding.encode parameter))⟩)

/-! ### Extension by a step program -/

section Extend

variable (source environment) (currentType nextType) (encode) (measurable)

/-- A properly weighted sampler for a step program under the current value:
at every parameter and value, its weighted draws are properly weighted for the
step's unnormalized law there. -/
abbrev ChurchWeightedStepAnswer (step : (context, current) ⊢ Measure next) :=
  Answer (churchLawSubject (current :: context) .sfin next)
    ((Weighted.weightedSamplerRequest (churchFamily (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) (.product nextType .nnreal) .prob
      (extendEncode encode) (extendEncode_measurable currentType measurable))).pullback
      (familyView (Space.product source currentType.space)
        (FirstOrderContext.cons currentType environment) nextType (extendEncode encode)
        (extendEncode_measurable currentType measurable)))
    step

/-- The class form of `ChurchWeightedStepAnswer`: a properly weighted answer for
the step at the encoding one value deeper, so a properly weighted template's
conclusion meets it at `Encoding.extend`. -/
abbrev Encoded.ChurchWeightedStepAnswer (step : (context, current) ⊢ Measure next)
    (encoding : Encoding source environment := by infer_encoding) :=
  Encoded.ChurchWeightedSamplerAnswer (Space.product source currentType.space)
    (FirstOrderContext.cons currentType environment) nextType step
    (Encoding.extend currentType (inner := encoding))

end Extend

/-- `propagate`: continue every lane by a weighted sampler at its value and
multiply its weight by the returned weight. The obligation is Problib's
sequential equation in bind form (`seq_rn_iff_bind`): the first target, bound
through the sampler's barycenters, is the second. Its lane is the stage at
numerator one (`propagate_lane_refines`), so `stageLane_law` is the contract. -/
@[macro_inline] def propagate {first : context ⊢ Measure current}
    {second : context ⊢ Measure next}
    (sampler : (context, current) ⊢ Prob (next × ℝ≥0))
    (firstMeaning : HigherOrder.FirstOrderInterpretation environment currentType first)
    (secondMeaning : HigherOrder.FirstOrderInterpretation environment nextType second)
    (law : ∃ samplerMeaning : Interpretation (FirstOrderContext.cons currentType environment)
        (.product nextType .nnreal) sampler,
      ∀ parameter, (firstMeaning.kernel (encoding.encode parameter)).bind
          (barycenterKernel (sectionAt ⟦samplerMeaning⟧ (encoding.encode parameter))) =
        secondMeaning.kernel (encoding.encode parameter))
    (ledger : Ledger := .nil) :
    Encoded.MoveAnswer source environment currentType nextType count first second encoding :=
  moveOf (ledger := ledger) (laneProgram count (Weighted.reweightCode sampler)) firstMeaning
    secondMeaning
    (stageLane_law (environment := environment) (propagate_lane_refines sampler)
      (propagate_facts (environment := environment)
        (first := fun parameter => firstMeaning.kernel (encoding.encode parameter))
        (second := fun parameter => secondMeaning.kernel (encoding.encode parameter)) law))

/-- `extend`: propagate by the step's properly weighted sampler. The population
moves from `π` to `bind π step`, and the weight is the premise's exhibit. -/
@[macro_inline] def extend {target : context ⊢ Measure current}
    {step : (context, current) ⊢ Measure next}
    (targetMeaning : HigherOrder.FirstOrderInterpretation environment currentType target)
    (sampler : Encoded.ChurchWeightedStepAnswer source environment currentType nextType
      step encoding) :
    Encoded.MoveAnswer source environment currentType nextType count target
      (.bind target step) encoding :=
  propagate (ledger := sampler.ledger) sampler.exhibit targetMeaning
    (targetMeaning.bind (law_meaning sampler)) (by
    obtain ⟨stepMeaning, weighted, properlyWeighted, ⟨samplerMeaning, samplerLaw⟩⟩ :=
      law_view sampler
    subst samplerLaw
    refine ⟨samplerMeaning, fun parameter => ?_⟩
    have barycenters :
        barycenterKernel (sectionAt ⟦samplerMeaning⟧ (encoding.encode parameter)) =
        sectionAt stepMeaning.kernel (encoding.encode parameter) := by
      apply Kernel.ext
      intro value
      have law := (properlyWeighted (parameter, value)).change
      rw [← sectionAt_extend currentType encoding.measurable,
        ← sectionAt_extend currentType encoding.measurable] at law
      exact law
    rw [barycenters]
    exact (HigherOrder.FirstOrderInterpretation.kernel_bind targetMeaning stepMeaning
      (encoding.encode parameter)).symm)

/-! ### Importance for a step -/

section Importance

variable {β : Type} {parameters : Space β} {ty : Ty} {result : FirstOrder ty}
  {encoding : Encoding parameters environment}

/-- `importanceStep`: a properly weighted sampler for a scored program, from
a proposal and the program's density against it. It is `importance` with the
proposal as its own sampler and the density's value returned as code. -/
@[macro_inline] def importanceStep {program : context ⊢ Measure ty}
    {proposal : context ⊢ Prob ty}
    (proposalMeaning : Nonempty (Interpretation environment result proposal))
    (programMeaning : Nonempty (Interpretation environment result program))
    (density : Encoded.ChurchDensityAnswer parameters environment result .sfin program
      (⟦chosen proposalMeaning⟧.precomp encoding.encode encoding.measurable) encoding) :
    Encoded.ChurchWeightedSamplerAnswer parameters environment result program encoding :=
  importance proposal programMeaning proposalMeaning (selfSampler proposalMeaning)
    (estimateOfDensity (densityCodeOfValue density))

end Importance

/-- `importanceStep` at a step program: the proposal and the density live under
the current value, read through the extended encoding. -/
@[macro_inline] def importanceStepAt {step : (context, current) ⊢ Measure next}
    {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : Nonempty (Interpretation (FirstOrderContext.cons currentType environment)
      nextType proposal))
    (stepMeaning : Nonempty (Interpretation (FirstOrderContext.cons currentType environment)
      nextType step))
    (density : Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) nextType .sfin step
      (⟦chosen proposalMeaning⟧.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable)
          (Encoding.extend currentType (inner := encoding))) :
    Encoded.ChurchWeightedStepAnswer source environment currentType nextType step encoding :=
  importanceStep proposalMeaning stepMeaning density

/-! ### SMC -/

section Population

variable {ty : Ty}

/-- A population whose expected empirical measure is the unnormalized target
at every parameter. This is Inv_N with the target's scale kept, so the mean
lane weight estimates the target's mass. -/
@[implicit_reducible] def weightedPopulationRequest (source : Space α) (result : FirstOrder ty) (count : Nat)
    [NeZero count] (delivery : Interface (Kernel source (populationType count result).space)) :
    Request (Kernel source result.space) :=
  request delivery (PopulationLaw (churchLanes count))

/-- A population properly weighted for a target program, delivered as Church
code. -/
abbrev ChurchWeightedPopulationAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (count : Nat) [NeZero count] (target : context ⊢ Measure ty) :=
  Answer (churchLawSubject context .sfin ty)
    ((weightedPopulationRequest source result count
      (churchFamily source environment (populationType count result) .prob encode
        measurable)).pullback (familyView source environment result encode measurable))
    target

/-- The class form of `ChurchWeightedPopulationAnswer`. -/
abbrev Encoded.ChurchWeightedPopulationAnswer (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty) (count : Nat)
    [NeZero count] (target : context ⊢ Measure ty)
    (encoding : Encoding source environment := by infer_encoding) :=
  Templates.ChurchWeightedPopulationAnswer source environment result encoding.encode
    encoding.measurable
    count target

end Population

/-- `smc`: one properly weighted draw per lane for the first target, then the
composed move to the model. The model is the last target, so the population is
properly weighted for it. -/
@[macro_inline] def smc {ty : Ty} {result : FirstOrder ty}
    {first : context ⊢ Measure current} {model : context ⊢ Measure ty}
    (initial : Encoded.ChurchWeightedSamplerAnswer source environment currentType first encoding)
    (moves : Encoded.MoveAnswer source environment currentType result count first
      model encoding) :
    Encoded.ChurchWeightedPopulationAnswer source environment result count model encoding where
  exhibit := .bind (replicateProgram count initial.exhibit) moves.exhibit
  ledger := initial.ledger.append moves.ledger
  holds := by
    obtain ⟨firstLaw, weighted, firstDenotes, properlyWeighted, ⟨samplerMeaning, samplerLaw⟩⟩ :=
      initial.holds
    obtain ⟨⟨firstLaw', modelLaw⟩, step, ⟨firstDenotes', modelDenotes⟩, invariant,
      ⟨stepMeaning, stepLaw⟩⟩ := moves.holds
    have same : firstLaw = firstLaw' :=
      (churchLawSubject context .sfin current).functional firstDenotes firstDenotes'
    subst same
    subst samplerLaw
    refine ⟨modelLaw,
      ⟦(drawsInterpretation count samplerMeaning).bind stepMeaning⟧.precomp encoding.encode
        encoding.measurable,
      modelDenotes, fun parameter => ?_,
      ⟨(drawsInterpretation count samplerMeaning).bind stepMeaning, rfl⟩⟩
    have initialLaw := properlyWeighted parameter
    rw [Kernel.precomp_apply] at initialLaw
    have moved := invariant parameter _ (replicate_invariant count samplerMeaning initialLaw)
    rw [← stepLaw parameter] at moved
    rw [Kernel.precomp_apply]
    refine (congrArg (EmpiricalInvariant (churchLanes count)
        (familyView source environment result encoding.encode encoding.measurable modelLaw
          parameter))
      (Meaning.bind_apply _ _ _)).mpr ?_
    exact moved

/-- `observed`: a population for `π` with every lane's value mapped by a pure value is
properly weighted for `π` followed by the value, at the same count, weights and ledger. -/
@[macro_inline, trust_claim] def observed {target : context ⊢ Measure current}
    (map : ChurchValue (FirstOrderContext.cons currentType environment) nextType)
    (population : Encoded.ChurchWeightedPopulationAnswer source environment currentType count
      target encoding) :
    Encoded.ChurchWeightedPopulationAnswer source environment nextType count
      (.bind target (.ret map.value)) encoding where
  exhibit := .bind population.exhibit (lanewiseProgram count map.value)
  ledger := population.ledger
  holds := by
    obtain ⟨meaning, delivered, invariant, ⟨populationMeaning, populationLaw⟩⟩ :=
      law_view population
    subst populationLaw
    let mapped := populationMeaning.bind
      (lanewiseInterpretation environment currentType nextType count map)
    have read : HigherOrder.FirstOrderInterpretation environment nextType
        (.bind target (.ret map.value)) :=
      meaning.bind ⟨show HigherOrder.Interpretable map.value from
        HigherOrder.Interpretable.of_pure map.evidence.pure⟩
    refine law_view_of read
      ⟨⟦mapped⟧.precomp encoding.encode encoding.measurable, fun parameter => ?_, ⟨mapped, rfl⟩⟩
    have lane : MeasurableMap _ _ _ :=
      mapAt_measurable environment currentType nextType map (encoding.encode parameter)
    have image := empirical_map lane (invariant parameter)
    have delivered : ⟦mapped⟧ (encoding.encode parameter) = (⟦populationMeaning⟧
        (encoding.encode parameter)).map _ (Problib.Inference.lanewise_measurable lane) := by
      refine (Meaning.bind_apply _ _ _).trans ?_
      change Measure.bind _ (sectionAt ⟦lanewiseInterpretation environment currentType nextType
        count map⟧ (encoding.encode parameter)) = _
      rw [lanewise_apply]; exact Measure.bind_deterministic _ _ _
    simp only [Kernel.precomp_apply] at image
    rw [Kernel.precomp_apply, Kernel.precomp_apply,
      HigherOrder.FirstOrderInterpretation.kernel_bind_ret currentType map.evidence.pure read
        (encoding.encode parameter) lane, delivered]
    exact image

/-- A properly weighted population for a scored model is a weighted population
for its normalization, at the certified mass. -/
@[macro_inline] def smcNormalized {ty : Ty} {result : FirstOrder ty}
    {model : context ⊢ Measure ty}
    (normalized : Nonempty (Interpretation environment result (.normalize model)))
    (scored : Nonempty (Interpretation environment result model))
    (mass : MassEvidence (⟦chosen scored⟧.precomp encoding.encode encoding.measurable))
    (population : Encoded.ChurchWeightedPopulationAnswer source environment result
      count model encoding) :
    Encoded.ChurchPopulationUpToConstantAnswer source environment result count model encoding where
  exhibit := population.exhibit
  ledger := population.ledger
  holds := by
    obtain ⟨delivered, invariant, ⟨populationMeaning, populationLaw⟩⟩ :=
      law_holds population (chosen scored)
    subst populationLaw
    refine law_holds_of (chosen normalized)
      ⟨⟦populationMeaning⟧.precomp encoding.encode encoding.measurable,
        ⟨⟦chosen normalized⟧.precomp encoding.encode encoding.measurable,
          ⟨rfl, fun parameter => (chosen normalized).probability (encoding.encode parameter)⟩,
          ?_⟩,
        ⟨populationMeaning, rfl⟩⟩
    exact populationWeightedUpToConstant_of_invariant invariant mass
      (normalized_precomp encoding.encode encoding.measurable (chosen normalized) (chosen scored)
        mass)

end RePPL.Ag.Templates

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
