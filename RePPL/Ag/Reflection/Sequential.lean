import RePPL.Ag.Continuous.SMC
import RePPL.Refinement
import Problib.Measure.Kernel.Presentation
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # Supplied target sequences

A caller supplies a sequence of targets and Church realizers of the stages
between them. `sequentialTargetsPlan` turns them into a weighted population
for a normalized scored model. Each stage's premise is its own equation, never a
`StepInvariant`:

| constructor  | premise slot at every encoded parameter              | closed by                  |
|--------------|------------------------------------------------------|----------------------------|
| `propagate`  | `SeqRN source target proposal increment`             | `step_invariant_of_seq_rn` |
| `smcp3`      | `μ' ⊗ L = ρ · F∗(μ ⊗ Q)`, with `L` Markov            | `step_invariant_of_smcp3`  |
| `resample`   | none                                                 | `resample_law`             |
| `rejuvenate` | `KernelInvariant target move`                        | `empirical_rejuvenate`     |
| `final`      | `Kernel.Presents ⟦scored⟧ finalTarget ret`           | `sequential_targets_sound` |

The targets are kernels on the Church environment and need no Church code.
The plan reads them only at encoded parameters. The terminal target is not a
normalized law: proper weighting carries scale, so `final` presents the scored,
unnormalized kernel, and `MassEvidence` normalizes only at the answer.

D1's cut producer builds a sequence of `propagate` stages, fills each
`propagate` slot with `cut_stage_seq_rn`, and composes through
`Refinement.andThen` and a final `map`.
-/

set_option autoImplicit false

namespace RePPL.Ag.Reflection

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open RePPL.Ag.Continuous
open Ch Ch.Semantics

variable {α : Type} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty}

/-- Church realizers for the stages of a supplied target sequence, from a
population of the first type to the final return value. Each target-changing
stage names the target after it. -/
@[trust_claim] inductive ChurchTargetSequence (environment : FirstOrderContext context)
    (result : FirstOrder ty) (count : Nat) :
    {first last : Ty} → FirstOrder first → FirstOrder last → Type
  /-- Draw from a proposal at each lane's value and multiply its weight by an
  increment read at the proposed value and the value it continues. -/
  | propagate {current next last : Ty} {currentType : FirstOrder current}
      {nextType : FirstOrder next} {lastType : FirstOrder last}
      (target : Kernel environment.space nextType.space)
      (proposal : (context, current) ⊢ Prob next)
      (increment : ChurchValue
        (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)) .nnreal)
      (rest : ChurchTargetSequence environment result count nextType lastType) :
      ChurchTargetSequence environment result count currentType lastType
  /-- Draw a forward auxiliary, transform, weigh by the extended density, and
  forget the reverse auxiliary. The reverse kernel is mathematical and never
  runs. -/
  | smcp3 {current auxiliary next reverse last : Ty} {currentType : FirstOrder current}
      {auxiliaryType : FirstOrder auxiliary} {nextType : FirstOrder next}
      {reverseType : FirstOrder reverse} {lastType : FirstOrder last}
      (target : Kernel environment.space nextType.space)
      (backward : Kernel (FirstOrderContext.cons nextType environment).space reverseType.space)
      (backwardFinite : Kernel.IsSFinite backward)
      (forward : (context, current) ⊢ Prob auxiliary)
      (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
        (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
      (density : ChurchValue (FirstOrderContext.cons (.product nextType reverseType) environment)
        .nnreal)
      (rest : ChurchTargetSequence environment result count nextType lastType) :
      ChurchTargetSequence environment result count currentType lastType
  /-- Resample. The target is unchanged. -/
  | resample {current last : Ty} {currentType : FirstOrder current} {lastType : FirstOrder last}
      (rest : ChurchTargetSequence environment result count currentType lastType) :
      ChurchTargetSequence environment result count currentType lastType
  /-- Move every lane by a kernel that leaves the target invariant. -/
  | rejuvenate {current last : Ty} {currentType : FirstOrder current} {lastType : FirstOrder last}
      (move : (context, current) ⊢ Prob current)
      (rest : ChurchTargetSequence environment result count currentType lastType) :
      ChurchTargetSequence environment result count currentType lastType
  /-- Return every lane's value through a pure return value. -/
  | final {last : Ty} (lastType : FirstOrder last)
      (ret : ChurchValue (FirstOrderContext.cons lastType environment) result) :
      ChurchTargetSequence environment result count lastType lastType

namespace ChurchTargetSequence

variable {count : Nat}

/-- The population program the realizers run, from a population of the first
type to one of the result type. Resampling draws with the `categorical`
primitive, which needs a lane. -/
@[trust_claim] def program [NeZero count] : {first last : Ty} → {firstType : FirstOrder first} → {lastType : FirstOrder last} →
    ChurchTargetSequence environment result count firstType lastType →
      ((context, populationTy count first) ⊢ Prob (populationTy count ty))
  | _, _, _, _, .propagate _ proposal increment rest =>
      thenProgram (propagateProgram count proposal increment.value) rest.program
  | _, _, _, _, .smcp3 _ _ _ forward transform density rest =>
      thenProgram (smcp3Program count forward transform.value density.value) rest.program
  | _, _, _, _, .resample rest => thenProgram (resampleProgram count) rest.program
  | _, _, _, _, .rejuvenate move rest => thenProgram (rejuvenateProgram count move) rest.program
  | _, _, _, _, .final _ ret => lanewiseProgram count ret.value

/-- The last target, from the target in force at the first stage. -/
@[trust_claim] def terminal : {first last : Ty} → {firstType : FirstOrder first} → {lastType : FirstOrder last} →
    ChurchTargetSequence environment result count firstType lastType →
      Kernel environment.space firstType.space → Kernel environment.space lastType.space
  | _, _, _, _, .propagate target _ _ rest, _ => rest.terminal target
  | _, _, _, _, .smcp3 target _ _ _ _ _ rest, _ => rest.terminal target
  | _, _, _, _, .resample rest, current => rest.terminal current
  | _, _, _, _, .rejuvenate _ rest, current => rest.terminal current
  | _, _, _, _, .final _ _, current => current

/-- The final return value's map at one environment. -/
@[trust_claim] noncomputable def retAt {last : Ty} {lastType : FirstOrder last}
    (ret : ChurchValue (FirstOrderContext.cons lastType environment) result)
    (input : Env base context) : last.denote base → ty.denote base :=
  fun value => ret.eval (value, input)

/-- The final return, jointly in the parameter and the value. -/
@[trust_claim] theorem ret_measurable {source : Space α} {encode : α → Env base context}
    (measurable : MeasurableMap source environment.space encode) {last : Ty}
    {lastType : FirstOrder last}
    (ret : ChurchValue (FirstOrderContext.cons lastType environment) result) :
    MeasurableMap (Space.product source lastType.space) result.space
      (fun pair => ret.eval (pair.2, encode pair.1)) :=
  MeasurableMap.comp ret.evidence.measurable
    (Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp measurable (Space.first_measurable _ _)))

/-- Each stage's own equation at every encoded parameter, from the target in
force at the first stage. The `final` slot presents the scored kernel. These
are the slots a producer fills: D1's cut producer fills every `propagate` slot
with `cut_stage_seq_rn` and the `final` slot with `cut_sequence_final`. -/
@[trust_claim] def Obligations {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (scored : Kernel source result.space) :
    {first last : Ty} → {firstType : FirstOrder first} → {lastType : FirstOrder last} →
    ChurchTargetSequence environment result count firstType lastType →
      Kernel environment.space firstType.space → Prop
  | _, _, currentType, _, .propagate (nextType := nextType) target proposal increment rest,
      current =>
      (∃ proposalMeaning :
          Interpretation (FirstOrderContext.cons currentType environment) nextType proposal,
        ∀ parameter, SeqRN (current (encode parameter)) (target (encode parameter))
          (sectionAt ⟦proposalMeaning⟧ (encode parameter))
          (incrementAt environment currentType nextType increment (encode parameter))) ∧
      rest.Obligations encode measurable scored target
  | _, _, currentType, _,
      .smcp3 (auxiliaryType := auxiliaryType) (nextType := nextType) (reverseType := reverseType)
        target backward backwardFinite forward transform density rest, current =>
      (∃ forwardMeaning :
          Interpretation (FirstOrderContext.cons currentType environment) auxiliaryType forward,
        (∀ parameter value, Measure.IsProbability (backward (value, encode parameter))) ∧
        ∀ parameter,
          (target (encode parameter)).semiproduct (sectionAt backward (encode parameter))
              (sectionAtFinite backwardFinite (encode parameter)) =
            (((current (encode parameter)).semiproduct
                  (sectionAt ⟦forwardMeaning⟧ (encode parameter))
                  (sectionAtFinite forwardMeaning.meaning.sfinite (encode parameter))).map
                (transformAt environment currentType nextType auxiliaryType reverseType transform
                  (encode parameter))
                (transformAt_measurable environment currentType nextType auxiliaryType reverseType
                  transform (encode parameter))).withDensity
              (fun pair => ENNReal.finite
                (densityAt environment nextType reverseType density (encode parameter) pair))) ∧
      rest.Obligations encode measurable scored target
  | _, _, _, _, .resample rest, current => rest.Obligations encode measurable scored current
  | _, _, currentType, _, .rejuvenate move rest, current =>
      (∃ moveMeaning :
          Interpretation (FirstOrderContext.cons currentType environment) currentType move,
        ∀ parameter, KernelInvariant (current (encode parameter))
          (sectionAt ⟦moveMeaning⟧ (encode parameter))) ∧
      rest.Obligations encode measurable scored current
  | _, _, _, _, .final _ ret, current =>
      Kernel.Presents scored (current.precomp encode measurable)
        (fun pair => ret.eval (pair.2, encode pair.1)) (ret_measurable measurable ret)

/-- The same realizers at another population size. No stage reads the count,
so one sequence serves every size. -/
@[trust_claim] def relabel (other : Nat) :
    {first last : Ty} → {firstType : FirstOrder first} → {lastType : FirstOrder last} →
    ChurchTargetSequence environment result count firstType lastType →
      ChurchTargetSequence environment result other firstType lastType
  | _, _, _, _, .propagate target proposal increment rest =>
      .propagate target proposal increment (rest.relabel other)
  | _, _, _, _, .smcp3 (auxiliaryType := auxiliaryType) target backward backwardFinite forward
      transform density rest =>
      .smcp3 (auxiliaryType := auxiliaryType) target backward backwardFinite forward transform
        density (rest.relabel other)
  | _, _, _, _, .resample rest => .resample (rest.relabel other)
  | _, _, _, _, .rejuvenate move rest => .rejuvenate move (rest.relabel other)
  | _, _, _, _, .final lastType ret => .final lastType ret

/-- A relabeled sequence has the obligations of the sequence: no slot reads
the count. -/
@[trust_claim] theorem obligations_relabel {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (scored : Kernel source result.space) (other : Nat) {first last : Ty}
    {firstType : FirstOrder first} {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result count firstType lastType)
    (current : Kernel environment.space firstType.space) :
    (sequence.relabel other).Obligations encode measurable scored current ↔
      sequence.Obligations encode measurable scored current := by
  induction sequence with
  | propagate _ _ _ _ restRelabel => exact and_congr Iff.rfl (restRelabel _)
  | smcp3 _ _ _ _ _ _ _ restRelabel => exact and_congr Iff.rfl (restRelabel _)
  | resample _ restRelabel => exact restRelabel _
  | rejuvenate _ _ restRelabel => exact and_congr Iff.rfl (restRelabel _)
  | final => exact Iff.rfl

variable [NeZero count] {source : Space α} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode} {scored : Kernel source result.space}

/-- The program's interpretation, from the interpretations the obligations
name. The choices only prove the answer, so they never reach compiled code. -/
@[trust_claim] noncomputable def interpretation :
    {first last : Ty} → {firstType : FirstOrder first} → {lastType : FirstOrder last} →
    (sequence : ChurchTargetSequence environment result count firstType lastType) →
    {current : Kernel environment.space firstType.space} →
    sequence.Obligations encode measurable scored current →
      Interpretation (FirstOrderContext.cons (populationType count firstType) environment)
        (populationType count result) sequence.program
  | _, _, currentType, _, .propagate (nextType := nextType) _ _ increment rest, _, obligations =>
      thenInterpretation environment (populationType count currentType)
        (middleType := populationType count nextType) (finalType := populationType count result)
        (laneInterpretation environment currentType nextType count
          (propagateLaneInterpretation environment currentType nextType
            (Classical.choose obligations.1) increment))
        (rest.interpretation obligations.2)
  | _, _, currentType, _,
      .smcp3 (auxiliaryType := auxiliaryType) (nextType := nextType) (reverseType := reverseType)
        _ _ _ _ transform density rest, _, obligations =>
      thenInterpretation environment (populationType count currentType)
        (middleType := populationType count nextType) (finalType := populationType count result)
        (smcp3Interpretation environment currentType nextType auxiliaryType reverseType count
          (Classical.choose obligations.1) transform density)
        (rest.interpretation obligations.2)
  | _, _, currentType, _, .resample rest, _, obligations =>
      thenInterpretation environment (populationType count currentType)
        (middleType := populationType count currentType)
        (finalType := populationType count result)
        (resampleInterpretation count environment currentType)
        (rest.interpretation obligations)
  | _, _, currentType, _, .rejuvenate _ rest, _, obligations =>
      thenInterpretation environment (populationType count currentType)
        (middleType := populationType count currentType)
        (finalType := populationType count result)
        (laneInterpretation environment currentType currentType count
          (rejuvenateLaneInterpretation environment currentType (Classical.choose obligations.1)))
        (rest.interpretation obligations.2)
  | _, _, _, _, .final lastType ret, _, _ =>
      lanewiseInterpretation environment lastType result count ret

/-- The problib target sequence at one parameter: every stage's step is the
section of its program, and every stage's invariance is closed by its
constructor theorem from its own slot. The `final` stage contributes no step:
its return map is applied by `sequential_targets_sound`. -/
@[trust_claim] noncomputable def targets :
    {first last : Ty} → {firstType : FirstOrder first} → {lastType : FirstOrder last} →
    (sequence : ChurchTargetSequence environment result count firstType lastType) →
    {current : Kernel environment.space firstType.space} →
    sequence.Obligations encode measurable scored current → (parameter : α) →
      TargetSequence (churchLanes count) (current (encode parameter))
        (sequence.terminal current (encode parameter))
  | _, _, currentType, _, .propagate (nextType := nextType) _ _ increment rest, _, obligations,
      parameter =>
      .stage _
        (propagate_step_invariant environment currentType nextType count
          (Classical.choose obligations.1) increment (encode parameter)
          (Classical.choose_spec obligations.1 parameter))
        (rest.targets obligations.2 parameter)
  | _, _, currentType, _,
      .smcp3 (auxiliaryType := auxiliaryType) (nextType := nextType) (reverseType := reverseType)
        _ _ backwardFinite _ transform density rest, _, obligations, parameter =>
      .stage _
        (smcp3_step_invariant environment currentType nextType auxiliaryType reverseType count
          (Classical.choose obligations.1) transform density
          (encode parameter) ((Classical.choose_spec obligations.1).1 parameter)
          (sectionAtFinite backwardFinite (encode parameter))
          ((Classical.choose_spec obligations.1).2 parameter))
        (rest.targets obligations.2 parameter)
  | _, _, currentType, _, .resample rest, current, obligations, parameter =>
      .stage _
        (resample_step_invariant count environment currentType (encode parameter)
          (current (encode parameter)))
        (rest.targets obligations parameter)
  | _, _, currentType, _, .rejuvenate _ rest, _, obligations, parameter =>
      .stage _
        (rejuvenate_step_invariant environment currentType count (Classical.choose obligations.1)
          (encode parameter) (Classical.choose_spec obligations.1 parameter))
        (rest.targets obligations.2 parameter)
  | _, _, _, _, .final _ _, current, _, parameter => .final (current (encode parameter))

/-- The final return value of a sequence, at the stage that holds it. -/
@[trust_claim] noncomputable def finalMap :
    {first last : Ty} → {firstType : FirstOrder first} → {lastType : FirstOrder last} →
    ChurchTargetSequence environment result count firstType lastType → Env base context →
      last.denote base → ty.denote base
  | _, _, _, _, .propagate _ _ _ rest, input => rest.finalMap input
  | _, _, _, _, .smcp3 _ _ _ _ _ _ rest, input => rest.finalMap input
  | _, _, _, _, .resample rest, input => rest.finalMap input
  | _, _, _, _, .rejuvenate _ rest, input => rest.finalMap input
  | _, _, _, _, .final lastType ret, input =>
      retAt (environment := environment) (lastType := lastType) ret input

omit [NeZero count] in
/-- The final return value's map is measurable. -/
@[trust_claim] theorem finalMap_measurable {first last : Ty} {firstType : FirstOrder first}
    {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result count firstType lastType)
    (input : Env base context) :
    MeasurableMap lastType.space result.space (sequence.finalMap input) := by
  induction sequence with
  | propagate _ _ _ _ restMeasurable => exact restMeasurable
  | smcp3 _ _ _ _ _ _ _ restMeasurable => exact restMeasurable
  | resample _ restMeasurable => exact restMeasurable
  | rejuvenate _ _ restMeasurable => exact restMeasurable
  | final lastType ret => exact mapAt_measurable environment lastType result ret input

/-- At one parameter, the program is the problib run followed by the lanewise
return. -/
@[trust_claim] theorem program_apply {first last : Ty} {firstType : FirstOrder first}
    {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result count firstType lastType)
    {current : Kernel environment.space firstType.space}
    (obligations : sequence.Obligations encode measurable scored current) (parameter : α) :
    sectionAt ⟦sequence.interpretation obligations⟧ (encode parameter) =
      (sequence.targets obligations parameter).run.comp
        (Kernel.deterministic (lanewise (sequence.finalMap (encode parameter)))
          (lanewise_measurable (sequence.finalMap_measurable (encode parameter)))) := by
  induction sequence with
  | @propagate _ _ _ currentType nextType _ _ _ _ _ restApply =>
      exact (then_apply environment (populationType count currentType)
        (middleType := populationType count nextType) (finalType := populationType count result)
        _ _ (encode parameter)).trans
        ((congrArg (Kernel.comp _) (restApply obligations.2)).trans
          (Kernel.comp_assoc _ _ _).symm)
  | @smcp3 _ _ _ _ _ currentType _ nextType _ _ _ _ _ _ _ _ _ restApply =>
      exact (then_apply environment (populationType count currentType)
        (middleType := populationType count nextType) (finalType := populationType count result)
        _ _ (encode parameter)).trans
        ((congrArg (Kernel.comp _) (restApply obligations.2)).trans
          (Kernel.comp_assoc _ _ _).symm)
  | @resample _ _ currentType _ _ restApply =>
      exact (then_apply environment (populationType count currentType)
        (middleType := populationType count currentType)
        (finalType := populationType count result) _ _ (encode parameter)).trans
        ((congrArg (Kernel.comp _) (restApply obligations)).trans
          (Kernel.comp_assoc _ _ _).symm)
  | @rejuvenate _ _ currentType _ _ _ restApply =>
      exact (then_apply environment (populationType count currentType)
        (middleType := populationType count currentType)
        (finalType := populationType count result) _ _ (encode parameter)).trans
        ((congrArg (Kernel.comp _) (restApply obligations.2)).trans
          (Kernel.comp_assoc _ _ _).symm)
  | final lastType ret =>
      refine (lanewise_apply environment lastType result count ret (encode parameter)).trans ?_
      apply Kernel.ext
      intro draws
      exact (Kernel.deterministic_comp_apply (fun population => population)
        (MeasurableMap.identity _) _ draws).symm

omit [NeZero count] in
/-- At every encoded parameter, the final slot presents the scored kernel from
the terminal target. -/
@[trust_claim] theorem terminal_presents {first last : Ty} {firstType : FirstOrder first}
    {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result count firstType lastType)
    {current : Kernel environment.space firstType.space}
    (obligations : sequence.Obligations encode measurable scored current) (parameter : α) :
    (sequence.terminal current (encode parameter)).map (sequence.finalMap (encode parameter))
        (sequence.finalMap_measurable (encode parameter)) =
      scored parameter := by
  induction sequence with
  | propagate _ _ _ _ restPresents => exact restPresents obligations.2
  | smcp3 _ _ _ _ _ _ _ restPresents => exact restPresents obligations.2
  | resample _ restPresents => exact restPresents obligations
  | rejuvenate _ _ restPresents => exact restPresents obligations.2
  | final lastType ret => exact obligations parameter

end ChurchTargetSequence

/-- A population for the first target: a program and its invariance at every
encoded parameter. -/
@[trust_claim] structure InitialPopulation {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (count : Nat) [NeZero count]
    {first : Ty} {firstType : FirstOrder first}
    (target : Kernel environment.space firstType.space) : Type where
  program : context ⊢ Prob (populationTy count first)
  law : ∃ interpretation : Interpretation environment (populationType count firstType) program,
    PopulationLaw (churchLanes count) (target.precomp encode measurable)
      (⟦interpretation⟧.precomp encode measurable)

section Plan

variable (source : Space α) (environment : FirstOrderContext context) (result : FirstOrder ty)
  (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
  (count : Nat) [NeZero count]

/-- The population the realizers deliver: the initial program, then the
stages. -/
@[trust_claim] def sequentialProgram {first last : Ty} {firstType : FirstOrder first}
    {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result count firstType lastType)
    (initial : context ⊢ Prob (populationTy count first)) :
    context ⊢ Prob (populationTy count ty) :=
  .bind initial sequence.program

/-- The delivered population is invariant for the scored law at every encoded
parameter. -/
@[trust_claim] theorem sequential_invariant {first last : Ty} {firstType : FirstOrder first}
    {lastType : FirstOrder last} {scored : Kernel source result.space}
    (sequence : ChurchTargetSequence environment result count firstType lastType)
    {initialTarget : Kernel environment.space firstType.space}
    {initial : context ⊢ Prob (populationTy count first)}
    (initialMeaning : Interpretation environment (populationType count firstType) initial)
    (initialLaw : PopulationLaw (churchLanes count) (initialTarget.precomp encode measurable)
      (⟦initialMeaning⟧.precomp encode measurable))
    (obligations : sequence.Obligations encode measurable scored initialTarget) :
    PopulationLaw (churchLanes count) scored
      (⟦initialMeaning.bind (sequence.interpretation obligations)⟧.precomp encode measurable) := by
  intro parameter
  have sound := sequential_targets_sound (sequence.targets obligations parameter)
    (initialLaw parameter) (sequence.finalMap_measurable (encode parameter))
    (sequence.terminal_presents obligations parameter)
  rw [Kernel.precomp_apply]
  refine (congrArg (EmpiricalInvariant (churchLanes count) (scored parameter)) ?_).mpr sound
  refine (Meaning.bind_apply _ _ _).trans ?_
  refine (congrArg (Measure.bind _) (sequence.program_apply obligations parameter)).trans ?_
  exact (Measure.bind_assoc _ _ _).symm.trans (Measure.bind_deterministic _ _ _)

/-- The answer the obligations give. The exhibit is Church code and
computable; the interpretations and targets only prove it. -/
@[macro_inline, trust_claim] def sequentialTargetsAnswer (scored : context ⊢ Measure ty) {first last : Ty}
    {firstType : FirstOrder first} {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result count firstType lastType)
    (model : Nonempty (Interpretation environment result (.normalize scored)))
    (scoredInterpretation : Nonempty (Interpretation environment result scored))
    (mass : MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
    {initialTarget : Kernel environment.space firstType.space}
    (initial : InitialPopulation encode measurable count initialTarget)
    (obligations : sequence.Obligations encode measurable
      (⟦chosen scoredInterpretation⟧.precomp encode measurable) initialTarget) :
    ChurchPopulationUpToConstantAnswer source environment result encode measurable count scored where
  exhibit := sequentialProgram environment result count sequence initial.program
  ledger := .nil
  holds := by
    obtain ⟨initialMeaning, initialLaw⟩ := initial.law
    refine law_holds_of (chosen model)
      ⟨⟦initialMeaning.bind (sequence.interpretation obligations)⟧.precomp encode measurable,
        ⟨⟦chosen model⟧.precomp encode measurable,
          ⟨rfl, fun parameter => (chosen model).probability (encode parameter)⟩, ?_⟩,
        ⟨initialMeaning.bind (sequence.interpretation obligations), rfl⟩⟩
    exact populationWeightedUpToConstant_of_invariant
      (sequential_invariant source environment result encode measurable count sequence
        initialMeaning initialLaw obligations)
      mass (normalized_precomp encode measurable (chosen model) (chosen scoredInterpretation) mass)

/-- `sequentialTargetsPlan`: a supplied target sequence answers the population
form of the sampling request for the normalized scored model. Its premises, in
order: the interpretations of `.normalize scored` and `scored`; the scored
mass; the first target and a population invariant for it; and every stage's own
equation, ending with the `final` presentation. -/
@[trust_claim] def sequentialTargetsPlan (scored : context ⊢ Measure ty) {first last : Ty}
    {firstType : FirstOrder first} {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result count firstType lastType) :
    Refinement (ChurchPopulationUpToConstantAnswer source environment result encode measurable count scored) :=
  Refinement.dependent (Nonempty (Interpretation environment result (.normalize scored)))
    fun model =>
  Refinement.dependent (Nonempty (Interpretation environment result scored))
    fun scoredInterpretation =>
  Refinement.dependent (MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
    fun mass =>
  Refinement.dependent (Kernel environment.space firstType.space)
    fun initialTarget =>
  Refinement.dependent (InitialPopulation encode measurable count initialTarget)
    fun initial =>
  Refinement.dependent (sequence.Obligations encode measurable
      (⟦chosen scoredInterpretation⟧.precomp encode measurable) initialTarget)
    fun obligations =>
  Refinement.solved (sequentialTargetsAnswer source environment result encode measurable count
    scored sequence model scoredInterpretation mass initial obligations)

/-- The plan's reconstruction is the answer at its premises, definitionally.
A producer that composes through `Refinement.andThen` and `Refinement.map`
reads its own soundness equation off this one by `rfl`. -/
@[trust_claim] theorem sequentialTargetsPlan_reconstruct (scored : context ⊢ Measure ty) {first last : Ty}
    {firstType : FirstOrder first} {lastType : FirstOrder last}
    (sequence : ChurchTargetSequence environment result count firstType lastType)
    (premise : (sequentialTargetsPlan source environment result encode measurable count scored
      sequence).Premise) :
    (sequentialTargetsPlan source environment result encode measurable count scored
        sequence).reconstruct premise =
      sequentialTargetsAnswer source environment result encode measurable count scored sequence
        premise.1 premise.2.1 premise.2.2.1 premise.2.2.2.2.1 premise.2.2.2.2.2.1 :=
  rfl

end Plan

end RePPL.Ag.Reflection
