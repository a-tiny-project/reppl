import RePPL.Ag.Continuous.SMC
import RePPL.Ag.Continuous.Deterministic
import Problib.Inference.Resampling.Priority
import Problib.Analysis.Sqrt
import Trust.Claim

/-! Priority resampling as Church code.

Priority resampling draws every child's parent from priorities `p` rather than
from the weights, and gives the child its parent's weight over its priority,
times the mean priority. A priority is Church code of one lane's value and
weight. It must be deterministic, and it may call the library: a priority of
`√w` is `realFn sqrt` of the weight.

The step is three population steps, each plain Church code
(`priorityResampleProgram`):

- the lift (`priorityLiftLane`) runs the priority at every lane and carries the
  lane `(x, w)` as the value `(x, w/p)` at weight `p`;
- `resampleProgram` resamples the lifted population by its weights, which are
  the priorities;
- the lower (`priorityLowerLane`) returns each child `((x, r), m)` as `x` at
  weight `r · m`.

A lane program whose lane is deterministic is deterministic (`lane_dirac`,
through `vmap_dirac`), so the lift and the lower are Problib's
`populationMap`s, and the step is Problib's `priorityResample` at the Church
ancestor kernel (`priority_resample_apply_church`). Its law is Problib's
`priority_resample_invariant`, whose one premise is that a zero priority
implies a zero weight (`PriorityLaw`). `sqrtWeight_priorityLaw` and
`squareWeight_priorityLaw` discharge it for the priorities `√w` and `w²`.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Inference
open Ch Ch.Semantics

variable {context : Ctx}

/-! ### Deterministic lanes -/

section Lanes

variable (environment : FirstOrderContext context) {current next : Ty}
  (currentType : FirstOrder current) (nextType : FirstOrder next)

/-- A lane program whose lane is a Dirac at every draw runs Problib's
deterministic map of the lanes' points. -/
@[trust_claim] theorem lane_dirac (count : Nat)
    {lane : (context, current × ℝ≥0) ⊢ Prob (next × ℝ≥0)}
    (laneMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment) (.product nextType .nnreal) lane)
    (input : Env base context)
    (map : current.denote base × NNReal → next.denote base × NNReal)
    (points : ∀ draw, ⟦laneMeaning⟧ (draw, input) =
      Measure.dirac (FirstOrder.product nextType .nnreal).space (map draw)) :
    sectionAt ⟦laneInterpretation environment currentType nextType count laneMeaning⟧ input =
      Kernel.deterministic (populationMap (ι := Shape.Index [count]) map)
        (populationMap_measurable (Kernel.measurable_of_dirac
          (kernel := sectionAt ⟦laneMeaning⟧ input)
          fun draw => (sectionAt_apply _ input draw).trans (points draw))) := by
  apply Kernel.ext
  intro draws
  refine (sectionAt_apply _ input draws).trans ?_
  refine Meaning.vmap_dirac (result := .product nextType .nnreal) (.product currentType .nnreal)
    (.var .head)
    (ValueMeasurable.var (FirstOrderContext.cons (populationType count currentType) environment)
      .head) _ (draws, input) (fun index => map (draws index)) fun index => ?_
  refine (Interpretation.rename_apply _ _ _ _).trans ?_
  rw [Renaming.eval_lift, Renaming.eval_weaken]
  exact points (draws index)

end Lanes

/-! ### The priority step -/

section Priority

variable {current : Ty}

/-- The lifted lane beneath its priority `p`: the value `(x, w/p)` at weight
`p`. Church reads `w / 0` as zero. -/
@[trust_claim] def priorityLiftValue :
    (context, current × ℝ≥0, ℝ≥0) ⊢ (current × ℝ≥0) × ℝ≥0 :=
  .pair (.pair (.fst (.var (.tail .head)))
      (.toNNReal (.realDiv (.nnrealToReal (.snd (.var (.tail .head))))
        (.nnrealToReal (.var .head)))))
    (.var .head)

/-- Lift one lane: run the priority, then carry the lane at it. -/
@[trust_claim] def priorityLiftLane (priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0) :
    (context, current × ℝ≥0) ⊢ Prob ((current × ℝ≥0) × ℝ≥0) :=
  .bind priority (.ret priorityLiftValue)

/-- The lowered child: `((x, r), m)` is `x` at weight `r · m`. -/
@[trust_claim] def priorityLowerValue : (context, (current × ℝ≥0) × ℝ≥0) ⊢ current × ℝ≥0 :=
  .pair (.fst (.fst (.var .head))) (.nnrealMul (.snd (.fst (.var .head))) (.snd (.var .head)))

/-- Lower one resampled child. -/
@[trust_claim] def priorityLowerLane : (context, (current × ℝ≥0) × ℝ≥0) ⊢ Prob (current × ℝ≥0) :=
  .ret priorityLowerValue

/-- Priority resampling: lift every lane, resample the lifted population, and
lower every child. -/
@[trust_claim] def priorityResampleProgram (count : Nat) [NeZero count]
    (priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0) :
    (context, populationTy count current) ⊢ Prob (populationTy count current) :=
  thenProgram (laneProgram count (priorityLiftLane priority))
    (thenProgram (resampleProgram count) (laneProgram count priorityLowerLane))

variable (environment : FirstOrderContext context) (currentType : FirstOrder current)

/-- Church's clamped real quotient of two weights is Problib's weight
quotient, zero at a zero divisor included. -/
@[trust_claim] theorem weightQuotient_eval (weight priority : NNReal) :
    base.toNNReal (base.realDiv (base.nnrealToReal weight) (base.nnrealToReal priority)) =
      NNReal.div weight priority := by
  apply NNReal.ext
  change (NNReal.ofReal (div weight.toReal priority.toReal)).toReal =
    (NNReal.div weight priority).toReal
  rw [NNReal.toReal_div]
  exact NNReal.toReal_ofReal (div_nonnegative weight.property priority.property)

@[trust_claim] theorem priorityLiftValue_measurable :
    ValueMeasurable (FirstOrderContext.cons .nnreal
        (FirstOrderContext.cons (.product currentType .nnreal) environment))
      (.product (.product currentType .nnreal) .nnreal) (priorityLiftValue (context := context))
      (by
        change Phrase.admitted _ = true
        simp [priorityLiftValue, Phrase.admitted, Ty.total, currentType.total]) := by
  intro set
  let inner := FirstOrderContext.cons .nnreal
    (FirstOrderContext.cons (.product currentType .nnreal) environment)
  exact ValueMeasurable.pair (leftType := .product currentType .nnreal) (rightType := .nnreal)
    (ValueMeasurable.pair (leftType := currentType) (rightType := .nnreal)
      (ValueMeasurable.fst (leftType := currentType) (rightType := .nnreal)
        (ValueMeasurable.var inner (.tail .head)))
      (ValueMeasurable.toNNReal (ValueMeasurable.realDiv
        (ValueMeasurable.nnrealToReal (ValueMeasurable.snd (leftType := currentType)
          (rightType := .nnreal) (ValueMeasurable.var inner (.tail .head))))
        (ValueMeasurable.nnrealToReal (ValueMeasurable.var inner .head)))))
    (ValueMeasurable.var inner .head)

@[trust_claim] theorem priorityLowerValue_measurable :
    ValueMeasurable (FirstOrderContext.cons (.product (.product currentType .nnreal) .nnreal)
        environment)
      (.product currentType .nnreal) (priorityLowerValue (context := context))
      (by
        change Phrase.admitted _ = true
        simp [priorityLowerValue, Phrase.admitted, Ty.total, currentType.total]) := by
  intro set
  let inner := FirstOrderContext.cons (.product (.product currentType .nnreal) .nnreal)
    environment
  exact ValueMeasurable.pair (leftType := currentType) (rightType := .nnreal)
    (ValueMeasurable.fst (leftType := currentType) (rightType := .nnreal)
      (ValueMeasurable.fst (leftType := .product currentType .nnreal) (rightType := .nnreal)
        (ValueMeasurable.var inner .head)))
    (ValueMeasurable.nnrealMul
      (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal)
        (ValueMeasurable.fst (leftType := .product currentType .nnreal) (rightType := .nnreal)
          (ValueMeasurable.var inner .head)))
      (ValueMeasurable.snd (leftType := .product currentType .nnreal) (rightType := .nnreal)
        (ValueMeasurable.var inner .head)))

@[trust_claim] noncomputable def priorityLiftLaneInterpretation
    {priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0}
    (priorityMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment) .nnreal priority) :
    Interpretation (FirstOrderContext.cons (.product currentType .nnreal) environment)
      (.product (.product currentType .nnreal) .nnreal) (priorityLiftLane priority) :=
  priorityMeaning.bind (Interpretation.ret _ (priorityLiftValue_measurable environment currentType))

@[trust_claim] noncomputable def priorityLowerLaneInterpretation :
    Interpretation (FirstOrderContext.cons (.product (.product currentType .nnreal) .nnreal)
      environment) (.product currentType .nnreal) (priorityLowerLane (context := context)) :=
  Interpretation.ret _ (priorityLowerValue_measurable environment currentType)

variable (count : Nat) [NeZero count]

@[trust_claim] noncomputable def priorityResampleInterpretation
    {priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0}
    (priorityMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment) .nnreal priority) :
    Interpretation (FirstOrderContext.cons (populationType count currentType) environment)
      (populationType count currentType) (priorityResampleProgram count priority) :=
  thenInterpretation environment (populationType count currentType)
    (laneInterpretation environment currentType (.product currentType .nnreal) count
      (priorityLiftLaneInterpretation environment currentType priorityMeaning))
    (thenInterpretation environment (populationType count (.product currentType .nnreal))
      (resampleInterpretation count environment (.product currentType .nnreal))
      (laneInterpretation environment (.product currentType .nnreal) currentType count
        (priorityLowerLaneInterpretation environment currentType)))

/-- A priority for priority resampling: deterministic code of one lane's value
and weight, whose point is zero only where the lane's weight is zero. The
second clause is the premise of Problib's `priority_resample_invariant`. -/
@[trust_claim] def PriorityLaw (priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0) : Prop :=
  ∃ (priorityMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
      environment) .nnreal priority)
    (point : Env base (Ty.product current .nnreal :: context) → NNReal),
    (∀ lane, ⟦priorityMeaning⟧ lane = Measure.dirac FirstOrder.nnreal.space (point lane)) ∧
      ∀ lane input, point (lane, input) = NNReal.zero → lane.2 = NNReal.zero

section Law

variable {currentType} {priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0}
  (priorityMeaning : Interpretation (FirstOrderContext.cons (.product currentType .nnreal)
    environment) .nnreal priority)
  {point : Env base (Ty.product current .nnreal :: context) → NNReal}
  (points : ∀ lane,
    ⟦priorityMeaning⟧ lane = Measure.dirac FirstOrder.nnreal.space (point lane))

include points in
/-- The priority at one environment, as a measurable map of the lane. -/
@[trust_claim] theorem priorityAt_measurable (input : Env base context) :
    MeasurableMap (Space.product currentType.space weightSpace) weightSpace
      (fun lane => point (lane, input)) :=
  Kernel.measurable_of_dirac (kernel := sectionAt ⟦priorityMeaning⟧ input)
    fun lane => (sectionAt_apply _ input lane).trans (points (lane, input))

include points in
/-- The lift lane at one draw is the Dirac at Problib's lift. -/
@[trust_claim] theorem priorityLiftLane_apply (input : Env base context) (draw : current.denote base × NNReal) :
    ⟦priorityLiftLaneInterpretation environment currentType priorityMeaning⟧ (draw, input) =
      Measure.dirac (FirstOrder.product (.product currentType .nnreal) .nnreal).space
        (priorityLift (fun lane => point (lane, input)) draw) := by
  refine (dirac_bind_apply priorityMeaning _ (points (draw, input))).trans ?_
  refine congrArg (Measure.dirac _) ?_
  change ((draw.1, base.toNNReal (base.realDiv (base.nnrealToReal draw.2)
      (base.nnrealToReal (point (draw, input))))), point (draw, input)) = _
  rw [weightQuotient_eval]
  rfl

include points in
/-- The step at one environment is Problib's priority resampling at the
Church ancestor kernel of the lifted population. -/
@[trust_claim] theorem priority_resample_apply_church (input : Env base context) :
    sectionAt ⟦priorityResampleInterpretation environment currentType count priorityMeaning⟧
        input =
      priorityResample (space := currentType.space) (churchLanes count)
        (priorityAt_measurable environment priorityMeaning points input)
        (ancestorKernel count environment (.product currentType .nnreal) input)
        (sectionAtFinite
          (ancestorsInterpretation count environment (.product currentType .nnreal)).meaning.sfinite
          input) := by
  rw [← priorityResample_eq_comp]
  unfold priorityResampleInterpretation
  rw [then_apply, then_apply, resample_apply_church,
    lane_dirac environment currentType (.product currentType .nnreal) count _ input _
      (priorityLiftLane_apply environment priorityMeaning points input),
    lane_dirac environment (.product currentType .nnreal) currentType count _ input
      priorityLower fun _ => rfl]

include points in
/-- Priority resampling keeps every target invariant when a zero priority
implies a zero weight. -/
@[trust_claim] theorem priority_resample_step_invariant
    (positive : ∀ lane input, point (lane, input) = NNReal.zero → lane.2 = NNReal.zero)
    (input : Env base context) (target : Measure currentType.space) :
    StepInvariant (churchLanes count) (churchLanes count) target target
      (sectionAt ⟦priorityResampleInterpretation environment currentType count priorityMeaning⟧
        input) := by
  obtain ⟨_, unbiased, _⟩ := resample_law count environment (.product currentType .nnreal) input
  have markov : ∀ draws, Measure.IsProbability
      (ancestorKernel count environment (.product currentType .nnreal) input draws) :=
    fun draws => by
      unfold ancestorKernel
      rw [sectionAt_apply]
      exact (ancestorsInterpretation count environment (.product currentType .nnreal)).probability
        (draws, input)
  have step := step_invariant_of_resample (target := target)
    (priority_markov (churchLanes count)
      (priorityAt_measurable environment priorityMeaning points input)
      (ancestorsFinite := sectionAtFinite
        (ancestorsInterpretation count environment (.product currentType .nnreal)).meaning.sfinite
        input)
      markov)
    (priority_resample_invariant (priorityAt_measurable environment priorityMeaning points input)
      (fun lane => positive lane input) (ancestorsFinite := sectionAtFinite
        (ancestorsInterpretation count environment (.product currentType .nnreal)).meaning.sfinite
        input) unbiased)
  exact (priority_resample_apply_church environment count priorityMeaning points input) ▸ step

end Law

/-! ### The priority `√w` -/

/-- The square root of a lane's weight, the priority GenParticleFilters.jl's
defect configuration uses. -/
@[trust_claim] def sqrtWeightPriority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0 :=
  .bind (.realFn .sqrt (.nnrealToReal (.snd (.var .head)))) (.ret (.toNNReal (.var .head)))

/-- `√w` is a priority: it is deterministic, and it vanishes only at a zero
weight. -/
@[trust_claim] theorem sqrtWeight_priorityLaw :
    PriorityLaw environment currentType (sqrtWeightPriority (context := context)) := by
  let inner := FirstOrderContext.cons (.product currentType .nnreal) environment
  refine ⟨(Interpretation.realFn .sqrt _ (ValueMeasurable.nnrealToReal
      (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal)
        (ValueMeasurable.var inner .head)))).bind
      (Interpretation.ret _ (ValueMeasurable.toNNReal
        (ValueMeasurable.var (FirstOrderContext.cons .real inner) .head))),
    fun lane => Problib.Analysis.sqrt lane.1.2, fun lane => ?_, fun lane _ zero => ?_⟩
  · refine (Interpretation.realFn_bind_apply _ _ _ _ lane).trans ?_
    refine congrArg (Measure.dirac _) ?_
    change NNReal.ofReal (Problib.Analysis.sqrt (NNReal.ofReal lane.1.2.toReal)).val =
      Problib.Analysis.sqrt lane.1.2
    rw [NNReal.ofReal_toReal]
    exact NNReal.ofReal_toReal _
  · change Problib.Analysis.sqrt lane.2 = NNReal.zero at zero
    refine (Problib.Analysis.sqrt_square lane.2).symm.trans ?_
    rw [zero]
    exact NNReal.mul_zero _

/-! ### The priority `w²` -/

/-- The square of a lane's weight. Its arithmetic stays rational, so an exact
evaluation can read it. -/
def squareWeightPriority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0 :=
  .ret (.nnrealMul (.snd (.var .head)) (.snd (.var .head)))

/-- `w²` is a priority: it is deterministic, and it vanishes only at a zero
weight. -/
@[trust_claim] theorem squareWeight_priorityLaw :
    PriorityLaw environment currentType (squareWeightPriority (context := context)) := by
  let inner := FirstOrderContext.cons (.product currentType .nnreal) environment
  refine ⟨Interpretation.ret _ (ValueMeasurable.nnrealMul
      (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal)
        (ValueMeasurable.var inner .head))
      (ValueMeasurable.snd (leftType := currentType) (rightType := .nnreal)
        (ValueMeasurable.var inner .head))),
    fun lane => NNReal.mul lane.1.2 lane.1.2, fun _ => rfl, fun lane _ zero => ?_⟩
  rcases NNReal.mul_eq_zero_iff.mp zero with first | second
  · exact first
  · exact second

end Priority

end RePPL.Ag.Continuous
