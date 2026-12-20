module

public import RePPL.Inference.SMC.Population.Resample
public import RePPL.Inference.SMC.Population.Bind
public import RePPL.Inference.MCMC.Invariant.Then
public import Probability.Inference.Resampling.Priority
public import Probability.Analysis.Sqrt
meta import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# Priority resampling at the law

Priority resampling draws every child's parent in proportion to a priority
`p(x, w)` of the parent's lane rather than to its weight, and gives the child
its parent's weight over its priority, times the mean priority
(`priorityResampleProgram`). It is three steps: lift every lane `(x, w)` to the
value `(x, w / p)` at weight `p` (`priorityLiftLane`), resample the lifted
population, and lower every child `((x, r), m)` to `x` at weight `r · m`
(`priorityLowerLane`).

At the law it keeps the lane-empirical measure of every population, at any
value type (`stepAt`), when the priority is a point mass at every lane that
vanishes only where the lane's weight does (`PriorityLawAt`). A lane program
whose lanes are point masses has the empirical measure of the mapped lanes
(`pointLanes_empirical`), and lowering reads the lifted empirical measure by
absorbing each lane's value weight (`absorb_empirical`). So lowering after
resampling keeps what resampling keeps (`Resample.resample_unbiased` at the
lifted type), and lowering undoes lifting wherever the priority vanishes only
with the weight (`priorityLower_priorityLift`).
-/

namespace RePPL.Inference.SMC.Population.Priority

open Probability Probability.QuasiBorel Probability.Real
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Forms.Population (populationTy laneProgram resampleProgram thenProgram)
open MCMC.Invariant.Law (sectionLaw)
open Ch.Meaning.Square

variable {context : Ctx} {current : Ty}

/-- Lift a lane to its value beside its weight over its priority, at the
priority. A zero priority lifts to the zero quotient. -/
@[trust_claim] def priorityLiftValue : (context, current × ℝ≥0, ℝ≥0) ⊢ (current × ℝ≥0) × ℝ≥0 :=
  ch% lane, priority ⊢
    ((lane.1, match toPositive? (toReal priority) with
      | inl absent => 0
      | inr positive => toNNReal (toReal lane.2 / positive)), priority)

/-- Lift a lane at its priority. -/
@[trust_claim] def priorityLiftLane (priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0) :
    (context, current × ℝ≥0) ⊢ Prob ((current × ℝ≥0) × ℝ≥0) :=
  ch% do
    let priorityValue ← priority
    pure priorityLiftValue

/-- Lower a lifted lane `((x, r), m)` to `x` at weight `r · m`. -/
@[trust_claim] def priorityLowerValue : (context, (current × ℝ≥0) × ℝ≥0) ⊢ current × ℝ≥0 :=
  ch% lane ⊢ (lane.1.1, lane.1.2 * lane.2)

/-- Lower a lifted lane. -/
@[trust_claim] def priorityLowerLane : (context, (current × ℝ≥0) × ℝ≥0) ⊢ Prob (current × ℝ≥0) :=
  ch% pure priorityLowerValue

/-- Lift every lane, resample the lifted population, and lower every child. -/
@[trust_claim] def priorityResampleProgram (count : Nat) [NeZero count]
    (priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0) :
    (context, populationTy count current) ⊢ Prob (populationTy count current) :=
  thenProgram (laneProgram count (priorityLiftLane priority))
    (thenProgram (resampleProgram count) (laneProgram count priorityLowerLane))

/-- The square root of a lane's weight, as its priority. -/
@[trust_claim] def sqrtWeightPriority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0 :=
  ch% lane ⊢ pure (sqrt lane.2)

/-- The square of a lane's weight, as its priority. -/
def squareWeightPriority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0 := ch% lane ⊢ pure (lane.2 * lane.2)

/-! ### Lanes that are point masses -/

section Points

variable {source target : Space.{0, 0} SFinite.realSource} {count : Nat}

/-- A lifted lane's weighted law, with each value's weight absorbed, is its
lowered lane's weighted law. -/
theorem weightedLane_lower (lane : (SFinite.Lane (SFinite.Lane source)).Carrier) :
    SFinite.weightedLane source (Inference.priorityLower lane) =
      SFinite.bind (SFinite.weightedLane (SFinite.Lane source) lane)
        (SFinite.weightedLane source) := by
  show SFinite.scale source (ENNReal.finite (NNReal.mul lane.1.2 lane.2),
      SFinite.pure source lane.1.1) =
    SFinite.bind (SFinite.scale (SFinite.Lane source) (ENNReal.finite lane.2,
      SFinite.pure (SFinite.Lane source) lane.1)) (SFinite.weightedLane source)
  rw [← SFinite.scale_bind, SFinite.pure_bind]
  show _ = SFinite.scale source (ENNReal.finite lane.2,
    SFinite.scale source (ENNReal.finite lane.1.2, SFinite.pure source lane.1.1))
  rw [SFinite.scale_scale, ENNReal.finite_mul_finite, NNReal.mul_comm]

/-- Absorbing each lane's value weight into its lane weight reads the
empirical measure of a lifted population as that of its lowered lanes. -/
theorem absorb_empirical (positive : 0 < count)
    (population : (SFinite.Population (SFinite.Lane source) count).Carrier) :
    SFinite.bind (SFinite.empirical (SFinite.Lane source) count positive population)
        (SFinite.weightedLane source) =
      SFinite.empirical source count positive
        (fun index => Inference.priorityLower (population index)) := by
  have barycenter := SFinite.empiricalBarycenter_bind_of_marginals positive population
    (Probability.pure (SFinite.Population source count)
      (fun index => Inference.priorityLower (population index)))
    (SFinite.weightedLane source) fun index => by
      erw [Probability.map_pure, SFinite.ofProbability_pure, SFinite.pure_bind]
      exact weightedLane_lower (population index)
  refine barycenter.symm.trans ?_
  unfold SFinite.empiricalBarycenter
  erw [SFinite.ofProbability_pure, SFinite.pure_bind]

end Points

/-- Lowering a lifted lane returns it wherever the priority vanishes only with
the weight. -/
theorem priorityLower_priorityLift {α : Type} (priority : α × NNReal → NNReal)
    (lane : α × NNReal) (vanishes : priority lane = NNReal.zero → lane.2 = NNReal.zero) :
    Inference.priorityLower (Inference.priorityLift priority lane) = lane := by
  refine Prod.ext rfl ?_
  change NNReal.mul (NNReal.div lane.2 (priority lane)) (priority lane) = lane.2
  by_cases zero : priority lane = NNReal.zero
  · rw [zero, NNReal.mul_zero, vanishes zero]
  · exact NNReal.div_mul_cancel lane.2 zero


/-! ### The quotient a lifted lane carries -/

section Quotient

open Probability.Real.Construction.Dedekind Ch.Carrier.Uniform Ch.Carrier.Base

/-- The lifted weight is the weight over the priority, and zero at a zero
priority. -/
@[trust_claim] theorem weightQuotient_eval (weight priority : NNReal) :
    Sum.elim
        (fun _ => (⟨base.rat 0, Domain.holdsRat_sound (d := .nonneg) rfl⟩ : base.Refined .nonneg))
        (fun divisor : base.Refined .positive =>
          (⟨base.clamp (base.div weight.val ⟨divisor.val, base.mono rfl divisor.property⟩),
            base.clamp_mem _⟩ : base.Refined .nonneg))
        (base.classify .positive priority.val) = NNReal.div weight priority := by
  by_cases positive : lt zero priority.toReal
  · rw [show base.classify .positive priority.val = .inr ⟨priority.toReal, positive⟩
        from toPositive_of_positive positive]
    apply NNReal.ext
    change (NNReal.ofReal (div weight.toReal priority.toReal)).toReal =
      (NNReal.div weight priority).toReal
    rw [NNReal.toReal_div]
    exact NNReal.toReal_ofReal (div_nonnegative weight.property priority.property)
  · rw [show base.classify .positive priority.val = .inl ()
        from toPositive_of_not_positive positive]
    have vanishes : priority = NNReal.zero := by
      rcases NNReal.eq_zero_or_zero_lt priority with zero | above
      · exact zero
      · exact absurd (by rw [← NNReal.toReal_zero]; exact above) positive
    apply NNReal.ext
    change (NNReal.ofRat 0 (by decide)).toReal = (NNReal.div weight priority).toReal
    rw [NNReal.toReal_div, vanishes, NNReal.toReal_zero, div_zero, NNReal.ofRat_zero,
      NNReal.toReal_zero]

end Quotient

/-! ### The lanes at the law -/

/-- A priority that is a point mass at every lane, and vanishes only where the
lane's weight does. -/
@[trust_claim] def PriorityLawAt (priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0) : Prop :=
  ∃ (prioritySafe : Safe priority Measure.Set.univ)
    (point : (environment (.product current (.real .nonneg) :: context)).Carrier → NNReal),
    (∀ lane, meaning priority prioritySafe lane =
      Probability.pure (space (.real .nonneg)) (point lane)) ∧
    ∀ lane, point lane = NNReal.zero → lane.1.2 = NNReal.zero

theorem liftValue_safe :
    Safe (priorityLiftValue (context := context) (current := current)) Measure.Set.univ := by
  unfold priorityLiftValue; safe

theorem lowerValue_safe :
    Safe (priorityLowerValue (context := context) (current := current)) Measure.Set.univ := by
  unfold priorityLowerValue; safe

theorem liftLane_safe {priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0}
    (prioritySafe : Safe priority Measure.Set.univ) :
    Safe (priorityLiftLane priority) Measure.Set.univ :=
  Safe.bind prioritySafe (Safe.ret liftValue_safe)

theorem lowerLane_safe :
    Safe (priorityLowerLane (context := context) (current := current)) Measure.Set.univ :=
  Safe.ret lowerValue_safe

/-- A lowering value reads the lowered lane. -/
theorem lowerValue_apply (input : (environment context).Carrier)
    (lane : (space (.product (.product current (.real .nonneg)) (.real .nonneg))).Carrier) :
    meaning (priorityLowerValue (context := context) (current := current)) lowerValue_safe
        (lane, input) = Inference.priorityLower lane := by
  unfold priorityLowerValue
  erw [Safe.Rules.pair_apply _ _ _ (Safe.projectFirst (Safe.projectFirst (Safe.var _)))
      (Safe.binary _ (Safe.projectSecond (Safe.projectFirst (Safe.var _)))
        (Safe.projectSecond (Safe.var _))),
    Safe.Rules.projectFirst_apply _ _ (Safe.projectFirst (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _),
    Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.projectFirst (Safe.var _)))
      (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectSecond_apply _ _ (Safe.projectFirst (Safe.var _)),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
  rfl

/-- A lowering lane is the point mass at the lowered lane. -/
theorem lower_meaning (input : (environment context).Carrier)
    (lane : (space (.product (.product current (.real .nonneg)) (.real .nonneg))).Carrier) :
    meaning (priorityLowerLane (context := context) (current := current)) lowerLane_safe
        (lane, input) =
      Probability.pure (space (.product current (.real .nonneg))) (Inference.priorityLower lane) := by
  erw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ lowerValue_safe, lowerValue_apply]
  rfl

/-- A lifting value at a priority reads the lane beside its weight over the
priority, at the priority. -/
theorem liftValue_apply (input : (environment context).Carrier)
    (lane : (space (.product current (.real .nonneg))).Carrier) (priority : NNReal) :
    meaning (priorityLiftValue (context := context) (current := current)) liftValue_safe
        (priority, lane, input) =
      ((lane.1, NNReal.div lane.2 priority), priority) := by
  have scrutineeSafe : Safe (Val.classify (context := .real .nonneg :: .product current (.real .nonneg) :: context)
      .positive (Val.widen (by decide) (Val.var .head))) Measure.Set.univ :=
    Safe.unary _ (Safe.unary _ (Safe.var _))
  unfold priorityLiftValue
  erw [Safe.Rules.pair_apply _ _ _
      (Safe.pair (Safe.projectFirst (Safe.var _))
        (Safe.valueSumCases scrutineeSafe (Safe.literal _ _)
          (Safe.unary _ (Safe.binary _ (Safe.unary _ (Safe.projectSecond (Safe.var _)))
            (Safe.var _)))))
      (Safe.var _),
    Safe.Rules.pair_apply _ _ _ (Safe.projectFirst (Safe.var _))
      (Safe.valueSumCases scrutineeSafe (Safe.literal _ _)
        (Safe.unary _ (Safe.binary _ (Safe.unary _ (Safe.projectSecond (Safe.var _)))
          (Safe.var _)))),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply,
    Safe.Values.valueSumCases_apply _ _ _ _ scrutineeSafe (Safe.literal _ _)
      (Safe.unary _ (Safe.binary _ (Safe.unary _ (Safe.projectSecond (Safe.var _))) (Safe.var _))),
    Space.Operations.sumCases_apply]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  rw [← weightQuotient_eval lane.2 priority]
  erw [Safe.Values.unary_apply _ _ _ (Safe.unary _ (Safe.var _)),
    Safe.Values.unary_apply _ _ _ (Safe.var _), Safe.Values.var_apply]
  split
  · rename_i value classified
    rw [show Ch.Carrier.Base.base.classify .positive priority.val = Sum.inl value from classified]
    erw [Safe.Rules.literal_apply]
    rfl
  · rename_i divisor classified
    rw [show Ch.Carrier.Base.base.classify .positive priority.val = Sum.inr divisor from classified]
    erw [Safe.Values.unary_apply _ _ _
        (Safe.binary _ (Safe.unary _ (Safe.projectSecond (Safe.var _))) (Safe.var _)),
      Safe.Values.binary_apply _ _ _ _ (Safe.unary _ (Safe.projectSecond (Safe.var _))) (Safe.var _),
      Safe.Values.unary_apply _ _ _ (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
    rfl

/-- A lifting lane at a point-mass priority is the point mass at the lifted
lane. -/
theorem lift_meaning {priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0}
    (prioritySafe : Safe priority Measure.Set.univ)
    (point : (environment (.product current (.real .nonneg) :: context)).Carrier → NNReal)
    (points : ∀ lane, meaning priority prioritySafe lane =
      Probability.pure (space (.real .nonneg)) (point lane))
    (input : (environment context).Carrier)
    (lane : (space (.product current (.real .nonneg))).Carrier) :
    meaning (priorityLiftLane priority) (liftLane_safe prioritySafe) (lane, input) =
      Probability.pure (space (.product (.product current (.real .nonneg)) (.real .nonneg)))
        (Inference.priorityLift (fun lane => point (lane, input)) lane) := by
  erw [bind_apply_everywhere _ _ _ prioritySafe (Safe.ret liftValue_safe), Laws.sequence_apply]
  change Probability.bind (meaning priority prioritySafe (lane, input)) _ = _
  rw [points, Probability.pure_bind]
  erw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ liftValue_safe]
  exact congrArg (Probability.pure _) (liftValue_apply input lane (point (lane, input)))

/-- A lane program whose lanes are point masses has, at every population, the
empirical measure of the mapped lanes. -/
theorem pointLanes_empirical {next : Ty} (count : Nat) [NeZero count]
    {lane : Code (.product current (.real .nonneg) :: context) .prob (.product next (.real .nonneg))}
    (laneSafe : Safe lane Measure.Set.univ) (input : (environment context).Carrier)
    (map : (space (.product current (.real .nonneg))).Carrier →
      (space (.product next (.real .nonneg))).Carrier)
    (points : ∀ entry, meaning lane laneSafe (entry, input) =
      Probability.pure (space (.product next (.real .nonneg))) (map entry))
    (draws : (space (populationTy count current)).Carrier) :
    SFinite.bind (Laws.embed .prob _ (meaning (laneProgram count lane)
        (Bind.laneProgram_safe count laneSafe) (draws, input))) (Law.laneEmpirical count next) =
      SFinite.empirical (space next) count (Nat.pos_of_neZero count)
        (fun index => map (Law.lanes count current draws index)) := by
  change SFinite.bind (SFinite.ofProbability _)
    (Hom.comp (SFinite.empirical _ count _) (Law.lanes count next)) = _
  rw [← SFinite.bind_map, ← SFinite.ofProbability_map]
  have barycenter := SFinite.empiricalBarycenter_bind_of_marginals (Nat.pos_of_neZero count)
    (fun index => map (Law.lanes count current draws index))
    (Probability.map (Law.lanes count next) (meaning (laneProgram count lane)
      (Bind.laneProgram_safe count laneSafe) (draws, input)))
    (SFinite.unit _) fun index => by
      rw [← Hom.comp_apply, ← Probability.map_comp]
      erw [Bind.laneProgram_marginal count laneSafe, points, SFinite.ofProbability_pure,
        SFinite.pure_bind, SFinite.bind_unit]
      rfl
  exact barycenter.trans (SFinite.bind_unit _)

/-! ### The step -/

section Step

variable (count : Nat) [NeZero count] {priority : (context, current × ℝ≥0) ⊢ Prob ℝ≥0}

theorem priorityResample_safe (prioritySafe : Safe priority Measure.Set.univ) :
    Safe (priorityResampleProgram count priority) Measure.Set.univ :=
  MCMC.Invariant.Then.thenProgram_safe (Bind.laneProgram_safe count (liftLane_safe prioritySafe))
    (MCMC.Invariant.Then.thenProgram_safe (Resample.resample_safe count)
      (Bind.laneProgram_safe count lowerLane_safe))

/-- Priority resampling keeps every population's lane-empirical measure, at a
point-mass priority that vanishes only with the weight. -/
theorem priority_unbiased (prioritySafe : Safe priority Measure.Set.univ)
    (point : (environment (.product current (.real .nonneg) :: context)).Carrier → NNReal)
    (points : ∀ lane, meaning priority prioritySafe lane =
      Probability.pure (space (.real .nonneg)) (point lane))
    (vanishes : ∀ lane, point lane = NNReal.zero → lane.1.2 = NNReal.zero)
    (input : (environment context).Carrier)
    (draws : (space (populationTy count current)).Carrier) :
    SFinite.bind (Laws.embed .prob _ (meaning (priorityResampleProgram count priority)
        (priorityResample_safe count prioritySafe) (draws, input)))
        (Law.laneEmpirical count current) =
      Law.laneEmpirical count current draws := by
  have liftSafe := Bind.laneProgram_safe count (liftLane_safe prioritySafe)
  have sampleSafe :=
    Resample.resample_safe (context := context) (result := .product current (.real .nonneg)) count
  have lowerSafe :=
    Bind.laneProgram_safe count (lowerLane_safe (context := context) (current := current))
  have restSafe := MCMC.Invariant.Then.thenProgram_safe sampleSafe lowerSafe
  let lifted := sectionLaw (Hom.comp (Laws.embed .prob _) (meaning _ liftSafe)) input
  let sampled := sectionLaw (Hom.comp (Laws.embed .prob _) (meaning _ sampleSafe)) input
  let lowered := sectionLaw (Hom.comp (Laws.embed .prob _) (meaning _ lowerSafe)) input
  let pairs := Law.laneEmpirical count (.product current (.real .nonneg))
  let absorb := SFinite.weightedLane (space current)
  have lower : ∀ population, SFinite.bind (lowered population) (Law.laneEmpirical count current) =
      SFinite.bind (pairs population) absorb := fun population =>
    (pointLanes_empirical count lowerLane_safe input Inference.priorityLower
      (lower_meaning input) population).trans
      (absorb_empirical (Nat.pos_of_neZero count) _).symm
  have resampled : ∀ population, SFinite.bind (SFinite.bind (sampled population) lowered)
      (Law.laneEmpirical count current) = SFinite.bind (pairs population) absorb :=
    fun population => by
      rw [SFinite.bind_assoc]
      refine (SFinite.bind_congr (right := Hom.comp (SFinite.extend absorb) pairs) rfl lower).trans ?_
      rw [← SFinite.bind_assoc]
      exact congrArg (fun law => SFinite.bind law absorb)
        (Resample.resample_unbiased count input population)
  have composed := congrArg (fun step => SFinite.bind (step draws) (Law.laneEmpirical count current))
    (MCMC.Invariant.Then.sectionLaw_thenProgram liftSafe restSafe
      (priorityResample_safe count prioritySafe) input)
  have rest := MCMC.Invariant.Then.sectionLaw_thenProgram sampleSafe lowerSafe restSafe input
  refine composed.trans ?_
  change SFinite.bind (SFinite.bind (lifted draws)
    (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning _ restSafe)) input))
      (Law.laneEmpirical count current) = _
  rw [rest, SFinite.bind_assoc]
  refine (SFinite.bind_congr (right := Hom.comp (SFinite.extend absorb) pairs) rfl
    resampled).trans ?_
  rw [← SFinite.bind_assoc]
  have liftedLaw := pointLanes_empirical count (liftLane_safe prioritySafe) input _
    (lift_meaning prioritySafe point points input) draws
  refine (congrArg (fun law => SFinite.bind law absorb) liftedLaw).trans ?_
  refine (absorb_empirical (Nat.pos_of_neZero count) _).trans ?_
  exact congrArg (SFinite.empirical _ count _) (funext fun index =>
    priorityLower_priorityLift _ _ (vanishes _))

/-- Priority resampling is a population step for the kernel that returns its
input, at any value type and encoding, for a priority that is a point mass at
every lane and vanishes only where the lane's weight does. -/
@[macro_inline] def stepAt {X : Core.Law.QSpace} {encode : Hom X (environment context)}
    (priorityLaw : PriorityLawAt priority) :
    Step.StepAnswer encode count count
      (Phrase.ret (.var .head) : Code (current :: context) .prob current) :=
  Step.ofSquare (Safe.ret (Safe.var _)) (priorityResample_safe count priorityLaw.choose)
    fun x draws => by
      obtain ⟨prioritySafe, point, points, vanishes⟩ := priorityLaw
      unfold Ch.Meaning.Square.Commutes
      rw [Step.sectionLaw_stay]
      exact (SFinite.bind_unit _).trans
        (priority_unbiased count prioritySafe point points vanishes (encode x) draws).symm

end Step

/-! ### Library priorities -/

/-- The square root of a lane's weight is a point mass that vanishes only with
the weight. -/
@[trust_claim] theorem sqrtWeight_priorityLawAt :
    PriorityLawAt (sqrtWeightPriority (context := context) (current := current)) := by
  unfold sqrtWeightPriority
  refine ⟨Safe.ret (Safe.unary _ (Safe.projectSecond (Safe.var _))),
    fun lane => Probability.Analysis.sqrt lane.1.2, fun lane => ?_, fun lane zero => ?_⟩
  · erw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _
        (Safe.unary _ (Safe.projectSecond (Safe.var _))),
      Safe.Values.unary_apply _ _ _ (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
    refine congrArg (Probability.pure _) (Subtype.ext ?_)
    change Domain.realSqrt lane.1.2.val = (Probability.Analysis.sqrt lane.1.2).val
    unfold Domain.realSqrt
    exact congrArg NNReal.toReal
      (congrArg Probability.Analysis.sqrt (NNReal.ofReal_toReal lane.1.2))
  · change Probability.Analysis.sqrt lane.1.2 = NNReal.zero at zero
    refine (Probability.Analysis.sqrt_square lane.1.2).symm.trans ?_
    rw [zero]
    exact NNReal.mul_zero _

/-- The square of a lane's weight is a point mass that vanishes only with the
weight. -/
@[trust_claim] theorem squareWeight_priorityLawAt :
    PriorityLawAt (squareWeightPriority (context := context) (current := current)) := by
  unfold squareWeightPriority
  refine ⟨Safe.ret (Safe.binary _ (Safe.projectSecond (Safe.var _))
      (Safe.projectSecond (Safe.var _))),
    fun lane => NNReal.mul lane.1.2 lane.1.2, fun lane => ?_, fun lane zero => ?_⟩
  · erw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _
        (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.projectSecond (Safe.var _))),
      Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.var _))
        (Safe.projectSecond (Safe.var _)),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
    rfl
  · rcases NNReal.mul_eq_zero_iff.mp zero with first | second
    · exact first
    · exact second

end RePPL.Inference.SMC.Population.Priority

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
