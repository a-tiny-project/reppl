module
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Surface.Derived.Complement
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
public import Probability.Measure.Integral.Lebesgue.Algebra
import RePPL.Ch.Meaning.Safe.Tactic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Retry.Threshold

open RePPL.Ch RePPL.Ch.Carrier.Base RePPL.Ch.Syntax Probability.Measure Probability.Real Probability.Discrete
open Probability.Measure.Real (uniform01 uniform01_isProbability unitBorel unitThreshold
  unitThreshold_measurable uniform01_real_initial uniform01_real_initial_of_one_le
  UnitInterval uniform01_threshold_true)
open Probability.Real.Construction.Dedekind (selection lt le sub zero one)
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe.Meaning (meaning)

def trueMass {outer : Core.Ctx} (threshold : outer ⊢ 𝕀) : outer ⊢ ℝ≥0 :=
  ch% toNNReal (toReal threshold)

def falseMass {outer : Core.Ctx} (threshold : outer ⊢ 𝕀) : outer ⊢ ℝ≥0 :=
  ch% (complement threshold : ℝ≥0)

theorem trueMass_eval {outer : Core.Ctx} (threshold : outer ⊢ 𝕀)
    (thresholdPure : Core.Pure threshold) (pure : Core.Pure (trueMass threshold))
    (input : Core.Env base outer) :
    ENNReal.finite ((trueMass threshold).eval base pure input) =
      uniform01.map (unitThreshold (threshold.eval base thresholdPure input))
        (unitThreshold_measurable _) (Set.singleton true) := by
  simp only [trueMass, phrase_eval]
  exact (uniform01_threshold_true _).symm

/-- A weight that reads as one minus a threshold is the mass of the threshold's
false side. -/
theorem complement_mass (point : UnitInterval) (mass : NNReal)
    (reading : mass.val = sub one point.val) :
    ENNReal.finite mass =
      uniform01.map (unitThreshold point) (unitThreshold_measurable point) (Set.singleton false) := by
  let law := uniform01.map (unitThreshold point) (unitThreshold_measurable point)
  rw [show ENNReal.finite mass = ENNReal.ofReal (sub one point.val) by
    rw [ENNReal.ofReal_of_nonnegative
      (Probability.Real.Construction.Dedekind.sub_nonnegative point.property.2)]
    exact congrArg ENNReal.finite (Subtype.ext reading)]
  apply ENNReal.add_right_cancel_of_finite (factor := law (Set.singleton true))
    ((uniform01_threshold_true point).symm ▸ ENNReal.ofReal_finite point.val)
  have normalized : ENNReal.add (law (Set.singleton false)) (law (Set.singleton true)) =
      ENNReal.one := by
    have probability : Measure.IsProbability law :=
      uniform01_isProbability.map _ (unitThreshold_measurable point)
    have split := lintegral_bool law (fun _ => ENNReal.one)
    rw [lintegral_const, ENNReal.one_mul, probability.univ_eq_one, ENNReal.mul_one,
      ENNReal.mul_one] at split
    exact split.symm
  rw [normalized]
  change ENNReal.add _ (uniform01.map (unitThreshold point) (unitThreshold_measurable point)
    (Set.singleton true)) = _
  rw [uniform01_threshold_true,
    ← ENNReal.ofReal_add (Probability.Real.Construction.Dedekind.sub_nonnegative point.property.2)
      point.property.1,
    Probability.Real.Construction.Dedekind.sub_add_cancel, ENNReal.ofReal_one]

theorem falseMass_pure {outer : Core.Ctx} (threshold : outer ⊢ 𝕀) (pure : Core.Pure threshold) :
    Core.Pure (falseMass threshold) := by
  simpa [falseMass, complement, Core.Pure, Core.Phrase.admitted, Core.Phrase.admitted_rename,
    Type.Ty.total_step] using pure

theorem falseMass_val {outer : Core.Ctx} (threshold : outer ⊢ 𝕀)
    (thresholdPure : Core.Pure threshold) (pure : Core.Pure (falseMass threshold))
    (input : Core.Env base outer) :
    ((falseMass threshold).eval base pure input).val =
      sub one (threshold.eval base thresholdPure input).val := by
  have inner := complement_eval threshold thresholdPure
  simp only [falseMass, phrase_eval, Core.UnaryOp.eval] at inner ⊢
  exact inner pure input

/-- The false side's weight, as the extended real it scores. -/
theorem falseMass_ofReal {outer : Core.Ctx} (threshold : outer ⊢ 𝕀)
    (thresholdPure : Core.Pure threshold) (pure : Core.Pure (falseMass threshold))
    (input : Core.Env base outer) :
    ENNReal.finite ((falseMass threshold).eval base pure input) =
      ENNReal.ofReal (sub one (threshold.eval base thresholdPure input).val) := by
  rw [ENNReal.ofReal_of_nonnegative (Probability.Real.Construction.Dedekind.sub_nonnegative
    (threshold.eval base thresholdPure input).property.2)]
  exact congrArg ENNReal.finite (Subtype.ext (falseMass_val threshold thresholdPure pure input))

theorem falseMass_eval {outer : Core.Ctx} (threshold : outer ⊢ 𝕀)
    (thresholdPure : Core.Pure threshold) (pure : Core.Pure (falseMass threshold))
    (input : Core.Env base outer) :
    ENNReal.finite ((falseMass threshold).eval base pure input) =
      uniform01.map (unitThreshold (threshold.eval base thresholdPure input))
        (unitThreshold_measurable _) (Set.singleton false) :=
  complement_mass _ _ (falseMass_val threshold thresholdPure pure input)

theorem pureSafe {context : Core.Ctx} {judgment : Core.Judgment}
    {phrase : Core.Phrase context judgment} [Space.Values.NotCode judgment]
    (pure : Core.Pure phrase) : Safe phrase Set.univ :=
  Safe.of_pure pure (region := Set.univ)

inductive Cut (context : Core.Ctx) where
  | literal (value : Type.Domain.RatIn .unitInterval)
  | parameter (bound : Core.Var context (ty% 𝕀))
  | realLiteral (value : Type.Domain.RatIn .all)
  | real (bound : Core.Var context (ty% ℝ))

def belowMass {context : Core.Ctx} (threshold : context ⊢ ℝ) : context ⊢ ℝ≥0 :=
  ch% toNNReal (threshold - toReal (toNNReal (threshold - 1)))

def aboveMass {context : Core.Ctx} (threshold : context ⊢ ℝ) : context ⊢ ℝ≥0 :=
  let below := belowMass threshold
  ch% toNNReal (1 - toReal below)

section Clamp

open Probability.Real.Construction.Dedekind

noncomputable def clamped (level : selection.Carrier) : NNReal :=
  NNReal.ofReal (sub level (NNReal.toReal (NNReal.ofReal (sub level (selection.ofRat 1)))))

theorem below_clamped (level : selection.Carrier) :
    ENNReal.finite (clamped level) = uniform01 (fun draw => lt draw.val level) := by
  unfold clamped
  rw [ofRat_one]
  rcases le_total level one with atMostOne | atLeastOne
  · rw [NNReal.ofReal_eq_zero_iff.mpr (show le (sub level one) zero by real_grind),
      NNReal.toReal_zero, sub_zero, uniform01_real_initial level atMostOne]
    rfl
  · rw [NNReal.toReal_ofReal (show le zero (sub level one) by real_grind),
      show sub level (sub level one) = one by real_grind,
      uniform01_real_initial_of_one_le level atLeastOne]
    exact ENNReal.ofReal_one

theorem clamped_atMostOne (level : selection.Carrier) : le (NNReal.toReal (clamped level)) one := by
  unfold clamped
  rw [ofRat_one]
  rcases le_total level one with atMostOne | atLeastOne
  · rw [NNReal.ofReal_eq_zero_iff.mpr (show le (sub level one) zero by real_grind),
      NNReal.toReal_zero, sub_zero]
    by_cases nonnegative : le zero level
    · rw [NNReal.toReal_ofReal nonnegative]
      exact atMostOne
    · rw [NNReal.ofReal_of_not_nonnegative nonnegative, NNReal.toReal_zero]
      real_grind
  · rw [NNReal.toReal_ofReal (show le zero (sub level one) by real_grind),
      show sub level (sub level one) = one by real_grind,
      NNReal.toReal_ofReal (show le zero one by real_grind)]
    exact le_refl one

theorem above_clamped (level : selection.Carrier) :
    ENNReal.finite (NNReal.ofReal (sub (selection.ofRat 1) (NNReal.toReal (clamped level)))) =
      uniform01 (Set.complement fun draw => lt draw.val level) := by
  have parts : ENNReal.add (uniform01 fun draw => lt draw.val level)
        (uniform01 (Set.complement fun draw => lt draw.val level)) = ENNReal.one :=
    (uniform01.add_complement (Probability.Measure.Real.unitInclusion_measurable
        (Probability.Measure.Real.measurable_iio level))).trans
      Probability.Measure.Real.uniform01_univ
  rw [← below_clamped level] at parts
  have rest : le zero (sub one (NNReal.toReal (clamped level))) :=
    sub_nonnegative (clamped_atMostOne level)
  apply ENNReal.add_left_cancel_of_finite (factor := ENNReal.finite (clamped level)) True.intro
  rw [parts, ofRat_one, NNReal.ofReal_of_nonnegative rest]
  exact congrArg ENNReal.finite (NNReal.ext (by
    show add (NNReal.toReal (clamped level)) (sub one (NNReal.toReal (clamped level))) = one
    real_grind))

end Clamp

namespace Cut

variable {context : Core.Ctx}

def comparison : Cut context → ((context, 𝕀) ⊢ 𝔹)
  | .literal given => ch% draw ⊢ draw < given
  | .parameter bound =>
      let threshold : (context, 𝕀) ⊢ 𝕀 := .var (.tail bound)
      ch% draw ⊢ draw < threshold
  | .realLiteral given => ch% draw ⊢ (draw : ℝ) < given
  | .real bound =>
      let threshold : (context, 𝕀) ⊢ ℝ := .var (.tail bound)
      ch% draw ⊢ (draw : ℝ) < threshold

def trueWeight : Cut context → (context ⊢ ℝ≥0)
  | .literal given => trueMass (ch% given)
  | .parameter bound => trueMass (.var bound)
  | .realLiteral given => belowMass (ch% given)
  | .real bound => belowMass (.var bound)

def falseWeight : Cut context → (context ⊢ ℝ≥0)
  | .literal given => falseMass (ch% given)
  | .parameter bound => falseMass (.var bound)
  | .realLiteral given => aboveMass (ch% given)
  | .real bound => aboveMass (.var bound)

def same : Cut context → Cut context → Bool
  | .literal left, .literal right => decide (left = right)
  | .parameter left, .parameter right => decide (left = right)
  | .realLiteral left, .realLiteral right => decide (left = right)
  | .real left, .real right => decide (left = right)
  | _, _ => false

theorem comparison_pure (cut : Cut context) : Core.Pure cut.comparison := by
  cases cut <;> rfl

theorem truePure (cut : Cut context) : Core.Pure cut.trueWeight := by
  cases cut <;> rfl

theorem falsePure (cut : Cut context) : Core.Pure cut.falseWeight := by
  cases cut <;> rfl

theorem trueSafe (cut : Cut context) : Safe cut.trueWeight Set.univ := by
  cases cut <;> exact Safe.of_pure (by rfl) (region := Set.univ)

theorem falseSafe (cut : Cut context) : Safe cut.falseWeight Set.univ := by
  cases cut <;> exact Safe.of_pure (by rfl) (region := Set.univ)

private theorem trueMass_law (threshold : context ⊢ 𝕀) (thresholdSafe : Safe threshold Set.univ)
    (safe : Safe (trueMass threshold) Set.univ)
    (semantic : (Space.Types.environment context).Carrier) :
    ENNReal.finite ((meaning (trueMass threshold) safe semantic)) =
      uniform01.map (unitThreshold (meaning threshold thresholdSafe semantic))
        (unitThreshold_measurable _) (Set.singleton true) := by
  have law :=
    trueMass_eval (.var .head : [𝕀] ⊢ 𝕀) rfl rfl (meaning threshold thresholdSafe semantic, ())
  simp only [trueMass, phrase_eval, Core.Var.get] at law
  refine Eq.trans (congrArg ENNReal.finite ?_) law
  simp (disch := safe) only [trueMass, meaning_simps]
  rfl

private theorem falseMass_law (threshold : context ⊢ 𝕀) (thresholdSafe : Safe threshold Set.univ)
    (safe : Safe (falseMass threshold) Set.univ)
    (semantic : (Space.Types.environment context).Carrier) :
    ENNReal.finite ((meaning (falseMass threshold) safe semantic)) =
      uniform01.map (unitThreshold (meaning threshold thresholdSafe semantic))
        (unitThreshold_measurable _) (Set.singleton false) := by
  refine complement_mass _ _ ?_
  simp (disch := safe) only [falseMass, meaning_simps]
  have unit := ((meaning threshold thresholdSafe).toFun semantic).property
  have inside : («Type».Domain.unitInterval).Holds
      (sub (selection.ofRat 1) ((meaning threshold thresholdSafe).toFun semantic).val) := by
    rw [Probability.Real.Construction.Dedekind.ofRat_one]
    exact ⟨Probability.Real.Construction.Dedekind.sub_nonnegative unit.2,
      by have low := unit.1; real_grind⟩
  split
  · next value found =>
      exact absurd (found.symm.trans (RePPL.Ch.Carrier.Base.classify_of_holds inside)) nofun
  · next value found =>
      exact (RePPL.Ch.Carrier.Base.classify_inr_val found).trans
        (congrArg (fun one => sub one _) Probability.Real.Construction.Dedekind.ofRat_one)

private theorem belowMass_meaning (threshold : context ⊢ ℝ)
    (thresholdSafe : Safe threshold Set.univ) (safe : Safe (belowMass threshold) Set.univ)
    (semantic : (Space.Types.environment context).Carrier) :
    (meaning (belowMass threshold) safe semantic) =
      clamped (meaning threshold thresholdSafe semantic).val := by
  simp (disch := safe) only [belowMass, meaning_simps]
  rfl

private theorem aboveMass_meaning (threshold : context ⊢ ℝ)
    (thresholdSafe : Safe threshold Set.univ) (safe : Safe (aboveMass threshold) Set.univ)
    (semantic : (Space.Types.environment context).Carrier) :
    (meaning (aboveMass threshold) safe semantic) =
      NNReal.ofReal (sub (selection.ofRat 1)
        (NNReal.toReal (clamped (meaning threshold thresholdSafe semantic).val))) := by
  simp (disch := safe) only [aboveMass, belowMass, meaning_simps]
  rfl

noncomputable def holds (cut : Cut context) (semantic : (Space.Types.environment context).Carrier)
    (draw : (Space.Types.space (ty% 𝕀)).Carrier) : Bool :=
  meaning cut.comparison (pureSafe cut.comparison_pure) (draw, semantic)

private theorem literal_holds (given : Type.Domain.RatIn .unitInterval)
    (semantic : (Space.Types.environment context).Carrier) :
    (literal given : Cut context).holds semantic =
      unitThreshold (meaning (Core.Val.rat .unitInterval given : context ⊢ 𝕀)
        (Safe.literal (.real .unitInterval) given) semantic) := by
  funext draw
  simp (disch := safe) only [holds, comparison, meaning_simps]
  rfl

private theorem parameter_holds (bound : Core.Var context (ty% 𝕀))
    (semantic : (Space.Types.environment context).Carrier) :
    (parameter bound : Cut context).holds semantic =
      unitThreshold (meaning (.var bound : context ⊢ 𝕀) (Safe.var bound) semantic) := by
  funext draw
  simp (disch := safe) only [holds, comparison, meaning_simps]
  rfl

private theorem realLiteral_holds (given : Type.Domain.RatIn .all)
    (semantic : (Space.Types.environment context).Carrier) :
    (realLiteral given : Cut context).holds semantic =
      fun draw =>
        base.lt draw.val
          (meaning (Core.Val.rat .all given : context ⊢ ℝ) (Safe.literal (.real .all) given)
            semantic).val := by
  funext draw
  simp (disch := safe) only [holds, comparison, meaning_simps]
  rfl

private theorem real_holds (bound : Core.Var context (ty% ℝ))
    (semantic : (Space.Types.environment context).Carrier) :
    (real bound : Cut context).holds semantic =
      fun draw =>
        base.lt draw.val (meaning (.var bound : context ⊢ ℝ) (Safe.var bound) semantic).val := by
  funext draw
  simp (disch := safe) only [holds, comparison, meaning_simps]
  rfl

theorem holds_measurable (cut : Cut context)
    (semantic : (Space.Types.environment context).Carrier) :
    MeasurableMap unitBorel (Space.discrete Bool) (cut.holds semantic) := by
  cases cut with
  | literal given =>
      rw [literal_holds]
      exact unitThreshold_measurable _
  | parameter bound =>
      rw [parameter_holds]
      exact unitThreshold_measurable _
  | realLiteral given =>
      rw [realLiteral_holds]
      exact boolIndicator_measurable (Probability.Measure.Real.unitInclusion_measurable
        (Probability.Measure.Real.measurable_iio _))
  | real bound =>
      rw [real_holds]
      exact boolIndicator_measurable (Probability.Measure.Real.unitInclusion_measurable
        (Probability.Measure.Real.measurable_iio _))

private theorem below_preimage (level : selection.Carrier) :
    Set.preimage (fun draw : (Space.Types.space (ty% 𝕀)).Carrier => base.lt draw.val level)
        (Set.singleton true) =
      fun draw : (Space.Types.space (ty% 𝕀)).Carrier => lt draw.val level := Set.ext fun draw => by
  show boolIndicator (fun value => lt value level) draw.val = true ↔ lt draw.val level
  simp [boolIndicator]

private theorem above_preimage (level : selection.Carrier) :
    Set.preimage (fun draw : (Space.Types.space (ty% 𝕀)).Carrier => base.lt draw.val level)
        (Set.singleton false) =
      Set.complement fun draw : (Space.Types.space (ty% 𝕀)).Carrier => lt draw.val level :=
  Set.ext fun draw => by
    show boolIndicator (fun value => lt value level) draw.val = false ↔ ¬lt draw.val level
    simp [boolIndicator]

theorem trueWeight_meaning (cut : Cut context)
    (semantic : (Space.Types.environment context).Carrier) :
    ENNReal.finite ((meaning cut.trueWeight cut.trueSafe semantic)) =
      uniform01.map (cut.holds semantic) (cut.holds_measurable semantic) (Set.singleton true) := by
  cases cut with
  | literal given =>
      rw [← Measure.map_congr_function uniform01 (unitThreshold_measurable _)
          (holds_measurable _ semantic) (literal_holds given semantic).symm]
      exact trueMass_law _ (Safe.literal (.real .unitInterval) given) _ semantic
  | parameter bound =>
      rw [← Measure.map_congr_function uniform01 (unitThreshold_measurable _)
          (holds_measurable _ semantic) (parameter_holds bound semantic).symm]
      exact trueMass_law _ (Safe.var bound) _ semantic
  | realLiteral given =>
      rw [Measure.map_apply _ _ _ (Space.discrete_measurable _), realLiteral_holds]
      exact (congrArg ENNReal.finite
          (belowMass_meaning _ (Safe.literal (.real .all) given) _ semantic)).trans
        ((below_clamped _).trans (congrArg uniform01 (below_preimage _)).symm)
  | real bound =>
      rw [Measure.map_apply _ _ _ (Space.discrete_measurable _), real_holds]
      exact (congrArg ENNReal.finite (belowMass_meaning _ (Safe.var bound) _ semantic)).trans
        ((below_clamped _).trans (congrArg uniform01 (below_preimage _)).symm)

theorem falseWeight_meaning (cut : Cut context)
    (semantic : (Space.Types.environment context).Carrier) :
    ENNReal.finite ((meaning cut.falseWeight cut.falseSafe semantic)) =
      uniform01.map (cut.holds semantic) (cut.holds_measurable semantic) (Set.singleton false) := by
  cases cut with
  | literal given =>
      rw [← Measure.map_congr_function uniform01 (unitThreshold_measurable _)
          (holds_measurable _ semantic) (literal_holds given semantic).symm]
      exact falseMass_law _ (Safe.literal (.real .unitInterval) given) _ semantic
  | parameter bound =>
      rw [← Measure.map_congr_function uniform01 (unitThreshold_measurable _)
          (holds_measurable _ semantic) (parameter_holds bound semantic).symm]
      exact falseMass_law _ (Safe.var bound) _ semantic
  | realLiteral given =>
      rw [Measure.map_apply _ _ _ (Space.discrete_measurable _), realLiteral_holds]
      exact (congrArg ENNReal.finite
          (aboveMass_meaning _ (Safe.literal (.real .all) given) _ semantic)).trans
        ((above_clamped _).trans (congrArg uniform01 (above_preimage _)).symm)
  | real bound =>
      rw [Measure.map_apply _ _ _ (Space.discrete_measurable _), real_holds]
      exact (congrArg ENNReal.finite (aboveMass_meaning _ (Safe.var bound) _ semantic)).trans
        ((above_clamped _).trans (congrArg uniform01 (above_preimage _)).symm)

end Cut

theorem uniform_safe {rest : Core.Ctx} :
    Safe (Core.Code.prim .uniform .argsNil : Core.Code rest .prob (ty% 𝕀)) Set.univ :=
  Safe.prim _ Safe.argsNil

theorem uniform_lawMeasure {rest : Core.Ctx}
    (safe : Safe (Core.Code.prim .uniform .argsNil : Core.Code rest .prob (ty% 𝕀)) Set.univ)
    (semantic : (Space.Types.environment rest).Carrier) :
    FirstOrder.Values.lawMeasure .prob (FirstOrder.real .unitInterval)
        (meaning (Core.Code.prim .uniform .argsNil) safe semantic) = uniform01 := by
  rw [Safe.Rules.prim_apply _ _ safe Safe.argsNil, FirstOrder.Values.lawMeasure_eq]
  exact Space.Primitive.uniformLaw_toGiry

end RePPL.Ch.Meaning.Retry.Threshold

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
