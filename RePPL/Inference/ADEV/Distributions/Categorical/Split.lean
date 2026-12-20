module
import RePPL.Inference.Density.Request
import RePPL.Inference.Density.Likelihood
import RePPL.Inference.Density.Kind
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Distributions.Categorical
public import RePPL.Inference.ADEV.Reverse.Staging
meta import Trust.Claim

@[expose] public section

/-! The categorical score draw's staging certificate.

The generated score draw takes its lane from the dual weights' primals, read
back as nonnegative reals. At a zipped environment those are the primal weights
themselves. So the lane's law is the source call's at the primal environment,
the zero-total law included, and no direction moves it. The drawn lane keeps
the unit weight, whose tangent is the lane's score `dw_i / w_i - dZ / Z`. A
quotient is a product with an inverse, so the score is linear in the weights'
and the total's tangents at any weights. So the draw stages wherever its
weights and their total do, and `categoricalScoreStaging` asks no support.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Distributions.Categorical.Split

open RePPL.Ch RePPL.Ch.Carrier.Reduce RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open RePPL.Distributions RePPL.Distributions.Categorical
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Real
open Probability.Real.Construction.Dedekind
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.Density.Request RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Requests.Parameters RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Rules.Score RePPL.Inference.ADEV.Reverse RePPL.Inference.ADEV.Reverse.Staging RePPL.Inference.ADEV.Rules RePPL.Inference.ADEV.Reverse.Interface

variable {context : Ctx} {count : Nat} [NeZero count] {environment : FirstOrderContext context}

/-- A lane's score in a direction: its weight's relative tangent less the
total's. -/
noncomputable def laneSlope (weight weightTangent total totalTangent : selection.Carrier) :
    selection.Carrier :=
  sub (div weightTangent weight) (div totalTangent total)

theorem laneSlope_add (weight total first second firstTotal secondTotal : selection.Carrier) :
    laneSlope weight (add first second) total (add firstTotal secondTotal) =
      add (laneSlope weight first total firstTotal)
        (laneSlope weight second total secondTotal) := by
  unfold laneSlope
  real_grind

theorem laneSlope_scale (weight total factor tangent totalTangent : selection.Carrier) :
    laneSlope weight (mul factor tangent) total (mul factor totalTangent) =
      mul factor (laneSlope weight tangent total totalTangent) := by
  unfold laneSlope
  real_grind

/-! ### The total of staged weights -/

theorem add_exchange (first second third fourth : selection.Carrier) :
    add (add first second) (add third fourth) = add (add first third) (add second fourth) := by
  real_grind

theorem mul_add_split (factor first second : selection.Carrier) :
    add (mul factor first) (mul factor second) = mul factor (add first second) := by
  real_grind

/-- A sum of lanes adds lane by lane. -/
theorem foldr_add {ι : Type} (left right : ι → selection.Carrier) :
    (entries : List ι) →
      entries.foldr (fun index total => add (add (left index) (right index)) total) (base.rat 0) =
        add (entries.foldr (fun index total => add (left index) total) (base.rat 0))
          (entries.foldr (fun index total => add (right index) total) (base.rat 0))
  | [] => by
      have literal : base.rat 0 = zero := ofRat_zero
      show base.rat 0 = add (base.rat 0) (base.rat 0)
      rw [literal, add_zero]
  | index :: rest => by
      show add (add (left index) (right index)) _ = add (add (left index) _) (add (right index) _)
      rw [foldr_add left right rest]
      exact add_exchange _ _ _ _

/-- A sum of lanes scales with them. -/
theorem foldr_scale {ι : Type} (factor : selection.Carrier) (entry : ι → selection.Carrier) :
    (entries : List ι) →
      entries.foldr (fun index total => add (mul factor (entry index)) total) (base.rat 0) =
        mul factor (entries.foldr (fun index total => add (entry index) total) (base.rat 0))
  | [] => by
      have literal : base.rat 0 = zero := ofRat_zero
      show base.rat 0 = mul factor (base.rat 0)
      rw [literal, mul_zero]
  | index :: rest => by
      show add (mul factor (entry index)) _ = mul factor (add (entry index) _)
      rw [foldr_scale factor entry rest]
      exact mul_add_split _ _ _

omit [NeZero count] in
/-- The total of staged weights stages, with the sum of the lanes' tangents. -/
@[trust_claim] noncomputable def ValueStaging.sum {weights : context ⊢ ℝ≥0^[count]}
    {pure : Pure weights} {dualPure : Pure (dualValue weights)}
    {totalPure : Pure (Phrase.reduce .sum (.real .nonneg rfl) weights)}
    {totalDualPure : Pure (dualValue (Phrase.reduce .sum (.real .nonneg rfl) weights))}
    {tracked : TrackedCtx context}
    (weightsStaging : ValueStaging tracked (trivial : Tracked (ty% ℝ≥0^[count])) weights pure
      dualPure) :
    ValueStaging tracked (trivial : Tracked (.real .nonneg))
      (Phrase.reduce .sum (.real .nonneg rfl) weights) totalPure totalDualPure where
  tangent point direction := base.reduceAt .sum .all rfl (weightsStaging.tangent point direction)
  linear point := by
    refine ⟨fun left right => Subtype.ext ?_, fun factor input => Subtype.ext ?_⟩
    · show (base.reduceAt .sum .all rfl (weightsStaging.tangent point (Fiber.add left right))).val =
        add (base.reduceAt .sum .all rfl (weightsStaging.tangent point left)).val
          (base.reduceAt .sum .all rfl (weightsStaging.tangent point right)).val
      rw [(weightsStaging.linear point).1 left right]
      erw [reduceAt_val, reduceAt_val, reduceAt_val]
      exact foldr_add (fun lane => (weightsStaging.tangent point left lane).val)
        (fun lane => (weightsStaging.tangent point right lane).val) (Shape.enumerate [count])
    · show (base.reduceAt .sum .all rfl
          (weightsStaging.tangent point (Fiber.scale factor input))).val =
        mul factor (base.reduceAt .sum .all rfl (weightsStaging.tangent point input)).val
      rw [(weightsStaging.linear point).2 factor input]
      erw [reduceAt_val, reduceAt_val]
      exact foldr_scale factor (fun lane => (weightsStaging.tangent point input lane).val)
        (Shape.enumerate [count])
  dual point direction := by
    have lanes := weightsStaging.dual point direction
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [dualValue, dualPhrase, Numeric.dualReduce, Inference.ADEV.Dual.Core.unary,
        Body.reduce, Phrase.weaken, phrase_walk, Syntax.Binding.Renaming.weaken,
        zip, ty_walk, zipAlgebra, zipLane, phrase_eval, Var.get]
      show (base.reduceAt .sum .nonneg rfl (fun lane =>
          ((dualValue weights).eval base dualPure (zipEnv tracked point direction) lane).1)).val =
        (base.reduceAt .sum .nonneg rfl (weights.eval base pure point)).val
      rw [lanes, reduceAt_val, reduceAt_val]
      rfl
    · simp only [dualValue, dualPhrase, Numeric.dualReduce, Inference.ADEV.Dual.Core.unary,
        Body.reduce, Phrase.weaken, phrase_walk, Syntax.Binding.Renaming.weaken,
        phrase_eval, Var.get]
      show base.reduceAt .sum .all rfl (fun lane =>
          ((dualValue weights).eval base dualPure (zipEnv tracked point direction) lane).2) =
        base.reduceAt .sum .all rfl (weightsStaging.tangent point direction)
      rw [lanes]
      rfl

/-- The categorical score draw stages wherever its weights and their total
do. Its latent is the lane, drawn by the source call at the primal environment.
The lane keeps the unit weight, whose tangent is the lane's score. -/
@[trust_claim] noncomputable def categoricalScoreStaging (weights : context ⊢ ℝ≥0^[count])
    (pure : Pure weights)
    {tracked : TrackedCtx context}
    {totalPure : Pure (Phrase.reduce .sum (.real .nonneg rfl) weights)}
    (weightsStaging : ValueStaging tracked (trivial : Tracked (ty% ℝ≥0^[count])) weights pure
      (dualValue_pure pure))
    (totalStaging : ValueStaging tracked (trivial : Tracked (.real .nonneg))
      (Phrase.reduce .sum (.real .nonneg rfl) weights) totalPure (dualValue_pure totalPure)) :
    Staging tracked (trivial : Tracked (.index [count]))
      (Generated.categoricalScore (environment := environment) weights pure) where
  latent := .index [count]
  latentType := .index [count]
  law := (Call.callInterpretation count ⟨pure, Evidence.valueMeasurable _ _ _ _⟩).kernel
  primal _ lane := (lane, ⟨base.rat 1, base.rat_mem rfl⟩)
  tangent point lane direction :=
    ((),
      Carrier.Stock.Real.realLift (laneSlope (weights.eval base pure point lane).val
        (weightsStaging.tangent point direction lane).val
        ((Phrase.reduce .sum (.real .nonneg rfl) weights).eval base totalPure point).val
        (totalStaging.tangent point direction).val))
  linear point lane := by
    refine ⟨fun left right => Prod.ext rfl ?_, fun factor input => Prod.ext rfl ?_⟩
    · show Carrier.Stock.Real.realLift (laneSlope _
          (weightsStaging.tangent point (Fiber.add left right) lane).val _
          (totalStaging.tangent point (Fiber.add left right)).val) = _
      rw [(weightsStaging.linear point).1 left right, (totalStaging.linear point).1 left right]
      exact congrArg Carrier.Stock.Real.realLift (laneSlope_add _ _ _ _ _ _)
    · show Carrier.Stock.Real.realLift (laneSlope _
          (weightsStaging.tangent point (Fiber.scale factor input) lane).val _
          (totalStaging.tangent point (Fiber.scale factor input)).val) = _
      rw [(weightsStaging.linear point).2 factor input, (totalStaging.linear point).2 factor input]
      exact congrArg Carrier.Stock.Real.realLift (laneSlope_scale _ _ _ _ _)
  measurable point direction :=
    measurable_congr
      (MeasurableMap.comp
        (Evidence.valueMeasurable (laneContext (count := count) environment)
          (RePPL.Inference.ADEV.Code.entry_firstOrder (.index [count]))
          (.pair (.var .head) (.pair (.rat .all ⟨1, rfl⟩) (laneScore weights)))
          (ValueMeasurable.both rfl (ValueMeasurable.both rfl (laneScore_pure pure))))
        (Space.pair_measurable (MeasurableMap.identity _)
          (MeasurableMap.constant _ _ (zipEnv tracked point direction))))
      fun lane => by
        simp only [phrase_eval, Var.get]
        refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
        show ((laneScore weights).eval base
            (laneScore_pure pure)
            (lane, zipEnv tracked point direction)).val = _
        rw [laneScore_eval pure, weightsStaging.dual,
          totalStaging.dual]
        simp only [zip, ty_walk, zipAlgebra, zipLane, phrase_eval]
        rfl
  reconstructs point direction := by
    have read : (scoreWeights weights).eval base
          (scoreWeights_pure pure)
          (zipEnv tracked point direction) = weights.eval base pure point := by
      rw [scoreWeights_eval pure, weightsStaging.dual]
      exact funext fun lane => NNReal.ofReal_toReal _
    dsimp only [Generated.categoricalScore, Generated.drawScore]
    erw [bind_return_apply (.index [count]) (.pair (.var .head) (.pair (.rat .all ⟨1, rfl⟩) (laneScore weights)))
        (ValueMeasurable.both rfl (ValueMeasurable.both rfl (laneScore_pure pure))),
      Law.code_reading (environment := dual_firstOrderContext environment)
        (scoreWeights_pure pure) _
        (zipEnv tracked point direction),
      read, ← Law.code_reading (environment := environment) pure (Call.callInterpretation count ⟨pure, Evidence.valueMeasurable _ _ _ _⟩)
        point]
    refine Measure.map_congr_function _ _ _ (funext fun lane => ?_)
    simp only [phrase_eval, Var.get]
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
    show ((laneScore weights).eval base
        (laneScore_pure pure)
        (lane, zipEnv tracked point direction)).val = _
    rw [laneScore_eval pure, weightsStaging.dual,
      totalStaging.dual]
    simp only [zip, ty_walk, zipAlgebra, zipLane, phrase_eval]
    rfl

/-- The certificate at a call: the derived call's generated program stages
wherever the call's weights and their total do. -/
@[trust_claim] noncomputable def categoricalCall_staging (weights : context ⊢ ℝ≥0^[count])
    (pure : Pure weights)
    {side : Probability.Analysis.Real.Side} (loss : Loss context (FirstOrder.index [count]) side)
    (support : AlongRelated (side := side) context loss.domain fun curve _ =>
      CategoricalSupport side weights pure curve)
    {tracked : TrackedCtx context}
    {totalPure : Pure (Phrase.reduce .sum (.real .nonneg rfl) weights)}
    (weightsStaging : ValueStaging tracked (trivial : Tracked (ty% ℝ≥0^[count])) weights pure
      (dualValue_pure pure))
    (totalStaging : ValueStaging tracked (trivial : Tracked (.real .nonneg))
      (Phrase.reduce .sum (.real .nonneg rfl) weights) totalPure (dualValue_pure totalPure)) :
    Staging tracked (trivial : Tracked (.index [count]))
      (categoricalCall count environment weights pure loss support).generated :=
  categoricalScoreStaging weights pure weightsStaging totalStaging

end RePPL.Inference.ADEV.Distributions.Categorical.Split
