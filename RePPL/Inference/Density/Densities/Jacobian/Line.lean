module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Density.Densities.Jacobian
public import RePPL.Ch.Carrier.PAP.Slope
public import Probability.Analysis.Real.Substitution
public import Probability.Measure.Additive.Comap
public import Probability.Measure.Extended.Conversion
public import Probability.Analysis.Logarithm.Derivative
public import Probability.Analysis.Sqrt

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Jacobian.Line

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Analysis.Real
open Probability.Real.Construction.Dedekind
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Uniform Ch.Carrier.Base Ch.Syntax Ch.Carrier.PAP.Slope Ch.Meaning.Space Ch.Carrier.Scalar Ch.Carrier.Space

noncomputable abbrev positiveEmbedding :
    MeasurableEmbedding (FirstOrder.real .positive).space borel :=
  MeasurableEmbedding.subtype (Ioi zero) (measurable_ioi zero)

noncomputable abbrev positiveLebesgue : Measure (FirstOrder.real .positive).space :=
  (volume.restrict (Ioi zero)).comap positiveEmbedding

noncomputable abbrev positiveLebesgueAt {α : Type} :
    α → Measure (FirstOrder.real .positive).space :=
  fun _ => positiveLebesgue

noncomputable def positiveLebesgueSFinite : Measure.SFinite positiveLebesgue :=
  (volumeSFinite.restrict (measurable_ioi zero)).comap positiveEmbedding

theorem positiveLebesgue_map {density : Carrier → ENNReal}
    (measurable : ENNRealMeasurable borel density) :
    (positiveLebesgue.withDensity fun value => density (positiveEmbedding.function value)).map
        positiveEmbedding.function positiveEmbedding.measurable =
      (volume.restrict (Ioi zero)).withDensity density := by
  have twice : Set.inter (Ioi zero) (Ioi zero) = Ioi zero := Set.ext fun _ =>
    ⟨And.left, fun member => ⟨member, member⟩⟩
  refine (Measure.map_withDensity positiveLebesgue positiveEmbedding.function
      positiveEmbedding.measurable measurable).trans
    ?_
  have range : Set.range positiveEmbedding.function = Ioi zero :=
    MeasurableEmbedding.subtype_range _ _
  rw [Measure.map_comap, range, Measure.restrict_restrict _ _ (measurable_ioi zero), twice]

theorem realStock_map {density : Carrier → ENNReal} (measurable : ENNRealMeasurable borel density) :
    (Carrier.Stock.Real.real.measure.withDensity fun value => density value.val).map
        (Carrier.Stock.Real.refinedInclusion .all).function
        (Carrier.Stock.Real.refinedInclusion .all).measurable = volume.withDensity density := by
  exact (Measure.map_withDensity Carrier.Stock.Real.real.measure
      (Carrier.Stock.Real.refinedInclusion .all).function
      (Carrier.Stock.Real.refinedInclusion .all).measurable measurable).trans
    (congrArg (fun measure => measure.withDensity density) Carrier.Stock.Real.real_map)

theorem finite_inverse (value : base.Refined .positive) :
    ENNReal.finite (UnaryOp.eval base (.widen (e := .nonneg) rfl)
        (BinaryOp.eval base (.div rfl)
          (⟨selection.ofRat 1,
            by exact ofRat_positive (by decide)⟩ : base.Refined .positive) value)) =
      ENNReal.ofReal (inverse value.val) :=
  (finite_positiveToNNReal _).trans (congrArg ENNReal.ofReal
    ((div_eq_mul_inverse (selection.ofRat 1) value.val).trans
      ((congrArg (fun first => mul first (inverse value.val)) ofRat_one).trans (one_mul _))))

class LineJacobian {operand result : Ty} (op : UnaryOp operand result) where
  operandType : FirstOrder operand
  resultType : FirstOrder result
  reference : Measure operandType.space
  reference' : Measure resultType.space
  factor : {context : Ctx} → {environment : FirstOrderContext context} →
    Exact.Plan.ChurchValue environment operandType → Exact.Plan.ChurchValue environment (.real .nonneg)
  jacobian : operand.denote base → ENNReal
  factor_eval : ∀ {context : Ctx} {environment : FirstOrderContext context}
    (argument : Exact.Plan.ChurchValue environment operandType) (input : Env base context),
      ENNReal.finite ((factor argument).eval input) = jacobian (argument.eval input)
  jacobianMeasurable : ENNRealMeasurable operandType.space jacobian
  measurable : MeasurableMap operandType.space resultType.space (op.eval base)
  pushes : (reference.withDensity jacobian).map (op.eval base) measurable = reference'

theorem LineJacobian.change {operand result : Ty} {op : UnaryOp operand result}
    [line : LineJacobian op] {function : result.denote base → ENNReal}
    (measurable : ENNRealMeasurable line.resultType.space function) :
    lintegral line.reference
        (fun value => ENNReal.mul (line.jacobian value) (function (op.eval base value))) =
      lintegral line.reference' function := by
  rw [← lintegral_withDensity _ line.jacobianMeasurable (measurable.comp line.measurable),
    ← lintegral_map _ _ line.measurable measurable, line.pushes]

variable {α : Type} {context : Ctx} {environment : FirstOrderContext context}
  {encode : α → Env base context}

@[macro_inline] def jacobianLine {operand result : Ty} (op : UnaryOp operand result)
    [line : LineJacobian op] :
    JacobianAnswer environment encode line.operandType line.resultType (.unary op (.var .head))
      (fun _ => line.reference) (fun _ => line.reference') :=
  let bound : Exact.Plan.ChurchValue (FirstOrderContext.cons line.operandType environment)
      line.operandType := ⟨ch% value ⊢ value, ⟨_, ValueMeasurable.var _ .head⟩⟩
  .ofChange ⟨bound.evidence.pure, by
      have head : MeasurableMap (FirstOrderContext.cons line.operandType environment).space
          line.operandType.space fun input =>
            Phrase.eval base bound.value bound.evidence.pure input := bound.evidence.measurable
      show MeasurableMap _ _ fun input =>
        Phrase.eval base (Phrase.unary op (Val.var .head) : Val (operand :: context) result) _ input
      simp only [bound, phrase_eval] at head ⊢
      intro set measurableSet
      exact MeasurableMap.comp line.measurable head measurableSet⟩ (line.factor bound)
    fun _ function measurable =>
      (lintegral_congr _ fun value => by
          rw [line.factor_eval]
          simp only [bound, Exact.Plan.ChurchValue.eval, phrase_eval, Var.get] <;> rfl).trans
        (line.change measurable)

@[macro_inline] def jacobianLineOf {input operand result : Ty} {inputType : FirstOrder input}
    {map : (context, input) ⊢ operand} {reference : α → Measure inputType.space}
    {op : UnaryOp operand result} [line : LineJacobian op]
    (inner : JacobianAnswer environment encode inputType line.operandType map reference fun _ =>
      line.reference) :
    JacobianAnswer environment encode inputType line.resultType (.unary op map) reference fun _ =>
      line.reference' := .ofChange ⟨inner.pure, by
    show MeasurableMap _ _ fun input => Phrase.eval base (Phrase.unary op map) _ input
    simp only [phrase_eval]
    intro set measurableSet
    exact MeasurableMap.comp line.measurable inner.valueMeasurable measurableSet⟩
  ((line.factor ⟨map, ⟨inner.pure, inner.valueMeasurable⟩⟩).mul inner.exhibit)
  fun parameter function measurable => by
    have weighted : ENNRealMeasurable line.operandType.space
        (fun value => ENNReal.mul (line.jacobian value) (function (op.eval base value))) :=
      ENNRealMeasurable.mul line.jacobianMeasurable (measurable.comp line.measurable)
    refine Eq.trans ?_
      ((inner.change inner.pure parameter _ weighted).trans (line.change measurable))
    refine lintegral_congr _ fun value => ?_
    rw [Exact.Plan.ChurchValue.mul_eval_finite, line.factor_eval,
      ENNReal.mul_comm (line.jacobian _), ENNReal.mul_assoc]
    simp only [phrase_eval] <;> rfl

theorem around (value : Carrier) : lt (sub value one) value ∧ lt value (add value one) := by
  have below := add_lt_add_left (sub value one) one_positive
  have above := add_lt_add_left value one_positive
  rw [add_zero, sub_add_cancel] at below
  rw [add_zero] at above
  exact ⟨below, above⟩

theorem aroundPositive {value : Carrier} (positive : lt zero value) :
    ∃ below above, lt zero below ∧ lt zero above ∧ lt below value ∧ lt value above := by
  have below := add_lt_add_left (half value) (half_positive positive)
  rw [add_zero, add_half] at below
  exact ⟨half value, add value one, half_positive positive, lt_trans positive (around value).2,
    below, (around value).2⟩

theorem positiveConvex {first middle second : Carrier} (firstPositive : lt zero first)
    (_ : lt zero second) (firstMiddle : le first middle) (_ : le middle second) : lt zero middle :=
  lt_of_lt_of_le firstPositive firstMiddle

noncomputable abbrev logLine : Carrier → Carrier := Probability.Analysis.Logarithm.logIntegral

noncomputable abbrev sqrtLine : Carrier → Carrier :=
  fun value => (Probability.Analysis.sqrt (NNReal.ofReal value)).val

noncomputable def logSlope (point : Carrier) : Carrier := inverse point

noncomputable def sqrtSlope (point : Carrier) : Carrier :=
  inverse (mul (selection.ofRat 2) (sqrtLine point))

theorem sqrtLine_measurable : MeasurableMap borel borel sqrtLine :=
  monotone_measurable
    (fun _ _ bound => Probability.Analysis.sqrt_monotone (NNReal.ofReal_monotone bound))

theorem logLine_hasDerivative {point : Carrier} (positive : lt zero point) :
    HasDerivative logLine point (logSlope point) :=
  Probability.Analysis.Logarithm.hasDerivative_log positive

theorem sqrtLine_hasDerivative {point : Carrier} (positive : lt zero point) :
    HasDerivative sqrtLine point (sqrtSlope point) := by
  show HasDerivative _ point (inverse (mul (selection.ofRat 2) (sqrtLine point)))
  rw [← one_add_one]
  exact Probability.Analysis.sqrt_hasDerivative point positive

theorem displaced (point : Carrier) :
    Approaches (fun displacement => add point displacement) point := by
  have sum := approaches_add (approaches_const point) approaches_displacement
  rwa [add_zero] at sum

theorem logSlope_continuous {point : Carrier} (positive : lt zero point) :
    Approaches (fun displacement => logSlope (add point displacement)) (logSlope point) :=
  approaches_inverse (displaced point) (nonzero_of_positive positive)

theorem sqrtSlope_continuous {point : Carrier} (positive : lt zero point) :
    Approaches (fun displacement => sqrtSlope (add point displacement)) (sqrtSlope point) := by
  have twice : lt zero (selection.ofRat 2) := by
    show lt zero (selection.ofRat 2)
    rw [← one_add_one]
    exact add_positive one_positive one_positive
  exact approaches_inverse
    (approaches_mul (approaches_const _)
      (hasDerivative_continuous (sqrtLine_hasDerivative positive)))
    (nonzero_of_positive (mul_positive twice (sqrt_ofReal_positive point positive)))

noncomputable def expSubstitution : IncreasingSubstitution Set.univ (Ioi zero) where
  function := Probability.Analysis.exp
  derivative := expSlope
  inverse := logLine
  functionMeasurable := Probability.Analysis.exp_measurable
  derivativeMeasurable := Probability.Analysis.exp_measurable
  domainConvex := fun _ _ _ _ _ _ _ => trivial
  domainOpen := fun value _ =>
    ⟨sub value one, add value one, trivial, trivial, (around value).1, (around value).2⟩
  rangeExhaustion := Exhaustion.positive
  maps := fun value _ => Probability.Analysis.exp_positive value
  inverseIn := fun _ _ => trivial
  rightInverse := fun value positive => Probability.Analysis.exp_log value positive
  increasing := fun _ _ _ _ ordered => Probability.Analysis.exp_strict ordered
  differentiable := fun _ _ => exp_hasDerivative trivial
  continuous := fun _ _ => expSlope_continuous trivial
  nonnegative := fun value _ => (Probability.Analysis.exp_positive value).1

noncomputable def logSubstitution : IncreasingSubstitution (Ioi zero) Set.univ where
  function := logLine
  derivative := logSlope
  inverse := Probability.Analysis.exp
  functionMeasurable := Probability.Analysis.Logarithm.log_measurable
  derivativeMeasurable := Probability.Measure.Real.inverse_measurable
  domainConvex := fun _ _ _ => positiveConvex
  domainOpen := fun _ => aroundPositive
  rangeExhaustion := Exhaustion.line
  maps := fun _ _ => trivial
  inverseIn := fun value _ => Probability.Analysis.exp_positive value
  rightInverse := fun value _ => Probability.Analysis.log_exp value
  increasing := fun first second firstPositive _ ordered =>
    Probability.Analysis.Logarithm.log_strict first second firstPositive ordered
  differentiable := fun _ positive => logLine_hasDerivative positive
  continuous := fun _ positive => logSlope_continuous positive
  nonnegative := fun _ positive => (inverse_of_positive_positive positive).1

theorem sqrt_strict {first second : Carrier} (firstPositive : lt zero first)
    (ordered : lt first second) : lt (sqrtLine first) (sqrtLine second) := by
  refine ⟨Probability.Analysis.sqrt_monotone (NNReal.ofReal_monotone ordered.1), fun back => ?_⟩
  have reversed : NNReal.le (Probability.Analysis.sqrt (NNReal.ofReal second))
      (Probability.Analysis.sqrt (NNReal.ofReal first)) := back
  have squared := NNReal.mul_le_mul reversed reversed
  rw [Probability.Analysis.sqrt_square, Probability.Analysis.sqrt_square] at squared
  change le (NNReal.ofReal second).toReal (NNReal.ofReal first).toReal at squared
  rw [NNReal.toReal_ofReal (lt_trans firstPositive ordered).1,
    NNReal.toReal_ofReal firstPositive.1] at squared
  exact ordered.2 squared

noncomputable def sqrtSubstitution : IncreasingSubstitution (Ioi zero) (Ioi zero) where
  function := sqrtLine
  derivative := sqrtSlope
  inverse := fun value => mul value value
  functionMeasurable := sqrtLine_measurable
  derivativeMeasurable := Probability.Measure.Real.inverse_measurable.comp
    (measurable_mul (MeasurableMap.constant _ _ _) sqrtLine_measurable)
  domainConvex := fun _ _ _ => positiveConvex
  domainOpen := fun _ => aroundPositive
  rangeExhaustion := Exhaustion.positive
  maps := fun value positive => sqrt_ofReal_positive value positive
  inverseIn := fun _ positive => mul_positive positive positive
  rightInverse := fun value positive => by
    have root := Probability.Analysis.sqrt_unique (NNReal.ofReal (mul value value))
      ⟨value, positive.1⟩
      (NNReal.ext ((NNReal.toReal_mul _ _).trans
        (NNReal.toReal_ofReal (mul_nonnegative positive.1 positive.1)).symm))
    exact (congrArg NNReal.toReal root).symm
  increasing := fun _ _ firstPositive _ ordered => sqrt_strict firstPositive ordered
  differentiable := fun _ positive => sqrtLine_hasDerivative positive
  continuous := fun _ positive => sqrtSlope_continuous positive
  nonnegative := fun value positive =>
    (inverse_of_positive_positive (mul_positive (by
        show lt zero (selection.ofRat 2)
        rw [← one_add_one]
        exact add_positive one_positive one_positive) (sqrt_ofReal_positive value positive))).1

noncomputable instance : LineJacobian UnaryOp.exp where
  operandType := .real .all
  resultType := .real .positive
  reference := Carrier.Stock.Real.real.measure
  reference' := positiveLebesgue
  factor argument :=
    ⟨ch% toNNReal (exp argument.value : ℝ>0),
      ⟨_,
        ValueMeasurable.unary (.widen (e := .nonneg) rfl)
          (ValueMeasurable.unary .exp argument.evidence.measurable)⟩⟩
  jacobian value := ENNReal.ofReal (expSlope value.val)
  factor_eval argument input := by
    simp only [Exact.Plan.ChurchValue.eval, phrase_eval, UnaryOp.eval]
    exact finite_positiveToNNReal (UnaryOp.eval base .exp (argument.eval input))
  jacobianMeasurable := Probability.Measure.Real.ofReal_measurable.comp
    (Probability.Analysis.exp_measurable.comp (real_inclusion_measurable .all))
  measurable := unary_eval_measurable .exp (.real .all) (.real .positive)
  pushes := by
    have weighted := realStock_map
      (Probability.Measure.Real.ofReal_measurable.comp expSubstitution.derivativeMeasurable)
    have pushed := expSubstitution.map_withDensity
    rw [Measure.restrict_univ] at pushed
    have composed := Measure.map_comp
      (Carrier.Stock.Real.real.measure.withDensity fun value => ENNReal.ofReal (expSlope value.val))
      (Carrier.Stock.Real.refinedInclusion .all).function Probability.Analysis.exp
      (Carrier.Stock.Real.refinedInclusion .all).measurable Probability.Analysis.exp_measurable
    change (Carrier.Stock.Real.real.measure.withDensity fun value => ENNReal.ofReal (expSlope value.val)).map
      (Carrier.Stock.Real.refinedInclusion .all).function (Carrier.Stock.Real.refinedInclusion .all).measurable =
        volume.withDensity (fun value => ENNReal.ofReal (expSlope value)) at weighted
    rw [weighted] at composed
    exact (Measure.comap_map _ positiveEmbedding).symm.trans (congrArg
      (fun measure => measure.comap positiveEmbedding)
      ((Measure.map_comp _ (UnaryOp.eval base .exp) positiveEmbedding.function
          (unary_eval_measurable .exp (.real .all) (.real .positive))
          positiveEmbedding.measurable).trans
        (composed.symm.trans pushed)))

noncomputable instance : LineJacobian UnaryOp.log where
  operandType := .real .positive
  resultType := .real .all
  reference := positiveLebesgue
  reference' := Carrier.Stock.Real.real.measure
  factor argument :=
    ⟨ch% toNNReal ((1 : ℝ>0) / argument.value),
      ⟨_,
        ValueMeasurable.unary (.widen (e := .nonneg) rfl)
          (ValueMeasurable.binary (.div rfl) (ValueMeasurable.literal _ _ _)
            argument.evidence.measurable)⟩⟩
  jacobian value := ENNReal.ofReal (logSlope value.val)
  factor_eval _ _ := by
    simp only [Exact.Plan.ChurchValue.eval, phrase_eval, BinaryOp.eval, UnaryOp.eval, logSlope]
    exact finite_inverse _
  jacobianMeasurable := Probability.Measure.Real.ofReal_measurable.comp
    (Probability.Measure.Real.inverse_measurable.comp (real_inclusion_measurable .positive))
  measurable := unary_eval_measurable .log (.real .positive) (.real .all)
  pushes := by
    have pushed := logSubstitution.map_withDensity
    rw [Measure.restrict_univ,
      ← positiveLebesgue_map (Probability.Measure.Real.ofReal_measurable.comp
        logSubstitution.derivativeMeasurable)] at pushed
    have composed :=
      (Measure.map_comp _ positiveEmbedding.function logLine positiveEmbedding.measurable
          Probability.Analysis.Logarithm.log_measurable).symm.trans
        pushed
    have mapped :=
      (Measure.map_comp _ (UnaryOp.eval base .log)
          (Carrier.Stock.Real.refinedInclusion .all).function
          (unary_eval_measurable .log (.real .positive) (.real .all))
          (Carrier.Stock.Real.refinedInclusion .all).measurable).trans
        (composed.trans Carrier.Stock.Real.real_map.symm)
    have pulled := congrArg
      (fun measure : Measure borel => measure.comap (Carrier.Stock.Real.refinedInclusion .all))
      mapped
    simpa only [Measure.comap_map, logSubstitution, positiveEmbedding,
      MeasurableEmbedding.subtype] using pulled

noncomputable instance : LineJacobian (UnaryOp.sqrt (d := .positive) rfl) where
  operandType := .real .positive
  resultType := .real .positive
  reference := positiveLebesgue
  reference' := positiveLebesgue
  factor argument :=
    ⟨ch% toNNReal ((1 : ℝ>0) / ((2 : ℝ>0) * sqrt argument.value)),
      ⟨_,
        ValueMeasurable.unary (.widen (e := .nonneg) rfl)
          (ValueMeasurable.binary (.div rfl) (ValueMeasurable.literal _ _ _)
            (ValueMeasurable.binary (.mul rfl) (ValueMeasurable.literal _ _ _)
              (ValueMeasurable.unary (.sqrt rfl) argument.evidence.measurable)))⟩⟩
  jacobian value := ENNReal.ofReal (sqrtSlope value.val)
  factor_eval argument input := by
    simp only [Exact.Plan.ChurchValue.eval, phrase_eval, BinaryOp.eval, UnaryOp.eval, sqrtSlope]
    exact finite_inverse (BinaryOp.eval base (.mul rfl)
      (⟨selection.ofRat 2, ofRat_positive
          (by decide)⟩ : base.Refined .positive)
      (UnaryOp.eval base (.sqrt rfl) (argument.eval input)))
  jacobianMeasurable := Probability.Measure.Real.ofReal_measurable.comp
    (MeasurableMap.comp sqrtSubstitution.derivativeMeasurable (real_inclusion_measurable .positive))
  measurable := unary_eval_measurable (.sqrt rfl) (.real .positive) (.real .positive)
  pushes := by
    have pushed := sqrtSubstitution.map_withDensity
    rw [← positiveLebesgue_map (Probability.Measure.Real.ofReal_measurable.comp
      sqrtSubstitution.derivativeMeasurable)] at pushed
    exact (Measure.comap_map _ positiveEmbedding).symm.trans (congrArg
      (fun measure => measure.comap positiveEmbedding)
      ((Measure.map_comp _ (UnaryOp.eval base (.sqrt (d := .positive) rfl))
          positiveEmbedding.function
          (unary_eval_measurable (.sqrt rfl) (.real .positive) (.real .positive))
          positiveEmbedding.measurable).trans
        ((Measure.map_comp _ positiveEmbedding.function sqrtLine positiveEmbedding.measurable
            sqrtLine_measurable).symm.trans
          pushed)))

end RePPL.Inference.Density.Densities.Jacobian.Line
