import RePPL.Ag.Continuous.Jacobian
import RePPL.Ch.Semantics.Slope
import Problib.Analysis.Real.Substitution
import Problib.Measure.Additive.Comap
import Problib.Measure.Extended.Conversion

/-! # Jacobians of registered bijections

A unary operation that carries one Lebesgue reference increasingly onto
another has its derivative as Jacobian. `LineJacobian op` holds the two
references, the Jacobian as code at any operand, and the change of variables.
`jacobianLine` answers the operation at the bound value, and `jacobianLineOf`
answers it over an answered map, multiplying the two Jacobians. `derive`
synthesizes the instance for the operation at a map's head, and a failed
synthesis names the operation.

The positive exponential, the logarithm of a positive, and the positive square
root are registered, between the line and the positive half-line. Each
derivative is `real_fn_hasDerivative` at the library call the operation reads,
its continuity is `realFnSlope_continuous`, and Problib's
`IncreasingSubstitution.map_withDensity` turns the two into the change of
variables. A decreasing map is one of these over negation, which `jacobianNeg`
answers, so no decreasing entry is needed.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real Problib.Analysis.Real
open Problib.Real.Construction.Dedekind
open Ch Ch.Semantics

/-! ### The positive half-line -/

/-- The positive carrier inside the line. -/
noncomputable abbrev positiveEmbedding :
    MeasurableEmbedding FirstOrder.positive.space FirstOrder.real.space :=
  MeasurableEmbedding.subtype (Ioi zero) (measurable_ioi zero)

/-- Lebesgue measure on the positive half-line, read on the positive carrier. -/
noncomputable abbrev positiveLebesgue : Measure FirstOrder.positive.space :=
  (volume.restrict (Ioi zero)).comap positiveEmbedding

/-- `positiveLebesgue` at every parameter. -/
noncomputable abbrev positiveLebesgueAt {α : Type} : α → Measure FirstOrder.positive.space :=
  fun _ => positiveLebesgue

/-- Lebesgue measure on the positive half-line is s-finite. -/
noncomputable def positiveLebesgueSFinite : Measure.SFinite positiveLebesgue :=
  (volumeSFinite.restrict (measurable_ioi zero)).comap positiveEmbedding

/-- A density of the inclusion, pushed into the line, is that density on the
half-line. -/
theorem positiveLebesgue_map {density : Carrier → ENNReal}
    (measurable : ENNRealMeasurable borel density) :
    (positiveLebesgue.withDensity fun value => density (positiveEmbedding.function value)).map
        positiveEmbedding.function positiveEmbedding.measurable =
      (volume.restrict (Ioi zero)).withDensity density := by
  have twice : Set.inter (Ioi zero) (Ioi zero) = Ioi zero :=
    Set.ext fun _ => ⟨And.left, fun member => ⟨member, member⟩⟩
  refine (Measure.map_withDensity positiveLebesgue positiveEmbedding.function
    positiveEmbedding.measurable measurable).trans ?_
  have range : Set.range positiveEmbedding.function = Ioi zero :=
    MeasurableEmbedding.subtype_range _ _
  rw [Measure.map_comap, range, Measure.restrict_restrict _ _ (measurable_ioi zero), twice]

/-- One over a positive value, read as a density, is its real reciprocal. -/
theorem finite_inverse (value : base.positive) :
    ENNReal.finite (base.positiveToNNReal
        (base.positiveDiv (base.positiveLiteral ⟨1, by decide⟩) value)) =
      ENNReal.ofReal (inverse value.val) :=
  (finite_positiveToNNReal _).trans (congrArg ENNReal.ofReal
    ((div_eq_mul_inverse (selection.ofRat 1) value.val).trans
      ((congrArg (fun first => mul first (inverse value.val)) ofRat_one).trans (one_mul _))))

/-! ### Registered bijections -/

/-- An increasing bijection between two references, with its Jacobian as code
at any operand. -/
class LineJacobian {operand result : Ty} (op : UnaryOp operand result) where
  operandType : FirstOrder operand
  resultType : FirstOrder result
  reference : Measure operandType.space
  reference' : Measure resultType.space
  /-- The Jacobian at an operand, as code. -/
  factor : {context : Ctx} → {environment : FirstOrderContext context} →
    ChurchValue environment operandType → ChurchValue environment .nnreal
  /-- The Jacobian's reading. -/
  jacobian : operand.denote base → ENNReal
  factor_eval : ∀ {context : Ctx} {environment : FirstOrderContext context}
    (argument : ChurchValue environment operandType) (input : Env base context),
      ENNReal.finite ((factor argument).eval input) = jacobian (argument.eval input)
  jacobianMeasurable : ENNRealMeasurable operandType.space jacobian
  measurable : MeasurableMap operandType.space resultType.space (op.eval base)
  /-- The operation, weighted by its Jacobian, carries one reference to the
  other. -/
  pushes : (reference.withDensity jacobian).map (op.eval base) measurable = reference'

/-- The change of variables of a registered bijection. -/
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

/-- A registered bijection at the bound value has its Jacobian. -/
@[macro_inline] def jacobianLine {operand result : Ty} (op : UnaryOp operand result)
    [line : LineJacobian op] :
    JacobianAnswer environment encode line.operandType line.resultType (.unary op (.var .head))
      (fun _ => line.reference) (fun _ => line.reference') :=
  let bound : ChurchValue (FirstOrderContext.cons line.operandType environment) line.operandType :=
    ⟨.var .head, ⟨_, ValueMeasurable.var _ .head⟩⟩
  .ofChange ⟨bound.evidence.pure, MeasurableMap.comp line.measurable bound.evidence.measurable⟩
    (line.factor bound) fun _ function measurable =>
      (lintegral_congr _ fun value => by rw [line.factor_eval] <;> rfl).trans
        (line.change measurable)

/-- A registered bijection over an answered map multiplies its Jacobian by the
map's. -/
@[macro_inline] def jacobianLineOf {input operand result : Ty} {inputType : FirstOrder input}
    {map : (context, input) ⊢ operand} {reference : α → Measure inputType.space}
    {op : UnaryOp operand result} [line : LineJacobian op]
    (inner : JacobianAnswer environment encode inputType line.operandType map reference
      fun _ => line.reference) :
    JacobianAnswer environment encode inputType line.resultType (.unary op map) reference
      fun _ => line.reference' :=
  .ofChange ⟨inner.pure, MeasurableMap.comp line.measurable inner.valueMeasurable⟩
    ((line.factor ⟨map, ⟨inner.pure, inner.valueMeasurable⟩⟩).mul inner.exhibit)
    fun parameter function measurable => by
      have weighted : ENNRealMeasurable line.operandType.space (fun value =>
          ENNReal.mul (line.jacobian value) (function (op.eval base value))) :=
        ENNRealMeasurable.mul line.jacobianMeasurable (measurable.comp line.measurable)
      refine Eq.trans ?_ ((inner.change inner.pure parameter _ weighted).trans
        (line.change measurable))
      refine lintegral_congr _ fun value => ?_
      rw [ChurchValue.mul_eval_finite, line.factor_eval, ENNReal.mul_comm (line.jacobian _),
        ENNReal.mul_assoc] <;> rfl

/-! ### Registered operations -/

/-- Every real has reals on both sides. -/
private theorem around (value : Carrier) :
    lt (sub value one) value ∧ lt value (add value one) := by
  have below := add_lt_add_left (sub value one) one_positive
  have above := add_lt_add_left value one_positive
  rw [add_zero, sub_add_cancel] at below
  rw [add_zero] at above
  exact ⟨below, above⟩

/-- Every positive real has positive reals on both sides. -/
private theorem aroundPositive {value : Carrier} (positive : lt zero value) :
    ∃ below above, lt zero below ∧ lt zero above ∧ lt below value ∧ lt value above := by
  have below := add_lt_add_left (half value) (half_positive positive)
  rw [add_zero, add_half] at below
  exact ⟨half value, add value one, half_positive positive,
    lt_trans positive (around value).2, below, (around value).2⟩

private theorem positiveConvex {first middle second : Carrier} (firstPositive : lt zero first)
    (_ : lt zero second) (firstMiddle : le first middle) (_ : le middle second) :
    lt zero middle :=
  lt_of_lt_of_le firstPositive firstMiddle

/-- The exponential carries the line onto the positive half-line. -/
noncomputable def expSubstitution : IncreasingSubstitution Set.univ (Ioi zero) where
  function := realFunction .exp
  derivative := realFnSlope .exp
  inverse := realFunction .log
  functionMeasurable := realFunction_measurable .exp
  derivativeMeasurable := realFunction_measurable .exp
  domainConvex := fun _ _ _ _ _ _ _ => trivial
  domainOpen := fun value _ =>
    ⟨sub value one, add value one, trivial, trivial, (around value).1, (around value).2⟩
  rangeExhaustion := Exhaustion.positive
  maps := fun value _ => Problib.Analysis.exp_positive value
  inverseIn := fun _ _ => trivial
  rightInverse := fun value positive => Problib.Analysis.exp_log value positive
  increasing := fun _ _ _ _ ordered => Problib.Analysis.exp_strict ordered
  differentiable := fun _ _ => real_fn_hasDerivative (function := .exp) trivial
  continuous := fun _ _ => realFnSlope_continuous (function := .exp) trivial
  nonnegative := fun value _ => (Problib.Analysis.exp_positive value).1

/-- The logarithm carries the positive half-line onto the line. -/
noncomputable def logSubstitution : IncreasingSubstitution (Ioi zero) Set.univ where
  function := realFunction .log
  derivative := realFnSlope .log
  inverse := realFunction .exp
  functionMeasurable := realFunction_measurable .log
  derivativeMeasurable := Problib.Measure.Real.inverse_measurable
  domainConvex := fun _ _ _ => positiveConvex
  domainOpen := fun _ => aroundPositive
  rangeExhaustion := Exhaustion.line
  maps := fun _ _ => trivial
  inverseIn := fun value _ => Problib.Analysis.exp_positive value
  rightInverse := fun value _ => Problib.Analysis.log_exp value
  increasing := fun first second firstPositive _ ordered =>
    Problib.Analysis.Logarithm.log_strict first second firstPositive ordered
  differentiable := fun _ positive => real_fn_hasDerivative (function := .log) positive
  continuous := fun _ positive => realFnSlope_continuous (function := .log) positive
  nonnegative := fun _ positive => (inverse_of_positive_positive positive).1

/-- The square root is strictly increasing on the positive half-line. -/
private theorem sqrt_strict {first second : Carrier} (firstPositive : lt zero first)
    (ordered : lt first second) :
    lt (realFunction .sqrt first) (realFunction .sqrt second) := by
  refine ⟨Problib.Analysis.sqrt_monotone (NNReal.ofReal_monotone ordered.1), fun back => ?_⟩
  have reversed : NNReal.le (Problib.Analysis.sqrt (NNReal.ofReal second))
      (Problib.Analysis.sqrt (NNReal.ofReal first)) := back
  have squared := NNReal.mul_le_mul reversed reversed
  rw [Problib.Analysis.sqrt_square, Problib.Analysis.sqrt_square] at squared
  change le (NNReal.ofReal second).toReal (NNReal.ofReal first).toReal at squared
  rw [NNReal.toReal_ofReal (lt_trans firstPositive ordered).1,
    NNReal.toReal_ofReal firstPositive.1] at squared
  exact ordered.2 squared

/-- The square root carries the positive half-line onto itself. -/
noncomputable def sqrtSubstitution : IncreasingSubstitution (Ioi zero) (Ioi zero) where
  function := realFunction .sqrt
  derivative := realFnSlope .sqrt
  inverse := fun value => mul value value
  functionMeasurable := realFunction_measurable .sqrt
  derivativeMeasurable := Problib.Measure.Real.inverse_measurable.comp
    (measurable_mul (MeasurableMap.constant _ _ _) (realFunction_measurable .sqrt))
  domainConvex := fun _ _ _ => positiveConvex
  domainOpen := fun _ => aroundPositive
  rangeExhaustion := Exhaustion.positive
  maps := fun value positive => sqrt_ofReal_positive value positive
  inverseIn := fun _ positive => mul_positive positive positive
  rightInverse := fun value positive => by
    have root := Problib.Analysis.sqrt_unique (NNReal.ofReal (mul value value))
      ⟨value, positive.1⟩ (NNReal.ext ((NNReal.toReal_mul _ _).trans
        (NNReal.toReal_ofReal (mul_nonnegative positive.1 positive.1)).symm))
    exact (congrArg NNReal.toReal root).symm
  increasing := fun _ _ firstPositive _ ordered => sqrt_strict firstPositive ordered
  differentiable := fun _ positive => real_fn_hasDerivative (function := .sqrt) positive
  continuous := fun _ positive => realFnSlope_continuous (function := .sqrt) positive
  nonnegative := fun value positive =>
    (inverse_of_positive_positive (mul_positive (by
      show lt zero (selection.ofRat 2)
      rw [← one_add_one]
      exact add_positive one_positive one_positive)
      (sqrt_ofReal_positive value positive))).1

/-- The positive exponential has Jacobian `exp x`. -/
noncomputable instance : LineJacobian UnaryOp.expPositive where
  operandType := .real
  resultType := .positive
  reference := volume
  reference' := positiveLebesgue
  factor argument := ⟨.positiveToNNReal (.expPositive argument.value),
    ⟨argument.evidence.pure, ValueMeasurable.positiveToNNReal
      (ValueMeasurable.expPositive argument.evidence.measurable)⟩⟩
  jacobian value := ENNReal.ofReal (realFnSlope .exp value)
  factor_eval _ _ := finite_positiveToNNReal _
  jacobianMeasurable := Problib.Measure.Real.ofReal_measurable.comp (realFunction_measurable .exp)
  measurable := expPositive_measurable
  pushes := by
    have pushed := expSubstitution.map_withDensity
    rw [Measure.restrict_univ] at pushed
    exact (Measure.comap_map _ positiveEmbedding).symm.trans
      (congrArg (fun measure => measure.comap positiveEmbedding)
        ((Measure.map_comp _ base.expPositive positiveEmbedding.function expPositive_measurable
          positiveEmbedding.measurable).trans pushed))

/-- The logarithm of a positive has Jacobian `1 / y`. -/
noncomputable instance : LineJacobian UnaryOp.logPositive where
  operandType := .positive
  resultType := .real
  reference := positiveLebesgue
  reference' := volume
  factor argument :=
    ⟨.positiveToNNReal (.positiveDiv (.positive ⟨1, by decide⟩) argument.value),
    ⟨_, ValueMeasurable.positiveToNNReal (ValueMeasurable.positiveDiv
      (ValueMeasurable.positive _ _) argument.evidence.measurable)⟩⟩
  jacobian value := ENNReal.ofReal (realFnSlope .log value.val)
  factor_eval _ _ := by
    simp only [ChurchValue.eval, Phrase.eval, BinaryOp.eval, UnaryOp.eval, realFnSlope]
    exact finite_inverse _
  jacobianMeasurable := Problib.Measure.Real.ofReal_measurable.comp
    (Problib.Measure.Real.inverse_measurable.comp positiveToReal_measurable)
  measurable := logPositive_measurable
  pushes := by
    have pushed := logSubstitution.map_withDensity
    rw [Measure.restrict_univ, ← positiveLebesgue_map
      (Problib.Measure.Real.ofReal_measurable.comp logSubstitution.derivativeMeasurable)] at pushed
    exact (Measure.map_comp _ positiveEmbedding.function (realFunction .log)
      positiveEmbedding.measurable (realFunction_measurable .log)).symm.trans pushed

/-- The positive square root has Jacobian `1 / (2 √y)`. -/
noncomputable instance : LineJacobian UnaryOp.positiveSqrt where
  operandType := .positive
  resultType := .positive
  reference := positiveLebesgue
  reference' := positiveLebesgue
  factor argument := ⟨.positiveToNNReal (.positiveDiv (.positive ⟨1, by decide⟩)
      (.positiveMul (.positive ⟨2, by decide⟩) (.positiveSqrt argument.value))),
    ⟨_, ValueMeasurable.positiveToNNReal (ValueMeasurable.positiveDiv
      (ValueMeasurable.positive _ _) (ValueMeasurable.positiveMul (ValueMeasurable.positive _ _)
        (ValueMeasurable.positiveSqrt argument.evidence.measurable)))⟩⟩
  jacobian value := ENNReal.ofReal (realFnSlope .sqrt value.val)
  factor_eval _ _ := by
    simp only [ChurchValue.eval, Phrase.eval, BinaryOp.eval, UnaryOp.eval, realFnSlope]
    exact finite_inverse _
  jacobianMeasurable := Problib.Measure.Real.ofReal_measurable.comp
    (MeasurableMap.comp sqrtSubstitution.derivativeMeasurable positiveToReal_measurable)
  measurable := positiveSqrt_measurable
  pushes := by
    have pushed := sqrtSubstitution.map_withDensity
    rw [← positiveLebesgue_map
      (Problib.Measure.Real.ofReal_measurable.comp sqrtSubstitution.derivativeMeasurable)] at pushed
    exact (Measure.comap_map _ positiveEmbedding).symm.trans
      (congrArg (fun measure => measure.comap positiveEmbedding)
        ((Measure.map_comp _ base.positiveSqrt positiveEmbedding.function positiveSqrt_measurable
          positiveEmbedding.measurable).trans
          ((Measure.map_comp _ positiveEmbedding.function (realFunction .sqrt)
            positiveEmbedding.measurable (realFunction_measurable .sqrt)).symm.trans pushed)))

end RePPL.Ag.Continuous
