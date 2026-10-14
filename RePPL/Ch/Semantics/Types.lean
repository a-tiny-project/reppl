import RePPL.Ch.Semantics.Carrier
import Trust.Claim

set_option autoImplicit false

/-!
# Measurable pure values

The kernel semantics reads a pure source value as a map between first-order
carriers. `ValueMeasurable` asks that map to be measurable, and the lemmas
below discharge it constructor by constructor.
-/

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real

private theorem both {first second : Bool} (left : first = true) (right : second = true) :
    (first && second) = true :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

/-- Measurability is indexed by the actual pure source value, its `Pure`
evidence, and its context. -/
abbrev ValueMeasurable {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (value : context ⊢ ty) (pure : Pure value) : Prop :=
  MeasurableMap environment.space result.space (value.eval base pure)

/-- A unary operation's operand has a measurable carrier. -/
@[trust_claim] theorem _root_.RePPL.Ch.UnaryOp.operand_firstOrder {operand result : Ty} :
    UnaryOp operand result → FirstOrder operand
  | .natToReal => .nat
  | .intervalToReal | .intervalToNNReal => .unitInterval
  | .toNNReal | .realNeg | .expPositive | .toPositive | .natFloor | .log1p | .sin | .cos
  | .atan | .normalCdf | .logNormalCdf => .real
  | .nnrealToReal => .nnreal
  | .positiveToReal | .positiveToNNReal | .positiveSqrt | .logPositive | .lgamma => .positive

/-- A nullary operation's result has a measurable carrier. -/
theorem _root_.RePPL.Ch.NullaryOp.firstOrder {result : Ty} : NullaryOp result → FirstOrder result
  | .positivePi => .positive

/-- A binary operation's left operand has a measurable carrier. -/
@[trust_claim] theorem _root_.RePPL.Ch.BinaryOp.left_firstOrder {left right result : Ty} :
    BinaryOp left right result → FirstOrder left
  | .intervalLt => .unitInterval
  | .realAdd | .realMul | .realSub | .realDiv | .realLt | .realDivPositive => .real
  | .nnrealAdd | .nnrealMul => .nnreal
  | .positiveAdd | .positiveAddNNReal | .positiveMul | .positiveDiv => .positive
  | .natEq | .natAdd | .natSub | .natLt => .nat

/-- A binary operation's right operand has a measurable carrier. -/
@[trust_claim] theorem _root_.RePPL.Ch.BinaryOp.right_firstOrder {left right result : Ty} :
    BinaryOp left right result → FirstOrder right
  | .intervalLt => .unitInterval
  | .realAdd | .realMul | .realSub | .realDiv | .realLt => .real
  | .nnrealAdd | .nnrealMul | .positiveAddNNReal => .nnreal
  | .positiveAdd | .positiveMul | .positiveDiv | .realDivPositive => .positive
  | .natEq | .natAdd | .natSub | .natLt => .nat

namespace ValueMeasurable

/-- Source variables are measurable coordinate projections. -/
@[trust_claim] theorem var {context : Ctx} {ty : Ty} (environment : FirstOrderContext context)
    (boundVar : Var context ty) :
    ValueMeasurable environment (environment.lookup boundVar) (.var boundVar)
      (environment.lookup boundVar).total := by
  induction boundVar with
  | head => exact Space.first_measurable _ _
  | tail boundVar induction =>
      exact MeasurableMap.comp (induction environment.2)
        (Space.second_measurable _ _)

/-- Unit literals are measurable in every first-order context. -/
theorem unit {context : Ctx} (environment : FirstOrderContext context) :
    ValueMeasurable environment .unit .unit rfl :=
  MeasurableMap.constant _ _ ()

/-- Boolean literals are measurable in every first-order context. -/
theorem bool {context : Ctx} (environment : FirstOrderContext context) (value : Bool) :
    ValueMeasurable environment .bool (.bool value) rfl :=
  MeasurableMap.constant _ _ value

/-- Real literals denote exact Dedekind constants. -/
theorem real {context : Ctx} (environment : FirstOrderContext context) (value : Rat) :
    ValueMeasurable environment .real (.real value) rfl :=
  MeasurableMap.constant _ _ (base.realLiteral value)

/-- Atom literals are measurable in every first-order context. -/
theorem atom {context : Ctx} (environment : FirstOrderContext context) (value : String) :
    ValueMeasurable environment .atom (.atom value) rfl :=
  MeasurableMap.constant _ _ value

/-- Natural literals are measurable in every first-order context. -/
theorem nat {context : Ctx} (environment : FirstOrderContext context) (value : Nat) :
    ValueMeasurable environment .nat (.nat value) rfl :=
  MeasurableMap.constant _ _ value

/-- Finite nonnegative literals denote measurable exact constants. -/
theorem nnrat {context : Ctx} (environment : FirstOrderContext context)
    (value : Problib.Probability.NNRat) :
    ValueMeasurable environment .nnreal (.nnrat value) rfl :=
  MeasurableMap.constant _ _ (base.nnrealLiteral value)

/-- Positive literals denote measurable constants of the positive carrier. -/
@[trust_claim] theorem positive {context : Ctx} (environment : FirstOrderContext context) (value : PosRat) :
    ValueMeasurable environment .positive (.positive value) rfl :=
  MeasurableMap.constant _ _ (base.positiveLiteral value)

/-- A nullary operation is a constant, so it is measurable in every
first-order context. -/
@[trust_claim] theorem nullary {context : Ctx} (environment : FirstOrderContext context) {result : Ty}
    (op : NullaryOp result) :
    ValueMeasurable environment op.firstOrder (.nullary op) rfl := by
  cases op
  exact MeasurableMap.constant _ _ base.positivePi

/-- Interval literals denote measurable points of the continuous unit interval. -/
theorem interval {context : Ctx} (environment : FirstOrderContext context)
    (value : IntervalLiteral) :
    ValueMeasurable environment .unitInterval (.interval value) rfl :=
  MeasurableMap.constant _ _ (base.intervalLiteral value)

/-- A literal is a constant, so it is measurable in every first-order context. -/
@[trust_claim] theorem literal {context : Ctx} (environment : FirstOrderContext context) {ty : Ty}
    (form : LiteralForm ty) (value : form.kind.Carrier) :
    ValueMeasurable environment form.kind.firstOrder (.literal form value) rfl :=
  MeasurableMap.constant _ _ (form.kind.denote base value)

/-- Pairing preserves the source-indexed measurable interpretation. -/
@[trust_claim] theorem pair {context : Ctx} {left right : Ty}
    {environment : FirstOrderContext context} {leftType : FirstOrder left}
    {rightType : FirstOrder right} {leftValue : context ⊢ left}
    {rightValue : context ⊢ right} {leftPure : Pure leftValue} {rightPure : Pure rightValue}
    (leftMeasurable : ValueMeasurable environment leftType leftValue leftPure)
    (rightMeasurable : ValueMeasurable environment rightType rightValue rightPure) :
    ValueMeasurable environment (.product leftType rightType) (.pair leftValue rightValue)
      (both leftPure rightPure) :=
  Space.pair_measurable leftMeasurable rightMeasurable

/-- First projection preserves the source-indexed measurable interpretation. -/
theorem fst {context : Ctx} {left right : Ty}
    {environment : FirstOrderContext context} {leftType : FirstOrder left}
    {rightType : FirstOrder right} {value : context ⊢ left × right}
    {pure : Pure value}
    (measurable : ValueMeasurable environment (.product leftType rightType) value pure) :
    ValueMeasurable environment leftType (.fst value)
      (both leftType.total (both rightType.total pure)) :=
  MeasurableMap.comp (Space.first_measurable _ _) measurable

/-- Second projection preserves the source-indexed measurable interpretation. -/
theorem snd {context : Ctx} {left right : Ty}
    {environment : FirstOrderContext context} {leftType : FirstOrder left}
    {rightType : FirstOrder right} {value : context ⊢ left × right}
    {pure : Pure value}
    (measurable : ValueMeasurable environment (.product leftType rightType) value pure) :
    ValueMeasurable environment rightType (.snd value)
      (both leftType.total (both rightType.total pure)) :=
  MeasurableMap.comp (Space.second_measurable _ _) measurable

/-- Branch selection along a measurable Boolean preserves value measurability. -/
@[trust_claim] theorem ite {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {condition : context ⊢ 𝔹} {thenValue elseValue : context ⊢ ty}
    {conditionPure : Pure condition} {thenPure : Pure thenValue} {elsePure : Pure elseValue}
    (conditionMeasurable : ValueMeasurable environment .bool condition conditionPure)
    (thenMeasurable : ValueMeasurable environment result thenValue thenPure)
    (elseMeasurable : ValueMeasurable environment result elseValue elsePure) :
    ValueMeasurable environment result (.ite condition thenValue elseValue)
      (both conditionPure (both thenPure elsePure)) := by
  intro region regionMeasurable
  have trueMeasurable : environment.space.Measurable
      (fun input => condition.eval base conditionPure input = true) :=
    conditionMeasurable (Space.discrete_measurable (Set.singleton true))
  have falseMeasurable : environment.space.Measurable
      (fun input => condition.eval base conditionPure input = false) :=
    conditionMeasurable (Space.discrete_measurable (Set.singleton false))
  have combined := environment.space.union
    (environment.space.inter trueMeasurable (thenMeasurable regionMeasurable))
    (environment.space.inter falseMeasurable (elseMeasurable regionMeasurable))
  have same : Set.preimage ((Val.ite condition thenValue elseValue).eval base
        (both conditionPure (both thenPure elsePure))) region =
      Set.union
        (Set.inter (fun input => condition.eval base conditionPure input = true)
          (Set.preimage (thenValue.eval base thenPure) region))
        (Set.inter (fun input => condition.eval base conditionPure input = false)
          (Set.preimage (elseValue.eval base elsePure) region)) := by
    apply Set.ext
    intro input
    cases equal : condition.eval base conditionPure input <;>
      simp [Phrase.eval, equal, Set.preimage, Set.union, Set.inter]
  rw [same]
  exact combined

/-- Joint interval comparison is measurable, including variable thresholds. -/
@[trust_claim] theorem intervalLt {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ 𝕀} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .unitInterval left leftPure)
    (rightMeasurable : ValueMeasurable environment .unitInterval right rightPure) :
    ValueMeasurable environment .bool (.intervalLt left right) (both leftPure rightPure) :=
  boolIndicator_measurable (Problib.Measure.Real.measurable_lt
    (MeasurableMap.comp unitInclusion_measurable leftMeasurable)
    (MeasurableMap.comp unitInclusion_measurable rightMeasurable))

/-- Real addition is measurable in both operands. -/
@[trust_claim] theorem realAdd {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .real left leftPure)
    (rightMeasurable : ValueMeasurable environment .real right rightPure) :
    ValueMeasurable environment .real (.realAdd left right) (both leftPure rightPure) :=
  Problib.Measure.Real.measurable_add leftMeasurable rightMeasurable

/-- Real multiplication is measurable in both operands. -/
@[trust_claim] theorem realMul {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .real left leftPure)
    (rightMeasurable : ValueMeasurable environment .real right rightPure) :
    ValueMeasurable environment .real (.realMul left right) (both leftPure rightPure) :=
  Problib.Measure.Real.measurable_mul leftMeasurable rightMeasurable

/-- Real subtraction is measurable in both operands. -/
@[trust_claim] theorem realSub {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .real left leftPure)
    (rightMeasurable : ValueMeasurable environment .real right rightPure) :
    ValueMeasurable environment .real (.realSub left right) (both leftPure rightPure) :=
  Problib.Measure.Real.measurable_sub leftMeasurable rightMeasurable

/-- Real division is measurable in both operands, including where the
divisor is zero. `Problib.Measure.Real.measurable_div` is built from
`inverse_measurable`, which is proved for the totalized reciprocal, so the
convention `value / 0 = 0` is the one the measurability is about and not a
case excluded from it. -/
@[trust_claim] theorem realDiv {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .real left leftPure)
    (rightMeasurable : ValueMeasurable environment .real right rightPure) :
    ValueMeasurable environment .real (.realDiv left right) (both leftPure rightPure) :=
  Problib.Measure.Real.measurable_div leftMeasurable rightMeasurable

/-- Embedding a natural into the reals preserves measurability. -/
@[trust_claim] theorem natToReal {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℕ} {pure : Pure child}
    (measurable : ValueMeasurable environment .nat child pure) :
    ValueMeasurable environment .real (.natToReal child) pure :=
  MeasurableMap.comp natToReal_measurable measurable

/-- The natural floor of a real preserves measurability. -/
@[trust_claim] theorem natFloor {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .nat (.natFloor child) pure :=
  MeasurableMap.comp natFloor_measurable measurable

/-- Converting an interval value to a real preserves measurability. -/
@[trust_claim] theorem intervalToReal {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ 𝕀} {pure : Pure child}
    (measurable : ValueMeasurable environment .unitInterval child pure) :
    ValueMeasurable environment .real (.intervalToReal child) pure :=
  MeasurableMap.comp Problib.Measure.Real.unitInclusion_measurable measurable

/-- Real negation is measurable. -/
@[trust_claim] theorem realNeg {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .real (.realNeg child) pure :=
  MeasurableMap.comp Problib.Measure.Real.neg_measurable measurable

/-- The clamp at zero preserves measurability. -/
@[trust_claim] theorem toNNReal {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .nnreal (.toNNReal child) pure :=
  MeasurableMap.comp toNNReal_measurable measurable

/-- The inclusion of nonnegative values into the reals preserves measurability. -/
@[trust_claim] theorem nnrealToReal {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ≥0} {pure : Pure child}
    (measurable : ValueMeasurable environment .nnreal child pure) :
    ValueMeasurable environment .real (.nnrealToReal child) pure :=
  MeasurableMap.comp nnrealToReal_measurable measurable

/-- The inclusion of positive values into the reals preserves measurability. -/
@[trust_claim] theorem positiveToReal {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ>0} {pure : Pure child}
    (measurable : ValueMeasurable environment .positive child pure) :
    ValueMeasurable environment .real (.positiveToReal child) pure :=
  MeasurableMap.comp positiveToReal_measurable measurable

/-- Reading positive values as nonnegative ones preserves measurability. -/
@[trust_claim] theorem positiveToNNReal {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ>0} {pure : Pure child}
    (measurable : ValueMeasurable environment .positive child pure) :
    ValueMeasurable environment .nnreal (.positiveToNNReal child) pure :=
  MeasurableMap.comp positiveToNNReal_measurable measurable

/-- Reading unit-interval values as nonnegative ones preserves measurability. -/
@[trust_claim] theorem intervalToNNReal {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ 𝕀} {pure : Pure child}
    (measurable : ValueMeasurable environment .unitInterval child pure) :
    ValueMeasurable environment .nnreal (.intervalToNNReal child) pure :=
  MeasurableMap.comp intervalToNNReal_measurable measurable

/-- Positive addition is measurable, through the real inclusion. -/
@[trust_claim] theorem positiveAdd {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ>0} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .positive left leftPure)
    (rightMeasurable : ValueMeasurable environment .positive right rightPure) :
    ValueMeasurable environment .positive (.positiveAdd left right) (both leftPure rightPure) :=
  positiveAdd_measurable leftMeasurable rightMeasurable

/-- A positive plus a nonnegative is measurable, through the real inclusions. -/
@[trust_claim] theorem positiveAddNNReal {context : Ctx} {environment : FirstOrderContext context}
    {left : context ⊢ ℝ>0} {right : context ⊢ ℝ≥0} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .positive left leftPure)
    (rightMeasurable : ValueMeasurable environment .nnreal right rightPure) :
    ValueMeasurable environment .positive (.positiveAddNNReal left right)
      (both leftPure rightPure) :=
  positiveAddNNReal_measurable leftMeasurable rightMeasurable

/-- Positive multiplication is measurable, through the real inclusion. -/
@[trust_claim] theorem positiveMul {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ>0} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .positive left leftPure)
    (rightMeasurable : ValueMeasurable environment .positive right rightPure) :
    ValueMeasurable environment .positive (.positiveMul left right) (both leftPure rightPure) :=
  positiveMul_measurable leftMeasurable rightMeasurable

/-- Positive division is measurable, through the real inclusion. -/
@[trust_claim] theorem positiveDiv {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ>0} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .positive left leftPure)
    (rightMeasurable : ValueMeasurable environment .positive right rightPure) :
    ValueMeasurable environment .positive (.positiveDiv left right) (both leftPure rightPure) :=
  positiveDiv_measurable leftMeasurable rightMeasurable

/-- A real divided by a positive is measurable. -/
@[trust_claim] theorem realDivPositive {context : Ctx} {environment : FirstOrderContext context}
    {left : context ⊢ ℝ} {right : context ⊢ ℝ>0}
    {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .real left leftPure)
    (rightMeasurable : ValueMeasurable environment .positive right rightPure) :
    ValueMeasurable environment .real (.realDivPositive left right) (both leftPure rightPure) :=
  realDivPositive_measurable leftMeasurable rightMeasurable

/-- The positive square root preserves measurability. -/
@[trust_claim] theorem positiveSqrt {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ>0} {pure : Pure child}
    (measurable : ValueMeasurable environment .positive child pure) :
    ValueMeasurable environment .positive (.positiveSqrt child) pure :=
  MeasurableMap.comp positiveSqrt_measurable measurable

/-- The positive exponential preserves measurability. -/
@[trust_claim] theorem expPositive {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .positive (.expPositive child) pure :=
  MeasurableMap.comp expPositive_measurable measurable

/-- The logarithm of a positive preserves measurability. -/
theorem logPositive {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ>0} {pure : Pure child}
    (measurable : ValueMeasurable environment .positive child pure) :
    ValueMeasurable environment .real (.logPositive child) pure :=
  MeasurableMap.comp logPositive_measurable measurable

/-- `log Γ` of a positive preserves measurability, through the real inclusion. -/
theorem lgamma {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ>0} {pure : Pure child}
    (measurable : ValueMeasurable environment .positive child pure) :
    ValueMeasurable environment .real (.lgamma child) pure :=
  MeasurableMap.comp lgamma_measurable measurable

/-- `log (1 + x)` preserves measurability. -/
theorem log1p {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .real (.log1p child) pure :=
  MeasurableMap.comp log1p_measurable measurable

theorem sin {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .real (.sin child) pure :=
  MeasurableMap.comp sin_measurable measurable

theorem cos {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .real (.cos child) pure :=
  MeasurableMap.comp cos_measurable measurable

theorem atan {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .real (.atan child) pure :=
  MeasurableMap.comp atan_measurable measurable

theorem normalCdf {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .unitInterval (.normalCdf child) pure :=
  MeasurableMap.comp normalCdf_measurable measurable

theorem logNormalCdf {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment .real (.logNormalCdf child) pure :=
  MeasurableMap.comp logNormalCdf_measurable measurable

/-- The guard preserves measurability: it is measurable into the sum of the
unit and the positive carrier. -/
@[trust_claim] theorem toPositive {context : Ctx} {environment : FirstOrderContext context}
    {child : context ⊢ ℝ} {pure : Pure child}
    (measurable : ValueMeasurable environment .real child pure) :
    ValueMeasurable environment (.sum .unit .positive) (.toPositive child) pure :=
  MeasurableMap.comp toPositive_measurable measurable

/-- Real comparison is measurable, as a Boolean of two measurable reals. The
classical indicator is the same construction `intervalLt` uses, one carrier
up. -/
@[trust_claim] theorem realLt {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .real left leftPure)
    (rightMeasurable : ValueMeasurable environment .real right rightPure) :
    ValueMeasurable environment .bool (.realLt left right) (both leftPure rightPure) :=
  boolIndicator_measurable
    (Problib.Measure.Real.measurable_lt leftMeasurable rightMeasurable)

/-- Nonnegative addition is measurable. It is checked through the embedding
into the extended reals, because that embedding is what the carrier's space is
pulled back along. -/
@[trust_claim] theorem nnrealAdd {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ≥0} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .nnreal left leftPure)
    (rightMeasurable : ValueMeasurable environment .nnreal right rightPure) :
    ValueMeasurable environment .nnreal (.nnrealAdd left right) (both leftPure rightPure) :=
  nnreal_measurable
    (ENNRealMeasurable.add (ennreal_of_nnreal_measurable leftMeasurable)
      (ennreal_of_nnreal_measurable rightMeasurable))

/-- Nonnegative multiplication is measurable, through the same embedding. -/
@[trust_claim] theorem nnrealMul {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℝ≥0} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .nnreal left leftPure)
    (rightMeasurable : ValueMeasurable environment .nnreal right rightPure) :
    ValueMeasurable environment .nnreal (.nnrealMul left right) (both leftPure rightPure) :=
  nnreal_measurable
    (ENNRealMeasurable.mul (ennreal_of_nnreal_measurable leftMeasurable)
      (ennreal_of_nnreal_measurable rightMeasurable))

/-- A unary operation of a measurable operand is measurable, by the lemma of
its row. -/
@[trust_claim] theorem unary {context : Ctx} {environment : FirstOrderContext context}
    {operand result : Ty} {resultType : FirstOrder result} (op : UnaryOp operand result)
    {child : context ⊢ operand} {pure : Pure child}
    (measurable : ValueMeasurable environment op.operand_firstOrder child pure) :
    ValueMeasurable environment resultType (.unary op child) pure := by
  cases op with
  | natToReal => exact natToReal measurable
  | natFloor => exact natFloor measurable
  | intervalToReal => exact intervalToReal measurable
  | toNNReal => exact toNNReal measurable
  | nnrealToReal => exact nnrealToReal measurable
  | positiveToReal => exact positiveToReal measurable
  | positiveToNNReal => exact positiveToNNReal measurable
  | intervalToNNReal => exact intervalToNNReal measurable
  | realNeg => exact realNeg measurable
  | positiveSqrt => exact positiveSqrt measurable
  | expPositive => exact expPositive measurable
  | logPositive => exact logPositive measurable
  | lgamma => exact lgamma measurable
  | log1p => exact log1p measurable
  | sin => exact sin measurable
  | cos => exact cos measurable
  | atan => exact atan measurable
  | normalCdf => exact normalCdf measurable
  | logNormalCdf => exact logNormalCdf measurable
  | toPositive => exact toPositive measurable

/-- Equality of naturals is measurable. An event's preimage is the union, over
the left operand's value, of the inputs where the left operand takes that value
and the comparison lands in the event; both pieces are measurable. -/
@[trust_claim] theorem natEq {context : Ctx} {environment : FirstOrderContext context}
    {left right : context ⊢ ℕ} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .nat left leftPure)
    (rightMeasurable : ValueMeasurable environment .nat right rightPure) :
    ValueMeasurable environment .bool (.natEq left right) (both leftPure rightPure) := by
  intro event _
  have equal : Set.preimage ((Val.natEq left right).eval base (both leftPure rightPure)) event =
      Set.iUnion (fun n => Set.inter (Set.preimage (left.eval base leftPure) fun m => m = n)
        (Set.preimage (right.eval base rightPure) fun m => event (Nat.beq n m))) := by
    apply Set.ext
    intro input
    exact ⟨fun member => ⟨left.eval base leftPure input, rfl, member⟩,
      fun ⟨n, selected, member⟩ => by
        change event (Nat.beq (left.eval base leftPure input) (right.eval base rightPure input))
        rw [selected]
        exact member⟩
  rw [equal]
  exact environment.space.iUnion fun _ =>
    environment.space.inter (leftMeasurable trivial) (rightMeasurable trivial)

/-- A row of two naturals is measurable at any result, by the argument of
`natEq`: an event's preimage is the union, over the left operand's value, of
the inputs where the left operand takes that value and the row lands in the
event. -/
@[trust_claim] theorem natRow {context : Ctx} {environment : FirstOrderContext context}
    {result : Ty} {resultType : FirstOrder result} (op : BinaryOp .nat .nat result)
    {left right : context ⊢ ℕ} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment .nat left leftPure)
    (rightMeasurable : ValueMeasurable environment .nat right rightPure) :
    ValueMeasurable environment resultType (.binary op left right) (both leftPure rightPure) := by
  intro event _
  have equal : Set.preimage ((Phrase.binary op left right).eval base (both leftPure rightPure))
        event =
      Set.iUnion (fun n => Set.inter (Set.preimage (left.eval base leftPure) fun m => m = n)
        (Set.preimage (right.eval base rightPure) fun m => event (op.eval base n m))) := by
    apply Set.ext
    intro input
    exact ⟨fun member => ⟨left.eval base leftPure input, rfl, member⟩,
      fun ⟨n, selected, member⟩ => by
        change event (op.eval base (left.eval base leftPure input) (right.eval base rightPure input))
        rw [selected]
        exact member⟩
  rw [equal]
  exact environment.space.iUnion fun _ =>
    environment.space.inter (leftMeasurable trivial) (rightMeasurable trivial)

/-- A binary operation of measurable operands is measurable, by the lemma of
its row. -/
@[trust_claim] theorem binary {context : Ctx} {environment : FirstOrderContext context}
    {left right result : Ty} {resultType : FirstOrder result} (op : BinaryOp left right result)
    {leftValue : context ⊢ left} {rightValue : context ⊢ right}
    {leftPure : Pure leftValue} {rightPure : Pure rightValue}
    (leftMeasurable : ValueMeasurable environment op.left_firstOrder leftValue leftPure)
    (rightMeasurable : ValueMeasurable environment op.right_firstOrder rightValue rightPure) :
    ValueMeasurable environment resultType (.binary op leftValue rightValue)
      (both leftPure rightPure) := by
  cases op with
  | intervalLt => exact intervalLt leftMeasurable rightMeasurable
  | realAdd => exact realAdd leftMeasurable rightMeasurable
  | realMul => exact realMul leftMeasurable rightMeasurable
  | realSub => exact realSub leftMeasurable rightMeasurable
  | realDiv => exact realDiv leftMeasurable rightMeasurable
  | realLt => exact realLt leftMeasurable rightMeasurable
  | nnrealAdd => exact nnrealAdd leftMeasurable rightMeasurable
  | nnrealMul => exact nnrealMul leftMeasurable rightMeasurable
  | positiveAdd => exact positiveAdd leftMeasurable rightMeasurable
  | positiveAddNNReal => exact positiveAddNNReal leftMeasurable rightMeasurable
  | positiveMul => exact positiveMul leftMeasurable rightMeasurable
  | positiveDiv => exact positiveDiv leftMeasurable rightMeasurable
  | realDivPositive => exact realDivPositive leftMeasurable rightMeasurable
  | natEq => exact natEq leftMeasurable rightMeasurable
  | natAdd => exact natRow .natAdd leftMeasurable rightMeasurable
  | natSub => exact natRow .natSub leftMeasurable rightMeasurable
  | natLt => exact natRow .natLt leftMeasurable rightMeasurable

/-- Left sum injection preserves the source-indexed measurable interpretation. -/
theorem inl {context : Ctx} {left right : Ty}
    {environment : FirstOrderContext context} {leftType : FirstOrder left}
    (rightType : FirstOrder right) {value : context ⊢ left} {pure : Pure value}
    (measurable : ValueMeasurable environment leftType value pure) :
    ValueMeasurable environment (.sum leftType rightType) (.inl value)
      (both leftType.total (both rightType.total pure)) :=
  MeasurableMap.comp (MeasurableMap.inl _ _) measurable

/-- Right sum injection preserves the source-indexed measurable interpretation. -/
theorem inr {context : Ctx} {left right : Ty}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    {rightType : FirstOrder right} {value : context ⊢ right} {pure : Pure value}
    (measurable : ValueMeasurable environment rightType value pure) :
    ValueMeasurable environment (.sum leftType rightType) (.inr value)
      (both leftType.total (both rightType.total pure)) :=
  MeasurableMap.comp (MeasurableMap.inr _ _) measurable

/-- Value sum elimination preserves the branch payload and its captured environment. -/
@[trust_claim] theorem sumCases {context : Ctx} {left right ty : Ty}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {result : FirstOrder ty}
    {scrutinee : context ⊢ left ⊕ right} {first : (context, left) ⊢ ty}
    {second : (context, right) ⊢ ty} {scrutineePure : Pure scrutinee}
    {firstPure : Pure first} {secondPure : Pure second}
    (measurable : ValueMeasurable environment (.sum leftType rightType) scrutinee scrutineePure)
    (firstMeasurable : ValueMeasurable (FirstOrderContext.cons leftType environment) result first firstPure)
    (secondMeasurable : ValueMeasurable (FirstOrderContext.cons rightType environment) result second secondPure) :
    ValueMeasurable environment result (.sumCases scrutinee first second)
      (both scrutineePure (both firstPure secondPure)) := by
  have equal : (Val.sumCases scrutinee first second).eval base
      (both scrutineePure (both firstPure secondPure)) = fun input =>
      Sum.elim (first.eval base firstPure) (second.eval base secondPure)
        (Sum.elim (fun value => Sum.inl (value, input)) (fun value => Sum.inr (value, input))
          (scrutinee.eval base scrutineePure input)) := by
    funext input
    simp only [Phrase.eval]
    cases scrutinee.eval base scrutineePure input <;> rfl
  rw [ValueMeasurable, equal]
  exact MeasurableMap.comp (MeasurableMap.sum_elim firstMeasurable secondMeasurable)
    (MeasurableMap.comp
      (Space.distribute_sum_measurable leftType.space rightType.space environment.space)
      (Space.pair_measurable measurable (MeasurableMap.identity environment.space)))

/-- A tabulated tensor is measurable one coordinate at a time. The product
space is generated by its coordinate readings, and each reading is the body at
a fixed index. -/
@[trust_claim] theorem tabulate {context : Ctx} {shape : Shape} {element : Ty}
    {environment : FirstOrderContext context} {elementType : FirstOrder element}
    {body : (context, Fin shape) ⊢ element} {pure : Pure body}
    (measurable : ValueMeasurable (FirstOrderContext.cons (.index shape) environment)
      elementType body pure) :
    ValueMeasurable environment (.tensor shape elementType) (.tabulate body) pure :=
  Space.pi_measurable fun index =>
    MeasurableMap.comp measurable
      (Space.pair_measurable (MeasurableMap.constant _ _ index)
        (MeasurableMap.identity environment.space))

/-- A finite union of measurable sets is measurable. -/
private theorem fold_union_measurable {α β : Type} (space : Space α) (family : β → Set α)
    (measurable : ∀ value, space.Measurable (family value)) :
    (values : List β) →
      space.Measurable (values.foldr (fun value rest => Set.union (family value) rest) Set.empty)
  | [] => space.empty
  | value :: rest =>
      space.union (measurable value) (fold_union_measurable space family measurable rest)

/-- A point of a finite union lies in one of its listed pieces. -/
private theorem fold_union_iff {α β : Type} (family : β → Set α) (point : α) :
    (values : List β) →
      ((values.foldr (fun value rest => Set.union (family value) rest) Set.empty) point ↔
        ∃ value ∈ values, family value point)
  | [] => ⟨fun empty => empty.elim, fun ⟨_, member, _⟩ => nomatch member⟩
  | value :: rest => by
      constructor
      · rintro (here | there)
        · exact ⟨value, List.Mem.head _, here⟩
        · obtain ⟨inner, member, holds⟩ := (fold_union_iff family point rest).mp there
          exact ⟨inner, List.Mem.tail _ member, holds⟩
      · rintro ⟨inner, member, holds⟩
        cases member with
        | head => exact Or.inl holds
        | tail _ member =>
            exact Or.inr ((fold_union_iff family point rest).mpr ⟨inner, member, holds⟩)

/-- Reading a measurable tensor at a measurable index is measurable. The index
type is finite and discrete, so the preimage splits into one piece per index of
the shape: where the index takes that value, the reading is a coordinate of the
tensor. -/
@[trust_claim] theorem tensorIndex {context : Ctx} {shape : Shape} {element : Ty}
    {environment : FirstOrderContext context} {elementType : FirstOrder element}
    {tensor : context ⊢ element^shape} {index : context ⊢ Fin shape}
    {tensorPure : Pure tensor} {indexPure : Pure index}
    (tensorMeasurable : ValueMeasurable environment (.tensor shape elementType) tensor tensorPure)
    (indexMeasurable : ValueMeasurable environment (.index shape) index indexPure) :
    ValueMeasurable environment elementType (.tensorIndex tensor index)
      (both tensorPure indexPure) := by
  intro region regionMeasurable
  let pieces : Shape.Index shape → Set (Env base context) := fun position =>
    Set.inter (fun input => index.eval base indexPure input = position)
      (Set.preimage (fun input => tensor.eval base tensorPure input position) region)
  have same : Set.preimage
        ((Val.tensorIndex tensor index).eval base (both tensorPure indexPure)) region =
      (Shape.enumerate shape).foldr (fun position rest => Set.union (pieces position) rest)
        Set.empty := by
    apply Set.ext
    intro input
    rw [fold_union_iff pieces input (Shape.enumerate shape)]
    constructor
    · intro member
      exact ⟨index.eval base indexPure input, Shape.mem_enumerate shape _, rfl, member⟩
    · rintro ⟨position, _, selected, member⟩
      show region (tensor.eval base tensorPure input (index.eval base indexPure input))
      rw [selected]
      exact member
  rw [same]
  refine fold_union_measurable environment.space pieces (fun position => ?_) _
  exact environment.space.inter
    (indexMeasurable (Space.discrete_measurable (Set.singleton position)))
    (MeasurableMap.comp (Space.coordinate_measurable _ position) tensorMeasurable
      regionMeasurable)

/-- Any function of two measurable finite indices is measurable. Partition
by the left index, then read the corresponding preimage through the right. -/
@[trust_claim] theorem indexPairMap {α β : Type} {source : Space α} {target : Space β}
    {leftShape rightShape : Shape} {left : α → Shape.Index leftShape}
    {right : α → Shape.Index rightShape}
    (function : Shape.Index leftShape → Shape.Index rightShape → β)
    (leftMeasurable : MeasurableMap source (Space.discrete _) left)
    (rightMeasurable : MeasurableMap source (Space.discrete _) right) :
    MeasurableMap source target (fun input => function (left input) (right input)) := by
  intro region _
  let pieces := fun position => Set.inter (fun input => left input = position)
    (fun input => region (function position (right input)))
  have same : Set.preimage (fun input => function (left input) (right input)) region =
      (Shape.enumerate leftShape).foldr
        (fun position rest => Set.union (pieces position) rest) Set.empty := by
    apply Set.ext
    intro input
    rw [fold_union_iff pieces input (Shape.enumerate leftShape)]
    constructor
    · intro member
      exact ⟨left input, Shape.mem_enumerate leftShape _, rfl, member⟩
    · rintro ⟨position, _, equal, member⟩
      change region (function (left input) (right input))
      rw [equal]
      exact member
  rw [same]
  exact fold_union_measurable source pieces (fun position =>
    source.inter (leftMeasurable (Space.discrete_measurable (Set.singleton position)))
      (rightMeasurable (Space.discrete_measurable (fun index => region (function position index))))) _

/-- Index equality is one map of two finite indices. -/
@[trust_claim] theorem indexEq {context : Ctx} {shape : Shape} {environment : FirstOrderContext context}
    {left right : context ⊢ Fin shape} {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment (.index shape) left leftPure)
    (rightMeasurable : ValueMeasurable environment (.index shape) right rightPure) :
    ValueMeasurable environment .bool (.indexEq left right) (both leftPure rightPure) :=
  indexPairMap (Shape.indexEqual shape) leftMeasurable rightMeasurable

/-- Checked arithmetic is measurable into its nested sum of index spaces. -/
@[trust_claim] theorem indexArith {context : Ctx} {n m : Nat} {environment : FirstOrderContext context}
    (op : IndexArith) {left : context ⊢ Fin [n]} {right : context ⊢ Fin [m]}
    {leftPure : Pure left} {rightPure : Pure right}
    (leftMeasurable : ValueMeasurable environment (.index [n]) left leftPure)
    (rightMeasurable : ValueMeasurable environment (.index [m]) right rightPure) :
    ValueMeasurable environment (.sum (.sum (.index [n]) (.index [n])) (.index [n]))
      (.indexArith op left right) (both leftPure rightPure) :=
  indexPairMap (IndexArith.eval op) leftMeasurable rightMeasurable

/-- A reduction of a measurable numeric tensor is measurable. Each carrier's
reduction is measurable in the tensor's coordinates, and the product space makes
every coordinate reading measurable. -/
@[trust_claim] theorem reduce {context : Ctx} {shape : Shape} {element : Ty}
    {environment : FirstOrderContext context} {elementType : FirstOrder element}
    (op : Reduction) (numeric : Numeric element)
    {tensor : context ⊢ element^shape} {pure : Pure tensor}
    (measurable : ValueMeasurable environment (.tensor shape elementType) tensor pure) :
    ValueMeasurable environment elementType (.reduce op numeric tensor) pure := by
  cases numeric with
  | real =>
      exact realReduce_measurable op fun index =>
        MeasurableMap.comp (Space.coordinate_measurable _ index) measurable
  | nnreal =>
      exact nnrealReduce_measurable op fun index =>
        MeasurableMap.comp (Space.coordinate_measurable _ index) measurable

/-- A measurable nonnegative Church value is an extended-real measurable weight. -/
@[trust_claim] theorem weight {context : Ctx} {environment : FirstOrderContext context}
    {value : context ⊢ ℝ≥0} {pure : Pure value}
    (measurable : ValueMeasurable environment .nnreal value pure) :
    ENNRealMeasurable environment.space
      (fun input => ENNReal.finite (value.eval base pure input)) :=
  ENNRealMeasurable.of_measurableMap
    (MeasurableMap.comp (Space.comap_map ENNReal.finite ennrealBorel) measurable)

end ValueMeasurable

end RePPL.Ch.Semantics
