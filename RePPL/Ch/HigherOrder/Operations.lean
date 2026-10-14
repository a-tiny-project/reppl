import RePPL.Ch.HigherOrder.Atoms
import Problib.QuasiBorel.Measurable.Sum
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

/-- Interpret a binder whose new variable is stored at the environment head. -/
noncomputable def abstractValue {context : Ctx} {argument result : Ty}
    (body : QuasiBorel.Hom (environment (argument :: context)) (space result)) :
    QuasiBorel.Hom (environment context) (space (ty% argument → result)) :=
  QuasiBorel.Space.curry (QuasiBorel.Hom.comp body (QuasiBorel.Space.swap _ _))

/-- Sum elimination shares the captured environment across both alternatives.
The alternatives may land in any space, so values and code share it. -/
noncomputable def sumCases {context : Ctx} {left right : Ty}
    {codomain : QuasiBorel.Space randomSource}
    (scrutinee : QuasiBorel.Hom (environment context) (space (ty% left ⊕ right)))
    (leftBody : QuasiBorel.Hom (environment (left :: context)) codomain)
    (rightBody : QuasiBorel.Hom (environment (right :: context)) codomain) :
    QuasiBorel.Hom (environment context) codomain :=
  QuasiBorel.Hom.comp (QuasiBorel.Space.uncurry (QuasiBorel.Space.copair (QuasiBorel.Space.curry leftBody) (QuasiBorel.Space.curry rightBody)))
    (QuasiBorel.Space.pair scrutinee (QuasiBorel.Hom.identity _))

@[simp, trust_claim] theorem sumCases_apply {context : Ctx} {left right : Ty}
    {codomain : QuasiBorel.Space randomSource}
    (scrutinee : QuasiBorel.Hom (environment context) (space (ty% left ⊕ right)))
    (leftBody : QuasiBorel.Hom (environment (left :: context)) codomain)
    (rightBody : QuasiBorel.Hom (environment (right :: context)) codomain)
    (input : (environment context).Carrier) :
    sumCases scrutinee leftBody rightBody input =
      match scrutinee input with
      | .inl value => leftBody (value, input)
      | .inr value => rightBody (value, input) := by
  simp only [sumCases, QuasiBorel.Space.uncurry, QuasiBorel.Hom.comp,
    QuasiBorel.Space.pair, QuasiBorel.Space.evaluate, QuasiBorel.Space.copair,
    QuasiBorel.Space.first, QuasiBorel.Space.second, QuasiBorel.Space.curry,
    QuasiBorel.Hom.identity]
  cases scrutinee input <;> rfl

/-- A measurable Boolean selects between arbitrary higher-order QBS values. -/
noncomputable def choose {context : Ctx} {result : Ty}
    (condition : QuasiBorel.Hom (environment context) (space (ty% 𝔹)))
    (thenBranch elseBranch : QuasiBorel.Hom (environment context) (space result)) :
    QuasiBorel.Hom (environment context) (space result) where
  toFun := fun input => match condition input with
    | true => thenBranch input
    | false => elseBranch input
  map_random := by
    intro random accepted
    let index : Bool → Nat := fun value => match value with | true => 0 | false => 1
    have partition : randomSource.Partition (fun seed => index (condition (random seed))) := by
      intro branch
      exact condition.map_random accepted (Measure.Space.discrete_measurable (fun value => index value = branch))
    have branches : ∀ branch : Nat, (space result).Random
        (fun seed => if branch = 0 then thenBranch (random seed) else elseBranch (random seed)) := by
      intro branch
      by_cases zero : branch = 0
      · simpa only [zero, ite_eq_left] using thenBranch.map_random accepted
      · simpa only [zero, ite_false] using elseBranch.map_random accepted
    have combined := (space result).piecewise partition branches
    have same : (fun seed => match condition (random seed) with
        | true => thenBranch (random seed) | false => elseBranch (random seed)) =
        (fun seed => if index (condition (random seed)) = 0 then
          thenBranch (random seed) else elseBranch (random seed)) := by
      funext seed
      cases condition (random seed) <;> rfl
    rw [same]
    exact combined

/-- The actual continuous interval comparison is jointly measurable. -/
noncomputable def intervalLt :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% 𝕀)) (space (ty% 𝕀))) (space (ty% 𝔹)) where
  toFun := fun pair => Semantics.base.intervalLt pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.boolIndicator_measurable (Measure.Real.measurable_lt
      (Measure.MeasurableMap.comp Measure.Real.unitInclusion_measurable accepted.1)
      (Measure.MeasurableMap.comp Measure.Real.unitInclusion_measurable accepted.2))

/-! ### Real arithmetic

Each operation is a morphism out of the product space, exactly as `intervalLt`
is. `map_random` receives the two coordinate readings of an accepted random
element and hands them to the Problib measurability theorem for that
operation, so nothing here reproves anything about the reals.
-/

/-- Real addition is a jointly measurable binary morphism. -/
@[trust_claim] noncomputable def realAdd :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ)) (space (ty% ℝ))) (space (ty% ℝ)) where
  toFun := fun pair => Semantics.base.realAdd pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.Real.measurable_add accepted.1 accepted.2

/-- Real multiplication is a jointly measurable binary morphism. -/
@[trust_claim] noncomputable def realMul :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ)) (space (ty% ℝ))) (space (ty% ℝ)) where
  toFun := fun pair => Semantics.base.realMul pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.Real.measurable_mul accepted.1 accepted.2

/-- Real subtraction is a jointly measurable binary morphism. -/
@[trust_claim] noncomputable def realSub :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ)) (space (ty% ℝ))) (space (ty% ℝ)) where
  toFun := fun pair => Semantics.base.realSub pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.Real.measurable_sub accepted.1 accepted.2

/-- Real division is a jointly measurable binary morphism, at a zero divisor
as much as anywhere else. -/
@[trust_claim] noncomputable def realDiv :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ)) (space (ty% ℝ))) (space (ty% ℝ)) where
  toFun := fun pair => Semantics.base.realDiv pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.Real.measurable_div accepted.1 accepted.2

/-- Embedding a natural is a measurable deterministic morphism. -/
@[trust_claim] noncomputable def natToReal : QuasiBorel.Hom (space (ty% ℕ)) (space (ty% ℝ)) where
  toFun := Semantics.base.natToReal
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.natToReal_measurable accepted

/-- The natural floor of a real is a measurable deterministic morphism. -/
@[trust_claim] noncomputable def natFloor : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% ℕ)) where
  toFun := Semantics.base.natFloor
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.natFloor_measurable accepted

/-- Forgetting the interval bound is a measurable deterministic morphism. -/
@[trust_claim] noncomputable def intervalToReal : QuasiBorel.Hom (space (ty% 𝕀)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.intervalToReal value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Measure.Real.unitInclusion_measurable accepted

/-- Real negation is a measurable unary morphism. -/
@[trust_claim] noncomputable def realNeg : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.realNeg value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Measure.Real.neg_measurable accepted

/-- The clamp at zero is a measurable unary morphism into the nonnegative reals. -/
@[trust_claim] noncomputable def toNNReal : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% ℝ≥0)) where
  toFun := fun value => Semantics.base.toNNReal value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.toNNReal_measurable accepted

/-- The inclusion of nonnegative values is a measurable unary morphism into the reals. -/
@[trust_claim] noncomputable def nnrealToReal : QuasiBorel.Hom (space (ty% ℝ≥0)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.nnrealToReal value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.nnrealToReal_measurable accepted

/-- The inclusion of positive values is a measurable unary morphism into the reals. -/
@[trust_claim] noncomputable def positiveToReal : QuasiBorel.Hom (space (ty% ℝ>0)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.positiveToReal value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.positiveToReal_measurable accepted

/-- Reading positive values as nonnegative ones is a measurable unary morphism. -/
@[trust_claim] noncomputable def positiveToNNReal : QuasiBorel.Hom (space (ty% ℝ>0)) (space (ty% ℝ≥0)) where
  toFun := fun value => Semantics.base.positiveToNNReal value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.positiveToNNReal_measurable accepted

/-- Reading unit-interval values as nonnegative ones is a measurable unary
morphism. -/
@[trust_claim] noncomputable def intervalToNNReal : QuasiBorel.Hom (space (ty% 𝕀)) (space (ty% ℝ≥0)) where
  toFun := fun value => Semantics.base.intervalToNNReal value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.intervalToNNReal_measurable accepted

/-- Positive addition is a jointly measurable binary morphism. -/
noncomputable def positiveAdd :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ>0)) (space (ty% ℝ>0))) (space (ty% ℝ>0)) where
  toFun := fun pair => Semantics.base.positiveAdd pair.1 pair.2
  map_random := by
    intro random accepted
    exact Semantics.positiveAdd_measurable accepted.1 accepted.2

/-- A positive plus a nonnegative is a jointly measurable binary morphism. -/
noncomputable def positiveAddNNReal :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ>0)) (space (ty% ℝ≥0)))
      (space (ty% ℝ>0)) where
  toFun := fun pair => Semantics.base.positiveAddNNReal pair.1 pair.2
  map_random := by
    intro random accepted
    exact Semantics.positiveAddNNReal_measurable accepted.1 accepted.2

/-- Positive multiplication is a jointly measurable binary morphism. -/
noncomputable def positiveMul :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ>0)) (space (ty% ℝ>0))) (space (ty% ℝ>0)) where
  toFun := fun pair => Semantics.base.positiveMul pair.1 pair.2
  map_random := by
    intro random accepted
    exact Semantics.positiveMul_measurable accepted.1 accepted.2

/-- Positive division is a jointly measurable binary morphism. -/
noncomputable def positiveDiv :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ>0)) (space (ty% ℝ>0))) (space (ty% ℝ>0)) where
  toFun := fun pair => Semantics.base.positiveDiv pair.1 pair.2
  map_random := by
    intro random accepted
    exact Semantics.positiveDiv_measurable accepted.1 accepted.2

/-- A real divided by a positive is a jointly measurable binary morphism. -/
noncomputable def realDivPositive :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ)) (space (ty% ℝ>0))) (space (ty% ℝ)) where
  toFun := fun pair => Semantics.base.realDivPositive pair.1 pair.2
  map_random := by
    intro random accepted
    exact Semantics.realDivPositive_measurable accepted.1 accepted.2

/-- The positive square root is a measurable unary morphism. -/
noncomputable def positiveSqrt : QuasiBorel.Hom (space (ty% ℝ>0)) (space (ty% ℝ>0)) where
  toFun := fun value => Semantics.base.positiveSqrt value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.positiveSqrt_measurable accepted

/-- The positive exponential is a measurable unary morphism. -/
noncomputable def expPositive : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% ℝ>0)) where
  toFun := fun value => Semantics.base.expPositive value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.expPositive_measurable accepted

/-- The logarithm of a positive is a measurable unary morphism. -/
noncomputable def logPositive : QuasiBorel.Hom (space (ty% ℝ>0)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.logPositive value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.logPositive_measurable accepted

/-- `log Γ` of a positive is a measurable unary morphism. -/
noncomputable def lgamma : QuasiBorel.Hom (space (ty% ℝ>0)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.lgamma value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.lgamma_measurable accepted

/-- `log (1 + x)` is a measurable unary morphism. -/
noncomputable def log1p : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.log1p value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.log1p_measurable accepted

/-- The sine is a measurable unary morphism. -/
noncomputable def sin : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.sin value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.sin_measurable accepted

/-- The cosine is a measurable unary morphism. -/
noncomputable def cos : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.cos value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.cos_measurable accepted

/-- The arctangent is a measurable unary morphism. -/
noncomputable def atan : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.atan value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.atan_measurable accepted

/-- Φ is a measurable unary morphism into the unit interval. -/
noncomputable def normalCdf : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% 𝕀)) where
  toFun := fun value => Semantics.base.normalCdf value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.normalCdf_measurable accepted

/-- `log Φ` is a measurable unary morphism. -/
noncomputable def logNormalCdf : QuasiBorel.Hom (space (ty% ℝ)) (space (ty% ℝ)) where
  toFun := fun value => Semantics.base.logNormalCdf value
  map_random := by
    intro random accepted
    exact Measure.MeasurableMap.comp Semantics.logNormalCdf_measurable accepted

/-- The guard is a measurable unary morphism into the sum of the unit and the
positive reals: a measurable map into the measurable sum is a random element of
the quasi-Borel sum. -/
noncomputable def toPositive :
    QuasiBorel.Hom (space (ty% ℝ)) (space (.sum .unit .positive)) where
  toFun := fun value => Semantics.base.toPositive value
  map_random := by
    intro random accepted
    exact QuasiBorel.SumRandom.of_measurable
      (Measure.MeasurableMap.comp Semantics.toPositive_measurable accepted)

/-- One coordinate of a random tensor is a random value. The index is a
constant, so this is evaluation at a fixed point. -/
private theorem coordinate_random {shape : Shape} {element : Ty}
    {random : Measure.Real.Carrier → (space (ty% element^shape)).Carrier}
    (accepted : (space (ty% element^shape)).Random random) (index : Shape.Index shape) :
    (space element).Random fun seed => random seed index :=
  accepted (randomPair := fun seed => (seed, index))
    ⟨randomSource.identity, (atomic (.index shape)).constant index⟩

/-- A reduction of a numeric tensor is a morphism: each coordinate of a random
tensor is measurable, and every reduction is measurable in its coordinates. -/
@[trust_claim] noncomputable def reduce (shape : Shape) (op : Reduction) :
    {element : Ty} → Numeric element →
      QuasiBorel.Hom (space (ty% element^shape)) (space element)
  | _, .real => {
      toFun := fun tensor => Semantics.base.realReduce op fun index => tensor index
      map_random := fun accepted =>
        Semantics.realReduce_measurable op (coordinate_random accepted) }
  | _, .nnreal => {
      toFun := fun tensor => Semantics.base.nnrealReduce op fun index => tensor index
      map_random := fun accepted =>
        Semantics.nnrealReduce_measurable op (coordinate_random accepted) }

/-- Real comparison is a jointly measurable morphism into the Booleans. -/
@[trust_claim] noncomputable def realLt :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ)) (space (ty% ℝ))) (space (ty% 𝔹)) where
  toFun := fun pair => Semantics.base.realLt pair.1 pair.2
  map_random := by
    intro random accepted
    exact Measure.boolIndicator_measurable
      (Measure.Real.measurable_lt accepted.1 accepted.2)

/-- Nonnegative addition is a jointly measurable binary morphism. -/
@[trust_claim] noncomputable def nnrealAdd :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ≥0)) (space (ty% ℝ≥0)))
      (space (ty% ℝ≥0)) where
  toFun := fun pair => Semantics.base.nnrealAdd pair.1 pair.2
  map_random := by
    intro random accepted
    exact Semantics.nnreal_measurable
      (Measure.ENNRealMeasurable.add (Semantics.ennreal_of_nnreal_measurable accepted.1)
        (Semantics.ennreal_of_nnreal_measurable accepted.2))

/-- Nonnegative multiplication is a jointly measurable binary morphism. -/
@[trust_claim] noncomputable def nnrealMul :
    QuasiBorel.Hom (QuasiBorel.Space.product (space (ty% ℝ≥0)) (space (ty% ℝ≥0)))
      (space (ty% ℝ≥0)) where
  toFun := fun pair => Semantics.base.nnrealMul pair.1 pair.2
  map_random := by
    intro random accepted
    exact Semantics.nnreal_measurable
      (Measure.ENNRealMeasurable.mul (Semantics.ennreal_of_nnreal_measurable accepted.1)
        (Semantics.ennreal_of_nnreal_measurable accepted.2))

/-! ### One table per operation family

A phrase induction hands an operation to one of these tables, so a proof that
needs nothing about an operation but its morphism has one arm per family. -/

/-- A unary operation's morphism. -/
@[trust_claim] noncomputable def unaryValue :
    {operand result : Ty} → UnaryOp operand result →
    QuasiBorel.Hom (space operand) (space result)
  | _, _, .natToReal => natToReal
  | _, _, .natFloor => natFloor
  | _, _, .intervalToReal => intervalToReal
  | _, _, .toNNReal => toNNReal
  | _, _, .nnrealToReal => nnrealToReal
  | _, _, .positiveToReal => positiveToReal
  | _, _, .positiveToNNReal => positiveToNNReal
  | _, _, .intervalToNNReal => intervalToNNReal
  | _, _, .realNeg => realNeg
  | _, _, .positiveSqrt => positiveSqrt
  | _, _, .expPositive => expPositive
  | _, _, .logPositive => logPositive
  | _, _, .lgamma => lgamma
  | _, _, .log1p => log1p
  | _, _, .sin => sin
  | _, _, .cos => cos
  | _, _, .atan => atan
  | _, _, .normalCdf => normalCdf
  | _, _, .logNormalCdf => logNormalCdf
  | _, _, .toPositive => toPositive

/-- A binary operation's morphism, on the pair of its operands. -/
@[trust_claim] noncomputable def binaryValue :
    {left right result : Ty} → BinaryOp left right result →
    QuasiBorel.Hom (QuasiBorel.Space.product (space left) (space right)) (space result)
  | _, _, _, .intervalLt => intervalLt
  | _, _, _, .realAdd => realAdd
  | _, _, _, .realMul => realMul
  | _, _, _, .realSub => realSub
  | _, _, _, .realDiv => realDiv
  | _, _, _, .realLt => realLt
  | _, _, _, .nnrealAdd => nnrealAdd
  | _, _, _, .nnrealMul => nnrealMul
  | _, _, _, .positiveAdd => positiveAdd
  | _, _, _, .positiveAddNNReal => positiveAddNNReal
  | _, _, _, .positiveMul => positiveMul
  | _, _, _, .positiveDiv => positiveDiv
  | _, _, _, .realDivPositive => realDivPositive
  | _, _, _, .natEq => natEq
  | _, _, _, .natAdd => natAdd
  | _, _, _, .natSub => natSub
  | _, _, _, .natLt => natLt

/-- A constant's point. -/
@[trust_claim] noncomputable def nullaryValue :
    {result : Ty} → NullaryOp result → (space result).Carrier
  | _, .positivePi => Semantics.base.positivePi

end RePPL.Ch.HigherOrder
