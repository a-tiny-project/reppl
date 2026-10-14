import RePPL.Ch.Semantics.Marginal
import Problib.Measure.Integral.Real
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Laws of the tensor reduction under the continuous base.

A Monte Carlo estimate is a sum over the entries of a vectorized sampler's
output, scaled by the reciprocal of their number. The expectation of that sum
is the sum of the entries' expectations, and the coordinate marginal of
`Marginal.lean` says each entry's expectation is the body's law at that entry's
argument. The two together are the unbiasedness of the estimate, stated here
once for the nonnegative sum as an extended-real integral and once for the
real sum as a certified signed integral.

Both are proved by recursion on the enumeration the reduction folds over. Each
step is one application of the coordinate marginal and one of linearity:
`lintegral_add` for the nonnegative sum, and `HasRealIntegral.add` for the real
sum, whose positive and negative parts move along the marginal unchanged.

Two distinct entries are independent. The product of a reading of each has
the product of their signed integrals as its signed integral, which is what the
variance of a Monte Carlo mean needs for its cross terms. Its positive part
pairs like signs and its negative part pairs unlike ones, and the pair marginal
integrates each pairing as a product of masses.

A maximum or a minimum has no expectation law of this kind. What they carry is
monotonicity: raising every entry cannot lower the result. It holds for any
comparison that is a total order's strict part, which is how both carriers
compare, so it is proved once and read at each.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction

namespace GradedKernel

variable {carrier result : Type} {source : Space carrier} {target : Space result}

/-- The unit of the nonnegative sum is the extended-real zero. -/
private theorem finite_zero : ENNReal.finite (base.nnrealLiteral 0) = ENNReal.zero :=
  congrArg ENNReal.finite NNReal.ofRat_zero

/-- A suffix of the nonnegative sum integrates to the sum of the coordinate
integrals over that suffix. -/
private theorem lintegral_product_nnreal_fold (shape : Shape)
    (family : Shape.Index shape → GradedKernel source target .prob) (input : carrier)
    (function : result → NNReal)
    (functionMeasurable : ENNRealMeasurable target fun value => ENNReal.finite (function value)) :
    (indices : List (Shape.Index shape)) →
      lintegral ((product shape family).kernel input) (fun table => ENNReal.finite
          (indices.foldr (fun index total => base.nnrealAdd (function (table index)) total)
            (base.nnrealLiteral 0))) =
        indices.foldr (fun index total => ENNReal.add
          (lintegral ((family index).kernel input) fun value => ENNReal.finite (function value))
          total) (ENNReal.finite (base.nnrealLiteral 0))
  | [] => by
      change lintegral _ (fun _ => ENNReal.finite (base.nnrealLiteral 0)) = _
      rw [lintegral_const, ((product shape family).probability rfl input).univ_eq_one,
        ENNReal.mul_one]
      rfl
  | index :: rest => by
      have valueMeasurable : MeasurableMap target (Space.comap ENNReal.finite ennrealBorel)
          function :=
        nnreal_measurable functionMeasurable
      have coordinateMeasurable : ∀ other : Shape.Index shape,
          MeasurableMap (Space.pi fun _ : Shape.Index shape => target)
            (Space.comap ENNReal.finite ennrealBorel) fun table => function (table other) :=
        fun other => MeasurableMap.comp valueMeasurable
          (Space.coordinate_measurable (fun _ : Shape.Index shape => target) other)
      have restMeasurable : MeasurableMap (Space.pi fun _ : Shape.Index shape => target)
          (Space.comap ENNReal.finite ennrealBorel) fun table =>
            rest.foldr (fun index total => base.nnrealAdd (function (table index)) total)
              (base.nnrealLiteral 0) := fold_list_measurable
        (step := base.nnrealAdd)
        (fun left right => nnreal_measurable
          (ENNRealMeasurable.add (ennreal_of_nnreal_measurable left)
            (ennreal_of_nnreal_measurable right)))
        coordinateMeasurable (MeasurableMap.constant _ _ (base.nnrealLiteral 0)) rest
      change lintegral _ (fun table : Shape.Index shape → result =>
        ENNReal.add (ENNReal.finite (function (table index)))
        (ENNReal.finite (rest.foldr (fun index total => base.nnrealAdd (function (table index))
          total) (base.nnrealLiteral 0)))) = _
      rw [lintegral_add _ (ennreal_of_nnreal_measurable (coordinateMeasurable index))
          (ennreal_of_nnreal_measurable restMeasurable),
        lintegral_product_coordinate shape family index input _ functionMeasurable,
        lintegral_product_nnreal_fold shape family input function functionMeasurable rest]
      rfl

/-- The expectation of a nonnegative sum over a probability product is the sum
of the factors' expectations. -/
@[trust_claim] theorem lintegral_product_nnreal_sum (shape : Shape)
    (family : Shape.Index shape → GradedKernel source target .prob) (input : carrier)
    (function : result → NNReal)
    (functionMeasurable : ENNRealMeasurable target fun value => ENNReal.finite (function value)) :
    lintegral ((product shape family).kernel input) (fun table => ENNReal.finite
        (base.nnrealReduce .sum fun index => function (table index))) =
      Shape.fold ENNReal.add ENNReal.zero fun index =>
        lintegral ((family index).kernel input) fun value => ENNReal.finite (function value) := by
  have folded := lintegral_product_nnreal_fold shape family input function functionMeasurable
    (Shape.enumerate shape)
  rw [finite_zero] at folded
  exact folded

/-- A signed integral of one entry's factor is a signed integral of that entry
over the product. The positive and negative parts move along the coordinate,
and the coordinate marginal keeps both of their masses. -/
@[trust_claim] theorem hasRealIntegral_product_coordinate (shape : Shape)
    (family : Shape.Index shape → GradedKernel source target .prob) (index : Shape.Index shape)
    (input : carrier) {function : result → Carrier} {value : Carrier}
    (integral : HasRealIntegral ((family index).kernel input) function value) :
    HasRealIntegral ((product shape family).kernel input)
      (fun table => function (table index)) value := by
  obtain ⟨parts, same⟩ := integral
  refine ⟨{ positive := fun table => parts.positive (table index)
            negative := fun table => parts.negative (table index)
            positive_measurable := ENNRealMeasurable.comp
              (map := fun value => ENNReal.finite (parts.positive value)) parts.positive_measurable
              (Space.coordinate_measurable (fun _ : Shape.Index shape => target) index)
            negative_measurable := ENNRealMeasurable.comp
              (map := fun value => ENNReal.finite (parts.negative value)) parts.negative_measurable
              (Space.coordinate_measurable (fun _ : Shape.Index shape => target) index)
            decomposition := fun table => parts.decomposition (table index)
            positiveMass := parts.positiveMass
            negativeMass := parts.negativeMass
            positive_integral :=
              (lintegral_product_coordinate shape family index input _
                parts.positive_measurable).trans parts.positive_integral
            negative_integral :=
              (lintegral_product_coordinate shape family index input _
                parts.negative_measurable).trans parts.negative_integral }, same⟩

/-- A suffix of the real sum has the sum of the coordinate integrals over that
suffix as its signed integral. -/
private theorem hasRealIntegral_product_real_fold (shape : Shape)
    (family : Shape.Index shape → GradedKernel source target .prob) (input : carrier)
    {function : result → Carrier} {values : Shape.Index shape → Carrier}
    (integrals : ∀ index, HasRealIntegral ((family index).kernel input) function (values index)) :
    (indices : List (Shape.Index shape)) →
      HasRealIntegral ((product shape family).kernel input)
        (fun table => indices.foldr (fun index total => base.realAdd (function (table index)) total)
          (base.realLiteral 0))
        (indices.foldr (fun index total => base.realAdd (values index) total) (base.realLiteral 0))
  | [] =>
      ⟨IntegralParts.const ((product shape family).probability rfl input) (base.realLiteral 0),
        IntegralParts.const_value _ _⟩
  | index :: rest =>
      HasRealIntegral.add
        (hasRealIntegral_product_coordinate shape family index input (integrals index))
        (hasRealIntegral_product_real_fold shape family input integrals rest)

/-- The signed expectation of a real sum over a probability product is the sum
of the factors' signed expectations. -/
@[trust_claim] theorem hasRealIntegral_product_real_sum (shape : Shape)
    (family : Shape.Index shape → GradedKernel source target .prob) (input : carrier)
    {function : result → Carrier} {values : Shape.Index shape → Carrier}
    (integrals : ∀ index, HasRealIntegral ((family index).kernel input) function (values index)) :
    HasRealIntegral ((product shape family).kernel input)
      (fun table => base.realReduce .sum fun index => function (table index))
      (base.realReduce .sum values) :=
  hasRealIntegral_product_real_fold shape family input integrals (Shape.enumerate shape)

/-- A product of two differences, expanded into like and unlike signs. -/
private theorem mul_sub_sub (a b c d : Carrier) :
    base.realMul (Dedekind.sub a b) (Dedekind.sub c d) =
      Dedekind.sub (Dedekind.add (base.realMul a c) (base.realMul b d))
        (Dedekind.add (base.realMul a d) (base.realMul b c)) := by
  change Dedekind.mul (Dedekind.sub a b) (Dedekind.sub c d) =
    Dedekind.sub (Dedekind.add (Dedekind.mul a c) (Dedekind.mul b d))
      (Dedekind.add (Dedekind.mul a d) (Dedekind.mul b c))
  have negate : ∀ x y : Carrier, Dedekind.neg (Dedekind.add x y) =
      Dedekind.add (Dedekind.neg x) (Dedekind.neg y) :=
    fun x y => Dedekind.additive.group.neg_add_distrib x y
  have mulNeg : ∀ x y : Carrier, Dedekind.mul x (Dedekind.neg y) =
      Dedekind.neg (Dedekind.mul x y) :=
    fun x y => Dedekind.multiplicativeSelection.ring.mul_neg x y
  have negMul : ∀ x y : Carrier, Dedekind.mul (Dedekind.neg x) y =
      Dedekind.neg (Dedekind.mul x y) := fun x y => by
    rw [Dedekind.mul_comm, mulNeg, Dedekind.mul_comm]
  have addMul : ∀ x y z : Carrier, Dedekind.mul (Dedekind.add x y) z =
      Dedekind.add (Dedekind.mul x z) (Dedekind.mul y z) := fun x y z => by
    rw [Dedekind.mul_comm, Dedekind.mul_add, Dedekind.mul_comm z x, Dedekind.mul_comm z y]
  simp only [Dedekind.sub_eq_add_neg, Dedekind.mul_add, addMul, mulNeg, negMul, Dedekind.neg_neg,
    negate, Dedekind.mul_comm b c]
  simp only [Dedekind.add_assoc, Dedekind.add_comm, Dedekind.add_left_comm]


/-- One reading of each of two distinct entries, both nonnegative, multiply
their expectations: the pair marginal reads the entries independently, and each
inner integral is a constant times the other factor's mass. -/
private theorem lintegral_product_pair_mass (shape : Shape)
    (family : Shape.Index shape → GradedKernel source target .prob)
    {first second : Shape.Index shape} (distinct : first ≠ second) (input : carrier)
    {left right : result → NNReal} {leftMass rightMass : NNReal}
    (leftMeasurable : ENNRealMeasurable target fun value => ENNReal.finite (left value))
    (rightMeasurable : ENNRealMeasurable target fun value => ENNReal.finite (right value))
    (leftIntegral : lintegral ((family first).kernel input)
      (fun value => ENNReal.finite (left value)) = ENNReal.finite leftMass)
    (rightIntegral : lintegral ((family second).kernel input)
      (fun value => ENNReal.finite (right value)) = ENNReal.finite rightMass) :
    lintegral ((product shape family).kernel input)
        (fun table => ENNReal.finite (NNReal.mul (left (table first)) (right (table second)))) =
      ENNReal.finite (NNReal.mul leftMass rightMass) := by
  have joint : ENNRealMeasurable (Space.product target target) fun pair : result × result =>
      ENNReal.mul (ENNReal.finite (left pair.1)) (ENNReal.finite (right pair.2)) :=
    (ENNRealMeasurable.comp (map := fun value => ENNReal.finite (left value)) leftMeasurable
      (Space.first_measurable _ _)).mul
    (ENNRealMeasurable.comp (map := fun value => ENNReal.finite (right value)) rightMeasurable
      (Space.second_measurable _ _))
  change lintegral _ (fun table : Shape.Index shape → result =>
    (fun pair : result × result =>
      ENNReal.mul (ENNReal.finite (left pair.1)) (ENNReal.finite (right pair.2)))
      (table first, table second)) = _
  rw [lintegral_product_pair shape family first second distinct input _ joint]
  have inner : ∀ value, lintegral ((family second).kernel input) (fun other =>
      ENNReal.mul (ENNReal.finite (left value)) (ENNReal.finite (right other))) =
      ENNReal.mul (ENNReal.finite rightMass) (ENNReal.finite (left value)) := fun value => by
    rw [lintegral_smul _ _ rightMeasurable, rightIntegral, ENNReal.mul_comm]
  refine (lintegral_congr _ inner).trans ?_
  rw [lintegral_smul _ _ leftMeasurable, leftIntegral, ENNReal.mul_comm]
  rfl

/-- Two distinct entries of a probability product are independent, so the
product of a reading of each has the product of their signed integrals as its
signed integral. The positive part pairs like signs and the negative part pairs
unlike ones, and each pairing integrates by the pair marginal. -/
@[trust_claim] theorem hasRealIntegral_product_pair_mul (shape : Shape)
    (family : Shape.Index shape → GradedKernel source target .prob)
    {first second : Shape.Index shape} (distinct : first ≠ second) (input : carrier)
    {left right : result → Carrier} {leftValue rightValue : Carrier}
    (leftIntegral : HasRealIntegral ((family first).kernel input) left leftValue)
    (rightIntegral : HasRealIntegral ((family second).kernel input) right rightValue) :
    HasRealIntegral ((product shape family).kernel input)
      (fun table => base.realMul (left (table first)) (right (table second)))
      (base.realMul leftValue rightValue) := by
  obtain ⟨leftParts, leftSame⟩ := leftIntegral
  obtain ⟨rightParts, rightSame⟩ := rightIntegral
  have reading : ∀ {parts : result → NNReal} (index : Shape.Index shape),
      ENNRealMeasurable target (fun value => ENNReal.finite (parts value)) →
      ENNRealMeasurable (Space.pi fun _ : Shape.Index shape => target)
        fun table => ENNReal.finite (parts (table index)) :=
    fun {parts} index measurable =>
      ENNRealMeasurable.comp (map := fun value => ENNReal.finite (parts value)) measurable
      (Space.coordinate_measurable (fun _ : Shape.Index shape => target) index)
  have pairing : ∀ {one other : result → NNReal},
      ENNRealMeasurable target (fun value => ENNReal.finite (one value)) →
      ENNRealMeasurable target (fun value => ENNReal.finite (other value)) →
      ENNRealMeasurable (Space.pi fun _ : Shape.Index shape => target)
        fun table => ENNReal.finite (NNReal.mul (one (table first)) (other (table second))) :=
    fun oneMeasurable otherMeasurable =>
      (reading first oneMeasurable).mul (reading second otherMeasurable)
  refine ⟨{ positive := fun table =>
              NNReal.add (NNReal.mul (leftParts.positive (table first))
                  (rightParts.positive (table second)))
                (NNReal.mul (leftParts.negative (table first)) (rightParts.negative (table second)))
            negative := fun table =>
              NNReal.add (NNReal.mul (leftParts.positive (table first))
                  (rightParts.negative (table second)))
                (NNReal.mul (leftParts.negative (table first)) (rightParts.positive (table second)))
            positive_measurable :=
              (pairing leftParts.positive_measurable rightParts.positive_measurable).add
                (pairing leftParts.negative_measurable rightParts.negative_measurable)
            negative_measurable :=
              (pairing leftParts.positive_measurable rightParts.negative_measurable).add
                (pairing leftParts.negative_measurable rightParts.positive_measurable)
            decomposition := fun table => by
              rw [leftParts.decomposition, rightParts.decomposition, mul_sub_sub]
              rfl
            positiveMass := NNReal.add (NNReal.mul leftParts.positiveMass rightParts.positiveMass)
              (NNReal.mul leftParts.negativeMass rightParts.negativeMass)
            negativeMass := NNReal.add (NNReal.mul leftParts.positiveMass rightParts.negativeMass)
              (NNReal.mul leftParts.negativeMass rightParts.positiveMass)
            positive_integral := by
              change lintegral _ (fun table : Shape.Index shape → result => ENNReal.add
                (ENNReal.finite (NNReal.mul (leftParts.positive (table first))
                  (rightParts.positive (table second))))
                (ENNReal.finite (NNReal.mul (leftParts.negative (table first))
                  (rightParts.negative (table second))))) = _
              rw [lintegral_add _ (pairing leftParts.positive_measurable rightParts.positive_measurable)
                  (pairing leftParts.negative_measurable rightParts.negative_measurable),
                lintegral_product_pair_mass shape family distinct input leftParts.positive_measurable
                  rightParts.positive_measurable leftParts.positive_integral rightParts.positive_integral,
                lintegral_product_pair_mass shape family distinct input leftParts.negative_measurable
                  rightParts.negative_measurable leftParts.negative_integral rightParts.negative_integral]
              rfl
            negative_integral := by
              change lintegral _ (fun table : Shape.Index shape → result => ENNReal.add
                (ENNReal.finite (NNReal.mul (leftParts.positive (table first))
                  (rightParts.negative (table second))))
                (ENNReal.finite (NNReal.mul (leftParts.negative (table first))
                  (rightParts.positive (table second))))) = _
              rw [lintegral_add _ (pairing leftParts.positive_measurable rightParts.negative_measurable)
                  (pairing leftParts.negative_measurable rightParts.positive_measurable),
                lintegral_product_pair_mass shape family distinct input leftParts.positive_measurable
                  rightParts.negative_measurable leftParts.positive_integral rightParts.negative_integral,
                lintegral_product_pair_mass shape family distinct input leftParts.negative_measurable
                  rightParts.positive_measurable leftParts.negative_integral rightParts.positive_integral]
              rfl }, ?_⟩
  rw [← leftSame, ← rightSame]
  exact (mul_sub_sub _ _ _ _).symm

end GradedKernel

namespace Meaning

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context}

/-- The expectation of the nonnegative sum over a probability `vmap` is the sum
of the body's expectations, one at each entry's argument. This is the
unbiasedness of a Monte Carlo sum. -/
@[trust_claim] theorem lintegral_vmap_nnreal_sum (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result .prob)
    (input : Env base context) (function : ty.denote base → NNReal)
    (functionMeasurable :
      ENNRealMeasurable result.space fun value => ENNReal.finite (function value)) :
    lintegral ((vmap argumentType values measurable body).kernel input)
        (fun table => ENNReal.finite (base.nnrealReduce .sum fun index => function (table index))) =
      Shape.fold ENNReal.add ENNReal.zero fun index =>
        lintegral (body.kernel (values.eval base pure input index, input))
          fun value => ENNReal.finite (function value) :=
  GradedKernel.lintegral_product_nnreal_sum shape _ input function functionMeasurable

/-- The Monte Carlo mean of a nonnegative estimator: scaling the sum scales its
expectation by the same constant. -/
@[trust_claim] theorem lintegral_vmap_nnreal_mean (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result .prob)
    (input : Env base context) (function : ty.denote base → NNReal)
    (functionMeasurable :
      ENNRealMeasurable result.space fun value => ENNReal.finite (function value)) :
    lintegral ((vmap argumentType values measurable body).kernel input)
        (fun table => ENNReal.finite (base.nnrealMul
          (base.nnrealLiteral (Shape.reciprocalCount shape))
          (base.nnrealReduce .sum fun index => function (table index)))) =
      ENNReal.mul (ENNReal.finite (base.nnrealLiteral (Shape.reciprocalCount shape)))
        (Shape.fold ENNReal.add ENNReal.zero fun index =>
          lintegral (body.kernel (values.eval base pure input index, input))
            fun value => ENNReal.finite (function value)) := by
  have sumMeasurable : ENNRealMeasurable (FirstOrder.tensor shape result).space
      fun table : Shape.Index shape → ty.denote base =>
        ENNReal.finite (base.nnrealReduce .sum fun index => function (table index)) :=
    ennreal_of_nnreal_measurable (nnrealReduce_measurable .sum fun index =>
      MeasurableMap.comp (nnreal_measurable functionMeasurable)
        (Space.coordinate_measurable (fun _ : Shape.Index shape => result.space) index))
  exact (lintegral_smul _
    (ENNReal.finite (base.nnrealLiteral (Shape.reciprocalCount shape))) sumMeasurable).trans
    (congrArg _
    (lintegral_vmap_nnreal_sum argumentType values measurable body input function
      functionMeasurable))

/-- The signed expectation of the real sum over a probability `vmap` is the sum
of the body's signed expectations, one at each entry's argument. -/
@[trust_claim] theorem hasRealIntegral_vmap_real_sum (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result .prob)
    (input : Env base context) {function : ty.denote base → Carrier}
    {expectations : Shape.Index shape → Carrier}
    (integrals : ∀ index, HasRealIntegral
      (body.kernel (values.eval base pure input index, input)) function (expectations index)) :
    HasRealIntegral ((vmap argumentType values measurable body).kernel input)
      (fun table => base.realReduce .sum fun index => function (table index))
      (base.realReduce .sum expectations) :=
  GradedKernel.hasRealIntegral_product_real_sum shape _ input integrals

/-- The Monte Carlo mean of a real estimator has the mean of the entries'
signed expectations as its signed expectation. -/
@[trust_claim] theorem hasRealIntegral_vmap_real_mean (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result .prob)
    (input : Env base context) {function : ty.denote base → Carrier}
    {expectations : Shape.Index shape → Carrier}
    (integrals : ∀ index, HasRealIntegral
      (body.kernel (values.eval base pure input index, input)) function (expectations index)) :
    HasRealIntegral ((vmap argumentType values measurable body).kernel input)
      (fun table => base.realMul (base.realLiteral (Shape.reciprocalCount shape).val)
        (base.realReduce .sum fun index => function (table index)))
      (base.realMul (base.realLiteral (Shape.reciprocalCount shape).val)
        (base.realReduce .sum expectations)) :=
  (hasRealIntegral_vmap_real_sum argumentType values measurable body input integrals).smul _

/-- One entry of a probability `vmap` has the body's signed integral at that
entry's argument. -/
@[trust_claim] theorem hasRealIntegral_vmap_coordinate (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result .prob)
    (index : Shape.Index shape) (input : Env base context) {function : ty.denote base → Carrier}
    {value : Carrier}
    (integral : HasRealIntegral (body.kernel (values.eval base pure input index, input))
      function value) :
    HasRealIntegral ((vmap argumentType values measurable body).kernel input)
      (fun table => function (table index)) value :=
  GradedKernel.hasRealIntegral_product_coordinate shape _ index input integral

/-- Two distinct entries of a probability `vmap` are independent: the product
of a reading of each has the product of their signed integrals. -/
@[trust_claim] theorem hasRealIntegral_vmap_pair_mul (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result .prob)
    {first second : Shape.Index shape} (distinct : first ≠ second) (input : Env base context)
    {left right : ty.denote base → Carrier} {leftValue rightValue : Carrier}
    (leftIntegral : HasRealIntegral (body.kernel (values.eval base pure input first, input))
      left leftValue)
    (rightIntegral : HasRealIntegral (body.kernel (values.eval base pure input second, input))
      right rightValue) :
    HasRealIntegral ((vmap argumentType values measurable body).kernel input)
      (fun table => base.realMul (left (table first)) (right (table second)))
      (base.realMul leftValue rightValue) :=
  GradedKernel.hasRealIntegral_product_pair_mul shape _ distinct input leftIntegral rightIntegral

end Meaning

/-! ### Monotonicity of the maximum and the minimum -/

section Order

variable {α : Type} (le : α → α → Prop) (lt : α → α → Bool)

/-- The comparisons a reduction reads: a Boolean that holds exactly on the
strict part of a total preorder. Both continuous carriers compare this way. -/
structure StrictOfTotal : Prop where
  refl : ∀ value, le value value
  trans : ∀ {first second third}, le first second → le second third → le first third
  total : ∀ first second, le first second ∨ le second first
  spec : ∀ first second, lt first second = true ↔ (le first second ∧ ¬le second first)

variable {le lt}

/-- Where the comparison fails, the other order holds. -/
private theorem StrictOfTotal.le_of_not (order : StrictOfTotal le lt) {first second : α}
    (fails : lt first second = false) : le second first := by
  rcases order.total second first with holds | reversed
  · exact holds
  · exact Classical.byContradiction fun missing =>
      Bool.false_ne_true (fails.symm.trans ((order.spec first second).mpr ⟨reversed, missing⟩))

/-- The maximum step is monotone in both arguments. -/
private theorem StrictOfTotal.max_mono (order : StrictOfTotal le lt)
    {first second first' second' : α}
    (firstLe : le first first') (secondLe : le second second') :
    le (bif lt first second then second else first)
      (bif lt first' second' then second' else first') := by
  have firstBelow : le first' (bif lt first' second' then second' else first') := by
    cases equal : lt first' second'
    · exact order.refl _
    · exact ((order.spec _ _).mp equal).1
  have secondBelow : le second' (bif lt first' second' then second' else first') := by
    cases equal : lt first' second'
    · exact order.le_of_not equal
    · exact order.refl _
  cases lt first second
  · exact order.trans firstLe firstBelow
  · exact order.trans secondLe secondBelow

/-- The minimum step is monotone in both arguments. -/
private theorem StrictOfTotal.min_mono (order : StrictOfTotal le lt)
    {first second first' second' : α}
    (firstLe : le first first') (secondLe : le second second') :
    le (bif lt first second then first else second)
      (bif lt first' second' then first' else second') := by
  have belowFirst : le (bif lt first second then first else second) first := by
    cases equal : lt first second
    · exact order.le_of_not equal
    · exact order.refl _
  have belowSecond : le (bif lt first second then first else second) second := by
    cases equal : lt first second
    · exact order.refl _
    · exact ((order.spec _ _).mp equal).1
  cases lt first' second'
  · exact order.trans belowSecond secondLe
  · exact order.trans belowFirst firstLe

/-- A fold seeded by the first entry is monotone when its step is. -/
private theorem foldFirst_mono (order : StrictOfTotal le lt) {step : α → α → α}
    (stepMono : ∀ {first second first' second'}, le first first' → le second second' →
      le (step first second) (step first' second'))
    {shape : Shape} (empty : α) {lower upper : Shape.Index shape → α}
    (below : ∀ index, le (lower index) (upper index)) :
    le (Shape.foldFirst step empty lower) (Shape.foldFirst step empty upper) := by
  unfold Shape.foldFirst
  generalize Shape.enumerate shape = indices
  cases indices with
  | nil => exact order.refl empty
  | cons first rest =>
      induction rest with
      | nil => exact below first
      | cons index rest induction => exact stepMono (below index) induction

variable (le lt) in
/-- Raising every entry raises the maximum and the minimum. -/
@[trust_claim] theorem StrictOfTotal.reduce_mono (order : StrictOfTotal le lt) {shape : Shape} (empty : α)
    {lower upper : Shape.Index shape → α} (below : ∀ index, le (lower index) (upper index)) :
    le (Shape.foldFirst (fun first second => bif lt first second then second else first)
          empty lower)
        (Shape.foldFirst (fun first second => bif lt first second then second else first)
          empty upper) ∧
      le (Shape.foldFirst (fun first second => bif lt first second then first else second)
          empty lower)
        (Shape.foldFirst (fun first second => bif lt first second then first else second)
          empty upper) :=
  ⟨foldFirst_mono order order.max_mono empty below,
    foldFirst_mono order order.min_mono empty below⟩

end Order

open Problib.Real.Construction

/-- Real comparison in the continuous base is the strict part of the Dedekind
order, which is total. -/
@[trust_claim] theorem real_order : StrictOfTotal Dedekind.le base.realLt where
  refl := Dedekind.le_refl
  trans := Dedekind.le_trans
  total := Dedekind.le_total
  spec first second := by
    exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Nonnegative comparison in the continuous base is the strict part of the
nonnegative order, read through the embedding into the extended reals. -/
@[trust_claim] theorem nnreal_order : StrictOfTotal NNReal.le base.nnrealLt where
  refl := NNReal.le_refl
  trans := NNReal.le_trans
  total := NNReal.le_total
  spec first second := by
    exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Raising every entry of a real tensor raises its maximum. -/
@[trust_claim] theorem realReduce_max_mono {shape : Shape} {lower upper : Shape.Index shape → Carrier}
    (below : ∀ index, Dedekind.le (lower index) (upper index)) :
    Dedekind.le (base.realReduce .max lower) (base.realReduce .max upper) :=
  (real_order.reduce_mono _ _ _ below).1

/-- Raising every entry of a real tensor raises its minimum. -/
@[trust_claim] theorem realReduce_min_mono {shape : Shape} {lower upper : Shape.Index shape → Carrier}
    (below : ∀ index, Dedekind.le (lower index) (upper index)) :
    Dedekind.le (base.realReduce .min lower) (base.realReduce .min upper) :=
  (real_order.reduce_mono _ _ _ below).2

/-- Raising every entry of a nonnegative tensor raises its maximum. -/
@[trust_claim] theorem nnrealReduce_max_mono {shape : Shape} {lower upper : Shape.Index shape → NNReal}
    (below : ∀ index, NNReal.le (lower index) (upper index)) :
    NNReal.le (base.nnrealReduce .max lower) (base.nnrealReduce .max upper) :=
  (nnreal_order.reduce_mono _ _ _ below).1

/-- Raising every entry of a nonnegative tensor raises its minimum. -/
@[trust_claim] theorem nnrealReduce_min_mono {shape : Shape} {lower upper : Shape.Index shape → NNReal}
    (below : ∀ index, NNReal.le (lower index) (upper index)) :
    NNReal.le (base.nnrealReduce .min lower) (base.nnrealReduce .min upper) :=
  (nnreal_order.reduce_mono _ _ _ below).2

/-- The real sum reduction is the generic real list sum over the enumeration. -/
@[trust_claim] theorem realReduce_sum_eq_listSum {shape : Shape} (reading : Shape.Index shape → Carrier) :
    base.realReduce .sum reading =
      Dedekind.additiveLaws.listSum ((Shape.enumerate shape).map reading) :=
  Shape.fold_eq_listSum Dedekind.additiveLaws reading

end RePPL.Ch.Semantics
