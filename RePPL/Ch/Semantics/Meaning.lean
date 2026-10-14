import RePPL.Ch.Semantics.Analytic
import Problib.Measure.Kernel.Pi.Basic
import RePPL.Ch.Semantics.Presentation
import RePPL.Ch.Semantics.Types
import RePPL.Ch.Semantics.Lanes
import RePPL.Ch.Retry
import Problib.Measure.Additive.Comap.Sum
import Problib.Measure.Kernel.Comap
import Problib.Measure.Kernel.Rejection.Bounded
import Problib.Measure.Kernel.Composition
import Problib.Measure.Kernel.Sum
import Problib.Measure.Kernel.Piecewise
import Problib.Measure.Space.SumProduct
import Problib.Measure.Kernel.Composition.Bind.Transport
import Problib.Measure.Kernel.Product.Basic
import Problib.Measure.Kernel.Density
import Problib.Measure.Integral.Density.Algebra
import Problib.Measure.Extended.Ratio
import Problib.Measure.Normalization
import RePPL.Ch.TypeNotation
import RePPL.Ch.Semantics.GradedKernel
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real

/-- A concrete graded kernel with constructive s-finiteness. -/
structure Meaning {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) (result : FirstOrder ty) (grade : Grade) where
  kernel : Kernel environment.space result.space
  sfinite : Kernel.IsSFinite kernel
  probability : grade = .prob → ∀ input, Measure.IsProbability (kernel input)

namespace Meaning

/-- Return interprets the actual pure value as a deterministic kernel. -/
@[trust_claim] noncomputable def ret {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (value : context ⊢ ty) {pure : Pure value}
    (measurable : ValueMeasurable environment result value pure) :
    Meaning environment result .prob where
  kernel := Kernel.deterministic (value.eval base pure) measurable
  sfinite := Kernel.IsSFinite.deterministic _ measurable
  probability := fun _ input =>
    Measure.IsProbability.dirac result.space (value.eval base pure input)

/-- An analytic library call is deterministic, with its exact real meaning.
It needs no rational implementation and consumes no random draw. -/
@[trust_claim] noncomputable def realFn {context : Ctx}
    {environment : FirstOrderContext context} (function : RealFunction)
    (argument : context ⊢ ℝ) {pure : Pure argument}
    (measurable : ValueMeasurable environment .real argument pure) :
    Meaning environment .real .prob where
  kernel := Kernel.deterministic
    (fun input => realFunction function (argument.eval base pure input))
    (MeasurableMap.comp (realFunction_measurable function) measurable)
  sfinite := Kernel.IsSFinite.deterministic _ _
  probability := fun _ _ => Measure.IsProbability.dirac borel _

/-- Uniform selects the concrete continuous unit-interval law. -/
@[trust_claim] noncomputable def uniform {context : Ctx} (environment : FirstOrderContext context) :
    Meaning environment .unitInterval .prob where
  kernel := Kernel.const environment.space uniform01
  sfinite := (Kernel.IsFinite.const environment.space uniform01_isProbability.to_finite).toSFinite
  probability := fun _ _ => uniform01_isProbability

/-- Grade inclusion preserves the actual source kernel. -/
@[trust_claim] noncomputable def lift {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (source : Meaning environment result .prob) : Meaning environment result .sfin where
  kernel := source.kernel
  sfinite := source.sfinite
  probability := fun impossible => nomatch impossible

/-- Bind preserves the captured environment when entering the continuation. -/
@[trust_claim] noncomputable def bind {context : Ctx} {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} (source : Meaning environment firstType left)
    (continuation : Meaning (FirstOrderContext.cons firstType environment) result right) :
    Meaning environment result (Grade.join left right) where
  kernel := ((source.kernel.attach source.sfinite).map
    (fun pair => (pair.2, pair.1)) (Space.swap_measurable _ _)).comp continuation.kernel
  sfinite := ((source.sfinite.attach).map
    (fun pair => (pair.2, pair.1)) (Space.swap_measurable _ _)).comp continuation.sfinite
  probability := by
    intro joined input
    cases left <;> cases right
    · exact (((source.probability rfl input).map _
          (Kernel.pair_left_measurable (source := environment.space)
            (target := firstType.space) input)).map _ (Space.swap_measurable _ _)).bind continuation.kernel
        (fun value => continuation.probability rfl value)
    all_goals cases joined

/-- The source bind equation retains its exact binder environment. -/
@[trust_claim] theorem bind_apply {context : Ctx} {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} (source : Meaning environment firstType left)
    (continuation : Meaning (FirstOrderContext.cons firstType environment) result right) (input : Env base context) :
    (source.bind continuation).kernel input = (source.kernel input).bind
      (continuation.kernel.precomp (fun value => (value, input))
        (Space.pair_measurable (MeasurableMap.identity firstType.space)
          (MeasurableMap.constant firstType.space environment.space input))) := by
  have maps := Measure.map_comp (source.kernel input)
    (fun value => (input, value)) (fun pair => (pair.2, pair.1))
    (Kernel.pair_left_measurable (source := environment.space)
      (target := firstType.space) input)
    (Space.swap_measurable environment.space firstType.space)
  exact (congrArg (fun measure => measure.bind continuation.kernel) maps).trans
    (Measure.bind_map (source.kernel input) (fun value => (value, input))
      (Space.pair_measurable (MeasurableMap.identity firstType.space)
        (MeasurableMap.constant firstType.space environment.space input))
      continuation.kernel)

/-- Binding a return evaluates the continuation at the returned value. -/
@[trust_claim] theorem ret_bind_apply {context : Ctx} {first ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} (value : context ⊢ first) {pure : Pure value}
    (measurable : ValueMeasurable environment firstType value pure)
    (continuation : Meaning (FirstOrderContext.cons firstType environment) result grade)
    (input : Env base context) :
    ((ret value measurable).bind continuation).kernel input =
      continuation.kernel (value.eval base pure input, input) :=
  (bind_apply _ _ input).trans (Measure.dirac_bind _ _)

/-- Enter only the selected branch, retaining the complete captured environment. -/
theorem sum_environment_measurable {context : Ctx} {left right : Ty}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    (rightType : FirstOrder right) (scrutinee : context ⊢ left ⊕ right)
    {pure : Pure scrutinee}
    (measurable : ValueMeasurable environment (.sum leftType rightType) scrutinee pure) :
    MeasurableMap environment.space
      (Space.sum (FirstOrderContext.cons leftType environment).space
        (FirstOrderContext.cons rightType environment).space)
      (fun input => Sum.elim (fun value => Sum.inl (value, input))
        (fun value => Sum.inr (value, input)) (scrutinee.eval base pure input)) :=
  MeasurableMap.comp (Space.distribute_sum_measurable leftType.space rightType.space environment.space)
    (Space.pair_measurable measurable (MeasurableMap.identity environment.space))

/-- A code sum case selects a branch kernel after binding its payload and captured environment. -/
@[trust_claim] noncomputable def sumCases {context : Ctx} {left right ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {result : FirstOrder ty}
    (scrutinee : context ⊢ left ⊕ right) {pure : Pure scrutinee}
    (measurable : ValueMeasurable environment (.sum leftType rightType) scrutinee pure)
    (first : Meaning (FirstOrderContext.cons leftType environment) result grade)
    (second : Meaning (FirstOrderContext.cons rightType environment) result grade) :
    Meaning environment result grade where
  kernel := (Kernel.copair first.kernel second.kernel).precomp _
    (sum_environment_measurable leftType rightType scrutinee measurable)
  sfinite := (first.sfinite.copair second.sfinite).precomp _
    (sum_environment_measurable leftType rightType scrutinee measurable)
  probability := by
    intro normalized input
    change Measure.IsProbability (Sum.elim first.kernel second.kernel
      (Sum.elim (fun value => Sum.inl (value, input)) (fun value => Sum.inr (value, input))
        (scrutinee.eval base pure input)))
    cases scrutinee.eval base pure input with
    | inl value => exact first.probability normalized (value, input)
    | inr value => exact second.probability normalized (value, input)

/-- The unselected branch contributes no output measure or weight. -/
@[trust_claim] theorem sumCases_apply {context : Ctx} {left right ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {result : FirstOrder ty}
    (scrutinee : context ⊢ left ⊕ right) {pure : Pure scrutinee}
    (measurable : ValueMeasurable environment (.sum leftType rightType) scrutinee pure)
    (first : Meaning (FirstOrderContext.cons leftType environment) result grade)
    (second : Meaning (FirstOrderContext.cons rightType environment) result grade)
    (input : Env base context) :
    (sumCases leftType rightType scrutinee measurable first second).kernel input =
      Sum.elim (fun value => first.kernel (value, input))
        (fun value => second.kernel (value, input)) (scrutinee.eval base pure input) := by
  change Sum.elim first.kernel second.kernel
    (Sum.elim (fun value => Sum.inl (value, input)) (fun value => Sum.inr (value, input))
      (scrutinee.eval base pure input)) = _
  cases scrutinee.eval base pure input <;> rfl

private noncomputable def unitKernel {context : Ctx}
    (environment : FirstOrderContext context) :
    Kernel environment.space (FirstOrder.space .unit) :=
  Kernel.deterministic (fun _ => ()) (MeasurableMap.constant _ _ ())

private noncomputable def unitKernelSFinite {context : Ctx}
    (environment : FirstOrderContext context) : Kernel.IsSFinite (unitKernel environment) :=
  Kernel.IsSFinite.deterministic _ (MeasurableMap.constant _ _ ())

/-- Score weights the unit result by the evaluated continuous Church value. -/
@[trust_claim] noncomputable def score {context : Ctx} {environment : FirstOrderContext context}
    (weight : context ⊢ ℝ≥0) {pure : Pure weight}
    (measurable : ValueMeasurable environment .nnreal weight pure) :
    Meaning environment .unit .sfin where
  kernel := (unitKernel environment).withDensity (unitKernelSFinite environment)
    (fun input _ => ENNReal.finite (weight.eval base pure input))
    (measurable.weight.comp (Space.first_measurable _ _))
  sfinite := (unitKernelSFinite environment).withDensity
    (fun input _ => ENNReal.finite (weight.eval base pure input))
    (measurable.weight.comp (Space.first_measurable _ _))
  probability := fun impossible => nomatch impossible

/-- Score denotes its explicit evaluated scalar times the unit Dirac measure. -/
@[trust_claim] theorem score_apply {context : Ctx} {environment : FirstOrderContext context}
    (weight : context ⊢ ℝ≥0) {pure : Pure weight}
    (measurable : ValueMeasurable environment .nnreal weight pure)
    (input : Env base context) :
    (score weight measurable).kernel input =
      Measure.smul (ENNReal.finite (weight.eval base pure input))
        (Measure.dirac (FirstOrder.space .unit) ()) :=
  Measure.withDensity_const _ _

private theorem reciprocal_eq {alpha : Type} {space : Space alpha}
    (measure : Measure space) (defined : Measure.IsNormalizable measure) :
    Measure.smul (ENNReal.densityRatio ENNReal.one (measure Set.univ)) measure =
      Measure.normalize measure defined := by
  rcases ENNReal.exists_finite_of_finite defined.finite.univ_finite with ⟨mass, total⟩
  have nonzero : mass ≠ NNReal.zero := by
    intro equal
    apply defined.nonzero
    rw [total, equal]
    rfl
  have inverse : ENNReal.mul (measure Set.univ)
      (ENNReal.finite (NNReal.div NNReal.one mass)) = ENNReal.one := by
    rw [total]
    change ENNReal.finite (NNReal.mul mass (NNReal.div NNReal.one mass)) = ENNReal.one
    rw [NNReal.mul_div_cancel NNReal.one nonzero]
    rfl
  have ratio := ENNReal.densityRatio_mul_of_finite defined.finite.univ_finite
    defined.nonzero (ENNReal.finite (NNReal.div NNReal.one mass))
  rw [inverse] at ratio
  rw [ratio, Measure.normalize_eq_of_total_eq measure defined total]

private theorem normalization_density_measurable {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (source : Meaning environment result grade) :
    ENNRealMeasurable (Space.product environment.space result.space)
      (fun pair => ENNReal.densityRatio ENNReal.one (source.kernel pair.1 Set.univ)) :=
  ((ENNRealMeasurable.constant environment.space ENNReal.one).densityRatio
    (source.kernel.measurable result.space.univ)).comp (Space.first_measurable _ _)

/-- `normalize` needs finite nonzero mass at every input. A source whose mass
vanishes or diverges somewhere has no normalization there, so it has no `.prob`
meaning. -/
@[implicit_reducible, trust_claim] def NormalizeReady {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    {result : FirstOrder ty} (source : Meaning environment result .sfin) : Prop :=
  ∀ input, Measure.IsNormalizable (source.kernel input)

/-- Normalization: the source divided by its mass, which `NormalizeReady` makes
finite and nonzero at every input. -/
@[trust_claim] noncomputable def normalize {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (source : Meaning environment result .sfin) (ready : source.NormalizeReady) :
    Meaning environment result .prob where
  kernel := source.kernel.withDensity source.sfinite
    (fun input _ => ENNReal.densityRatio ENNReal.one (source.kernel input Set.univ))
    (normalization_density_measurable source)
  sfinite := source.sfinite.withDensity
    (fun input _ => ENNReal.densityRatio ENNReal.one (source.kernel input Set.univ))
    (normalization_density_measurable source)
  probability := by
    intro _ input
    change Measure.IsProbability ((source.kernel input).withDensity _)
    rw [Measure.withDensity_const, reciprocal_eq _ (ready input)]
    exact Measure.normalize_isProbability _ (ready input)

/-- At every input, normalization is measure normalization. -/
@[trust_claim] theorem normalize_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (source : Meaning environment result .sfin) (ready : source.NormalizeReady)
    (input : Env base context) :
    (source.normalize ready).kernel input =
      Measure.normalize (source.kernel input) (ready input) := by
  change (source.kernel input).withDensity _ = _
  rw [Measure.withDensity_const, reciprocal_eq _ (ready input)]

/-- Normalization at one input reads its source only at that input. -/
@[trust_claim] theorem normalize_congr_at {context other : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {otherEnvironment : FirstOrderContext other}
    {result : FirstOrder ty} (left : Meaning environment result .sfin)
    (right : Meaning otherEnvironment result .sfin) (leftReady : left.NormalizeReady)
    (rightReady : right.NormalizeReady) (input : Env base context) (otherInput : Env base other)
    (equal : left.kernel input = right.kernel otherInput) :
    (left.normalize leftReady).kernel input =
      (right.normalize rightReady).kernel otherInput := by
  rw [normalize_apply, normalize_apply]
  generalize leftReady input = leftDefined
  generalize rightReady otherInput = rightDefined
  revert leftDefined rightDefined
  rw [equal]
  intro _ _
  rfl

/-- One memoizer draws one countable table, conditional on its captured
environment: every key runs the body at that key, and distinct keys draw
independently. The body's result is standard Borel, so the body has a
randomizer, and the table is the countable product of the body over the keys. -/
noncomputable def mem {context : Ctx} {ty result : Ty} (key : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    (body : Meaning (FirstOrderContext.cons key.countable.firstOrder environment) resultType .prob) :
    Meaning environment (.memo key resultType) .prob where
  kernel := Kernel.pi (key.countable.enumeration base).encode
    (Kernel.Randomizer.ofStandardBorel body.kernel resultType.standardBorel (body.probability rfl))
  sfinite := (Kernel.pi_finite _ _).toSFinite
  probability := fun _ => Kernel.pi_probability _ _

/-- A key's code is injective, so distinct keys draw distinct seeds. -/
theorem mem_encode_injective {ty : Ty} (key : Key ty) :
    Function.Injective (key.countable.enumeration base).encode :=
  fun _ _ equal => (key.countable.enumeration base).encode_injective _ _ equal

/-- At each input the memoizer's table law is the product of the body's laws
at the keys: each key has the body's law there, and distinct keys are
independent. -/
@[trust_claim] theorem mem_isProduct {context : Ctx} {ty result : Ty} (key : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    (body : Meaning (FirstOrderContext.cons key.countable.firstOrder environment) resultType .prob)
    (input : Env base context) :
    Pi.IsProduct ((mem key (environment := environment) body).kernel input)
      fun value => body.kernel (value, input) :=
  Kernel.pi_isProduct _ (mem_encode_injective key) _ input

@[trust_claim] theorem mem_congr {context : Ctx} {ty result : Ty} (key : Key ty)
    {environment : FirstOrderContext context} {resultType : FirstOrder result}
    (left right :
      Meaning (FirstOrderContext.cons key.countable.firstOrder environment) resultType .prob)
    (equal : left.kernel = right.kernel) :
    (mem key (environment := environment) left).kernel =
      (mem key (environment := environment) right).kernel :=
  Kernel.pi_congr equal (mem_encode_injective key) (mem_encode_injective key) _ _

/-- Two memoizers agree at two inputs when their bodies agree at every key
there, whatever their captured environments. -/
@[trust_claim] theorem mem_apply_congr {context other : Ctx} {ty result : Ty} (key : Key ty)
    {environment : FirstOrderContext context} {otherEnvironment : FirstOrderContext other}
    {resultType : FirstOrder result}
    (left : Meaning (FirstOrderContext.cons key.countable.firstOrder environment) resultType .prob)
    (right :
      Meaning (FirstOrderContext.cons key.countable.firstOrder otherEnvironment) resultType .prob)
    (input : Env base context) (otherInput : Env base other)
    (equal : ∀ value, left.kernel (value, input) = right.kernel (value, otherInput)) :
    (mem key (environment := environment) left).kernel input =
      (mem key (environment := otherEnvironment) right).kernel otherInput :=
  Kernel.pi_apply_congr _ (mem_encode_injective key) _ _ input otherInput equal

end Meaning

namespace Meaning

/-- `vmap` runs its body once per index of the shape, at that index's entry of
the tensor, and independently of every other index. Its kernel is the product
of those kernels. -/
@[trust_claim] noncomputable def vmap {context : Ctx} {shape : Shape} {argument ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape) {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result grade) :
    Meaning environment (.tensor shape result) grade :=
  let factors : Shape.Index shape →
      GradedKernel environment.space result.space grade := fun index =>
    GradedKernel.precomp ⟨body.kernel, body.sfinite, body.probability⟩
      (fun input => (values.eval base pure input index, input))
      (Space.pair_measurable
        (MeasurableMap.comp (Space.coordinate_measurable _ index) measurable)
        (MeasurableMap.identity environment.space))
  { kernel := (GradedKernel.product shape factors).kernel
    sfinite := (GradedKernel.product shape factors).sfinite
    probability := (GradedKernel.product shape factors).probability }

/-! ### The countable superposition's kernel

A superposition runs its body once per inhabitant of a countable index and adds
the results, which is how a discrete latent is summed out exactly. The index
carries no measure and the body is not scaled: the body is read at each
inhabitant and the branches are added.

`Countable.enumeration` names the inhabitants by naturals, one natural each, so
the sum is the `Nat`-indexed sum Problib already builds. A natural the
enumeration refuses contributes the zero kernel, and because the enumeration is
a bijection onto the carrier no inhabitant is added twice and none is dropped.
The grade stays `.sfin`: a sum of probability kernels over an index with more
than one inhabitant has mass above one, so no probability claim is made.
-/

/-- One branch of a superposition: the body read at a named index value, and
the zero kernel at a natural the enumeration refuses. -/
private noncomputable def superposeBranch {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (indexType : FirstOrder index)
    (result : FirstOrder ty)
    (body : Kernel (FirstOrderContext.cons indexType environment).space result.space) :
    Option (index.denote base) → Kernel environment.space result.space
  | some value =>
      body.precomp (fun input => (value, input))
        (Space.pair_measurable
          (MeasurableMap.constant environment.space indexType.space value)
          (MeasurableMap.identity environment.space))
  | none => Kernel.zero environment.space result.space

/-- Reading the body at one index value preserves s-finiteness, and the refused
naturals are s-finite because the zero kernel is. -/
private noncomputable def superposeBranchSFinite {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (indexType : FirstOrder index)
    (result : FirstOrder ty)
    {body : Kernel (FirstOrderContext.cons indexType environment).space result.space}
    (sfinite : Kernel.IsSFinite body) :
    (value : Option (index.denote base)) →
      Kernel.IsSFinite (superposeBranch environment indexType result body value)
  | some value =>
      sfinite.precomp (fun input => (value, input))
        (Space.pair_measurable
          (MeasurableMap.constant environment.space indexType.space value)
          (MeasurableMap.identity environment.space))
  | none => Kernel.IsSFinite.zero environment.space result.space

/-- The superposition's kernel: the countable sum of the body read at every
inhabitant of the index. -/
@[trust_claim] noncomputable def superposeKernel {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (countable : Countable index)
    (result : FirstOrder ty)
    (body : Kernel (FirstOrderContext.cons countable.firstOrder environment).space
      result.space) : Kernel environment.space result.space :=
  Kernel.sum fun position =>
    superposeBranch environment countable.firstOrder result body
      ((Countable.enumeration base countable).decode position)

/-- The superposition reads its body only through that body's kernel, so two
body meanings with the same kernel give the same superposition. -/
@[trust_claim] theorem superposeKernel_congr {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (countable : Countable index)
    (result : FirstOrder ty)
    {left right : Kernel (FirstOrderContext.cons countable.firstOrder environment).space
      result.space} (equal : left = right) :
    superposeKernel environment countable result left =
      superposeKernel environment countable result right :=
  congrArg (superposeKernel environment countable result) equal

/-- The superposition at one input is the countable sum of the body read at
each named index value. A natural the enumeration refuses contributes the zero
measure, so the sum runs over the inhabitants and nothing else. -/
@[trust_claim] theorem superposeKernel_apply {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (countable : Countable index)
    (result : FirstOrder ty)
    (body : Kernel (FirstOrderContext.cons countable.firstOrder environment).space
      result.space) (input : Env base context) :
    superposeKernel environment countable result body input =
      Measure.sum fun position =>
        match (Countable.enumeration base countable).decode position with
        | some value => body (value, input)
        | none => Measure.zero result.space := by
  have branches : ∀ position : Nat,
      superposeBranch environment countable.firstOrder result body
          ((Countable.enumeration base countable).decode position) input =
        match (Countable.enumeration base countable).decode position with
        | some value => body (value, input)
        | none => Measure.zero result.space := by
    intro position
    cases (Countable.enumeration base countable).decode position with
    | none => rfl
    | some value => rfl
  exact congrArg Measure.sum (funext branches)

/-- The superposition at one input reads its body only at the index values
paired with that same input. Two bodies that agree there give the same measure,
even when they sit over different context shapes. -/
@[trust_claim] theorem superposeKernel_apply_congr {context other : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (otherEnvironment : FirstOrderContext other)
    (countable : Countable index) (result : FirstOrder ty)
    (body : Kernel (FirstOrderContext.cons countable.firstOrder environment).space
      result.space)
    (second : Kernel (FirstOrderContext.cons countable.firstOrder otherEnvironment).space
      result.space)
    (input : Env base context) (otherInput : Env base other)
    (equal : ∀ value, second (value, otherInput) = body (value, input)) :
    superposeKernel otherEnvironment countable result second otherInput =
      superposeKernel environment countable result body input := by
  have branches : ∀ position : Nat,
      superposeBranch otherEnvironment countable.firstOrder result second
          ((Countable.enumeration base countable).decode position) otherInput =
        superposeBranch environment countable.firstOrder result body
          ((Countable.enumeration base countable).decode position) input := by
    intro position
    cases (Countable.enumeration base countable).decode position with
    | none => rfl
    | some value => exact equal value
  exact congrArg Measure.sum (funext branches)

/-- The countable sum of the branch kernels is s-finite because each branch is
and Problib closes s-finiteness under countable sums. -/
@[trust_claim] noncomputable def superposeKernelSFinite {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (countable : Countable index)
    (result : FirstOrder ty)
    {body : Kernel (FirstOrderContext.cons countable.firstOrder environment).space
      result.space} (sfinite : Kernel.IsSFinite body) :
    Kernel.IsSFinite (superposeKernel environment countable result body) :=
  Kernel.IsSFinite.sum _ fun position =>
    superposeBranchSFinite environment countable.firstOrder result sfinite
      ((Countable.enumeration base countable).decode position)

/-- A superposition sums its body over the index. It carries no probability
claim: the grade is `.sfin` and the mass is the series. -/
@[trust_claim] noncomputable def superpose {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (countable : Countable index)
    {result : FirstOrder ty}
    (body : Meaning (FirstOrderContext.cons countable.firstOrder environment) result .sfin) :
    Meaning environment result .sfin where
  kernel := superposeKernel environment countable result body.kernel
  sfinite := superposeKernelSFinite environment countable result body.sfinite
  probability := fun impossible => nomatch impossible

/-! ### The guarded loop's kernel

A guarded loop runs one attempt of a sum-typed program and retries on the left
unit. Its kernel is built from the two halves of that attempt: the rejection
mass on the left, which retains the captured parameters, and the accepted
submeasure on the right. `Kernel.loop` sums the accepted paths over every
number of rejections, which is the supremum of the counted prefixes.
-/

/-- The accepted branch of an attempt, before any retry. -/
@[trust_claim] noncomputable def attemptAccepted {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob) :
    Kernel environment.space result.space :=
  attempt.kernel.comap (MeasurableEmbedding.inr (Space.discrete Unit) result.space)

/-- Rejection mass of an attempt at each captured parameter. -/
@[trust_claim] noncomputable def attemptWeight {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob) (input : Env base context) :
    ENNReal :=
  attempt.kernel.comap (MeasurableEmbedding.inl (Space.discrete Unit) result.space) input Set.univ

theorem attemptWeight_measurable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob) :
    ENNRealMeasurable environment.space (attemptWeight result attempt) :=
  (attempt.kernel.comap
    (MeasurableEmbedding.inl (Space.discrete Unit) result.space)).measurable
      (Space.discrete Unit).univ

/-- The guarded loop's kernel. Each rejection retains the captured parameters
and scales the continuation by the rejection mass, so the loop sums the
accepted submeasure over every number of rejections. -/
@[trust_claim] noncomputable def loopKernel {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob) :
    Kernel environment.space result.space :=
  Kernel.loop (Kernel.retry (attemptWeight result attempt)
      (attemptWeight_measurable result attempt))
    (attemptAccepted result attempt)

/-- The loop in closed form at one captured parameter. Every rejection retains
the parameter, so the accepted submeasure appears once per number of preceding
rejections, scaled by the geometric surviving mass. -/
@[trust_claim] theorem loopKernel_apply {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob) (input : Env base context) :
    loopKernel result attempt input =
      Measure.sum fun count => Measure.smul
        (ENNReal.pow (attemptWeight result attempt input) count)
        (attemptAccepted result attempt input) := by
  rw [loopKernel, Kernel.loop_apply]
  apply congrArg Measure.sum
  funext count
  rw [Kernel.comp_apply, Kernel.retry_residual, Measure.smul_bind, Measure.dirac_bind]

/-- The loop at one captured parameter reads the attempt only at that same
parameter, even across different context shapes. Every rejection retains the
parameter, so nothing else of the attempt is consulted. -/
theorem loopKernel_apply_congr {context other : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {otherEnvironment : FirstOrderContext other}
    (result : FirstOrder ty) (attempt : Meaning environment (.sum .unit result) .prob)
    (second : Meaning otherEnvironment (.sum .unit result) .prob)
    (input : Env base context) (otherInput : Env base other)
    (equal : second.kernel otherInput = attempt.kernel input) :
    loopKernel result second otherInput = loopKernel result attempt input := by
  rw [loopKernel_apply, loopKernel_apply]
  simp only [attemptWeight, attemptAccepted, Kernel.comap_apply, equal]

/-- The loop kernel reads its attempt only through that attempt's kernel, so
two attempt meanings with the same kernel give the same loop. -/
@[trust_claim] theorem loopKernel_congr {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (left right : Meaning environment (.sum .unit result) .prob)
    (equal : left.kernel = right.kernel) :
    loopKernel result left = loopKernel result right := by
  cases left with | mk leftKernel _ _ =>
  cases right with | mk rightKernel _ _ =>
  simp only [loopKernel, attemptAccepted] at *
  cases equal
  rfl

/-- The inputs at which an attempt accepts with positive mass. -/
@[trust_claim] def accepting {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (attempt : Meaning environment (.sum .unit result) .prob) :
    Set (Env base context) :=
  fun input => ENNReal.lt ENNReal.zero (attemptAccepted result attempt input Set.univ)

@[trust_claim] theorem accepting_measurable {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (attempt : Meaning environment (.sum .unit result) .prob) :
    environment.space.Measurable (accepting result attempt) :=
  ENNRealMeasurable.lt_set (ENNRealMeasurable.constant _ ENNReal.zero)
    ((attemptAccepted result attempt).measurable result.space.univ)

/-- A probability-graded loop must accept at every captured parameter. -/
@[trust_claim] def LoopReady {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
    (result : FirstOrder ty) (attempt : Meaning environment (.sum .unit result) .prob) : Prop :=
  ∀ input, accepting result attempt input

/-- The categorical primitive draws a lane from the evaluated weights. -/
@[trust_claim] noncomputable def categorical (count : Nat) [NeZero count] {context : Ctx}
    (environment : FirstOrderContext context)
    (weights : context ⊢ ℝ≥0^[count]) {pure : Pure weights}
    (measurable : ValueMeasurable environment (.tensor [count] .nnreal) weights pure) :
    Meaning environment (.index [count]) .prob where
  kernel := (laneDraw count).precomp (weights.eval base pure) measurable
  sfinite := Kernel.IsSFinite.ofMarkov fun input => by
    rw [Kernel.precomp_apply]
    exact laneDraw_markov count _
  probability := fun _ input => by
    change Measure.IsProbability ((laneDraw count).precomp _ _ input)
    rw [Kernel.precomp_apply]
    exact laneDraw_markov count _

@[trust_claim] theorem categorical_apply (count : Nat) [NeZero count] {context : Ctx}
    (environment : FirstOrderContext context)
    (weights : context ⊢ ℝ≥0^[count]) {pure : Pure weights}
    (measurable : ValueMeasurable environment (.tensor [count] .nnreal) weights pure)
    (input : Env base context) :
    (categorical count environment weights measurable).kernel input =
      laneDraw count (weights.eval base pure input) :=
  Kernel.precomp_apply _ _ measurable _

end Meaning

end RePPL.Ch.Semantics
