module
public import RePPL.Ch.Carrier.Kernel.Rows
public import RePPL.Ch.Carrier.Stock.Compound
public import RePPL.Ch.Carrier.Stock.Real
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Inference.Density.Registry
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Measurable.Substitution
public import Probability.Measure.Kernel.RadonNikodym.Product
public import Probability.Measure.Real.Invariant
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! # The density of a `vmap`

`vmap values body` runs `body` once per index of a shape, independently, each
time with that index's entry of `values` at its head. When the body has a
density against a reference, the `vmap` has the product of the body's densities
against the product of the references: at a tensor `t`, the density is the
product over indices `i` of the body's density at `t i`, with `values i` in the
body's environment. This is the density of any vectorized draw, such as `n`
independent Gaussians on `ℝ^[n]`.

* `vmapDerivative` states it against the product of any s-finite body
  reference, read at every index (`vmapReference`). Its premise is the body's
  own density, requested at the encoding `vmapEncode`, which pairs each
  parameter with an index. So `derive` recurses into the body.
* `vmapVolumeDerivative` is the registered instance on `ℝ^[n]`: a body with a
  density against Lebesgue measure gives the `vmap` one against `vectorVolume n`.
  It asks the body's density at its first-order law reading, whose type keeps the
  body as written, so a registered certificate for the body's call still
  matches.
* `vmapRealizer` delivers the density as Church code: it `vmap`s the body's
  density code over the indices and multiplies the results with
  `reduce .prod`.

The kernel fact is Probability's `RadonNikodymDerivative.finProduct`, folded over
the shape here as Church's `GradedKernel.product` folds it (`productDerivative`).

This file also owns tensor values (`tabulateValue`, `indexValue`) and Lebesgue
measure on `ℝ^[n]` (`vectorVolume`), which the HMC template on vectors reads.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Vmap

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Measure (InvariantVolume)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Kernel Ch.Meaning.Space Ch.Carrier.Space

/-! ### Tensor values -/

section Tensor

variable {target : Ctx} {targetEnvironment : FirstOrderContext target} {shape : Shape}
  {element : Ty} {elementType : FirstOrder element}

/-- A tensor from its entries: `body` reads the index at its head. -/
def tabulateValue
    (body : Exact.Plan.ChurchValue (FirstOrderContext.cons (.index shape) targetEnvironment)
      elementType) : Exact.Plan.ChurchValue targetEnvironment (.tensor shape elementType) :=
  ⟨ch% tabulate fun index => body.value, ⟨_, ValueMeasurable.tabulate body.evidence.measurable⟩⟩

/-- A tensor's entry at an index. -/
def indexValue (tensor : Exact.Plan.ChurchValue targetEnvironment (.tensor shape elementType))
    (index : Exact.Plan.ChurchValue targetEnvironment (.index shape)) :
    Exact.Plan.ChurchValue targetEnvironment elementType :=
  ⟨ch% tensor.value[index.value],
    ⟨_, ValueMeasurable.tensorIndex tensor.evidence.measurable index.evidence.measurable⟩⟩

/-- The index at the head. -/
def indexHead (targetEnvironment : FirstOrderContext target) :
    Exact.Plan.ChurchValue (FirstOrderContext.cons (.index shape) targetEnvironment)
      (.index shape) :=
  ⟨ch% index ⊢ index, ⟨_, ValueMeasurable.var _ _⟩⟩

theorem indexValue_eval
    (tensor : Exact.Plan.ChurchValue targetEnvironment (.tensor shape elementType))
    (index : Exact.Plan.ChurchValue targetEnvironment (.index shape)) (input : Env base target) :
    (indexValue (targetEnvironment := targetEnvironment) (elementType := elementType) tensor
          index).eval
        input = tensor.eval input (index.eval input) := by
  simp only [indexValue, Exact.Plan.ChurchValue.eval, phrase_eval] <;> rfl

theorem indexHead_eval (index : Shape.Index shape) (input : Env base target) :
    (indexHead (shape := shape) targetEnvironment).eval (index, input) = index := by
  simp only [indexHead, Exact.Plan.ChurchValue.eval, phrase_eval, Var.get] <;> rfl

end Tensor

/-! ### The vector volume -/

/-- A vector of `n` reals, Church's `ℝ^[n]`. -/
abbrev vector (dimension : Nat) : FirstOrder (.tensor [dimension] (.real .all)) :=
  .tensor [dimension] (.real .all)

/-- A point of `n` coordinates as a tensor of shape `[n]`. -/
def toTensor (dimension : Nat) (point : Fin dimension → Carrier) :
    (Ty.tensor [dimension] (.real .all)).denote base :=
  fun index => Carrier.Stock.Real.realLift (point index.1)

/-- A tensor of shape `[n]` as a point of `n` coordinates. -/
def fromTensor (dimension : Nat) (tensor : (Ty.tensor [dimension] (.real .all)).denote base) :
    Fin dimension → Carrier :=
  fun index => (tensor (index, ())).val

theorem toTensor_measurable (dimension : Nat) :
    MeasurableMap (Space.pi (fun _ : Fin dimension => borel)) (vector dimension).space
      (toTensor dimension) :=
  Space.pi_measurable fun index =>
    MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
      (Space.coordinate_measurable (fun _ : Fin dimension => borel) index.1)

theorem fromTensor_measurable (dimension : Nat) :
    MeasurableMap (vector dimension).space (Space.pi (fun _ : Fin dimension => borel))
      (fromTensor dimension) :=
  Space.pi_measurable fun index =>
    MeasurableMap.comp (Carrier.Stock.Real.refinedInclusion .all).measurable
      (Space.coordinate_measurable (fun _ : Shape.Index [dimension] => (FirstOrder.real .all).space)
        (index, ()))

/-- The stock reference on `ℝ^[n]` is Probability's `n`-coordinate volume, reindexed
from `Fin n` to Church's `Fin n × Unit`. -/
theorem vectorStock_eq (dimension : Nat) :
    (Carrier.Stock.Real.real.tensor [dimension]).measure =
      (volumePi dimension).map (toTensor dimension) (toTensor_measurable dimension) := by
  have lanes : Kernel.finProduct dimension
        (fun _ => Kernel.const (Space.discrete Unit) Carrier.Stock.Real.real.measure)
        (fun _ => Kernel.IsSFinite.const _ Carrier.Stock.Real.real.finite) () =
      Kernel.finProduct dimension
        (fun _ =>
          (Kernel.const (Space.discrete Unit) volume).map Carrier.Stock.Real.realLift
            Carrier.Stock.Real.realLift_measurable)
        (fun _ =>
          (Kernel.IsSFinite.const _ volumeSFinite).map Carrier.Stock.Real.realLift
            Carrier.Stock.Real.realLift_measurable)
        () :=
    Kernel.finProduct_congr_at dimension _ _ _ _ () ()
      fun _ => by
        rw [Kernel.map_apply, Kernel.const_apply, Kernel.const_apply,
          Carrier.Stock.Real.real_eq_map]
  change (Carrier.Stock.Real.real.finPower dimension).measure.map
      (fun table (index : Shape.Index [dimension]) => table index.1) _ = _
  rw [← Carrier.Stock.Discrete.MeasureData.finPower_eq (Space.discrete Unit) Carrier.Stock.Real.real
      dimension (),
    lanes, Kernel.finProduct_map_apply, finProduct_const_volume]
  exact Measure.map_comp _ _ _ _ _

/-- Lebesgue measure on `ℝ^[n]`: the stock reference, whose translation and
reflection invariance is Probability's `n`-coordinate volume's, reindexed from
`Fin n` to Church's `Fin n × Unit`. -/
noncomputable def vectorVolume (dimension : Nat) : InvariantVolume (vector dimension).space :=
  let moved := (InvariantVolume.pi dimension).transport (toTensor dimension) (fromTensor dimension)
    (toTensor_measurable dimension) (fromTensor_measurable dimension) (fun _ => rfl) (fun _ => rfl)
  { moved with
    measure := (Carrier.Stock.Real.real.tensor [dimension]).measure
    finite := (Carrier.Stock.Real.real.tensor [dimension]).finite
    translate := fun shift set measurable => by
      rw [vectorStock_eq]
      exact moved.translate shift set measurable
    reflect := fun set measurable => by
      rw [vectorStock_eq]
      exact moved.reflect set measurable }

/-! ### Products of kernels with densities

Church's `GradedKernel.finProduct` is Probability's `Kernel.finProduct` at every
input, so Probability's product certificate applies to it. A shape's product is
the finite product over its positions read back as a table
(`GradedKernel.product_flat`), and that reading has an inverse, so the
certificate follows it. The density is the product of
the factors' densities in enumeration order, which is the order Church's
`reduce .prod` multiplies in. -/

section Products

variable {carrier result : Type} {source : Space carrier} {target : Space result}

/-- Church's finite product is Probability's at every input. -/
theorem GradedKernel.finProduct_apply {grade : Grade} :
    (extent : Nat) →
      (family : Fin extent → GradedKernel source target grade) →
      (input : carrier) →
      (GradedKernel.finProduct extent family).kernel input =
        Kernel.finProduct extent (fun lane => (family lane).kernel)
          (fun lane => (family lane).sfinite) input
  | 0, _, _ =>
      (Kernel.finProduct_dirac 0 _ _ (values := fun lane => lane.elim0) fun lane => lane.elim0).symm
  | extent + 1, family, input => by
      change ((GradedKernel.pair (family 0)
        (GradedKernel.finProduct extent fun lane => family lane.succ)).kernel input).map _ _ = _
      rw [GradedKernel.pair_apply, Kernel.finProduct_succ_apply,
        Measure.prod_congr_right _ _
          ((Kernel.IsSFinite.finProduct extent _ fun lane => (family lane.succ).sfinite).measure
            input)
          (GradedKernel.finProduct_apply extent (fun lane => family lane.succ) input)]

/-- Reading a table over a shape's indices back as a tuple over its positions
is measurable. -/
theorem unpositions_measurable (shape : Shape) :
    MeasurableMap (Space.pi fun _ : Shape.Index shape => target)
      (Space.pi fun _ : Fin (Shape.size shape) => target)
      (fun table place => table (Shape.unposition shape place)) :=
  Space.pi_measurable fun place =>
    Space.coordinate_measurable (fun _ : Shape.Index shape => target) (Shape.unposition shape place)

/-- A shaped product of kernels with densities has, against the shaped product
of their references, a density. `productDerivative_density` reads it as the
product of the factors' densities. -/
noncomputable def productDerivative {grade other : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel source target grade)
    (reference : Shape.Index shape → GradedKernel source target other)
    (derivative : ∀ index,
      Kernel.RadonNikodymDerivative (family index).kernel (reference index).kernel) :
    Kernel.RadonNikodymDerivative (GradedKernel.product shape family).kernel
      (GradedKernel.product shape reference).kernel :=
  let lanes := Kernel.RadonNikodymDerivative.finProduct (Shape.size shape)
    (fun place => (family (Shape.unposition shape place)).sfinite)
    (fun place => (reference (Shape.unposition shape place)).sfinite)
    fun place => derivative (Shape.unposition shape place)
  Exact.Plan.transportReference
    (Exact.Plan.transportDerivative
      (lanes.map (RePPL.Ch.Carrier.Kernel.GradedKernel.readPositions shape)
        (RePPL.Ch.Carrier.Kernel.GradedKernel.readPositions_measurable shape)
        (fun table place => table (Shape.unposition shape place)) (unpositions_measurable shape)
        fun flat => funext fun place => congrArg flat (Shape.position_unposition shape place))
      (Kernel.ext fun input => by
        rw [Kernel.map_apply, RePPL.Ch.Carrier.Kernel.GradedKernel.product_flat,
          GradedKernel.finProduct_apply]))
    (Kernel.ext fun input => by
      rw [Kernel.map_apply, RePPL.Ch.Carrier.Kernel.GradedKernel.product_flat,
        GradedKernel.finProduct_apply])

/-- The lane product is the product in lane order. -/
private theorem finProductDensity_eq_foldr {α β : Type} :
    (extent : Nat) →
      (density : Fin extent → α → β → ENNReal) →
      (input : α) →
      (point : Fin extent → β) →
      Kernel.finProductDensity extent density input point =
        (List.finRange extent).foldr
          (fun lane total => ENNReal.mul (density lane input (point lane)) total) ENNReal.one
  | 0, _, _, _ => rfl
  | extent + 1, density, input, point => by
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
      exact congrArg (ENNReal.mul _)
        (finProductDensity_eq_foldr extent (fun lane => density lane.succ) input fun lane =>
          point lane.succ)

/-- The shaped product's density is the product of the factors' densities, in
enumeration order. -/
theorem productDerivative_density {grade other : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel source target grade)
    (reference : Shape.Index shape → GradedKernel source target other)
    (derivative : ∀ index,
      Kernel.RadonNikodymDerivative (family index).kernel (reference index).kernel)
    (input : carrier) (table : Shape.Index shape → result) :
    (productDerivative shape family reference derivative).density input table =
      Shape.fold ENNReal.mul ENNReal.one
        (fun index => (derivative index).density input (table index)) := by
  change Kernel.finProductDensity (Shape.size shape)
      (fun place => (derivative (Shape.unposition shape place)).density) input
      (fun place => table (Shape.unposition shape place)) = _
  rw [finProductDensity_eq_foldr]
  unfold Shape.fold
  rw [Shape.enumerate_positions,
    show List.ofFn (Shape.unposition shape) =
        (List.finRange (Shape.size shape)).map (Shape.unposition shape) from List.map_ofFn.symm,
    List.foldr_map]

end Products

/-! ### The `vmap` certificate -/

section Certificate

variable {α : Type} {source : Space α} {context : Ctx} {argument ty : Ty} {shape : Shape}

variable {grade : Grade} {environment : FirstOrderContext context} {elementType : FirstOrder ty}
  {values : context ⊢ argument^shape} {body : Code (argument :: context) grade ty}

/-- The body's environment at a parameter and an index: that index's entry of
the tensor, above the encoded parameter. -/
noncomputable def vmapEncode (values : context ⊢ argument^shape) {pure : Pure values}
    (encode : α → Env base context) (pair : α × Shape.Index shape) :
    Env base (argument :: context) :=
  (values.eval base pure (encode pair.1) pair.2, encode pair.1)

theorem vmapEncode_measurable (argumentType : FirstOrder argument) {pure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {encode : α → Env base context} (measurable : MeasurableMap source environment.space encode) :
    MeasurableMap (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons argumentType environment).space
      (vmapEncode values encode (pure := pure)) := by
  let delivered : Exact.Plan.ChurchValue environment (.tensor shape argumentType) :=
    ⟨values, ⟨pure, valuesMeasurable⟩⟩
  let entry := indexValue (elementType := argumentType) (delivered.weaken (.index shape))
    (indexHead environment)
  have swapped : MeasurableMap (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons (.index shape) environment).space
      (fun pair => (pair.2, encode pair.1)) :=
    Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp measurable (Space.first_measurable _ _))
  have reads : (fun pair : α × Shape.Index shape => entry.eval (pair.2, encode pair.1)) =
      fun pair => values.eval base pure (encode pair.1) pair.2 := by
    funext pair
    simp only [entry, indexValue_eval, indexHead_eval]
    exact congrFun (delivered.weaken_eval (.index shape) pair.2 (encode pair.1)) pair.2
  have entryMeasurable : MeasurableMap (Space.product source (Space.discrete (Shape.Index shape)))
      argumentType.space (fun pair => values.eval base pure (encode pair.1) pair.2) := by
    rw [← reads]
    exact MeasurableMap.comp entry.evidence.measurable swapped
  have paired : MeasurableMap (Space.product source (Space.discrete (Shape.Index shape)))
      (Space.product argumentType.space environment.space)
      (fun pair => (values.eval base pure (encode pair.1) pair.2, encode pair.1)) :=
    Space.pair_measurable entryMeasurable
      (MeasurableMap.comp measurable (Space.first_measurable _ _))
  exact fun {_} => paired

/-- Pairing a parameter with a fixed index is measurable. -/
theorem pairAt_measurable (index : Shape.Index shape) :
    MeasurableMap source (Space.product source (Space.discrete (Shape.Index shape)))
      (fun parameter => (parameter, index)) :=
  Space.pair_measurable (MeasurableMap.identity source)
    (MeasurableMap.constant source (Space.discrete (Shape.Index shape)) index)

/-- The body reference read at one index. -/
noncomputable def referenceLane {β : Type} {target : Space β}
    (reference : Kernel (Space.product source (Space.discrete (Shape.Index shape))) target)
    (referenceFinite : Kernel.IsSFinite reference) (index : Shape.Index shape) :
    GradedKernel source target .sfin where
  kernel := reference.precomp (fun parameter => (parameter, index)) (pairAt_measurable index)
  sfinite := referenceFinite.precomp _ (pairAt_measurable index)
  probability := fun same => by cases same

/-- The product of a body reference over a shape's indices: the reference a
`vmap`'s density is against. -/
noncomputable def vmapReference {β : Type} {target : Space β} (shape : Shape)
    (reference : Kernel (Space.product source (Space.discrete (Shape.Index shape))) target)
    (referenceFinite : Kernel.IsSFinite reference) :
    Kernel source (Space.pi fun _ : Shape.Index shape => target) :=
  (GradedKernel.product shape (referenceLane reference referenceFinite)).kernel

/-- The density of `vmap values body` at a tensor: the product over indices of
the body's density at that index's entry. The measurability evidence names the
tensor mapped over, which the density's code reads. -/
noncomputable def vmapDensity (argumentType : FirstOrder argument) {pure : Pure values}
    (_valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (inner : α × Shape.Index shape → ty.denote base → ENNReal) :
    α → (Shape.Index shape → ty.denote base) → ENNReal :=
  fun parameter table =>
    Shape.fold ENNReal.mul ENNReal.one fun index => inner (parameter, index) (table index)

/-- A derivative with its density replaced by a pointwise equal one. -/
def redensity {β : Type} {target : Space β} {kernel reference : Kernel source target}
    (derivative : Kernel.RadonNikodymDerivative kernel reference) (density : α → β → ENNReal)
    (same : ∀ input output, derivative.density input output = density input output) :
    Kernel.RadonNikodymDerivative kernel reference where
  density := density
  density_measurable := by
    have equal : derivative.density = density := funext fun input => funext (same input)
    exact equal ▸ derivative.density_measurable
  reconstruct := by
    have equal : derivative.density = density := funext fun input => funext (same input)
    exact equal ▸ derivative.reconstruct

/-- A `vmap` whose body has a density against a reference has, against the
product of that reference over the indices, the product of the body's
densities. The body's density is asked at `vmapEncode`, the body's environment
at each parameter and index. -/
noncomputable def vmapDerivative (argumentType : FirstOrder argument) {pure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.tensor shape elementType) (.vmap values body))
    (bodyInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) elementType body)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {reference : Kernel (Space.product source (Space.discrete (Shape.Index shape)))
      elementType.space}
    (referenceFinite : Kernel.IsSFinite reference)
    (inner : Kernel.RadonNikodymDerivative
      (bodyInterpretation.kernel.precomp (vmapEncode values encode (pure := pure))
        (vmapEncode_measurable argumentType valuesMeasurable measurable))
      reference) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (vmapReference shape reference referenceFinite) :=
  have encodeMeasurable : MeasurableMap (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons argumentType environment).space
      (vmapEncode values encode (pure := pure)) :=
    vmapEncode_measurable argumentType valuesMeasurable measurable
  let lane : Shape.Index shape → GradedKernel source elementType.space grade := fun index =>
    GradedKernel.precomp bodyInterpretation.graded
      (fun parameter => vmapEncode values encode (pure := pure) (parameter, index))
      (MeasurableMap.comp encodeMeasurable (pairAt_measurable index))
  let laneDerivative := fun index =>
    Exact.Plan.transportDerivative (other := (lane index).kernel)
      (inner.precomp (fun parameter => (parameter, index)) (pairAt_measurable index))
      (Kernel.ext fun _ => rfl)
  let product := productDerivative shape lane (referenceLane reference referenceFinite)
    laneDerivative
  redensity (Exact.Plan.transportDerivative product (Kernel.ext fun parameter => by
      rw [Kernel.precomp_apply,
        Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_vmap_apply argumentType
          interpretation bodyInterpretation pure]
      exact (GradedKernel.product_congr_at shape _ _ (encode parameter) parameter fun _ =>
        rfl).symm)) (vmapDensity argumentType valuesMeasurable inner.density)
    (fun parameter table => productDerivative_density shape lane
      (referenceLane reference referenceFinite) laneDerivative parameter table)

/-- Lebesgue measure read at every index of `[n]` is Lebesgue measure on
`ℝ^[n]`. -/
theorem vmapReference_volume (dimension : Nat) :
    vmapReference (source := source) [dimension]
        (Kernel.const (Space.product source (Space.discrete (Shape.Index [dimension])))
          Carrier.Stock.Real.real.measure)
        (Kernel.IsSFinite.const _ Carrier.Stock.Real.real.finite) =
      Kernel.const source (vectorVolume dimension).measure := by
  let lane : Shape.Index [dimension] → GradedKernel source (FirstOrder.real .all).space .sfin :=
    referenceLane
      (Kernel.const (Space.product source (Space.discrete (Shape.Index [dimension])))
        Carrier.Stock.Real.real.measure)
      (Kernel.IsSFinite.const _ Carrier.Stock.Real.real.finite)
  apply Kernel.ext
  intro parameter
  have lanes : Kernel.finProduct (Shape.size [dimension])
        (fun place => (lane (Shape.unposition [dimension] place)).kernel)
        (fun place => (lane (Shape.unposition [dimension] place)).sfinite) parameter =
      Kernel.finProduct dimension
        (fun _ => (Kernel.const source volume).map Carrier.Stock.Real.realLift
          Carrier.Stock.Real.realLift_measurable)
        (fun _ => (Kernel.IsSFinite.const source volumeSFinite).map Carrier.Stock.Real.realLift
          Carrier.Stock.Real.realLift_measurable)
        parameter := Kernel.finProduct_congr_at dimension _ _ _ _ parameter parameter fun _ => by
    show (Kernel.const source Carrier.Stock.Real.real.measure) parameter = _
    rw [Kernel.map_apply, Kernel.const_apply, Kernel.const_apply, Carrier.Stock.Real.real_eq_map]
  change (GradedKernel.product [dimension] lane).kernel parameter =
    (Carrier.Stock.Real.real.tensor [dimension]).measure
  rw [RePPL.Ch.Carrier.Kernel.GradedKernel.product_flat, vectorStock_eq,
    GradedKernel.finProduct_apply, lanes, Kernel.finProduct_map_apply, finProduct_const_volume]
  exact Measure.map_comp _ _ _ _ _

/-- A `vmap` over `[n]` whose body has a density against Lebesgue measure has,
against Lebesgue measure on `ℝ^[n]`, the product of the body's densities. -/
@[church]
noncomputable def vmapVolumeDerivative (dimension : Nat) {values : context ⊢ argument^[dimension]}
    {body : Code (argument :: context) grade (.real .all)} (argumentType : FirstOrder argument)
    {pure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor [dimension] argumentType) values pure)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (vector dimension) (.vmap values body))
    (bodyInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) (.real .all) body)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (inner : Kernel.RadonNikodymDerivative
      (bodyInterpretation.kernel.precomp (vmapEncode values encode (pure := pure))
        (vmapEncode_measurable argumentType valuesMeasurable measurable))
      (Kernel.const _ Carrier.Stock.Real.real.measure)) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (vectorVolume dimension).measure) where
  density := vmapDensity argumentType valuesMeasurable inner.density
  density_measurable :=
    (Exact.Plan.transportReference
      (vmapDerivative (elementType := (.real .all)) argumentType valuesMeasurable interpretation
        bodyInterpretation encode measurable
        (Kernel.IsSFinite.const _ Carrier.Stock.Real.real.finite) inner)
      (vmapReference_volume dimension)).density_measurable
  reconstruct :=
    (Exact.Plan.transportReference
      (vmapDerivative (elementType := (.real .all)) argumentType valuesMeasurable interpretation
        bodyInterpretation encode measurable
        (Kernel.IsSFinite.const _ Carrier.Stock.Real.real.finite) inner)
      (vmapReference_volume dimension)).reconstruct

end Certificate

/-! ### The density as Church code -/

section Realizer

variable {α : Type} {context : Ctx} {argument ty : Ty} {shape : Shape}
  {environment : FirstOrderContext context}

/-- Variables two binders down. -/
def beneathTwo {first second : Ty} : Renaming context (first :: second :: context) :=
  fun boundVar => .tail (.tail boundVar)

@[simp] theorem beneathTwo_eval {first second : Ty} (a : first.denote base) (b : second.denote base)
    (input : Env base context) :
    Renaming.eval base (beneathTwo (context := context) (first := first) (second := second))
        ((a, (b, input)) : Env base (first :: second :: context)) = input := by
  apply Env.ext
  intro selected boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  simp [beneathTwo, Var.get]

/-- One index of a `vmap`'s density code: bind that index's entry of the mapped
tensor and of the point, then run the body's density code. -/
def vmapDensityEntry (values : context ⊢ argument^shape)
    (inner : Code (ty :: argument :: context) .prob (.real .nonneg)) :
    Code (.index shape :: .tensor shape ty :: context) .prob (.real .nonneg) :=
  ch% point, index ⊢ do
    let entry ← pure ((values.rename beneathTwo)[index])
    let selected ← pure point[index]
    inner.rename (Renaming.lift (Renaming.lift beneathTwo))

/-- The density code of `vmap values body` from the body's: run it at every
index, then multiply the results. -/
def vmapDensityCode (values : context ⊢ argument^shape)
    (inner : Code (ty :: argument :: context) .prob (.real .nonneg)) :
    (context, .tensor shape ty) ⊢ Prob ℝ≥0 :=
  ch% do
    let weights ← vmap (tabulate fun (index : Fin shape) => index) fun index =>
      vmapDensityEntry values inner
    pure (product weights)

section FirstOrderReading

variable {argumentType : FirstOrder argument} {elementType : FirstOrder ty}
  {values : context ⊢ argument^shape} {pure : Pure values}
  (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
  {inner : Code (ty :: argument :: context) .prob (.real .nonneg)}
  (innerInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
    (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
    (.real .nonneg) inner)

/-- The safe reading of one index of the density code. -/
theorem vmapEntryInterpretation (pure : Pure values)
    (innerInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      (.real .nonneg) inner) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.index shape)
        (FirstOrderContext.cons (.tensor shape elementType) environment))
      (.real .nonneg) (vmapDensityEntry values inner) :=
  (⟨Meaning.Safe.ret (Meaning.Safe.of_pure
      (phrase := (.tensorIndex (values.rename beneathTwo) (.var .head) : Val
        (.index shape :: .tensor shape ty :: context) argument))
      (by
        change ((values.rename beneathTwo).admitted && true) = true
        rw [Bool.and_true]
        exact (values.admitted_rename _).trans pure) (region := _))⟩ :
      Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (FirstOrderContext.cons (.index shape)
          (FirstOrderContext.cons (.tensor shape elementType) environment))
        argumentType (.ret (.tensorIndex (values.rename beneathTwo) (.var .head)))).bind
    ((Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (o := elementType)
        (e := FirstOrderContext.cons argumentType
          (FirstOrderContext.cons (.index shape)
            (FirstOrderContext.cons (.tensor shape elementType) environment)))
        (value := .tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head))) (by
          change (ty.total && true) = true
          rw [elementType.total]
          rfl)).bind (innerInterpretation.rename (Renaming.lift (Renaming.lift beneathTwo)) _))

/-- One index of the density code runs the body's density code at that index's
entries. -/
theorem vmapEntryInterpretation_apply (pure : Pure values)
    (innerInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      (.real .nonneg) inner)
    (index : Shape.Index shape) (point : Shape.Index shape → ty.denote base)
    (input : Env base context) :
    (vmapEntryInterpretation (environment := environment) (argumentType := argumentType)
          (elementType := elementType) pure innerInterpretation).kernel
        (index, (point, input)) =
      innerInterpretation.kernel (point index, (values.eval base pure input index, input)) := by
  let target := FirstOrderContext.cons (.index shape)
    (FirstOrderContext.cons (.tensor shape elementType) environment)
  let firstPure : Core.Pure (.tensorIndex (values.rename beneathTwo) (.var .head) : Val
    (.index shape :: .tensor shape ty :: context) argument) := by
    change ((values.rename beneathTwo).admitted && true) = true
    rw [Bool.and_true]
    exact (values.admitted_rename _).trans pure
  let secondPure : Core.Pure (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head)) : Val
    (argument :: .index shape :: .tensor shape ty :: context) ty) := by
    change (ty.total && true) = true
    rw [elementType.total]
    rfl
  let firstReading : Meaning.Safe.FirstOrder.FirstOrderInterpretation target argumentType
      (.ret (.tensorIndex (values.rename beneathTwo) (.var .head))) :=
    ⟨Meaning.Safe.ret (Meaning.Safe.of_pure firstPure (region := _))⟩
  let secondReading := Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
    (e := FirstOrderContext.cons argumentType target) (o := elementType) secondPure
  let renamed := innerInterpretation.rename (Renaming.lift (Renaming.lift beneathTwo))
    (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType target))
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_point argumentType
      (vmapEntryInterpretation (environment := environment) (argumentType := argumentType)
        (elementType := elementType) pure innerInterpretation)
      firstReading (secondReading.bind renamed)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval firstPure firstReading
        (index, (point, input)))).trans
    ?_
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_point elementType
      (secondReading.bind renamed) secondReading renamed
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval secondPure secondReading
        ((.tensorIndex (values.rename beneathTwo) (.var .head) : Val
              (.index shape :: .tensor shape ty :: context) argument).eval
            base firstPure (index, (point, input)),
          index, point, input))).trans
    ?_
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply renamed
      innerInterpretation _).trans
    ?_
  rw [Renaming.eval_lift, Renaming.eval_lift, beneathTwo_eval]
  have renamed : ∀ renamedPure,
      Phrase.eval base
          (values.rename (beneathTwo (first := Ty.index shape) (second := Ty.tensor shape ty)))
          renamedPure
          ((index, (point, input)) : Env base (Ty.index shape :: Ty.tensor shape ty :: context)) =
        values.eval base pure input := by
    intro renamedPure
    rw [Phrase.eval_rename]
    simp only [JDen.comap, beneathTwo_eval]
  simp only [phrase_eval, Var.get]
  change innerInterpretation.kernel (point index,
    ((values.rename (beneathTwo (first := Ty.index shape) (second := Ty.tensor shape ty))).eval
      base _ ((index, (point, input)) : Env base (Ty.index shape :: Ty.tensor shape ty :: context))
      index, input)) = _
  rw [renamed]

/-- The safe reading of the density code. -/
theorem vmapDensityInterpretation (pure : Pure values)
    (innerInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      (.real .nonneg) inner) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.tensor shape elementType) environment) (.real .nonneg)
      (vmapDensityCode values inner) :=
  (Meaning.Safe.FirstOrder.FirstOrderInterpretation.vmap (.index shape)
      (values := .tabulate (.var .head)) rfl
      (vmapEntryInterpretation (environment := environment) (argumentType := argumentType)
        (elementType := elementType) pure innerInterpretation)).bind
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (o := (.real .nonneg))
      (e := FirstOrderContext.cons (.tensor shape (.real .nonneg))
        (FirstOrderContext.cons (.tensor shape elementType) environment))
      (value := .reduce .prod (.real .nonneg rfl) (.var .head)) rfl)

/-- When the body's density code returns a weight at every index, the density
code returns their product. -/
theorem vmapDensityInterpretation_apply (pure : Pure values)
    (innerInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      (.real .nonneg) inner)
    (weight : Shape.Index shape → NNReal) (point : Shape.Index shape → ty.denote base)
    (input : Env base context)
    (entries : ∀ index,
      innerInterpretation.kernel (point index, (values.eval base pure input index, input)) =
        Measure.dirac (FirstOrder.real .nonneg).space (weight index)) :
    (vmapDensityInterpretation (environment := environment) (argumentType := argumentType)
          (elementType := elementType) pure innerInterpretation).kernel
        (point, input) =
      Measure.dirac (FirstOrder.real .nonneg).space
        (base.reduce .prod (.real .nonneg rfl) weight) := by
  let delivered := vmapDensityInterpretation (environment := environment)
    (argumentType := argumentType) (elementType := elementType) pure innerInterpretation
  let entry := vmapEntryInterpretation (environment := environment) (argumentType := argumentType)
    (elementType := elementType) pure innerInterpretation
  let mapped := Meaning.Safe.FirstOrder.FirstOrderInterpretation.vmap
    (e := FirstOrderContext.cons (.tensor shape elementType) environment) (.index shape)
    (values := .tabulate (.var .head)) rfl entry
  let multiply := Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (o := (.real .nonneg))
    (e := FirstOrderContext.cons (.tensor shape (.real .nonneg))
      (FirstOrderContext.cons (.tensor shape elementType) environment))
    (value := .reduce .prod (.real .nonneg rfl) (.var .head)) rfl
  have mappedLaw : mapped.kernel (point, input) =
      Measure.dirac (FirstOrder.tensor shape (FirstOrder.real .nonneg)).space weight := by
    rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_vmap_apply (.index shape) mapped
        entry rfl]
    refine GradedKernel.product_dirac shape _ fun index => ?_
    dsimp only [GradedKernel.precomp, Kernel.precomp]
    simp only [phrase_eval, Var.get]
    exact (vmapEntryInterpretation_apply (environment := environment) (argumentType := argumentType)
        (elementType := elementType) pure innerInterpretation index point input).trans
      (entries index)
  exact (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_point
      (.tensor shape (.real .nonneg)) delivered mapped multiply mappedLaw).trans
    ((Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval rfl multiply
        (weight, (point, input))).trans
      (by simp only [phrase_eval, Var.get]))

end FirstOrderReading

/-- A product of nonnegative reals, read in the extended reals, is the product
of the readings. -/
private theorem finite_fold_mul {ι : Type} (factor : ι → NNReal) (list : List ι) :
    ENNReal.finite (list.foldr (fun index total => NNReal.mul (factor index) total)
        (NNReal.ofRat 1 (by decide))) =
      list.foldr (fun index total => ENNReal.mul (ENNReal.finite (factor index)) total)
        ENNReal.one := by
  induction list with
  | nil => exact congrArg ENNReal.finite NNReal.ofRat_one
  | cons head tail induction =>
      simp only [List.foldr_cons]
      rw [← induction]
      exact (ENNReal.finite_mul_finite _ _).symm

/-- The body's density code, run at every index and multiplied, delivers the
`vmap`'s density. -/
@[church, macro_inline]
def vmapRealizer {argumentType : FirstOrder argument} {elementType : FirstOrder ty}
    {values : context ⊢ argument^shape} {pure : Pure values}
    {valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure}
    {encode : α → Env base context} {inner : α × Shape.Index shape → ty.denote base → ENNReal}
    (innerRealizer : Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode (FirstOrderContext.cons argumentType environment)
        elementType (vmapEncode values encode (pure := pure)))
      inner) :
    Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode environment (.tensor shape elementType) encode)
      (vmapDensity argumentType valuesMeasurable inner) where
  exhibit := vmapDensityCode values innerRealizer.exhibit
  realization := by
    obtain ⟨weight, ⟨innerInterpretation, law⟩, agreement⟩ := innerRealizer.realization
    refine ⟨fun pair =>
        base.reduce .prod (.real .nonneg rfl) fun index => weight ((pair.1, index), pair.2 index),
      ⟨vmapDensityInterpretation (environment := environment) (argumentType := argumentType)
          (elementType := elementType) pure innerInterpretation,
        fun pair => ?_⟩,
      ?_⟩
    · exact vmapDensityInterpretation_apply (environment := environment)
        (argumentType := argumentType) (elementType := elementType) pure innerInterpretation _
        pair.2 (encode pair.1) fun index => law ((pair.1, index), pair.2 index)
    · intro parameter table
      change ENNReal.finite (Shape.fold NNReal.mul (NNReal.ofRat 1 (by decide)) _) =
        Shape.fold ENNReal.mul ENNReal.one _
      unfold Shape.fold
      rw [finite_fold_mul]
      congr 1
      funext index total
      rw [agreement]

end Realizer

end RePPL.Inference.Density.Densities.Vmap
