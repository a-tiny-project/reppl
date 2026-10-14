import RePPL.Ag.Continuous.Registry
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ch.Semantics.Renaming
import Problib.Measure.Kernel.RadonNikodym.Product
import Problib.Measure.Real.Invariant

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
  It asks the body's density at the chosen interpretation, whose type keeps the
  body as written, so a registered certificate for the body's call still
  matches.
* `vmapRealizer` delivers the density as Church code: it `vmap`s the body's
  density code over the indices and multiplies the results with
  `reduce .prod`.

The kernel fact is Problib's `RadonNikodymDerivative.finProduct`, folded over
the shape here as Church's `GradedKernel.product` folds it (`productDerivative`).

This file also owns tensor values (`tabulateValue`, `indexValue`) and Lebesgue
measure on `ℝ^[n]` (`vectorVolume`), which the HMC template on vectors reads.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Measure (InvariantVolume)
open Ch Ch.Semantics

/-! ### Tensor values -/

section Tensor

variable {target : Ctx} {targetEnvironment : FirstOrderContext target} {shape : Shape}
  {element : Ty} {elementType : FirstOrder element}

/-- A tensor from its entries: `body` reads the index at its head. -/
def tabulateValue (body : ChurchValue (FirstOrderContext.cons (.index shape) targetEnvironment)
    elementType) : ChurchValue targetEnvironment (.tensor shape elementType) :=
  ⟨.tabulate body.value, ⟨_, ValueMeasurable.tabulate body.evidence.measurable⟩⟩

/-- A tensor's entry at an index. -/
def indexValue (tensor : ChurchValue targetEnvironment (.tensor shape elementType))
    (index : ChurchValue targetEnvironment (.index shape)) :
    ChurchValue targetEnvironment elementType :=
  ⟨.tensorIndex tensor.value index.value,
    ⟨_, ValueMeasurable.tensorIndex tensor.evidence.measurable index.evidence.measurable⟩⟩

/-- The index at the head. -/
def indexHead (targetEnvironment : FirstOrderContext target) : ChurchValue (FirstOrderContext.cons (.index shape) targetEnvironment)
    (.index shape) :=
  ⟨.var .head, ⟨_, ValueMeasurable.var _ _⟩⟩

theorem tabulateValue_eval (body : ChurchValue
      (FirstOrderContext.cons (.index shape) targetEnvironment) elementType)
    (input : Env base target) :
    (tabulateValue (targetEnvironment := targetEnvironment) (elementType := elementType) body).eval
      input = fun index => body.eval (index, input) :=
  rfl

theorem indexValue_eval (tensor : ChurchValue targetEnvironment (.tensor shape elementType))
    (index : ChurchValue targetEnvironment (.index shape)) (input : Env base target) :
    (indexValue (targetEnvironment := targetEnvironment) (elementType := elementType) tensor
      index).eval input = tensor.eval input (index.eval input) :=
  rfl

theorem indexHead_eval (index : Shape.Index shape) (input : Env base target) :
    (indexHead (shape := shape) targetEnvironment).eval (index, input) = index :=
  rfl

end Tensor

/-! ### The vector volume -/

/-- A vector of `n` reals, Church's `ℝ^[n]`. -/
abbrev vector (dimension : Nat) : FirstOrder (.tensor [dimension] .real) :=
  .tensor [dimension] .real

/-- A point of `n` coordinates as a tensor of shape `[n]`. -/
def toTensor (dimension : Nat) (point : Fin dimension → Carrier) :
    Shape.Index [dimension] → Carrier :=
  fun index => point index.1

/-- A tensor of shape `[n]` as a point of `n` coordinates. -/
def fromTensor (dimension : Nat) (tensor : Shape.Index [dimension] → Carrier) :
    Fin dimension → Carrier :=
  fun index => tensor (index, ())

theorem toTensor_measurable (dimension : Nat) :
    MeasurableMap (Space.pi (fun _ : Fin dimension => borel)) (vector dimension).space
      (toTensor dimension) :=
  Space.pi_measurable fun index =>
    Space.coordinate_measurable (fun _ : Fin dimension => borel) index.1

theorem fromTensor_measurable (dimension : Nat) :
    MeasurableMap (vector dimension).space (Space.pi (fun _ : Fin dimension => borel))
      (fromTensor dimension) :=
  Space.pi_measurable fun index =>
    Space.coordinate_measurable (fun _ : Shape.Index [dimension] => borel) (index, ())

/-- Lebesgue measure on `ℝ^[n]`: Problib's `n`-coordinate volume, reindexed
from `Fin n` to Church's `Fin n × Unit`. -/
noncomputable def vectorVolume (dimension : Nat) : InvariantVolume (vector dimension).space :=
  (InvariantVolume.pi dimension).transport (toTensor dimension) (fromTensor dimension)
    (toTensor_measurable dimension) (fromTensor_measurable dimension) (fun _ => rfl)
    (fun _ => rfl)


/-! ### Products of kernels with densities

Church's `GradedKernel.finProduct` is Problib's `Kernel.finProduct` at every
input, so Problib's product certificate applies to it. A shape folds finite
products and reindexes the table (`GradedKernel.product`), and a reindexing has
an inverse, so the certificate follows the fold. The density is the product of
the factors' densities in enumeration order, which is the order Church's
`reduce .prod` multiplies in. -/

section Products

variable {carrier result : Type} {source : Space carrier} {target : Space result}

/-- Church's finite product is Problib's at every input. -/
theorem GradedKernel.finProduct_apply {grade : Grade} :
    (extent : Nat) → (family : Fin extent → GradedKernel source target grade) →
    (input : carrier) →
    (GradedKernel.finProduct extent family).kernel input =
      Kernel.finProduct extent (fun lane => (family lane).kernel)
        (fun lane => (family lane).sfinite) input
  | 0, _, _ => (Kernel.finProduct_dirac 0 _ _ (values := fun lane => lane.elim0)
      fun lane => lane.elim0).symm
  | extent + 1, family, input => by
      change ((GradedKernel.pair (family 0)
        (GradedKernel.finProduct extent fun lane => family lane.succ)).kernel input).map _ _ = _
      rw [GradedKernel.pair_apply, Kernel.finProduct_succ_apply,
        Measure.prod_congr_right _ _
          ((Kernel.IsSFinite.finProduct extent _ fun lane => (family lane.succ).sfinite).measure
            input)
          (GradedKernel.finProduct_apply extent (fun lane => family lane.succ) input)]

/-- A table indexed by a shape's head extent and its rest, read as a tensor. -/
def unreindex {extent : Nat} {rest : Shape} (table : Shape.Index (extent :: rest) → result) :
    Fin extent → Shape.Index rest → result :=
  fun coordinate index => table (coordinate, index)

theorem unreindex_measurable (extent : Nat) (rest : Shape) :
    MeasurableMap (Space.pi fun _ : Shape.Index (extent :: rest) => target)
      (Space.pi fun _ : Fin extent => Space.pi fun _ : Shape.Index rest => target)
      (unreindex (extent := extent) (rest := rest)) :=
  Space.pi_measurable fun coordinate => Space.pi_measurable fun index =>
    Space.coordinate_measurable (fun _ : Shape.Index (extent :: rest) => target)
      (coordinate, index)

/-- A shaped product of kernels with densities has, against the shaped product
of their references, a density. `productDerivative_density` reads it as the
product of the factors' densities. -/
noncomputable def productDerivative {grade other : Grade} :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel source target grade) →
    (reference : Shape.Index shape → GradedKernel source target other) →
    (∀ index, Kernel.RadonNikodymDerivative (family index).kernel (reference index).kernel) →
    Kernel.RadonNikodymDerivative (GradedKernel.product shape family).kernel
      (GradedKernel.product shape reference).kernel
  | [], _, _, derivative =>
      (derivative ()).map (fun value _ => value)
        (Space.pi_measurable fun _ => MeasurableMap.identity target) (fun table => table ())
        (Space.coordinate_measurable (fun _ : Shape.Index [] => target) ()) (fun _ => rfl)
  | extent :: rest, family, reference, derivative =>
      let lanes := Kernel.RadonNikodymDerivative.finProduct extent
        (fun coordinate => (GradedKernel.product rest fun index => family (coordinate, index)).sfinite)
        (fun coordinate =>
          (GradedKernel.product rest fun index => reference (coordinate, index)).sfinite)
        fun coordinate => productDerivative rest _ _ fun index => derivative (coordinate, index)
      let bridged := transportReference
        (transportDerivative lanes (Kernel.ext fun input =>
          (GradedKernel.finProduct_apply extent _ input).symm))
        (Kernel.ext fun input => (GradedKernel.finProduct_apply extent _ input).symm)
      bridged.map (fun (table : Fin extent → Shape.Index rest → result)
          (index : Fin extent × Shape.Index rest) => table index.1 index.2)
        (Space.pi_measurable fun index : Fin extent × Shape.Index rest =>
          MeasurableMap.comp
            (Space.coordinate_measurable (fun _ : Shape.Index rest => target) index.2)
            (Space.coordinate_measurable
              (fun _ : Fin extent => Space.pi fun _ : Shape.Index rest => target) index.1))
        unreindex (unreindex_measurable extent rest) (fun _ => rfl)

/-- A fold of products starting from any value is the fold from one, times
that value. -/
private theorem foldr_mul_start {ι : Type} (factor : ι → ENNReal) (list : List ι)
    (start : ENNReal) :
    list.foldr (fun index total => ENNReal.mul (factor index) total) start =
      ENNReal.mul (list.foldr (fun index total => ENNReal.mul (factor index) total) ENNReal.one)
        start := by
  induction list with
  | nil => exact (ENNReal.one_mul start).symm
  | cons head tail induction =>
      simp only [List.foldr_cons]
      rw [induction, ENNReal.mul_assoc]

/-- A product over a concatenation of lists is the product of the lists'
products. -/
private theorem foldr_mul_flatMap {ι κ : Type} (factor : ι → ENNReal) (outer : List κ)
    (inner : κ → List ι) :
    (outer.flatMap inner).foldr (fun index total => ENNReal.mul (factor index) total)
        ENNReal.one =
      outer.foldr (fun key total => ENNReal.mul
        ((inner key).foldr (fun index total => ENNReal.mul (factor index) total) ENNReal.one)
        total) ENNReal.one := by
  induction outer with
  | nil => rfl
  | cons head tail induction =>
      rw [List.flatMap_cons, List.foldr_append, List.foldr_cons, induction, foldr_mul_start]

/-- The lane product is the product in lane order. -/
private theorem finProductDensity_eq_foldr {α β : Type} :
    (extent : Nat) → (density : Fin extent → α → β → ENNReal) → (input : α) →
    (point : Fin extent → β) →
    Kernel.finProductDensity extent density input point =
      (List.finRange extent).foldr
        (fun lane total => ENNReal.mul (density lane input (point lane)) total) ENNReal.one
  | 0, _, _, _ => rfl
  | extent + 1, density, input, point => by
      rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
      exact congrArg (ENNReal.mul _)
        (finProductDensity_eq_foldr extent (fun lane => density lane.succ) input
          fun lane => point lane.succ)

/-- The shaped product's density is the product of the factors' densities, in
enumeration order. -/
theorem productDerivative_density {grade other : Grade} :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel source target grade) →
    (reference : Shape.Index shape → GradedKernel source target other) →
    (derivative : ∀ index,
      Kernel.RadonNikodymDerivative (family index).kernel (reference index).kernel) →
    (input : carrier) → (table : Shape.Index shape → result) →
    (productDerivative shape family reference derivative).density input table =
      Shape.fold ENNReal.mul ENNReal.one
        (fun index => (derivative index).density input (table index))
  | [], _, _, derivative, input, table => by
      rw [productDerivative]
      exact (ENNReal.mul_one _).symm
  | extent :: rest, family, reference, derivative, input, table => by
      rw [productDerivative]
      change Kernel.finProductDensity extent
          (fun coordinate => (productDerivative rest _ _
            fun index => derivative (coordinate, index)).density) input
          (unreindex table) = _
      rw [finProductDensity_eq_foldr]
      simp only [productDerivative_density rest]
      unfold Shape.fold
      rw [Shape.enumerate, foldr_mul_flatMap]
      simp only [List.foldr_map]
      rfl

end Products

/-! ### The `vmap` certificate -/

section Certificate

variable {α : Type} {source : Space α} {context : Ctx} {argument ty : Ty} {shape : Shape}

/-- `vmap` interpreted from its body. -/
noncomputable def _root_.RePPL.Ch.Semantics.Interpretation.vmap {grade : Grade}
    {environment : FirstOrderContext context} (argumentType : FirstOrder argument)
    {result : FirstOrder ty} {values : context ⊢ argument^shape} {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {body : Code (argument :: context) grade ty}
    (bodyInterpretation :
      Interpretation (FirstOrderContext.cons argumentType environment) result body) :
    Interpretation environment (.tensor shape result) (.vmap values body) :=
  ⟨Meaning.vmap argumentType values measurable bodyInterpretation.meaning,
    Derivation.vmap argumentType measurable bodyInterpretation.derivation⟩

variable {grade : Grade} {environment : FirstOrderContext context} {elementType : FirstOrder ty}
  {values : context ⊢ argument^shape} {body : Code (argument :: context) grade ty}

/-- The entries of an interpreted `vmap` are first-order. -/
theorem _root_.RePPL.Ch.Semantics.Interpretation.vmap_argument {result : FirstOrder (.tensor shape ty)}
    (interpretation : Interpretation environment result (.vmap values body)) :
    FirstOrder argument := by
  obtain ⟨argumentType, _⟩ := interpretation.derivation
  exact argumentType

/-- The tensor an interpreted `vmap` maps over is pure. -/
theorem _root_.RePPL.Ch.Semantics.Interpretation.vmap_pure {result : FirstOrder (.tensor shape ty)}
    (interpretation : Interpretation environment result (.vmap values body)) :
    Pure values := by
  obtain ⟨_, pure, _⟩ := interpretation.derivation
  exact pure

/-- The tensor an interpreted `vmap` maps over is measurable. -/
theorem _root_.RePPL.Ch.Semantics.Interpretation.vmap_measurable {result : FirstOrder (.tensor shape ty)}
    (interpretation : Interpretation environment result (.vmap values body)) :
    ValueMeasurable environment (.tensor shape interpretation.vmap_argument) values
      interpretation.vmap_pure := by
  obtain ⟨_, _, measurable, _⟩ := interpretation.derivation
  exact measurable

/-- An interpreted `vmap` interprets its body, above the entries' type. -/
theorem _root_.RePPL.Ch.Semantics.Interpretation.vmap_body
    (interpretation : Interpretation environment (.tensor shape elementType) (.vmap values body)) :
    Nonempty (Interpretation (FirstOrderContext.cons interpretation.vmap_argument environment)
      elementType body) := by
  obtain ⟨_, _, _, bodyMeaning, bodyDerivation, _⟩ := interpretation.derivation
  exact ⟨⟨bodyMeaning, bodyDerivation⟩⟩

/-- The body's environment at a parameter and an index: that index's entry of
the tensor, above the encoded parameter. -/
noncomputable def vmapEncode (values : context ⊢ argument^shape) {pure : Pure values}
    (encode : α → Env base context) (pair : α × Shape.Index shape) : Env base (argument :: context) :=
  (values.eval base pure (encode pair.1) pair.2, encode pair.1)

theorem vmapEncode_measurable (argumentType : FirstOrder argument) {pure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {encode : α → Env base context} (measurable : MeasurableMap source environment.space encode) :
    MeasurableMap (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons argumentType environment).space
      (vmapEncode values encode (pure := pure)) := by
  let delivered : ChurchValue environment (.tensor shape argumentType) :=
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
noncomputable def vmapDerivative
    (interpretation : Interpretation environment (.tensor shape elementType) (.vmap values body))
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons interpretation.vmap_argument environment) elementType body)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {reference : Kernel (Space.product source (Space.discrete (Shape.Index shape)))
      elementType.space}
    (referenceFinite : Kernel.IsSFinite reference)
    (inner : Kernel.RadonNikodymDerivative
      (⟦bodyInterpretation⟧.precomp (vmapEncode values encode (pure := interpretation.vmap_pure))
        (vmapEncode_measurable interpretation.vmap_argument interpretation.vmap_measurable
          measurable))
      reference) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (vmapReference shape reference referenceFinite) :=
  have encodeMeasurable : MeasurableMap (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons interpretation.vmap_argument environment).space
      (vmapEncode values encode (pure := interpretation.vmap_pure)) :=
    vmapEncode_measurable interpretation.vmap_argument interpretation.vmap_measurable measurable
  let lane : Shape.Index shape → GradedKernel source elementType.space grade := fun index =>
    GradedKernel.precomp
      ⟨bodyInterpretation.meaning.kernel, bodyInterpretation.meaning.sfinite,
        bodyInterpretation.meaning.probability⟩
      (fun parameter => vmapEncode values encode (pure := interpretation.vmap_pure)
        (parameter, index))
      (MeasurableMap.comp encodeMeasurable (pairAt_measurable index))
  let product := productDerivative shape lane (referenceLane reference referenceFinite)
    fun index => transportDerivative
      (derivativePrecomp inner (fun parameter => (parameter, index)) (pairAt_measurable index))
      (Kernel.ext fun _ => rfl)
  redensity
    (transportDerivative product (Kernel.ext fun parameter => by
      rw [Kernel.precomp_apply]
      have same := congrArg (fun kernel => Kernel.toFun kernel (encode parameter))
        (Interpretation.unique interpretation
          (Interpretation.vmap interpretation.vmap_argument interpretation.vmap_measurable
            bodyInterpretation))
      refine Eq.trans ?_ same.symm
      exact (GradedKernel.product_congr_at shape _ _ (encode parameter) parameter
        fun _ => rfl).symm))
    (vmapDensity interpretation.vmap_argument interpretation.vmap_measurable inner.density)
    (fun parameter table => productDerivative_density shape _ _ _ parameter table)

/-- Lebesgue measure read at every index of `[n]` is Lebesgue measure on
`ℝ^[n]`. -/
theorem vmapReference_volume (dimension : Nat) :
    vmapReference (source := source) [dimension]
        (Kernel.const (Space.product source (Space.discrete (Shape.Index [dimension]))) volume)
        (Kernel.IsSFinite.const _ volumeSFinite) =
      Kernel.const source (vectorVolume dimension).measure := by
  let lane : Shape.Index [dimension] → GradedKernel source borel .sfin :=
    referenceLane (Kernel.const (Space.product source (Space.discrete (Shape.Index [dimension])))
      volume) (Kernel.IsSFinite.const _ volumeSFinite)
  let entry := fun (value : Carrier) (_ : Shape.Index []) => value
  have entryMeasurable : MeasurableMap borel (Space.pi fun _ : Shape.Index [] => borel) entry :=
    Space.pi_measurable fun _ => MeasurableMap.identity borel
  apply Kernel.ext
  intro parameter
  have lanes : Kernel.finProduct dimension
        (fun coordinate => (GradedKernel.product [] fun index => lane (coordinate, index)).kernel)
        (fun coordinate => (GradedKernel.product [] fun index => lane (coordinate, index)).sfinite)
        parameter =
      Kernel.finProduct dimension (fun _ => (Kernel.const source volume).map entry entryMeasurable)
        (fun _ => (Kernel.IsSFinite.const source volumeSFinite).map entry entryMeasurable)
        parameter :=
    Kernel.finProduct_congr_at dimension _ _ _ _ parameter parameter fun _ => rfl
  change ((GradedKernel.finProduct dimension fun coordinate =>
      GradedKernel.product [] fun index => lane (coordinate, index)).kernel parameter).map _ _ =
    (volumePi dimension).map (toTensor dimension) (toTensor_measurable dimension)
  rw [GradedKernel.finProduct_apply, lanes, Kernel.finProduct_map_apply,
    finProduct_const_volume, Measure.map_comp]
  rfl

/-- A `vmap` over `[n]` whose body has a density against Lebesgue measure has,
against Lebesgue measure on `ℝ^[n]`, the product of the body's densities. -/
@[church]
noncomputable def vmapVolumeDerivative (dimension : Nat)
    {values : context ⊢ argument^[dimension]} {body : Code (argument :: context) grade .real}
    (interpretation : Interpretation environment (vector dimension) (.vmap values body))
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons interpretation.vmap_argument environment) .real body)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (inner : Kernel.RadonNikodymDerivative
      (⟦chosen ⟨bodyInterpretation⟩⟧.precomp
        (vmapEncode values encode (pure := interpretation.vmap_pure))
        (vmapEncode_measurable interpretation.vmap_argument interpretation.vmap_measurable
          measurable))
      (Kernel.const _ volume)) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source (vectorVolume dimension).measure) where
  density := vmapDensity interpretation.vmap_argument interpretation.vmap_measurable inner.density
  density_measurable := (transportReference
    (vmapDerivative (elementType := .real) interpretation (chosen ⟨bodyInterpretation⟩) encode
      measurable (Kernel.IsSFinite.const _ volumeSFinite) inner)
    (vmapReference_volume dimension)).density_measurable
  reconstruct := (transportReference
    (vmapDerivative (elementType := .real) interpretation (chosen ⟨bodyInterpretation⟩) encode
      measurable (Kernel.IsSFinite.const _ volumeSFinite) inner)
    (vmapReference_volume dimension)).reconstruct

end Certificate

/-! ### The density as Church code -/

section Realizer

variable {α : Type} {context : Ctx} {argument ty : Ty} {shape : Shape}
  {environment : FirstOrderContext context}

/-- A shaped product of kernels that are Diracs at one input is the Dirac at the
table of their points. -/
theorem GradedKernel.product_dirac {carrier result : Type} {source : Space carrier}
    {target : Space result} {grade : Grade} :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel source target grade) →
    {input : carrier} → {table : Shape.Index shape → result} →
    (∀ index, (family index).kernel input = Measure.dirac target (table index)) →
    (GradedKernel.product shape family).kernel input =
      Measure.dirac (Space.pi fun _ : Shape.Index shape => target) table
  | [], family, input, table, entries => by
      change ((family ()).kernel input).map _ _ = _
      rw [entries (), Measure.map_dirac]
      rfl
  | extent :: rest, family, input, table, entries => by
      change ((GradedKernel.finProduct extent fun coordinate =>
        GradedKernel.product rest fun index => family (coordinate, index)).kernel input).map _ _ = _
      rw [GradedKernel.finProduct_apply, Kernel.finProduct_dirac extent _ _
          (values := fun coordinate index => table (coordinate, index))
          fun coordinate => GradedKernel.product_dirac rest _ fun index => entries (coordinate, index),
        Measure.map_dirac]
      rfl

/-- Variables two binders down. -/
def beneathTwo {first second : Ty} : Renaming context (first :: second :: context) :=
  fun boundVar => .tail (.tail boundVar)

@[simp] theorem beneathTwo_eval {first second : Ty} (a : first.denote base)
    (b : second.denote base) (input : Env base context) :
    Renaming.eval base (beneathTwo (context := context) (first := first) (second := second))
      ((a, (b, input)) : Env base (first :: second :: context)) = input := by
  apply Env.ext
  intro selected boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  simp [beneathTwo, Var.get]

/-- One index of a `vmap`'s density code: bind that index's entry of the mapped
tensor and of the point, then run the body's density code. -/
def vmapDensityEntry (values : context ⊢ argument^shape)
    (inner : Code (ty :: argument :: context) .prob .nnreal) :
    Code (.index shape :: .tensor shape ty :: context) .prob .nnreal :=
  .bind (.ret (.tensorIndex (values.rename beneathTwo) (.var .head)))
    (.bind (.ret (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head))))
      (inner.rename (Renaming.lift (Renaming.lift beneathTwo))))

/-- The density code of `vmap values body` from the body's: run it at every
index, then multiply the results. -/
def vmapDensityCode (values : context ⊢ argument^shape)
    (inner : Code (ty :: argument :: context) .prob .nnreal) :
    (context, .tensor shape ty) ⊢ Prob ℝ≥0 :=
  .bind (.vmap (.tabulate (.var .head)) (vmapDensityEntry values inner))
    (.ret (.reduce .prod .nnreal (.var .head)))

section Interpretation

variable {argumentType : FirstOrder argument} {elementType : FirstOrder ty}
  {values : context ⊢ argument^shape} {pure : Pure values}
  (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
  {inner : Code (ty :: argument :: context) .prob .nnreal}
  (innerInterpretation : Interpretation
    (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
    .nnreal inner)

/-- The interpretation of one index of the density code. -/
noncomputable def vmapEntryInterpretation :
    Interpretation (FirstOrderContext.cons (.index shape)
      (FirstOrderContext.cons (.tensor shape elementType) environment)) .nnreal
      (vmapDensityEntry values inner) :=
  (Interpretation.ret _ (ValueMeasurable.tensorIndex (elementType := argumentType)
      (ValueMeasurable.rename valuesMeasurable _ beneathTwo)
      (ValueMeasurable.var _ .head))).bind
    ((Interpretation.ret _ (ValueMeasurable.tensorIndex (elementType := elementType)
        (ValueMeasurable.var _ (.tail (.tail .head))) (ValueMeasurable.var _ (.tail .head)))).bind
      (innerInterpretation.rename _ (Renaming.lift (Renaming.lift beneathTwo))))

/-- One index of the density code runs the body's density code at that index's
entries. -/
theorem vmapEntryInterpretation_apply (index : Shape.Index shape)
    (point : Shape.Index shape → ty.denote base) (input : Env base context) :
    ⟦vmapEntryInterpretation (environment := environment) (argumentType := argumentType)
      (elementType := elementType) valuesMeasurable innerInterpretation⟧ (index, (point, input)) =
      ⟦innerInterpretation⟧ (point index, (values.eval base pure input index, input)) := by
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (Interpretation.rename_apply _ _ _ _).trans ?_
  rw [Renaming.eval_lift, Renaming.eval_lift, beneathTwo_eval]
  have renamed : ∀ renamedPure, Phrase.eval base
      (values.rename (beneathTwo (first := Ty.index shape) (second := Ty.tensor shape ty)))
      renamedPure ((index, (point, input)) : Env base (Ty.index shape :: Ty.tensor shape ty :: context)) =
      values.eval base pure input := by
    intro renamedPure
    rw [Phrase.eval_rename]
    simp only [JDen.comap, beneathTwo_eval]
  change ⟦innerInterpretation⟧ (point index,
    ((values.rename (beneathTwo (first := Ty.index shape) (second := Ty.tensor shape ty))).eval
      base _ ((index, (point, input)) : Env base (Ty.index shape :: Ty.tensor shape ty :: context))
      index, input)) = _
  rw [renamed]

/-- The interpretation of the density code. -/
noncomputable def vmapDensityInterpretation :
    Interpretation (FirstOrderContext.cons (.tensor shape elementType) environment) .nnreal
      (vmapDensityCode values inner) :=
  (Interpretation.vmap (.index shape) (ValueMeasurable.tabulate (ValueMeasurable.var _ .head))
      (vmapEntryInterpretation (environment := environment) (argumentType := argumentType)
        (elementType := elementType) valuesMeasurable innerInterpretation)).bind
    (Interpretation.ret _ (ValueMeasurable.reduce .prod .nnreal
      (elementType := FirstOrder.nnreal) (ValueMeasurable.var _ .head)))

/-- When the body's density code returns a weight at every index, the density
code returns their product. -/
theorem vmapDensityInterpretation_apply (weight : Shape.Index shape → NNReal)
    (point : Shape.Index shape → ty.denote base) (input : Env base context)
    (entries : ∀ index, ⟦innerInterpretation⟧ (point index, (values.eval base pure input index, input)) =
      Measure.dirac FirstOrder.nnreal.space (weight index)) :
    ⟦vmapDensityInterpretation (environment := environment) (argumentType := argumentType)
      (elementType := elementType) valuesMeasurable innerInterpretation⟧ (point, input) =
      Measure.dirac FirstOrder.nnreal.space (base.reduce .prod .nnreal weight) := by
  refine dirac_bind_apply _ _ ?_
  exact GradedKernel.product_dirac shape _ fun index =>
    (vmapEntryInterpretation_apply (environment := environment) (argumentType := argumentType)
      (elementType := elementType) valuesMeasurable innerInterpretation index point input).trans
      (entries index)

end Interpretation

/-- A product of nonnegative reals, read in the extended reals, is the product
of the readings. -/
private theorem finite_fold_mul {ι : Type} (factor : ι → NNReal) (list : List ι) :
    ENNReal.finite (list.foldr (fun index total => base.nnrealMul (factor index) total)
        (base.nnrealLiteral 1)) =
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
    (innerRealizer : Realizer (churchDensityCode (FirstOrderContext.cons argumentType environment)
      elementType (vmapEncode values encode (pure := pure))) inner) :
    Realizer (churchDensityCode environment (.tensor shape elementType) encode)
      (vmapDensity argumentType valuesMeasurable inner) where
  exhibit := vmapDensityCode values innerRealizer.exhibit
  realization := by
    obtain ⟨weight, ⟨innerInterpretation, law⟩, agreement⟩ := innerRealizer.realization
    refine ⟨fun pair => base.reduce .prod .nnreal fun index => weight ((pair.1, index), pair.2 index),
      ⟨vmapDensityInterpretation (environment := environment) (argumentType := argumentType)
        (elementType := elementType) valuesMeasurable innerInterpretation, fun pair => ?_⟩, ?_⟩
    · exact vmapDensityInterpretation_apply (environment := environment)
        (argumentType := argumentType) (elementType := elementType) valuesMeasurable
        innerInterpretation _ pair.2
        (encode pair.1) fun index => law ((pair.1, index), pair.2 index)
    · intro parameter table
      change ENNReal.finite (Shape.fold base.nnrealMul (base.nnrealLiteral 1) _) =
        Shape.fold ENNReal.mul ENNReal.one _
      unfold Shape.fold
      rw [finite_fold_mul]
      congr 1
      funext index total
      rw [agreement]

end Realizer

end RePPL.Ag.Continuous
