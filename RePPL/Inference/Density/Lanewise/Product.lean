module

public import RePPL.Inference.Density.Densities.Vmap
public import RePPL.Ch.Carrier.Kernel.Rows
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import Probability.Inference.Weighting
meta import Trust.Claim

@[expose] public section

/-! # Products over the lanes of a `vmap`

`vmap` runs its body once per lane, independently, so its kernel is the shaped
product of one kernel per lane (`GradedKernel.product`). The lanewise rules
read that product lane by lane through four facts.

- `product_univ`: the product's mass is the product of the lanes' masses,
  folded in the order a product reduction folds.
- `product_smul_at`: when every lane is a multiple of another lane at an input,
  the product there is the other product times the product of the factors.
- `product_lintegral_at`: integrating a product of per-lane integrands against
  the product is the product of the lanes' integrals.
- `product_map`: pushing every lane forward along one map pushes the product
  forward entrywise.

The second and third read Church's product certificate,
`productDerivative`. A certificate holds at every input, and these facts hold
at one, so they read each lane at that input as a kernel of the one-point space
(`pinned`), whose product is the product at that input (`product_pinned`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Lanewise.Product

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Kernel RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Inference.Density.Densities.Vmap

/-! ### Masses -/

section Mass

variable {carrier : Type} {origin : Space carrier} {grade : Grade}

theorem finProduct_univ {result : Type} {target : Space result} :
    (extent : Nat) →
      (family : Fin extent → GradedKernel origin target grade) →
      (input : carrier) →
      (GradedKernel.finProduct extent family).kernel input Set.univ =
        (List.finRange extent).foldr
          (fun coordinate total => ENNReal.mul ((family coordinate).kernel input Set.univ) total)
          ENNReal.one
  | 0, _, input => Measure.dirac_apply_univ _ _
  | extent + 1, family, input => by
      change ((((family 0).pair _).kernel input).map _ _) Set.univ = _
      rw [Measure.map_apply _ _ _ (Space.univ _), Set.preimage_univ, GradedKernel.pair_apply]
      have whole : (Set.univ : Set (result × (Fin extent → result))) =
          Set.product Set.univ Set.univ := by
        funext pair; exact propext ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
      rw [whole, Measure.prod_apply_product _ _ _ (Space.univ _) (Space.univ _),
        finProduct_univ extent _ input, List.finRange_succ, List.foldr_cons, List.foldr_map]

/-- The mass of a shaped product is the product of the lanes' masses, in
enumeration order. -/
@[trust_claim] theorem product_univ {result : Type} {target : Space result} :
    (shape : Shape) →
      (family : Shape.Index shape → GradedKernel origin target grade) →
      (input : carrier) →
      (GradedKernel.product shape family).kernel input Set.univ =
        Shape.fold ENNReal.mul ENNReal.one (fun index => (family index).kernel input Set.univ)
  | shape, family, input => by
      rw [RePPL.Ch.Carrier.Kernel.GradedKernel.product_flat, Measure.map_apply _ _ _ (Space.univ _),
        Set.preimage_univ, finProduct_univ]
      unfold Shape.fold
      rw [Shape.enumerate_positions,
        show List.ofFn (Shape.unposition shape) =
            (List.finRange (Shape.size shape)).map (Shape.unposition shape) from List.map_ofFn.symm,
        List.foldr_map]

/-- A Church product reduction, read into the extended reals, is the product of
the entries read there. -/
theorem finite_fold {ι : Type} (mass : ι → NNReal) :
    (entries : List ι) →
      ENNReal.finite (entries.foldr (fun index total => NNReal.mul (mass index) total)
          (NNReal.ofRat 1 (by decide))) =
        entries.foldr (fun index total => ENNReal.mul (ENNReal.finite (mass index)) total)
          ENNReal.one
  | [] => congrArg ENNReal.finite Probability.Real.NNReal.ofRat_one
  | head :: rest => by
      show ENNReal.mul (ENNReal.finite (mass head)) (ENNReal.finite (rest.foldr _ _)) = _
      rw [finite_fold mass rest]
      rfl

/-- A Church product of nonzero entries is nonzero. -/
theorem fold_ne_zero {ι : Type} (mass : ι → NNReal) (nonzero : ∀ index, mass index ≠ NNReal.zero) :
    (entries : List ι) →
      entries.foldr (fun index total => NNReal.mul (mass index) total)
          (NNReal.ofRat 1 (by decide)) ≠ NNReal.zero
  | [] => fun vanished => NNReal.one_ne_zero (Probability.Real.NNReal.ofRat_one.symm.trans vanished)
  | head :: rest =>
      fun vanished =>
        (NNReal.mul_eq_zero_iff.mp vanished).elim (nonzero head) (fold_ne_zero mass nonzero rest)

end Mass

/-! ### Lanes read at one input -/

section Pinned

variable {carrier result : Type} {origin : Space carrier} {target : Space result}

/-- A graded kernel read at one input, as a kernel of the one-point space. -/
noncomputable def pinned {grade : Grade} (graded : GradedKernel origin target grade)
    (input : carrier) : GradedKernel (Space.discrete Unit) target grade :=
  graded.precomp (fun _ => input) (MeasurableMap.constant (Space.discrete Unit) origin input)

/-- The product of lanes read at one input is the product at that input. -/
theorem product_pinned {grade : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel origin target grade) (input : carrier) :
    (GradedKernel.product shape fun index => pinned (family index) input).kernel () =
      (GradedKernel.product shape family).kernel input :=
  GradedKernel.product_congr_at shape _ _ () input fun _ => rfl

/-- A kernel that is a fixed multiple of another has that multiple as a
constant density against it. -/
noncomputable def scaleDerivative {kernel reference : Kernel origin target} (scale : ENNReal)
    (scaled : ∀ input, kernel input = Measure.smul scale (reference input)) :
    Kernel.RadonNikodymDerivative kernel reference where
  density := fun _ _ => scale
  density_measurable := ENNRealMeasurable.constant _ scale
  reconstruct := fun input => (scaled input).trans (Measure.withDensity_const _ scale).symm

/-- The product certificate of lanes that are multiples of other lanes at one
input. -/
private noncomputable def scaledDerivative {grade other : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel origin target grade)
    (reference : Shape.Index shape → GradedKernel origin target other)
    (scale : Shape.Index shape → ENNReal) (input : carrier)
    (scaled : ∀ index,
      (family index).kernel input = Measure.smul (scale index) ((reference index).kernel input)) :
    Kernel.RadonNikodymDerivative
      (GradedKernel.product shape fun index => pinned (family index) input).kernel
      (GradedKernel.product shape fun index => pinned (reference index) input).kernel :=
  productDerivative shape _ _ fun index => scaleDerivative (scale index) fun _ => scaled index

/-- Lanes that are multiples of other lanes at an input make the product there
the other product, times the product of the factors. -/
@[trust_claim] theorem product_smul_at {grade other : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel origin target grade)
    (reference : Shape.Index shape → GradedKernel origin target other)
    (scale : Shape.Index shape → ENNReal) (input : carrier)
    (scaled : ∀ index,
      (family index).kernel input = Measure.smul (scale index) ((reference index).kernel input)) :
    (GradedKernel.product shape family).kernel input =
      Measure.smul (Shape.fold ENNReal.mul ENNReal.one scale)
        ((GradedKernel.product shape reference).kernel input) := by
  have density : (scaledDerivative shape family reference scale input scaled).density () =
      fun _ => Shape.fold ENNReal.mul ENNReal.one scale := funext fun table =>
    productDerivative_density shape _ _ _ () table
  rw [← product_pinned shape family input,
    ((scaledDerivative shape family reference scale input scaled).reconstruct ()).eq_withDensity,
    density, Measure.withDensity_const, product_pinned shape reference input]

/-- Lanes reweighted by their own densities at an input make the product there
the product of the unweighted lanes, reweighted by the product of the
densities. -/
@[trust_claim] theorem product_withDensity_at {grade other : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel origin target grade)
    (reweighted : Shape.Index shape → GradedKernel origin target other)
    (density : Shape.Index shape → result → ENNReal)
    (measurable : ∀ index, ENNRealMeasurable target (density index)) (input : carrier)
    (scored : ∀ index,
      (reweighted index).kernel input = ((family index).kernel input).withDensity (density index)) :
    (GradedKernel.product shape reweighted).kernel input =
      ((GradedKernel.product shape family).kernel input).withDensity (fun table =>
        Shape.fold ENNReal.mul ENNReal.one fun index => density index (table index)) := by
  let derivative : ∀ index,
      Kernel.RadonNikodymDerivative (pinned (reweighted index) input).kernel
        (pinned (family index) input).kernel := fun index =>
          { density := fun _ value => density index value
            density_measurable := (measurable index).comp (Space.second_measurable _ _)
            reconstruct := fun _ => scored index }
  have product : (productDerivative shape _ _ derivative).density () =
      fun table => Shape.fold ENNReal.mul ENNReal.one fun index => density index (table index) :=
    funext fun table => productDerivative_density shape _ _ derivative () table
  rw [← product_pinned shape reweighted input,
    ((productDerivative shape _ _ derivative).reconstruct ()).eq_withDensity, product,
    product_pinned shape family input]

/-- A measure's integral is the mass of the measure reweighted by the
integrand. -/
private theorem lintegral_eq_withDensity_univ (measure : Measure target)
    (integrand : result → ENNReal) :
    lintegral measure integrand = measure.withDensity integrand Set.univ := by
  rw [Measure.withDensity_apply _ _ (Space.univ _), Measure.restrict_univ]

/-- Integrating a product of per-lane integrands against a shaped product is
the product of the lanes' integrals. The lanes are independent, so the integral
factors: the product reweighted by the product of the integrands is the product
of the reweighted lanes, whose mass is the product of their masses. -/
@[trust_claim] theorem product_lintegral_at {grade : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel origin target grade)
    (integrand : Shape.Index shape → result → ENNReal)
    (measurable : ∀ index, ENNRealMeasurable target (integrand index)) (input : carrier) :
    lintegral ((GradedKernel.product shape family).kernel input) (fun table =>
        Shape.fold ENNReal.mul ENNReal.one fun index => integrand index (table index)) =
      Shape.fold ENNReal.mul ENNReal.one
        (fun index => lintegral ((family index).kernel input) (integrand index)) := by
  let reweighted : Shape.Index shape → GradedKernel origin target .sfin := fun index =>
    { kernel := (family index).kernel.withDensity (family index).sfinite
        (fun _ value => integrand index value)
        ((measurable index).comp (Space.second_measurable origin target))
      sfinite := (family index).sfinite.withDensity _
        ((measurable index).comp (Space.second_measurable origin target))
      probability := fun same => by cases same }
  rw [lintegral_eq_withDensity_univ,
    ← product_withDensity_at shape family reweighted integrand measurable input (fun _ => rfl),
    product_univ]
  exact congrArg (Shape.fold ENNReal.mul ENNReal.one)
    (funext fun index => (lintegral_eq_withDensity_univ _ _).symm)

end Pinned

/-! ### Pushing lanes forward -/

section Map

variable {carrier result image : Type} {origin : Space carrier} {target : Space result}
  {imageSpace : Space image} {grade : Grade}

/-- Reading every lane of a table through one measurable map is measurable. -/
theorem lanewise_measurable {lanes : Type} (function : result → image)
    (measurable : MeasurableMap target imageSpace function) :
    MeasurableMap (Space.pi fun _ : lanes => target) (Space.pi fun _ : lanes => imageSpace)
      (fun table lane => function (table lane)) :=
  Space.pi_measurable fun lane =>
    MeasurableMap.comp measurable (Space.coordinate_measurable (fun _ : lanes => target) lane)

/-- Pushing every lane forward along one map pushes the product forward
entrywise. -/
@[trust_claim] theorem product_map (function : result → image)
    (measurable : MeasurableMap target imageSpace function) :
    (shape : Shape) →
      (family : Shape.Index shape → GradedKernel origin target grade) →
      (input : carrier) →
      (GradedKernel.product shape fun index => (family index).map function measurable).kernel
          input =
        ((GradedKernel.product shape family).kernel input).map
          (fun table index => function (table index)) (lanewise_measurable function measurable)
  | shape, family, input => by
      rw [RePPL.Ch.Carrier.Kernel.GradedKernel.product_flat,
        RePPL.Ch.Carrier.Kernel.GradedKernel.product_flat,
        RePPL.Ch.Carrier.Kernel.GradedKernel.finProduct_map, Measure.map_comp, Measure.map_comp]
      rfl

end Map

/-! ### Weighted draws, lane by lane -/

/-! ### Normalizing lane by lane -/

section Normalize

variable {carrier result : Type} {origin : Space carrier} {target : Space result}

/-- Lanes with positive finite masses at an input make a product with positive
finite mass there. -/
@[trust_claim] theorem product_normalizable_at {grade : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel origin target grade) (input : carrier)
    (defined : ∀ index, Measure.IsNormalizable ((family index).kernel input)) :
    Measure.IsNormalizable ((GradedKernel.product shape family).kernel input) := by
  obtain ⟨mass, total⟩ : ∃ mass : Shape.Index shape → NNReal,
      ∀ index, (family index).kernel input Set.univ = ENNReal.finite (mass index) :=
    ⟨fun index => Classical.choose
        (ENNReal.exists_finite_of_finite (defined index).finite.univ_finite),
      fun index => Classical.choose_spec
        (ENNReal.exists_finite_of_finite (defined index).finite.univ_finite)⟩
  refine Measure.IsNormalizable.of_finite_mass
    (mass := Shape.fold NNReal.mul (NNReal.ofRat 1
        (by decide)) mass) ?_
    (fold_ne_zero mass
      (fun index vanished =>
        (defined index).nonzero ((total index).trans (congrArg ENNReal.finite vanished)))
      (Shape.enumerate shape))
  rw [product_univ]
  unfold Shape.fold
  rw [finite_fold]
  exact congrArg (fun step => List.foldr step ENNReal.one (Shape.enumerate shape))
    (funext fun index =>
      funext fun rest => congrArg (fun lane => ENNReal.mul lane rest) (total index))

/-- Normalizing a product normalizes each lane, at an input where every lane has
positive finite mass. -/
@[trust_claim] theorem product_normalize_at {grade other : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel origin target grade)
    (normalized : Shape.Index shape → GradedKernel origin target other) (input : carrier)
    (defined : ∀ index, Measure.IsNormalizable ((family index).kernel input))
    (lanes : ∀ index,
      (normalized index).kernel input =
        Measure.normalize ((family index).kernel input) (defined index))
    (productDefined : Measure.IsNormalizable ((GradedKernel.product shape family).kernel input)) :
    Measure.normalize ((GradedKernel.product shape family).kernel input) productDefined =
      (GradedKernel.product shape normalized).kernel input := by
  apply Measure.normalize_eq_of_smul_eq
  rw [product_univ]
  refine (product_smul_at shape family normalized _ input fun index => ?_).symm
  rw [lanes index]
  exact (Measure.smul_normalize _ (defined index)).symm

end Normalize

/-! ### The lanes of a `vmap` -/

section Lanes

variable {context : Ctx} {shape : Shape} {argument ty : Ty} {grade : Grade}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The lanes of `vmap values body`: the body read at each index's entry of
`values`. Their product is the `vmap`'s kernel (`vmap_kernel`). -/
noncomputable def lanes (argumentType : FirstOrder argument) (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : GradedKernel (FirstOrderContext.cons argumentType environment).space result.space
      grade) : Shape.Index shape → GradedKernel environment.space result.space grade :=
  fun index =>
    GradedKernel.precomp body (fun input => (values.eval base pure input index, input))
      (Space.pair_measurable (MeasurableMap.comp (Space.coordinate_measurable _ index) measurable)
        (MeasurableMap.identity environment.space))

theorem lanes_apply (argumentType : FirstOrder argument) (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : GradedKernel (FirstOrderContext.cons argumentType environment).space result.space grade)
    (index : Shape.Index shape) (input : Env base context) :
    (lanes argumentType values measurable body index).kernel input =
      body.kernel (values.eval base pure input index, input) :=
  rfl

/-- Bodies with one kernel make `vmap`s with one kernel. -/
@[trust_claim] theorem vmap_congr (argumentType : FirstOrder argument)
    (values : context ⊢ argument^shape) {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {left right : GradedKernel (FirstOrderContext.cons argumentType environment).space result.space
      grade}
    (equal : left.kernel = right.kernel) :
    (GradedKernel.product shape (lanes argumentType values measurable left)).kernel =
      (GradedKernel.product shape (lanes argumentType values measurable right)).kernel :=
  Kernel.ext fun input =>
    GradedKernel.product_congr_at shape (lanes argumentType values measurable left)
      (lanes argumentType values measurable right) input input
      fun index => by rw [lanes_apply, lanes_apply, equal]

/-- Bodies that agree at every lane of every encoded parameter make `vmap`s
that agree at every encoded parameter. -/
@[trust_claim] theorem vmap_precomp_congr {α : Type} {source : Space α}
    (argumentType : FirstOrder argument) (values : context ⊢ argument^shape) {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {encode : α → Env base context}
    (encodeMeasurable : MeasurableMap source environment.space encode)
    {left right : GradedKernel (FirstOrderContext.cons argumentType environment).space result.space
      grade}
    (equal : left.kernel.precomp (vmapEncode values encode (pure := pure))
        (vmapEncode_measurable argumentType measurable encodeMeasurable) =
      right.kernel.precomp (vmapEncode values encode (pure := pure))
        (vmapEncode_measurable argumentType measurable encodeMeasurable)) :
    (GradedKernel.product shape (lanes argumentType values measurable left)).kernel.precomp encode
        encodeMeasurable =
      (GradedKernel.product shape (lanes argumentType values measurable right)).kernel.precomp
        encode encodeMeasurable :=
  Kernel.ext fun parameter =>
    GradedKernel.product_congr_at shape (lanes argumentType values measurable left)
      (lanes argumentType values measurable right) (encode parameter) (encode parameter)
      fun index => congrArg (fun kernel => Kernel.toFun kernel (parameter, index)) equal

end Lanes

/-! ### The lanes of a `vmap` at a first-order interpretation -/

section FirstOrderLanes

open Meaning (Safe)
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {context : Ctx} {shape : Shape} {argument ty : Ty} {grade : Grade}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The lanes of `vmap values body` at a safe reading of the body: its kernel
read at each index's entry of `values`. -/
noncomputable def firstOrderLanes (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    (valuesSafe : Safe values Probability.Measure.Set.univ)
    {body : Code (argument :: context) grade ty}
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body) : Shape.Index shape → GradedKernel environment.space result.space grade :=
  fun index =>
    bodyMeaning.graded.precomp (fun input => (values.eval base pure input index, input))
      (FirstOrderInterpretation.entry_measurable argumentType pure valuesSafe index)

/-- A `vmap`'s kernel is the product of its lanes, at any safe readings of the
`vmap` and of its body. -/
theorem vmap_kernel_lanes (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    (pure : Pure values) {body : Code (argument :: context) grade ty}
    (mapped : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body))
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (input : Env base context) :
    mapped.kernel input =
      (GradedKernel.product shape
          (firstOrderLanes (environment := environment) argumentType pure
            (FirstOrderInterpretation.vmap_values_safe mapped.safe) bodyMeaning)).kernel
        input :=
  FirstOrderInterpretation.kernel_vmap_apply argumentType mapped bodyMeaning pure input

/-- Bodies whose kernels agree at every lane of one input make `vmap`s whose
kernels agree at that input, at any safe readings of the four programs. -/
@[trust_claim] theorem vmap_kernel_congr (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    {leftBody rightBody : Code (argument :: context) grade ty}
    (left : FirstOrderInterpretation environment (.tensor shape result) (.vmap values leftBody))
    (right : FirstOrderInterpretation environment (.tensor shape result) (.vmap values rightBody))
    (leftMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      leftBody)
    (rightMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result rightBody)
    (input : Env base context)
    (equal : ∀ index,
      leftMeaning.kernel (values.eval base pure input index, input) =
        rightMeaning.kernel (values.eval base pure input index, input)) :
    left.kernel input = right.kernel input := by
  rw [vmap_kernel_lanes argumentType pure left leftMeaning input,
    vmap_kernel_lanes argumentType pure right rightMeaning input]
  exact GradedKernel.product_congr_at shape _ _ input input equal

/-- A `vmap` is safe everywhere when its values and its body are. Unlike
`FirstOrderInterpretation.vmap`, the values' safety is an argument, so the
values may be any safe phrase. -/
theorem vmapReading (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    (valuesSafe : Safe values Probability.Measure.Set.univ)
    {body : Code (argument :: context) grade ty}
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body) : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body) :=
  ⟨RePPL.Ch.Meaning.Safe.vmap valuesSafe
      (RePPL.Ch.Meaning.Safe.safe_restrict body (fun _ _ => trivial) bodyMeaning.safe)⟩

/-- The `vmap` of a delivered body, read from the delivered body's safety, has
the `vmap`'s kernel at an input where the delivered body has the body's kernel
at every lane. -/
@[trust_claim] theorem vmap_delivers (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    (valuesSafe : Safe values Probability.Measure.Set.univ)
    {exhibit body : Code (argument :: context) grade ty}
    (exhibitMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result exhibit)
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (input : Env base context)
    (equal : ∀ index,
      exhibitMeaning.kernel (values.eval base pure input index, input) =
        bodyMeaning.kernel (values.eval base pure input index, input)) :
    (vmapReading (environment := environment) argumentType valuesSafe exhibitMeaning).kernel input =
      (vmapReading (environment := environment) argumentType valuesSafe bodyMeaning).kernel input :=
  vmap_kernel_congr argumentType pure _ _ exhibitMeaning bodyMeaning input equal

end FirstOrderLanes

end RePPL.Inference.Density.Lanewise.Product
