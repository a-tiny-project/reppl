import RePPL.Ag.Continuous.Vmap
import RePPL.Ch.HigherOrder.Conservativity
import Problib.Inference.Weighting
import Trust.Claim

/-! # Products over the lanes of a `vmap`

`vmap` runs its body once per lane, independently, so its kernel is the shaped
product of one kernel per lane (`GradedKernel.product`). The lanewise rules
read that product lane by lane through five facts.

- `product_univ`: the product's mass is the product of the lanes' masses,
  folded in the order a product reduction folds.
- `product_smul_at`: when every lane is a multiple of another lane at an input,
  the product there is the other product times the product of the factors.
- `product_lintegral_at`: integrating a product of per-lane integrands against
  the product is the product of the lanes' integrals.
- `product_map`: pushing every lane forward along one map pushes the product
  forward entrywise.
- `product_properlyWeighted_at`: weighted draws properly weighted lane by lane
  are properly weighted for the product once their weights multiply.

The second, third and fifth read Church's product certificate,
`productDerivative`. A certificate holds at every input, and these facts hold
at one, so they read each lane at that input as a kernel of the one-point space
(`pinned`), whose product is the product at that input (`product_pinned`).
-/

set_option autoImplicit false

namespace RePPL.Ag.Lanewise

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous

/-! ### Masses -/

section Mass

variable {carrier : Type} {origin : Space carrier} {grade : Grade}

private theorem foldr_mass_scale {ι : Type} (mass : ι → ENNReal) (scale : ENNReal) :
    (entries : List ι) →
      entries.foldr (fun index total => ENNReal.mul (mass index) total) scale =
        ENNReal.mul (entries.foldr (fun index total => ENNReal.mul (mass index) total) ENNReal.one) scale
  | [] => (ENNReal.one_mul scale).symm
  | head :: rest => by
      show ENNReal.mul (mass head) (rest.foldr _ scale) = ENNReal.mul (ENNReal.mul (mass head) (rest.foldr _ ENNReal.one)) scale
      rw [foldr_mass_scale mass scale rest, ENNReal.mul_assoc]

private theorem foldr_mass_flatMap {κ ι : Type} (mass : ι → ENNReal) (block : κ → List ι) :
    (outer : List κ) →
      (outer.flatMap block).foldr (fun index total => ENNReal.mul (mass index) total) ENNReal.one =
        outer.foldr (fun key total => ENNReal.mul
          ((block key).foldr (fun index total => ENNReal.mul (mass index) total) ENNReal.one) total)
          ENNReal.one
  | [] => rfl
  | head :: rest => by
      rw [List.flatMap_cons, List.foldr_append, foldr_mass_flatMap mass block rest, foldr_mass_scale]
      rfl

theorem finProduct_univ {result : Type} {target : Space result} :
    (extent : Nat) → (family : Fin extent → GradedKernel origin target grade) → (input : carrier) →
      (GradedKernel.finProduct extent family).kernel input Set.univ =
        (List.finRange extent).foldr
          (fun coordinate total => ENNReal.mul ((family coordinate).kernel input Set.univ) total) ENNReal.one
  | 0, _, input => Measure.dirac_apply_univ _ _
  | extent + 1, family, input => by
      change ((((family 0).pair _).kernel input).map _ _) Set.univ = _
      rw [Measure.map_apply _ _ _ (Space.univ _), Set.preimage_univ, GradedKernel.pair_apply]
      have whole : (Set.univ : Set (result × (Fin extent → result))) = Set.product Set.univ Set.univ := by
        funext pair; exact propext ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
      rw [whole, Measure.prod_apply_product _ _ _ (Space.univ _) (Space.univ _),
        finProduct_univ extent _ input, List.finRange_succ, List.foldr_cons, List.foldr_map]

/-- The mass of a shaped product is the product of the lanes' masses, in
enumeration order. -/
@[trust_claim] theorem product_univ {result : Type} {target : Space result} :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel origin target grade) → (input : carrier) →
      (GradedKernel.product shape family).kernel input Set.univ =
        Shape.fold ENNReal.mul ENNReal.one (fun index => (family index).kernel input Set.univ)
  | [], family, input => by
      change ((family ()).kernel input).map _ _ Set.univ = _
      rw [Measure.map_apply _ _ _ (Space.univ _), Set.preimage_univ]
      exact (ENNReal.mul_one _).symm
  | extent :: rest, family, input => by
      change ((GradedKernel.finProduct _ _).kernel input).map _ _ Set.univ = _
      rw [Measure.map_apply _ _ _ (Space.univ _), Set.preimage_univ, finProduct_univ]
      unfold Shape.fold
      rw [Shape.enumerate, foldr_mass_flatMap]
      apply congrArg (fun step => List.foldr step ENNReal.one (List.finRange extent))
      funext coordinate total
      rw [product_univ rest _ input, List.foldr_map]
      rfl

/-- A Church product reduction, read into the extended reals, is the product of
the entries read there. -/
theorem finite_fold {ι : Type} (mass : ι → base.nnreal) :
    (entries : List ι) →
      ENNReal.finite (entries.foldr (fun index total => base.nnrealMul (mass index) total)
        (base.nnrealLiteral 1)) =
        entries.foldr (fun index total => ENNReal.mul (ENNReal.finite (mass index)) total) ENNReal.one
  | [] => congrArg ENNReal.finite Problib.Real.NNReal.ofRat_one
  | head :: rest => by
      show ENNReal.mul (ENNReal.finite (mass head)) (ENNReal.finite (rest.foldr _ _)) = _
      rw [finite_fold mass rest]
      rfl

/-- A Church product of nonzero entries is nonzero. -/
theorem fold_ne_zero {ι : Type} (mass : ι → base.nnreal) (nonzero : ∀ index, mass index ≠ NNReal.zero) :
    (entries : List ι) →
      entries.foldr (fun index total => base.nnrealMul (mass index) total) (base.nnrealLiteral 1) ≠
        NNReal.zero
  | [] => fun vanished => NNReal.one_ne_zero (Problib.Real.NNReal.ofRat_one.symm.trans vanished)
  | head :: rest => fun vanished =>
      (NNReal.mul_eq_zero_iff.mp vanished).elim (nonzero head) (fold_ne_zero mass nonzero rest)

end Mass

/-! ### Lanes read at one input -/

section Pinned

variable {carrier result : Type} {origin : Space carrier} {target : Space result}

/-- A graded kernel read at one input, as a kernel of the one-point space. -/
noncomputable def pinned {grade : Grade} (graded : GradedKernel origin target grade) (input : carrier) :
    GradedKernel (Space.discrete Unit) target grade :=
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
    (scaled : ∀ index, (family index).kernel input =
      Measure.smul (scale index) ((reference index).kernel input)) :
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
    (scaled : ∀ index, (family index).kernel input =
      Measure.smul (scale index) ((reference index).kernel input)) :
    (GradedKernel.product shape family).kernel input =
      Measure.smul (Shape.fold ENNReal.mul ENNReal.one scale)
        ((GradedKernel.product shape reference).kernel input) := by
  have density : (scaledDerivative shape family reference scale input scaled).density () =
      fun _ => Shape.fold ENNReal.mul ENNReal.one scale :=
    funext fun table => productDerivative_density shape _ _ _ () table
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
    (scored : ∀ index, (reweighted index).kernel input =
      ((family index).kernel input).withDensity (density index)) :
    (GradedKernel.product shape reweighted).kernel input =
      ((GradedKernel.product shape family).kernel input).withDensity
        (fun table => Shape.fold ENNReal.mul ENNReal.one fun index => density index (table index)) := by
  let derivative : ∀ index, Kernel.RadonNikodymDerivative (pinned (reweighted index) input).kernel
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
private theorem lintegral_eq_withDensity_univ (measure : Measure target) (integrand : result → ENNReal) :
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
    lintegral ((GradedKernel.product shape family).kernel input)
        (fun table => Shape.fold ENNReal.mul ENNReal.one fun index => integrand index (table index)) =
      Shape.fold ENNReal.mul ENNReal.one
        (fun index => lintegral ((family index).kernel input) (integrand index)) := by
  let reweighted : Shape.Index shape → GradedKernel origin target .sfin := fun index =>
    { kernel := (family index).kernel.withDensity (family index).sfinite
        (fun _ value => integrand index value)
        ((measurable index).comp (Space.second_measurable origin target))
      sfinite := (family index).sfinite.withDensity _
        ((measurable index).comp (Space.second_measurable origin target))
      probability := fun same => by cases same }
  rw [lintegral_eq_withDensity_univ, ← product_withDensity_at shape family reweighted integrand
    measurable input (fun _ => rfl), product_univ]
  exact congrArg (Shape.fold ENNReal.mul ENNReal.one) (funext fun index =>
    (lintegral_eq_withDensity_univ _ _).symm)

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

/-- Pushing every coordinate of a finite product forward pushes the product
forward entrywise. -/
theorem finProduct_map_at (function : result → image)
    (measurable : MeasurableMap target imageSpace function) (extent : Nat)
    (family : Fin extent → GradedKernel origin target grade) (input : carrier) :
    (GradedKernel.finProduct extent fun coordinate =>
        (family coordinate).map function measurable).kernel input =
      ((GradedKernel.finProduct extent family).kernel input).map
        (fun table coordinate => function (table coordinate))
        (lanewise_measurable function measurable) := by
  rw [RePPL.Ag.Continuous.GradedKernel.finProduct_apply,
    RePPL.Ag.Continuous.GradedKernel.finProduct_apply]
  exact Kernel.finProduct_map_apply function measurable extent
    (fun coordinate => (family coordinate).kernel) (fun coordinate => (family coordinate).sfinite)
    (fun coordinate => ((family coordinate).map function measurable).sfinite) input

/-- Pushing every lane forward along one map pushes the product forward
entrywise. -/
@[trust_claim] theorem product_map (function : result → image)
    (measurable : MeasurableMap target imageSpace function) :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel origin target grade) →
      (input : carrier) →
      (GradedKernel.product shape fun index => (family index).map function measurable).kernel input =
        ((GradedKernel.product shape family).kernel input).map
          (fun table index => function (table index)) (lanewise_measurable function measurable)
  | [], family, input => by
      change (((family ()).kernel input).map function measurable).map (fun value _ => value) _ =
        (((family ()).kernel input).map (fun value _ => value) _).map _ _
      rw [Measure.map_comp, Measure.map_comp]
  | extent :: rest, family, input => by
      have rows := GradedKernel.finProduct_congr extent
        (fun coordinate => GradedKernel.product rest fun index =>
          (family (coordinate, index)).map function measurable)
        (fun coordinate => (GradedKernel.product rest fun index => family (coordinate, index)).map
          (fun table index => function (table index)) (lanewise_measurable function measurable))
        fun coordinate => Kernel.ext fun input =>
          product_map function measurable rest (fun index => family (coordinate, index)) input
      change ((GradedKernel.finProduct extent fun coordinate => GradedKernel.product rest fun index =>
          (family (coordinate, index)).map function measurable).kernel input).map _ _ =
        (((GradedKernel.finProduct extent fun coordinate =>
          GradedKernel.product rest fun index => family (coordinate, index)).kernel input).map _ _).map
            _ _
      rw [rows, finProduct_map_at, Measure.map_comp, Measure.map_comp]
      rfl

end Map

/-! ### Weighted draws, lane by lane -/

section ProperlyWeighted

variable {carrier result : Type} {origin : Space carrier} {target : Space result}

/-- A weighted kernel reweighted by its draws' weights. -/
noncomputable def reweighted {grade : Grade}
    (graded : GradedKernel origin (Space.product target weightSpace) grade) :
    GradedKernel origin (Space.product target weightSpace) .sfin where
  kernel := graded.kernel.withDensity graded.sfinite (fun _ draw => drawWeight draw)
    ((drawWeight_measurable target).comp (Space.second_measurable origin _))
  sfinite := graded.sfinite.withDensity _
    ((drawWeight_measurable target).comp (Space.second_measurable origin _))
  probability := fun same => by cases same

/-- A reweighted kernel has its draws' weights as a density against the
weighted kernel. -/
noncomputable def drawDerivative {grade : Grade}
    (graded : GradedKernel origin (Space.product target weightSpace) grade) :
    Kernel.RadonNikodymDerivative (reweighted graded).kernel graded.kernel where
  density := fun _ draw => drawWeight draw
  density_measurable := (drawWeight_measurable target).comp (Space.second_measurable origin _)
  reconstruct := fun _ => rfl

/-- Weighted draws properly weighted lane by lane are properly weighted for the
product once their weights multiply. `split` reads a table of weighted draws as
its table of values and one weight, the product of the lanes' weights. -/
@[trust_claim] theorem product_properlyWeighted_at {other : Grade} (shape : Shape)
    (weighted : Shape.Index shape → GradedKernel origin (Space.product target weightSpace) .prob)
    (exact : Shape.Index shape → GradedKernel origin target other)
    (scale : Shape.Index shape → ENNReal) (input : carrier)
    (split : (Shape.Index shape → result × NNReal) → (Shape.Index shape → result) × NNReal)
    (splitMeasurable : MeasurableMap
      (Space.pi fun _ : Shape.Index shape => Space.product target weightSpace)
      (Space.product (Space.pi fun _ : Shape.Index shape => target) weightSpace) split)
    (values : ∀ table, (split table).1 = fun index => (table index).1)
    (weight : ∀ table, drawWeight (split table) =
      Shape.fold ENNReal.mul ENNReal.one fun index => drawWeight (table index))
    (properlyWeighted : ∀ index, ProperlyWeighted (Measure.smul (scale index) ((exact index).kernel input))
      ((weighted index).kernel input)) :
    ProperlyWeighted
      (Measure.smul (Shape.fold ENNReal.mul ENNReal.one scale)
        ((GradedKernel.product shape exact).kernel input))
      (((GradedKernel.product shape weighted).kernel input).map split splitMeasurable) := by
  refine ⟨((GradedKernel.product shape weighted).probability rfl input).map split splitMeasurable, ?_⟩
  have reweight : ((GradedKernel.product shape weighted).kernel input).withDensity
        (fun table => Shape.fold ENNReal.mul ENNReal.one fun index => drawWeight (table index)) =
      (GradedKernel.product shape fun index => reweighted (weighted index)).kernel input := by
    refine Eq.trans ?_ ((productDerivative shape _ weighted
      fun index => drawDerivative (weighted index)).reconstruct input).eq_withDensity.symm
    exact congrArg (Measure.withDensity ((GradedKernel.product shape weighted).kernel input))
      (funext fun table => (productDerivative_density shape _ weighted
        (fun index => drawDerivative (weighted index)) input table).symm)
  show ((((GradedKernel.product shape weighted).kernel input).map split splitMeasurable).withDensity
    drawWeight).map Prod.fst (draw_value_measurable _) = _
  rw [← Measure.map_withDensity _ split splitMeasurable (drawWeight_measurable _), Measure.map_comp,
    show (fun table => drawWeight (split table)) =
      fun table => Shape.fold ENNReal.mul ENNReal.one fun index => drawWeight (table index)
      from funext weight, reweight,
    Measure.map_congr_function _ _ (lanewise_measurable Prod.fst (draw_value_measurable target))
      (funext values),
    ← product_map Prod.fst (draw_value_measurable target) shape _ input]
  exact product_smul_at shape
    (fun index => (reweighted (weighted index)).map Prod.fst (draw_value_measurable target))
    exact scale input fun index => (properlyWeighted index).change

end ProperlyWeighted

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
    (mass := Shape.fold base.nnrealMul (base.nnrealLiteral 1) mass) ?_
    (fold_ne_zero mass (fun index vanished => (defined index).nonzero
      ((total index).trans (congrArg ENNReal.finite vanished))) (Shape.enumerate shape))
  rw [product_univ]
  unfold Shape.fold
  rw [finite_fold]
  exact congrArg (fun step => List.foldr step ENNReal.one (Shape.enumerate shape))
    (funext fun index => funext fun rest =>
      congrArg (fun lane => ENNReal.mul lane rest) (total index))

/-- Normalizing a product normalizes each lane, at an input where every lane has
positive finite mass. -/
@[trust_claim] theorem product_normalize_at {grade other : Grade} (shape : Shape)
    (family : Shape.Index shape → GradedKernel origin target grade)
    (normalized : Shape.Index shape → GradedKernel origin target other) (input : carrier)
    (defined : ∀ index, Measure.IsNormalizable ((family index).kernel input))
    (lanes : ∀ index, (normalized index).kernel input =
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
    (body : Meaning (FirstOrderContext.cons argumentType environment) result grade) :
    Shape.Index shape → GradedKernel environment.space result.space grade := fun index =>
  GradedKernel.precomp ⟨body.kernel, body.sfinite, body.probability⟩
    (fun input => (values.eval base pure input index, input))
    (Space.pair_measurable
      (MeasurableMap.comp (Space.coordinate_measurable _ index) measurable)
      (MeasurableMap.identity environment.space))

theorem vmap_kernel (argumentType : FirstOrder argument) (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result grade) :
    (Meaning.vmap argumentType values measurable body).kernel =
      (GradedKernel.product shape (lanes argumentType values measurable body)).kernel :=
  rfl

theorem lanes_apply (argumentType : FirstOrder argument) (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result grade)
    (index : Shape.Index shape) (input : Env base context) :
    (lanes argumentType values measurable body index).kernel input =
      body.kernel (values.eval base pure input index, input) :=
  rfl

/-- Bodies with one kernel make `vmap`s with one kernel. -/
@[trust_claim] theorem vmap_congr (argumentType : FirstOrder argument) (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {left right : Meaning (FirstOrderContext.cons argumentType environment) result grade}
    (equal : left.kernel = right.kernel) :
    (Meaning.vmap argumentType values measurable left).kernel =
      (Meaning.vmap argumentType values measurable right).kernel :=
  Kernel.ext fun input => GradedKernel.product_congr_at shape
    (lanes argumentType values measurable left) (lanes argumentType values measurable right)
    input input fun index => by rw [lanes_apply, lanes_apply, equal]

/-- Bodies that agree at every lane of every encoded parameter make `vmap`s
that agree at every encoded parameter. -/
@[trust_claim] theorem vmap_precomp_congr {α : Type} {source : Space α} (argumentType : FirstOrder argument)
    (values : context ⊢ argument^shape) {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {encode : α → Env base context} (encodeMeasurable : MeasurableMap source environment.space encode)
    {left right : Meaning (FirstOrderContext.cons argumentType environment) result grade}
    (equal : left.kernel.precomp (vmapEncode values encode (pure := pure))
        (vmapEncode_measurable argumentType measurable encodeMeasurable) =
      right.kernel.precomp (vmapEncode values encode (pure := pure))
        (vmapEncode_measurable argumentType measurable encodeMeasurable)) :
    (Meaning.vmap argumentType values measurable left).kernel.precomp encode encodeMeasurable =
      (Meaning.vmap argumentType values measurable right).kernel.precomp encode
        encodeMeasurable :=
  Kernel.ext fun parameter => GradedKernel.product_congr_at shape
    (lanes argumentType values measurable left) (lanes argumentType values measurable right)
    (encode parameter) (encode parameter)
    fun index => congrArg (fun kernel => Kernel.toFun kernel (parameter, index)) equal

end Lanes

/-! ### The lanes of a `vmap` at a first-order interpretation -/

section FirstOrderLanes

open RePPL.Ch.HigherOrder

variable {context : Ctx} {shape : Shape} {argument ty : Ty} {grade : Grade}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The lanes of `vmap values body` at a first-order interpretation of the
body: its kernel read at each index's entry of `values`. -/
noncomputable def firstOrderLanes (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    {body : Code (argument :: context) grade ty}
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result body) :
    Shape.Index shape → GradedKernel environment.space result.space grade := fun index =>
  bodyMeaning.graded.precomp (fun input => (values.eval base pure input index, input))
    (FirstOrderInterpretation.entry_measurable argumentType pure index)

/-- A `vmap`'s kernel is the product of its lanes, at any first-order
interpretations of the `vmap` and of its body. -/
theorem vmap_kernel_lanes (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    {body : Code (argument :: context) grade ty}
    (mapped : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body))
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result body)
    (input : Env base context) :
    mapped.kernel input =
      (GradedKernel.product shape
        (firstOrderLanes (environment := environment) argumentType pure bodyMeaning)).kernel input :=
  FirstOrderInterpretation.kernel_vmap_apply argumentType mapped bodyMeaning pure input

/-- Bodies whose kernels agree at every lane of one input make `vmap`s whose
kernels agree at that input, at any first-order interpretations of the four
programs. -/
@[trust_claim] theorem vmap_kernel_congr (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    {leftBody rightBody : Code (argument :: context) grade ty}
    (left : FirstOrderInterpretation environment (.tensor shape result) (.vmap values leftBody))
    (right : FirstOrderInterpretation environment (.tensor shape result) (.vmap values rightBody))
    (leftMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result leftBody)
    (rightMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result rightBody)
    (input : Env base context)
    (equal : ∀ index, leftMeaning.kernel (values.eval base pure input index, input) =
      rightMeaning.kernel (values.eval base pure input index, input)) :
    left.kernel input = right.kernel input := by
  rw [vmap_kernel_lanes argumentType pure left leftMeaning input,
    vmap_kernel_lanes argumentType pure right rightMeaning input]
  exact GradedKernel.product_congr_at shape _ _ input input equal

/-- The `vmap` of a delivered body, read first-order from the delivered body's
reading, has the `vmap`'s kernel at an input where the delivered body has the
body's kernel at every lane. -/
@[trust_claim] theorem vmap_delivers (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (pure : Pure values)
    {exhibit body : Code (argument :: context) grade ty}
    (exhibitMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result exhibit)
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
      result body)
    (input : Env base context)
    (equal : ∀ index, exhibitMeaning.kernel (values.eval base pure input index, input) =
      bodyMeaning.kernel (values.eval base pure input index, input)) :
    (FirstOrderInterpretation.vmap (e := environment) argumentType pure exhibitMeaning).kernel input =
      (FirstOrderInterpretation.vmap (e := environment) argumentType pure bodyMeaning).kernel input :=
  vmap_kernel_congr argumentType pure _ _ exhibitMeaning bodyMeaning input equal

end FirstOrderLanes

end RePPL.Ag.Lanewise
