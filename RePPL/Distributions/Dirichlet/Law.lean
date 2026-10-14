import RePPL.Distributions.Dirichlet.Code
import RePPL.Ch.HigherOrder.Reads

/-! # The Dirichlet sampler draws the Dirichlet law

The `vmap` draws independent rate-one Gamma variates, one per lane, so its
kernel is Problib's product of Gamma lanes, read on the positive tensors
(`vmap_kernel`). The Gamma laws give every lane a positive value, so dividing
by the total there is Problib's normalization, and normalized independent
Gammas have the Dirichlet law (`code_kernel`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Dirichlet

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ch.Semantics
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

variable {dimension : Nat}

/-! ### Purity and evaluation -/

theorem total_pure {context : Ctx} {draws : Val context (Weights dimension)} (pure : Pure draws) :
    (count : Nat) → (pick : Fin (count + 1) → Fin (dimension + 1)) → Pure (total draws count pick)
  | 0, _ => Bool.and_eq_true_iff.mpr ⟨pure, rfl⟩
  | count + 1, _ => Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨pure, rfl⟩, total_pure pure count _⟩

/-- The total evaluates to the sum of the picked lanes. -/
theorem total_eval {context : Ctx} {draws : Val context (Weights dimension)} (pure : Pure draws)
    (input : Env base context) :
    (count : Nat) → (pick : Fin (count + 1) → Fin (dimension + 1)) →
    ((total draws count pick).eval base (total_pure pure count pick) input).val =
      additiveLaws.finSum (count + 1) (fun index => (draws.eval base pure input (pick index, ())).val)
  | 0, pick => (add_zero _).symm
  | count + 1, pick => by
      show add (draws.eval base pure input (pick 0, ())).val
          ((total draws count fun index => pick index.succ).eval base
            (total_pure pure count _) input).val = _
      rw [total_eval pure input count]
      rfl

theorem normalized_pure {context : Ctx} : Pure (normalized (dimension := dimension) (context := context)) :=
  Bool.and_eq_true_iff.mpr ⟨rfl, total_pure rfl dimension id⟩

/-- Each lane of the normalized tensor is that lane over the lanes' total. -/
theorem normalized_eval {context : Ctx} (point : Shape.Index [dimension + 1] → base.positive)
    (input : Env base context) (index : Shape.Index [dimension + 1]) :
    ((normalized (dimension := dimension)).eval base normalized_pure (point, input) index).val =
      div (point index).val (additiveLaws.finSum (dimension + 1) (lanes point)) := by
  have read := total_eval (draws := (.var .head : Val (Weights dimension :: context) _)) rfl
    (point, input) dimension id
  show div (point index).val ((total (.var .head) dimension id).eval base _ (point, input)).val = _
  rw [read]
  rfl

/-! ### Independent Gamma lanes -/

/-- λCh's finite product of graded kernels is Problib's finite product of their
kernels. -/
theorem finProduct_kernel_apply {σ β : Type} {source : Space σ} {target : Space β}
    {grade : Grade} :
    (extent : Nat) → (family : Fin extent → GradedKernel source target grade) → (input : σ) →
    (GradedKernel.finProduct extent family).kernel input =
      Kernel.finProduct extent (fun lane => (family lane).kernel)
        (fun lane => (family lane).sfinite) input
  | 0, _, _ => rfl
  | extent + 1, family, input => by
      change (Kernel.map ((family 0).pair _).kernel _ _) input = _
      rw [Kernel.map_apply, GradedKernel.pair_apply, Kernel.finProduct_succ_apply,
        Measure.prod_congr_right _ _ _ (finProduct_kernel_apply extent _ input)]

/-- A law that the positive reals carry whole is the same read through `clamp`
or restricted to the positive reals: `clamp` never takes its fallback there. -/
theorem map_clamp {measure : Measure borel}
    (carried : (measure.comap Gamma.inclusion).map Gamma.inclusion.function
      Gamma.inclusion.measurable = measure) :
    measure.map clamp clamp_measurable = measure.comap Gamma.inclusion := by
  calc measure.map clamp clamp_measurable
      = ((measure.comap Gamma.inclusion).map Gamma.inclusion.function
          Gamma.inclusion.measurable).map clamp clamp_measurable :=
        congrArg (fun measure => measure.map clamp clamp_measurable) carried.symm
    _ = (measure.comap Gamma.inclusion).map (fun value => value) (MeasurableMap.identity _) := by
        rw [Measure.map_comp]
        exact Measure.map_congr_function _ _ _
          (funext fun value => clamp_of_positive value.property)
    _ = _ := Measure.map_id _

/-- At a positive shape, reading a rate-one Gamma draw as a positive real never
takes the fallback. -/
theorem gamma_map_clamp {shape : Carrier} (positive : lt zero shape) :
    (Analysis.Gamma.law shape one).map clamp clamp_measurable =
      (Analysis.Gamma.law shape one).comap Gamma.inclusion :=
  map_clamp (Analysis.Gamma.law_comap_map positive one_positive)

/-- A first-order kernel depends on its code only up to equality. Unfolding a
code inside a kernel is slow, so the equality is transported instead. -/
theorem kernel_congr_code {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty} {first second : Code context grade ty}
    (equal : first = second) (meaning : FirstOrderInterpretation environment result first) :
    meaning.kernel = (⟨equal ▸ meaning.interpretable⟩ :
      FirstOrderInterpretation environment result second).kernel := by
  subst equal
  rfl

theorem draw_eq {context : Ctx} : (draw (context := context)) =
    Gamma.gamma.subst (Gamma.callSubstitution (.var .head)
      (.positive (Surface.positiveRat 1 (by decide)))) :=
  rfl

/-- One lane's draw is the rate-one Gamma law at the lane's concentration. -/
theorem draw_kernel {context : Ctx} {environment : FirstOrderContext context}
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons FirstOrder.positive environment)
      FirstOrder.positive (draw (context := context)))
    (shape : base.positive) (input : Env base context) :
    meaning.kernel (shape, input) = (Analysis.Gamma.law shape.val one).comap Gamma.inclusion := by
  rw [kernel_congr_code draw_eq meaning, Gamma.gamma_kernel rfl rfl, Gamma.kernel_apply]
  congr 2

/-- The rate-one Gamma lanes, read as positive reals. -/
noncomputable def positiveLane (lane : Fin (dimension + 1)) :
    Kernel (Space.pi fun _ : Fin (dimension + 1) => borel) FirstOrder.positive.space :=
  (Analysis.Dirichlet.gammaLane (dimension + 1) lane).map clamp clamp_measurable

noncomputable def positiveLane_finite (lane : Fin (dimension + 1)) :
    Kernel.IsSFinite (positiveLane lane) :=
  (Analysis.Dirichlet.gammaLane_finite (dimension + 1) lane).map clamp clamp_measurable

/-- Independent rate-one Gamma draws, read as positive reals. -/
noncomputable def positiveLanes (dimension : Nat) :
    Kernel (Space.pi fun _ : Fin (dimension + 1) => borel)
      (Space.pi fun _ : Fin (dimension + 1) => FirstOrder.positive.space) :=
  Kernel.finProduct (dimension + 1) positiveLane positiveLane_finite

/-- A tuple of lanes as a tensor of shape `[dimension + 1]`. -/
def reshape (table : Fin (dimension + 1) → base.positive) :
    Shape.Index [dimension + 1] → base.positive :=
  fun index => table index.1

theorem reshape_measurable :
    MeasurableMap (Space.pi fun _ : Fin (dimension + 1) => FirstOrder.positive.space)
      (FirstOrder.tensor [dimension + 1] .positive).space (reshape (dimension := dimension)) :=
  Space.pi_measurable fun index =>
    Space.coordinate_measurable (fun _ : Fin (dimension + 1) => FirstOrder.positive.space) index.1

/-- Independent Gammas read as a tensor are independent positive lanes,
reshaped. -/
theorem gammas_map_tensorOf (shapes : Fin (dimension + 1) → Carrier) :
    (Analysis.Dirichlet.gammas (dimension + 1) shapes).map tensorOf tensorOf_measurable =
      (positiveLanes dimension shapes).map reshape reshape_measurable := by
  have lanes := Kernel.finProduct_map_apply clamp clamp_measurable (dimension + 1)
    (Analysis.Dirichlet.gammaLane (dimension + 1)) (Analysis.Dirichlet.gammaLane_finite _)
    positiveLane_finite shapes
  rw [show positiveLanes dimension shapes = _ from lanes]
  exact (Measure.map_comp _ (fun (point : Fin (dimension + 1) → Carrier) lane => clamp (point lane)) reshape _
    reshape_measurable).symm

/-- A lane read as a tensor of the empty shape. -/
theorem single_measurable :
    MeasurableMap FirstOrder.positive.space
      (Space.pi fun _ : Shape.Index ([] : Shape) => FirstOrder.positive.space)
      (fun (value : base.positive) (_ : Shape.Index ([] : Shape)) => value) :=
  Space.pi_measurable fun _ => MeasurableMap.identity _

/-- The `vmap` draws independent rate-one Gammas at the concentration's lanes,
read as a positive tensor. -/
theorem vmap_kernel {context : Ctx} {environment : FirstOrderContext context}
    {concentration : Val context (Weights dimension)} (pure : Pure concentration)
    (meaning : FirstOrderInterpretation environment
      (FirstOrder.tensor [dimension + 1] FirstOrder.positive)
      (.vmap concentration (draw (context := context))))
    (input : Env base context) :
    meaning.kernel input =
      (Analysis.Dirichlet.gammas (dimension + 1) (lanes (concentration.eval base pure input))).map
        tensorOf tensorOf_measurable := by
  let bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons FirstOrder.positive environment)
      FirstOrder.positive (draw (context := context)) := ⟨meaning.interpretable.2⟩
  let shapes := lanes (concentration.eval base pure input)
  let factor := fun index : Shape.Index [dimension + 1] =>
    bodyMeaning.graded.precomp (fun ρ => (concentration.eval base pure ρ index, ρ))
      (FirstOrderInterpretation.entry_measurable (e := environment) FirstOrder.positive pure index)
  let single := fun lane : Fin (dimension + 1) =>
    GradedKernel.product [] fun index => factor (lane, index)
  have laneEqual : ∀ lane, (single lane).kernel input =
      ((positiveLane lane).map _ single_measurable) shapes := by
    intro lane
    rw [Kernel.map_apply]
    change ((bodyMeaning.kernel (concentration.eval base pure input (lane, ()), input)).map _
      single_measurable) = ((Analysis.Gamma.law (shapes lane) one).map clamp clamp_measurable).map _
        single_measurable
    rw [draw_kernel (environment := environment),
      ← gamma_map_clamp (concentration.eval base pure input (lane, ())).property]
    rfl
  rw [FirstOrderInterpretation.kernel_vmap_apply FirstOrder.positive meaning bodyMeaning pure input,
    gammas_map_tensorOf]
  change (Kernel.map (GradedKernel.finProduct (dimension + 1) single).kernel _ _) input = _
  rw [Kernel.map_apply, finProduct_kernel_apply,
    Kernel.finProduct_congr_at (dimension + 1) _ _ _
      (fun lane => (positiveLane_finite lane).map _ single_measurable) input shapes laneEqual,
    Kernel.finProduct_map_apply _ single_measurable (dimension + 1) positiveLane positiveLane_finite,
    Measure.map_comp]
  exact Measure.map_congr_function _ _ _ rfl

/-! ### Normalizing -/

/-- Normalizing a positive tensor is measurable. -/
theorem normalized_measurable {context : Ctx} (environment : FirstOrderContext context)
    (input : Env base context) :
    MeasurableMap (FirstOrder.tensor [dimension + 1] FirstOrder.positive).space
      (FirstOrder.tensor [dimension + 1] FirstOrder.positive).space
      (fun point => (normalized (dimension := dimension)).eval base normalized_pure (point, input)) :=
  MeasurableMap.comp
    (ValueMeasurable.of_pure
      (FirstOrderContext.cons (FirstOrder.tensor [dimension + 1] FirstOrder.positive) environment)
      (FirstOrder.tensor [dimension + 1] FirstOrder.positive) normalized normalized_pure)
    (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ environment.space input))

/-- A point of the positive orthant reads back as its own lanes. -/
theorem lanes_tensorOf {point : Fin (dimension + 1) → Carrier}
    (positive : Analysis.Dirichlet.positiveOrthant (dimension + 1) point) :
    lanes (tensorOf point) = point :=
  funext fun lane => congrArg Subtype.val (clamp_of_positive (positive lane))

/-- On the positive orthant, normalizing commutes with reading the lanes as a
tensor. -/
theorem normalized_tensorOf {context : Ctx} (input : Env base context)
    {point : Fin (dimension + 1) → Carrier}
    (positive : Analysis.Dirichlet.positiveOrthant (dimension + 1) point) :
    (normalized (dimension := dimension)).eval base normalized_pure (tensorOf point, input) =
      tensorOf (Analysis.Dirichlet.normalize (dimension + 1) point) := by
  funext index
  have read := normalized_eval (tensorOf point) input index
  rw [lanes_tensorOf positive, show (tensorOf point index).val = point index.1 from
    congrArg Subtype.val (clamp_of_positive (positive index.1))] at read
  have quotientPositive : lt zero (div (point index.1) (additiveLaws.finSum (dimension + 1) point)) :=
    read ▸ ((normalized (dimension := dimension)).eval base normalized_pure
      (tensorOf point, input) index).property
  apply Subtype.ext
  rw [read]
  exact (congrArg Subtype.val (clamp_of_positive quotientPositive)).symm

/-- The sampler's kernel at a concentration is the Dirichlet law there, read on
the positive tensors. -/
theorem code_kernel {context : Ctx} {environment : FirstOrderContext context}
    {concentration : Val context (Weights dimension)} (pure : Pure concentration)
    (meaning : FirstOrderInterpretation environment
      (FirstOrder.tensor [dimension + 1] FirstOrder.positive) (code dimension concentration))
    (input : Env base context) :
    meaning.kernel input = kernel dimension (concentration.eval base pure input, ()) := by
  have shapesPositive : ∀ lane, lt zero (lanes (concentration.eval base pure input) lane) :=
    fun lane => (concentration.eval base pure input (lane, ())).property
  have unfolded : code dimension concentration = .bind (.vmap concentration draw) (.ret normalized) :=
    rfl
  rw [kernel_congr_code unfolded meaning,
    FirstOrderInterpretation.kernel_bind_ret (FirstOrder.tensor [dimension + 1] FirstOrder.positive)
      normalized_pure _ input (normalized_measurable environment input),
    vmap_kernel pure]
  refine (Measure.map_comp _ tensorOf _ tensorOf_measurable
    (normalized_measurable environment input)).trans ?_
  rw [kernel_apply, ← Analysis.Dirichlet.gammas_map_normalize shapesPositive]
  refine Eq.trans ?_ (Measure.map_comp _ _ tensorOf
    (Analysis.Dirichlet.normalize_measurable (dimension + 1)) tensorOf_measurable).symm
  exact Measure.map_congr_on _ (Analysis.Dirichlet.gammas_positiveOrthant shapesPositive) _ _
    fun _ positive => normalized_tensorOf input positive

/-! ### The law -/

/-- One lane's draw has a meaning in every context. -/
theorem draw_interpretable {context : Ctx} : Interpretable (draw (context := context)) :=
  draw_eq ▸ Gamma.gamma_interpretable.subst _
    fun boundVar => Interpretable.of_pure (Gamma.callSubstitution_pure rfl rfl boundVar)

/-- The sampler has a meaning at every pure concentration. -/
theorem code_interpretable {context : Ctx} {concentration : Val context (Weights dimension)}
    (pure : Pure concentration) : Interpretable (code dimension concentration) :=
  ⟨⟨Interpretable.of_pure pure, draw_interpretable⟩,
    (Interpretable.of_pure normalized_pure : Interpretable (normalized (dimension := dimension)))⟩

/-- A probability law of a first-order type is determined by its measure. -/
theorem lawMeasure_injective {ty : Ty} (result : FirstOrder ty)
    {first second : QuasiBorel.Probability.Law (HigherOrder.space ty)}
    (equal : HigherOrder.lawMeasure .prob result first = HigherOrder.lawMeasure .prob result second) :
    first = second := by
  have giry : QuasiBorel.Probability.StandardBorel.toGiry result.standardBorel
      (QuasiBorel.Probability.map (HigherOrder.toAtomic result) first) =
        QuasiBorel.Probability.StandardBorel.toGiry result.standardBorel
          (QuasiBorel.Probability.map (HigherOrder.toAtomic result) second) := Subtype.ext equal
  have mapped := congrArg (QuasiBorel.Probability.StandardBorel.ofGiry result.standardBorel) giry
  rw [QuasiBorel.Probability.StandardBorel.ofGiry_toGiry,
    QuasiBorel.Probability.StandardBorel.ofGiry_toGiry] at mapped
  have inverse : QuasiBorel.Hom.comp (HigherOrder.ofAtomic result) (HigherOrder.toAtomic result) =
      QuasiBorel.Hom.identity _ := QuasiBorel.Hom.ext (HigherOrder.ofAtomic_toAtomic result)
  have back := congrArg (QuasiBorel.Probability.map (HigherOrder.ofAtomic result)).toFun mapped
  change (QuasiBorel.Hom.comp (QuasiBorel.Probability.map (HigherOrder.ofAtomic result))
    (QuasiBorel.Probability.map (HigherOrder.toAtomic result))) first =
      (QuasiBorel.Hom.comp (QuasiBorel.Probability.map (HigherOrder.ofAtomic result))
        (QuasiBorel.Probability.map (HigherOrder.toAtomic result))) second at back
  rw [← QuasiBorel.Probability.map_comp, inverse, QuasiBorel.Probability.map_id] at back
  exact back

/-- Reading the Dirichlet law back across the isomorphism recovers the kernel. -/
theorem value_lawMeasure (input : (HigherOrder.environment [Weights dimension]).Carrier) :
    HigherOrder.lawMeasure .prob (FirstOrder.tensor [dimension + 1] FirstOrder.positive)
        (value dimension input) =
      kernel dimension (HigherOrder.toAtomicEnvironment (weightsEnvironment dimension) input) := by
  let tensors := FirstOrder.tensor [dimension + 1] FirstOrder.positive
  have inverse : QuasiBorel.Hom.comp (HigherOrder.toAtomic tensors) (HigherOrder.ofAtomic tensors) =
      QuasiBorel.Hom.identity _ := QuasiBorel.Hom.ext (HigherOrder.toAtomic_ofAtomic tensors)
  show (QuasiBorel.Probability.StandardBorel.toGiry _
    (QuasiBorel.Probability.map (HigherOrder.toAtomic tensors)
      (QuasiBorel.Probability.map (HigherOrder.ofAtomic tensors) _))).val = _
  change (QuasiBorel.Probability.StandardBorel.toGiry _
    ((QuasiBorel.Hom.comp (QuasiBorel.Probability.map (HigherOrder.toAtomic tensors))
      (QuasiBorel.Probability.map (HigherOrder.ofAtomic tensors))) _)).val = _
  rw [← QuasiBorel.Probability.map_comp, inverse, QuasiBorel.Probability.map_id]
  exact congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

/-- The sampler's meaning at a concentration is the Dirichlet law there. -/
@[trust_claim] theorem dirichlet_law
    (interpretable : Interpretable (code dimension (.var .head) : Code [Weights dimension] .prob _))
    (input : (HigherOrder.environment [Weights dimension]).Carrier) :
    interpret (code dimension (.var .head)) interpretable input = value dimension input := by
  apply lawMeasure_injective (FirstOrder.tensor [dimension + 1] FirstOrder.positive)
  let meaning : FirstOrderInterpretation (weightsEnvironment dimension)
      (FirstOrder.tensor [dimension + 1] FirstOrder.positive)
      (code dimension (.var .head) : Code [Weights dimension] .prob _) := ⟨interpretable⟩
  have read := FirstOrderInterpretation.kernel_apply meaning
    (HigherOrder.toAtomicEnvironment (weightsEnvironment dimension) input)
  rw [HigherOrder.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read, value_lawMeasure, code_kernel rfl meaning]
  rfl

end RePPL.Distributions.Dirichlet
