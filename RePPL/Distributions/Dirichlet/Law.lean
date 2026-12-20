module
public meta import RePPL.Ch.Syntax.Binding.SubstRule
public import RePPL.Distributions.Gamma.Law
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim
meta import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Ch.Carrier.Kernel.Rows
public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Distributions.Dirichlet.Code
public import RePPL.Distributions.Dirichlet.Source
public import RePPL.Ch.Meaning.FirstOrder.Reads

@[expose] public section

/-! # The Dirichlet sampler draws the Dirichlet law

The `vmap` draws independent rate-one Gamma variates, one per lane, so its
kernel is Probability's product of Gamma lanes, read on the positive tensors
(`vmap_kernel`). The Gamma laws give every lane a positive value, so dividing
by the total there is Probability's normalization, and normalized independent
Gammas have the Dirichlet law (`code_kernel`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Dirichlet.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Space
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

variable {dimension : Nat}

/-! ### Purity and evaluation -/

theorem total_pure {context : Ctx} {draws : Val context (Code.Weights dimension)}
    (pure : Pure draws) :
    (count : Nat) → (bound : count ≤ dimension) →
      Pure (Code.total draws count bound)
  | 0, _ => Bool.and_eq_true_iff.mpr ⟨pure, rfl⟩
  | count + 1, bound =>
      Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨pure, rfl⟩, total_pure pure count (Nat.le_of_succ_le bound)⟩

/-- The total evaluates to the sum of the trailing `count + 1` lanes. -/
theorem total_eval {context : Ctx} {draws : Val context (Code.Weights dimension)}
    (pure : Pure draws) (input : Env base context) :
    (count : Nat) → (bound : count ≤ dimension) →
      ((Code.total draws count bound).eval base (total_pure pure count bound) input).val =
        additiveLaws.finSum (count + 1)
          (fun index =>
            (draws.eval base pure input (⟨dimension - count + index.1, by omega⟩, ())).val)
  | 0, _ => by
      simp only [Code.total, Code.lane, phrase_eval]
      have zeroIndex : (⟨dimension - 0 + (0 : Fin 1).1, by omega⟩ : Fin (dimension + 1)) =
          ⟨dimension, Nat.lt_succ_self dimension⟩ := Fin.ext (by simp)
      show (draws.eval base pure input (⟨dimension, Nat.lt_succ_self dimension⟩, ())).val =
          add (draws.eval base pure input (⟨dimension - 0 + (0 : Fin 1).1, by omega⟩, ())).val
            zero
      rw [zeroIndex, add_zero]
  | count + 1, bound => by
      simp only [Code.total, Code.lane, phrase_eval, BinaryOp.eval]
      show add (draws.eval base pure input
            (⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, ())).val
          ((Code.total draws count (Nat.le_of_succ_le bound)).eval base
            (total_pure pure count (Nat.le_of_succ_le bound)) input).val = _
      rw [total_eval pure input count (Nat.le_of_succ_le bound)]
      show add (draws.eval base pure input
            (⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩, ())).val
          (additiveLaws.finSum (count + 1)
            (fun index =>
              (draws.eval base pure input (⟨dimension - count + index.1, by omega⟩, ())).val)) =
        add (draws.eval base pure input
            (⟨dimension - (count + 1) + (0 : Fin (count + 2)).1, by omega⟩, ())).val
          (additiveLaws.finSum (count + 1)
            (fun index =>
              (draws.eval base pure input
                (⟨dimension - (count + 1) + index.succ.1, by omega⟩, ())).val))
      refine congr (congrArg add
        (congrArg (fun idx => (draws.eval base pure input (idx, ())).val) (Fin.ext (by simp))))
        (congrArg (additiveLaws.finSum (count + 1)) (funext fun index =>
          congrArg (fun idx => (draws.eval base pure input (idx, ())).val)
            (Fin.ext (by simp; omega))))

/-- The full total evaluates to the sum of all lanes. -/
theorem total_eval_all {context : Ctx} {draws : Val context (Code.Weights dimension)}
    (pure : Pure draws) (input : Env base context) :
    ((Code.total draws dimension (Nat.le_refl dimension)).eval base
        (total_pure pure dimension (Nat.le_refl dimension)) input).val =
      additiveLaws.finSum (dimension + 1)
        (fun index => (draws.eval base pure input (index, ())).val) := by
  rw [total_eval pure input dimension (Nat.le_refl dimension)]
  refine congrArg (additiveLaws.finSum (dimension + 1)) (funext fun index => ?_)
  exact congrArg (fun idx => (draws.eval base pure input (idx, ())).val) (Fin.ext (by simp))

theorem normalized_pure {context : Ctx} :
    Pure (Code.normalized (dimension := dimension) (context := context)) :=
  Bool.and_eq_true_iff.mpr ⟨rfl, total_pure rfl dimension (Nat.le_refl dimension)⟩

/-- Each lane of the normalized tensor is that lane over the lanes' total. -/
theorem normalized_eval {context : Ctx}
    (point : Shape.Index [dimension + 1] → base.Refined .positive) (input : Env base context)
    (index : Shape.Index [dimension + 1]) :
    ((Code.normalized (dimension := dimension)).eval base normalized_pure (point, input)
        index).val =
      div (point index).val (additiveLaws.finSum (dimension + 1) (Code.lanes point)) := by
  have read := total_eval_all (draws := (.var .head : Val (Code.Weights dimension :: context) _)) rfl
    (point, input)
  simp only [Code.normalized, phrase_eval, Var.get, BinaryOp.eval]
  show div (point index).val
      ((Code.total (.var .head) dimension (Nat.le_refl dimension)).eval base _ (point, input)).val =
    _
  rw [read]
  simp only [phrase_eval, Var.get] <;> rfl

/-! ### Independent Gamma lanes -/

/-- λCh's finite product of graded kernels is Probability's finite product of their
kernels. -/
theorem finProduct_kernel_apply {σ β : Type} {source : Space σ} {target : Space β} {grade : Grade} :
    (extent : Nat) →
      (family : Fin extent → GradedKernel source target grade) →
      (input : σ) →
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
    (carried : (measure.comap Gamma.Code.inclusion).map Gamma.Code.inclusion.function
        Gamma.Code.inclusion.measurable = measure) :
    measure.map Code.clamp Code.clamp_measurable = measure.comap Gamma.Code.inclusion := by
  calc
    measure.map Code.clamp Code.clamp_measurable =
      ((measure.comap Gamma.Code.inclusion).map Gamma.Code.inclusion.function
          Gamma.Code.inclusion.measurable).map
        Code.clamp Code.clamp_measurable :=
      congrArg (fun measure => measure.map Code.clamp Code.clamp_measurable) carried.symm
    _ = (measure.comap Gamma.Code.inclusion).map (fun value => value)
        (MeasurableMap.identity _) := by
      rw [Measure.map_comp]
      exact Measure.map_congr_function _ _ _
        (funext fun value => Code.clamp_of_positive value.property)
    _ = _ := Measure.map_id _

/-- At a positive shape, reading a rate-one Gamma draw as a positive real never
takes the fallback. -/
theorem gamma_map_clamp {shape : Carrier} (positive : lt zero shape) :
    (Analysis.Gamma.law shape one).map Code.clamp Code.clamp_measurable =
      (Analysis.Gamma.law shape one).comap Gamma.Code.inclusion :=
  map_clamp (Analysis.Gamma.law_comap_map positive one_positive)

/-- A first-order kernel depends on its code only up to equality. Unfolding a
code inside a kernel is slow, so the equality is transported instead. -/
theorem kernel_congr_code {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {first second : Code context grade ty} (equal : first = second)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment result first) :
    meaning.kernel =
      (⟨equal ▸ meaning.safe⟩ : Safe.FirstOrder.FirstOrderInterpretation environment result
        second).kernel := by
  subst equal
  rfl

theorem draw_eq {context : Ctx} :
    (Code.draw (context := context)) =
      Gamma.Code.gamma.subst
        (Gamma.Law.callSubstitution (.var .head) (.rat .positive ⟨1, by decide⟩)) :=
  rfl

/-- One lane's draw is safe in every context. -/
@[trust_claim] theorem draw_safe {context : Ctx} :
    Safe (Code.draw (context := context)) Set.univ := by
  rw [draw_eq]
  exact Safe.subst Gamma.Code.gamma _
    (fun boundVar => Safe.of_pure (Gamma.Law.callSubstitution_pure rfl rfl boundVar) Set.univ)
    Gamma.Boost.gamma_safe

/-- One lane's draw is the rate-one Gamma law at the lane's concentration. -/
theorem draw_kernel {context : Ctx} {environment : FirstOrderContext context}
    (meaning : Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.real .positive) environment) (FirstOrder.real .positive)
      (Code.draw (context := context)))
    (shape : base.Refined .positive) (input : Env base context) :
    meaning.kernel (shape, input) =
      (Analysis.Gamma.law shape.val one).comap Gamma.Code.inclusion := by
  rw [kernel_congr_code draw_eq meaning, Gamma.Law.gamma_call_kernel rfl rfl,
    Gamma.Code.kernel_apply]
  simp only [phrase_eval, Var.get]
  congr 2
  exact Probability.Real.Construction.Dedekind.ofRat_one

/-- The rate-one Gamma lanes, read as positive reals. -/
noncomputable def positiveLane (lane : Fin (dimension + 1)) :
    Kernel (Space.pi fun _ : Fin (dimension + 1) => borel) (FirstOrder.real .positive).space :=
  (Analysis.Dirichlet.gammaLane (dimension + 1) lane).map Code.clamp Code.clamp_measurable

noncomputable def positiveLane_finite (lane : Fin (dimension + 1)) :
    Kernel.IsSFinite (positiveLane lane) :=
  (Analysis.Dirichlet.gammaLane_finite (dimension + 1) lane).map Code.clamp Code.clamp_measurable

/-- Independent rate-one Gamma draws, read as positive reals. -/
noncomputable def positiveLanes (dimension : Nat) :
    Kernel (Space.pi fun _ : Fin (dimension + 1) => borel)
      (Space.pi fun _ : Fin (dimension + 1) => (FirstOrder.real .positive).space) :=
  Kernel.finProduct (dimension + 1) positiveLane positiveLane_finite

/-- A tuple of lanes as a tensor of shape `[dimension + 1]`. -/
def reshape (table : Fin (dimension + 1) → base.Refined .positive) :
    Shape.Index [dimension + 1] → base.Refined .positive :=
  fun index => table index.1

theorem reshape_measurable :
    MeasurableMap (Space.pi fun _ : Fin (dimension + 1) => (FirstOrder.real .positive).space)
      (FirstOrder.tensor [dimension + 1] (.real .positive)).space
      (reshape (dimension := dimension)) :=
  Space.pi_measurable fun index =>
    Space.coordinate_measurable (fun _ : Fin (dimension + 1) => (FirstOrder.real .positive).space)
      index.1

/-- Independent Gammas read as a tensor are independent positive lanes,
reshaped. -/
theorem gammas_map_tensorOf (shapes : Fin (dimension + 1) → Carrier) :
    (Analysis.Dirichlet.gammas (dimension + 1) shapes).map Code.tensorOf Code.tensorOf_measurable =
      (positiveLanes dimension shapes).map reshape reshape_measurable := by
  have lanes := Kernel.finProduct_map_apply Code.clamp Code.clamp_measurable (dimension + 1)
    (Analysis.Dirichlet.gammaLane (dimension + 1)) (Analysis.Dirichlet.gammaLane_finite _)
    positiveLane_finite shapes
  rw [show positiveLanes dimension shapes = _ from lanes]
  exact (Measure.map_comp _
    (fun (point : Fin (dimension + 1) → Carrier) lane => Code.clamp (point lane)) reshape _
    reshape_measurable).symm

/-- The `vmap` draws independent rate-one Gammas at the concentration's lanes,
read as a positive tensor. -/
theorem vmap_kernel {context : Ctx} {environment : FirstOrderContext context}
    {concentration : Val context (Code.Weights dimension)} (pure : Pure concentration)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment
      (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive))
      (.vmap concentration (Code.draw (context := context))))
    (input : Env base context) :
    meaning.kernel input =
      (Analysis.Dirichlet.gammas (dimension + 1)
          (Code.lanes (concentration.eval base pure input))).map
        Code.tensorOf Code.tensorOf_measurable := by
  let bodyMeaning : Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.real .positive) environment) (FirstOrder.real .positive)
      (Code.draw (context := context)) := ⟨draw_safe⟩
  let shapes := Code.lanes (concentration.eval base pure input)
  let factor := fun index : Shape.Index [dimension + 1] =>
    bodyMeaning.graded.precomp (fun ρ => (concentration.eval base pure ρ index, ρ))
      (Safe.FirstOrder.FirstOrderInterpretation.entry_measurable (e := environment)
        (FirstOrder.real .positive) pure (Safe.of_pure pure _) index)
  have laneEqual : ∀ lane, (factor (lane, ())).kernel input = positiveLane lane shapes := by
    intro lane
    change bodyMeaning.kernel (concentration.eval base pure input (lane, ()), input) =
      (Analysis.Gamma.law (shapes lane) one).map Code.clamp Code.clamp_measurable
    rw [draw_kernel (environment := environment),
      ← gamma_map_clamp (concentration.eval base pure input (lane, ())).property]
    rfl
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_vmap_apply (FirstOrder.real .positive) meaning
      bodyMeaning pure input,
    gammas_map_tensorOf, RePPL.Ch.Carrier.Kernel.GradedKernel.product_flat, finProduct_kernel_apply]
  erw [Kernel.finProduct_congr_at (dimension + 1) _ _ _ positiveLane_finite input shapes laneEqual]
  exact Measure.map_congr_function _ _ _ rfl

/-! ### Normalizing -/

/-- Normalizing a positive tensor is measurable. -/
theorem normalized_measurable {context : Ctx} (environment : FirstOrderContext context)
    (input : Env base context) :
    MeasurableMap (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive)).space
      (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive)).space (fun point =>
        (Code.normalized (dimension := dimension)).eval base normalized_pure (point, input)) :=
  MeasurableMap.comp
    (Measurable.Evidence.valueMeasurable
      (FirstOrderContext.cons (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive))
        environment)
      (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive)) Code.normalized
      normalized_pure)
    (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ environment.space input))

/-- A point of the positive orthant reads back as its own lanes. -/
theorem lanes_tensorOf {point : Fin (dimension + 1) → Carrier}
    (positive : Analysis.Dirichlet.positiveOrthant (dimension + 1) point) :
    Code.lanes (Code.tensorOf point) = point :=
  funext fun lane => congrArg Subtype.val (Code.clamp_of_positive (positive lane))

/-- On the positive orthant, normalizing commutes with reading the lanes as a
tensor. -/
theorem normalized_tensorOf {context : Ctx} (input : Env base context)
    {point : Fin (dimension + 1) → Carrier}
    (positive : Analysis.Dirichlet.positiveOrthant (dimension + 1) point) :
    (Code.normalized (dimension := dimension)).eval base normalized_pure
        (Code.tensorOf point, input) =
      Code.tensorOf (Analysis.Dirichlet.normalize (dimension + 1) point) := by
  funext index
  have read := normalized_eval (Code.tensorOf point) input index
  rw [lanes_tensorOf positive,
    show (Code.tensorOf point index).val = point index.1
      from congrArg Subtype.val (Code.clamp_of_positive (positive index.1))] at read
  have quotientPositive : lt zero
      (div (point index.1) (additiveLaws.finSum (dimension + 1) point)) :=
    read ▸ ((Code.normalized (dimension := dimension)).eval base normalized_pure
      (Code.tensorOf point, input) index).property
  apply Subtype.ext
  rw [read]
  exact (congrArg Subtype.val (Code.clamp_of_positive quotientPositive)).symm

/-- The sampler's kernel at a concentration is the Dirichlet law there, read on
the positive tensors. -/
theorem code_kernel {context : Ctx} {environment : FirstOrderContext context}
    {concentration : Val context (Code.Weights dimension)} (pure : Pure concentration)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment
      (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive))
      (Code.code dimension concentration))
    (input : Env base context) :
    meaning.kernel input = Code.kernel dimension (concentration.eval base pure input, ()) := by
  have shapesPositive : ∀ lane,
      lt zero (Code.lanes (concentration.eval base pure input) lane) := fun lane =>
        (concentration.eval base pure input (lane, ())).property
  have unfolded : Code.code dimension concentration =
      .bind (.vmap concentration Code.draw) (.ret Code.normalized) := rfl
  rw [kernel_congr_code unfolded meaning,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret
      (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive)) normalized_pure _
      (Safe.FirstOrder.FirstOrderInterpretation.ret normalized_pure) input
      (normalized_measurable environment input),
    vmap_kernel pure]
  refine (Measure.map_comp _ Code.tensorOf _ Code.tensorOf_measurable
      (normalized_measurable environment input)).trans
    ?_
  rw [Code.kernel_apply, ← Analysis.Dirichlet.gammas_map_normalize shapesPositive]
  refine Eq.trans ?_
    (Measure.map_comp _ _ Code.tensorOf (Analysis.Dirichlet.normalize_measurable (dimension + 1))
      Code.tensorOf_measurable).symm
  exact Measure.map_congr_on _ (Analysis.Dirichlet.gammas_positiveOrthant shapesPositive) _ _
    fun _ positive => normalized_tensorOf input positive

/-! ### The law -/

/-- Substitution reaches the total's draws. -/
theorem total_subst {source target : Ctx} (substitution : Binding.Substitution source target)
    (draws : Val source (Code.Weights dimension)) :
    (count : Nat) → (bound : count ≤ dimension) →
      (Code.total draws count bound).subst substitution =
        Code.total (draws.subst substitution) count bound
  | 0, _ => by simp only [Code.total, Code.lane, phrase_walk]
  | count + 1, bound => by
      simp only [Code.total, Code.lane, phrase_walk]
      exact congrArg (Phrase.binary _ _)
        (total_subst substitution draws count (Nat.le_of_succ_le bound))

/-- Substitution reaches the sampler's concentration: the sampler at a phrase is
the sampler at a variable, called at that phrase. -/
@[phrase_subst] theorem code_subst {source target : Ctx} (substitution : Binding.Substitution source target)
    (concentration : Val source (Code.Weights dimension)) :
    (Code.code dimension concentration).subst substitution =
      Code.code dimension (concentration.subst substitution) := by
  have draws : (Code.draw (context := source)).subst (Binding.Substitution.lift substitution) =
      Code.draw := by
    simp only [Code.draw, phrase_walk]
    rw [Phrase.call_subst, Binding.Assignment.subst_cons, Binding.Assignment.subst_cons,
      Binding.Assignment.subst_nil]
    rfl
  simp only [Code.code, Code.normalized, phrase_walk]
  rw [total_subst, draws]
  rfl

/-- The sampler is safe at every pure concentration. -/
@[trust_claim] theorem code_safe {context : Ctx}
    {concentration : Val context (Code.Weights dimension)} (pure : Pure concentration) :
    Safe (Code.code dimension concentration) Set.univ := by
  apply Safe.Meaning.bind_safe
  · exact Safe.vmap (Safe.of_pure pure _)
      (Safe.safe_restrict Code.draw (fun _ _ => trivial) draw_safe)
  · exact Safe.ret (Safe.of_pure normalized_pure _)

/-- The standalone Dirichlet source is safe. -/
@[safe_rule] theorem source_safe {dimension : Nat} :
    Safe (Source.source dimension) Set.univ := by
  unfold Source.source
  exact code_safe rfl

/-- Reading the Dirichlet law back across the isomorphism recovers the kernel. -/
theorem value_lawMeasure (input : (Space.Types.environment [Code.Weights dimension]).Carrier) :
    FirstOrder.Values.lawMeasure .prob
        (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive))
        (Code.value dimension input) =
      Code.kernel dimension
        (FirstOrder.Values.toAtomicEnvironment (Code.weightsEnvironment dimension) input) := by
  let tensors := FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive)
  have inverse : QuasiBorel.Hom.comp (Space.Comparison.toAtomic tensors)
        (Space.Comparison.ofAtomic tensors) = QuasiBorel.Hom.identity _ :=
    QuasiBorel.Hom.ext (Space.Comparison.toAtomic_ofAtomic tensors)
  show (QuasiBorel.Probability.StandardBorel.toGiry _
      (QuasiBorel.Probability.map (Space.Comparison.toAtomic tensors)
        (QuasiBorel.Probability.map (Space.Comparison.ofAtomic tensors) _))).val = _
  change (QuasiBorel.Probability.StandardBorel.toGiry _
    ((QuasiBorel.Hom.comp (QuasiBorel.Probability.map (Space.Comparison.toAtomic tensors))
      (QuasiBorel.Probability.map (Space.Comparison.ofAtomic tensors))) _)).val = _
  rw [← QuasiBorel.Probability.map_comp, inverse, QuasiBorel.Probability.map_id]
  exact congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

/-- The sampler's meaning at a concentration is the Dirichlet law there. -/
@[trust_claim] theorem dirichlet_law
    (safe : Safe (Code.code dimension (.var .head) : Code [Code.Weights dimension] .prob _)
      Set.univ)
    (input : (Space.Types.environment [Code.Weights dimension]).Carrier) :
    Safe.Meaning.meaning (Code.code dimension (.var .head)) safe input =
      Code.value dimension input := by
  apply FirstOrder.Values.lawMeasure_injective .prob
    (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive))
  let meaning : Safe.FirstOrder.FirstOrderInterpretation (Code.weightsEnvironment dimension)
      (FirstOrder.tensor [dimension + 1] (FirstOrder.real .positive))
      (Code.code dimension (.var .head) : Code [Code.Weights dimension] .prob _) := ⟨safe⟩
  have read := Safe.FirstOrder.FirstOrderInterpretation.kernel_apply meaning
    (FirstOrder.Values.toAtomicEnvironment (Code.weightsEnvironment dimension) input)
  rw [FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read, value_lawMeasure, code_kernel rfl meaning]
  simp only [phrase_eval, Var.get] <;> rfl

end RePPL.Distributions.Dirichlet.Law
