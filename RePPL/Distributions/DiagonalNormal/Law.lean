module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.DiagonalNormal.Code
public import RePPL.Ch.Meaning.FirstOrder.MemoProduct
public import Probability.Measure.Kernel.Pi.Integral
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Analysis.Gaussian.SecondMoment
public import Probability.Inference.Derivative.Continuous.Integral
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

/-! # The diagonal Normal's law

At every reading and every parameter `θ = (μ, ρ)`, the sampler's lanes are
independent, and lane `d` draws from `N(μ_d, exp (2 ρ_d))`: its law is the
product law of those Normals (`diagonalNormal_isProduct`), which Probability's
`Pi.IsProduct` states and makes unique. The proof reads the sampler as the
`vmap` of its lane (`diagonalNormal_eq`). A `vmap`'s kernel is the shape
product of the lane's kernel at each entry, the shape product is a product law
of its factors, and each factor is the `gaussian` call at the lane's argument
(`lane_kernel`).

The reparameterization `w_d = μ_d + exp ρ_d · ε_d` carries `D` independent
standard Normals (`standardVector`) to the same product law, since the root of
the variance `exp (2ρ)` is `exp ρ` (`sqrt_variance`, `laneAffine_law`). Product
laws are unique, so the sampler's law is the standard vector pushed through the
reparameterization (`diagonalNormal_affine`). The tangent of that map is linear
in the parameter's tangent and needs no division.

A product law integrates a sum of lane readings lane by lane, so the sum of a
draw's squares has mean `Σ_d (exp (2ρ_d) + μ_d²)` under the sampler
(`diagonalNormal_squareSum`), and `D` under the standard vector
(`standardVector_squareSum`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.DiagonalNormal.Law

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis (exp exp_positive exp_add)

variable {D : Nat}

/-- A parameter: a mean and a log scale per lane. -/
abbrev Parameter (D : Nat) : Type := (ty% ℝ^[D] × ℝ^[D]).denote base

/-- A draw: one real per lane. -/
abbrev Draw (D : Nat) : Type := (ty% ℝ^[D]).denote base

/-- A lane's variance at log scale `ρ`: `exp (2ρ)`. -/
noncomputable def variance (scale : selection.Carrier) : selection.Carrier :=
  exp (mul (selection.ofRat 2) scale)

theorem variance_positive (scale : selection.Carrier) : lt zero (variance scale) := exp_positive _

/-- Lane `index`'s law at `θ`: `N(μ_index, exp (2 ρ_index))`, on the line. -/
noncomputable def laneLaw (θ : Parameter D) (index : Shape.Index [D]) : Measure (realSpace .all) :=
  (Probability.Analysis.Gaussian.law (θ.1 index).val (variance (θ.2 index).val)).map
    Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable

/-! ### The product law -/

/-- A lane at the pair `(μ, ρ)` draws from `N(μ, exp (2ρ))`. -/
@[trust_claim] theorem lane_kernel (D : Nat) (pair : (ty% ℝ × ℝ).denote base) (θ : Parameter D) :
    (Code.laneReading D).kernel (pair, θ, ()) =
      (Probability.Analysis.Gaussian.law pair.1.val (variance pair.2.val)).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  let substitution : Substitution [Normal.Polar.Proposal.parameterType]
      [.product (.real .all) (.real .all), Code.parameterType D] :=
    (RePPL.Ch.Syntax.Binding.Assignment.cons (Code.laneArgument (D := D))
      RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
  have imagesPure : ∀ {ty : Ty} (boundVar : Var [Normal.Polar.Proposal.parameterType] ty),
      Pure (substitution boundVar) :=
    (Normal.Polar.Reading.callSubstitution_measurable (Code.laneEnvironment D)
      (Code.laneArgument (D := D)) (Code.laneArgumentEvidence D)).pure
  have imagesSafe : ∀ {ty : Ty} (boundVar : Var [Normal.Polar.Proposal.parameterType] ty),
      Meaning.Safe (substitution boundVar) Probability.Measure.Set.univ := fun boundVar =>
        Meaning.Safe.of_pure (imagesPure boundVar) _
  let called :=
    Normal.Polar.Reading.gaussianReading.subst (Code.laneEnvironment D) substitution imagesSafe
  have kernels := FirstOrderInterpretation.kernel_congr (Code.laneReading D) called (Code.lane_eq D)
  refine (congrArg
      (fun kernel : Kernel (Code.laneEnvironment D).space (FirstOrder.real .all).space =>
        kernel (pair, θ, ()))
      kernels).trans
    ?_
  refine (FirstOrderInterpretation.kernel_subst_apply called Normal.Polar.Reading.gaussianReading
      imagesPure imagesSafe (pair, θ, ())).trans
    ?_
  refine (Normal.Polar.Family.Kernel.gaussian_kernel_at Normal.Polar.Reading.gaussianReading _).trans
    ?_
  change (Normal.kernel (Normal.decode (Phrase.eval base (Code.laneArgument (D := D)) (Code.laneArgument_pure D)
    (pair, θ, ())))).map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable = _
  simp only [Code.laneArgument, phrase_eval, Var.get]
  rfl

/-- The sampler's lanes are independent, and lane `d` draws from
`N(μ_d, exp (2 ρ_d))`, at every reading and every parameter. -/
@[trust_claim] theorem diagonalNormal_isProduct
    (reading : FirstOrderInterpretation (Code.parameterEnvironment D) (.tensor [D] (.real .all))
      (Code.diagonalNormal (D := D)))
    (θ : Parameter D) : Pi.IsProduct (reading.kernel (θ, ())) (laneLaw θ) := by
  have law : reading.kernel (θ, ()) = _ := FirstOrderInterpretation.kernel_vmap_apply
    (.product (.real .all) (.real .all)) (values := Code.lanes (D := D))
    (body := Code.lane (D := D)) reading (Code.laneReading D) (Code.lanes_pure D) (θ, ())
  rw [law]
  refine (Meaning.FirstOrder.MemoProduct.product_isProduct (θ, ()) [D] _).congr_laws fun index => ?_
  refine (lane_kernel D ((Code.lanes (D := D)).eval base (Code.lanes_pure D) (θ, ()) index) θ).trans
    ?_
  simp only [laneLaw, Code.lanes, phrase_eval, Var.get] <;> rfl

/-! ### The reparameterization -/

/-- The standard Normal on the line. -/
noncomputable abbrev standardLine : Measure (realSpace .all) :=
  Normal.Polar.Standard.standardNormal.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable

theorem standardLine_isProbability : standardLine.IsProbability :=
  Measure.IsProbability.map (Normal.probability Normal.Polar.Standard.standardParameters) _ _

/-- One standard Normal, at no input. -/
noncomputable def standardLane : GradedKernel (Space.discrete Unit) (realSpace .all) .prob where
  kernel := Kernel.const _ standardLine
  sfinite := Kernel.IsSFinite.const _
    (Measure.SFinite.ofFinite standardLine_isProbability.to_finite)
  probability := fun _ _ => standardLine_isProbability

/-- `D` independent standard Normals. -/
noncomputable def standardVector (D : Nat) :
    Measure (Space.pi fun _ : Shape.Index [D] => realSpace .all) :=
  (GradedKernel.product [D] fun _ => standardLane).kernel ()

/-- The standard vector's lanes are independent standard Normals. -/
@[trust_claim] theorem standardVector_isProduct (D : Nat) :
    Pi.IsProduct (standardVector D) fun _ => standardLine :=
  Meaning.FirstOrder.MemoProduct.product_isProduct () [D] fun _ => standardLane

theorem standardVector_isProbability (D : Nat) : (standardVector D).IsProbability :=
  (standardVector_isProduct D).probability

/-- The root of a lane's variance is its scale: `√(exp (2ρ)) = exp ρ`. -/
@[trust_claim] theorem sqrt_variance (scale : selection.Carrier) :
    (Probability.Analysis.sqrt (NNReal.ofReal (variance scale))).val = exp scale := by
  have nonnegative : le zero (exp scale) := (exp_positive scale).1
  have square : variance scale = mul (exp scale) (exp scale) := by
    rw [variance, ← exp_add]
    congr 1
    real_grind
  have root := Probability.Analysis.sqrt_unique (NNReal.ofReal (variance scale))
    (NNReal.ofReal (exp scale))
    (NNReal.ext
      (by
        rw [NNReal.toReal_mul, NNReal.toReal_ofReal nonnegative, square,
          NNReal.toReal_ofReal (mul_nonnegative nonnegative nonnegative)]))
  show (Probability.Analysis.sqrt (NNReal.ofReal (variance scale))).val = exp scale
  rw [← root]
  exact NNReal.toReal_ofReal nonnegative

/-- A lane's reparameterization: `μ + exp ρ · ε`. -/
noncomputable def laneAffine (mean scale draw : selection.Carrier) : selection.Carrier :=
  add mean (mul (exp scale) draw)

theorem laneAffine_measurable (mean scale : selection.Carrier) :
    MeasurableMap borel borel (laneAffine mean scale) :=
  Real.affine_measurable mean (exp scale) (exp_positive scale).1

/-- A lane's law is the standard Normal pushed through its reparameterization. -/
@[trust_claim] theorem laneAffine_law (mean scale : selection.Carrier) :
    Normal.Polar.Standard.standardNormal.map (laneAffine mean scale) (laneAffine_measurable mean scale) =
      Probability.Analysis.Gaussian.law mean (variance scale) :=
  (Measure.map_congr_function _ _ _ (funext fun draw => by
      show add mean (mul (exp scale) draw) =
        add mean (mul ((Probability.Analysis.sqrt (NNReal.ofReal (variance scale))).val) draw)
      rw [sqrt_variance])).trans
    (Normal.Affine.affine_law ⟨(mean, variance scale), variance_positive scale⟩)

/-- A lane's reparameterization on the line. -/
noncomputable def lineAffine (mean scale : selection.Carrier) (draw : (Ty.real .all).denote base) :
    (Ty.real .all).denote base :=
  Carrier.Stock.Real.realLift (laneAffine mean scale draw.val)

theorem lineAffine_measurable (mean scale : selection.Carrier) :
    MeasurableMap (realSpace .all) (realSpace .all) (lineAffine mean scale) :=
  MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
    (MeasurableMap.comp (laneAffine_measurable mean scale) (real_inclusion_measurable .all))

/-- A lane's law on the line is the standard Normal on the line pushed through
its reparameterization. -/
@[trust_claim] theorem lineAffine_law (mean scale : selection.Carrier) :
    standardLine.map (lineAffine mean scale) (lineAffine_measurable mean scale) =
      (Probability.Analysis.Gaussian.law mean (variance scale)).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  rw [Measure.map_comp, ← laneAffine_law mean scale, Measure.map_comp]
  rfl

/-- The reparameterization: lane `d` reads `μ_d + exp ρ_d · ε_d`. -/
noncomputable def affineVector (θ : Parameter D) (noise : Draw D) : Draw D :=
  fun index => lineAffine (θ.1 index).val (θ.2 index).val (noise index)

theorem affineVector_measurable (θ : Parameter D) :
    MeasurableMap (Space.pi fun _ : Shape.Index [D] => realSpace .all)
      (Space.pi fun _ : Shape.Index [D] => realSpace .all) (affineVector θ) :=
  Space.pi_map (functions := fun index => lineAffine (θ.1 index).val (θ.2 index).val) fun index =>
    lineAffine_measurable (θ.1 index).val (θ.2 index).val

/-- The sampler's law is the standard vector pushed through the
reparameterization, at every reading and every parameter. -/
@[trust_claim] theorem diagonalNormal_affine
    (reading : FirstOrderInterpretation (Code.parameterEnvironment D) (.tensor [D] (.real .all))
      (Code.diagonalNormal (D := D)))
    (θ : Parameter D) :
    reading.kernel (θ, ()) = (standardVector D).map (affineVector θ) (affineVector_measurable θ) :=
  (diagonalNormal_isProduct reading θ).ext
    (((standardVector_isProduct D).map (fun index => lineAffine (θ.1 index).val (θ.2 index).val)
        fun index => lineAffine_measurable (θ.1 index).val (θ.2 index).val).congr_laws
      fun index => lineAffine_law (θ.1 index).val (θ.2 index).val)

/-! ### Second moments -/

/-- The sum of a draw's squares, read in the order every reduction reads the
lanes. -/
noncomputable def squareSum (point : Draw D) : selection.Carrier :=
  additiveLaws.listSum
    ((Shape.enumerate [D]).map fun index => mul (point index).val (point index).val)

/-- A real's square, read on the line. -/
theorem lineSquare_measurable :
    MeasurableMap (realSpace .all) borel fun value : (Ty.real .all).denote base =>
      mul value.val value.val :=
  Probability.Measure.Real.measurable_mul (real_inclusion_measurable .all)
    (real_inclusion_measurable .all)

/-- A law on the line has the second moment of the law it lifts. -/
theorem lineSquare_integral {law : Measure borel} {moment : selection.Carrier}
    (integral : HasRealIntegral law (fun value => mul value value) moment) :
    HasRealIntegral (law.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable)
      (fun value : (Ty.real .all).denote base => mul value.val value.val) moment :=
  Probability.Inference.Derivative.Continuous.hasRealIntegral_map law Carrier.Stock.Real.realLift
    Carrier.Stock.Real.realLift_measurable lineSquare_measurable integral

/-- Under the sampler, the sum of a draw's squares has mean
`Σ_d (exp (2ρ_d) + μ_d²)`. -/
@[trust_claim] theorem diagonalNormal_squareSum
    (reading : FirstOrderInterpretation (Code.parameterEnvironment D) (.tensor [D] (.real .all))
      (Code.diagonalNormal (D := D)))
    (θ : Parameter D) :
    HasRealIntegral (reading.kernel (θ, ())) squareSum
      (additiveLaws.listSum ((Shape.enumerate [D]).map fun index =>
        add (variance (θ.2 index).val) (mul (θ.1 index).val (θ.1 index).val))) :=
  (diagonalNormal_isProduct reading θ).hasRealIntegral_listSum (Shape.enumerate [D])
    (reading := fun _ value => mul value.val value.val) fun index =>
      lineSquare_integral (Probability.Analysis.Gaussian.second_moment_expectation (θ.1 index).val
        (variance (θ.2 index).val) (variance_positive _))

/-- Under the standard vector, the sum of a draw's squares has mean one per
lane. -/
@[trust_claim] theorem standardVector_squareSum (D : Nat) :
    HasRealIntegral (standardVector D) squareSum
      (additiveLaws.listSum ((Shape.enumerate [D]).map fun _ => one)) :=
  (standardVector_isProduct D).hasRealIntegral_listSum (Shape.enumerate [D])
    (reading := fun _ value => mul value.val value.val) fun _ => by
      have moment := Probability.Analysis.Gaussian.second_moment_expectation zero one one_positive
      rw [mul_zero, add_zero] at moment
      exact lineSquare_integral moment

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- The substitution a call `diagonalNormal argument` elaborates to. -/
abbrev callSubstitution (argument : context ⊢ ℝ^[D] × ℝ^[D]) :
    Substitution [Code.parameterType D] context :=
  (Assignment.cons argument Assignment.nil).substitution

/-- Each entry of a call's substitution is pure where the argument is. -/
theorem callSubstitution_pure {argument : context ⊢ ℝ^[D] × ℝ^[D]} (pure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [Code.parameterType D] ty),
      Pure (callSubstitution argument boundVar)
  | _, .head => pure

/-- A call's first-order kernel has independent lanes: lane `d` draws from
`N(μ_d, exp (2 ρ_d))` at the argument's value. -/
@[trust_claim] theorem diagonalNormal_call_isProduct {environment : FirstOrderContext context}
    {argument : context ⊢ ℝ^[D] × ℝ^[D]} (pure : Pure argument)
    (meaning : FirstOrderInterpretation environment (.tensor [D] (.real .all))
      ((Code.diagonalNormal (D := D)).subst (callSubstitution argument)))
    (input : Env base context) :
    Pi.IsProduct (meaning.kernel input) (laneLaw (argument.eval base pure input)) := by
  rw [FirstOrderInterpretation.kernel_subst_apply meaning (Code.diagonalNormalReading D)
      (callSubstitution_pure pure)
      (fun boundVar => Meaning.Safe.of_pure (callSubstitution_pure pure boundVar) _)]
  exact diagonalNormal_isProduct _ _

end Call

end RePPL.Distributions.DiagonalNormal.Law
