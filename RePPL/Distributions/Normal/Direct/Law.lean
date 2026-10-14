import RePPL.Distributions.Normal.Direct.Code
import RePPL.Distributions.Normal.Direct.Pair
import RePPL.Distributions.Normal.ADEV
import RePPL.Distributions.Dirichlet.Realizer
import RePPL.Ch.HigherOrder.Conservativity
import RePPL.Ch.Semantics.Build
import Trust.Claim

/-! # The law of the loop-free Gaussian sampler

Every interpretation of `gaussianDirect` draws, at a mean and a positive
variance, the Normal law there (`gaussianDirect_kernel_raw`). Its kernel at a
measurable set is an integral over the two uniform draws of the sampler's own
return value (`kernel_apply_set`), which is the Box–Muller sample of `Pair`
(`sample`). Two uniform draws are `drawLaw` (`intervals_eq_drawLaw`), and
`Pair` proves the sample's law under `drawLaw` is the Normal law
(`drawLaw_sample`).

The sampler's meaning is the law-native `value` (`gaussianDirect_law`). A call
`gaussianDirect argument` substitutes its argument (`ADEV.callSubstitution`),
and its first-order kernel is the Normal law at the argument
(`gaussianDirect_kernel`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Direct

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable FirstOrderInterpretation)
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Polar (parameterType parameterOrder)

/-! ### Two uniform draws -/

private noncomputable def intervalSigma : Measure.SigmaFinite uniform01 :=
  Measure.SigmaFinite.ofFinite uniform01_isProbability.to_finite

private theorem inclusions_measurable :
    MeasurableMap (Space.product unitBorel unitBorel) (Space.product borel borel)
      (fun draws : UnitInterval × UnitInterval => (unitInclusion draws.1, unitInclusion draws.2)) :=
  Space.pair_measurable
    (MeasurableMap.comp unitInclusion_measurable (Space.first_measurable _ _))
    (MeasurableMap.comp unitInclusion_measurable (Space.second_measurable _ _))

/-- Two uniform draws on the unit interval, read as reals, are `drawLaw`. -/
private theorem intervals_eq_drawLaw :
    (Measure.prod uniform01 uniform01 intervalSigma.toSFinite).map _ inclusions_measurable = drawLaw := by
  apply Measure.prod_unique unitSigma unitSigma
  intro left right leftMeasurable rightMeasurable
  rw [Measure.map_apply _ _ _ (Space.product_set_measurable borel borel leftMeasurable rightMeasurable)]
  change Measure.prod uniform01 uniform01 intervalSigma.toSFinite
    (Set.product (Set.preimage unitInclusion left) (Set.preimage unitInclusion right)) = _
  rw [Measure.prod_apply_product _ _ _ (unitInclusion_measurable leftMeasurable)
      (unitInclusion_measurable rightMeasurable), ← uniform01_map_unitInclusion,
    Measure.map_apply _ _ _ leftMeasurable, Measure.map_apply _ _ _ rightMeasurable]

/-- Integrating a point mass over two uniform draws is the mass of the image
law under `drawLaw`. -/
private theorem two_draws {function : Carrier × Carrier → Carrier}
    (measurable : MeasurableMap (Space.product borel borel) borel function)
    {set : Set Carrier} (setMeasurable : borel.Measurable set) :
    lintegral uniform01 (fun first => lintegral uniform01
      (fun second => Measure.dirac borel (function (first.val, second.val)) set)) =
      drawLaw.map function measurable set := by
  have pointMass := (Kernel.deterministic function measurable).measurable setMeasurable
  rw [← Measure.bind_deterministic drawLaw function measurable, Measure.bind_apply _ _ setMeasurable,
    ← intervals_eq_drawLaw, lintegral_map _ _ _ pointMass,
    lintegral_prod _ _ _ (ENNRealMeasurable.comp pointMass inclusions_measurable)]
  rfl

/-! ### The sampler's kernel -/

/-- The Box–Muller sample at the parameters: the first coordinate of the pair,
scaled and shifted. -/
noncomputable def sample (argument : Normal.Typed) (draws : Carrier × Carrier) : Carrier :=
  Polar.Family.pointMap argument (pairPoint draws)

theorem sample_measurable (argument : Normal.Typed) :
    MeasurableMap (Space.product borel borel) borel (sample argument) :=
  MeasurableMap.comp (Polar.Family.pointMap_measurable argument) pairPoint_measurable

/-- At a measurable set, the sampler's kernel integrates its own return value
over the two draws. -/
theorem kernel_apply_set (meaning : FirstOrderInterpretation parameterEnvironment .real gaussianDirect)
    (argument : Normal.Typed) {set : Set Carrier} (measurable : borel.Measurable set) :
    meaning.kernel (argument, ()) set = lintegral uniform01 (fun first => lintegral uniform01
      (fun second => Measure.dirac borel (sample argument (first.val, second.val)) set)) := by
  refine (congrArg (fun measure : Measure _ => measure set)
    (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unitInterval meaning (argument, ()))).trans ?_
  rw [FirstOrderInterpretation.kernel_uniform_apply, Measure.bind_apply _ _ measurable]
  congr 1
  funext first
  rw [Measure.Kernel.precomp_apply]
  refine (congrArg (fun measure : Measure _ => measure set)
    (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unitInterval _ _)).trans ?_
  rw [FirstOrderInterpretation.kernel_uniform_apply, Measure.bind_apply _ _ measurable]
  congr 1
  funext second
  rw [Measure.Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind_apply FirstOrder.real,
    FirstOrderInterpretation.kernel_realFn_apply _ rfl, Measure.dirac_bind, Measure.Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_bind_apply FirstOrder.real,
    FirstOrderInterpretation.kernel_realFn_apply _ rfl, Measure.dirac_bind, Measure.Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_eval rfl]
  simp only [Phrase.eval, Var.get, BinaryOp.eval, UnaryOp.eval, NullaryOp.eval]
  rw [show base.realLiteral 1 = Construction.Dedekind.one from Construction.Dedekind.ofRat_one]
  rfl

/-- Every interpretation of the sampler draws the Normal law at its
parameters. -/
@[trust_claim] theorem gaussianDirect_kernel_raw
    (meaning : FirstOrderInterpretation parameterEnvironment .real gaussianDirect)
    (argument : Normal.Typed) :
    meaning.kernel (argument, ()) = Normal.kernel (Normal.decode argument) := by
  apply Measure.ext
  intro set measurable
  rw [kernel_apply_set meaning argument measurable, two_draws (sample_measurable argument) measurable]
  exact congrArg (fun measure : Measure borel => measure set) (drawLaw_sample (Normal.decode argument))

/-! ### The law -/

/-- The sampler's interpretation, built by reflection. -/
@[trust_claim] noncomputable def gaussianDirectMeaning :
    Interpretation parameterEnvironment .real gaussianDirect :=
  Interpretation.built _ _ gaussianDirect (by repeat constructor)

/-- The sampler has a meaning: it is loop-free and never normalizes. -/
@[trust_claim] theorem gaussianDirect_interpretable : Interpretable gaussianDirect :=
  (FirstOrderInterpretation.ofInterpretation gaussianDirectMeaning).interpretable

/-- The sampler's meaning at its parameters is the Normal law there. -/
@[trust_claim] theorem gaussianDirect_law (interpretable : Interpretable gaussianDirect)
    (input : (HigherOrder.environment [parameterType]).Carrier) :
    interpret gaussianDirect interpretable input = value input := by
  apply Dirichlet.lawMeasure_injective FirstOrder.real
  let meaning : FirstOrderInterpretation parameterEnvironment .real gaussianDirect := ⟨interpretable⟩
  have read := FirstOrderInterpretation.kernel_apply meaning
    (HigherOrder.toAtomicEnvironment parameterEnvironment input)
  rw [HigherOrder.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read]
  have valueRead : HigherOrder.lawMeasure .prob FirstOrder.real (value input) =
      kernel (HigherOrder.toAtomicEnvironment parameterEnvironment input) := by
    refine Eq.trans ?_ (value_toGiry input)
    show (QuasiBorel.Probability.StandardBorel.toGiry _
      (QuasiBorel.Probability.map (HigherOrder.toAtomic FirstOrder.real) (value input))).val = _
    rw [show HigherOrder.toAtomic FirstOrder.real = QuasiBorel.Hom.identity _ from
      QuasiBorel.Hom.ext fun _ => rfl, QuasiBorel.Probability.map_id]
    rfl
  rw [valueRead]
  generalize HigherOrder.toAtomicEnvironment parameterEnvironment input = point
  obtain ⟨argument, ⟨⟩⟩ := point
  exact gaussianDirect_kernel_raw meaning argument

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- Each entry of a call's substitution is pure where the argument is. -/
theorem callSubstitution_pure {argument : context ⊢ parameterType} (pure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [parameterType] ty), Pure (ADEV.callSubstitution argument boundVar)
  | _, .head => pure

/-- A call's first-order kernel is the Normal law at the call's argument. -/
@[trust_claim] theorem gaussianDirect_kernel {environment : FirstOrderContext context}
    {argument : context ⊢ parameterType} (pure : Pure argument)
    (meaning : FirstOrderInterpretation environment .real
      (gaussianDirect.subst (ADEV.callSubstitution argument)))
    (input : Env base context) :
    meaning.kernel input = Normal.kernel (Normal.decode (argument.eval base pure input)) := by
  let source : FirstOrderInterpretation parameterEnvironment .real gaussianDirect :=
    ⟨gaussianDirect_interpretable⟩
  rw [FirstOrderInterpretation.kernel_subst_apply meaning source (callSubstitution_pure pure)]
  exact gaussianDirect_kernel_raw source _

end Call

end RePPL.Distributions.Normal.Direct
