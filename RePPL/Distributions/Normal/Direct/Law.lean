module
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Distributions.Normal.Direct.Code
public import RePPL.Distributions.Normal.Direct.Pair
public import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public import RePPL.Ch.Meaning.Safe.Cast
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Safe.FirstOrder
meta import Trust.Claim
meta import RePPL.Ch.Surface

@[expose] public section

/-! # The law of the loop-free Gaussian sampler

Every interpretation of `gaussianDirect` draws, at a mean and a positive
variance, the Normal law there (`gaussianDirect_kernel_raw`). Its kernel at a
measurable set is an integral over the two uniform draws of the sampler's own
return value (`kernel_apply_set`), which is the Box–Muller sample of `Pair`
(`sample`). Two uniform draws are `drawLaw` (`intervals_eq_drawLaw`), and
`Pair` proves the sample's law under `drawLaw` is the Normal law
(`drawLaw_sample`).

The sampler's meaning is the law-native `value` (`gaussianDirect_law`). A call
`gaussianDirect argument` substitutes its argument through the surface call,
and its first-order kernel is the Normal law at the argument
(`gaussianDirect_kernel`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Direct.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Polar.Proposal (parameterType parameterOrder)

/-! ### Two uniform draws -/

private noncomputable def intervalSigma : Measure.SigmaFinite uniform01 :=
  Measure.SigmaFinite.ofFinite uniform01_isProbability.to_finite

private theorem inclusions_measurable :
    MeasurableMap (Space.product unitBorel unitBorel) (Space.product borel borel)
      (fun draws : UnitInterval × UnitInterval => (unitInclusion draws.1, unitInclusion draws.2)) :=
  Space.pair_measurable (MeasurableMap.comp unitInclusion_measurable (Space.first_measurable _ _))
    (MeasurableMap.comp unitInclusion_measurable (Space.second_measurable _ _))

/-- Two uniform draws on the unit interval, read as reals, are `drawLaw`. -/
private theorem intervals_eq_drawLaw :
    (Measure.prod uniform01 uniform01 intervalSigma.toSFinite).map _ inclusions_measurable =
      Pair.drawLaw := by
  apply Measure.prod_unique Pair.unitSigma Pair.unitSigma
  intro left right leftMeasurable rightMeasurable
  rw [Measure.map_apply _ _ _
      (Space.product_set_measurable borel borel leftMeasurable rightMeasurable)]
  change Measure.prod uniform01 uniform01 intervalSigma.toSFinite
    (Set.product (Set.preimage unitInclusion left) (Set.preimage unitInclusion right)) = _
  rw [Measure.prod_apply_product _ _ _ (unitInclusion_measurable leftMeasurable)
      (unitInclusion_measurable rightMeasurable),
    ← uniform01_map_unitInclusion, Measure.map_apply _ _ _ leftMeasurable,
    Measure.map_apply _ _ _ rightMeasurable]

/-- Integrating a point mass over two uniform draws is the mass of the image
law under `drawLaw`. -/
private theorem two_draws {function : Carrier × Carrier → Carrier}
    (measurable : MeasurableMap (Space.product borel borel) borel function) {set : Set Carrier}
    (setMeasurable : borel.Measurable set) :
    lintegral uniform01 (fun first =>
        lintegral uniform01
          (fun second => Measure.dirac borel (function (first.val, second.val)) set)) =
      Pair.drawLaw.map function measurable set := by
  have pointMass := (Kernel.deterministic function measurable).measurable setMeasurable
  rw [← Measure.bind_deterministic Pair.drawLaw function measurable,
    Measure.bind_apply _ _ setMeasurable, ← intervals_eq_drawLaw, lintegral_map _ _ _ pointMass,
    lintegral_prod _ _ _ (ENNRealMeasurable.comp pointMass inclusions_measurable)]
  rfl

/-! ### The sampler's kernel -/

/-- The Box–Muller sample at the parameters: the first coordinate of the pair,
scaled and shifted. -/
noncomputable def sample (argument : Normal.Typed) (draws : Carrier × Carrier) : Carrier :=
  Polar.Family.Kernel.pointMap argument (Pair.pairPoint draws)

theorem sample_measurable (argument : Normal.Typed) :
    MeasurableMap (Space.product borel borel) borel (sample argument) :=
  MeasurableMap.comp (Polar.Family.Kernel.pointMap_measurable argument) Pair.pairPoint_measurable

/-- The Normal law at the parameters, read on the real carrier, is the Normal
kernel there. -/
theorem lawMeasure_value (input : (Meaning.Space.Types.environment [parameterType]).Carrier) :
    Meaning.FirstOrder.Values.lawMeasure .prob (FirstOrder.real .all) (Code.value input) =
      Code.kernel
        (Meaning.FirstOrder.Values.toAtomicEnvironment Code.parameterEnvironment input) := by
  refine Eq.trans ?_ (Code.value_toGiry input)
  show (QuasiBorel.Probability.StandardBorel.toGiry _
      (QuasiBorel.Probability.map (Meaning.Space.Comparison.toAtomic (FirstOrder.real .all))
        (Code.value input))).val = _
  rw [show Meaning.Space.Comparison.toAtomic (FirstOrder.real .all) = QuasiBorel.Hom.identity _
      from QuasiBorel.Hom.ext fun _ => rfl,
    QuasiBorel.Probability.map_id]
  rfl

/-! ### The sampler on the new core -/

open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe (Region denoteOn)
open Probability.Real.Construction.Dedekind

/-- The real the first cast reads after both draws: `1 − u`. -/
@[reducible] ch def remainder (parameters : ℝ × ℝ>0) (u : 𝕀) (w : 𝕀) ⊢ ℝ := 1 - toReal u

/-- The real the second cast reads: `-2 log r`. -/
@[reducible] ch def scaled (parameters : ℝ × ℝ>0) (u : 𝕀) (w : 𝕀) (r : ℝ>0) ⊢ ℝ :=
  -2 * log r

/-- The return beneath the two casts. -/
@[reducible] ch def sampleValue (parameters : ℝ × ℝ>0) (u : 𝕀) (w : 𝕀)
    (remainder : ℝ>0) (radius : ℝ≥0) ⊢ ℝ :=
  parameters.1 + toReal (sqrt parameters.2) *
    (toReal (sqrt radius) * cos (2 * toReal (π : ℝ>0) * toReal w))

/-- After the cast of `1 − u`: the cast of `-2 log r`, then the return. -/
@[reducible] ch def root (parameters : ℝ × ℝ>0) (u : 𝕀) (w : 𝕀)
    (remainder : ℝ>0) ⊢ Measure ℝ := do
  let radius ← (match toNNReal? (-2 * log remainder) with
    | inl rejected => fail
    | inr nonnegative => lift (pure nonnegative))
  lift (pure (parameters.1 + toReal (sqrt parameters.2) *
    (toReal (sqrt radius) * cos (2 * toReal (π : ℝ>0) * toReal w))))

/-- The sampler after both draws: the two casts and the return. -/
@[reducible] ch def finish (parameters : ℝ × ℝ>0) (u : 𝕀) (w : 𝕀) ⊢ Measure ℝ := do
  let remainder ← (match toPositive? (1 - toReal u) with
    | inl rejected => fail
    | inr positive => lift (pure positive))
  let radius ← (match toNNReal? (-2 * log remainder) with
    | inl rejected => fail
    | inr nonnegative => lift (pure nonnegative))
  lift (pure (parameters.1 + toReal (sqrt parameters.2) *
    (toReal (sqrt radius) * cos (2 * toReal (π : ℝ>0) * toReal w))))

/-- The sampler after its first draw. -/
@[reducible] ch def drawn (parameters : ℝ × ℝ>0) (u : 𝕀) ⊢ Measure ℝ := do
  let w ← uniform
  let remainder ← (match toPositive? (1 - toReal u) with
    | inl rejected => fail
    | inr positive => lift (pure positive))
  let radius ← (match toNNReal? (-2 * log remainder) with
    | inl rejected => fail
    | inr nonnegative => lift (pure nonnegative))
  lift (pure (parameters.1 + toReal (sqrt parameters.2) *
    (toReal (sqrt radius) * cos (2 * toReal (π : ℝ>0) * toReal w))))

theorem remainder_safe : Safe (Val.classify .positive remainder) Measure.Set.univ :=
  Safe.of_pure rfl _

theorem scaled_safe
    (region : Region [.real .positive, .real .unitInterval, .real .unitInterval, parameterType]) :
    Safe (Val.classify .nonneg scaled) region :=
  Safe.of_pure rfl _

theorem sampleValue_safe
    (region : Region
      [.real .nonneg, .real .positive, .real .unitInterval, .real .unitInterval, parameterType]) :
    Safe (Phrase.lift (Phrase.ret sampleValue)) region :=
  Safe.lift (Safe.ret (Safe.of_pure rfl _))

theorem root_safe
    (region : Region [.real .positive, .real .unitInterval, .real .unitInterval, parameterType]) :
    Safe root region :=
  Safe.Cast.bind_cast_safe (Val.classify .nonneg scaled) (.lift (.ret sampleValue))
    (scaled_safe region) (sampleValue_safe _)

/-- The finish is safe everywhere: both casts' operands and the return are
pure. -/
theorem finish_safe : Safe finish Measure.Set.univ :=
  Safe.Cast.bind_cast_safe (Val.classify .positive remainder) root remainder_safe (root_safe _)

theorem drawn_safe : Safe drawn Measure.Set.univ :=
  Safe.Meaning.bind_safe Uniform finish (Safe.prim _ Safe.argsNil)
    (Safe.safe_restrict finish (fun _ _ => trivial) finish_safe)

theorem outer_safe : Safe (Phrase.bind Uniform drawn) Measure.Set.univ :=
  Safe.Meaning.bind_safe Uniform drawn (Safe.prim _ Safe.argsNil)
    (Safe.safe_restrict drawn (fun _ _ => trivial) drawn_safe)

/-- Every draw but `u = 1` leaves `1 − u` positive. -/
theorem remainder_positive (draw : UnitInterval) (away : draw ≠ unitOne) :
    lt zero (sub one draw.val) :=
  sub_positive_iff.mpr (Classical.byContradiction fun above =>
    away (Subtype.ext (le_antisymm draw.property.2 (not_lt_iff_le.mp above))))

/-- Every draw leaves `1 − u` at most one. -/
theorem remainder_atMost (draw : UnitInterval) : le (sub one draw.val) one := by
  have negated : le (neg draw.val) zero := by
    rw [← neg_zero]
    exact neg_le_neg_iff.mpr draw.property.1
  have shifted := (add_le_add_left_iff (shift := one)).mpr negated
  rwa [add_zero, ← sub_eq_add_neg] at shifted

/-- On `(0, 1]` the logarithm is at most zero, so `-2 log r` is nonnegative. -/
theorem scaled_nonnegative {value : selection.Carrier} (positive : lt zero value)
    (atMost : le value one) :
    le zero (mul (selection.ofRat (-2)) (Analysis.Logarithm.logIntegral value)) := by
  have below := Analysis.Logarithm.log_monotone value one positive atMost
  rw [Analysis.Logarithm.log_one] at below
  rw [ofRat_neg, neg_mul, ← mul_neg]
  exact mul_nonnegative (le_of_lt ofRat_two_positive) (neg_nonnegative_iff.mpr below)

/-- Off `u = 1`, the finish means the Dirac law at the Box–Muller sample: both
casts succeed. -/
theorem finish_apply
    (point : (Meaning.Space.Types.environment
      [.real .unitInterval, .real .unitInterval, parameterType]).Carrier)
    (away : point.2.1 ≠ unitOne) :
    Safe.Meaning.meaning finish finish_safe point =
      QuasiBorel.SFinite.pure _
        (Carrier.Stock.Real.realLift (sample point.2.2.1 (point.2.1.val, point.1.val))) := by
  have positive := remainder_positive point.2.1 away
  have nonnegative := scaled_nonnegative positive (remainder_atMost point.2.1)
  rw [Safe.Meaning.meaning_apply, Safe.meaningOn_eq_get]
  refine (Safe.Cast.bind_cast_get (Val.classify .positive remainder) root remainder_safe
      (root_safe _) ⟨point, trivial⟩).trans
    ?_
  have remainderRead : (denoteOn (Val.classify .positive remainder) Measure.Set.univ).get
        remainder_safe ⟨point, trivial⟩ = .inr ⟨sub one point.2.1.val, positive⟩ := by
    have shifted : lt zero (sub (selection.ofRat 1) point.2.1.val) := by
      rw [ofRat_one]
      exact positive
    rw [← Safe.meaningOn_eq_get]
    refine (Safe.Meaning.meaningOn_eq_meaning _ remainder_safe _ _).trans ?_
    simp (disch := safe) only [meaning_simps]
    exact (toPositive_of_positive shifted).trans
      (congrArg Sum.inr (Subtype.ext (congrArg (fun first => sub first point.2.1.val) ofRat_one)))
  rw [remainderRead]
  refine (Safe.Cast.bind_cast_get (Val.classify .nonneg scaled) (.lift (.ret sampleValue))
      (scaled_safe _) (sampleValue_safe _) _).trans
    ?_
  have scaledRead :
      (denoteOn (Val.classify .nonneg scaled)
              (Region.extend
                (Measure.Set.univ : Region
                  [.real .unitInterval, .real .unitInterval, parameterType])
                (.real .positive))).get
            (scaled_safe _) ⟨(⟨_, positive⟩, point), trivial⟩ =
          .inr ⟨mul (selection.ofRat (-2)) (Analysis.Logarithm.logIntegral (sub one point.2.1.val)),
            nonnegative⟩ := by
    rw [← Safe.meaningOn_eq_get]
    refine (Safe.Meaning.meaningOn_eq_meaning _ (scaled_safe Measure.Set.univ) _ _).trans ?_
    simp (disch := safe) only [meaning_simps]
    show base.classify .nonneg
        (mul (selection.ofRat (-2)) (Analysis.Logarithm.logIntegral (sub one point.2.1.val))) = _
    exact classify_of_holds nonnegative
  rw [scaledRead]
  dsimp only
  rw [← Safe.meaningOn_eq_get]
  refine (congrArg (Meaning.Space.Monad.Laws.embed .sfin _).toFun
      (Safe.Meaning.meaningOn_eq_meaning _ (sampleValue_safe Measure.Set.univ) _ _)).trans
    ?_
  simp (disch := safe) only [meaning_simps]
  refine (QuasiBorel.SFinite.ofProbability_pure _).trans ?_
  rfl

/-- After the first draw `u ≠ 1`, the rest has mass one: the second draw is a
probability and the finish has mass one at every value of it. -/
theorem drawn_mass (input : (Meaning.Space.Types.environment [parameterType]).Carrier)
    (draw : UnitInterval) (away : draw ≠ unitOne) :
    QuasiBorel.SFinite.mass (Meaning.Space.Types.space (.real .all))
        (Safe.Meaning.meaning drawn drawn_safe (draw, input)) = Real.ENNReal.one := by
  have constant : (fun value =>
        QuasiBorel.SFinite.mass (Meaning.Space.Types.space (.real .all))
          (Meaning.Space.Monad.Laws.embed .sfin (Meaning.Space.Types.space (.real .all))
            (Safe.Meaning.meaning finish finish_safe (value, (draw, input))))) =
      fun _ => Real.ENNReal.one := funext fun value => by
    rw [finish_apply (value, (draw, input)) away]
    exact QuasiBorel.SFinite.mass_pure _
  refine (Safe.Promote.bind_mass (Uniform (context := [.real .unitInterval, parameterType])) finish
      drawn_safe (Safe.prim _ Safe.argsNil) finish_safe (draw, input)).trans
    ?_
  show Measure.lintegral
      (QuasiBorel.SFinite.ofProbability (Safe.Meaning.meaning
        (Uniform (context := [.real .unitInterval, parameterType])) (Safe.prim _ Safe.argsNil)
        (draw, input))).val
      _ = _
  rw [constant, Measure.lintegral_const,
    (QuasiBorel.SFinite.ofProbability_probability _).univ_eq_one, Real.ENNReal.one_mul]

/-- The sampler is safe everywhere: after a first draw other than `u = 1`,
which the uniform law does not charge, the rest has mass one. -/
@[trust_claim] theorem gaussianDirect_safe : Safe Code.gaussianDirect Measure.Set.univ :=
  Safe.promote_bind_ae Uniform drawn (Safe.prim _ Safe.argsNil) drawn_safe fun input =>
    (Safe.Promote.uniform_ae_ne input unitOne).mono fun draw away => drawn_mass input draw away

/-- The environment after both draws. -/
theorem finishEnvironment :
    FirstOrderContext [.real .unitInterval, .real .unitInterval, parameterType] :=
  FirstOrderContext.cons (FirstOrder.real .unitInterval)
    (FirstOrderContext.cons (FirstOrder.real .unitInterval) Code.parameterEnvironment)

/-- Off `u = 1`, the finish's kernel is the point mass at the Box–Muller
sample. -/
theorem finish_kernel (argument : Normal.Typed) (first second : UnitInterval)
    (away : first ≠ unitOne) :
    (⟨finish_safe⟩ : Safe.FirstOrder.FirstOrderInterpretation finishEnvironment
          (FirstOrder.real .all) finish).kernel
        (second, (first, (argument, ()))) =
      Measure.dirac (FirstOrder.real .all).space
        (Carrier.Stock.Real.realLift (sample argument (first.val, second.val))) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq, finish_apply _ away]
  show (QuasiBorel.SFinite.pure _ _).val.map _ _ = _
  rw [QuasiBorel.SFinite.pure_val, Measure.map_dirac]
  rfl

/-- At a measurable set, the sampler's kernel integrates the point mass at the
Box–Muller sample over the two draws: the finish misses it only at `u = 1`. -/
theorem kernel_apply_set
    (meaning : Safe.FirstOrder.FirstOrderInterpretation Code.parameterEnvironment
      (FirstOrder.real .all) Code.gaussianDirect)
    (argument : Normal.Typed) {set : Set ((Ty.real .all).denote base)}
    (measurable : (FirstOrder.real .all).space.Measurable set) :
    meaning.kernel (argument, ()) set =
      lintegral uniform01 (fun first =>
        lintegral uniform01 (fun second =>
          Measure.dirac borel (sample argument (first.val, second.val))
            (Set.preimage Carrier.Stock.Real.realLift set))) := by
  let outer : Safe.FirstOrder.FirstOrderInterpretation Code.parameterEnvironment
      (FirstOrder.real .all) (Phrase.bind Uniform drawn) := ⟨outer_safe⟩
  let rest : Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.real .unitInterval) Code.parameterEnvironment)
      (FirstOrder.real .all) drawn := ⟨drawn_safe⟩
  let last : Safe.FirstOrder.FirstOrderInterpretation finishEnvironment (FirstOrder.real .all)
      finish := ⟨finish_safe⟩
  refine (congrArg (fun measure : Measure _ => measure set)
      (Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_apply meaning outer
        (argument, ()))).trans
    ?_
  refine (congrArg (fun measure : Measure _ => measure set)
      (Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (FirstOrder.real .unitInterval)
        outer rest (argument, ()))).trans
    ?_
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply]
  refine (Measure.bind_apply _ _ measurable).trans ?_
  have missed : uniform01.AE fun first => first ≠ unitOne :=
    (show uniform01.NullSet (Set.singleton unitOne) from uniform01_singleton unitOne).mono
      fun {_} member => Classical.byContradiction member
  refine Measure.lintegral_congr_ae (missed.mono fun first away => ?_)
  dsimp only
  erw [Measure.Kernel.precomp_apply]
  refine (congrArg (fun measure : Measure _ => measure set)
      (Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (FirstOrder.real .unitInterval)
        rest last (first, (argument, ())))).trans
    ?_
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply]
  refine (Measure.bind_apply _ _ measurable).trans ?_
  congr 1
  funext second
  rw [Measure.Kernel.precomp_apply]
  refine (congrArg (fun measure : Measure _ => measure set)
      (finish_kernel argument first second away)).trans
    ?_
  rw [← Measure.map_dirac Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable,
    Measure.map_apply _ _ _ measurable]

/-- Every safe reading of the sampler draws the Normal law at its
parameters. -/
@[trust_claim] theorem gaussianDirect_kernel_raw
    (meaning : Safe.FirstOrder.FirstOrderInterpretation Code.parameterEnvironment
      (FirstOrder.real .all) Code.gaussianDirect)
    (argument : Normal.Typed) :
    meaning.kernel (argument, ()) =
      (Normal.kernel (Normal.decode argument)).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  apply Measure.ext
  intro set measurable
  rw [kernel_apply_set meaning argument measurable,
    two_draws (sample_measurable argument) (Carrier.Stock.Real.realLift_measurable measurable),
    Measure.map_apply _ _ _ measurable]
  exact congrArg
    (fun measure : Measure borel => measure (Set.preimage Carrier.Stock.Real.realLift set))
    (Pair.drawLaw_sample (Normal.decode argument))

/-- The sampler's meaning at its parameters is the Normal law there. -/
@[trust_claim] theorem gaussianDirect_law (safe : Safe Code.gaussianDirect Measure.Set.univ)
    (input : (Meaning.Space.Types.environment [parameterType]).Carrier) :
    Safe.Meaning.meaning Code.gaussianDirect safe input = Code.value input := by
  apply Meaning.FirstOrder.Values.lawMeasure_injective .prob (FirstOrder.real .all)
  let meaning : Safe.FirstOrder.FirstOrderInterpretation Code.parameterEnvironment
      (FirstOrder.real .all) Code.gaussianDirect := ⟨safe⟩
  have read := Safe.FirstOrder.FirstOrderInterpretation.kernel_apply meaning
    (Meaning.FirstOrder.Values.toAtomicEnvironment Code.parameterEnvironment input)
  rw [Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read, lawMeasure_value]
  generalize Meaning.FirstOrder.Values.toAtomicEnvironment Code.parameterEnvironment input = point
  obtain ⟨argument, ⟨⟩⟩ := point
  exact gaussianDirect_kernel_raw meaning argument

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- Each entry of a call's substitution is pure where the argument is. -/
theorem callSubstitution_pure {argument : context ⊢ parameterType} (pure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [parameterType] ty),
      Pure
        ((RePPL.Ch.Syntax.Binding.Assignment.cons argument
            RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
          boundVar)
  | _, .head => pure

/-- Each entry of a call's substitution is safe everywhere where the argument
is. -/
theorem callSubstitution_safe {argument : context ⊢ parameterType}
    (argumentSafe : Safe argument Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [parameterType] ty),
      Safe
        ((RePPL.Ch.Syntax.Binding.Assignment.cons argument
            RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
          boundVar)
        Measure.Set.univ
  | _, .head => argumentSafe

/-- A new-core call's first-order kernel is the Normal law at the call's
argument. -/
@[trust_claim] theorem gaussianDirect_kernel {environment : FirstOrderContext context}
    {argument : context ⊢ parameterType} (pure : Pure argument)
    (argumentSafe : Safe argument Measure.Set.univ)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (ch% Code.gaussianDirect argument : Code context .prob (.real .all)))
    (input : Env base context) :
    meaning.kernel input =
      (Normal.kernel (Normal.decode (argument.eval base pure input))).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  let source : Safe.FirstOrder.FirstOrderInterpretation Code.parameterEnvironment (.real .all)
      Code.gaussianDirect := ⟨gaussianDirect_safe⟩
  let called : Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (Code.gaussianDirect.subst (RePPL.Ch.Syntax.Binding.Assignment.cons argument
        RePPL.Ch.Syntax.Binding.Assignment.nil).substitution) := ⟨meaning.safe⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_congr meaning called rfl,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply called source
      (callSubstitution_pure pure) (callSubstitution_safe argumentSafe)]
  exact gaussianDirect_kernel_raw source _

end Call

end RePPL.Distributions.Normal.Direct.Law
