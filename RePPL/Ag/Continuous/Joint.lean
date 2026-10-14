import RePPL.Ag.Continuous.Registry
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ch.Semantics.Renaming
import RePPL.Ch.Semantics.Conditioning
import Problib.Measure.Kernel.Product.Density
import Problib.Measure.Kernel.Density.Basic
import Problib.Measure.Real.Invariant

/-! # The density of a joint draw

`x ← p; y ← q; return (x, y)`, where `q` may read `x`, draws a pair. When `p`
has a density against one reference and `q` has one against another at every
`x`, the pair has a density against the product of the references: `q`'s
density at `(x, y)` times `p`'s at `x`.

* `jointDerivative` states it against the product of any reference for `p` and
  any s-finite reference for `q`. Its premises are the two densities, `q`'s
  requested at `jointEncode`, which puts the first draw above the parameters.
  So `derive` recurses into both.
* `jointVolumeDerivative` is the registered instance on `ℝ × ℝ`: two draws with
  densities against Lebesgue measure give the pair one against the product of
  Lebesgue measures.
* `jointRealizer` delivers the density as Church code: it runs `p`'s density
  code at the first coordinate and `q`'s at both, and multiplies.

The kernel fact is Problib's `semiproduct_withDensity_prod`: the program's law
at a parameter is the semiproduct of `p`'s law with `q`'s kernel.

The rule covers exactly this shape. A joint draw that returns anything else,
or that draws more than twice, is not a pair of these, and `derive` names its
`Code.bind` as having no rule.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Ch Ch.Semantics

section Certificate

variable {α : Type} {source : Space α} {context : Ctx} {first second : Ty}
  {environment : FirstOrderContext context}

/-- The second draw's environment: the first draw above the parameters'. -/
def jointEncode (encode : α → Env base context) :
    α × first.denote base → Env base (first :: context) :=
  fun pair => (pair.2, encode pair.1)

theorem jointEncode_measurable (firstType : FirstOrder first) {encode : α → Env base context}
    (measurable : MeasurableMap source environment.space encode) :
    MeasurableMap (Space.product source firstType.space)
      (FirstOrderContext.cons firstType environment).space (jointEncode encode) :=
  Space.pair_measurable (Space.second_measurable _ _)
    (MeasurableMap.comp measurable (Space.first_measurable _ _))

/-- The pair's density: the second draw's at the pair, times the first's at
its first coordinate. -/
noncomputable def jointDensity (firstDensity : α → first.denote base → ENNReal)
    (secondDensity : α × first.denote base → second.denote base → ENNReal) :
    α → first.denote base × second.denote base → ENNReal :=
  fun parameter pair =>
    ENNReal.mul (secondDensity (parameter, pair.1) pair.2) (firstDensity parameter pair.1)

theorem jointDensity_measurable {firstSpace : Space (first.denote base)}
    {secondSpace : Space (second.denote base)}
    {firstDensity : α → first.denote base → ENNReal}
    {secondDensity : α × first.denote base → second.denote base → ENNReal}
    (firstMeasurable : ENNRealMeasurable (Space.product source firstSpace)
      (fun pair => firstDensity pair.1 pair.2))
    (secondMeasurable : ENNRealMeasurable (Space.product (Space.product source firstSpace)
      secondSpace) (fun pair => secondDensity pair.1 pair.2)) :
    ENNRealMeasurable (Space.product source (Space.product firstSpace secondSpace))
      (fun pair => jointDensity firstDensity secondDensity pair.1 pair.2) := by
  have head : MeasurableMap (Space.product source (Space.product firstSpace secondSpace))
      (Space.product source firstSpace) (fun pair => (pair.1, pair.2.1)) :=
    Space.pair_measurable (Space.first_measurable _ _)
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
  have whole : MeasurableMap (Space.product source (Space.product firstSpace secondSpace))
      (Space.product (Space.product source firstSpace) secondSpace)
      (fun pair => ((pair.1, pair.2.1), pair.2.2)) :=
    Space.pair_measurable head
      (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))
  exact ENNRealMeasurable.mul (secondMeasurable.comp whole) (firstMeasurable.comp head)

variable {left right : Grade} {firstProgram : Code context left first}
  {secondProgram : Code (first :: context) right second}

/-- The law of `x ← p; y ← q; return (x, y)` at an environment is the
semiproduct of `p`'s law with `q`'s kernel there. -/
theorem joint_kernel {result : FirstOrder (.product first second)}
    (interpretation : Interpretation environment result
      (.bind firstProgram (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))))
    (firstInterpretation : Interpretation environment result.product_left firstProgram)
    (secondInterpretation : Interpretation (FirstOrderContext.cons result.product_left environment)
      result.product_right secondProgram)
    (input : Env base context) :
    ⟦interpretation⟧ input =
      Measure.semiproduct (⟦firstInterpretation⟧ input)
        (⟦secondInterpretation⟧.precomp (fun value => (value, input))
          (Space.pair_measurable (MeasurableMap.identity _)
            (MeasurableMap.constant _ environment.space input)))
        (secondInterpretation.meaning.sfinite.precomp _ _) := by
  let pairMeasurable : ValueMeasurable
      (FirstOrderContext.cons result.product_right
        (FirstOrderContext.cons result.product_left environment))
      (.product result.product_left result.product_right)
      (.pair (.var (.tail .head)) (.var .head)) _ :=
    ValueMeasurable.pair (ValueMeasurable.var _ _) (ValueMeasurable.var _ _)
  refine (congrArg (fun kernel => Kernel.toFun kernel input) (Interpretation.unique interpretation
    (firstInterpretation.bind (secondInterpretation.bind
      (Interpretation.ret _ pairMeasurable))))).trans ?_
  refine (Meaning.bind_apply _ _ input).trans ?_
  unfold Measure.semiproduct
  congr 1
  apply Kernel.ext
  intro value
  rw [Kernel.attach_apply, Kernel.precomp_apply]
  exact Interpretation.bind_ret_apply secondInterpretation _ pairMeasurable (value, input)

/-- A pair drawn one coordinate after the other, each with a density, has
their product density against the product of the references. -/
noncomputable def jointDerivative {result : FirstOrder (.product first second)}
    (interpretation : Interpretation environment result
      (.bind firstProgram (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))))
    (firstInterpretation : Interpretation environment result.product_left firstProgram)
    (secondInterpretation : Interpretation (FirstOrderContext.cons result.product_left environment)
      result.product_right secondProgram)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {firstReference : Measure result.product_left.space}
    {secondReference : Measure result.product_right.space}
    (secondFinite : Measure.SFinite secondReference)
    (firstDerivative : Kernel.RadonNikodymDerivative
      (⟦chosen ⟨firstInterpretation⟩⟧.precomp encode measurable)
      (Kernel.const source firstReference))
    (secondDerivative : Kernel.RadonNikodymDerivative
      (⟦chosen ⟨secondInterpretation⟩⟧.precomp (jointEncode encode)
        (jointEncode_measurable result.product_left measurable))
      (Kernel.const _ secondReference)) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source (Measure.prod firstReference secondReference secondFinite)) where
  density := jointDensity firstDerivative.density secondDerivative.density
  density_measurable := jointDensity_measurable firstDerivative.density_measurable
    secondDerivative.density_measurable
  reconstruct parameter := by
    change ⟦interpretation⟧ (encode parameter) =
      (Measure.prod firstReference secondReference secondFinite).withDensity _
    have firstLaw : ⟦firstInterpretation⟧ (encode parameter) =
        firstReference.withDensity (firstDerivative.density parameter) :=
      (congrArg (fun kernel => Kernel.toFun kernel (encode parameter))
        (chosen_kernel ⟨firstInterpretation⟩ firstInterpretation)).symm.trans
        (firstDerivative.reconstruct parameter)
    have secondLaw : ∀ value, ⟦secondInterpretation⟧ (value, encode parameter) =
        secondReference.withDensity
          (fun point => secondDerivative.density (parameter, value) point) := fun value =>
      (congrArg (fun kernel => Kernel.toFun kernel (value, encode parameter))
        (chosen_kernel ⟨secondInterpretation⟩ secondInterpretation)).symm.trans
        (secondDerivative.reconstruct (parameter, value))
    rw [joint_kernel interpretation firstInterpretation secondInterpretation, firstLaw]
    exact Measure.semiproduct_withDensity_prod firstReference
      (Kernel.jointly_measurable_slice firstDerivative.density_measurable parameter)
      secondReference secondFinite _ _
      (kernelDensity := fun pair => secondDerivative.density (parameter, pair.1) pair.2)
      (secondDerivative.density_measurable.comp
        (Space.pair_measurable
          (Space.pair_measurable (MeasurableMap.constant _ _ parameter)
            (Space.first_measurable _ _))
          (Space.second_measurable _ _)))
      secondLaw

/-- Two draws with densities against Lebesgue measure, the second possibly
reading the first, have the product density against the product of Lebesgue
measures. -/
@[church]
noncomputable def jointVolumeDerivative
    {firstProgram : Code context left .real} {secondProgram : Code (.real :: context) right .real}
    {result : FirstOrder (.product .real .real)}
    (interpretation : Interpretation environment result
      (.bind firstProgram (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))))
    (firstInterpretation : Interpretation environment result.product_left firstProgram)
    (secondInterpretation : Interpretation (FirstOrderContext.cons result.product_left environment)
      result.product_right secondProgram)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (firstDerivative : Kernel.RadonNikodymDerivative
      (⟦chosen ⟨firstInterpretation⟩⟧.precomp encode measurable)
      (Kernel.const source volume))
    (secondDerivative : Kernel.RadonNikodymDerivative
      (⟦chosen ⟨secondInterpretation⟩⟧.precomp (jointEncode encode)
        (jointEncode_measurable result.product_left measurable))
      (Kernel.const _ volume)) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source (Measure.prod volume volume volumeSFinite)) where
  density := jointDensity firstDerivative.density secondDerivative.density
  density_measurable := (jointDerivative interpretation firstInterpretation secondInterpretation
    encode measurable volumeSFinite firstDerivative secondDerivative).density_measurable
  reconstruct := (jointDerivative interpretation firstInterpretation secondInterpretation
    encode measurable volumeSFinite firstDerivative secondDerivative).reconstruct

end Certificate

/-! ### The density as Church code -/

section Realizer

variable {α : Type} {context : Ctx} {first second : Ty} {environment : FirstOrderContext context}

/-- Variables three binders down. -/
def beneathThree {top middle bottom : Ty} : Renaming context (top :: middle :: bottom :: context) :=
  fun boundVar => .tail (.tail (.tail boundVar))

@[simp] theorem beneathThree_eval {top middle bottom : Ty} (a : top.denote base)
    (b : middle.denote base) (c : bottom.denote base) (input : Env base context) :
    Renaming.eval base (beneathThree (context := context) (top := top) (middle := middle)
      (bottom := bottom)) ((a, (b, (c, input))) : Env base (top :: middle :: bottom :: context)) =
      input := by
  apply Env.ext
  intro selected boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  simp [beneathThree, Var.get]

/-- The pair's density code from its coordinates': run the first draw's code at
the first coordinate, the second's at both, and multiply. -/
def jointDensityCode (firstCode : Code (first :: context) .prob .nnreal)
    (secondCode : Code (second :: first :: context) .prob .nnreal) :
    Code (.product first second :: context) .prob .nnreal :=
  .bind (.ret (.fst (.var .head)))
    (.bind (firstCode.rename (Renaming.lift (Renaming.weaken _)))
      (.bind (.ret (.var (.tail .head)))
        (.bind (.ret (.snd (.var (.tail (.tail (.tail .head))))))
          (.bind (secondCode.rename (Renaming.lift (Renaming.lift beneathThree)))
            (.ret (.nnrealMul (.var .head) (.var (.tail (.tail (.tail .head))))))))))

section Interpretation

variable {firstType : FirstOrder first} {secondType : FirstOrder second}
  {firstCode : Code (first :: context) .prob .nnreal}
  {secondCode : Code (second :: first :: context) .prob .nnreal}
  (firstInner : Interpretation (FirstOrderContext.cons firstType environment) .nnreal firstCode)
  (secondInner : Interpretation
    (FirstOrderContext.cons secondType (FirstOrderContext.cons firstType environment))
    .nnreal secondCode)

/-- The interpretation of the pair's density code. -/
noncomputable def jointDensityInterpretation :
    Interpretation (FirstOrderContext.cons (.product firstType secondType) environment) .nnreal
      (jointDensityCode firstCode secondCode) :=
  (Interpretation.ret (result := firstType) _
      (ValueMeasurable.fst (leftType := firstType) (rightType := secondType)
        (ValueMeasurable.var _ .head))).bind
    ((firstInner.rename _ (Renaming.lift (Renaming.weaken _))).bind
      ((Interpretation.ret (result := firstType) _ (ValueMeasurable.var _ (.tail .head))).bind
        ((Interpretation.ret (result := secondType) _
            (ValueMeasurable.snd (leftType := firstType) (rightType := secondType)
              (ValueMeasurable.var _ (.tail (.tail (.tail .head)))))).bind
          ((secondInner.rename _ (Renaming.lift (Renaming.lift beneathThree))).bind
            (Interpretation.ret _ (ValueMeasurable.nnrealMul (ValueMeasurable.var _ .head)
              (ValueMeasurable.var _ (.tail (.tail (.tail .head))))))))))

/-- When both coordinates' codes return weights, the pair's code returns the
second's times the first's. -/
theorem jointDensityInterpretation_apply {firstWeight secondWeight : NNReal}
    (point : first.denote base × second.denote base) (input : Env base context)
    (firstLaw : ⟦firstInner⟧ (point.1, input) = Measure.dirac FirstOrder.nnreal.space firstWeight)
    (secondLaw : ⟦secondInner⟧ (point.2, (point.1, input)) =
      Measure.dirac FirstOrder.nnreal.space secondWeight) :
    ⟦jointDensityInterpretation (environment := environment) (firstType := firstType)
        (secondType := secondType) firstInner secondInner⟧ (point, input) =
      Measure.dirac FirstOrder.nnreal.space (base.nnrealMul secondWeight firstWeight) := by
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (dirac_bind_apply (first := .nnreal) _ _ (value := firstWeight) ?_).trans ?_
  · refine (Interpretation.rename_apply _ _ _ _).trans ?_
    rw [Renaming.eval_lift, Renaming.eval_weaken]
    exact firstLaw
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (dirac_bind_apply _ _ rfl).trans ?_
  refine (dirac_bind_apply (first := .nnreal) _ _ (value := secondWeight) ?_).trans ?_
  · refine (Interpretation.rename_apply _ _ _ _).trans ?_
    rw [Renaming.eval_lift, Renaming.eval_lift, beneathThree_eval]
    exact secondLaw
  rfl

end Interpretation

/-- The two coordinates' density codes, run and multiplied, deliver the pair's
density. -/
@[church, macro_inline]
def jointRealizer {result : FirstOrder (.product first second)}
    {encode : α → Env base context} {firstDensity : α → first.denote base → ENNReal}
    {secondDensity : α × first.denote base → second.denote base → ENNReal}
    (firstRealizer : Realizer (churchDensityCode environment result.product_left encode)
      firstDensity)
    (secondRealizer : Realizer (churchDensityCode
      (FirstOrderContext.cons result.product_left environment) result.product_right
      (jointEncode encode)) secondDensity) :
    Realizer (churchDensityCode environment result encode)
      (jointDensity firstDensity secondDensity) where
  exhibit := jointDensityCode firstRealizer.exhibit secondRealizer.exhibit
  realization := by
    obtain ⟨firstWeight, ⟨firstInner, firstLaw⟩, firstAgreement⟩ := firstRealizer.realization
    obtain ⟨secondWeight, ⟨secondInner, secondLaw⟩, secondAgreement⟩ :=
      secondRealizer.realization
    refine ⟨fun pair => base.nnrealMul (secondWeight ((pair.1, pair.2.1), pair.2.2))
        (firstWeight (pair.1, pair.2.1)),
      ⟨jointDensityInterpretation (environment := environment)
        (firstType := result.product_left) (secondType := result.product_right) firstInner
        secondInner, fun pair => ?_⟩, ?_⟩
    · exact jointDensityInterpretation_apply (environment := environment)
        (firstType := result.product_left) (secondType := result.product_right) firstInner
        secondInner
        pair.2 (encode pair.1) (firstLaw (pair.1, pair.2.1))
        (secondLaw ((pair.1, pair.2.1), pair.2.2))
    · intro parameter point
      refine (ENNReal.finite_mul_finite _ _).symm.trans ?_
      rw [firstAgreement, secondAgreement]
      rfl

end Realizer

end RePPL.Ag.Continuous
