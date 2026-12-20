module
public import RePPL.Ch.Carrier.Stock.Real
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Inference.Density.Registry
public import RePPL.Inference.Exact.Deterministic
public import Probability.Measure.Kernel.Product.Density
public import Probability.Measure.Kernel.Density.Basic
public import Probability.Measure.Real.Invariant
meta import RePPL.Inference.Density.Registry

@[expose] public section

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

The kernel fact is Probability's `semiproduct_withDensity_prod`: the program's law
at a parameter is the semiproduct of `p`'s law with `q`'s kernel.

The rule covers exactly this shape. A joint draw that returns anything else,
or that draws more than twice, is not a pair of these, and `derive` names its
`Code.bind` as having no rule.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Joint

open Probability.Measure Probability.Measure.Real Probability.Real
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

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
    {secondSpace : Space (second.denote base)} {firstDensity : α → first.denote base → ENNReal}
    {secondDensity : α × first.denote base → second.denote base → ENNReal}
    (firstMeasurable : ENNRealMeasurable (Space.product source firstSpace)
      (fun pair => firstDensity pair.1 pair.2))
    (secondMeasurable : ENNRealMeasurable
      (Space.product (Space.product source firstSpace) secondSpace)
      (fun pair => secondDensity pair.1 pair.2)) :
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
    (interpretation : FirstOrderInterpretation environment result
      (.bind firstProgram (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))))
    (firstInterpretation : FirstOrderInterpretation environment result.product_left firstProgram)
    (secondInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons result.product_left environment) result.product_right secondProgram)
    (input : Env base context) :
    interpretation.kernel input =
      Measure.semiproduct (firstInterpretation.kernel input)
        (secondInterpretation.kernel.precomp (fun value => (value, input))
          (Space.pair_measurable (MeasurableMap.identity _)
            (MeasurableMap.constant _ environment.space input)))
        (secondInterpretation.kernel_isSFinite.precomp _ _) := by
  let pairMeasurable : ValueMeasurable
      (FirstOrderContext.cons result.product_right
        (FirstOrderContext.cons result.product_left environment))
      result (.pair (.var (.tail .head)) (.var .head)) _ :=
    ValueMeasurable.pair (ValueMeasurable.var _ _) (ValueMeasurable.var _ _)
  refine (FirstOrderInterpretation.kernel_bind_apply result.product_left interpretation
      (secondInterpretation.bind (FirstOrderInterpretation.ret
        (by exact both result.product_left.total result.product_right.total)))
      input).trans
    ?_
  unfold Measure.semiproduct
  congr 1
  apply Kernel.ext
  intro value
  rw [Kernel.attach_apply, Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_ret (Γ := first :: context) result.product_right
      (by exact both result.product_left.total result.product_right.total) _
      (FirstOrderInterpretation.ret
        (by exact both result.product_left.total result.product_right.total))
      (value, input)
      (pairMeasurable.comp (Space.pair_measurable (MeasurableMap.identity _)
        (MeasurableMap.constant _ _ (value, input))))).trans
    ?_
  simp only [phrase_eval, Var.get] <;> rfl

/-- A pair drawn one coordinate after the other, each with a density, has
their product density against the product of the references. -/
noncomputable def jointDerivative {result : FirstOrder (.product first second)}
    (interpretation : FirstOrderInterpretation environment result
      (.bind firstProgram (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))))
    (firstInterpretation : FirstOrderInterpretation environment result.product_left firstProgram)
    (secondInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons result.product_left environment) result.product_right secondProgram)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {firstReference : Measure result.product_left.space}
    {secondReference : Measure result.product_right.space}
    (secondFinite : Measure.SFinite secondReference)
    (firstDerivative : Kernel.RadonNikodymDerivative
      (firstInterpretation.kernel.precomp encode measurable) (Kernel.const source firstReference))
    (secondDerivative : Kernel.RadonNikodymDerivative
      (secondInterpretation.kernel.precomp (jointEncode encode)
        (jointEncode_measurable result.product_left measurable))
      (Kernel.const _ secondReference)) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (Measure.prod firstReference secondReference secondFinite)) where
  density := jointDensity firstDerivative.density secondDerivative.density
  density_measurable := jointDensity_measurable firstDerivative.density_measurable
    secondDerivative.density_measurable
  reconstruct parameter := by
    change interpretation.kernel (encode parameter) =
      (Measure.prod firstReference secondReference secondFinite).withDensity _
    have firstLaw : firstInterpretation.kernel (encode parameter) =
        firstReference.withDensity (firstDerivative.density parameter) :=
      firstDerivative.reconstruct parameter
    have secondLaw : ∀ value,
        secondInterpretation.kernel (value, encode parameter) =
          secondReference.withDensity
            (fun point => secondDerivative.density (parameter, value) point) := fun value =>
              secondDerivative.reconstruct (parameter, value)
    rw [joint_kernel interpretation firstInterpretation secondInterpretation, firstLaw]
    exact Measure.semiproduct_withDensity_prod firstReference
      (Kernel.jointly_measurable_slice firstDerivative.density_measurable parameter) secondReference
      secondFinite _ _
      (kernelDensity := fun pair => secondDerivative.density (parameter, pair.1) pair.2)
      (secondDerivative.density_measurable.comp (Space.pair_measurable
        (Space.pair_measurable (MeasurableMap.constant _ _ parameter) (Space.first_measurable _ _))
        (Space.second_measurable _ _)))
      secondLaw

/-- Two draws with densities against Lebesgue measure, the second possibly
reading the first, have the product density against the product of Lebesgue
measures. -/
@[church]
noncomputable def jointVolumeDerivative {firstProgram : Code context left (.real .all)}
    {secondProgram : Code ((.real .all) :: context) right (.real .all)}
    {result : FirstOrder (.product (.real .all) (.real .all))}
    (interpretation : FirstOrderInterpretation environment result
      (.bind firstProgram (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))))
    (firstInterpretation : FirstOrderInterpretation environment result.product_left firstProgram)
    (secondInterpretation : FirstOrderInterpretation
      (FirstOrderContext.cons result.product_left environment) result.product_right secondProgram)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (firstDerivative : Kernel.RadonNikodymDerivative
      (firstInterpretation.kernel.precomp encode measurable)
      (Kernel.const source Carrier.Stock.Real.real.measure))
    (secondDerivative : Kernel.RadonNikodymDerivative
      (secondInterpretation.kernel.precomp (jointEncode encode)
        (jointEncode_measurable result.product_left measurable))
      (Kernel.const _ Carrier.Stock.Real.real.measure)) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source
        (Measure.prod Carrier.Stock.Real.real.measure Carrier.Stock.Real.real.measure
          Carrier.Stock.Real.real.finite)) where
  density := jointDensity firstDerivative.density secondDerivative.density
  density_measurable :=
    (jointDerivative interpretation firstInterpretation secondInterpretation encode measurable
      Carrier.Stock.Real.real.finite firstDerivative secondDerivative).density_measurable
  reconstruct :=
    (jointDerivative interpretation firstInterpretation secondInterpretation encode measurable
      Carrier.Stock.Real.real.finite firstDerivative secondDerivative).reconstruct

end Certificate

/-! ### The density as Church code -/

section Realizer

variable {α : Type} {context : Ctx} {first second : Ty} {environment : FirstOrderContext context}

/-- Variables three binders down. -/
def beneathThree {top middle bottom : Ty} : Renaming context (top :: middle :: bottom :: context) :=
  fun boundVar => .tail (.tail (.tail boundVar))

@[simp] theorem beneathThree_eval {top middle bottom : Ty} (a : top.denote base)
    (b : middle.denote base) (c : bottom.denote base) (input : Env base context) :
    Renaming.eval base
        (beneathThree (context := context) (top := top) (middle := middle) (bottom := bottom))
        ((a, (b, (c, input))) : Env base (top :: middle :: bottom :: context)) = input := by
  apply Env.ext
  intro selected boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  simp [beneathThree, Var.get]

/-- The pair's density code from its coordinates': run the first draw's code at
the first coordinate, the second's at both, and multiply. -/
def jointDensityCode (firstCode : Code (first :: context) .prob (.real .nonneg))
    (secondCode : Code (second :: first :: context) .prob (.real .nonneg)) :
    Code (.product first second :: context) .prob (.real .nonneg) :=
  ch% point ⊢ do
    let firstValue ← pure point.1
    let firstWeight ← firstCode.rename (Renaming.lift (Renaming.weaken _))
    let firstAgain ← pure firstValue
    let secondValue ← pure point.2
    let secondWeight ← secondCode.rename (Renaming.lift (Renaming.lift beneathThree))
    pure (secondWeight * firstWeight)

section Interpretation

variable {firstType : FirstOrder first} {secondType : FirstOrder second}
  {firstCode : Code (first :: context) .prob (.real .nonneg)}
  {secondCode : Code (second :: first :: context) .prob (.real .nonneg)}
  (firstInner : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
    (.real .nonneg) firstCode)
  (secondInner : FirstOrderInterpretation
    (FirstOrderContext.cons secondType (FirstOrderContext.cons firstType environment))
    (.real .nonneg) secondCode)

include firstInner secondInner in
/-- The interpretation of the pair's density code. Its returns read pure values. -/
theorem jointDensityInterpretation :
    FirstOrderInterpretation (FirstOrderContext.cons (.product firstType secondType) environment)
      (.real .nonneg) (jointDensityCode firstCode secondCode) :=
  have coordinate :=
    both firstType.total (both secondType.total (FirstOrder.product firstType secondType).total)
  FirstOrderInterpretation.bind (a := firstType)
    (FirstOrderInterpretation.ret
      (by exact coordinate))
    ((firstInner.rename (Renaming.lift (Renaming.weaken _)) _).bind (FirstOrderInterpretation.bind
      (a := firstType) (FirstOrderInterpretation.ret
        (by exact firstType.total))
      (FirstOrderInterpretation.bind (a := secondType)
        (FirstOrderInterpretation.ret
          (by exact coordinate))
        ((secondInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
          (FirstOrderInterpretation.ret rfl)))))

/-- A bind whose source's law at an environment is a point mass runs its body
there. -/
private theorem bind_point {context : Ctx} {environment : FirstOrderContext context}
    {first result : Ty} {left right : Grade} {firstType : FirstOrder first}
    {resultType : FirstOrder result} {source : Code context left first}
    {body : Code (first :: context) right result}
    (reading : FirstOrderInterpretation environment resultType (.bind source body))
    (sourceReading : FirstOrderInterpretation environment firstType source)
    (bodyReading : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      resultType body)
    {input : Env base context} {value : first.denote base}
    (law : sourceReading.kernel input = Measure.dirac firstType.space value) :
    reading.kernel input = bodyReading.kernel (value, input) :=
  FirstOrderInterpretation.kernel_bind_point firstType reading sourceReading bodyReading law

/-- When both coordinates' codes return weights, the pair's code returns the
second's times the first's. -/
theorem jointDensityInterpretation_apply {firstWeight secondWeight : (Ty.real .nonneg).denote base}
    (point : first.denote base × second.denote base) (input : Env base context)
    (firstLaw : firstInner.kernel (point.1, input) =
      Measure.dirac (FirstOrder.real .nonneg).space firstWeight)
    (secondLaw : secondInner.kernel (point.2, (point.1, input)) =
      Measure.dirac (FirstOrder.real .nonneg).space secondWeight) :
    (jointDensityInterpretation (environment := environment) (firstType := firstType)
          (secondType := secondType) firstInner secondInner).kernel
        (point, input) =
      Measure.dirac (FirstOrder.real .nonneg).space (NNReal.mul secondWeight firstWeight) := by
  have coordinate :=
    both firstType.total (both secondType.total (FirstOrder.product firstType secondType).total)
  refine (bind_point (firstType := firstType) _ (FirstOrderInterpretation.ret
        (by exact coordinate))
      ((firstInner.rename (Renaming.lift (Renaming.weaken _)) _).bind (FirstOrderInterpretation.bind
        (a := firstType) (FirstOrderInterpretation.ret
          (by exact firstType.total))
        (FirstOrderInterpretation.bind (a := secondType)
          (FirstOrderInterpretation.ret
            (by exact coordinate))
          ((secondInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
            (FirstOrderInterpretation.ret rfl)))))
      (FirstOrderInterpretation.kernel_ret_eval (by exact coordinate) _ _)).trans
    ?_
  refine (bind_point (firstType := (FirstOrder.real .nonneg)) _
      (firstInner.rename (Renaming.lift (Renaming.weaken _)) _)
      (FirstOrderInterpretation.bind (a := firstType)
        (FirstOrderInterpretation.ret
          (by exact firstType.total))
        (FirstOrderInterpretation.bind (a := secondType)
          (FirstOrderInterpretation.ret
            (by exact coordinate))
          ((secondInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
            (FirstOrderInterpretation.ret rfl))))
      (value := firstWeight) ?_).trans
    ?_
  · refine (FirstOrderInterpretation.kernel_rename firstInner _ _ _).trans ?_
    rw [Renaming.eval_lift, Renaming.eval_weaken]
    simp only [phrase_eval, Var.get]
    exact firstLaw
  refine (bind_point (firstType := firstType) _
      (FirstOrderInterpretation.ret
        (by exact firstType.total))
      (FirstOrderInterpretation.bind (a := secondType)
        (FirstOrderInterpretation.ret
          (by exact coordinate))
        ((secondInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
          (FirstOrderInterpretation.ret rfl)))
      (FirstOrderInterpretation.kernel_ret_eval (by exact firstType.total) _ _)).trans
    ?_
  refine (bind_point (firstType := secondType) _
      (FirstOrderInterpretation.ret
        (by exact coordinate))
      ((secondInner.rename (Renaming.lift (Renaming.lift beneathThree)) _).bind
        (FirstOrderInterpretation.ret rfl))
      (FirstOrderInterpretation.kernel_ret_eval (by exact coordinate) _ _)).trans
    ?_
  refine (bind_point (firstType := (FirstOrder.real .nonneg)) _
      (secondInner.rename (Renaming.lift (Renaming.lift beneathThree)) _)
      (FirstOrderInterpretation.ret rfl) (value := secondWeight) ?_).trans
    ?_
  · refine (FirstOrderInterpretation.kernel_rename secondInner _ _ _).trans ?_
    rw [Renaming.eval_lift, Renaming.eval_lift, beneathThree_eval]
    simp only [phrase_eval, Var.get]
    exact secondLaw
  exact (FirstOrderInterpretation.kernel_ret_eval
      (by exact rfl) _ _).trans (by simp only [phrase_eval, Var.get, BinaryOp.eval] <;> rfl)

end Interpretation

/-- The two coordinates' density codes, run and multiplied, deliver the pair's
density. -/
@[church, macro_inline]
def jointRealizer {result : FirstOrder (.product first second)} {encode : α → Env base context}
    {firstDensity : α → first.denote base → ENNReal}
    {secondDensity : α × first.denote base → second.denote base → ENNReal}
    (firstRealizer : Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode environment result.product_left encode)
      firstDensity)
    (secondRealizer : Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode
        (FirstOrderContext.cons result.product_left environment) result.product_right
        (jointEncode encode))
      secondDensity) :
    Core.Request.Realizer (Exact.Deterministic.churchDensityCode environment result encode)
      (jointDensity firstDensity secondDensity) where
  exhibit := jointDensityCode firstRealizer.exhibit secondRealizer.exhibit
  realization := by
    obtain ⟨firstWeight, ⟨firstInner, firstLaw⟩, firstAgreement⟩ := firstRealizer.realization
    obtain ⟨secondWeight, ⟨secondInner, secondLaw⟩, secondAgreement⟩ :=
      secondRealizer.realization
    refine ⟨fun pair =>
        NNReal.mul (secondWeight ((pair.1, pair.2.1), pair.2.2)) (firstWeight (pair.1, pair.2.1)),
      ⟨jointDensityInterpretation (environment := environment) (firstType := result.product_left)
          (secondType := result.product_right) firstInner secondInner,
        fun pair => ?_⟩,
      ?_⟩
    · exact jointDensityInterpretation_apply (environment := environment)
        (firstType := result.product_left) (secondType := result.product_right) firstInner
        secondInner pair.2 (encode pair.1) (firstLaw (pair.1, pair.2.1))
        (secondLaw ((pair.1, pair.2.1), pair.2.2))
    · intro parameter point
      refine (ENNReal.finite_mul_finite _ _).symm.trans ?_
      rw [firstAgreement, secondAgreement]
      rfl

end Realizer

end RePPL.Inference.Density.Densities.Joint
