module

public import RePPL.Inference.Density.Densities.Jacobian.Line
public import RePPL.Inference.Density.Support
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Inference.Exact.Stock
public import RePPL.Ch.Carrier.Stock.Real
public import RePPL.Ch.Meaning.Inversion
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Ch.Meaning.Measurable.WeightQuotient
public import Probability.Measure.Integral.Density.Change
import RePPL.Inference.Density.Registry
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! # Stock densities for scalar pushforward returns

A scalar transformation `x ← p; return v` where `p` has a density `d` against
the input's stock reference, `v` has a positive Jacobian `J` against the input
and output stock references, and `v` is invertible by `recover` has stock
density `d(recover y) / J(recover y)`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Densities.Pushforward

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Ch.Meaning.Measurable Ch.Meaning.Inversion Ch.Meaning.Measurable.WeightQuotient
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- The Lebesgue reference on positive reals equals the stock measure for `ℝ>0`. -/
@[trust_claim] theorem positiveLebesgue_eq_stock :
    Jacobian.Line.positiveLebesgue = (Carrier.Stock.Real.refined .positive).measure := by
  apply Measure.ext
  intro set setMeasurable
  rw [Jacobian.Line.positiveLebesgue,
    Measure.comap_apply _ _ setMeasurable,
    Measure.restrict_apply volume (Ioi Dedekind.zero)
      (Jacobian.Line.positiveEmbedding.image_measurable _ setMeasurable)]
  have inside :
      Set.inter (Set.image Jacobian.Line.positiveEmbedding.function set) (Ioi Dedekind.zero) =
        Set.image (Carrier.Stock.Real.refinedInclusion .positive).function set := by
    apply Set.ext
    intro value
    constructor
    · intro ⟨⟨point, member, same⟩, _⟩
      exact ⟨point, member, same⟩
    · intro ⟨point, member, same⟩
      exact ⟨⟨point, member, same⟩, same ▸ point.property⟩
  rw [inside]
  exact (Measure.comap_apply volume (Carrier.Stock.Real.refinedInclusion .positive)
    setMeasurable).symm

/-- The density of `x ← p; return v` against the target stock reference:
`d(p)(recover y) / J(recover y)`. -/
@[irreducible, trust_claim] noncomputable def pushforwardStockDensity
    {α : Type} {context : Ctx} {first result : Ty}
    (outer : α → first.denote base → ENNReal)
    (jacobian : Val (first :: context) (.real .nonneg))
    (jacobianPure : Pure jacobian)
    (encode : α → Env base context)
    (recover : Val (result :: context) first)
    (pure : Pure recover) : α → result.denote base → ENNReal :=
  fun parameter point =>
    let input := encode parameter
    let preimage := recover.eval base pure (point, input)
    ENNReal.mul (outer parameter preimage)
      (ENNReal.finite (NNReal.div NNReal.one
        (jacobian.eval base jacobianPure (preimage, input))))

theorem pushforwardStockDensity_measurable
    {α : Type} {source : Space α} {context : Ctx} {first result : Ty}
    {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {resultType : FirstOrder result}
    {outer : α → first.denote base → ENNReal}
    (outerMeasurable : ENNRealMeasurable (Space.product source firstType.space)
      (fun pair => outer pair.1 pair.2))
    (jacobian : Val (first :: context) (.real .nonneg))
    (jacobianPure : Pure jacobian)
    (jacobianMeasurable :
      Ch.Meaning.Space.ValueMeasurable (FirstOrderContext.cons firstType environment) (.real .nonneg)
        jacobian jacobianPure)
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    (recover : Val (result :: context) first)
    (recoverPure : Pure recover)
    (recoverMeasurable :
      Ch.Meaning.Space.ValueMeasurable (FirstOrderContext.cons resultType environment) firstType
        recover recoverPure) :
    ENNRealMeasurable (Space.product source resultType.space)
      (fun pair => pushforwardStockDensity outer jacobian jacobianPure encode recover recoverPure
        pair.1 pair.2) := by
  unfold pushforwardStockDensity
  have envMap : MeasurableMap (Space.product source resultType.space)
      (FirstOrderContext.cons resultType environment).space
      (fun pair => (pair.2, encode pair.1)) :=
    Space.pair_measurable (Space.second_measurable source resultType.space)
      (MeasurableMap.comp measurable (Space.first_measurable source resultType.space))
  have preimageMap : MeasurableMap (Space.product source resultType.space) firstType.space
      (fun pair => recover.eval base recoverPure (pair.2, encode pair.1)) :=
    MeasurableMap.comp recoverMeasurable envMap
  have outerComp : ENNRealMeasurable (Space.product source resultType.space)
      (fun pair => outer pair.1 (recover.eval base recoverPure (pair.2, encode pair.1))) :=
    ENNRealMeasurable.comp outerMeasurable
      (Space.pair_measurable (Space.first_measurable source resultType.space) preimageMap)
  have jacEnv : MeasurableMap (Space.product source resultType.space)
      (FirstOrderContext.cons firstType environment).space
      (fun pair => (recover.eval base recoverPure (pair.2, encode pair.1), encode pair.1)) :=
    Space.pair_measurable preimageMap
      (MeasurableMap.comp measurable (Space.first_measurable source resultType.space))
  have jacVal : MeasurableMap (Space.product source resultType.space)
      (FirstOrder.real .nonneg).space
      (fun pair => jacobian.eval base jacobianPure
        (recover.eval base recoverPure (pair.2, encode pair.1), encode pair.1)) :=
    MeasurableMap.comp jacobianMeasurable jacEnv
  have invMeasurable : MeasurableMap (FirstOrder.real .nonneg).space
      (FirstOrder.real .nonneg).space (NNReal.div NNReal.one) := by
    have meas :
        MeasurableMap (FirstOrderContext.cons (.real .nonneg) FirstOrderContext.nil).space
          (FirstOrder.real .nonneg).space
          (fun pair => (Code.weightQuotient (.rat .nonneg ⟨1, by decide⟩) Renaming.id
            (.var .head : Val [.real .nonneg] (.real .nonneg))).eval base
            (Code.weightQuotient_pure rfl rfl) pair) :=
      weightQuotient_measurable
        (sourceEnvironment := FirstOrderContext.cons (.real .nonneg) FirstOrderContext.nil)
        (environment := FirstOrderContext.cons (.real .nonneg) FirstOrderContext.nil)
        (Ch.Meaning.Space.ValueMeasurable.literal _ (.real .nonneg) ⟨1, by decide⟩)
        Renaming.id
        (Ch.Meaning.Space.ValueMeasurable.var _ .head)
    have eqFun : NNReal.div NNReal.one =
        fun x => (Code.weightQuotient (.rat .nonneg ⟨1, by decide⟩) Renaming.id
          (.var .head : Val [.real .nonneg] (.real .nonneg))).eval base
          (Code.weightQuotient_pure rfl rfl) (x, ()) := by
      funext x
      rw [Code.weightQuotient_eval _ _ _ _ rfl rfl, Renaming.eval_id]
      simp only [phrase_eval, Var.get, LiteralForm.denote]
      have ratOne : base.rat 1 = NNReal.one.toReal :=
        Dedekind.ofRat_one.trans NNReal.toReal_one.symm
      rw [ratOne]
      change NNReal.div NNReal.one x = NNReal.ofReal (Dedekind.div NNReal.one.toReal x.toReal)
      rw [weightQuotient_value, NNReal.one_mul]
    have compMap :
        MeasurableMap (FirstOrder.real .nonneg).space (FirstOrder.real .nonneg).space
          (fun x => (Code.weightQuotient (.rat .nonneg ⟨1, by decide⟩) Renaming.id
            (.var .head : Val [.real .nonneg] (.real .nonneg))).eval base
            (Code.weightQuotient_pure rfl rfl) (x, ())) :=
      MeasurableMap.comp meas
        (Space.pair_measurable (MeasurableMap.identity (FirstOrder.real .nonneg).space)
          (MeasurableMap.constant _ _ ()))
    intro set setMeasurable
    rw [eqFun]
    exact compMap setMeasurable
  have recMeasurable : ENNRealMeasurable (Space.product source resultType.space)
      (fun pair => ENNReal.finite (NNReal.div NNReal.one
        (jacobian.eval base jacobianPure
          (recover.eval base recoverPure (pair.2, encode pair.1), encode pair.1)))) :=
    ENNRealMeasurable.of_measurableMap
      (MeasurableMap.comp finite_measurable (MeasurableMap.comp invMeasurable jacVal))
  exact ENNRealMeasurable.mul outerComp recMeasurable

private theorem nnreal_mul_one_div_cancel {b : NNReal} (nonzero : b ≠ NNReal.zero) :
    NNReal.mul b (NNReal.div NNReal.one b) = NNReal.one :=
  NNReal.mul_div_cancel NNReal.one nonzero

/-- Pushforward density certificate for `x ← p; return v` against the output
stock reference, joining a Jacobian of `v` with a registered inversion `recover`
of `v`. -/
@[church, trust_claim] noncomputable def pushforwardStockDerivative
    {α : Type} {source : Space α} {context : Ctx} {first ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} (firstType : FirstOrder first)
    {result : FirstOrder ty} {program : Code context grade first}
    {value : Val (first :: context) ty}
    (interpretation : FirstOrderInterpretation environment result (.bind program (.ret value)))
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {inputActual inputReference : Measure firstType.space}
    {outputReference : Measure result.space}
    (outer : Kernel.RadonNikodymDerivative
      ((⟨interpretation.safe.bind_source⟩ :
        FirstOrderInterpretation environment firstType program).kernel.precomp encode measurable)
      (Kernel.const source inputActual))
    (sameInput : inputReference = inputActual)
    (jacobian : Jacobian.JacobianAnswer environment encode firstType result value
      (fun _ => inputReference) (fun _ => outputReference))
    (recover : Val (ty :: context) first)
    {recoverPure : Pure recover}
    {valuePure : Pure value}
    {headPure : Pure (.var .head : Val (ty :: context) ty)}
    (inverse : Inverts value valuePure (fun input => input.1) (fun input => input.2)
      (.var .head) headPure recover recoverPure)
    (jacobianPositive :
      Support.positiveOn jacobian.exhibit.value .whole (Support.Regions.unknown context) = true)
    {actualReference : Kernel source result.space}
    (sameOutput : Kernel.const source outputReference = actualReference) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      actualReference where
  density :=
    pushforwardStockDensity outer.density jacobian.exhibit.value
      jacobian.exhibit.evidence.pure encode recover recoverPure
  density_measurable :=
    pushforwardStockDensity_measurable outer.density_measurable jacobian.exhibit.value
      jacobian.exhibit.evidence.pure jacobian.exhibit.evidence.measurable encode measurable
      recover recoverPure
      (Meaning.Measurable.Evidence.valueMeasurable (FirstOrderContext.cons result environment)
        firstType recover recoverPure)
  reconstruct := by
    intro parameter
    let env := encode parameter
    let valueMap : first.denote base → ty.denote base :=
      fun point => value.eval base valuePure (point, env)
    let sliceMeas :
        MeasurableMap (FirstOrderContext.cons firstType environment).space result.space
          (fun env => value.eval base valuePure env) :=
      Meaning.Measurable.Evidence.valueMeasurable (FirstOrderContext.cons firstType environment)
        result value valuePure
    have valueMapMeasurable : MeasurableMap firstType.space result.space valueMap :=
      MeasurableMap.comp sliceMeas
        (Space.pair_measurable (MeasurableMap.identity firstType.space)
          (MeasurableMap.constant firstType.space environment.space env))
    let retInterpretation : FirstOrderInterpretation
        (FirstOrderContext.cons firstType environment) result (.ret value) :=
      .ret valuePure
    have kernelEq : interpretation.kernel env =
        (((⟨interpretation.safe.bind_source⟩ :
          FirstOrderInterpretation environment firstType program).kernel env).map valueMap
            valueMapMeasurable) :=
      FirstOrderInterpretation.kernel_bind_ret firstType valuePure interpretation retInterpretation
        env valueMapMeasurable
    change interpretation.kernel env = (actualReference parameter).withDensity _
    rw [← sameOutput]
    change interpretation.kernel env = outputReference.withDensity _
    obtain ⟨target, jWitness, ⟨ev, denotes⟩, sat, real⟩ := jacobian.holds
    have jacPush :
        (inputReference.withDensity (fun point =>
          ENNReal.finite (jacobian.exhibit.eval (point, env)))).map valueMap valueMapMeasurable =
        outputReference := by
      apply Measure.ext
      intro region regionMeasurable
      rw [Measure.map_apply _ _ _ regionMeasurable,
        Measure.withDensity_apply _ _ (valueMapMeasurable regionMeasurable)]
      have indMeas : ENNRealMeasurable result.space (ennrealIndicator region (fun _ => ENNReal.one)) :=
        ENNRealMeasurable.indicator regionMeasurable (ENNRealMeasurable.constant _ ENNReal.one)
      have jacEq :
          (fun point => ENNReal.mul
            (ENNReal.finite (jacobian.exhibit.eval (point, env)))
            (ennrealIndicator region (fun _ => ENNReal.one) (valueMap point))) =
          (fun point => (jWitness parameter point).mul
            (ennrealIndicator region (fun _ => ENNReal.one) (target parameter point))) := by
        funext point
        dsimp only [valueMap, env]
        rw [real parameter point, denotes parameter point]
      have lEq := sat parameter (ennrealIndicator region (fun _ => ENNReal.one)) indMeas
      rw [← jacEq] at lEq
      have lhsEq :
          lintegral (inputReference.restrict (Set.preimage valueMap region))
            (fun point => ENNReal.finite (jacobian.exhibit.eval (point, env))) =
          lintegral inputReference (fun point =>
            ENNReal.mul (ENNReal.finite (jacobian.exhibit.eval (point, env)))
              (ennrealIndicator region (fun _ => ENNReal.one) (valueMap point))) := by
        rw [← lintegral_indicator inputReference (Set.preimage valueMap region)
          (valueMapMeasurable regionMeasurable)]
        apply lintegral_congr
        intro point
        by_cases h : region (valueMap point)
        · rw [ennrealIndicator_of_mem (point := point) h,
            ennrealIndicator_of_mem (point := valueMap point) h, ENNReal.mul_one]
        · rw [ennrealIndicator_of_not_mem (point := point) h,
            ennrealIndicator_of_not_mem (point := valueMap point) h, ENNReal.mul_zero]
      rw [lhsEq, lEq, lintegral_indicator _ region regionMeasurable, lintegral_const,
        ENNReal.one_mul, Measure.restrict_apply_univ]
    have sliceDensityMeas := Kernel.jointly_measurable_slice (target := result.space)
      (pushforwardStockDensity_measurable (resultType := result) outer.density_measurable
        jacobian.exhibit.value jacobian.exhibit.evidence.pure jacobian.exhibit.evidence.measurable
        encode measurable recover recoverPure
        (Meaning.Measurable.Evidence.valueMeasurable (FirstOrderContext.cons result environment)
          firstType recover recoverPure))
      parameter
    rw [congrArg (fun m => Measure.withDensity m
        (pushforwardStockDensity outer.density jacobian.exhibit.value
          jacobian.exhibit.evidence.pure encode recover recoverPure parameter)) jacPush.symm,
      ← Measure.map_withDensity _ valueMap valueMapMeasurable sliceDensityMeas]
    rw [Measure.withDensity_withDensity]
    · have outerEq :
          (⟨interpretation.safe.bind_source⟩ :
            FirstOrderInterpretation environment firstType program).kernel env =
            inputReference.withDensity (outer.density parameter) :=
        (outer.reconstruct parameter).trans
          (congrArg (fun m => m.withDensity (outer.density parameter)) sameInput.symm)
      rw [kernelEq, outerEq]
      apply congrArg (fun m => Measure.map m valueMap valueMapMeasurable)
      apply congrArg inputReference.withDensity
      funext point
      symm
      unfold pushforwardStockDensity
      have recovered : recover.eval base recoverPure (valueMap point, env) = point :=
        inverse (point, env) (valueMap point) (by simp only [phrase_eval, Var.get]; rfl)
      dsimp only [env] at recovered ⊢
      rw [recovered]
      have jacNz : jacobian.exhibit.value.eval base jacobian.exhibit.evidence.pure (point, env) ≠
          NNReal.zero :=
        Support.positiveOn_sound jacobian.exhibit.value jacobian.exhibit.evidence.pure .whole
          (Support.Regions.unknown context) jacobianPositive env
          (Support.Regions.unknown_holds context env) point True.intro
      change ENNReal.mul
          (ENNReal.finite (jacobian.exhibit.value.eval base jacobian.exhibit.evidence.pure (point, env)))
          (ENNReal.mul (outer.density parameter point)
            (ENNReal.finite (NNReal.div NNReal.one
              (jacobian.exhibit.value.eval base jacobian.exhibit.evidence.pure (point, env))))) =
        outer.density parameter point
      rw [ENNReal.mul_comm (outer.density parameter point) _, ← ENNReal.mul_assoc,
        ENNReal.finite_mul_finite, nnreal_mul_one_div_cancel jacNz, ENNReal.mul_comm]
      exact ENNReal.mul_one (outer.density parameter point)
    · exact ENNRealMeasurable.of_measurableMap
        (MeasurableMap.comp finite_measurable
          (MeasurableMap.comp jacobian.exhibit.evidence.measurable
            (Space.pair_measurable (MeasurableMap.identity firstType.space)
              (MeasurableMap.constant firstType.space environment.space env))))
    · exact sliceDensityMeas.comp valueMapMeasurable

/-- The Church density program realizing `pushforwardStockDensity`: evaluate
`outerCode` at `recover` and divide by `jacobian` evaluated at `recover`. -/
def pushforwardStockCode {context : Ctx} {first ty : Ty}
    (outerCode : Code (first :: context) .prob (.real .nonneg))
    (jacobian : Val (first :: context) (.real .nonneg))
    (recover : Val (ty :: context) first) : Code (ty :: context) .prob (.real .nonneg) :=
  let original := outerCode.subst (Substitution.replaceHead recover)
  let determinant := jacobian.subst (Substitution.replaceHead recover)
  ch% do
    let density ← original
    return Code.weightQuotient density Renaming.id determinant

private theorem replaceHead_pure {context : Ctx} {first ty : Ty}
    (environment : FirstOrderContext context)
    {recover : Val (ty :: context) first} (recoverPure : Pure recover) :
    ∀ {replacement : Ty} (boundVar : Var (first :: context) replacement),
      Pure (Substitution.replaceHead recover boundVar)
  | _, .head => recoverPure
  | _, .tail rest => Syntax.FirstOrder.total (environment.lookup rest)

private theorem replaceHead_safe {context : Ctx} {first ty : Ty}
    (environment : FirstOrderContext context)
    {recover : Val (ty :: context) first} (recoverPure : Pure recover) :
    ∀ {replacement : Ty} (boundVar : Var (first :: context) replacement),
      Meaning.Safe (Substitution.replaceHead recover boundVar) Probability.Measure.Set.univ
  | _, boundVar =>
      Meaning.Safe.of_pure (replaceHead_pure environment recoverPure boundVar) _

/-- Deliver Church density code realizing `pushforwardStockDensity`. -/
@[church, trust_claim] def pushforwardStockRealizer
    {α : Type} {context : Ctx} {first ty : Ty}
    {environment : FirstOrderContext context}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {encode : α → Env base context}
    {outer : α → first.denote base → ENNReal}
    {jacobian : Val (first :: context) (.real .nonneg)} {jacobianPure : Pure jacobian}
    {recover : Val (ty :: context) first} {recoverPure : Pure recover}
    (outerRealizer : Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode environment firstType encode) outer) :
    Core.Request.Realizer
      (Exact.Deterministic.churchDensityCode environment result encode)
      (pushforwardStockDensity outer jacobian jacobianPure encode recover recoverPure) :=
  ⟨pushforwardStockCode outerRealizer.exhibit jacobian recover, by
    obtain ⟨outerWeight, ⟨outerMeaning, outerLaw⟩, outerAgree⟩ := outerRealizer.realization
    let outerCode := outerRealizer.exhibit
    let subst : Substitution (first :: context) (ty :: context) :=
      Substitution.replaceHead (context := context) (bound := first) (other := ty) recover
    have substPure :
        ∀ {replacement : Ty} (boundVar : Var (first :: context) replacement),
          Pure (subst boundVar) :=
      replaceHead_pure environment recoverPure
    have substSafe :
        ∀ {replacement : Ty} (boundVar : Var (first :: context) replacement),
          Meaning.Safe (subst boundVar) Probability.Measure.Set.univ :=
      replaceHead_safe environment recoverPure
    let jacSub : Val (ty :: context) (.real .nonneg) := jacobian.subst subst
    have jacSubPure : Pure jacSub := Substitution.subst_pure jacobianPure subst substPure
    let jacWeak : Val ((.real .nonneg) :: ty :: context) (.real .nonneg) :=
      jacSub.weaken (.real .nonneg)
    have jacWeakPure : Pure jacWeak := (jacSub.admitted_rename _).trans jacSubPure
    let substitutedOuter : FirstOrderInterpretation (FirstOrderContext.cons result environment)
        (.real .nonneg) (outerCode.subst subst) :=
      outerMeaning.subst (FirstOrderContext.cons result environment) subst substSafe
    let quotientMeaning : FirstOrderInterpretation
        (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
        (.real .nonneg) (Code.ret (Code.weightQuotient (.var .head) Renaming.id jacWeak)) :=
      .ret (Code.weightQuotient_pure rfl jacWeakPure)
    let combined : FirstOrderInterpretation (FirstOrderContext.cons result environment)
        (.real .nonneg) (pushforwardStockCode outerCode jacobian recover) :=
      substitutedOuter.bind quotientMeaning
    let weight : α × ty.denote base → NNReal := fun pair =>
      let preimage := recover.eval base recoverPure (pair.2, encode pair.1)
      NNReal.mul (outerWeight (pair.1, preimage))
        (NNReal.div NNReal.one (jacobian.eval base jacobianPure (preimage, encode pair.1)))
    refine ⟨weight, ⟨combined, fun pair => ?_⟩, fun parameter point => ?_⟩
    · change combined.kernel (Exact.Deterministic.densityEncode encode pair) =
        Measure.dirac (FirstOrder.real .nonneg).space (weight pair)
      let env := encode pair.1
      let preimage := recover.eval base recoverPure (pair.2, env)
      have subEval : subst.eval base substPure (pair.2, env) = (preimage, env) := by
        apply Env.ext
        intro replacement boundVar
        cases boundVar with
        | head =>
            simp only [Substitution.eval, Var.get_tabulate, subst, Substitution.replaceHead_head]
            rfl
        | tail rest =>
            simp only [Substitution.eval, Var.get_tabulate, subst, Substitution.replaceHead_tail,
              phrase_eval]
            rfl
      have outerStep : substitutedOuter.kernel (pair.2, env) =
          Measure.dirac (FirstOrder.real .nonneg).space (outerWeight (pair.1, preimage)) := by
        rw [FirstOrderInterpretation.kernel_subst_apply substitutedOuter outerMeaning substPure
            substSafe (pair.2, env),
          subEval]
        exact outerLaw (pair.1, preimage)
      refine (FirstOrderInterpretation.kernel_bind_point (.real .nonneg) combined substitutedOuter
        quotientMeaning outerStep).trans ?_
      refine (FirstOrderInterpretation.kernel_ret_eval
        (value := Code.weightQuotient (.var .head) Renaming.id jacWeak)
        (Code.weightQuotient_pure rfl jacWeakPure) quotientMeaning _).trans ?_
      apply congrArg (Measure.dirac (FirstOrder.real .nonneg).space)
      rw [Code.weightQuotient_eval _ _ _ _ rfl jacWeakPure, Renaming.eval_id]
      simp only [phrase_eval, Var.get, jacWeak, Phrase.weaken]
      rw [congrFun (Phrase.eval_rename base jacSub (Renaming.weaken (.real .nonneg)) jacWeakPure)
          (outerWeight (pair.1, preimage), pair.2, env)]
      simp only [JDen.comap]
      rw [Renaming.eval_weaken]
      rw [Ch.Meaning.Measurable.Substitution.eval_subst_pure jacobianPure subst substPure jacSubPure
          (pair.2, env),
        subEval]
      exact weightQuotient_value (outerWeight (pair.1, preimage))
        (jacobian.eval base jacobianPure (preimage, env))
    · unfold pushforwardStockDensity
      dsimp only [weight]
      rw [← ENNReal.finite_mul_finite, outerAgree parameter _]⟩

end RePPL.Inference.Density.Densities.Pushforward