module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.SMC.SMCP3
public import RePPL.Inference.SMC.Step

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.SMC.SMCP3.Weighted

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space

section LawWeighted

open Probability.QuasiBorel (Hom)
open Ch.Meaning.Safe.Meaning (meaning)

theorem smcStepCode_ret_safe {context : Ctx} {aux next : Ty}
    {draw : context ⊢ Prob (Ty.product aux (.real .nonneg))}
    {weight : (context, aux) ⊢ ℝ≥0} {transform : (context, aux) ⊢ next}
    (drawSafe : Ch.Meaning.Safe draw Probability.Measure.Set.univ)
    (weightSafe : Ch.Meaning.Safe weight Probability.Measure.Set.univ)
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ) :
    Ch.Meaning.Safe (Weighted.Estimators.Step.smcStepCode draw (.ret weight) transform)
      Probability.Measure.Set.univ := by
  let pointSafe : Ch.Meaning.Safe
      (Code.ret (.fst (.var .head)) : Code (Ty.product aux (.real .nonneg) :: context) .prob aux)
      Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.ret (Ch.Meaning.Safe.projectFirst (Ch.Meaning.Safe.var _))
  let numSafe : Ch.Meaning.Safe
      ((Code.ret weight).rename (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.weaken (Ty.product aux (.real .nonneg)))))
      Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.ret (Ch.Meaning.Safe.rename weight _ weightSafe)
  let retSafe : Ch.Meaning.Safe
      (Code.ret (.pair
        ((transform.rename (Syntax.Binding.Renaming.lift
          (Syntax.Binding.Renaming.weaken (Ty.product aux (.real .nonneg))))).weaken
            (.real .nonneg))
        (.mul rfl (.snd (.var (.tail (.tail .head)))) (.var .head))) :
          Code (.real .nonneg :: aux :: Ty.product aux (.real .nonneg) :: context) .prob
            (.product next (.real .nonneg)))
      Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.ret (Ch.Meaning.Safe.pair
      (Ch.Meaning.Safe.rename _ _ (Ch.Meaning.Safe.rename transform _ transformSafe))
      (Ch.Meaning.Safe.binary (.mul rfl) (Ch.Meaning.Safe.projectSecond (Ch.Meaning.Safe.var _))
        (Ch.Meaning.Safe.var _)))
  exact Ch.Meaning.Safe.bind drawSafe
    (Ch.Meaning.Safe.bind pointSafe (Ch.Meaning.Safe.bind numSafe retSafe))

theorem smcStepCode_ret_barycenter {X : Core.Law.QSpace} {context : Ctx}
    (encode : Hom X (Types.environment context))
    {firstGrade secondGrade forwardGrade : Grade} {current auxiliary next : Ty}
    {first : Code context firstGrade current} {second : Code context secondGrade next}
    {forward : Code (current :: context) forwardGrade auxiliary}
    {draw : Code (current :: context) .prob (Ty.product auxiliary (.real .nonneg))}
    {weight : (context, current, auxiliary) ⊢ ℝ≥0}
    {transform : (context, current, auxiliary) ⊢ next}
    (firstSafe : Ch.Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Ch.Meaning.Safe second Probability.Measure.Set.univ)
    (forwardSafe : Ch.Meaning.Safe forward Probability.Measure.Set.univ)
    (drawSafe : Ch.Meaning.Safe draw Probability.Measure.Set.univ)
    (weightSafe : Ch.Meaning.Safe weight Probability.Measure.Set.univ)
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (drawLaw : ∀ x value,
      Probability.QuasiBorel.SFinite.bind
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning draw drawSafe (value, encode x)))
          (Probability.QuasiBorel.SFinite.weightedLane (Types.space auxiliary)) =
        Monad.Laws.embed forwardGrade (Types.space auxiliary)
          (meaning forward forwardSafe (value, encode x)))
    (lintegralEq : ∀ x (function : (Types.space next).Carrier → ENNReal),
      ENNRealMeasurable (Types.space next).toMeasurable function →
        lintegral (Monad.Laws.embed firstGrade (Types.space current)
            (meaning first firstSafe (encode x))).val (fun value =>
          lintegral (Monad.Laws.embed forwardGrade (Types.space auxiliary)
              (meaning forward forwardSafe (value, encode x))).val (fun auxiliaryValue =>
            ENNReal.mul (.finite (meaning weight weightSafe (auxiliaryValue, value, encode x)))
              (function (meaning transform transformSafe (auxiliaryValue, value, encode x))))) =
          lintegral (Monad.Laws.embed secondGrade (Types.space next)
            (meaning second secondSafe (encode x))).val function) :
    ∃ stepSafe : Ch.Meaning.Safe (Weighted.Estimators.Step.smcStepCode draw (.ret weight) transform)
        Probability.Measure.Set.univ,
      ∀ x,
        Probability.QuasiBorel.SFinite.bind
            (Monad.Laws.embed firstGrade (Types.space current)
              (meaning first firstSafe (encode x)))
            (Probability.QuasiBorel.SFinite.stepBarycenter
              (Weighted.ComposeQBS.weightedSteps stepSafe (encode x))) =
          Monad.Laws.embed secondGrade (Types.space next)
            (meaning second secondSafe (encode x)) := by
  let stepSafe := smcStepCode_ret_safe drawSafe weightSafe transformSafe
  refine ⟨stepSafe, fun x => ?_⟩
  apply Probability.QuasiBorel.SFinite.Law.ext
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro function functionMeas
  let test := Probability.QuasiBorel.SFinite.measurableTest functionMeas
  rw [Probability.QuasiBorel.SFinite.bind_val,
    Measure.lintegral_bind _ _ functionMeas]
  refine (lintegral_congr _ fun value => ?_).trans (lintegralEq x function functionMeas)
  let body :=
    Code.bind (Code.ret (.fst (.var .head)))
      (Code.bind ((Code.ret weight).rename (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.weaken (Ty.product auxiliary (.real .nonneg)))))
        (Code.ret (.pair
          ((transform.rename (Syntax.Binding.Renaming.lift
            (Syntax.Binding.Renaming.weaken (Ty.product auxiliary (.real .nonneg))))).weaken
              (.real .nonneg))
          (.mul rfl (.snd (.var (.tail (.tail .head)))) (.var .head)))))
  let pointSafe : Ch.Meaning.Safe
      (Code.ret (.fst (.var .head)) :
        Code (Ty.product auxiliary (.real .nonneg) :: current :: context) .prob auxiliary)
      Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.ret (Ch.Meaning.Safe.projectFirst (Ch.Meaning.Safe.var _))
  let numSafe : Ch.Meaning.Safe
      ((Code.ret weight).rename (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.weaken (Ty.product auxiliary (.real .nonneg)))))
      Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.ret (Ch.Meaning.Safe.rename weight _ weightSafe)
  let retBody : Val (.real .nonneg :: auxiliary :: Ty.product auxiliary (.real .nonneg) :: current :: context)
      (.product next (.real .nonneg)) :=
    .pair
      ((transform.rename (Syntax.Binding.Renaming.lift
        (Syntax.Binding.Renaming.weaken (Ty.product auxiliary (.real .nonneg))))).weaken
          (.real .nonneg))
      (.mul rfl (.snd (.var (.tail (.tail .head)))) (.var .head))
  let retBodySafe : Ch.Meaning.Safe retBody Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.pair
      (Ch.Meaning.Safe.rename _ _ (Ch.Meaning.Safe.rename transform _ transformSafe))
      (Ch.Meaning.Safe.binary (.mul rfl) (Ch.Meaning.Safe.projectSecond (Ch.Meaning.Safe.var _))
        (Ch.Meaning.Safe.var _))
  let bodySafe : Ch.Meaning.Safe body Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.bind pointSafe (Ch.Meaning.Safe.bind numSafe (Ch.Meaning.Safe.ret retBodySafe))
  have splitStep :
      Probability.QuasiBorel.SFinite.bind
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning (Weighted.Estimators.Step.smcStepCode draw (.ret weight) transform) stepSafe
              (value, encode x)))
          (Probability.QuasiBorel.SFinite.weightedLane (Types.space next)) =
        Probability.QuasiBorel.SFinite.bind
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning draw drawSafe (value, encode x)))
          (Hom.comp
            (Probability.QuasiBorel.SFinite.extend
              (Probability.QuasiBorel.SFinite.weightedLane (Types.space next)))
            (Hom.comp (Probability.QuasiBorel.SFinite.ofProbabilityHom
                (Types.space (Ty.product next (.real .nonneg))))
              (Hom.comp (meaning body bodySafe)
                (Probability.QuasiBorel.Space.pair (Hom.identity _)
                  (Hom.constant _ _ (value, encode x)))))) := by
    erw [Ch.Meaning.Safe.Meaning.bind_apply_everywhere _ _ _ drawSafe bodySafe,
      Monad.Laws.sequence_apply, Probability.QuasiBorel.SFinite.ofProbability_bind,
      Probability.QuasiBorel.SFinite.bind_assoc]
    rfl
  change lintegral
      (Probability.QuasiBorel.SFinite.bind
        (Probability.QuasiBorel.SFinite.ofProbability
          (meaning (Weighted.Estimators.Step.smcStepCode draw (.ret weight) transform) stepSafe
            (value, encode x)))
        (Probability.QuasiBorel.SFinite.weightedLane (Types.space next))).val function = _
  rw [splitStep, Probability.QuasiBorel.SFinite.bind_val,
    Measure.lintegral_bind _ _ functionMeas]
  have stepIntegrand : ∀ weighted : (Types.space auxiliary).Carrier × NNReal,
      lintegral
          (Probability.QuasiBorel.SFinite.bind
            (Probability.QuasiBorel.SFinite.ofProbability
              (meaning body bodySafe (weighted, value, encode x)))
            (Probability.QuasiBorel.SFinite.weightedLane (Types.space next))).val function =
        ENNReal.mul (.finite weighted.2)
          (ENNReal.mul (.finite (meaning weight weightSafe (weighted.1, value, encode x)))
            (function (meaning transform transformSafe (weighted.1, value, encode x)))) := by
    intro weighted
    have bodyEq :
        meaning body bodySafe (weighted, value, encode x) =
          Probability.QuasiBorel.Probability.pure
            (Probability.QuasiBorel.SFinite.Lane (Types.space next))
            (meaning transform transformSafe (weighted.1, value, encode x),
              NNReal.mul weighted.2 (meaning weight weightSafe (weighted.1, value, encode x))) := by
      erw [Ch.Meaning.Safe.Meaning.bind_apply_everywhere _ _ _ pointSafe
          (Ch.Meaning.Safe.bind numSafe (Ch.Meaning.Safe.ret retBodySafe)),
        Monad.Laws.sequence_apply,
        Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ (Ch.Meaning.Safe.projectFirst (Ch.Meaning.Safe.var _)),
        Ch.Meaning.Safe.Rules.projectFirst_apply _ _ (Ch.Meaning.Safe.var _),
        Ch.Meaning.Safe.Values.var_apply]
      change Probability.QuasiBorel.Probability.bind
        (Probability.QuasiBorel.Probability.pure _ weighted.1) _ = _
      rw [Probability.QuasiBorel.Probability.pure_bind]
      change meaning (Code.bind ((Code.ret weight).rename _) (Code.ret retBody)) _
          (weighted.1, weighted, value, encode x) = _
      erw [Ch.Meaning.Safe.Meaning.bind_apply_everywhere _ _ _ numSafe
          (Ch.Meaning.Safe.ret retBodySafe),
        Monad.Laws.sequence_apply,
        Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ (Ch.Meaning.Safe.rename weight _ weightSafe),
        Ch.Meaning.Safe.Meaning.rename_at weight weightSafe
          (Syntax.Binding.Renaming.lift
            (@Syntax.Binding.Renaming.weaken (current :: context) (Ty.product auxiliary (.real .nonneg))))
          _ (weighted.1, weighted, value, encode x) (weighted.1, value, encode x)
          (Ch.Meaning.Space.Renaming.renamed_agreement
            (@Syntax.Binding.Renaming.weaken (current :: context) (Ty.product auxiliary (.real .nonneg)))
            (weighted, value, encode x) (value, encode x) (fun _ => rfl) weighted.1)]
      change Probability.QuasiBorel.Probability.bind
        (Probability.QuasiBorel.Probability.pure _ _) _ = _
      rw [Probability.QuasiBorel.Probability.pure_bind]
      erw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ retBodySafe]
      apply congrArg (Probability.QuasiBorel.Probability.pure
        (Probability.QuasiBorel.SFinite.Lane (Types.space next)))
      erw [Ch.Meaning.Safe.Rules.pair_apply _ _ _
          (Ch.Meaning.Safe.rename _ _ (Ch.Meaning.Safe.rename transform _ transformSafe))
          (Ch.Meaning.Safe.binary (.mul rfl)
            (Ch.Meaning.Safe.projectSecond (Ch.Meaning.Safe.var _)) (Ch.Meaning.Safe.var _))]
      apply Prod.ext
      · erw [Ch.Meaning.Safe.Meaning.weaken]
        · exact Ch.Meaning.Safe.Meaning.rename_at transform transformSafe
            (Syntax.Binding.Renaming.lift
              (@Syntax.Binding.Renaming.weaken (current :: context) (Ty.product auxiliary (.real .nonneg))))
            _ (weighted.1, weighted, value, encode x) (weighted.1, value, encode x)
            (Ch.Meaning.Space.Renaming.renamed_agreement
              (@Syntax.Binding.Renaming.weaken (current :: context) (Ty.product auxiliary (.real .nonneg)))
              (weighted, value, encode x) (value, encode x) (fun _ => rfl) weighted.1)
        · exact Ch.Meaning.Safe.rename transform _ transformSafe
      · erw [Ch.Meaning.Safe.Values.binary_apply _ _ _ _
            (Ch.Meaning.Safe.projectSecond (Ch.Meaning.Safe.var _)) (Ch.Meaning.Safe.var _),
          Ch.Meaning.Safe.Rules.projectSecond_apply _ _ (Ch.Meaning.Safe.var _),
          Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply]
        exact NNReal.ext (by unfold Ch.Meaning.Space.Operations.binaryValue; rfl)
    change lintegral
        (Probability.QuasiBorel.SFinite.bind
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning body bodySafe (weighted, value, encode x)))
          (Probability.QuasiBorel.SFinite.weightedLane (Types.space next))).val test = _
    erw [bodyEq, Probability.QuasiBorel.SFinite.ofProbability_pure,
      Probability.QuasiBorel.SFinite.pure_bind,
      Probability.QuasiBorel.SFinite.lintegral_weightedLane test]
    change ENNReal.mul (.finite (NNReal.mul weighted.2 _)) _ = _
    rw [← ENNReal.finite_mul_finite, ENNReal.mul_assoc]
    rfl
  have innerRewrite :
      lintegral
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning draw drawSafe (value, encode x))).val
          (fun weighted =>
            lintegral
              (Probability.QuasiBorel.SFinite.bind
                (Probability.QuasiBorel.SFinite.ofProbability
                  (meaning body bodySafe (weighted, value, encode x)))
                (Probability.QuasiBorel.SFinite.weightedLane (Types.space next))).val function) =
        lintegral
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning draw drawSafe (value, encode x))).val
          (fun weighted =>
            ENNReal.mul (.finite weighted.2)
              (ENNReal.mul (.finite (meaning weight weightSafe (weighted.1, value, encode x)))
                (function (meaning transform transformSafe (weighted.1, value, encode x))))) :=
    lintegral_congr _ stepIntegrand
  have innerConv : ∀ weighted,
      (Probability.QuasiBorel.SFinite.toKernel
        (Hom.comp
          (Probability.QuasiBorel.SFinite.extend
            (Probability.QuasiBorel.SFinite.weightedLane (Types.space next)))
          (Hom.comp
            (Probability.QuasiBorel.SFinite.ofProbabilityHom
              (Types.space (Ty.product next (.real .nonneg))))
            (Hom.comp (meaning body bodySafe)
              (Probability.QuasiBorel.Space.pair (Hom.identity _)
                (Hom.constant _ _ (value, encode x))))))).toFun weighted =
        (Probability.QuasiBorel.SFinite.bind
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning body bodySafe (weighted, value, encode x)))
          (Probability.QuasiBorel.SFinite.weightedLane (Types.space next))).val := fun _ => rfl
  simp only [innerConv]
  rw [innerRewrite]
  let gHom : Hom (Types.space auxiliary) Probability.QuasiBorel.SFinite.weightSpace :=
    Hom.comp Probability.QuasiBorel.SFinite.weightMul
      (Probability.QuasiBorel.Space.pair
        (Hom.comp Types.finiteWeight
          (Hom.comp (meaning weight weightSafe)
            (Probability.QuasiBorel.Space.pair (Hom.identity _)
              (Hom.constant _ _ (value, encode x)))))
        (Hom.comp test
          (Hom.comp (meaning transform transformSafe)
            (Probability.QuasiBorel.Space.pair (Hom.identity _)
              (Hom.constant _ _ (value, encode x))))))
  have foldLane :
      lintegral
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning draw drawSafe (value, encode x))).val
          (fun weighted =>
            ENNReal.mul (.finite weighted.2)
              (ENNReal.mul (.finite (meaning weight weightSafe (weighted.1, value, encode x)))
                (function (meaning transform transformSafe (weighted.1, value, encode x))))) =
        lintegral
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning draw drawSafe (value, encode x))).val
          (fun weighted =>
            lintegral (Probability.QuasiBorel.SFinite.weightedLane (Types.space auxiliary) weighted).val
              gHom) :=
    lintegral_congr _ fun weighted =>
      (Probability.QuasiBorel.SFinite.lintegral_weightedLane gHom weighted).symm
  have unbind :
      lintegral
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning draw drawSafe (value, encode x))).val
          (fun weighted =>
            lintegral
              ((Probability.QuasiBorel.SFinite.weightedLane (Types.space auxiliary)).apply weighted).val
              gHom) =
        lintegral
          (Probability.QuasiBorel.SFinite.bind
            (Probability.QuasiBorel.SFinite.ofProbability
              (meaning draw drawSafe (value, encode x)))
            (Probability.QuasiBorel.SFinite.weightedLane (Types.space auxiliary))).val gHom := by
    rw [Probability.QuasiBorel.SFinite.bind_val,
      Measure.lintegral_bind _ _ (Probability.QuasiBorel.SFinite.weight_measurable gHom)]
    rfl
  rw [foldLane, unbind, drawLaw x value]
  rfl

/-- Law-level weighted SMCP3 move at an arbitrary QBS encoding with QBS s-finite
references and a weighted sampler for `forward`. -/
@[macro_inline] def smcp3WeightedMoveAt {X : Core.Law.QSpace} {context : Ctx}
    (encode : Hom X (Types.environment context)) {count : Nat} [NeZero count]
    {firstGrade secondGrade forwardGrade : Grade} {current next auxiliary reverse : Ty}
    {first : Code context firstGrade current} {second : Code context secondGrade next}
    {forward : Code (current :: context) forwardGrade auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space current)}
    {secondReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space next)}
    {forwardReference : (Probability.QuasiBorel.Space.product (Types.space current) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space auxiliary)}
    {backwardReference : (Probability.QuasiBorel.Space.product (Types.space next) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space reverse)}
    (P : SMCP3.LawPremises encode first second forward backward firstReference secondReference
      forwardReference backwardReference)
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (forwardSampler : Core.Answer
      (Core.Law.churchLawSubject (current :: context) forwardGrade auxiliary)
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding current encode)
        auxiliary)
      forward)
    {weight : (context, current, auxiliary) ⊢ ℝ≥0}
    (weightSafe : Ch.Meaning.Safe weight Probability.Measure.Set.univ)
    (jacobian : X.Carrier →
      (Types.space current).Carrier × (Types.space auxiliary).Carrier → ENNReal)
    (preserves : P.Preserves transformSafe jacobian)
    (balance : P.Balance transformSafe weightSafe jacobian) :
    SMC.Population.Target.MoveAnswer encode count count first second :=
  SMC.Templates.propagateAt encode count
    (Weighted.Estimators.Step.smcStepCode forwardSampler.exhibit (.ret weight) (.fst transform))
    P.firstSafe P.secondSafe
    (by
      obtain ⟨_, _, forwardDenotes, forwardSatisfied, ⟨drawSafe, rfl⟩⟩ := forwardSampler.holds
      have forwardEq :=
        (Core.Law.churchLawSubject (current :: context) forwardGrade auxiliary).functional
          forwardDenotes (Core.Law.lawDenotation forward P.forwardSafe)
      rw [forwardEq] at forwardSatisfied
      exact smcStepCode_ret_barycenter encode P.firstSafe P.secondSafe P.forwardSafe drawSafe
        weightSafe (Ch.Meaning.Safe.projectFirst transformSafe)
        (fun x value => forwardSatisfied (value, x))
        (fun x function functionMeas => by
          have eq := SMCP3.smcp3_density_lintegralAt P transformSafe weightSafe jacobian preserves balance x
            function functionMeas
          have fstEq : ∀ auxiliaryValue value,
              (meaning transform transformSafe (auxiliaryValue, value, encode x)).1 =
                meaning (Phrase.projectFirst transform) (Ch.Meaning.Safe.projectFirst transformSafe)
                  (auxiliaryValue, value, encode x) :=
            fun auxiliaryValue value =>
              (Ch.Meaning.Safe.Rules.projectFirst_apply transform _ transformSafe
                (auxiliaryValue, value, encode x)).symm
          simp only [fstEq] at eq
          exact eq))

/-- Law-level weighted SMCP3 move using the QBS density ratio as weight. -/
@[macro_inline] def smcp3WeightedRatioMoveAt {X : Core.Law.QSpace} {context : Ctx}
    (encode : Hom X (Types.environment context)) {count : Nat} [NeZero count]
    {firstGrade secondGrade forwardGrade : Grade} {current next auxiliary reverse : Ty}
    {first : Code context firstGrade current} {second : Code context secondGrade next}
    {forward : Code (current :: context) forwardGrade auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space current)}
    {secondReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space next)}
    {forwardReference : (Probability.QuasiBorel.Space.product (Types.space current) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space auxiliary)}
    {backwardReference : (Probability.QuasiBorel.Space.product (Types.space next) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space reverse)}
    (P : SMCP3.LawPremises encode first second forward backward firstReference secondReference
      forwardReference backwardReference)
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (forwardSampler : Core.Answer
      (Core.Law.churchLawSubject (current :: context) forwardGrade auxiliary)
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding current encode)
        auxiliary)
      forward)
    (preserves : P.Preserves transformSafe (fun _ _ => ENNReal.one))
    (support : P.Support transformSafe) :
    SMC.Population.Target.MoveAnswer encode count count first second :=
  let weight := SMCP3.smcp3WeightVal (SMCP3.smcp3ScalarVal P.firstDensity)
    (SMCP3.smcp3ScalarVal P.secondDensity) (SMCP3.smcp3ScalarVal P.forwardDensity)
    (SMCP3.smcp3ScalarVal P.backwardDensity) transform
  let weightSafe := SMCP3.smcp3WeightVal_safe (SMCP3.smcp3Scalar_safe P.firstDensity)
    (SMCP3.smcp3Scalar_safe P.secondDensity) (SMCP3.smcp3Scalar_safe P.forwardDensity)
    (SMCP3.smcp3Scalar_safe P.backwardDensity) transformSafe
  smcp3WeightedMoveAt encode P transformSafe forwardSampler (weight := weight) weightSafe
    (fun _ _ => ENNReal.one) preserves (fun x =>
      Measure.AE.mono (support x) fun value supported =>
        Measure.AE.mono supported fun auxiliaryValue supportedAt =>
          (SMCP3.smcp3WeightVal_balance (SMCP3.smcp3Scalar_safe P.firstDensity)
              (SMCP3.smcp3Scalar_safe P.secondDensity) (SMCP3.smcp3Scalar_safe P.forwardDensity)
              (SMCP3.smcp3Scalar_safe P.backwardDensity) transformSafe
              (auxiliaryValue, value, encode x) supportedAt).trans
            (ENNReal.one_mul _).symm)

/-- Law-level weighted SMCP3 move with a Jacobian at an arbitrary QBS encoding. -/
@[macro_inline] def smcp3WeightedJacobianMoveAt {X : Core.Law.QSpace} {context : Ctx}
    (encode : Hom X (Types.environment context)) {count : Nat} [NeZero count]
    {firstGrade secondGrade forwardGrade : Grade} {current next auxiliary reverse : Ty}
    {first : Code context firstGrade current} {second : Code context secondGrade next}
    {forward : Code (current :: context) forwardGrade auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space current)}
    {secondReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space next)}
    {forwardReference : (Probability.QuasiBorel.Space.product (Types.space current) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space auxiliary)}
    {backwardReference : (Probability.QuasiBorel.Space.product (Types.space next) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space reverse)}
    (P : SMCP3.LawPremises encode first second forward backward firstReference secondReference
      forwardReference backwardReference)
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (forwardSampler : Core.Answer
      (Core.Law.churchLawSubject (current :: context) forwardGrade auxiliary)
      (Exact.Law.weightedSamplerAt (Weighted.Law.extendEncoding current encode)
        auxiliary)
      forward)
    {jacobian : (context, current, auxiliary) ⊢ ℝ≥0}
    (jacobianSafe : Ch.Meaning.Safe jacobian Probability.Measure.Set.univ)
    (preserves : P.Preserves transformSafe fun x pair =>
      .finite (meaning jacobian jacobianSafe (pair.2, pair.1, encode x)))
    (support : P.Support transformSafe) :
    SMC.Population.Target.MoveAnswer encode count count first second :=
  let weight := SMCP3.smcp3JacobianWeightVal (SMCP3.smcp3ScalarVal P.firstDensity)
    (SMCP3.smcp3ScalarVal P.secondDensity) (SMCP3.smcp3ScalarVal P.forwardDensity)
    (SMCP3.smcp3ScalarVal P.backwardDensity) transform jacobian
  let weightSafe := SMCP3.smcp3JacobianWeightVal_safe (SMCP3.smcp3Scalar_safe P.firstDensity)
    (SMCP3.smcp3Scalar_safe P.secondDensity) (SMCP3.smcp3Scalar_safe P.forwardDensity)
    (SMCP3.smcp3Scalar_safe P.backwardDensity) transformSafe jacobianSafe
  smcp3WeightedMoveAt encode P transformSafe forwardSampler (weight := weight) weightSafe
    (fun x pair => .finite (meaning jacobian jacobianSafe (pair.2, pair.1, encode x)))
    preserves (fun x =>
      Measure.AE.mono (support x) fun value supported =>
        Measure.AE.mono supported fun auxiliaryValue supportedAt =>
          SMCP3.smcp3JacobianWeightVal_balance (SMCP3.smcp3Scalar_safe P.firstDensity)
            (SMCP3.smcp3Scalar_safe P.secondDensity) (SMCP3.smcp3Scalar_safe P.forwardDensity)
            (SMCP3.smcp3Scalar_safe P.backwardDensity) transformSafe jacobianSafe
            (auxiliaryValue, value, encode x)
            fun zero => by rw [supportedAt zero]; exact NNReal.mul_zero _)

end LawWeighted

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {current next auxiliary reverse : Ty} {currentType : FirstOrder current}
  {nextType : FirstOrder next} {auxiliaryType : FirstOrder auxiliary}
  {reverseType : FirstOrder reverse} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode} {count : Nat} [NeZero count]
  {first : context ⊢ Measure current} {second : context ⊢ Measure next}
  {forward : (context, current) ⊢ Measure auxiliary} {backward : (context, next) ⊢ Prob reverse}
  {firstReference : Kernel source currentType.space} {secondReference : Kernel source nextType.space}
  {forwardReference : Kernel (Space.product source currentType.space) auxiliaryType.space}
  {backwardReference : Kernel (Space.product source nextType.space) reverseType.space}

@[macro_inline, trust_claim] def smcp3WeightedMove
    (P : Premises measurable first second forward backward firstReference secondReference
      forwardReference backwardReference)
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (forwardSampler : Core.Answer
      (Core.Law.churchLawSubject (current :: context) .sfin auxiliary)
      (Exact.Law.weightedSamplerAt
        (Exact.Encoded.lawEncoding (Templates.extendEncode_measurable currentType measurable))
        auxiliary)
      forward)
    (weight : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (jacobian : α → current.denote base × auxiliary.denote base → ENNReal)
    (preserves : P.Preserves transform jacobian)
    (balance : P.Balance transform weight jacobian) :
    Templates.MoveAnswer source environment encode measurable count first second :=
  let stepProgram := Weighted.Estimators.Step.smcStepCode forwardSampler.exhibit (ch% pure weight.value)
    (ch% transform.value.1)
  have stepLaw : ∃ reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons currentType environment) (.product nextType (.real .nonneg))
      stepProgram,
    ∀ parameter,
      (P.firstMeaning.kernel (encode parameter)).bind
          (barycenterKernel (sectionAt reading.kernel (encode parameter))) =
        P.secondMeaning.kernel (encode parameter) := by
    obtain ⟨forwardI, _, weighted, ⟨drawMeaning, realized⟩⟩ :=
      Weighted.Law.view auxiliaryType forwardSampler
    subst realized
    have raw := Weighted.Estimators.Step.smcStepCode_law (environment := environment)
      (currentType := currentType) (auxType := auxiliaryType) (nextType := nextType)
      (first := fun parameter => P.firstMeaning.kernel (encode parameter))
      (second := fun parameter => P.secondMeaning.kernel (encode parameter))
      (Meaning.Rewrite.LawRefines.refl _).kernelRefines
      ⟨drawMeaning,
        Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret weight.evidence.pure, _,
        ValueMeasurable.fst (leftType := nextType) (rightType := reverseType)
          transform.evidence.measurable,
        fun parameter value auxiliaryValue =>
          ENNReal.finite ((weight.eval (auxiliaryValue, value, encode parameter))),
        fun parameter value =>
          Weighted.Estimators.Step.value_unbiased_reading (FirstOrderContext.cons currentType environment)
            auxiliaryType weight (value, encode parameter),
        fun parameter function functionMeasurable => by
          have replace : ∀ value,
              barycenter ((drawMeaning.kernel) (value, encode parameter)) =
                P.forwardMeaning.kernel (value, encode parameter) := by
            intro value
            have proper := (weighted (parameter, value)).change
            rw [Kernel.precomp_apply, Kernel.precomp_apply,
              Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_congr forwardI P.forwardMeaning
                rfl] at proper
            exact proper
          simp only [replace]
          simpa only [phrase_eval, sectionAt_apply, ChurchValue.eval,
            Kernel.precomp_apply] using smcp3_density_lintegral P transform weight jacobian preserves
            balance parameter function functionMeasurable⟩
    exact raw
  Templates.propagate (encoding := ⟨encode, measurable⟩) (count := count)
    stepProgram P.firstMeaning.safe P.secondMeaning.safe
    ⟨stepLaw.choose.safe,
      Templates.barycenter_stepBarycenter (encoding := ⟨encode, measurable⟩)
        currentType nextType stepLaw.choose P.firstMeaning P.secondMeaning stepLaw.choose_spec⟩

@[macro_inline] def smcp3WeightedRatioMove
    (P : Premises measurable first second forward backward firstReference secondReference
      forwardReference backwardReference)
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (forwardSampler : Core.Answer
      (Core.Law.churchLawSubject (current :: context) .sfin auxiliary)
      (Exact.Law.weightedSamplerAt
        (Exact.Encoded.lawEncoding (Templates.extendEncode_measurable currentType measurable))
        auxiliary)
      forward)
    (preserves : ∀ parameter function,
      ENNRealMeasurable (Space.product nextType.space reverseType.space) function →
        lintegral (firstReference parameter) (fun value =>
            lintegral (forwardReference (parameter, value)) (fun auxiliaryValue =>
              function (transform.eval (auxiliaryValue, value, encode parameter)))) =
          lintegral (secondReference parameter) (fun nextValue =>
            lintegral (backwardReference (parameter, nextValue))
              (fun reverseValue => function (nextValue, reverseValue))))
    (support : P.Support transform) :
    Templates.MoveAnswer source environment encode measurable count first second :=
  let weight := smcp3Weight environment currentType nextType auxiliaryType reverseType
    P.firstDensity.exhibit P.secondDensity.exhibit P.forwardDensity.exhibit
    P.backwardDensity.exhibit transform
  smcp3WeightedMove P transform forwardSampler weight (fun _ _ => ENNReal.one)
    (fun parameter function functionMeasurable => by
      rw [← preserves parameter function functionMeasurable]
      exact lintegral_congr _ fun _ => lintegral_congr _ fun _ => ENNReal.one_mul _)
    (fun parameter =>
      Measure.AE.mono (support parameter) fun value supported =>
        Measure.AE.mono supported fun auxiliaryValue supportedAt =>
          (smcp3Weight_balance environment currentType nextType auxiliaryType reverseType
              P.firstDensity.exhibit P.secondDensity.exhibit P.forwardDensity.exhibit
              P.backwardDensity.exhibit transform auxiliaryValue value (encode parameter)
              supportedAt).trans
            (ENNReal.one_mul _).symm)

@[macro_inline] def smcp3WeightedJacobianMove
    (P : Premises measurable first second forward backward firstReference secondReference
      forwardReference backwardReference)
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (forwardSampler : Core.Answer
      (Core.Law.churchLawSubject (current :: context) .sfin auxiliary)
      (Exact.Law.weightedSamplerAt
        (Exact.Encoded.lawEncoding (Templates.extendEncode_measurable currentType measurable))
        auxiliary)
      forward)
    (jacobian : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (preserves : P.Preserves transform fun parameter pair =>
      .finite (jacobian.eval (pair.2, pair.1, encode parameter)))
    (support : ∀ parameter,
      (firstReference parameter).AE fun value =>
        (forwardReference (parameter, value)).AE fun auxiliaryValue =>
          NNReal.mul (P.firstDensity.exhibit.eval (value, encode parameter))
                (P.forwardDensity.exhibit.eval (auxiliaryValue, value, encode parameter)) =
              NNReal.zero →
            NNReal.mul (jacobian.eval (auxiliaryValue, value, encode parameter))
                (NNReal.mul
                  (P.secondDensity.exhibit.eval
                    ((transform.eval (auxiliaryValue, value, encode parameter)).1,
                      encode parameter))
                  (P.backwardDensity.exhibit.eval
                    ((transform.eval (auxiliaryValue, value, encode parameter)).2,
                      (transform.eval (auxiliaryValue, value, encode parameter)).1,
                      encode parameter))) = NNReal.zero) :
    Templates.MoveAnswer source environment encode measurable count first second :=
  let weight := smcp3JacobianWeight environment currentType nextType auxiliaryType reverseType
    P.firstDensity.exhibit P.secondDensity.exhibit P.forwardDensity.exhibit
    P.backwardDensity.exhibit transform jacobian
  smcp3WeightedMove P transform forwardSampler weight
    (fun parameter pair => .finite (jacobian.eval (pair.2, pair.1, encode parameter))) preserves
    (fun parameter =>
      Measure.AE.mono (support parameter) fun value supported =>
        Measure.AE.mono supported fun auxiliaryValue supportedAt =>
          smcp3JacobianWeight_balance environment currentType nextType auxiliaryType reverseType
            P.firstDensity.exhibit P.secondDensity.exhibit P.forwardDensity.exhibit
            P.backwardDensity.exhibit transform jacobian auxiliaryValue value (encode parameter)
            supportedAt)

end RePPL.Inference.SMC.SMCP3.Weighted
