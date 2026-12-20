module

public import RePPL.Inference.Density.Request
public import RePPL.Inference.Density.Code
public import RePPL.Inference.Density.Reference
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Weighted.Estimators.Support
public import RePPL.Ch.Meaning.Safe.WeightQuotient
public import Probability.Measure.Integral.Density.AlmostEverywhere
public import Probability.Measure.Integral.Density.Support
public import Probability.Measure.Integral.Density.Ratio
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimators.Ratio

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Measurable.WeightQuotient Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Density.Request Exact.Plan Probability.Measure Probability.Real
open Probability.Real.Construction
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

@[trust_claim] def densityValueQuotient {environment : FirstOrderContext context}
    (numerator denominator : ChurchValue environment (.real .nonneg)) :
    ChurchValue environment (.real .nonneg) where
  value := Code.weightQuotient numerator.value Renaming.id denominator.value
  evidence :=
    ⟨Code.weightQuotient_pure numerator.evidence.pure denominator.evidence.pure,
      weightQuotient_measurable numerator.evidence.measurable Renaming.id
        denominator.evidence.measurable⟩

@[trust_claim] theorem densityValueQuotient_eval {environment : FirstOrderContext context}
    (numerator denominator : ChurchValue environment (.real .nonneg)) (input : Env base context) :
    (densityValueQuotient numerator denominator).eval input =
      NNReal.ofReal (Dedekind.div (numerator.eval input).val (denominator.eval input).val) := by
  simpa only [ChurchValue.eval, densityValueQuotient,
    Renaming.eval_id] using Code.weightQuotient_eval numerator.value Renaming.id denominator.value
    (Code.weightQuotient_pure numerator.evidence.pure denominator.evidence.pure)
    numerator.evidence.pure denominator.evidence.pure input

@[trust_claim] theorem densityValue_nonzero_ae {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {grade : Grade}
    {program : Code context grade ty} {reference : Kernel source result.space}
    (density : ChurchDensityAnswer source environment result encode measurable grade program
      reference)
    (parameter : α) :
    (familyView source environment result encode measurable density.target parameter).AE
      (fun point => density.witness parameter point ≠ ENNReal.zero) := by
  obtain ⟨jointMeasurable, isDensity⟩ := density.satisfaction
  have slice := Kernel.jointly_measurable_slice jointMeasurable parameter
  have vanishing := slice.eq_set (ENNRealMeasurable.constant result.space ENNReal.zero)
  have null : (familyView source environment result encode measurable density.target parameter)
        (fun point => density.witness parameter point = ENNReal.zero) = ENNReal.zero := by
    rw [isDensity parameter]
    apply (Measure.withDensity_apply_eq_zero_iff slice vanishing).mpr
    apply (reference parameter).null_empty.mono
    intro point member
    exact member.2 member.1
  apply Measure.NullSet.mono null
  intro point failure
  exact Classical.byContradiction fun nonzero => failure nonzero

@[trust_claim] theorem densityValueSupport {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {targetGrade proposalGrade : Grade}
    {model : Code context targetGrade ty} {proposal : Code context proposalGrade ty}
    {reference : Kernel source result.space}
    (targetDensity : ChurchDensityAnswer source environment result encode measurable targetGrade
      model reference)
    (proposalDensity : ChurchDensityAnswer source environment result encode measurable proposalGrade
      proposal reference)
    (covers : ∀ parameter point,
      proposalDensity.witness parameter point = ENNReal.zero →
        targetDensity.witness parameter point = ENNReal.zero)
    (parameter : α) :
    Measure.AbsolutelyContinuous
      (familyView source environment result encode measurable targetDensity.target parameter)
      (familyView source environment result encode measurable proposalDensity.target parameter) :=
  Measure.absolutelyContinuous_of_density_support
    (Kernel.jointly_measurable_slice targetDensity.satisfaction.1 parameter)
    (Kernel.jointly_measurable_slice proposalDensity.satisfaction.1 parameter)
    (targetDensity.satisfaction.2 parameter) (proposalDensity.satisfaction.2 parameter)
    (Measure.ae_of_forall fun point targetNonzero proposalZero =>
      targetNonzero (covers parameter point proposalZero))

@[trust_claim] noncomputable def ratioDensityValue {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode} {targetGrade proposalGrade : Grade}
    {model : Code context targetGrade ty} {proposal : Code context proposalGrade ty}
    {reference : Kernel source result.space}
    (targetDensity : ChurchDensityAnswer source environment result encode measurable targetGrade
      model reference)
    (proposalDensity : ChurchDensityAnswer source environment result encode measurable proposalGrade
      proposal reference)
    (support : ∀ parameter,
      Measure.AbsolutelyContinuous
        (familyView source environment result encode measurable targetDensity.target parameter)
        (familyView source environment result encode measurable proposalDensity.target parameter)) :
    ChurchDensityAnswer source environment result encode measurable targetGrade model
      (familyView source environment result encode measurable proposalDensity.target) where
  exhibit := densityValueQuotient targetDensity.exhibit proposalDensity.exhibit
  holds := by
    let targetDerivative : Kernel.RadonNikodymDerivative
        (familyView source environment result encode measurable targetDensity.target) reference :=
      ⟨targetDensity.witness, targetDensity.satisfaction.1, targetDensity.satisfaction.2⟩
    let proposalDerivative : Kernel.RadonNikodymDerivative
        (familyView source environment result encode measurable proposalDensity.target) reference :=
      ⟨proposalDensity.witness, proposalDensity.satisfaction.1, proposalDensity.satisfaction.2⟩
    have targetFinite : ∀ parameter point,
        ENNReal.Finite (targetDerivative.density parameter point) := by
      intro parameter point
      change ENNReal.Finite (targetDensity.witness parameter point)
      rw [← targetDensity.realization parameter point]
      exact True.intro
    have proposalFinite : ∀ parameter point,
        ENNReal.Finite (proposalDerivative.density parameter point) := by
      intro parameter point
      change ENNReal.Finite (proposalDensity.witness parameter point)
      rw [← proposalDensity.realization parameter point]
      exact True.intro
    let derivative := derivativeSupportedQuotient targetDerivative proposalDerivative targetFinite
      proposalFinite (fun parameter =>
        Measure.AbsolutelyContinuous.ae (support parameter)
          (densityValue_nonzero_ae proposalDensity parameter))
    refine ⟨targetDensity.target, derivative.density, targetDensity.denotation,
      ⟨derivative.density_measurable, derivative.reconstruct⟩, ?_⟩
    intro parameter point
    change ENNReal.finite ((densityValueQuotient targetDensity.exhibit
      proposalDensity.exhibit).eval (point, encode parameter)) = _
    rw [densityValueQuotient_eval]
    change ENNReal.ofReal _ = ENNReal.ofReal (Dedekind.div
      (targetDensity.witness parameter point).toReal
      (proposalDensity.witness parameter point).toReal)
    rw [← targetDensity.realization parameter point, ← proposalDensity.realization parameter point]
    rfl

@[trust_claim] noncomputable def proposalRatio {environment : FirstOrderContext context}
    {result : FirstOrder ty} {encoding : Exact.Encoded.Encoding source environment}
    {grade : Grade} {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    (proposalInterpretation : Meaning.Safe proposal Set.univ)
    (reference : Kernel source result.space := by stock_reference)
    (targetDensity : Exact.Encoded.ChurchDensityAnswer source environment result grade model
      reference encoding)
    (proposalDensity : Exact.Encoded.ChurchDensityAnswer source environment result .prob proposal
      reference encoding)
    (support : Weighted.Estimators.Support.Programs model proposal) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result grade model
      ((⟨proposalInterpretation⟩ : FirstOrderInterpretation environment result
          proposal).kernel.precomp encoding.encode encoding.measurable)
      encoding :=
  Density.Code.densityCodeOfValue (Density.Reference.densityValueOfReferenceEq
    (ratioDensityValue targetDensity proposalDensity fun parameter => by
      rw [law_target_reading_apply targetDensity (law_meaning targetDensity),
        law_target_reading_apply proposalDensity (law_meaning proposalDensity)]
      exact support.read environment result _ _ (encoding.encode parameter))
    (law_target_reading proposalDensity ⟨proposalInterpretation⟩).symm)

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

@[trust_claim] theorem weightQuotient_safe {sourceCtx targetCtx : Ctx}
    {numerator : Val sourceCtx (.real .nonneg)} {place : Renaming sourceCtx targetCtx}
    {denominator : Val targetCtx (.real .nonneg)}
    (numSafe : Safe numerator Measure.Set.univ) (denSafe : Safe denominator Measure.Set.univ) :
    Safe (Code.weightQuotient numerator place denominator) Measure.Set.univ :=
  Safe.WeightQuotient.safe numSafe denSafe

@[trust_claim] theorem weightQuotient_meaning {sourceCtx targetCtx : Ctx}
    (numerator : Val sourceCtx (.real .nonneg)) (place : Renaming sourceCtx targetCtx)
    (denominator : Val targetCtx (.real .nonneg))
    (safe : Safe (Code.weightQuotient numerator place denominator) Measure.Set.univ)
    (numSafe : Safe numerator Measure.Set.univ) (denSafe : Safe denominator Measure.Set.univ)
    (input : (environment targetCtx).Carrier) (sourceInput : (environment sourceCtx).Carrier)
    (agree : ∀ {argTy : Ty} (boundVar : Var sourceCtx argTy),
      lookup (place boundVar) input = lookup boundVar sourceInput) :
    meaning (Code.weightQuotient numerator place denominator) safe input =
      NNReal.div (meaning numerator numSafe sourceInput) (meaning denominator denSafe input) :=
  Safe.WeightQuotient.meaning_div numerator place denominator safe numSafe denSafe input sourceInput agree

@[trust_claim] def scalarQuotient {ctx : Ctx}
    (numerator denominator : Exact.Law.Continuous.Law.Scalar ctx) :
    Exact.Law.Continuous.Law.Scalar ctx where
  value := Code.weightQuotient numerator.value Renaming.id denominator.value
  executable := Code.weightQuotient_pure numerator.executable denominator.executable

@[trust_claim] theorem scalarQuotient_eval {ctx : Ctx}
    (numerator denominator : Exact.Law.Continuous.Law.Scalar ctx)
    (input : (environment ctx).Carrier) :
    (scalarQuotient numerator denominator).eval input =
      NNReal.div (numerator.eval input) (denominator.eval input) :=
  weightQuotient_meaning numerator.value Renaming.id denominator.value
    (scalarQuotient numerator denominator).safe numerator.safe denominator.safe input input
    fun _ => rfl

@[trust_claim] theorem finite_densityRatio_eq_div {β : Type} (p q : β → NNReal) (value : β) :
    Measure.densityRatio (fun point => ENNReal.finite (p point))
      (fun point => ENNReal.finite (q point)) value = NNReal.div (p value) (q value) := by
  classical
  unfold Measure.densityRatio
  by_cases vanishing : q value = NNReal.zero
  · have zeroFinite : ENNReal.finite (q value) = ENNReal.zero := by
      rw [vanishing]
      rfl
    rw [ite_eq_left zeroFinite]
    symm
    apply NNReal.ext
    rw [NNReal.toReal_div, vanishing, NNReal.toReal_zero, Dedekind.div_zero]
  · have nonzero : ENNReal.finite (q value) ≠ ENNReal.zero := fun equal =>
      vanishing (ENNReal.finite.inj equal)
    rw [ite_eq_right nonzero]

@[trust_claim] theorem support_null_law {β : Type} {measSpace : Measure.Space β}
    {target proposal base : Measure measSpace} {targetDensity proposalDensity : β → ENNReal}
    (targetMeasurable : ENNRealMeasurable measSpace targetDensity)
    (proposalMeasurable : ENNRealMeasurable measSpace proposalDensity)
    (targetIsDensity : Measure.IsDensity target base targetDensity)
    (proposalIsDensity : Measure.IsDensity proposal base proposalDensity)
    (continuous : Measure.AbsolutelyContinuous target proposal) :
    base (fun value => proposalDensity value = ENNReal.zero ∧ targetDensity value ≠ ENNReal.zero) =
      ENNReal.zero := by
  have vanishing : measSpace.Measurable (fun value => proposalDensity value = ENNReal.zero) :=
    proposalMeasurable.eq_set (ENNRealMeasurable.constant measSpace ENNReal.zero)
  have proposalNull : proposal (fun value => proposalDensity value = ENNReal.zero) =
      ENNReal.zero := by
    rw [proposalIsDensity.eq_withDensity, Measure.withDensity_apply _ _ vanishing]
    exact lintegral_eq_zero_of_ae_zero
      ((Measure.ae_restrict_mem base vanishing).mono fun _ member => member)
  have targetNull := continuous vanishing proposalNull
  rw [targetIsDensity.eq_withDensity, Measure.withDensity_apply _ _ vanishing] at targetNull
  have restricted :=
    Measure.AE.of_restrict (ae_zero_of_lintegral_eq_zero targetMeasurable targetNull)
  exact Measure.NullSet.mono restricted fun {_} member implied => member.2 (implied member.1)

@[macro_inline, trust_claim] def ratioDensityAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {targetGrade proposalGrade : Grade}
    {model : Code context targetGrade ty} {proposal : Code context proposalGrade ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (targetDensity : Core.Law.LawAnswer (Density.Law.densityAt encode ty reference) model)
    (proposalDensity : Core.Law.LawAnswer (Density.Law.densityAt encode ty reference) proposal)
    (proposalFinite : ∀ x, (proposalDensity.target (encode x)).val Measure.Set.univ ≠ ENNReal.top)
    (support : ∀ x,
      Measure.AbsolutelyContinuous (targetDensity.target (encode x)).val
        (proposalDensity.target (encode x)).val) :
    Core.Law.LawAnswer (Density.Law.densityAt encode ty fun x => proposalDensity.target (encode x))
      model where
  exhibit := scalarQuotient targetDensity.exhibit proposalDensity.exhibit
  holds := by
    let targetScalar : Exact.Law.Continuous.Law.Scalar (ty :: context) := targetDensity.exhibit
    let proposalScalar : Exact.Law.Continuous.Law.Scalar (ty :: context) := proposalDensity.exhibit
    let quotScalar := scalarQuotient targetScalar proposalScalar
    let targetW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      targetDensity.witness
    let proposalW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      proposalDensity.witness
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp finiteWeight
        (Hom.comp quotScalar.eval (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode))
    refine ⟨targetDensity.target, witness, targetDensity.denotation, fun x => ?_, fun _ _ => rfl⟩
    apply SFinite.Law.ext
    rw [SFinite.weight_val]
    let tW : (space ty).Carrier → NNReal := fun y => targetScalar.eval (y, encode x)
    let pW : (space ty).Carrier → NNReal := fun y => proposalScalar.eval (y, encode x)
    have hTargetW : (fun y => Density.Law.sectionWeight targetW x y) =
        fun y => ENNReal.finite (tW y) :=
      funext fun y => (targetDensity.realization x y).symm
    have hProposalW : (fun y => Density.Law.sectionWeight proposalW x y) =
        fun y => ENNReal.finite (pW y) :=
      funext fun y => (proposalDensity.realization x y).symm
    have hTargetMeas : ENNRealMeasurable (space ty).toMeasurable (fun y => ENNReal.finite (tW y)) :=
      hTargetW ▸ SFinite.weight_measurable (Density.Law.sectionWeight targetW x)
    have hProposalMeas : ENNRealMeasurable (space ty).toMeasurable (fun y => ENNReal.finite (pW y)) :=
      hProposalW ▸ SFinite.weight_measurable (Density.Law.sectionWeight proposalW x)
    have hTargetDens : Measure.IsDensity (targetDensity.target (encode x)).val (reference x).val
        (fun y => ENNReal.finite (tW y)) := by
      change (targetDensity.target (encode x)).val = _
      rw [← hTargetW]
      erw [targetDensity.satisfaction x, SFinite.weight_val]
    have hProposalDens : Measure.IsDensity (proposalDensity.target (encode x)).val (reference x).val
        (fun y => ENNReal.finite (pW y)) := by
      change (proposalDensity.target (encode x)).val = _
      rw [← hProposalW]
      erw [proposalDensity.satisfaction x, SFinite.weight_val]
    have hRatio := Measure.isDensity_densityRatio hTargetMeas hProposalMeas hTargetDens
      hProposalDens (proposalFinite x) (fun _ top => nomatch top)
      (support_null_law hTargetMeas hProposalMeas hTargetDens hProposalDens (support x))
    have hSec : (fun y => Density.Law.sectionWeight witness x y) =
        fun y => ENNReal.finite (Measure.densityRatio
          (fun point => ENNReal.finite (tW point))
          (fun point => ENNReal.finite (pW point)) y) := by
      funext y
      change ENNReal.finite ((scalarQuotient targetScalar proposalScalar).eval (y, encode x)) = _
      rw [scalarQuotient_eval targetScalar proposalScalar, finite_densityRatio_eq_div]
    change (targetDensity.target (encode x)).val =
      (proposalDensity.target (encode x)).val.withDensity (fun y => Density.Law.sectionWeight witness x y)
    rw [hSec]
    exact hRatio

@[macro_inline, trust_claim] def proposalRatioAt {X : Core.Law.QSpace}
    {encode : Hom X (environment context)} {grade : Grade}
    {model : Code context grade ty} {proposal : context ⊢ Prob ty}
    (proposalSafe : Safe proposal Measure.Set.univ)
    {reference : X.Carrier → SFinite.Law (space ty)}
    (targetDensity : Core.Law.LawAnswer (Density.Law.densityAt encode ty reference) model)
    (proposalDensity : Core.Law.LawAnswer (Density.Law.densityAt encode ty reference) proposal)
    (support : Support.ProgramsAt model proposal) :
    Core.Law.LawAnswer
      (Density.Law.densityCodeAt encode ty fun x =>
        Laws.embed .prob (space ty) (meaning proposal proposalSafe (encode x)))
      model := by
  have hProposalDen : proposalDensity.target =
      Hom.comp (Laws.embed .prob (space ty)) (meaning proposal proposalSafe) :=
    (Core.Law.churchLawSubject context .prob ty).functional proposalDensity.denotation
      (Core.Law.lawDenotation proposal proposalSafe)
  have hTargetEq : ∀ x,
      ∃ targetSafe : Safe model Measure.Set.univ,
        targetDensity.target (encode x) =
          Laws.embed grade (space ty) (meaning model targetSafe (encode x)) := by
    obtain ⟨targetSafe, hTargetDen⟩ :=
      (Core.Law.sem_churchLaw_iff model targetDensity.target).mp targetDensity.denotation
    intro x
    exact ⟨targetSafe, congrArg (fun f => f (encode x)) hTargetDen⟩
  refine Density.Law.scalarToCode
    (Density.Law.congrRef (fun x => congrArg (fun f => f (encode x)) hProposalDen)
      (ratioDensityAt targetDensity proposalDensity (fun x => ?_) (fun x => ?_)))
  · rw [congrArg (fun f => f (encode x)) hProposalDen]
    change (meaning proposal proposalSafe (encode x)).val.val Measure.Set.univ ≠ ENNReal.top
    rw [(meaning proposal proposalSafe (encode x)).val.property.univ_eq_one]
    exact fun top => nomatch top
  · obtain ⟨targetSafe, hT⟩ := hTargetEq x
    rw [hT, congrArg (fun f => f (encode x)) hProposalDen]
    exact support.read targetSafe proposalSafe (encode x)

end LawQBS

end RePPL.Inference.Weighted.Estimators.Ratio
