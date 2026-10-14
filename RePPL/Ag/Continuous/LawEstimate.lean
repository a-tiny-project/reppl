import RePPL.Ch.HigherOrder.Estimation.Mass
import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Ag.Continuous.Law
import RePPL.Ag.Continuous.Estimate
import Trust.Claim

set_option autoImplicit false

/-! Probability Church delivery for mass estimates. The request is the existing
continuous density estimate against Dirac on Unit, pulled back through discard.
Its correctness is exactly the higher-order mass contract. Answers retain the
original source, the delivered code and the consumed-premise ledger. -/

namespace RePPL.Ag.Continuous.Law

open Problib Problib.QuasiBorel Problib.Real Ch.HigherOrder.Estimation

variable {X Y : QSpace} {Γ : Ch.Ctx} {g : Ch.Grade} {τ : Ch.Ty}

/-- Read the probability family through toKernel and the finite weight carrier. -/
@[trust_claim] noncomputable def estimateKernel
    (e : Hom X (Probability.object (Ch.HigherOrder.space .nnreal))) :
    Measure.Kernel X.toMeasurable Inference.weightSpace :=
  (SFinite.toKernel (Hom.comp (SFinite.ofProbabilityHom _) e)).map
    (Ch.HigherOrder.toAtomic .nnreal) (Ch.HigherOrder.toAtomic_measurable .nnreal)

@[trust_claim] theorem estimateKernel_probability
    (e : Hom X (Probability.object (Ch.HigherOrder.space .nnreal))) (x : X.Carrier) :
    Measure.Measure.IsProbability (estimateKernel e x) :=
  (e x).val.property.map (Ch.HigherOrder.toAtomic .nnreal)
    (Ch.HigherOrder.toAtomic_measurable .nnreal)

private theorem estimateKernel_mean
    (e : Hom X (Probability.object (Ch.HigherOrder.space .nnreal))) (x : X.Carrier) :
    Measure.lintegral (estimateKernel e x) ENNReal.finite =
      Measure.lintegral (e x).val.val ENNReal.finite := by
  rw [estimateKernel, Measure.Kernel.map_apply,
    Measure.lintegral_map _ _ _ (Inference.finite_weight_measurable (Measure.MeasurableMap.identity Inference.weightSpace))]
  rfl

/-- Both readings are one contract; probability is already in e's carrier. -/
@[trust_claim] theorem estimatesMass_iff_unbiased (μ : LawFamily X Y)
    (e : Hom X (Probability.object (Ch.HigherOrder.space .nnreal))) :
    EstimatesMass μ e ↔ Inference.UnbiasedEstimate
      (fun x => SFinite.mass Y (μ x)) (estimateKernel e) :=
  ⟨fun correct => ⟨estimateKernel_probability e,
      fun x => (estimateKernel_mean e x).trans (correct x)⟩,
    fun unbiased x => (estimateKernel_mean e x).symm.trans (unbiased.mean_eq x)⟩

/-- Extend an estimate to the unique unit point, without another draw. -/
@[trust_claim] noncomputable def atUnit
    (k : Measure.Kernel X.toMeasurable Inference.weightSpace) :
    Measure.Kernel (Measure.Space.product X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable)
      Inference.weightSpace :=
  k.precomp Prod.fst (Measure.Space.first_measurable _ _)

/-- The continuous density-estimate request against the unit Dirac reference. -/
@[trust_claim] noncomputable def unitDensityEstimateRequest
    (delivery : Interface (Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable)
      Inference.weightSpace)) :
    Request (Measure.Kernel X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable) :=
  qualify (densityRequest (semanticValue (X.Carrier → Unit → ENNReal))
    (Measure.Kernel.const X.toMeasurable
      (Measure.Measure.dirac (Ch.HigherOrder.space .unit).toMeasurable ()))) delivery unbiasedDensity

/-- Named elaboration through discard, rather than a second request family. -/
@[trust_claim] noncomputable def massEstimateRequest
    (delivery : Interface (Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable)
      Inference.weightSpace)) : Request (LawFamily X Y) :=
  (unitDensityEstimateRequest delivery).pullback (fun μ => SFinite.toKernel (discardLaw μ))

variable {delivery : Interface (Measure.Kernel
  (Measure.Space.product X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable) Inference.weightSpace)}

@[trust_claim] theorem massEstimate_unbiased (delivery : Interface _)
    (μ : LawFamily X Y) (k : Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable)
      Inference.weightSpace) :
    Sat (massEstimateRequest delivery) μ k ↔
      Inference.UnbiasedEstimate (fun pair => SFinite.mass Y (μ pair.1)) k := by
  change (∃ d : X.Carrier → Unit → ENNReal,
    (Measure.ENNRealMeasurable
      (Measure.Space.product X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable)
      (fun pair => d pair.1 pair.2) ∧
      ∀ x, Measure.Measure.IsDensity (discardLaw μ x).val
        (Measure.Measure.dirac (Ch.HigherOrder.space .unit).toMeasurable ()) (d x)) ∧
    Inference.UnbiasedEstimate (fun pair => d pair.1 pair.2) k) ↔ _
  constructor
  · rintro ⟨d, ⟨_, density⟩, unbiased⟩
    exact ⟨unbiased.probability, fun pair => (unbiased.mean_eq pair).trans
      ((discard_density_iff μ pair.1 (d pair.1)).mp (density pair.1) pair.2)⟩
  · intro unbiased
    refine ⟨fun x _ => SFinite.mass Y (μ x), ⟨?_, ?_⟩, unbiased⟩
    · exact (SFinite.weight_measurable (Hom.comp (SFinite.mass Y) μ)).comp
        (Measure.Space.first_measurable _ _)
    · intro x
      exact (discard_density_iff μ x _).mpr (fun _ => rfl)

@[trust_claim] theorem massEstimate_sat (delivery : Interface _)
    (μ : LawFamily X Y) (e : Hom X (Probability.object (Ch.HigherOrder.space .nnreal))) :
    Sat (massEstimateRequest delivery) μ (atUnit (estimateKernel e)) ↔ EstimatesMass μ e := by
  rw [massEstimate_unbiased]
  constructor
  · intro unbiased
    exact (estimatesMass_iff_unbiased μ e).mpr
      ⟨estimateKernel_probability e, fun x => unbiased.mean_eq (x, ())⟩
  · intro correct
    have unbiased := (estimatesMass_iff_unbiased μ e).mp correct
    exact ⟨fun pair => unbiased.probability pair.1, fun pair => unbiased.mean_eq pair.1⟩

/-- Delivery retains raw Church code, with its probability interpretation in
realization evidence. Higher-order environments are allowed. -/
@[trust_claim] noncomputable def probabilityFamily
    (encode : Hom X (Ch.HigherOrder.environment Γ)) : Interface (Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable)
      Inference.weightSpace) where
  Exhibit := Ch.Code Γ .prob .nnreal
  realizes code k := ∃ h : Ch.HigherOrder.Interpretable code,
    atUnit (estimateKernel (Hom.comp (Ch.HigherOrder.interpret code h) encode)) = k

@[trust_claim] theorem probabilityFamily_probability
    {encode : Hom X (Ch.HigherOrder.environment Γ)} {code : Ch.Code Γ .prob .nnreal}
    {k : Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable)
      Inference.weightSpace} (realizes : Realizes (probabilityFamily encode) code k)
    (input : X.Carrier × Unit) : Measure.Measure.IsProbability (k input) := by
  obtain ⟨h, rfl⟩ := realizes
  exact estimateKernel_probability _ input.1

noncomputable abbrev MassEstimateAnswer
    (encode : Hom X (Ch.HigherOrder.environment Γ)) (p : Ch.Code Γ g τ)
    (delivery : Interface (Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.HigherOrder.space .unit).toMeasurable)
      Inference.weightSpace) := probabilityFamily encode) :=
  Answer (churchLawSubject Γ g τ)
    ((massEstimateRequest delivery).pullback (fun μ => Hom.comp μ encode)) p

variable {encode : Hom X (Ch.HigherOrder.environment Γ)} {p : Ch.Code Γ g τ}
  {e : Hom X (Probability.object (Ch.HigherOrder.space .nnreal))}

/-- Attach a certified estimate to the original source without changing its
exhibit or supplied ledger. The mathematical family lives only in the proof. -/
@[macro_inline, trust_claim] def massEstimateAnswer (h : Ch.HigherOrder.Interpretable p)
    (correct : EstimatesMass
      (Hom.comp (Hom.comp (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ))
        (Ch.HigherOrder.interpret p h)) encode) e)
    (implementation : Realizer delivery (atUnit (estimateKernel e))) (ledger : Ledger := .nil) :
    MassEstimateAnswer encode p delivery where
  exhibit := implementation.exhibit
  ledger := ledger
  holds := ⟨_, _, lawDenotation p h, (massEstimate_sat delivery _ e).mpr correct,
    implementation.realization⟩

@[trust_claim] theorem massEstimateAnswer_exhibit (h : Ch.HigherOrder.Interpretable p)
    (correct : EstimatesMass (Hom.comp (Hom.comp (Ch.HigherOrder.Laws.embed g _)
      (Ch.HigherOrder.interpret p h)) encode) e)
    (implementation : Realizer delivery (atUnit (estimateKernel e))) (ledger : Ledger) :
    (massEstimateAnswer h correct implementation ledger).exhibit = implementation.exhibit := rfl

@[trust_claim] theorem massEstimateAnswer_ledger (h : Ch.HigherOrder.Interpretable p)
    (correct : EstimatesMass (Hom.comp (Hom.comp (Ch.HigherOrder.Laws.embed g _)
      (Ch.HigherOrder.interpret p h)) encode) e)
    (implementation : Realizer delivery (atUnit (estimateKernel e))) (ledger : Ledger) :
    (massEstimateAnswer h correct implementation ledger).ledger = ledger := rfl

/-- Read the delivered kernel's mean at the source's canonical law. -/
@[trust_claim] theorem MassEstimateAnswer.unbiased
    (answer : MassEstimateAnswer encode p delivery) (h : Ch.HigherOrder.Interpretable p) :
    Inference.UnbiasedEstimate (fun pair => SFinite.mass (Ch.HigherOrder.space τ)
      (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ)
        (Ch.HigherOrder.interpret p h (encode pair.1)))) answer.witness := by
  have law := (massEstimate_unbiased delivery (Hom.comp answer.target encode)
    answer.witness).mp answer.satisfaction
  rw [answer.target_of (lawDenotation p h)] at law
  exact law

/-- The permanent first-order view specializes the mass contract. The kernel
reading is a pushforward, which preserves mass even for higher-order sources. -/
@[trust_claim] theorem MassEstimateAnswer.firstOrder
    (environment : Ch.Semantics.FirstOrderContext Γ) (result : Ch.Semantics.FirstOrder τ)
    (answer : MassEstimateAnswer encode p delivery) (h : Ch.HigherOrder.Interpretable p) :
    Inference.UnbiasedEstimate (fun pair =>
      Ch.HigherOrder.firstOrderKernel environment result
        (Hom.comp (Ch.HigherOrder.Laws.embed g _) (Ch.HigherOrder.interpret p h))
        (Ch.HigherOrder.toAtomicEnvironmentHom environment (encode pair.1)) Measure.Set.univ)
      answer.witness := by
  have unbiased := answer.unbiased h
  refine ⟨unbiased.probability, fun pair => ?_⟩
  have carried : Ch.HigherOrder.ofAtomicEnvironmentHom environment
      (Ch.HigherOrder.toAtomicEnvironmentHom environment (encode pair.1)) = encode pair.1 :=
    Ch.HigherOrder.ofAtomicEnvironment_toAtomicEnvironment environment (encode pair.1)
  rw [unbiased.mean_eq pair, Ch.HigherOrder.firstOrderKernel_apply,
    carried, Ch.HigherOrder.lawMeasure_eq]
  exact (Measure.Measure.map_apply
    (Ch.HigherOrder.Laws.embed g (Ch.HigherOrder.space τ)
      (Ch.HigherOrder.interpret p h (encode pair.1))).val
    (Ch.HigherOrder.toAtomic result) (Ch.HigherOrder.toAtomic_measurable result)
    (by exact result.space.univ)).symm

/-- Read an answered discarded source through the law subject's source map. -/
@[macro_inline, trust_claim] def ofUnitDensityAnswer (h : Ch.HigherOrder.Interpretable p)
    (answer : Answer (churchLawSubject Γ (Ch.Grade.join g .prob) .unit)
      ((unitDensityEstimateRequest delivery).pullback
        (fun ν => SFinite.toKernel (Hom.comp ν encode))) (discard p)) :
    MassEstimateAnswer encode p delivery :=
  Answer.pullback (S := churchLawSubject Γ g τ)
    (T := churchLawSubject Γ (Ch.Grade.join g .prob) .unit)
    discardLaw Ch.HigherOrder.Estimation.discard (fun μ denotes => by
      obtain ⟨hp, rfl⟩ := denotes
      exact ⟨discard_interpretable hp, (discard_law hp).symm⟩) (lawDenotation p h) answer

@[trust_claim] theorem ofUnitDensityAnswer_exhibit (h : Ch.HigherOrder.Interpretable p)
    (answer : Answer (churchLawSubject Γ (Ch.Grade.join g .prob) .unit)
      ((unitDensityEstimateRequest delivery).pullback
        (fun ν => SFinite.toKernel (Hom.comp ν encode))) (discard p)) :
    (ofUnitDensityAnswer h answer).exhibit = answer.exhibit := rfl

@[trust_claim] theorem ofUnitDensityAnswer_ledger (h : Ch.HigherOrder.Interpretable p)
    (answer : Answer (churchLawSubject Γ (Ch.Grade.join g .prob) .unit)
      ((unitDensityEstimateRequest delivery).pullback
        (fun ν => SFinite.toKernel (Hom.comp ν encode))) (discard p)) :
    (ofUnitDensityAnswer h answer).ledger = answer.ledger := rfl

/-- Exact finite delivery is the deterministic probability estimate, with the
same scalar code under return and the exact answer's consumed-premise ledger. -/
@[macro_inline, trust_claim] def IntegralAnswer.toMassEstimate
    (answer : IntegralAnswer encode p (fun _ => ENNReal.one)) (h : Ch.HigherOrder.Interpretable p) :
    MassEstimateAnswer encode p :=
  massEstimateAnswer h (estimatesMass_exact (Hom.comp answer.exhibit.eval encode)
    (answer.mass h)) ⟨Ch.Phrase.ret answer.exhibit.value,
      Ch.HigherOrder.Interpretable.of_pure (phrase := answer.exhibit.value)
        answer.exhibit.executable, rfl⟩ answer.ledger

@[trust_claim] theorem IntegralAnswer.toMassEstimate_code
    (answer : IntegralAnswer encode p (fun _ => ENNReal.one)) (h : Ch.HigherOrder.Interpretable p) :
    (answer.toMassEstimate h).exhibit = Ch.Phrase.ret answer.exhibit.value := rfl

@[trust_claim] theorem IntegralAnswer.toMassEstimate_ledger
    (answer : IntegralAnswer encode p (fun _ => ENNReal.one)) (h : Ch.HigherOrder.Interpretable p) :
    (answer.toMassEstimate h).ledger = answer.ledger := rfl

end RePPL.Ag.Continuous.Law
