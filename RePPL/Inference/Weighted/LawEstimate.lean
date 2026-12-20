module

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Weighted.Estimation.Mass
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Inference.Exact.Law
public import RePPL.Inference.Weighted.Estimate
meta import Trust.Claim
import RePPL.Inference.Core.Decompose.Descriptor
meta import RePPL.Inference.Core.Decompose.Descriptor

@[expose] public section

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

/-! Probability Church delivery for mass estimates. The request is the existing
continuous density estimate against Dirac on Unit, pulled back through discard.
Its correctness is exactly the higher-order mass contract. Answers retain the
original source and the delivered code.

A source's law is its global meaning at its safety on every environment. -/

namespace RePPL.Inference.Weighted.LawEstimate

open RePPL.Inference.Exact.Requests

open Probability Probability.QuasiBorel Probability.Real RePPL.Inference.Weighted.Estimation.Mass

variable {X Y : Core.Law.QSpace} {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade}
  {τ : Ch.Syntax.Type.Ty}

/-- Read the probability family through toKernel and the finite weight carrier. -/
@[trust_claim] noncomputable def estimateKernel
    (e : Hom X (Probability.object (Ch.Meaning.Space.Types.space (.real .nonneg)))) :
    Measure.Kernel X.toMeasurable nonnegativeBorel :=
  (SFinite.toKernel (Hom.comp (SFinite.ofProbabilityHom _) e)).map
    (fun value => (Ch.Meaning.Space.Comparison.toAtomic (.real .nonneg) value))
    ((Ch.Meaning.FirstOrder.Values.toAtomic_measurable (.real .nonneg)))

@[trust_claim] theorem estimateKernel_probability
    (e : Hom X (Probability.object (Ch.Meaning.Space.Types.space (.real .nonneg))))
    (x : X.Carrier) : Measure.Measure.IsProbability (estimateKernel e x) :=
  (e x).val.property.map (fun value => (Ch.Meaning.Space.Comparison.toAtomic (.real .nonneg) value))
    ((Ch.Meaning.FirstOrder.Values.toAtomic_measurable (.real .nonneg)))

private theorem estimateKernel_mean
    (e : Hom X (Probability.object (Ch.Meaning.Space.Types.space (.real .nonneg))))
    (x : X.Carrier) :
    Measure.lintegral (estimateKernel e x) ENNReal.finite =
      Measure.lintegral (e x).val.val ENNReal.finite := by
  change Measure.lintegral ((e x).val.val.map _
    (Ch.Meaning.FirstOrder.Values.toAtomic_measurable (.real .nonneg))) ENNReal.finite = _
  exact Measure.lintegral_map _ _ _
    (Inference.finite_weight_measurable (Measure.MeasurableMap.identity nonnegativeBorel))

/-- Both readings are one contract; probability is already in e's carrier. -/
@[trust_claim] theorem estimatesMass_iff_unbiased (μ : Core.Law.LawFamily X Y)
    (e : Hom X (Probability.object (Ch.Meaning.Space.Types.space (.real .nonneg)))) :
    EstimatesMass μ e ↔
      Inference.UnbiasedEstimate (fun x => SFinite.mass Y (μ x)) (estimateKernel e) :=
  ⟨fun correct =>
      ⟨estimateKernel_probability e, fun x => (estimateKernel_mean e x).trans (correct x)⟩,
    fun unbiased x => (estimateKernel_mean e x).symm.trans (unbiased.mean_eq x)⟩

/-- Extend an estimate to the unique unit point, without another draw. -/
@[trust_claim] noncomputable def atUnit (k : Measure.Kernel X.toMeasurable nonnegativeBorel) :
    Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable)
      nonnegativeBorel :=
  k.precomp Prod.fst (Measure.Space.first_measurable _ _)

/-- The continuous density-estimate request against the unit Dirac reference. -/
@[trust_claim, decompose_reading]
noncomputable def unitDensityEstimateRequest
    (delivery : Core.Request.Interface (Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable)
      nonnegativeBorel)) :
    Core.Request
      (Measure.Kernel X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable) :=
  Core.Guarantee.qualify
    (densityRequest (semanticValue (X.Carrier → Unit → ENNReal))
      (Measure.Kernel.const X.toMeasurable
        (Measure.Measure.dirac (Ch.Meaning.Space.Types.space .unit).toMeasurable ())))
    delivery Estimate.unbiasedDensity

/-- Named elaboration through discard, rather than a second request family. -/
@[trust_claim, decompose_reading]
noncomputable def massEstimateRequest
    (delivery : Core.Request.Interface (Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable)
      nonnegativeBorel)) : Core.Request (Core.Law.LawFamily X Y) :=
  (unitDensityEstimateRequest delivery).pullback (fun μ => SFinite.toKernel (discardLaw μ))

request_facts {
  key := ``massEstimateRequest
  category := some .qualified }

noncomputable def parameterView
    (encode : Hom X (Ch.Meaning.Space.Types.environment Γ))
    (law : Core.Law.LawFamily (Ch.Meaning.Space.Types.environment Γ) Y) : Core.Law.LawFamily X Y :=
  Hom.comp law encode

variable
  {delivery : Core.Request.Interface (Measure.Kernel
    (Measure.Space.product X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable)
    nonnegativeBorel)}

@[trust_claim] theorem massEstimate_unbiased (delivery : Core.Request.Interface _)
    (μ : Core.Law.LawFamily X Y)
    (k : Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable)
      nonnegativeBorel) :
    Core.Request.Sat (massEstimateRequest delivery) μ k ↔
      Inference.UnbiasedEstimate (fun pair => SFinite.mass Y (μ pair.1)) k := by
  change (∃ d : X.Carrier → Unit → ENNReal,
    (Measure.ENNRealMeasurable
      (Measure.Space.product X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable)
      (fun pair => d pair.1 pair.2) ∧
      ∀ x, Measure.Measure.IsDensity (discardLaw μ x).val
        (Measure.Measure.dirac (Ch.Meaning.Space.Types.space .unit).toMeasurable ()) (d x)) ∧
    Inference.UnbiasedEstimate (fun pair => d pair.1 pair.2) k) ↔ _
  constructor
  · rintro ⟨d, ⟨_, density⟩, unbiased⟩
    exact ⟨unbiased.probability,
      fun pair =>
        (unbiased.mean_eq pair).trans
          ((discard_density_iff μ pair.1 (d pair.1)).mp (density pair.1) pair.2)⟩
  · intro unbiased
    refine ⟨fun x _ => SFinite.mass Y (μ x), ⟨?_, ?_⟩, unbiased⟩
    · exact (SFinite.weight_measurable (Hom.comp (SFinite.mass Y) μ)).comp
        (Measure.Space.first_measurable _ _)
    · intro x
      exact (discard_density_iff μ x _).mpr (fun _ => rfl)

@[trust_claim] theorem massEstimate_sat (delivery : Core.Request.Interface _)
    (μ : Core.Law.LawFamily X Y)
    (e : Hom X (Probability.object (Ch.Meaning.Space.Types.space (.real .nonneg)))) :
    Core.Request.Sat (massEstimateRequest delivery) μ (atUnit (estimateKernel e)) ↔
      EstimatesMass μ e := by
  rw [massEstimate_unbiased]
  constructor
  · intro unbiased
    exact (estimatesMass_iff_unbiased μ e).mpr
      ⟨estimateKernel_probability e, fun x => unbiased.mean_eq (x, ())⟩
  · intro correct
    have unbiased := (estimatesMass_iff_unbiased μ e).mp correct
    exact ⟨fun pair => unbiased.probability pair.1, fun pair => unbiased.mean_eq pair.1⟩

/-- Delivery retains raw Church code, with its safety on every environment in
realization evidence. Higher-order environments are allowed. -/
@[trust_claim] noncomputable def probabilityFamily
    (encode : Hom X (Ch.Meaning.Space.Types.environment Γ)) :
    Core.Request.Interface (Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable)
      nonnegativeBorel) where
  Exhibit := Ch.Syntax.Core.Code Γ .prob (.real .nonneg)
  realizes code k :=
    ∃ safe : Ch.Meaning.Safe code Measure.Set.univ,
      atUnit (estimateKernel (Hom.comp (Ch.Meaning.Safe.Meaning.meaning code safe) encode)) = k

@[trust_claim] theorem probabilityFamily_probability
    {encode : Hom X (Ch.Meaning.Space.Types.environment Γ)}
    {code : Ch.Syntax.Core.Code Γ .prob (.real .nonneg)}
    {k : Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable)
      nonnegativeBorel}
    (realizes : Core.Request.Realizes (probabilityFamily encode) code k)
    (input : X.Carrier × Unit) : Measure.Measure.IsProbability (k input) := by
  obtain ⟨_, rfl⟩ := realizes
  exact estimateKernel_probability _ input.1

noncomputable abbrev MassEstimateAnswer (encode : Hom X (Ch.Meaning.Space.Types.environment Γ))
    (p : Ch.Syntax.Core.Code Γ g τ)
    (delivery : Core.Request.Interface (Measure.Kernel
      (Measure.Space.product X.toMeasurable (Ch.Meaning.Space.Types.space .unit).toMeasurable)
      nonnegativeBorel) := probabilityFamily encode) :=
  Core.Law.LawAnswer
    ((massEstimateRequest delivery).pullback (parameterView encode)) p

variable {encode : Hom X (Ch.Meaning.Space.Types.environment Γ)} {p : Ch.Syntax.Core.Code Γ g τ}
  {e : Hom X (Probability.object (Ch.Meaning.Space.Types.space (.real .nonneg)))}

/-- Attach a certified estimate to the original source without changing its
exhibit. The mathematical family lives only in the proof. -/
@[macro_inline, trust_claim] def massEstimateAnswer (safe : Ch.Meaning.Safe p Measure.Set.univ)
    (correct : EstimatesMass
      (Hom.comp
        (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ))
          (Ch.Meaning.Safe.Meaning.meaning p safe))
        encode)
      e)
    (implementation : Core.Request.Realizer delivery (atUnit (estimateKernel e))) :
    MassEstimateAnswer encode p delivery where
  exhibit := implementation.exhibit
  holds :=
    ⟨_, _, Core.Law.lawDenotation p safe, (massEstimate_sat delivery _ e).mpr correct,
      implementation.realization⟩

@[trust_claim] theorem massEstimateAnswer_exhibit (safe : Ch.Meaning.Safe p Measure.Set.univ)
    (correct : EstimatesMass
      (Hom.comp
        (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed g _) (Ch.Meaning.Safe.Meaning.meaning p safe))
        encode)
      e)
    (implementation : Core.Request.Realizer delivery (atUnit (estimateKernel e))) :
    (massEstimateAnswer safe correct implementation).exhibit = implementation.exhibit :=
  rfl

/-- Read the delivered kernel's mean at the source's canonical law. -/
@[trust_claim] theorem MassEstimateAnswer.unbiased (answer : MassEstimateAnswer encode p delivery)
    (safe : Ch.Meaning.Safe p Measure.Set.univ) :
    Inference.UnbiasedEstimate
      (fun pair =>
        SFinite.mass (Ch.Meaning.Space.Types.space τ)
          (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ)
            (Ch.Meaning.Safe.Meaning.meaning p safe (encode pair.1))))
      answer.witness := by
  have law := (massEstimate_unbiased delivery (Hom.comp answer.target encode) answer.witness).mp
    answer.satisfaction
  rw [answer.target_of (Core.Law.lawDenotation p safe)] at law
  exact law

/-- An answer at one encoding answers at any encoding whose environments it
reaches, with the same code. -/
@[macro_inline, trust_claim] def MassEstimateAnswer.reindex {Z : Core.Law.QSpace}
    {encode' : Hom Z (Ch.Meaning.Space.Types.environment Γ)}
    (answer : MassEstimateAnswer encode p) (covers : ∀ z, ∃ x, encode x = encode' z) :
    MassEstimateAnswer encode' p where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨_, _, ⟨safe, rfl⟩, satisfied, estimateSafe, rfl⟩ := answer.holds
    have correct := (massEstimate_sat _ _ _).mp ((Core.Request.pullback_sat _ _ _ _).mp satisfied)
    refine ⟨_, _, Core.Law.lawDenotation p safe, (Core.Request.pullback_sat _ _ _ _).mpr
      ((massEstimate_sat _ _ (Hom.comp (Ch.Meaning.Safe.Meaning.meaning answer.exhibit estimateSafe)
        encode')).mpr fun z => ?_), estimateSafe, rfl⟩
    obtain ⟨x, same⟩ := covers z
    change Measure.lintegral (Ch.Meaning.Safe.Meaning.meaning answer.exhibit estimateSafe
        (encode' z)).val.val ENNReal.finite =
      SFinite.mass (Ch.Meaning.Space.Types.space τ)
        (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ)
          (Ch.Meaning.Safe.Meaning.meaning p safe (encode' z)))
    rw [← same]
    exact correct x

/-- The permanent first-order view specializes the mass contract. The kernel
reading is a pushforward, which preserves mass even for higher-order sources. -/
@[trust_claim] theorem MassEstimateAnswer.firstOrder
    (environment : Ch.Carrier.Space.FirstOrderContext Γ) (result : Ch.Syntax.FirstOrder τ)
    (answer : MassEstimateAnswer encode p delivery) (safe : Ch.Meaning.Safe p Measure.Set.univ) :
    Inference.UnbiasedEstimate
      (fun pair =>
        Ch.Meaning.FirstOrder.Values.firstOrderKernel environment result
          (Hom.comp (Ch.Meaning.Space.Monad.Laws.embed g _)
            (Ch.Meaning.Safe.Meaning.meaning p safe))
          (Ch.Meaning.FirstOrder.Values.toAtomicEnvironmentHom environment (encode pair.1))
          Measure.Set.univ)
      answer.witness := by
  have unbiased := answer.unbiased safe
  refine ⟨unbiased.probability, fun pair => ?_⟩
  have carried : Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment
        (Ch.Meaning.FirstOrder.Values.toAtomicEnvironmentHom environment (encode pair.1)) =
      encode pair.1 :=
    Ch.Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment environment (encode pair.1)
  rw [unbiased.mean_eq pair, Ch.Meaning.FirstOrder.Values.firstOrderKernel_apply, carried,
    Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
  exact (Measure.Measure.map_apply
    (Ch.Meaning.Space.Monad.Laws.embed g (Ch.Meaning.Space.Types.space τ)
      (Ch.Meaning.Safe.Meaning.meaning p safe (encode pair.1))).val
    (Ch.Meaning.Space.Comparison.toAtomic result)
    (Ch.Meaning.FirstOrder.Values.toAtomic_measurable result) (by exact result.space.univ)).symm

/-- Read an answered discarded source through the law subject's source map. -/
@[macro_inline, trust_claim] def ofUnitDensityAnswer (safe : Ch.Meaning.Safe p Measure.Set.univ)
    (answer : Core.Law.LawAnswer
      ((unitDensityEstimateRequest delivery).pullback
        (fun ν => SFinite.toKernel (Hom.comp ν encode)))
      (discard p)) : MassEstimateAnswer encode p delivery :=
  Core.Answer.pullback (S := Core.Law.churchLawSubject Γ g τ)
    (T := Core.Law.churchLawSubject Γ (Ch.Syntax.Type.Grade.join g .prob) .unit) discardLaw
    RePPL.Inference.Weighted.Estimation.Mass.discard (fun μ denotes => by
      obtain ⟨hp, rfl⟩ := denotes
      exact ⟨discard_safe hp, (discard_law hp).symm⟩) (Core.Law.lawDenotation p safe) answer

@[trust_claim] theorem ofUnitDensityAnswer_exhibit (safe : Ch.Meaning.Safe p Measure.Set.univ)
    (answer : Core.Law.LawAnswer
      ((unitDensityEstimateRequest delivery).pullback
        (fun ν => SFinite.toKernel (Hom.comp ν encode)))
      (discard p)) : (ofUnitDensityAnswer safe answer).exhibit = answer.exhibit :=
  rfl

/-- Exact finite delivery is the deterministic probability estimate, with the
same scalar code under return. The scalar is pure, so the returned code is
safe. -/
@[macro_inline, trust_claim] def
    _root_.RePPL.Inference.Exact.Law.Continuous.Law.IntegralAnswer.toMassEstimate
    (answer : Exact.Law.Continuous.Law.IntegralAnswer encode p (fun _ => ENNReal.one))
    (safe : Ch.Meaning.Safe p Measure.Set.univ) : MassEstimateAnswer encode p :=
  massEstimateAnswer safe
    (estimatesMass_exact (Hom.comp answer.exhibit.eval encode)
      (Exact.Law.Continuous.Law.IntegralAnswer.mass answer safe ·))
    ⟨(ch% pure answer.exhibit.value : Ch.Syntax.Core.Code Γ .prob (.real .nonneg)),
      Ch.Meaning.Safe.ret answer.exhibit.safe, by
        simp only [Exact.Law.Continuous.Law.Scalar.eval, Ch.Meaning.Safe.Meaning.meaning_eq_comp,
          Ch.Meaning.Safe.Meaning.ret_eq]
        rfl⟩

@[trust_claim] theorem
    _root_.RePPL.Inference.Exact.Law.Continuous.Law.IntegralAnswer.toMassEstimate_code
    (answer : Exact.Law.Continuous.Law.IntegralAnswer encode p (fun _ => ENNReal.one))
    (safe : Ch.Meaning.Safe p Measure.Set.univ) :
    (answer.toMassEstimate safe).exhibit = Ch.Syntax.Core.Phrase.ret answer.exhibit.value :=
  rfl

end RePPL.Inference.Weighted.LawEstimate
