module

public import RePPL.Inference.Exact.Attempt
public import RePPL.Inference.Exact.Church
public import RePPL.Inference.Exact.Distributions.NormalAnswers
public import RePPL.Distributions.Normal.Polar.Family.Kernel
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Distributions.NormalDelivery

open RePPL.Inference.Exact.Requests
open RePPL.Distributions RePPL.Distributions.Normal.Polar

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Carrier.Scalar Ch.Carrier.Space
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- The valid Normal domain is passed as the source's typed parameter tuple. -/
def encode (parameters : Normal.Parameters) : Env base [Proposal.parameterType] :=
  (Normal.encode parameters, ())

@[trust_claim] theorem encode_measurable :
    MeasurableMap Normal.parameterSpace Family.Kernel.parameterEnvironment.space encode :=
  Space.pair_measurable Normal.encode_measurable
    (MeasurableMap.constant Normal.parameterSpace (Space.discrete Unit) ())

def outcomeValue : (.sum .unit (.real .all) : Ty).denote base → Unit ⊕ Carrier :=
  Sum.map id Subtype.val

theorem outcomeValue_measurable :
    MeasurableMap (Space.sum (Space.discrete Unit) (realSpace .all))
      (Space.sum (Space.discrete Unit) borel) outcomeValue :=
  MeasurableMap.sum_map (MeasurableMap.identity _) (real_inclusion_measurable .all)

/-- Source-code delivery keeps the tagged failure result and captured parameters. -/
def delivery :
    Inference.Core.Request.Interface
      (Kernel Normal.parameterSpace (Space.sum (Space.discrete Unit) borel)) where
  Exhibit := Code [Proposal.parameterType] .prob (.sum .unit (.real .all))
  realizes program kernel :=
    ∃ reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation Family.Kernel.parameterEnvironment
        (.sum .unit (.real .all)) program,
      (reading.kernel.precomp encode encode_measurable).map outcomeValue outcomeValue_measurable =
        kernel

theorem sampleReading (count : Nat) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation Family.Kernel.parameterEnvironment
      (.sum .unit (.real .all)) (Family.Kernel.sample count) :=
  ⟨Family.Kernel.sample_safe count⟩

/-- The family source at a budget, read on the law side at the encoded parameters. -/
noncomputable def attemptKernel (count : Nat) :
    Kernel Normal.parameterSpace (Space.sum (Space.discrete Unit) borel) :=
  (⟨Family.Kernel.sample_safe count⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation
        Family.Kernel.parameterEnvironment (.sum .unit (.real .all))
        (Family.Kernel.sample count)).kernel.precomp
      encode encode_measurable |>.map
    outcomeValue outcomeValue_measurable

/-- The conservative geometric failure bound holds uniformly over valid parameters. -/
noncomputable def failureBound (count : Nat) (_parameters : Normal.Parameters) : ENNReal :=
  ENNReal.pow (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16))) count

private theorem outcomeValue_accepted
    (measure : Measure (Space.sum (Space.discrete Unit) (realSpace .all))) :
    (measure.map outcomeValue outcomeValue_measurable).comap
        (MeasurableEmbedding.inr (Space.discrete Unit) borel) =
      (measure.comap (MeasurableEmbedding.inr (Space.discrete Unit) (realSpace .all))).map
        Subtype.val (real_inclusion_measurable .all) := by
  apply Measure.ext
  intro region measurable
  erw [Measure.comap_apply _ _ measurable,
    Measure.map_apply _ _ _ ((MeasurableEmbedding.inr (Space.discrete Unit) borel).image_measurable region measurable),
    Measure.map_apply _ _ _ measurable,
    Measure.comap_apply _ _ (real_inclusion_measurable .all measurable)]
  apply congrArg measure
  apply Set.ext
  intro outcome
  cases outcome <;> simp [Set.preimage, Set.image, outcomeValue]

theorem attemptKernel_accepted (count : Nat) (parameters : Normal.Parameters) :
    Inference.Exact.Attempt.attemptAccepted (attemptKernel count) parameters =
      (Kernel.accepted (sampleReading count).kernel (Normal.encode parameters, ())).map Subtype.val
        (real_inclusion_measurable .all) :=
  outcomeValue_accepted _

private theorem Stock.realLift_value (measure : Measure borel) :
    (measure.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable).map Subtype.val
        (real_inclusion_measurable .all) = measure := by
  rw [Measure.map_comp]
  exact Measure.map_id measure

@[trust_claim] theorem attempt_law (count : Nat) :
    Inference.Exact.Attempt.SamplingAttemptLaw Normal.kernel (attemptKernel (count + 1))
      (failureBound (count + 1)) where
  probability parameters :=
    ((sampleReading (count + 1)).kernel_isProbability (Normal.encode parameters, ())).map
      outcomeValue outcomeValue_measurable
  success parameters := by
    rw [attemptKernel_accepted]
    exact (Family.Kernel.sample_lawNormalizable (sampleReading (count + 1))
        (Normal.encode parameters)).map
      Subtype.val (real_inclusion_measurable .all)
  law parameters :=
    (Measure.normalize_congr (attemptKernel_accepted _ _) _
        ((Family.Kernel.sample_lawNormalizable (sampleReading (count + 1))
            (Normal.encode parameters)).map
          Subtype.val (real_inclusion_measurable .all))).trans
      ((Measure.normalize_map _
          (Family.Kernel.sample_lawNormalizable (sampleReading (count + 1))
            (Normal.encode parameters))
          Subtype.val (real_inclusion_measurable .all)).trans
        ((congrArg
            (fun measure : Measure (realSpace .all) =>
              measure.map Subtype.val (real_inclusion_measurable .all))
            (Family.Kernel.sample_normalLaw (sampleReading (count + 1)) parameters)).trans
          (Stock.realLift_value _)))
  failure parameters := by
    let p : Meaning.Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
        (.sum .unit Proposal.pointOrder) (RePPL.Distributions.Normal.Polar.sample (count + 1)) := ⟨RePPL.Distributions.Normal.Polar.sample_safe _⟩
    let a : Meaning.Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
        (.sum .unit Proposal.pointOrder) Proposal.proposalAttempt := ⟨Proposal.proposalAttempt_safe⟩
    change ENNReal.le (((sampleReading (count + 1)).kernel (Normal.encode parameters, ())).map
      outcomeValue outcomeValue_measurable (Sum.elim Set.univ (fun _ => False))) _
    rw [Measure.map_apply _ _ _
        (show (Space.sum (Space.discrete Unit) borel).Measurable
          (Sum.elim Set.univ (fun _ => False))
          from ⟨(Space.discrete Unit).univ, borel.empty⟩)]
    have failureSet : Set.preimage outcomeValue (Sum.elim Set.univ (fun _ => False)) =
        Sum.elim Set.univ (fun _ => False) := by
      funext outcome
      cases outcome <;> rfl
    rw [failureSet]
    rw [Family.Kernel.sample_exhaustedLaw (sampleReading (count + 1)) p]
    exact RePPL.Distributions.Normal.Polar.sample_exhaustion_lawBound p a

/-- The internal attempt contract. The exhibit is the actual Uniform-only
Church source at a fixed budget, with its conditional Normal law and explicit
exhaustion guarantee. The public sampling request is `sampling` below. -/
@[trust_claim] noncomputable def samplingAttempt (count : Nat) :
    Inference.Core.Answer (Inference.Core.Answer.identitySubject (Kernel Normal.parameterSpace borel))
      (Inference.Core.Guarantee.qualify
        (Inference.Exact.Plan.sampleRequest
          (Inference.Exact.Requests.semanticValue (Kernel Normal.parameterSpace borel)))
        delivery (Inference.Exact.Attempt.attemptBounded (failureBound (count + 1))))
      Normal.kernel :=
  Inference.Exact.Attempt.samplingAttemptAnswer
    (S := Inference.Core.Answer.identitySubject (Kernel Normal.parameterSpace borel))
    (program := Normal.kernel) rfl (attempt_law count)
    ⟨Family.Kernel.sample (count + 1), ⟨⟨Family.Kernel.sample_safe (count + 1)⟩, rfl⟩⟩

@[trust_claim] theorem samplingAttempt_exhibit (count : Nat) :
    (samplingAttempt count).exhibit = Family.Kernel.sample (count + 1) :=
  rfl

/-- The chosen attempt witness is the counted source's kernel, because every
reading of the delivered source has one kernel. -/
@[trust_claim] theorem samplingAttempt_witness (count : Nat) :
    (samplingAttempt count).witness = attemptKernel (count + 1) := by
  obtain ⟨interpretation, realizes⟩ := (samplingAttempt count).realization
  exact realizes.symm

@[trust_claim] theorem samplingAttempt_density_agree (count : Nat) :
    (samplingAttempt count).target = Normal.semanticDensity.target :=
  Inference.Core.Answer.target_eq (samplingAttempt count) Normal.semanticDensity

/-! ### The exhaustion-free sampling answer -/

/-- Delivery of a Church program whose result carries no failure summand. -/
@[trust_claim] def exactDelivery :
    Inference.Core.Request.Interface (Kernel Normal.parameterSpace borel) where
  Exhibit := Code [Proposal.parameterType] .prob (.real .all)
  realizes program kernel :=
    ∃ reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation Family.Kernel.parameterEnvironment (.real .all) program,
      (reading.kernel.precomp encode encode_measurable).map Subtype.val
          (real_inclusion_measurable .all) = kernel

/-- The public sampling request. There is no failure bound to supply, because
the delivered program has no failure result; the requested witness is the law
itself. The counted request above remains as the internal attempt contract. -/
@[trust_claim] def samplingRequest : Inference.Core.Request (Kernel Normal.parameterSpace borel) :=
  Inference.Core.Request.request exactDelivery fun target witness => witness = target

/-- The exhaustion-free answer. Its exhibit is `gaussian`, a Uniform-only
Church program with no budget and no failure result, and its witness is the
Normal kernel with nothing left to condition on. -/
@[trust_claim] noncomputable def sampling :
    Inference.Core.Answer (Inference.Core.Answer.identitySubject (Kernel Normal.parameterSpace borel))
      samplingRequest Normal.kernel where
  exhibit := Family.Kernel.gaussian
  holds :=
    ⟨Normal.kernel, Normal.kernel, rfl, rfl, ⟨⟨Family.Kernel.gaussian_safe⟩, Kernel.ext
          fun parameters => by
            change ((⟨Family.Kernel.gaussian_safe⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation Family.Kernel.parameterEnvironment
              (.real .all) Family.Kernel.gaussian).kernel (Normal.encode parameters, ())).map
                Subtype.val (real_inclusion_measurable .all) = Normal.kernel parameters
            rw [Family.Kernel.gaussian_kernel]
            exact Stock.realLift_value _⟩⟩

@[trust_claim] theorem sampling_exhibit : sampling.exhibit = Family.Kernel.gaussian := rfl

@[trust_claim] theorem sampling_witness : sampling.witness = Normal.kernel :=
  sampling.satisfaction.trans (sampling.target_of rfl)

/-- The delivered law is a probability law at every valid parameter, with no
positive-acceptance premise left for the caller. -/
@[trust_claim] theorem sampling_probability (parameters : Normal.Parameters) :
    Measure.IsProbability (sampling.target parameters) := by
  rw [sampling.target_of rfl]
  exact Normal.probability parameters

@[trust_claim] theorem sampling_density_agree : sampling.target = Normal.semanticDensity.target :=
  Inference.Core.Answer.target_eq sampling Normal.semanticDensity

end RePPL.Inference.Exact.Distributions.NormalDelivery
