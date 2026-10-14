import RePPL.Ag.Continuous.Attempt
import RePPL.Ag.Continuous.Church
import RePPL.Distributions.Normal.ADEV
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Family

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- The valid Normal domain is passed as the source's typed parameter tuple. -/
def encode (parameters : Normal.Parameters) : Env base [parameterType] :=
  (Normal.encode parameters, ())

@[trust_claim] theorem encode_measurable : MeasurableMap Normal.parameterSpace parameterEnvironment.space encode :=
  Space.pair_measurable Normal.encode_measurable
    (MeasurableMap.constant Normal.parameterSpace (Space.discrete Unit) ())

/-- Source-code delivery keeps the tagged failure result and captured parameters. -/
def delivery := Ag.Continuous.churchFamily Normal.parameterSpace parameterEnvironment
  (.sum .unit .real) .prob encode encode_measurable

noncomputable def attemptKernel (count : Nat) :
    Kernel Normal.parameterSpace (Space.sum (Space.discrete Unit) borel) :=
  (sampleMeaning count).meaning.kernel.precomp encode encode_measurable

/-- The conservative geometric failure bound holds uniformly over valid parameters. -/
noncomputable def failureBound (count : Nat) (_parameters : Normal.Parameters) : ENNReal :=
  ENNReal.pow (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16))) count

@[trust_claim] theorem attempt_law (count : Nat) :
    Ag.Continuous.SamplingAttemptLaw Normal.kernel (attemptKernel (count + 1)) (failureBound (count + 1)) where
  probability parameters := sample_probability (count + 1) (Normal.encode parameters)
  success parameters := sample_success_normalizable count (Normal.encode parameters)
  law parameters := sample_normal count parameters
  failure parameters := by
    change ENNReal.le ((sampleMeaning (count + 1)).meaning.kernel ((Normal.encode parameters), ())
      (Sum.elim Set.univ (fun _ => False))) _
    rw [sample_exhausted]
    exact Polar.sample_exhaustion_bound (count + 1)

/-- The internal attempt contract. The exhibit is the actual Uniform-only
Church source at a fixed budget, with its conditional Normal law and explicit
exhaustion guarantee. The public sampling request is `sampling` below. -/
@[trust_claim] noncomputable def samplingAttempt (count : Nat) :
  Ag.Answer (Ag.identitySubject (Kernel Normal.parameterSpace borel))
      (Ag.qualify
        (Ag.Continuous.sampleRequest
          (Ag.Continuous.semanticValue (Kernel Normal.parameterSpace borel)))
        delivery (Ag.Continuous.attemptBounded (failureBound (count + 1)))) Normal.kernel :=
  Ag.Continuous.samplingAttemptAnswer (S := Ag.identitySubject (Kernel Normal.parameterSpace borel))
    (program := Normal.kernel) rfl (Family.attempt_law count)
    ⟨sample (count + 1), ⟨sampleMeaning (count + 1), rfl⟩⟩

@[trust_claim] theorem samplingAttempt_exhibit (count : Nat) :
    (samplingAttempt count).exhibit = sample (count + 1) := rfl

/-- The chosen attempt witness is the counted source's kernel, because every
interpretation of the delivered source has one meaning. -/
@[trust_claim] theorem samplingAttempt_witness (count : Nat) :
    (samplingAttempt count).witness = attemptKernel (count + 1) := by
  obtain ⟨interpretation, realizes⟩ := (samplingAttempt count).realization
  exact realizes.symm.trans (congrArg (fun kernel => kernel.precomp encode encode_measurable)
    (interpretation.unique (sampleMeaning (count + 1))))

@[trust_claim] theorem samplingAttempt_density_agree (count : Nat) :
    (samplingAttempt count).target = Normal.semanticDensity.target :=
  Ag.Answer.target_eq (samplingAttempt count) Normal.semanticDensity

/-! ### The exhaustion-free sampling answer -/

/-- Delivery of a Church program whose result carries no failure summand. -/
@[trust_claim] def exactDelivery := Ag.Continuous.churchFamily Normal.parameterSpace parameterEnvironment
  (.real : FirstOrder .real) .prob encode encode_measurable

/-- The public sampling request. There is no failure bound to supply, because
the delivered program has no failure result; the requested witness is the law
itself. The counted request above remains as the internal attempt contract. -/
@[trust_claim] def samplingRequest : Ag.Request (Kernel Normal.parameterSpace borel) :=
  Ag.request exactDelivery fun target witness => witness = target

/-- The named sampler denotes the Normal kernel through the parameter
encoding. -/
@[trust_claim] theorem gaussian_precomp :
    gaussianMeaning.meaning.kernel.precomp encode encode_measurable = Normal.kernel := by
  apply Kernel.ext
  intro parameters
  exact gaussian_law parameters

/-- The exhaustion-free answer. Its exhibit is `gaussian`, a Uniform-only
Church program with no budget and no failure result, and its witness is the
Normal kernel with nothing left to condition on. -/
@[trust_claim] noncomputable def sampling :
    Ag.Answer (Ag.identitySubject (Kernel Normal.parameterSpace borel)) samplingRequest
      Normal.kernel where
  exhibit := gaussian
  ledger := .nil
  holds := ⟨Normal.kernel, Normal.kernel, rfl, rfl, ⟨gaussianMeaning, gaussian_precomp⟩⟩

@[trust_claim] theorem sampling_exhibit : sampling.exhibit = gaussian := rfl

@[trust_claim] theorem sampling_witness : sampling.witness = Normal.kernel :=
  sampling.satisfaction.trans (sampling.target_of rfl)

/-- The delivered law is a probability law at every valid parameter, with no
positive-acceptance premise left for the caller. -/
@[trust_claim] theorem sampling_probability (parameters : Normal.Parameters) :
    Measure.IsProbability (sampling.target parameters) := by
  rw [sampling.target_of rfl]
  exact Normal.probability parameters

@[trust_claim] theorem sampling_density_agree : sampling.target = Normal.semanticDensity.target :=
  Ag.Answer.target_eq sampling Normal.semanticDensity

end RePPL.Distributions.Normal.Polar.Family
