import Problib.Analysis.Gaussian.Moment
import Problib.Measure.Kernel.Precomp
import Problib.Measure.StandardBorel.Real
import RePPL.Ag.Continuous
import RePPL.Ch.Semantics.Density
import RePPL.Ch.Semantics.Giry
import RePPL.Ch.Spelling
import Trust.Claim

set_option autoImplicit false

/-! The derived normal family uses variance, not standard deviation. Its
positive-variance domain carries the inherited real Borel structure. The law,
density, and semantic Uniform decoder all refer to the same parameterized
kernel. The decoder is noncomputable; executable sampling and numerical error
certificates must be provided separately. -/

namespace RePPL.Distributions.Normal

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- A mean and a strictly positive variance. Zero variance is excluded: the
continuous density formula is not a Dirac measure at that boundary. -/
abbrev Parameters := { pair : Carrier × Carrier // lt zero pair.2 }

/-- The parameter domain inherits the product Borel structure. -/
def parameterSpace : Space Parameters :=
  Space.comap (fun parameters : Parameters => parameters.val) (Space.product borel borel)

/-- The family's typed argument: a real mean and a positive variance. -/
abbrev Typed : Type := (Ch.Ty.product .real .positive).denote Ch.Semantics.base

/-- A parameter as the typed argument. The variance's positivity moves into
its carrier. -/
def encode (parameters : Parameters) : Typed :=
  (parameters.val.1, ⟨parameters.val.2, parameters.property⟩)

/-- A typed argument as a parameter. `encode` and `decode` are inverse by
definition. -/
def decode (argument : Typed) : Parameters :=
  ⟨(argument.1, argument.2.val), argument.2.property⟩

@[trust_claim] theorem encode_measurable :
    MeasurableMap parameterSpace (Ch.Semantics.FirstOrder.product .real .positive).space encode :=
  Space.pair_measurable
    (MeasurableMap.comp (Space.first_measurable borel borel) (Space.comap_map _ _))
    (by
      intro region measurable
      obtain ⟨target, targetMeasurable, rfl⟩ :=
        (Space.comap_measurable_iff Subtype.val borel region).mp measurable
      exact (MeasurableMap.comp (Space.second_measurable borel borel) (Space.comap_map _ _))
        targetMeasurable)

@[trust_claim] theorem decode_measurable :
    MeasurableMap (Ch.Semantics.FirstOrder.product .real .positive).space parameterSpace decode := by
  intro region measurable
  obtain ⟨target, targetMeasurable, rfl⟩ :=
    (Space.comap_measurable_iff (fun parameters : Parameters => parameters.val)
      (Space.product borel borel) region).mp measurable
  exact (Space.pair_measurable (Space.first_measurable _ _)
    (MeasurableMap.comp (Space.comap_map Subtype.val borel) (Space.second_measurable _ _)))
    targetMeasurable

/-- Exact Gaussian kernel on its probability domain. -/
noncomputable def kernel : Kernel parameterSpace borel :=
  Problib.Analysis.Gaussian.kernel.precomp (fun parameters : Parameters => parameters.val)
    (Space.comap_map (fun parameters : Parameters => parameters.val) (Space.product borel borel))

/-- Every accepted parameter denotes the already proved Gaussian measure. -/
@[trust_claim] theorem kernel_apply (parameters : Parameters) :
    kernel parameters = Problib.Analysis.Gaussian.law parameters.val.1 parameters.val.2 :=
  rfl

/-- Probability normalization is proved for every parameter in the domain. -/
@[trust_claim] theorem probability (parameters : Parameters) : Measure.IsProbability (kernel parameters) :=
  Problib.Analysis.Gaussian.law_isProbability _ _

/-- The explicit Gaussian density, with the same variance convention as the law. -/
noncomputable def density (parameters : Parameters) (value : Carrier) : NNReal :=
  Problib.Analysis.Gaussian.density parameters.val.1 parameters.val.2 value

/-- The reference is real volume, independently of the model parameters. -/
noncomputable def reference : Kernel parameterSpace borel :=
  Kernel.const parameterSpace volume

/- A certificate states Lebesgue measure as `Kernel.const`, so a goal against
`reference` matches it through this equation. -/
attribute [spelling] reference

/-- The normal density is jointly measurable on the valid parameter domain. -/
@[trust_claim] theorem density_measurable : ENNRealMeasurable (Space.product parameterSpace borel)
    (fun pair : Parameters × Carrier => ENNReal.finite (density pair.1 pair.2)) := by
  have parameters : MeasurableMap (Space.product parameterSpace borel)
      (Space.product borel borel) (fun pair : Parameters × Carrier => pair.1.val) :=
    MeasurableMap.comp (first := Space.product parameterSpace borel)
      (second := parameterSpace) (third := Space.product borel borel)
      (Space.comap_map (fun parameters : Parameters => parameters.val) (Space.product borel borel))
      (Space.first_measurable parameterSpace borel)
  have paired : MeasurableMap (Space.product parameterSpace borel)
      (Space.product (Space.product borel borel) borel)
      (fun pair : Parameters × Carrier => (pair.1.val, pair.2)) :=
    Space.pair_measurable parameters (Space.second_measurable parameterSpace borel)
  exact ENNRealMeasurable.comp
    (map := fun pair : (Carrier × Carrier) × Carrier => ENNReal.finite
      (Problib.Analysis.Gaussian.density pair.1.1 pair.1.2 pair.2))
    (before := fun pair : Parameters × Carrier => (pair.1.val, pair.2))
    Problib.Analysis.Gaussian.density_measurable paired

/-- Restricting the proved Gaussian density to positive variance preserves its
joint measurability and whole-measure reconstruction. -/
@[trust_claim] noncomputable def densityCertificate :
    Kernel.RadonNikodymDerivative (source := parameterSpace) (target := borel) kernel reference where
  density := fun parameters value => ENNReal.finite (density parameters value)
  density_measurable := density_measurable
  reconstruct := fun parameters =>
    Problib.Analysis.Gaussian.law_eq_withDensity _ _ parameters.property

/-- The density function reconstructs every measurable nonnegative integral. -/
@[trust_claim] theorem integral (parameters : Parameters) {integrand : Carrier → ENNReal}
    (measurable : ENNRealMeasurable borel integrand) :
    lintegral (kernel parameters) integrand = lintegral volume
      (fun value => ENNReal.mul (ENNReal.finite (density parameters value)) (integrand value)) :=
  densityCertificate.lintegral_eq parameters measurable

/-- A certified measurable Uniform decoder. This uses standard-Borel
randomization and is not an algorithm or a Church code exhibit. -/
@[trust_claim] noncomputable def decoderCertificate : Kernel.Randomizer kernel :=
  Kernel.Randomizer.ofStandardBorel kernel StandardBorel.real probability

/-- The semantic decoder can be composed as a quasi-Borel function value. -/
noncomputable def decoderValue := Ch.Semantics.randomizerValue decoderCertificate

/-- One ideal Uniform draw pushes forward to the exact Gaussian law. -/
@[trust_claim] theorem decoder_law (parameters : Parameters) :
    uniform01.map (fun seed => decoderValue parameters seed)
      (decoderCertificate.fiber_measurable parameters) = kernel parameters :=
  Ch.Semantics.randomizerValue_law decoderCertificate parameters

/-- Density delivery in an arbitrary interface still requires a realizer for
that interface. Choosing executable delivery does not manufacture its proof. -/
@[trust_claim] noncomputable def densityAnswer {delivery : Ag.Interface (Parameters → Carrier → ENNReal)}
    (implementation : Ag.Realizer delivery densityCertificate.density) :
    Ag.Answer (Ag.identitySubject (Kernel parameterSpace borel))
      (Ag.Continuous.densityRequest delivery reference) kernel :=
  Ag.Continuous.densityAnswer (S := Ag.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl densityCertificate implementation

/-- Sampling delivery keeps the selected decoder's realization separate from
its probability law. -/
@[trust_claim] noncomputable def samplingAnswer (selection : Kernel.Randomizer kernel)
    {delivery : Ag.Interface (Parameters × UnitInterval → Carrier)}
    (implementation : Ag.Realizer delivery selection.function) :
    Ag.Answer (Ag.identitySubject (Kernel parameterSpace borel))
      (Ag.Continuous.samplingRequest delivery) kernel :=
  Ag.Continuous.samplingAnswer (S := Ag.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl selection implementation

/-- An exact semantic density answer with no undisclosed mathematical premises.
Its exhibit is a noncomputable Lean function, not generated machine code. -/
@[trust_claim] noncomputable def semanticDensity := densityAnswer
  (delivery := Ag.Continuous.semanticValue (Parameters → Carrier → ENNReal))
  ⟨densityCertificate.density, rfl⟩

/-- An exact semantic sampling answer. Its exhibit is the noncomputable decoder;
this does not satisfy an executable-sampling request. -/
@[trust_claim] noncomputable def semanticSampling := samplingAnswer decoderCertificate
  (delivery := Ag.Continuous.semanticValue (Parameters × UnitInterval → Carrier))
  ⟨decoderCertificate.function, rfl⟩

/-- Different requests retain one and the same source kernel. -/
@[trust_claim] theorem answers_agree : semanticDensity.target = semanticSampling.target :=
  Ag.Answer.target_eq semanticDensity semanticSampling

/-- The normalized mass is an exact constant, independently of the decoder. -/
@[trust_claim] noncomputable def mass :
    Ag.Answer (Ag.identitySubject (Kernel parameterSpace borel))
      (Ag.Continuous.integralRequest (Ag.Continuous.semanticValue (Parameters → ENNReal))
        (fun _ => ENNReal.one)) kernel where
  exhibit := fun _ => ENNReal.one
  ledger := .nil
  holds := ⟨kernel, fun _ => ENNReal.one, rfl, (fun parameters => by
    rw [lintegral_const, (probability parameters).univ_eq_one, ENNReal.one_mul]), rfl⟩

/-- The normal identity integrand has the stated finite signed expectation. -/
@[trust_claim] theorem mean_integral (parameters : Parameters) :
    HasRealIntegral (kernel parameters) (fun x => x) parameters.val.1 :=
  Problib.Analysis.Gaussian.mean_expectation _ _ parameters.property

/-- Delivering the mean in a chosen interface still requires realization of
the parameter projection, independently of the analytic integral certificate. -/
@[trust_claim] noncomputable def meanAnswer {delivery : Ag.Interface (Parameters → Carrier)}
    (implementation : Ag.Realizer delivery (fun parameters => parameters.val.1)) :
    Ag.Answer (Ag.identitySubject (Kernel parameterSpace borel))
      (Ag.Continuous.realIntegralRequest delivery (fun _ x => x)) kernel :=
  Ag.Continuous.realIntegralAnswer (S := Ag.identitySubject (Kernel parameterSpace borel))
    (program := kernel) rfl mean_integral implementation

/-- The exact expectation answer returns the mean parameter. Its finite signed
integral proof is independent of both density delivery and sampling delivery. -/
@[trust_claim] noncomputable def mean := meanAnswer
  (delivery := Ag.Continuous.semanticValue (Parameters → Carrier))
  ⟨(fun parameters => parameters.val.1), rfl⟩

/-- Sampling and the evaluated expectation concern exactly the same law. -/
@[trust_claim] theorem mean_sampling_agree : mean.target = semanticSampling.target :=
  Ag.Answer.target_eq mean semanticSampling

end RePPL.Distributions.Normal
