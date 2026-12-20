module

public import Probability.Analysis.Gaussian.Moment
public import Probability.Measure.Kernel.Precomp
public import Probability.Measure.StandardBorel.Real
import RePPL.Ch.Syntax.Notation
public import RePPL.Ch.Carrier.Space
public import Probability.Measure.Kernel.RadonNikodym
public import Probability.QuasiBorel.CartesianClosed
public import Probability.QuasiBorel.Measurable.Product
public import Probability.Measure.Real.Borel
public import RePPL.Ch.Carrier.Law.Giry
import RePPL.Ch.Registry.Spelling
meta import Trust.Claim
meta import RePPL.Ch.Registry.Spelling

@[expose] public section

set_option autoImplicit false

/-! The derived normal family uses variance, not standard deviation. Its
positive-variance domain carries the inherited real Borel structure. The law,
density, and semantic Uniform decoder all refer to the same parameterized
kernel. The decoder is noncomputable; executable sampling and numerical error
certificates must be provided separately. -/

namespace RePPL.Distributions.Normal

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- A mean and a strictly positive variance. Zero variance is excluded: the
continuous density formula is not a Dirac measure at that boundary. -/
abbrev Parameters := { pair : Carrier × Carrier // lt zero pair.2 }

/-- The parameter domain inherits the product Borel structure. -/
def parameterSpace : Space Parameters :=
  Space.comap (fun parameters : Parameters => parameters.val) (Space.product borel borel)

/-- The family's typed argument: a real mean and a positive variance. -/
abbrev Typed : Type :=
  (Ch.Syntax.Type.Ty.product (.real .all) (.real .positive)).denote Ch.Carrier.Base.base

/-- A parameter as the typed argument. The variance's positivity moves into
its carrier. -/
def encode (parameters : Parameters) : Typed :=
  (⟨parameters.val.1, Ch.Carrier.Base.base.in_all _⟩, ⟨parameters.val.2, parameters.property⟩)

/-- A typed argument as a parameter. `encode` and `decode` are inverse by
definition. -/
def decode (argument : Typed) : Parameters :=
  ⟨(argument.1.val, argument.2.val), argument.2.property⟩

@[trust_claim] theorem encode_measurable :
    MeasurableMap parameterSpace (Ch.Syntax.FirstOrder.product (.real .all) (.real .positive)).space
      encode := Space.pair_measurable (by
    intro region measurable
    obtain ⟨target, targetMeasurable, rfl⟩ :=
      (Space.comap_measurable_iff Subtype.val borel region).mp measurable
    exact (MeasurableMap.comp (Space.first_measurable borel borel) (Space.comap_map _ _))
      targetMeasurable) (by
        intro region measurable
        obtain ⟨target, targetMeasurable, rfl⟩ :=
          (Space.comap_measurable_iff Subtype.val borel region).mp measurable
        exact (MeasurableMap.comp (Space.second_measurable borel borel) (Space.comap_map _ _))
          targetMeasurable)

@[trust_claim] theorem decode_measurable :
    MeasurableMap (Ch.Syntax.FirstOrder.product (.real .all) (.real .positive)).space parameterSpace
      decode := by
  intro region measurable
  obtain ⟨target, targetMeasurable, rfl⟩ :=
    (Space.comap_measurable_iff (fun parameters : Parameters => parameters.val)
      (Space.product borel borel) region).mp measurable
  exact (Space.pair_measurable
      (MeasurableMap.comp (Space.comap_map Subtype.val borel) (Space.first_measurable _ _))
      (MeasurableMap.comp (Space.comap_map Subtype.val borel) (Space.second_measurable _ _)))
    targetMeasurable

/-- Exact Gaussian kernel on its probability domain. -/
noncomputable def kernel : Kernel parameterSpace borel :=
  Probability.Analysis.Gaussian.kernel.precomp (fun parameters : Parameters => parameters.val)
    (Space.comap_map (fun parameters : Parameters => parameters.val) (Space.product borel borel))

/-- Every accepted parameter denotes the already proved Gaussian measure. -/
@[trust_claim] theorem kernel_apply (parameters : Parameters) :
    kernel parameters = Probability.Analysis.Gaussian.law parameters.val.1 parameters.val.2 :=
  rfl

/-- Probability normalization is proved for every parameter in the domain. -/
@[trust_claim] theorem probability (parameters : Parameters) :
    Measure.IsProbability (kernel parameters) :=
  Probability.Analysis.Gaussian.law_isProbability _ _

/-- The explicit Gaussian density, with the same variance convention as the law. -/
noncomputable def density (parameters : Parameters) (value : Carrier) : NNReal :=
  Probability.Analysis.Gaussian.density parameters.val.1 parameters.val.2 value

/-- For every choice of the Gaussian parameters we use Lebesgue measure as the
reference. Registering the definition with `spelling` lets a certificate
stated with `Kernel.const` apply to a goal written with `reference`. -/
noncomputable def reference : Kernel parameterSpace borel := Kernel.const parameterSpace volume

attribute [spelling] reference

/-- The normal density is jointly measurable on the valid parameter domain. -/
@[trust_claim] theorem density_measurable :
    ENNRealMeasurable (Space.product parameterSpace borel)
      (fun pair : Parameters × Carrier => ENNReal.finite (density pair.1 pair.2)) := by
  have parameters : MeasurableMap (Space.product parameterSpace borel) (Space.product borel borel)
      (fun pair : Parameters × Carrier => pair.1.val) :=
    MeasurableMap.comp (first := Space.product parameterSpace borel) (second := parameterSpace)
      (third := Space.product borel borel)
      (Space.comap_map (fun parameters : Parameters => parameters.val) (Space.product borel borel))
      (Space.first_measurable parameterSpace borel)
  have paired : MeasurableMap (Space.product parameterSpace borel)
      (Space.product (Space.product borel borel) borel)
      (fun pair : Parameters × Carrier => (pair.1.val, pair.2)) :=
    Space.pair_measurable parameters (Space.second_measurable parameterSpace borel)
  exact ENNRealMeasurable.comp
    (map := fun pair : (Carrier × Carrier) × Carrier =>
      ENNReal.finite (Probability.Analysis.Gaussian.density pair.1.1 pair.1.2 pair.2))
    (before := fun pair : Parameters × Carrier => (pair.1.val, pair.2))
    Probability.Analysis.Gaussian.density_measurable paired

/-- Restricting the proved Gaussian density to positive variance preserves its
joint measurability and whole-measure reconstruction. -/
@[trust_claim] noncomputable def densityCertificate :
    Kernel.RadonNikodymDerivative (source := parameterSpace) (target := borel) kernel
      reference where
  density := fun parameters value => ENNReal.finite (density parameters value)
  density_measurable := density_measurable
  reconstruct := fun parameters =>
    Probability.Analysis.Gaussian.law_eq_withDensity _ _ parameters.property

/-- The density function reconstructs every measurable nonnegative integral. -/
@[trust_claim] theorem integral (parameters : Parameters) {integrand : Carrier → ENNReal}
    (measurable : ENNRealMeasurable borel integrand) :
    lintegral (kernel parameters) integrand =
      lintegral volume
        (fun value => ENNReal.mul (ENNReal.finite (density parameters value)) (integrand value)) :=
  densityCertificate.lintegral_eq parameters measurable

/-- A certified measurable Uniform decoder. This uses standard-Borel
randomization and is not an algorithm or a Church code exhibit. -/
@[trust_claim] noncomputable def decoderCertificate : Kernel.Randomizer kernel :=
  Kernel.Randomizer.ofStandardBorel kernel StandardBorel.real probability

/-- The normal identity integrand has the stated finite signed expectation. -/
@[trust_claim] theorem mean_integral (parameters : Parameters) :
    HasRealIntegral (kernel parameters) (fun x => x) parameters.val.1 :=
  Probability.Analysis.Gaussian.mean_expectation _ _ parameters.property

end RePPL.Distributions.Normal
