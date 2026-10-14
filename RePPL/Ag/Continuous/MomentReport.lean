import Problib.Inference.SecondMoment
import Problib.Analysis.Enclosure.Interval
import Trust.Claim

/-! Checked moment-report evidence over measures and real readings.

The mean is an integral under the target. The raw second moment is an
integral of the squared reading under the delivered law's second-moment
measure. Only finite certificates justify subtraction of the squared mean.
An enclosure retains its finite integral certificate, including for signed
readings. Infinite raw moments do not supply a variance certificate here.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous.MomentReport

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction Problib.Inference Problib.Analysis.Enclosure

/-- Why a report cannot certify a quantity. -/
inductive UnknownReason where
  | missingCertificate | unsupportedReading | unsupportedStrategy
  | residualPremise | budgetExhausted | invalidCertificate | infiniteVarianceUnproved
  deriving BEq, Repr

def UnknownReason.text : UnknownReason → String
  | .missingCertificate => "missing certificate"
  | .unsupportedReading => "unsupported reading"
  | .unsupportedStrategy => "unsupported strategy"
  | .residualPremise => "residual premise"
  | .budgetExhausted => "report budget exhausted"
  | .invalidCertificate => "certificate could not be checked"
  | .infiniteVarianceUnproved => "infinite raw moment lacks a variance theorem"

universe u
variable {α : Type u} {space : Space α}

/-- An exact finite value, backed by the signed integral it names. -/
structure FiniteIntegral (measure : Measure space) (reading : α → Carrier) where
  value : Carrier
  certificate : HasRealIntegral measure reading value

/-- Evidence is indexed by the actual measure and reading. Enclosures carry
finite integral evidence. Infinity requires a nonnegative reading and its
infinite nonnegative integral, rather than failure to find a finite value. -/
inductive Evidence (measure : Measure space) (reading : α → Carrier) where
  | exact (integral : FiniteIntegral measure reading)
  | enclosure (integral : FiniteIntegral measure reading) (bounds : Interval)
      (contains : bounds.Contains integral.value)
  | infinite (nonnegative : ∀ value, Dedekind.le Dedekind.zero (reading value))
      (measurable : MeasurableMap space borel reading)
      (certificate : lintegral measure (fun value => ENNReal.ofReal (reading value)) =
        ENNReal.top)
  | unknown (reason : UnknownReason)

noncomputable def square (reading : α → Carrier) (value : α) : Carrier :=
  Dedekind.mul (reading value) (reading value)

noncomputable def centeredSquare (reading : α → Carrier) (mean : Carrier)
    (draw : α × NNReal) : Carrier :=
  let error := Dedekind.sub (Dedekind.mul (reading draw.1) draw.2.toReal) mean
  Dedekind.mul error error

variable {target : Measure space} {weighted : Measure (Space.product space weightSpace)}
  {reading : α → Carrier}

/-- The variance of the weighted reading follows from its certified mean and
finite raw second moment, using the existing measure-level law. -/
@[trust_claim] noncomputable def finiteVariance (proper : ProperlyWeighted target weighted)
    (mean : FiniteIntegral target reading)
    (raw : FiniteIntegral (secondMoment weighted) (square reading)) :
    FiniteIntegral weighted (centeredSquare reading mean.value) :=
  ⟨Dedekind.sub raw.value (Dedekind.mul mean.value mean.value),
    centered_of_secondMoment proper mean.certificate raw.certificate⟩

/-- Interval multiplication remains sound when the mean enclosure crosses
zero. The result may be conservative, but both endpoints are certified. -/
@[trust_claim] theorem variance_contains {mean raw : Carrier} {meanBounds rawBounds : Interval}
    (meanMember : meanBounds.Contains mean) (rawMember : rawBounds.Contains raw) :
    (rawBounds.sub (meanBounds.mul meanBounds)).Contains
      (Dedekind.sub raw (Dedekind.mul mean mean)) :=
  rawMember.sub (meanMember.mul meanMember)

@[trust_claim] noncomputable def enclosedVariance (proper : ProperlyWeighted target weighted)
    (mean : FiniteIntegral target reading)
    (raw : FiniteIntegral (secondMoment weighted) (square reading))
    (meanBounds rawBounds : Interval) (meanMember : meanBounds.Contains mean.value)
    (rawMember : rawBounds.Contains raw.value) :
    Evidence weighted (centeredSquare reading mean.value) :=
  .enclosure (finiteVariance proper mean raw) (rawBounds.sub (meanBounds.mul meanBounds))
    (variance_contains meanMember rawMember)

/-- Draw counts index independent repetitions of a weighted reading. -/
structure PositiveDraws where
  count : Nat
  positive : 0 < count

end RePPL.Ag.Continuous.MomentReport
