module
public import RePPL.Ch.Surface
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Normal.Polar.Reading
public import RePPL.Distributions.Normal.Polar.Family.Kernel
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Density

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Scalar Ch.Carrier.Space
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Polar Polar.Proposal Polar.Family.Kernel
open Polar.Reading (callSubstitution_measurable)

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

theorem realDensity {measure : Measure borel} {density : Carrier → ENNReal}
    (law : Measure.IsDensity measure volume density)
    (measurable : ENNRealMeasurable borel density) :
    Measure.IsDensity
      (measure.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable)
      Carrier.Stock.Real.real.measure (fun value => density value.val) := by
  have stock : volume.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable =
      Carrier.Stock.Real.real.measure := Carrier.Stock.Real.real_eq_map.symm
  change measure.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable =
    Carrier.Stock.Real.real.measure.withDensity (fun value => density value.val)
  rw [law]
  exact (Measure.map_withDensity volume Carrier.Stock.Real.realLift
      Carrier.Stock.Real.realLift_measurable
      (measurable.comp (real_inclusion_measurable .all))).trans
    (congrArg (fun measure => measure.withDensity (fun value => density value.val)) stock)

/-! ### Certificates -/

/-- The Normal density at a call's argument, read at every encoded point. -/
noncomputable def gaussianCallDensity (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument) (encode : α → Env base context) :
    α → Carrier → ENNReal :=
  fun parameter value =>
    ENNReal.finite
      (Normal.density (Normal.decode (argument.eval base evidence.pure (encode parameter))) value)

noncomputable def gaussianCallDensityReading (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument) (encode : α → Env base context) :
    α → base.Refined .all → ENNReal :=
  fun parameter value => gaussianCallDensity argument evidence encode parameter value.val

/-- A call's density is jointly measurable, through its argument's evidence. -/
@[trust_claim] theorem gaussianCallDensity_measurable (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source borel)
      (fun pair => gaussianCallDensity argument evidence encode pair.1 pair.2) :=
  (Normal.densityCertificate.precomp _
    (MeasurableMap.comp Normal.decode_measurable
      (MeasurableMap.comp evidence.measurable measurable))).density_measurable


end RePPL.Distributions.Normal.Density
