module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.Notation

public import RePPL.Distributions.Normal.Polar.Family.Kernel
public import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim

@[expose] public section

/-! The Gaussian call's reading and the substitution a call elaborates to.
Density and network laws read the sampler through these alone, below the
derivative rules of `RePPL.Inference.ADEV.Distributions.Normal`. -/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Reading

open Ch Ch.Syntax.Core Ch.Meaning.Measurable Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Polar Polar.Proposal Polar.Family.Kernel

/-- The Gaussian call is read through its law domain. -/
@[trust_claim] theorem gaussianReading :
    FirstOrderInterpretation parameterEnvironment (.real .all) gaussian :=
  ⟨gaussian_safe⟩

variable {context : Ctx}

/-- The substitution a call `gaussian argument` elaborates to. -/
abbrev callSubstitution (argument : context ⊢ parameterType) :
    RePPL.Ch.Syntax.Binding.Substitution [parameterType] context :=
  (RePPL.Ch.Syntax.Binding.Assignment.cons argument RePPL.Ch.Syntax.Binding.Assignment.nil).substitution

/-- A call's substitution is measurable when its argument is. -/
@[trust_claim] theorem callSubstitution_measurable (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument) :
    MeasurableSubstitution parameterEnvironment environment (callSubstitution argument) where
  pure := fun {ty} boundVar =>
    match ty, boundVar with
    | _, .head => evidence.pure
    | _, .tail boundVar => nomatch boundVar
  measurable := fun {ty} boundVar =>
    match ty, boundVar with
    | _, .head => evidence.measurable
    | _, .tail boundVar => nomatch boundVar

end RePPL.Distributions.Normal.Polar.Reading
