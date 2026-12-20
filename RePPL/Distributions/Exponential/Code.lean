module

public import RePPL.Api
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Space.Primitive
public import RePPL.Ch.Carrier.Stock.Real
public import RePPL.Ch.Carrier.Scalar
public import Probability.Analysis.Gamma.Exponential
meta import Trust.Claim

@[expose] public section

/-! # The exponential sampler and its law

`exponential rate` draws `u` from the primitive uniform and returns
`-log(1 - u) / rate`, the exponential quantile at `u`. It is loop-free: one
uniform draw, one logarithm and one division.

The source classifies `1 - u` before its positive logarithm and fails at the
endpoint `u = 1`. Uniform assigns that endpoint mass zero, so promotion
preserves the exponential law. The logarithm reads only positive operands.

The law is Probability's Gamma law at shape one (`kernel`), carried to a
quasi-Borel law of the rate (`value`), as `categoricalValue` carries the lane
draw.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Exponential.Code

open RePPL.Ch RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open Probability Probability.Measure Probability.Measure.Real Probability.Real

/-! ### The sampler on the new core

The logarithm reads `1 − u` through the cast `asPositive`. The cast fails only
at `u = 1`, where Uniform puts no mass, so the sampler promotes to a
probability program. -/

/-- Draws a positive memoryless waiting time between independent events occurring
at average `rate` per unit time (having mean `1 / rate`), commonly used for
reaction-time components, inter-arrival intervals, or positive scale priors.

Implemented on `ℝ` (`Prob ℝ`) via the inverse-CDF transform `-log (1 - u) / rate`
and promoted to probability grade because the endpoint `u = 1` has uniform
mass zero.

**Obligations.** Static positivity `rate : ℝ>0` suffices for total mass `1` and
measurability across all inputs.

**Surface spelling.** `let t ← RePPL.Distributions.Exponential.Code.exponential rate`
inside a `ch def` `do`-block. -/
@[api distributions, trust_claim] ch def exponential (rate : ℝ>0) ⊢ Prob ℝ :=
  promote (do
    let u ← uniform
    let r ← (match toPositive? (1 - toReal u) with
      | inl rejected => fail
      | inr positive => lift (pure positive))
    lift (pure (-(log r) / rate)))

/-- Reading the rate as a real is measurable. -/
theorem rate_measurable :
    MeasurableMap (Syntax.FirstOrder.real .positive).space (Space.product borel borel)
      (fun rate : Carrier.Base.base.Refined .positive => (Construction.Dedekind.one, rate.val)) :=
  Space.pair_measurable (MeasurableMap.constant _ borel Construction.Dedekind.one)
    (Carrier.Scalar.real_inclusion_measurable .positive)

/-- The exponential law at each rate: the Gamma law at shape one, on the real
line's refined carrier. -/
@[trust_claim] noncomputable def kernel :
    Kernel (Syntax.FirstOrder.real .positive).space (Syntax.FirstOrder.real .all).space :=
  (Analysis.Gamma.kernel.precomp _ rate_measurable).map Carrier.Stock.Real.realLift
    Carrier.Stock.Real.realLift_measurable

@[trust_claim] theorem kernel_apply (rate : Carrier.Base.base.Refined .positive) :
    kernel rate =
      (Analysis.Gamma.law Construction.Dedekind.one rate.val).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable :=
  rfl

/-- Every exponential law is a probability measure. -/
@[trust_claim] theorem kernel_isProbability (rate : Carrier.Base.base.Refined .positive) :
    Measure.IsProbability (kernel rate) :=
  Measure.IsProbability.map (Analysis.Gamma.law_isProbability _ _) Carrier.Stock.Real.realLift
    Carrier.Stock.Real.realLift_measurable

/-- The exponential law at a rate, as a quasi-Borel probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (space (.real .positive)) (laws .prob (space (.real .all))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.real .all)))
    (Carrier.Law.Giry.giryKernelValue kernel kernel_isProbability)

/-- Reading the law back across the isomorphism recovers the Gamma law at shape
one, lifted onto the refined carrier. -/
@[trust_claim] theorem value_toGiry (rate : (space (.real .positive)).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
        (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.real .all)) (value rate)).val =
      (Analysis.Gamma.law Construction.Dedekind.one rate.val).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

end RePPL.Distributions.Exponential.Code
