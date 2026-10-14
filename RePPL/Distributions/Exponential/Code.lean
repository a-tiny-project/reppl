import RePPL.Ch.Surface
import RePPL.Ch.HigherOrder.Primitive
import Problib.Analysis.Gamma.Exponential
import Trust.Claim

/-! # The exponential sampler and its law

`exponential rate` draws `u` from the primitive uniform and returns
`-log(1 - u) / rate`, the exponential quantile at `u`. It is loop-free: one
uniform draw, one logarithm and one division.

λCh's logarithm row `logPositive` takes an `ℝ>0`, and `1 - u` is a real that is
zero at `u = 1`, so the sampler calls the library logarithm (`RealFunction.log`),
which is zero at zero. The point `u = 1` has uniform mass zero, so that value
never changes the law, and the native uniform's support is `[0, 1)`, so the
native sampler never takes the logarithm of zero.

The law is Problib's Gamma law at shape one (`kernel`), carried to a
quasi-Borel law of the rate (`value`), as `categoricalValue` carries the lane
draw.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Exponential

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.Measure Problib.Measure.Real Problib.Real

/-- The exponential sampler at a positive rate. -/
@[trust_claim] ch def exponential (rate : ℝ>0) ⊢ Prob ℝ := do
  let u ← uniform
  let l ← log (1 - toReal u)
  return -l / rate

/-- Reading the rate as a real is measurable. -/
theorem rate_measurable :
    MeasurableMap (Semantics.FirstOrder.positive.space) (Space.product borel borel)
      (fun rate : Semantics.base.positive => (Construction.Dedekind.one, rate.val)) :=
  Space.pair_measurable (MeasurableMap.constant _ borel Construction.Dedekind.one)
    Semantics.positiveToReal_measurable

/-- The exponential law at each rate: the Gamma law at shape one. -/
@[trust_claim] noncomputable def kernel : Kernel Semantics.FirstOrder.positive.space borel :=
  Analysis.Gamma.kernel.precomp _ rate_measurable

@[trust_claim] theorem kernel_apply (rate : Semantics.base.positive) :
    kernel rate = Analysis.Gamma.law Construction.Dedekind.one rate.val :=
  rfl

/-- Every exponential law is a probability measure. -/
@[trust_claim] theorem kernel_isProbability (rate : Semantics.base.positive) :
    Measure.IsProbability (kernel rate) :=
  Analysis.Gamma.law_isProbability _ _

/-- The exponential law at a rate, as a quasi-Borel probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (space .positive) (laws .prob (space .real)) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.real))
    (Semantics.giryKernelValue kernel kernel_isProbability)

/-- Reading the law back across the isomorphism recovers the Gamma law at shape
one. -/
@[trust_claim] theorem value_toGiry (rate : (space .positive).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.real) (value rate)).val =
      Analysis.Gamma.law Construction.Dedekind.one rate.val :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

end RePPL.Distributions.Exponential
