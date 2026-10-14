import RePPL.Distributions.Dirichlet.Realizer
import Problib.Analysis.Beta.Density
import Trust.Claim

/-! # The Beta sampler and its law

`beta first second` draws from the Beta law with those shapes, on the positive
reals. It draws Dirichlet weights on two lanes, the first shape on lane zero
(`shapes`), and returns lane zero. The Dirichlet sampler draws two rate-one
Gamma variates and divides each by their total, so the draw is `X/(X+Y)` for
independent `X ~ Gamma(first, 1)` and `Y ~ Gamma(second, 1)`.

The sampler reads only Gamma's uniform draws, retries without a budget inside
each Gamma draw, and never reports exhaustion.

The law is Problib's Beta law carried to the positive reals (`kernel`), read as
a quasi-Borel law of the two shapes (`value`). The Beta law gives the
nonpositive half line no mass, so the positive reals carry all of it.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Beta

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.Measure Problib.Measure.Real Problib.Real

/-- The two shapes as weights on two lanes, the first shape on lane zero. -/
def shapes : Val [.positive, .positive] (Dirichlet.Weights 1) :=
  .tabulate (.ite (.indexEq (.var .head) (Dirichlet.lane 0))
    (.var (.tail (.tail .head))) (.var (.tail .head)))

/-- The Dirichlet draw at the two shapes, read at lane zero. -/
ch def body (first : ℝ>0) (second : ℝ>0) ⊢ Prob ℝ>0 := do
  let weights ← Dirichlet.code 1 shapes
  return weights[0]

/-- The Beta sampler at two positive shapes. -/
@[trust_claim] ch def beta (first : ℝ>0) (second : ℝ>0) ⊢ Prob ℝ>0 := body

/-! ### The law -/

/-- The sampler's own context: the second shape above the first. -/
theorem betaEnvironment : Semantics.FirstOrderContext [.positive, .positive] :=
  ⟨.positive, .positive, True.intro⟩

/-- Reading the two shapes as reals is measurable. -/
theorem parameters_measurable :
    MeasurableMap betaEnvironment.space (Space.product borel borel)
      (fun input : Env Semantics.base [.positive, .positive] =>
        (input.2.1.val, input.1.val)) :=
  Space.pair_measurable
    (MeasurableMap.comp Semantics.positiveToReal_measurable
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
    (MeasurableMap.comp Semantics.positiveToReal_measurable (Space.first_measurable _ _))

/-- The Beta law at each pair of shapes, on the positive reals. -/
@[trust_claim] noncomputable def kernel : Kernel betaEnvironment.space Semantics.FirstOrder.positive.space :=
  (Analysis.Beta.kernel.precomp _ parameters_measurable).comap Gamma.inclusion

@[trust_claim] theorem kernel_apply (second first : Semantics.base.positive) :
    kernel (second, (first, ())) = (Analysis.Beta.law first.val second.val).comap Gamma.inclusion :=
  rfl

/-- Every Beta law on the positive reals is a probability measure. -/
@[trust_claim] theorem kernel_isProbability (input : Env Semantics.base [.positive, .positive]) :
    Measure.IsProbability (kernel input) := by
  obtain ⟨second, first, ⟨⟩⟩ := input
  rw [kernel_apply]
  constructor
  have total := congrArg (fun measure : Measure borel => measure Set.univ)
    (Analysis.Beta.law_comap_map first.property second.property)
  rw [Measure.map_apply _ _ _ borel.univ, Set.preimage_univ,
    (Analysis.Beta.law_isProbability _ _).univ_eq_one] at total
  exact total

/-- The Beta law at two shapes, as a quasi-Borel probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (environment [.positive, .positive]) (laws .prob (space .positive)) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.positive))
    (QuasiBorel.Hom.comp (Semantics.giryKernelValue kernel kernel_isProbability)
      (HigherOrder.toAtomicEnvironmentHom betaEnvironment))

/-- Reading the law back across the isomorphism recovers the kernel. -/
@[trust_claim] theorem value_toGiry (input : (environment [.positive, .positive]).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.positive) (value input)).val =
      kernel (HigherOrder.toAtomicEnvironment betaEnvironment input) :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

end RePPL.Distributions.Beta
