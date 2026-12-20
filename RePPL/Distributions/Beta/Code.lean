module

public import RePPL.Api
public import RePPL.Distributions.Dirichlet.Code
public import RePPL.Distributions.Gamma.Code
public import RePPL.Ch.Surface.Notation
public import Probability.Analysis.Beta.Density
meta import Trust.Claim

@[expose] public section

/-! # The Beta draw as a Gamma ratio, and its law

`gammaRatio first second` draws from the Beta law with those shapes, on the
positive reals. It is the implementation of the Beta sampler `beta`, which reads
the draw on the unit interval (`Beta.Unit`). It draws Dirichlet weights on two
lanes, the first shape on lane zero (`shapes`), and returns lane zero. The
Dirichlet sampler draws two rate-one Gamma variates and divides each by their
total, so the draw is `X/(X+Y)` for independent `X ~ Gamma(first, 1)` and
`Y ~ Gamma(second, 1)`.

The sampler reads only Gamma's uniform draws, retries without a budget inside
each Gamma draw, and never reports exhaustion.

The law is Probability's Beta law carried to the positive reals (`kernel`), read as
a quasi-Borel law of the two shapes (`value`). The Beta law gives the
nonpositive half line no mass, so the positive reals carry all of it.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Beta.Code

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open Probability Probability.Measure Probability.Measure.Real Probability.Real

/-- The two shapes as weights on two lanes, the first shape on lane zero. -/
def shapes : Val [.real .positive, .real .positive] (Dirichlet.Code.Weights 1) :=
  ch% first, second ⊢ tabulate fun lane =>
    if lane == Dirichlet.Code.lane 0 then first else second

/-- The Dirichlet draw at the two shapes, read at lane zero. -/
ch def body (first : ℝ>0) (second : ℝ>0) ⊢ Prob ℝ>0 := do
  let weights ← Dirichlet.Code.code 1 shapes
  return weights[0]

/-- Draws a random probability or proportion in `(0, 1)` from a Beta distribution
with pseudo-count shape parameters `first` (successes) and `second` (failures),
commonly used as a prior over unknown coin biases or response probabilities.

Implemented on the positive reals (`Prob ℝ>0`) as lane `0` of a two-category
Dirichlet ratio of independent Gamma draws. Use `Beta.Code.beta` when a
unit-interval (`𝕀`) return type is required.

**Obligations.** Both `first` and `second` must have strictly positive type
`ℝ>0`. No additional side conditions are needed for probability grade.

**Surface spelling.** `let p ← RePPL.Distributions.Beta.Code.gammaRatio a b`
inside a `ch def` `do`-block. -/
@[api distributions, trust_claim] ch def gammaRatio (first : ℝ>0) (second : ℝ>0) ⊢ Prob ℝ>0 := body

/-! ### The law -/

/-- The sampler's own context: the second shape above the first. -/
theorem betaEnvironment : Carrier.Space.FirstOrderContext [.real .positive, .real .positive] :=
  ⟨.real .positive, .real .positive, True.intro⟩

/-- Reading the two shapes as reals is measurable. -/
theorem parameters_measurable :
    MeasurableMap betaEnvironment.space (Space.product borel borel)
      (fun input : Env Carrier.Base.base [.real .positive, .real .positive] =>
        (input.2.1.val, input.1.val)) :=
  Space.pair_measurable
    (MeasurableMap.comp (Carrier.Scalar.real_inclusion_measurable .positive)
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
    (MeasurableMap.comp (Carrier.Scalar.real_inclusion_measurable .positive)
      (Space.first_measurable _ _))

/-- The Beta law at each pair of shapes, on the positive reals. -/
@[trust_claim] noncomputable def kernel :
    Kernel betaEnvironment.space (Syntax.FirstOrder.real .positive).space :=
  (Analysis.Beta.kernel.precomp _ parameters_measurable).comap Gamma.Code.inclusion

@[trust_claim] theorem kernel_apply (second first : Carrier.Base.base.Refined .positive) :
    kernel (second, (first, ())) =
      (Analysis.Beta.law first.val second.val).comap Gamma.Code.inclusion :=
  rfl

/-- Every Beta law on the positive reals is a probability measure. -/
@[trust_claim] theorem kernel_isProbability
    (input : Env Carrier.Base.base [.real .positive, .real .positive]) :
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
    QuasiBorel.Hom (environment [.real .positive, .real .positive])
      (laws .prob (space (.real .positive))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.real .positive)))
    (QuasiBorel.Hom.comp (Carrier.Law.Giry.giryKernelValue kernel kernel_isProbability)
      (Meaning.FirstOrder.Values.toAtomicEnvironmentHom betaEnvironment))

/-- Reading the law back across the isomorphism recovers the kernel. -/
@[trust_claim] theorem value_toGiry
    (input : (environment [.real .positive, .real .positive]).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
        (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.real .positive)) (value input)).val =
      kernel (Meaning.FirstOrder.Values.toAtomicEnvironment betaEnvironment input) :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

end RePPL.Distributions.Beta.Code
