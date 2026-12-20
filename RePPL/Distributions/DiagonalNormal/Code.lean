module
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Distributions.Normal.Polar.Reading
public import RePPL.Distributions.Normal.Density
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface.Notation
meta import Trust.Claim
meta import RePPL.Ch.Surface.Notation

@[expose] public section

/-! # The diagonal Normal sampler

`diagonalNormal θ` draws a vector `w ∈ ℝ^D` one lane at a time. Its parameter
`θ = (μ, ρ)` is a mean and a log scale per lane, both unconstrained, and lane
`d` calls the `gaussian` sampler at mean `μ_d` and variance `exp (2 ρ_d)`. The
sampler is one `vmap` of that call over the lanes' parameter pairs, so the
lanes are independent.

A proof reads the sampler through three named pieces (`diagonalNormal_eq`):
`lanes` tabulates the pairs `(μ_d, ρ_d)`, `laneArgument` is a pair's mean and
variance, and `lane` is the `gaussian` call at that argument (`lane_eq`). The
lanes and the argument are pure by computation. A lane is read through the
`gaussian` call's law domain (`laneReading`), and the sampler's law domain is
the `vmap` of it (`diagonalNormal_safe`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.DiagonalNormal.Code

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Meaning (Safe)
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Normal.Polar.Family.Kernel (gaussian)

/-- Draws a `D`-dimensional vector of independent Gaussian variables parameterized
by unconstrained means `μ` and log standard deviations `ρ`, commonly used as a
mean-field variational guide (approximation) for gradient-based inference.

Lane `d` draws independently from `N(μ_d, exp (2 ρ_d))` via `vmap` over the
tabulated `(μ_d, ρ_d)` pairs, with unconstrained real parameters `θ : ℝ^[D] × ℝ^[D]`
requiring no positivity constraints during optimization. -/
@[trust_claim] ch def diagonalNormal {D : Nat} (θ : ℝ^[D] × ℝ^[D]) ⊢ Prob (ℝ^[D]) :=
  vmap (tabulate fun (d : Fin [D]) => (θ.1[d], θ.2[d])) fun (p : ℝ × ℝ) =>
    gaussian (p.1, exp (2 * p.2))

/-- The parameter's type: a mean and a log scale per lane. -/
abbrev parameterType (D : Nat) : Ty := ty% ℝ^[D] × ℝ^[D]

/-- The parameter's carrier is first order. -/
theorem parameterOrder (D : Nat) : FirstOrder (parameterType D) :=
  .product (.tensor [D] (.real .all)) (.tensor [D] (.real .all))

/-- The sampler's own context, the parameter alone. -/
theorem parameterEnvironment (D : Nat) : FirstOrderContext [parameterType D] :=
  ⟨parameterOrder D, True.intro⟩

/-- The lanes' parameter pairs `(μ_d, ρ_d)`. -/
ch def lanes {D : Nat} (θ : ℝ^[D] × ℝ^[D]) ⊢ (ℝ × ℝ)^[D] :=
  tabulate fun (d : Fin [D]) => (θ.1[d], θ.2[d])

/-- A lane's `gaussian` argument: the pair's mean, and the variance
`exp (2 ρ)`. -/
ch def laneArgument {D : Nat} (θ : ℝ^[D] × ℝ^[D]) (p : ℝ × ℝ) ⊢ ℝ × ℝ>0 :=
  (p.1, exp (2 * p.2))

/-- One lane: the `gaussian` call at the lane's argument. -/
ch def lane {D : Nat} (θ : ℝ^[D] × ℝ^[D]) (p : ℝ × ℝ) ⊢ Prob ℝ :=
  gaussian (p.1, exp (2 * p.2))

/-- A lane is a call of `gaussian` at the lane's argument. -/
theorem lane_eq (D : Nat) :
    lane (D := D) =
      gaussian.subst (RePPL.Ch.Syntax.Binding.Assignment.cons (laneArgument (D := D))
        RePPL.Ch.Syntax.Binding.Assignment.nil).substitution :=
  rfl

theorem lanes_pure (D : Nat) : Pure (lanes (D := D)) := rfl

theorem laneArgument_pure (D : Nat) : Pure (laneArgument (D := D)) := rfl

/-- A lane's context: the lane's pair above the parameter. -/
theorem laneEnvironment (D : Nat) :
    FirstOrderContext [.product (.real .all) (.real .all), parameterType D] :=
  FirstOrderContext.cons (.product (.real .all) (.real .all)) (parameterEnvironment D)

noncomputable def laneArgumentEvidence (D : Nat) :
    ValueEvidence (laneEnvironment D) Normal.Polar.Proposal.parameterOrder
      (laneArgument (D := D)) :=
  (ValueEvidence.build? _ _ (laneArgument (D := D))).reconstruct ⟨laneArgument_pure D⟩

/-- A lane is read through the `gaussian` call's law domain. -/
@[trust_claim] theorem laneReading (D : Nat) :
    FirstOrderInterpretation (laneEnvironment D) (.real .all) (lane (D := D)) :=
  Normal.Polar.Reading.gaussianReading.subst (laneEnvironment D)
    (RePPL.Ch.Syntax.Binding.Assignment.cons (laneArgument (D := D))
      RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
    (fun boundVar =>
      Safe.of_pure
        ((Normal.Polar.Reading.callSubstitution_measurable (laneEnvironment D)
            (laneArgument (D := D)) (laneArgumentEvidence D)).pure
          boundVar)
        _)

/-- The sampler's law domain: its lanes are pure, and every lane is the
`gaussian` call. -/
@[trust_claim] theorem diagonalNormal_safe (D : Nat) :
    Safe (diagonalNormal (D := D)) Probability.Measure.Set.univ :=
  (FirstOrderInterpretation.vmap (e := parameterEnvironment D) (.product (.real .all) (.real .all))
    (lanes_pure D) (laneReading D)).safe

/-- The sampler is read through its law domain. -/
@[trust_claim] theorem diagonalNormalReading (D : Nat) :
    FirstOrderInterpretation (parameterEnvironment D) (.tensor [D] (.real .all))
      (diagonalNormal (D := D)) :=
  ⟨diagonalNormal_safe D⟩

end RePPL.Distributions.DiagonalNormal.Code
