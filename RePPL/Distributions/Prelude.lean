import RePPL.Ch.Surface.Notation
import RePPL.Distributions.Normal.Density
import RePPL.Ag.Continuous.Categorical
import RePPL.Distributions.Categorical.ADEV

/-! Named distributions as Church programs.

Each is an ordinary `ch def` over the one random primitive, Uniform on the unit
interval, so a program that draws from one is a Church program like any other.
`Tests/Notation.lean` checks each against the library term it replaces.

The bare `uniform` inside a program is still the primitive. `uniform a b` with
two arguments is the call below, since the primitive takes none.

Nothing on the `RePPL.lean` path imports this module, because it imports the
notation.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Prelude

open RePPL.Ch Normal

/-- A coin that shows `true` with probability `p`. It is `Code.flip p` by `rfl`. -/
ch def bernoulli (p : 𝕀) ⊢ Prob 𝔹 := do
  let u ← uniform
  return u < p

/-- The uniform law on `[a, b]`, an affine image of the primitive draw. -/
ch def uniform (a : ℝ) (b : ℝ) ⊢ Prob ℝ := do
  let u ← uniform
  return a + (b - a) * toReal u

/-- The normal law with mean `μ` and a positive standard deviation `σ`, by the
polar method. The variance `σ * σ` is positive, so the law is proved at every
argument. -/
ch def normal (μ : ℝ) (σ : ℝ>0) ⊢ Prob ℝ := Polar.Family.gaussian (μ, σ * σ)

/-- The categorical law on `count` lanes, uniform at zero total weight. `ch def`
takes no lane count, so this names the generated code (`Categorical.code_law`). -/
@[spelling] def categorical {context : Ctx} (count : Nat) [NeZero count]
    (weights : Val context (.tensor [count] .nnreal)) : Code context .prob (.index [count]) :=
  Categorical.code count weights

/-- The public call uses the canonical law, with no support premise. -/
@[church, trust_claim] theorem categorical_law {context : Ctx} (count : Nat) [NeZero count]
    {environment : Semantics.FirstOrderContext context} {weights : context ⊢ ℝ≥0^[count]}
    (evidence : Semantics.ValueEvidence environment (.tensor [count] .nnreal) weights)
    (interpretation : Semantics.Interpretation environment (.index [count]) (categorical count weights)) :
    ⟦interpretation⟧ = (Semantics.laneDraw count).precomp _ evidence.measurable :=
  Categorical.call_law count evidence interpretation

/-- Substitution transports a certified canonical summary, including its support. -/
@[church, trust_claim] noncomputable def categoricalSubstCall {source target : Ctx}
    (count : Nat) [NeZero count] (weights : source ⊢ ℝ≥0^[count]) (substitution : Substitution source target)
    {environment : Semantics.FirstOrderContext target} {side : Problib.Analysis.Real.Side}
    {loss : RePPL.Ag.Continuous.ADEV.Loss target (Semantics.FirstOrder.index [count]) side}
    (premise : (RePPL.Ag.Continuous.ADEV.adevBuild (Categorical.code count (weights.subst substitution))
      environment (.index [count]) loss).Premise) :
    RePPL.Ag.Continuous.ADEV.Built environment (.index [count]) ((categorical count weights).subst substitution) loss :=
  (Categorical.code_subst substitution weights).symm ▸
    (RePPL.Ag.Continuous.ADEV.adevBuild (Categorical.code count (weights.subst substitution))
      environment (.index [count]) loss).reconstruct premise

end RePPL.Distributions.Prelude
