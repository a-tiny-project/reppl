module
public import RePPL.Api
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Space.Primitive
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Retry.Rule
public import Probability.Analysis.Gamma.Rate
meta import Trust.Claim

@[expose] public section

/-! # The Gamma sampler and its law

`gamma shape rate` draws from the Gamma law with that shape and rate, on the
positive reals. It reads only uniform draws and retries without a budget, so it
never reports exhaustion.

At a shape `a ≥ 1` it runs Cheng's rejection sampler (`standard`) and divides
by the rate. An attempt draws `u` and `v`, proposes `x = a·exp(logit(u)/√a)`,
and accepts when

  `2·log u + log(1 − v) ≤ a − 2·log 2 + (a + √a)·logit(u)/√a − x`.

The guard `u > 0` keeps `log u` finite. The native uniform lies on `[0, 1)`, so
`1 − u` and `1 − v` are positive and the sampler never takes the logarithm of
zero. Below shape one, Cheng's envelope fails, so the sampler draws at `a + 1`
and multiplies by `exp(log(1 − u)/a)` for a fresh uniform `u` (`boost`).

The law is Probability's Gamma law carried to the positive reals (`kernel`), read
as a quasi-Borel law of the two parameters (`value`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Gamma.Code

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open Probability Probability.Measure Probability.Measure.Real Probability.Real

/-! Each logarithm reads a classified positive operand. An attempt rejects
`u = 0`, `u = 1` and `v = 1` before evaluating its logarithms. These endpoints
have Uniform measure zero. The boost rejects `u = 1` before its logarithm,
and its raw source promotes because that endpoint has measure zero. -/

/-- `inr ()` below shape one, where the sampler boosts. -/
ch def boosted (shape : ℝ>0) (rate : ℝ>0) ⊢ Unit ⊕ Unit :=
  if toReal shape < 1 then (inr () : Unit ⊕ Unit) else (inl () : Unit ⊕ Unit)

/-- The draw divided by the rate. -/
ch def directReturn (shape : ℝ>0) (rate : ℝ>0) (above : Unit) (x : ℝ>0) ⊢ Prob ℝ>0 := do
  return x / rate

/-- Cheng's test at positive operands `up = u`, `down = 1 − u` and
`toss = 1 − v`: the proposal on acceptance, `inl ()` on rejection. -/
ch def chengTest (shape : ℝ>0) (up : ℝ>0) (down : ℝ>0) (toss : ℝ>0) ⊢ Option ℝ>0 :=
  let offset := (log up - log down) / sqrt shape
  let point := (shape * exp offset : ℝ>0)
  if toReal shape - 2 * log (2 : ℝ>0) + (toReal shape + toReal (sqrt shape)) * offset -
      toReal point < 2 * log up + log toss then inl () else inr point

/-- The classified result of one pair of draws. Endpoint rejection is part
of this value, before the retry interprets acceptance. -/
ch def attemptValue (shape : ℝ>0) (u : 𝕀) (v : 𝕀) ⊢ Option ℝ>0 :=
  match toPositive? (toReal u) with
  | inl outside => (inl () : Option ℝ>0)
  | inr up => match toPositive? (1 - toReal u) with
    | inl outside => (inl () : Option ℝ>0)
    | inr down => match toPositive? (1 - toReal v) with
      | inl outside => (inl () : Option ℝ>0)
      | inr toss => chengTest shape up down toss

/-- One fresh second draw, after the first draw is bound. -/
ch def attemptSecond (shape : ℝ>0) (u : 𝕀) ⊢ Prob (Option ℝ>0) := do
  let v ← uniform
  return attemptValue

/-- One attempt: two uniform draws, the three classified operands, then the
Cheng test. -/
ch def attempt (shape : ℝ>0) ⊢ Prob (Option ℝ>0) := do
  let u ← uniform
  attemptSecond

/-- Cheng's sampler: the attempt retried until it accepts,
promoted. -/
@[trust_claim] ch def standard (shape : ℝ>0) ⊢ Prob ℝ>0 :=
  promote (retry attempt)

/-- At shape at least one: Cheng's draw at the shape. -/
ch def directCall (shape : ℝ>0) (rate : ℝ>0) (above : Unit) ⊢ Prob ℝ>0 := standard shape

/-- At shape at least one: Cheng's draw over the rate. -/
ch def direct (shape : ℝ>0) (rate : ℝ>0) (above : Unit) ⊢ Prob ℝ>0 := do
  let x ← directCall
  directReturn

/-- Below shape one: Cheng's draw at the shape plus one. -/
ch def boostCall (shape : ℝ>0) (rate : ℝ>0) (below : Unit) ⊢ Prob ℝ>0 := standard (shape + 1)

/-- The operand classified after the boost's fresh draw. -/
ch def boostRemainder (shape : ℝ>0) (rate : ℝ>0) (below : Unit) (x : ℝ>0) (u : 𝕀) ⊢ ℝ :=
  1 - toReal u

/-- Once the remainder is certified, the boost is a positive value. -/
ch def boostResult (shape : ℝ>0) (rate : ℝ>0) (below : Unit) (x : ℝ>0) (u : 𝕀)
    (remainder : ℝ>0) ⊢ Prob ℝ>0 :=
  pure (x * exp (log remainder / shape) / rate)

/-- The boost's finish rejects its endpoint before evaluating the logarithm. -/
ch def boostDraw (shape : ℝ>0) (rate : ℝ>0) (below : Unit) (x : ℝ>0) (u : 𝕀) ⊢ Measure ℝ>0 := do
  let remainder ← (match toPositive? boostRemainder with
    | inl endpoint => fail
    | inr positive => lift (pure positive))
  lift boostResult

/-- The draw times `exp(log(1 − u)/shape)` for a fresh uniform, over the rate.
The endpoint refusal has Uniform measure zero, so the raw source promotes. -/
@[trust_claim] ch def boostTail (shape : ℝ>0) (rate : ℝ>0) (below : Unit) (x : ℝ>0) ⊢
    Prob ℝ>0 :=
  promote (do
    let u ← uniform
    boostDraw)

/-- Below shape one: the boosted draw over the rate. -/
ch def boost (shape : ℝ>0) (rate : ℝ>0) (below : Unit) ⊢ Prob ℝ>0 := do
  let x ← boostCall
  boostTail

/-- The sampler's body: boost below shape one. -/
ch def body (shape : ℝ>0) (rate : ℝ>0) ⊢ Prob ℝ>0 :=
  match boosted with
  | inl above => direct
  | inr below => boost

/-- Draws a strictly positive continuous quantity (such as a Poisson event rate,
precision, or positive waiting time) from a Gamma distribution with `shape` and
`rate`, having mean `shape / rate` and variance `shape / rate²`.

Returns a `Prob ℝ>0` draw implemented using Marsaglia-Tsang rejection for
`shape ≥ 1` and the shape-boost reduction for `shape < 1`.

**Obligations.** Both `shape` and `rate` must have strictly positive type
`ℝ>0`. Promotion to `Prob ℝ>0` is kernel-proved over all positive parameters.

**Surface spelling.** `let g ← RePPL.Distributions.Gamma.Code.gamma shape rate`
inside a `ch def` `do`-block. -/
@[api distributions, trust_claim] ch def gamma (shape : ℝ>0) (rate : ℝ>0) ⊢ Prob ℝ>0 := body

/-! ### The law -/

/-- The sampler's own context: the rate above the shape. -/
theorem gammaEnvironment : Carrier.Space.FirstOrderContext [.real .positive, .real .positive] :=
  ⟨.real .positive, .real .positive, True.intro⟩

/-- The positive reals inside the line. -/
noncomputable abbrev inclusion :
    MeasurableEmbedding (Syntax.FirstOrder.real .positive).space borel :=
  MeasurableEmbedding.subtype (Ioi Construction.Dedekind.zero)
    (measurable_ioi Construction.Dedekind.zero)

/-- Reading the shape and the rate as reals is measurable. -/
theorem parameters_measurable :
    MeasurableMap gammaEnvironment.space (Space.product borel borel)
      (fun input : Env Carrier.Base.base [.real .positive, .real .positive] =>
        (input.2.1.val, input.1.val)) :=
  Space.pair_measurable
    (MeasurableMap.comp (Carrier.Scalar.real_inclusion_measurable .positive)
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
    (MeasurableMap.comp (Carrier.Scalar.real_inclusion_measurable .positive)
      (Space.first_measurable _ _))

/-- The Gamma law at each shape and rate, on the positive reals. -/
@[trust_claim] noncomputable def kernel :
    Kernel gammaEnvironment.space (Syntax.FirstOrder.real .positive).space :=
  (Analysis.Gamma.kernel.precomp _ parameters_measurable).comap inclusion

@[trust_claim] theorem kernel_apply (rate shape : Carrier.Base.base.Refined .positive) :
    kernel (rate, (shape, ())) = (Analysis.Gamma.law shape.val rate.val).comap inclusion :=
  rfl

/-- Every Gamma law on the positive reals is a probability measure. -/
@[trust_claim] theorem kernel_isProbability
    (input : Env Carrier.Base.base [.real .positive, .real .positive]) :
    Measure.IsProbability (kernel input) := by
  obtain ⟨rate, shape, ⟨⟩⟩ := input
  apply (Measure.comap_probability_iff (Analysis.Gamma.law shape.val rate.val) inclusion).mpr
  have range : Set.range inclusion.function = Ioi Construction.Dedekind.zero := by
    funext value
    apply propext
    exact ⟨fun ⟨point, equal⟩ => equal ▸ point.property, fun positive => ⟨⟨value, positive⟩, rfl⟩⟩
  rw [range]
  exact Analysis.Gamma.law_positive shape.property rate.property

/-- The Gamma law at a rate and shape, as a quasi-Borel probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (environment [.real .positive, .real .positive])
      (laws .prob (space (.real .positive))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.real .positive)))
    (QuasiBorel.Hom.comp (Carrier.Law.Giry.giryKernelValue kernel kernel_isProbability)
      (Meaning.FirstOrder.Values.toAtomicEnvironmentHom gammaEnvironment))

/-- Reading the law back across the isomorphism recovers the kernel. -/
@[trust_claim] theorem value_toGiry
    (input : (environment [.real .positive, .real .positive]).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
        (Syntax.FirstOrder.standardBorel (Syntax.FirstOrder.real .positive)) (value input)).val =
      kernel (Meaning.FirstOrder.Values.toAtomicEnvironment gammaEnvironment input) :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

end RePPL.Distributions.Gamma.Code
