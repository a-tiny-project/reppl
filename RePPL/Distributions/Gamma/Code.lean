import RePPL.Ch.Surface
import RePPL.Ch.HigherOrder.Primitive
import RePPL.Ch.HigherOrder.FirstOrder
import Problib.Analysis.Gamma.Rate
import Trust.Claim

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

The law is Problib's Gamma law carried to the positive reals (`kernel`), read
as a quasi-Borel law of the two parameters (`value`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Gamma

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.Measure Problib.Measure.Real Problib.Real

/-! ### Cheng's sampler -/

/-- The guard: a proposal needs `u > 0`. -/
ch def gate (shape : ℝ>0) (u : 𝕀) (v : 𝕀) ⊢ Unit ⊕ Unit :=
  if 0 < toReal u then (inr () : Unit ⊕ Unit) else (inl () : Unit ⊕ Unit)

/-- Cheng's test at the shape and the two draws: the proposal on acceptance,
`inl ()` on rejection. -/
ch def test (shape : ℝ>0) (u : 𝕀) (v : 𝕀) (inside : Unit) ⊢ Prob (Option ℝ>0) := do
  let head ← log (toReal u)
  let tail ← log (1 - toReal u)
  let coin ← log (1 - toReal v)
  let two ← log 2
  let offset := (head - tail) / toReal (sqrt shape)
  let point := shape * exp offset
  return if toReal shape - 2 * two + (toReal shape + toReal (sqrt shape)) * offset - toReal point <
      2 * head + coin then inl () else inr point

/-- One attempt: two uniform draws, the guard, then the test. -/
ch def attempt (shape : ℝ>0) ⊢ Prob (Option ℝ>0) := do
  let u ← uniform
  let v ← uniform
  (match gate with
    | inl outside => pure (inl () : Option ℝ>0)
    | inr inside => test)

/-- Cheng's sampler: the attempt retried until it accepts. Its law is the Gamma
law at rate one when the shape is at least one. -/
@[trust_claim] ch def standard (shape : ℝ>0) ⊢ Prob ℝ>0 := loop attempt

/-! ### The public sampler -/

/-- `inr ()` below shape one, where the sampler boosts. -/
ch def boosted (shape : ℝ>0) (rate : ℝ>0) ⊢ Unit ⊕ Unit :=
  if toReal shape < 1 then (inr () : Unit ⊕ Unit) else (inl () : Unit ⊕ Unit)

/-- At shape at least one: Cheng's draw at the shape. -/
ch def directCall (shape : ℝ>0) (rate : ℝ>0) (above : Unit) ⊢ Prob ℝ>0 := standard shape

/-- The draw divided by the rate. -/
ch def directReturn (shape : ℝ>0) (rate : ℝ>0) (above : Unit) (x : ℝ>0) ⊢ Prob ℝ>0 := do
  return x / rate

/-- At shape at least one: Cheng's draw over the rate. -/
ch def direct (shape : ℝ>0) (rate : ℝ>0) (above : Unit) ⊢ Prob ℝ>0 := do
  let x ← directCall
  directReturn

/-- Below shape one: Cheng's draw at the shape plus one. -/
ch def boostCall (shape : ℝ>0) (rate : ℝ>0) (below : Unit) ⊢ Prob ℝ>0 := standard (shape + 1)

/-- The draw times `exp(log(1 − u)/shape)` for a fresh uniform, over the rate. -/
ch def boostTail (shape : ℝ>0) (rate : ℝ>0) (below : Unit) (x : ℝ>0) ⊢ Prob ℝ>0 := do
  let u ← uniform
  let l ← log (1 - toReal u)
  return x * exp (l / shape) / rate

/-- Below shape one: the boosted draw over the rate. -/
ch def boost (shape : ℝ>0) (rate : ℝ>0) (below : Unit) ⊢ Prob ℝ>0 := do
  let x ← boostCall
  boostTail

/-- The sampler's body: boost below shape one. -/
ch def body (shape : ℝ>0) (rate : ℝ>0) ⊢ Prob ℝ>0 :=
  match boosted with
  | inl above => direct
  | inr below => boost

/-- The Gamma sampler at a positive shape and rate. -/
@[trust_claim] ch def gamma (shape : ℝ>0) (rate : ℝ>0) ⊢ Prob ℝ>0 := body

/-! ### The law -/

/-- The sampler's own context: the rate above the shape. -/
theorem gammaEnvironment : Semantics.FirstOrderContext [.positive, .positive] :=
  ⟨.positive, .positive, True.intro⟩

/-- The positive reals inside the line. -/
noncomputable abbrev inclusion :
    MeasurableEmbedding Semantics.FirstOrder.positive.space borel :=
  MeasurableEmbedding.subtype (Ioi Construction.Dedekind.zero)
    (measurable_ioi Construction.Dedekind.zero)

/-- Reading the shape and the rate as reals is measurable. -/
theorem parameters_measurable :
    MeasurableMap gammaEnvironment.space (Space.product borel borel)
      (fun input : Env Semantics.base [.positive, .positive] =>
        (input.2.1.val, input.1.val)) :=
  Space.pair_measurable
    (MeasurableMap.comp Semantics.positiveToReal_measurable
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
    (MeasurableMap.comp Semantics.positiveToReal_measurable (Space.first_measurable _ _))

/-- The Gamma law at each shape and rate, on the positive reals. -/
@[trust_claim] noncomputable def kernel : Kernel gammaEnvironment.space Semantics.FirstOrder.positive.space :=
  (Analysis.Gamma.kernel.precomp _ parameters_measurable).comap inclusion

@[trust_claim] theorem kernel_apply (rate shape : Semantics.base.positive) :
    kernel (rate, (shape, ())) = (Analysis.Gamma.law shape.val rate.val).comap inclusion :=
  rfl

/-- Every Gamma law on the positive reals is a probability measure. -/
@[trust_claim] theorem kernel_isProbability (input : Env Semantics.base [.positive, .positive]) :
    Measure.IsProbability (kernel input) := by
  obtain ⟨rate, shape, ⟨⟩⟩ := input
  apply (Measure.comap_probability_iff (Analysis.Gamma.law shape.val rate.val) inclusion).mpr
  have range : Set.range inclusion.function =
      Ioi Construction.Dedekind.zero := by
    funext value
    apply propext
    exact ⟨fun ⟨point, equal⟩ => equal ▸ point.property, fun positive => ⟨⟨value, positive⟩, rfl⟩⟩
  rw [range]
  exact Analysis.Gamma.law_positive shape.property rate.property

/-- The Gamma law at a rate and shape, as a quasi-Borel probability law. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (environment [.positive, .positive]) (laws .prob (space .positive)) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.StandardBorel.ofGiryHom
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.positive))
    (QuasiBorel.Hom.comp (Semantics.giryKernelValue kernel kernel_isProbability)
      (HigherOrder.toAtomicEnvironmentHom gammaEnvironment))

/-- Reading the law back across the isomorphism recovers the kernel. -/
@[trust_claim] theorem value_toGiry (input : (environment [.positive, .positive]).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry
      (Semantics.FirstOrder.standardBorel Semantics.FirstOrder.positive) (value input)).val =
      kernel (HigherOrder.toAtomicEnvironment gammaEnvironment input) :=
  congrArg Subtype.val (QuasiBorel.Probability.StandardBorel.toGiry_ofGiry _ _)

end RePPL.Distributions.Gamma
