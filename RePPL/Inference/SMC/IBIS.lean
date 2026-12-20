module

public import RePPL.Api
public import RePPL.Inference.SMC
public import RePPL.Inference.SMC.IBIS.Law
meta import Trust.Claim

@[expose] public section

/-! # IBIS over a plate of fixed schema

A shared value is drawn once from a prior, and every lane of a plate scores
its body at that value. IBIS is a particle filter with one row per lane. It
starts from a weighted sampler of the prior, and at each lane resamples when
the effective sample size falls below a threshold, then multiplies each
particle's weight by the body's mass at that lane. An optional refresh after
every lane moves the shared value by a kernel that leaves the prefix model
invariant.

`ibis` is the front end. Its rules are `ibisAt` and `ibisRefreshedAt`, stated
at the law (`SMC.IBIS.Law`).
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.IBIS

open Probability Probability.QuasiBorel
open Ch Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Space
open Exact.Law.Continuous.Law (IntegralAnswer)

variable {α : Type} {source : Measure.Space α} {context : Ctx} {shape : Shape}
  {argument shared ty : Ty} {environment : FirstOrderContext context}
  {encoding : Exact.Encoded.Encoding source environment}
  {values : Val (shared :: context) (.tensor shape argument)}
  {body : Code (argument :: shared :: context) .sfin ty}

/-- Iterated Batch Importance Sampling (IBIS) rule
(`WeightedSampler (collapse prior (vmap values body)) (count := count)`): turns
a plated model sharing parameter `prior` across a fixed-shape tensor `values`
into a sequential particle filter that resamples whenever effective sample size
falls below `threshold`, multiplies each particle's weight by `body`'s exact
mass at the current plate lane, and optionally applies a prefix-invariant MCMC
rejuvenation kernel `refresh`.

Takes explicit `threshold : NNRat`, safety/purity proofs for `prior`, `values`,
and `body`, a `WeightedSampler prior` premise `first`, a `Mass body` premise
`mass` over every lane, and an optional `InvariantSampler (platePrefix ...)`
premise `refresh`.

Surface usage inside `request pop : WeightedSampler model (count := n) := by`:
`apply_rule ibis (threshold := ...)` (optionally adding `(refresh := ...)`). -/
@[api rules, macro_inline] def ibis {count : Nat} [NeZero count] {prior : Code context .sfin shared}
    (threshold : Discrete.NNRat) (priorSafe : Ch.Meaning.Safe prior Measure.Set.univ)
    (valuesSafe : Ch.Meaning.Safe values Measure.Set.univ)
    (bodySafe : Ch.Meaning.Safe body Measure.Set.univ) (valuesPure : Pure values)
    (first : Weighted.Answer.Encoded.WeightedSamplerAnswer source environment prior encoding)
    (mass : IntegralAnswer
      (Hom.comp (laneEncoding valuesSafe)
        (Weighted.Law.extendEncoding shared
          (Weighted.Law.extendEncoding (.index shape)
            (Exact.Encoded.lawEncoding encoding.measurable))))
      body fun _ => Real.ENNReal.one)
    (refresh : Core.Rules.OptionalHole (Core.Law.LawAnswer
      (MCMC.Invariant.Law.invariantAt
        (Weighted.Law.extendEncoding (.index shape)
          (Exact.Encoded.lawEncoding encoding.measurable)) shared)
      (platePrefix prior values body)) := none) :
    Exact.Encoded.WeightedPopulationAnswer source environment count
      (Weighted.Estimators.Collapsed.Code.collapse prior (.vmap values body)) encoding :=
  match refresh with
  | none =>
      ibisAt threshold priorSafe valuesSafe bodySafe valuesPure
        (Templates.populationOfWeighted first) mass
  | some move =>
      ibisRefreshedAt threshold priorSafe valuesSafe bodySafe valuesPure
        (Templates.populationOfWeighted first) mass move

end RePPL.Inference.SMC.IBIS
