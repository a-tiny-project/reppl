module

public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Law
public import RePPL.Ch.Meaning.Square
meta import Trust.Claim
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Request

open Probability.Measure Probability.Measure.Real

/-- Request probability draws `(X, W)` that are properly weighted for a
target kernel at every input. The weight `W` is finite and nonnegative.
Reweighting the draw law by `W` and forgetting the weights must recover the
target measure, including its total mass. Equivalently, for every nonnegative
measurable `f`, the expectation of `W * f(X)` is the target integral of `f`.
The target may have zero mass and need not be a probability measure.
`delivery` specifies how an exhibit represents the kernel of pairs, while
`Plan.WeightedSampleLaw` supplies the mathematical condition. This is the
measurable-pair form of the population contract `SFinite.ProperlyWeightedLaw`
at population size one. -/
@[implicit_reducible] def weightedSamplerRequest {α β : Type} {input : Space α} {output : Space β}
    (delivery : Core.Request.Interface (Kernel input (Space.product output nonnegativeBorel))) :
    Core.Request (Kernel input output) :=
  Core.Request.request delivery Exact.Plan.WeightedSampleLaw

end RePPL.Inference.Weighted.Request

namespace RePPL.Inference.Exact.Law

open Probability Probability.QuasiBorel Probability.Real Probability.Measure
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Space.Monad Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types

section Weighted

/-- Request a weighted sampler at the environments an encoding reaches: at every
parameter `x`, draws with finite weights whose weighted law is the target's law
at `encode x`. This is proper weighting at count one, and the authority for
weighted sampling. It is the commuting square with the encoding as entry, the
target as source, the sampler as target and the weighted lane as exit
(`weightedSamplerAt_iff_commutes`), so the operations on squares
(`Ch.Meaning.Square`) are its composition rules. `WeightedSampler p` asks it at
an encoding's parameters (`Algorithms.Requests.Encoded.WeightedSamplerAnswer`),
and derive's `weighted` cells are stated there. The kernel request
(`Requests.Weighted.weightedSamplerRequest`) is its view at first-order types,
read back by `Requests.Weighted.Law.weightedSampler_counted`. -/
noncomputable def weightedSamplerAt {context : Ctx} {X : Core.Law.QSpace} (encode : Hom X (environment context))
    (result : Ty) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  Core.Request.request (lawInterface context (.product result (.real .nonneg)))
    fun target sampler =>
      ∀ x,
        SFinite.bind (sampler (encode x)) (SFinite.weightedLane (space result)) =
          target (encode x)

@[trust_claim] theorem weightedSamplerAt_iff_commutes {context : Ctx} {X : Core.Law.QSpace}
    (encode : Hom X (environment context)) {result : Ty}
    (target : Core.Law.LawFamily (environment context) (space result))
    (sampler : Core.Law.LawFamily (environment context) (space (.product result (.real .nonneg)))) :
    Core.Request.Sat (weightedSamplerAt encode result) target sampler ↔
      ∀ x, Ch.Meaning.Square.Commutes (Hom.comp (SFinite.unit _) encode) target
        (Hom.comp sampler encode) (SFinite.weightedLane (space result)) x := by
  refine forall_congr' fun x => ?_
  show _ ↔ SFinite.bind (SFinite.pure _ (encode x)) target = _
  rw [SFinite.pure_bind]
  exact eq_comm

/-- Request a weighted sampler at every environment: `weightedSamplerAt` at the
identity. -/
noncomputable def weightedSamplerEverywhere (context : Ctx) (result : Ty) :
    Core.Request (Core.Law.LawFamily (environment context) (space result)) :=
  weightedSamplerAt (Hom.identity (environment context)) result

request_facts {
  key := ``weightedSamplerEverywhere
  category := some .weightedDraw
  schema? := some .weighted }

/-- Surface request name for a properly weighted sampler of a λCh `Measure`
program: delivers normalized `Prob` code returning `(x, w)` with finite
nonnegative weight `w` whose expected weighted point mass equals the target's
unnormalized law (including absolute scale and zero mass). With `(count := n)`
(`n > 0`), delivers a population of `n` weighted particles whose expected
weighted empirical measure equals the target.

An answer discharges safe denotation of the target, safe `Prob` denotation of
the delivered sampler, and proper weighting at every encoded parameter
(establishing unbiasedness of `w · f(x)` for every nonnegative measurable `f`,
without claiming low variance).

Surface syntax: `request s : WeightedSampler p := derive` (elaborating to
`Algorithms.Requests.Encoded.WeightedSamplerAnswer`) or
`request pop : WeightedSampler p (count := n) := by apply_rule smc ...`. -/
@[api requests]
def _root_.RePPL.Inference.Weighted.Request.WeightedSampler :
    Core.RequestMetadata.State.Algorithms.Command.RequestName :=
  {}

request_metadata {
  key := ``weightedSamplerAt
  constant := `RePPL.Inference.Weighted.Request.WeightedSampler
  form := { answer := `RePPL.Inference.Weighted.Answer.Encoded.WeightedSamplerAnswer
            programs := #[`target] }
  construction := .law
  lawAnswer? := some `RePPL.Inference.Exact.Parameters.WeightedAnswer
  printHeads := #[`RePPL.Inference.Weighted.Answer.Encoded.WeightedSamplerAnswer]
  explanation := "Church probability draws at every parameter properly weighted for the target's unnormalized measure, preserving its mass including zero."
  reading := {
    noun := "a weighted sampler for `{program}`"
    run := "each run returns a value and a nonnegative weight"
    returns := "a value `x : {value}` and a weight `w ≥ 0`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. Runs of `{answer}` estimate integrals against this measure: \
      for any measurable `f ≥ 0`, the average of `w · f(x)` over runs is an unbiased \
      estimate of ∫ f d⟦`{program}` θ⟧, and with `f = 1` the average weight estimates the \
      total mass." } }

request_facts {
  key := ``weightedSamplerAt
  category := some .weightedDraw
  schema? := some .weighted }

@[trust_claim] theorem weightedSamplerEverywhere_iff_counted {context : Ctx} {result : Ty}
    (target : Core.Law.LawFamily (environment context) (space result))
    {sampler : Code context .prob (.product result (.real .nonneg))}
    (safe : Safe sampler Measure.Set.univ) :
    Core.Request.Sat (weightedSamplerEverywhere context result) target
        (Hom.comp (Laws.embed .prob _) (meaning sampler safe)) ↔
      ∀ input, SFinite.ProperlyWeightedLaw 1 Nat.one_pos (target input)
        (Probability.map (SFinite.singletonPopulation (space result)) (meaning sampler safe input)) := by
  constructor
  · intro weighted input
    exact (SFinite.properlyWeightedLaw_one_iff _ _).mpr (weighted input)
  · intro weighted input
    exact (SFinite.properlyWeightedLaw_one_iff _ _).mp (weighted input)

@[trust_claim] theorem weightedSampler_counted {context : Ctx} {grade : Grade} {result : Ty}
    {source : Code context grade result}
    (answer : Core.Law.LawAnswer
      (weightedSamplerEverywhere context result) source)
    (safe : Safe answer.exhibit Measure.Set.univ) :
    ∀ input, SFinite.ProperlyWeightedLaw 1 Nat.one_pos (answer.target input)
      (Probability.map (SFinite.singletonPopulation (space result))
        (meaning answer.exhibit safe input)) := by
  have weighted := answer.satisfaction
  obtain ⟨_, realizes⟩ := answer.realization
  rw [realizes] at weighted
  exact (weightedSamplerEverywhere_iff_counted answer.target safe).mp weighted

end Weighted

end RePPL.Inference.Exact.Law
