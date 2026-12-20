module
public import RePPL.Inference.Exact.Law

public import RePPL.Inference.Exact.Encoded.LawHelpers
public import RePPL.Inference.Core.Algebra
public import Probability.QuasiBorel.SFinite.Probability.Normalize
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
meta import Trust.Claim

@[expose] public section

/-!
# Normalized sampling at the law

`normalizedAt` asks for probability code over one more variable, a candidate
normalizer, whose law is the target's rescaled by the reciprocal of its mass.
It asks this at every environment an encoding reaches and every normalizer
that is the target's mass there, when that mass is finite and nonzero.
Elsewhere the sampler is unconstrained. It is stated on the general meaning,
at any context and any result type.

It is not a new kind of statement: it is the exact-law request asked on the
sections where the guard holds (`Core.Request.sections` at `normalizerGuard`
and `normalizedView`). The rescaled law is Probability's `SFinite.rescale`, a
morphism of laws, so the view reads no proof of the guard; where the target is
normalizable
the sampler's measure is the measure-level `Measure.normalize`
(`sat_normalizedAt_iff_normalize`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Normalized.Law

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types

variable {context : Ctx} {X : Core.Law.QSpace}

/-- The guard of normalized sampling at a normalizer and a parameter: the
normalizer is the target's mass there, and that mass is finite and nonzero. -/
def normalizerGuard (encode : Hom X (environment context)) {result : Ty}
    (target : Core.Law.LawFamily (environment ((.real .nonneg) :: context)) (space result))
    (point : (space (.real .nonneg)).Carrier × X.Carrier) : Prop :=
  SFinite.mass (space result) (target (point.1, encode point.2)) = ENNReal.finite point.1 ∧
    Measure.IsNormalizable (target (point.1, encode point.2)).val

/-- The target's law at a normalizer and a parameter, rescaled to total mass
one. It reads no proof of the guard. -/
noncomputable def normalizedView (encode : Hom X (environment context)) {result : Ty}
    (target : Core.Law.LawFamily (environment ((.real .nonneg) :: context)) (space result))
    (point : (space (.real .nonneg)).Carrier × X.Carrier)
    (_ : normalizerGuard encode target point) : SFinite.Law (space result) :=
  SFinite.rescale (space result) (target (point.1, encode point.2))

/-- Request probability code that samples the normalized target at each
encoded parameter and correct normalizer. Both target and sampler receive an
extra first argument containing the candidate total mass. `encode` maps the
remaining parameter into the source environment.

The guard requires that the candidate equal the target's total mass at that
same environment and that the mass be finite and nonzero. Wherever it holds,
the sampler's law must equal the target rescaled to mass one. Elsewhere this
request imposes no equality with the target. `Core.Request.sections` applies
an exact-law request only at guarded inputs, while `lawInterface` requires the
exhibit to be probability code with a safe interpretation everywhere. -/
noncomputable def normalizedAt (encode : Hom X (environment context)) (result : Ty) :
    Core.Request (Core.Law.LawFamily (environment ((.real .nonneg) :: context)) (space result)) :=
  Core.Request.sections (normalizerGuard encode) (normalizedView encode)
    (Core.Algebra.exactLawRequest (Exact.Requests.semanticValue (SFinite.Law (space result))))
    (_root_.RePPL.Inference.Exact.Law.lawInterface ((.real .nonneg) :: context) result)
    (fun sampler point => sampler (point.1, encode point.2))

request_metadata {
  key := ``normalizedAt
  constant := `RePPL.Inference.Exact.Blocks.ExactBlock.NormalizedSampler
  form := { answer := `RePPL.Inference.Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer
            programs := #[`program] }
  construction := .law
  lawAnswer? := some `RePPL.Inference.Exact.Parameters.NormalizedAnswer
  printHeads := #[`RePPL.Inference.Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer]
  explanation := "Exact normalized Church sampler at each candidate normalizer equal to the target's mass, wherever the target is normalizable; elsewhere its probability law is unconstrained."
  reading := {
    noun := "a normalized sampler for `{program}`"
    run := "each run takes a candidate for the total mass and returns a value"
    returns := "a value `x : {value}`, given a candidate `z ≥ 0`"
    gloss := "For each choice of its parameters θ, `{program}` denotes a measure on `{value}`, \
      written ⟦`{program}` θ⟧. Write Z for its total mass. `{answer}` takes one input beyond \
      the parameters, a candidate `z` for Z. When `z` equals Z, and Z is finite and nonzero, \
      runs of `{answer}` are distributed as ⟦`{program}` θ⟧ divided by Z. For any other `z`, \
      and when Z is zero or infinite, the guarantee leaves the distribution of runs open." } }

request_facts {
  key := ``normalizedAt
  category := some .exactSampler }

/-- The guarded law-level normalized-sampling contract is equivalent to
ordinary normalization of measures. For every parameter `x` and finite
nonnegative candidate `total`, assume that `total` equals the target measure's
mass at `(total, encode x)` and that this measure is normalizable, meaning its
mass is finite and nonzero. The contract holds exactly when the sampler's
measure there equals `Measure.normalize` of that target.
`encode` maps parameters into environments, and `.val` reads a quasi-Borel law
as its underlying measure. The statement characterizes satisfaction. Delivery
of probability code is the request's separate realization obligation. -/
@[trust_claim] theorem sat_normalizedAt_iff_normalize (encode : Hom X (environment context))
    (result : Ty)
    (target sampler :
      Core.Law.LawFamily (environment ((.real .nonneg) :: context)) (space result)) :
    Core.Request.Sat (normalizedAt encode result) target sampler ↔
      ∀ (x : X.Carrier) (total : (space (.real .nonneg)).Carrier),
        (target (total, encode x)).val Set.univ = ENNReal.finite total →
          ∀ ready : Measure.IsNormalizable (target (total, encode x)).val,
            (sampler (total, encode x)).val =
              Measure.normalize (target (total, encode x)).val ready := by
  constructor
  · intro satisfied x total mass ready
    rw [← SFinite.rescale_eq_normalize _ ready]
    exact congrArg (fun law => law.val) (satisfied (total, x) ⟨mass, ready⟩)
  · intro satisfied point holds
    apply SFinite.Law.ext
    exact (satisfied point.2 point.1 holds.1 holds.2).trans
      (SFinite.rescale_eq_normalize _ holds.2).symm

/-- A normalized answer at one encoding answers at every encoding whose
environments the first reaches, with the same exhibit: the contract is read at
the environment, whichever parameter names it. -/
@[macro_inline, trust_claim] def reencode {Y : Core.Law.QSpace}
    {encode : Hom X (environment context)} {encode' : Hom Y (environment context)}
    {grade : Grade} {result : Ty} {program : Code ((.real .nonneg) :: context) grade result}
    (answer : Core.Law.LawAnswer (normalizedAt encode result) program)
    (covers : ∀ y, ∃ x, encode x = encode' y) :
    Core.Law.LawAnswer (normalizedAt encode' result) program where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realizes⟩ := answer.holds
    refine ⟨target, witness, denotes, ?_, realizes⟩
    apply (sat_normalizedAt_iff_normalize encode' result target witness).mpr
    intro y total
    obtain ⟨x, same⟩ := covers y
    rw [← same]
    exact (sat_normalizedAt_iff_normalize encode result target witness).mp satisfied x total

end RePPL.Inference.Exact.Normalized.Law
