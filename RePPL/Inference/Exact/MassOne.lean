module
public import RePPL.Api
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Surface.Notation
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Blocks.Normalized
public import RePPL.Inference.Exact.Sampler.Law
public import RePPL.Inference.Exact.Integral.Kernel
public import RePPL.Inference.Core.Rules
import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Probability programs have mass one

A program of grade `prob` denotes a probability law at every input
(`FirstOrderInterpretation.kernel_isProbability`). Three rules read that fact
as answers, and each asks only for what the fact needs.

- `probabilityMass`: `Mass p` is the constant one wherever `p` is safe.
- `normalizedOfExact`: an `ExactSampler p` is a `NormalizedSampler p`. The mass
  it is offered is one wherever it is `p`'s mass, and normalizing a probability
  law leaves it as it is, so the sampler ignores the mass.
- `probabilityBindMass`: a bind whose continuation has grade `prob` has its
  source's mass. Every continuation law has mass one, so the integral of one
  against the bind is the integral of one against the source. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.MassOne

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Exact.Requests Exact.Plan Exact.Encoded Exact.Blocks.ExactBlock
open Probability.Measure Probability.Real
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty} {encoding : Encoding parameters environment}

def massOneRank : Core.Rules.PolicyRank := { category := .exact, value := 1600 }

def massOneSamplerRank : Core.Rules.PolicyRank := { category := .exactSampler, value := 1600 }

/-- The constant one, a mass that reads nothing. -/
ch def one over context ⊢ ℝ≥0 := 1

theorem one_pure {context : Ctx} : Core.Pure (one (context := context)) := rfl

theorem one_eval {context : Ctx} (input : Env base context) :
    ENNReal.finite ((one (context := context)).eval base one_pure input) = ENNReal.one := by
  simp only [one, phrase_eval]
  exact congrArg ENNReal.finite NNReal.ofRat_one

/-- The constant one means one at every environment. -/
theorem one_meaning {context : Ctx}
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    ENNReal.finite
        ((⟨one, one_pure⟩ : Exact.Law.Continuous.Law.Scalar context).eval input) =
      ENNReal.one := by
  simp (disch := safe) only [Exact.Law.Continuous.Law.Scalar.eval, one, meaning_simps]
  exact congrArg ENNReal.finite NNReal.ofRat_one

/-- Unit-mass rule (`Mass program`) for normalized `Prob` λCh programs at any
parameter encoding: delivers the constant scalar `1` without enumerating or
integrating, because every safe `Prob` law has total mass one.

Requires only `safe : Safe program Set.univ` (inferred automatically by
`safe`), with no first-order restriction on `context` or `ty`.

Surface usage: applied automatically by `derive` on `request z : Mass p` when
`p` has grade `Prob`, or invoked via `apply_rule probabilityMassAt`. -/
@[api rules, algorithm massOneRank, trust_claim] def probabilityMassAt {program : Code context .prob ty}
    {X : Core.Law.QSpace.{0}}
    {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context)}
    (safe : Meaning.Safe program Set.univ := by safe) :
    Exact.Law.Continuous.Law.IntegralAnswer encode program fun _ => ENNReal.one :=
  Exact.Law.Continuous.Law.integralAnswer program safe (value := fun _ => ENNReal.one)
    (fun x =>
      (Exact.Law.Continuous.Law.integral_one
        (Probability.QuasiBorel.Hom.comp
          (Ch.Meaning.Space.Monad.Laws.embed .prob (Ch.Meaning.Space.Types.space ty))
          (Ch.Meaning.Safe.Meaning.meaning program safe))
        (encode x)).trans
        (Probability.QuasiBorel.SFinite.ofProbability_univ _))
    ⟨⟨one, one_pure⟩, fun x => one_meaning (encode x)⟩

/-- `probabilityMassAt` read at an encoding. -/
@[macro_inline, trust_claim] def probabilityMass {program : Code context .prob ty}
    (safe : Meaning.Safe program Set.univ := by safe) :
    Encoded.MassAnswer parameters environment program encoding :=
  probabilityMassAt safe

/-- Lifting rule from `ExactSampler program` to `NormalizedSampler program`
for normalized `Prob` λCh programs: weakens the exact sampler beneath the
unused candidate-normalizer input, since normalizing a probability distribution
leaves it unchanged.

Takes one `ExactSampler` (`exactSamplerAt`) premise for `program` and
discharges `normalizedAt` at every encoded parameter without extra obligations.

Surface usage: applied automatically by `derive` on
`request s : NormalizedSampler p` when `p` has grade `Prob`, or invoked via
`apply_rule normalizedOfExact`. -/
@[api rules, conversion massOneSamplerRank, trust_claim] def normalizedOfExact {program : Code context .prob ty}
    {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context)}
    (sampler : Core.Law.LawAnswer
      (Exact.Sampler.Law.exactSamplerAt encode ty) program) :
    Core.Law.LawAnswer
      (Exact.Normalized.Law.normalizedAt encode ty) (program.weaken (.real .nonneg)) where
  exhibit := sampler.exhibit.weaken (.real .nonneg)
  holds := by
    obtain ⟨_, _, ⟨programSafe, rfl⟩, satisfied, ⟨samplerSafe, rfl⟩⟩ := sampler.holds
    let sourceSafe := Meaning.Safe.rename program (Renaming.weaken (.real .nonneg)) programSafe
    let drawnSafe := Meaning.Safe.rename sampler.exhibit (Renaming.weaken (.real .nonneg)) samplerSafe
    refine ⟨_, _, Core.Law.lawDenotation _ sourceSafe, ?_, ⟨drawnSafe, rfl⟩⟩
    apply (Exact.Normalized.Law.sat_normalizedAt_iff_normalize encode ty _ _).mpr
    intro point total _ ready
    have source := Meaning.Safe.Meaning.rename_at program programSafe
      (Renaming.weaken (.real .nonneg)) sourceSafe (total, encode point) (encode point)
      (fun _ => rfl)
    have drawn := Meaning.Safe.Meaning.rename_at sampler.exhibit samplerSafe
      (Renaming.weaken (.real .nonneg)) drawnSafe (total, encode point) (encode point)
      (fun _ => rfl)
    change (Probability.QuasiBorel.SFinite.ofProbability
      (Meaning.Safe.Meaning.meaning _ drawnSafe (total, encode point))).val = _
    rw [drawn]
    have same := congrArg (fun law => law.val) (satisfied point)
    refine same.trans ?_
    change _ = Measure.normalize (Probability.QuasiBorel.SFinite.ofProbability
      (Meaning.Safe.Meaning.meaning _ sourceSafe (total, encode point))).val ready
    exact (congrArg (fun law => (Probability.QuasiBorel.SFinite.ofProbability law).val)
      source).symm.trans (Measure.normalize_eq_self
        (Probability.QuasiBorel.SFinite.ofProbability_probability _)).symm

/-- A bind whose continuation is a safe probability program has its source's
mass. The exhibit is the source's mass. -/
@[trust_claim] def probabilityBindMass {first : Ty} {left : Grade}
    {X : Core.Law.QSpace}
    {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context)}
    {program : Code context left first} {body : Code (first :: context) .prob ty}
    (bodySafe : Meaning.Safe body Set.univ := by safe)
    (initial : Exact.Law.Continuous.Law.IntegralAnswer encode program (fun _ => ENNReal.one)) :
    Exact.Law.Continuous.Law.IntegralAnswer encode (.bind program body)
      (fun _ => ENNReal.one) where
  exhibit := initial.exhibit
  holds := by
    obtain ⟨sourceSafe, _⟩ := (Core.Law.sem_churchLaw_iff program initial.target).mp initial.denotation
    let safe := Meaning.Safe.bind sourceSafe bodySafe
    refine (Exact.Law.Continuous.Law.integralAnswer (.bind program body) safe
      (value := initial.witness) ?_ ⟨initial.exhibit, initial.realization⟩).holds
    intro parameter
    rw [lintegral_const, ENNReal.one_mul]
    change Probability.QuasiBorel.SFinite.mass _ _ = _
    rw [Meaning.Safe.Promote.bind_mass program body safe sourceSafe bodySafe]
    refine (lintegral_congr _ fun value => ?_).trans
      ((initial.integral sourceSafe parameter).symm.trans (initial.realization parameter))
    exact Probability.QuasiBorel.SFinite.ofProbability_univ _

end RePPL.Inference.Exact.MassOne

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
