module
meta import RePPL.Inference.Core.Rules
public import RePPL.Inference.Core.Rules

public import RePPL.Api
public import RePPL.Inference.Exact.Encoded.Observable
public import RePPL.Inference.Exact.Enumerate.Walk
public import RePPL.Inference.Exact.Enumerate.Pick
public import RePPL.Inference.Exact.Sampling.RuntimeBoolean
public import RePPL.Inference.Exact.Sampling.RuntimeRows
public import RePPL.Inference.Exact.Blocks.TableBlock
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Exact.Enumerated

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Requests Exact.Encoded Exact.Enumerate.Discrete Exact.Enumerate Exact.Enumerate.Walk Exact.Enumerate.ListOps
open Probability.Measure Probability.Real

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
  {encoding : Encoding parameters environment}

def enumeratedRank : Core.Rules.PolicyRank := { category := .exact, value := 400 }

def enumeratedSamplerRank : Core.Rules.PolicyRank := { category := .exactSampler, value := 400 }

def enumeratedRowsSamplerRank : Core.Rules.PolicyRank := { category := .exactSampler, value := 350 }

/-- Constructs a normalized sampler from a certified table of weighted outcomes.
`point` supplies the fallback outcome for an empty table. The normalized-sampler
contract applies when the source measure is normalizable. -/
@[trust_claim] noncomputable def enumeratedSampler
    (result : FirstOrder ty := by first | assumption | first_order)
    (point : Point ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.Point.infer _).get (by decide))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _) :
    Blocks.ExactBlock.Encoded.NormalizedAnswer parameters environment block encoding :=
  Sampling.RuntimeRows.sampler result point emission.property

/-- Constructs a normalized Boolean sampler from a certified enumeration of
the source measure. Its contract applies when that measure is normalizable. -/
@[trust_claim] noncomputable def enumeratedBooleanSampler
    {source : Code context grade .bool}
    (emission : {code : Val context (Accum listCarrier .bool) // Emits listCarrier source code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _) :
    Blocks.ExactBlock.Encoded.NormalizedAnswer parameters environment source encoding :=
  Sampling.RuntimeBoolean.sampler listCarrier emission.property

/-- Constructs an exact mass answer by summing the weights of a certified
enumeration. `result` supplies the first-order interpretation of the outcomes. -/
@[trust_claim] noncomputable def enumeratedMass
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (result : FirstOrder ty := by first | assumption | first_order) :
    Encoded.MassAnswer parameters environment block encoding :=
  Blocks.TableBlock.tableMass (emission.property.certificate result result.total)

/-- Exact nonnegative integral rule from a certified finite enumeration: folds
`weight · test(outcome)` over the emitted rows to deliver a pure finite scalar
answering `Encoded.IntegralAnswer` against `block`'s unnormalized law.

Requires a pure nonnegative λCh expression `test`, measurability of the
semantic `integrand`, `reads` equating `test`'s evaluation with `integrand`,
and a certified `Walk.tableOf` emission.

Surface usage: underlying rule for `enumeratedExpectationAt`. Surface users
write `request m : Integral block obs := derive` rather than supplying
semantic `integrand` and `reads` proofs directly. -/
@[api rules, trust_claim] noncomputable def enumeratedIntegral
    {integrand : (Ch.Meaning.Space.Types.space ty).Carrier → ENNReal}
    (test : Val (ty :: context) (.real .nonneg)) (testPure : Core.Pure test := by rfl)
    (measurable : ENNRealMeasurable
      (Probability.QuasiBorel.Space.toMeasurable (Ch.Meaning.Space.Types.space ty)) integrand)
    (reads : ∀ outcome input,
      ENNReal.finite (test.eval base testPure (outcome, input)) =
        integrand (Ch.Meaning.Space.Comparison.ofAtomic result outcome))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _) :
    Encoded.IntegralAnswer parameters environment block integrand encoding :=
  Blocks.TableBlock.tableIntegral (emission.property.certificate result result.total) testPure
    integrand measurable reads

export Observable (testRenaming testIn testIn_pure)

@[trust_claim] theorem testIn_reads {ty : Ty} {context : Ctx} (test : Val [ty] (.real .nonneg))
    (pure : Core.Pure test) (outcome : ty.denote base) (input : Env base context) :
    ENNReal.finite ((testIn test context).eval base (testIn_pure pure) (outcome, input)) =
      Observable.churchIntegrand test pure outcome :=
  congrArg ENNReal.finite
    (congrFun (Phrase.eval_rename base test testRenaming (testIn_pure pure)) (outcome, input))

/-- Constructs an exact integral answer for a pure nonnegative λCh test
by summing its values against the weights of a certified enumeration. The
answer integrates against the source measure, without normalizing it. -/
@[trust_claim] noncomputable def enumeratedExpectation
    (test : Val [ty] (.real .nonneg)) (testPure : Core.Pure test := by rfl)
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (result : FirstOrder ty := by first | assumption | first_order) :
    Encoded.ObservableIntegralAnswer parameters environment block test testPure encoding :=
  enumeratedIntegral (result := result) (testIn test context) (testIn_pure testPure)
    (Observable.lawIntegrand_measurable test testPure)
    (fun outcome input => (testIn_reads test testPure outcome input).trans
      (Exact.Integral.Kernel.lawIntegrand_ofAtomic result test testPure outcome).symm)
    emission

section Law

variable {X : Core.Law.QSpace.{0}}
  {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context)}

/-- Law-level conditional normalized-sampler rule (`NormalizedSampler block`)
from finite runtime enumeration at any parameter encoding: draws from the
prepared row table proportionally to weights, yielding the exact normalized law
whenever total mass is finite and nonzero.

Requires `FirstOrder ty`, a fallback `Point ty`, a certified `Walk.tableOf`
emission, and `FirstOrderContext context` (all inferred automatically).

Surface usage: selected automatically by `derive` on
`request s : NormalizedSampler block` (and inside `exactBlock` /
`invariantRefresh`), or applied via `apply_rule enumeratedSamplerAt`. -/
@[api rules, algorithm enumeratedRowsSamplerRank, trust_claim] noncomputable def enumeratedSamplerAt
    (result : FirstOrder ty := by first | assumption | first_order)
    (point : Point ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.Point.infer _).get (by decide))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (inputs : FirstOrderContext context := by first_order_context) :
    Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode ty)
      (block.weaken (.real .nonneg)) :=
  Exact.Normalized.Law.reencode
    (enumeratedSampler (encoding := Encoding.closed inputs) result point emission)
    (closed_covers inputs encode)

/-- Specialized law-level conditional normalized-sampler rule
(`NormalizedSampler source`) for enumerable Boolean programs at any parameter
encoding: normalizes the accumulated true/false weights directly into a
Bernoulli draw.

Requires a certified `Walk.tableOf` emission on `.bool` and
`FirstOrderContext context` (both inferred automatically).

Surface usage: selected automatically by `derive` ahead of
`enumeratedSamplerAt` on Boolean `NormalizedSampler` goals, or applied via
`apply_rule enumeratedBooleanSamplerAt`. -/
@[api rules, algorithm enumeratedSamplerRank, trust_claim] noncomputable def enumeratedBooleanSamplerAt
    {source : Code context grade .bool}
    (emission : {code : Val context (Accum listCarrier .bool) // Emits listCarrier source code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (inputs : FirstOrderContext context := by first_order_context) :
    Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode .bool)
      (source.weaken (.real .nonneg)) :=
  Exact.Normalized.Law.reencode
    (enumeratedBooleanSampler (encoding := Encoding.closed inputs) emission)
    (closed_covers inputs encode)

/-- Law-level exact total-mass rule (`Mass block`) from finite runtime
enumeration at any parameter encoding: sums all emitted row weights into a pure
finite nonnegative λCh scalar equal to `block`'s unnormalized total mass
(including zero mass).

Requires a certified `Walk.tableOf` emission and first-order carrier witnesses
for `ty` and `context` (all inferred automatically).

Surface usage: selected automatically by `derive` on `request z : Mass block`,
or invoked explicitly via `apply_rule enumeratedMassAt`. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedMassAt
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (result : FirstOrder ty := by first | assumption | first_order)
    (inputs : FirstOrderContext context := by first_order_context) :
    Exact.Law.Continuous.Law.IntegralAnswer encode block fun _ => ENNReal.one :=
  Exact.Integral.Law.reencode
    (enumeratedMass (encoding := Encoding.closed inputs) emission result)
    (closed_covers inputs encode)

/-- Law-level exact nonnegative observable integral rule (`Integral block test`)
from finite runtime enumeration at any parameter encoding: sums
`weight · test(outcome)` over the emitted rows against `block`'s unnormalized
law (not normalized unless `block` has mass one).

Requires a pure nonnegative λCh observable `test` (`testPure := by rfl`), a
certified `Walk.tableOf` emission, and first-order witnesses for `ty` and
`context` (all inferred automatically).

Surface usage: selected automatically by `derive` on
`request m : Integral block obs`, or invoked via
`apply_rule enumeratedExpectationAt`. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedExpectationAt
    (test : Val [ty] (.real .nonneg)) (testPure : Core.Pure test := by rfl)
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (result : FirstOrder ty := by first | assumption | first_order)
    (inputs : FirstOrderContext context := by first_order_context) :
    Exact.Law.Continuous.Law.IntegralAnswer encode block
      (Observable.lawIntegrand test testPure) :=
  Exact.Integral.Law.reencode
    (enumeratedExpectation (encoding := Encoding.closed inputs) test testPure emission result)
    (closed_covers inputs encode)

end Law

end RePPL.Inference.Exact.Enumerated
