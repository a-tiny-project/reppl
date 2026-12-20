module
meta import RePPL.Inference.Core.Rules
public import RePPL.Inference.Core.Rules
public meta import RePPL.Inference.Core.Answer.Producer

public import RePPL.Api
public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.Weighted.Blocks.TableBlock
public import RePPL.Inference.Weighted.ExactBlock.Rewrite
public meta import RePPL.Inference.Weighted.ExactBlock.Rewrite
meta import Trust.Claim
public import RePPL.Inference.Weighted.Blocks.RuntimeBlock

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Exact.Enumerated

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Exact.Requests Exact.Encoded Exact.Enumerate.Discrete Exact.Enumerate Exact.Enumerate.Walk Exact.Enumerate.ListOps
open Probability.Measure Probability.Real

variable {α : Type} {parameters : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}
  {encoding : Encoding parameters environment}

def enumeratedBlockRank : Core.Rules.PolicyRank := { category := .weightedDraw, value := 750 }

def enumeratedBooleanBlockRank : Core.Rules.PolicyRank := { category := .weightedDraw, value := 800 }

/-- Constructs a properly weighted sampler from code that enumerates the
source's weighted outcomes at runtime. `emission` contains a pure table
expression and an `Emits` proof: in every first-order environment, the measure
represented by its rows equals the source program's measure. `point` supplies
a pure fallback outcome for an empty table. A nonempty zero-mass table
returns its last row with weight zero. The first-order result and context carriers support the measure interpretation, and `encoding`
selects the environments covered by the requested answer.

The delivered code prepares the rows once, draws proportionally to their
weights at positive total, and returns their total as the weight. Its weighted
expectations equal integrals against the source measure. Default arguments
attempt to construct the fallback and emission proof by enumeration rules.
They do not require the table's runtime entries to be evaluated while checking
the answer. -/
@[trust_claim] noncomputable def enumeratedBlock
    {source : Code context .sfin ty}
    (point : Point ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.Point.infer _).get (by decide))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier source code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (result : FirstOrder ty := by first | assumption | first_order) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment source
      encoding :=
  Blocks.RuntimeBlock.runtimeBlock (emission.property.runtimeCertificate result point)

/-- Constructs a properly weighted Boolean sampler from a certified enumeration
of the source measure. The delivered sampler draws from the two accumulated
Boolean weights and returns their sum as its weight. -/
@[trust_claim] noncomputable def enumeratedBooleanBlock
    {source : Code context .sfin .bool}
    (emission : {code : Val context (Accum listCarrier .bool) // Emits listCarrier source code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer parameters environment source
      encoding :=
  Blocks.TableBlock.tableBlock (Sampling.RuntimeBoolean.certificate listCarrier emission.property)


section Law

variable {X : Core.Law.QSpace.{0}}
  {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context)}

/-- Law-level weighted-sampler rule (`WeightedSampler source`) from finite
runtime enumeration at any parameter encoding `encode`: prepares the emitted
weighted table, draws proportionally to row weights, and returns the total mass
as weight (or the fallback at weight zero when total mass vanishes).

Requires a pure fallback `Point ty`, a certified `Walk.tableOf` emission, and
first-order carrier witnesses for `ty` and `context` (all inferred by default).

Surface usage: registered for `derive` on `request s : WeightedSampler source`
and under `weightedBind` continuations, or invoked via
`apply_rule enumeratedBlockAt`. -/
@[api rules, algorithm enumeratedBlockRank, trust_claim] noncomputable def enumeratedBlockAt
    {source : Code context .sfin ty}
    (point : Point ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.Point.infer _).get (by decide))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier source code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (result : FirstOrder ty := by first | assumption | first_order)
    (inputs : FirstOrderContext context := by first_order_context) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode ty) source :=
  Weighted.Law.reencode
    (enumeratedBlock (encoding := Encoding.closed inputs) point emission result)
    (closed_covers inputs encode)

/-- Specialized law-level weighted-sampler rule (`WeightedSampler source`) for
enumerable Boolean `Measure` programs at any parameter encoding: accumulates
the true/false weights directly and draws a Bernoulli sample weighted by their
sum without building a general prepared list.

Requires a certified `Walk.tableOf` emission on `.bool` and `FirstOrderContext context`
(both inferred automatically).

Surface usage: selected automatically by `derive` at higher rank than
`enumeratedBlockAt` on Boolean `WeightedSampler` goals, or applied via
`apply_rule enumeratedBooleanBlockAt`. -/
@[api rules, algorithm enumeratedBooleanBlockRank, trust_claim] noncomputable def enumeratedBooleanBlockAt
    {source : Code context .sfin .bool}
    (emission : {code : Val context (Accum listCarrier .bool) // Emits listCarrier source code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (inputs : FirstOrderContext context := by first_order_context) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode .bool) source :=
  Weighted.Law.reencode
    (enumeratedBooleanBlock (encoding := Encoding.closed inputs) emission)
    (closed_covers inputs encode)

end Law

open RePPL.Inference.Core.Answer.Producer in
meta initialize register ``Exact.Law.weightedSamplerAt fun context => do
  let used := context.used
  let bind := ``RePPL.Inference.Weighted.Cells.BindRule.weightedBind
  let mut candidates := #[]
  for (rule, atLaw, rewrite) in
      [(``enumeratedBlock, ``enumeratedBlockAt, ``Weighted.ExactBlock.Rewrite.exactBlockWeighted),
       (``enumeratedBooleanBlock, ``enumeratedBooleanBlockAt, ``Weighted.ExactBlock.Rewrite.exactBlockBoolean)] do
    if used.contains rule || used.contains atLaw || used.contains rewrite then
      let block ← spelling rule
      if used.contains bind then
        let weighted ← spelling bind
        candidates := candidates.push (← `(($weighted (next := $block))))
      candidates := candidates.push block
  return { preferred := candidates }

end RePPL.Inference.Exact.Enumerated
