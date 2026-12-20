module
meta import RePPL.Inference.Core.Rules
public import RePPL.Inference.Core.Rules

public import RePPL.Api
public import RePPL.Inference.Exact.Enumerated
public import RePPL.Inference.Density.Code
public import RePPL.Inference.Density.Reference
public import RePPL.Inference.Density.Table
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

/-- Exact density-value rule for a finite-enumeration block on a `Discrete ty`
carrier against any counting reference measure: sums row weights matching the
queried point to produce a pure `ChurchDensityAnswer`.

Requires `Discrete ty` (inferred automatically), `counts : ∀ p, Measure.Counts (reference p)`,
and a certified `Walk.tableOf` emission of `block`.

Surface usage: registered for `derive` on internal `ChurchDensityAnswer` goals
against counting measures. Surface `request d : Density block ν` uses
`enumeratedDensity`. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedDensityValue
    {reference : Kernel parameters result.space}
    (space : Discrete ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.infer _).get (by decide))
    (counts : ∀ parameter, Measure.Counts (reference parameter))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _) :
    Exact.Encoded.ChurchDensityAnswer parameters environment result grade block reference encoding :=
  Blocks.TableBlock.tableDensity (form := space.listDensities)
    (emission.property.certificate result result.total) counts

/-- Exact density-value rule for a finite-enumeration block on a `Discrete ty`
carrier against the carrier's stock reference measure: produces a pure
`ChurchDensityAnswer` summing weights of rows equal to the queried point.

Requires `Discrete ty`, a certified `Walk.tableOf` emission, and
`canonical : reference = stockReference ...` (discharged by `rfl` by default).

Surface usage: registered for `derive` on internal `ChurchDensityAnswer` goals
against stock discrete references. Surface `request d : Density block` uses
`enumeratedStockDensity`. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedStockDensityValue
    {reference : Kernel parameters result.space}
    (space : Discrete ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.infer _).get (by decide))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (canonical : reference =
      Carrier.Stock.stockReference parameters result space.stock_supported := by rfl) :
    Exact.Encoded.ChurchDensityAnswer parameters environment result grade block reference encoding :=
  Density.Reference.densityValueOfReferenceEq
    (Blocks.TableBlock.tableStockDensity (form := space.listDensities)
      (emission.property.certificate result result.total) space)
    canonical

/-- Exact deterministic density-code rule (`Density block reference`) for a
finite-enumeration block on a `Discrete ty` carrier against any counting
reference measure, wrapping `enumeratedDensityValue` as λCh code.

Requires `Discrete ty`, `counts : ∀ p, Measure.Counts (reference p)`, and a
certified `Walk.tableOf` emission, and discharges exact fiberwise density equality
against `reference`.

Surface usage: selected automatically by `derive` on
`request d : Density block ν` when `ν` is counting, or applied via
`apply_rule enumeratedDensity`. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedDensity
    {reference : Kernel parameters result.space}
    (space : Discrete ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.infer _).get (by decide))
    (counts : ∀ parameter, Measure.Counts (reference parameter))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _) :
    Exact.Encoded.ChurchDensityCodeAnswer parameters environment result grade block reference encoding :=
  Density.Code.densityCodeOfValue (enumeratedDensityValue space counts emission)

/-- Exact deterministic density-code rule (`Density block`) for a
finite-enumeration block on a `Discrete ty` carrier against the carrier's stock
reference measure, wrapping `enumeratedStockDensityValue` as λCh code.

Requires `Discrete ty`, a certified `Walk.tableOf` emission, and
`canonical : reference = stockReference ...` (discharged by `rfl`).

Surface usage: selected automatically by `derive` on `request d : Density block`
for enumerable discrete programs, or invoked explicitly via
`apply_rule enumeratedStockDensity`. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedStockDensity
    {reference : Kernel parameters result.space}
    (space : Discrete ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.infer _).get (by decide))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (canonical : reference =
      Carrier.Stock.stockReference parameters result space.stock_supported := by rfl) :
    Exact.Encoded.ChurchDensityCodeAnswer parameters environment result grade block reference encoding :=
  Density.Code.densityCodeOfValue (enumeratedStockDensityValue space emission canonical)

section Law

variable {X : Core.Law.QSpace.{0}}
  {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context)}

/-- Law-level exact scalar density rule for a finite-enumeration block on a
`Discrete ty` carrier against any counting reference law at any encoding. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedDensityValueAt
    {reference : X.Carrier → Measure result.space}
    (sfinite : ∀ x, Measure.SFinite (reference x))
    (space : Discrete ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.infer _).get (by decide))
    (counts : ∀ x, Measure.Counts (reference x))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (inputs : FirstOrderContext context := by first_order_context) :
    Core.Law.LawAnswer
      (Density.Law.densityAt encode ty fun x =>
        Ch.Meaning.FirstOrder.Values.ofMeasure result (reference x) (sfinite x)) block :=
  Density.Table.tableDensityAt (form := space.listDensities)
    (emission.property.certificateAt result result.total inputs) sfinite counts

/-- Law-level exact scalar density rule for a finite-enumeration block on a
`Discrete ty` carrier against the carrier's stock reference law at any encoding. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedStockDensityValueAt
    {reference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space ty)}
    (space : Discrete ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.infer _).get (by decide))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (inputs : FirstOrderContext context := by first_order_context)
    (canonical : ∀ x, reference x = Density.Law.stockLaw space.stock_supported := by intro _; rfl) :
    Core.Law.LawAnswer (Density.Law.densityAt encode ty reference) block :=
  Density.Law.congrRef (fun x => (canonical x).symm)
    (Density.Table.tableStockDensityAt (form := space.listDensities)
      (emission.property.certificateAt space.firstOrder space.firstOrder.total inputs) space)

/-- Law-level exact code density rule for a finite-enumeration block on a
`Discrete ty` carrier against any counting reference law at any encoding. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedDensityAt
    {reference : X.Carrier → Measure result.space}
    (sfinite : ∀ x, Measure.SFinite (reference x))
    (space : Discrete ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.infer _).get (by decide))
    (counts : ∀ x, Measure.Counts (reference x))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (inputs : FirstOrderContext context := by first_order_context) :
    Core.Law.LawAnswer
      (Density.Law.densityCodeAt encode ty fun x =>
        Ch.Meaning.FirstOrder.Values.ofMeasure result (reference x) (sfinite x)) block :=
  Density.Law.scalarToCode (enumeratedDensityValueAt sfinite space counts emission inputs)

/-- Law-level exact code density rule (`Density block`) for a finite-enumeration
block on a `Discrete ty` carrier against the carrier's stock reference law at
any encoding. -/
@[api rules, algorithm enumeratedRank, trust_claim] noncomputable def enumeratedStockDensityAt
    {reference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space ty)}
    (space : Discrete ty := by exact (RePPL.Inference.Exact.Enumerate.Discrete.infer _).get (by decide))
    (emission : {code : Val context (Accum listCarrier ty) // Emits listCarrier block code} := by
      exact RePPL.Inference.Exact.Enumerate.Walk.tableOf RePPL.Inference.Exact.Enumerate.ListOps.listCarrier _)
    (inputs : FirstOrderContext context := by first_order_context)
    (canonical : ∀ x, reference x = Density.Law.stockLaw space.stock_supported := by intro _; rfl) :
    Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) block :=
  Density.Law.scalarToCode (enumeratedStockDensityValueAt space emission inputs canonical)

end Law

end RePPL.Inference.Exact.Enumerated
