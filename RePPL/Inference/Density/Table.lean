module

public import RePPL.Api
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Exact.Blocks.TableBlock
public import RePPL.Inference.Exact.Blocks.SupportedDensity
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! # Density producers from table certificates at the law

Every `TableCertificateAt` for a `DensityForm` delivers an exact density
against any counting reference law (in particular, the stock reference law of
a discrete carrier) and against any reference law assigning unit mass to every
positive-weight singleton of the table, without requiring a first-order
context. -/

set_option autoImplicit false

namespace RePPL.Inference.Density.Table

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal)
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Exact.Blocks.TableBlock Exact.Blocks.SupportedDensity
open Exact.Enumerate.Form (DensityForm)
open Density.Law (densityAt densityCodeAt scalarWeight sectionWeight scalarToCode stockLaw)

variable {X : Core.Law.QSpace} {context : Ctx}
  {encode : Hom X (environment context)}
  {ty : Ty} {result : FirstOrder ty} {grade : Grade} {block : Code context grade ty}

noncomputable def tableDensityWeight {form : DensityForm result}
    (certificate : TableCertificateAt result block form.toIntegralForm)
    (encode : Hom X (environment context)) :
    Hom (Space.product (space ty) X) SFinite.weightSpace :=
  Hom.comp (scalarWeight certificate.densityScalarAt)
    (Space.productMap (Hom.identity (space ty)) encode)

/-- Exact scalar density of a table-certified block against any counting
reference law, at any parameter encoding without a first-order context premise. -/
@[trust_claim] def tableDensityAt {form : DensityForm result}
    (certificate : TableCertificateAt result block form.toIntegralForm)
    {reference : X.Carrier → Measure result.space}
    (sfinite : ∀ x, Measure.SFinite (reference x))
    (counts : ∀ x, Measure.Counts (reference x)) :
    Core.Law.LawAnswer
      (densityAt encode ty fun x => ofMeasure result (reference x) (sfinite x)) block where
  exhibit := certificate.densityScalarAt
  holds := by
    refine ⟨_, tableDensityWeight certificate encode,
      Core.Law.lawDenotation block certificate.sourceSafe, fun x => ?_, fun _ _ => rfl⟩
    apply lawMeasure_injective .sfin result
    change lawMeasure .sfin result
        (Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning block certificate.sourceSafe (encode x))) =
      lawMeasure .sfin result
        (SFinite.weight (sectionWeight (tableDensityWeight certificate encode) x)
          (ofMeasure result (reference x) (sfinite x)))
    rw [lawMeasure_embed, certificate.tableLaw, lawMeasure_weight, lawMeasure_ofMeasure]
    have reads :
        (fun atom =>
          sectionWeight (tableDensityWeight certificate encode) x
            (Ch.Meaning.Space.Comparison.ofAtomic result atom)) =
        fun atom =>
          form.measure
            (Ch.Meaning.Space.Comparison.toAtomic form.table
              (Safe.Meaning.meaning certificate.table
                (Safe.of_pure certificate.tablePure _) (encode x)))
            (Set.singleton atom) := by
      funext atom
      refine (certificate.densityCodeAt_meaning
        (Ch.Meaning.Space.Comparison.ofAtomic result atom) (encode x)).trans ?_
      rw [Ch.Meaning.Space.Comparison.toAtomic_ofAtomic]
    exact (counts x _).trans (congrArg (Measure.withDensity (reference x)) reads.symm)

/-- Exact code density of a table-certified block against any counting
reference law, at any parameter encoding without a first-order context premise. -/
@[trust_claim] def tableDensityCodeAt {form : DensityForm result}
    (certificate : TableCertificateAt result block form.toIntegralForm)
    {reference : X.Carrier → Measure result.space}
    (sfinite : ∀ x, Measure.SFinite (reference x))
    (counts : ∀ x, Measure.Counts (reference x)) :
    Core.Law.LawAnswer
      (densityCodeAt encode ty fun x => ofMeasure result (reference x) (sfinite x)) block :=
  scalarToCode (tableDensityAt certificate sfinite counts)

/-- Exact scalar density of a table-certified block against the stock reference
law of a discrete result carrier, at any parameter encoding without a
first-order context premise. -/
@[trust_claim] noncomputable def tableStockDensityAt {form : DensityForm result}
    (certificate : TableCertificateAt result block form.toIntegralForm)
    (space : Exact.Enumerate.Discrete ty) :
    Core.Law.LawAnswer
      (densityAt encode ty fun _ => stockLaw space.stock_supported) block :=
  Density.Law.congrRef (fun _ => by
      have eq : ((Ch.Carrier.Stock.infer ty).get space.stock_supported).result = result :=
        Subsingleton.elim _ _
      cases eq
      rfl)
    (tableDensityAt certificate
      (reference := fun _ =>
        ((Ch.Carrier.Stock.infer ty).get space.stock_supported).stock.measure)
      (fun _ => ((Ch.Carrier.Stock.infer ty).get space.stock_supported).stock.finite)
      (fun _ => space.stock_counts space.stock_supported))

/-- Exact code density rule (`Density block`) from a `TableCertificateAt` on a
`Discrete ty` carrier against the carrier's stock reference law, at any
parameter encoding without a first-order context premise. -/
@[api rules, algorithm Exact.Blocks.TableBlock.tableMassRank, trust_claim]
noncomputable def tableStockDensityCodeAt {form : DensityForm result}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (certificate : TableCertificateAt result block form.toIntegralForm := by assumption)
    (space : Exact.Enumerate.Discrete ty := by
      exact (RePPL.Inference.Exact.Enumerate.Discrete.infer _).get (by decide))
    (canonical : ∀ x, reference x = stockLaw space.stock_supported := by intro _; rfl) :
    Core.Law.LawAnswer (densityCodeAt encode ty reference) block :=
  Density.Law.congrRef (fun x => (canonical x).symm)
    (scalarToCode (tableStockDensityAt certificate space))

/-- Exact scalar density of a row-list `TableCertificateAt` against any
s-finite reference law that assigns unit mass to every positive-weight
singleton of the block, without a first-order context premise. -/
@[trust_claim] noncomputable def tableSupportedDensityAt
    (certificate : TableCertificateAt result block
      (Exact.Enumerate.Discrete.listIntegrals result result.total))
    (equality : Exact.Enumerate.Equality ty)
    {reference : X.Carrier → Measure result.space}
    (sfinite : ∀ x, Measure.SFinite (reference x))
    (unit : ∀ x point,
      lawMeasure grade result (Safe.Meaning.meaning block certificate.sourceSafe (encode x))
          (Set.singleton point) ≠ ENNReal.zero →
        reference x (Set.singleton point) = ENNReal.one) :
    Core.Law.LawAnswer
      (densityAt encode ty fun x => ofMeasure result (reference x) (sfinite x)) block := by
  let castCert : TableCertificateAt result block (equality.listDensities result).toIntegralForm :=
    certificate
  refine ⟨castCert.densityScalarAt, _, tableDensityWeight castCert encode,
    Core.Law.lawDenotation block certificate.sourceSafe, fun x => ?_, fun _ _ => rfl⟩
  apply lawMeasure_injective .sfin result
  change lawMeasure .sfin result
      (Space.Monad.Laws.embed grade (space ty)
        (Safe.Meaning.meaning block certificate.sourceSafe (encode x))) =
    lawMeasure .sfin result
      (SFinite.weight (sectionWeight (tableDensityWeight castCert encode) x)
        (ofMeasure result (reference x) (sfinite x)))
  rw [lawMeasure_embed, certificate.tableLaw, lawMeasure_weight, lawMeasure_ofMeasure]
  let rows := Surface.Derived.ListLaw.denoteDecode base (.product ty (.real .nonneg))
    (Ch.Meaning.Space.Comparison.toAtomic (equality.listDensities result).table
      (Safe.Meaning.meaning certificate.table (Safe.of_pure certificate.tablePure _) (encode x)))
  have reads :
      (fun atom =>
        sectionWeight (tableDensityWeight castCert encode) x
          (Ch.Meaning.Space.Comparison.ofAtomic result atom)) =
      Exact.Enumerate.Listed.pointWeight rows := by
    funext atom
    refine (castCert.densityCodeAt_meaning
      (Ch.Meaning.Space.Comparison.ofAtomic result atom) (encode x)).trans ?_
    rw [Ch.Meaning.Space.Comparison.toAtomic_ofAtomic]
    exact (Exact.Enumerate.Listed.pointWeight_singleton result rows atom).symm
  have h := (isDensity_pointWeight_iff result (reference x) rows).2 fun atom nonzero => by
    apply unit x atom
    rw [certificate.tableLaw]
    exact fun zero =>
      nonzero ((Exact.Enumerate.Listed.pointWeight_singleton result rows atom).trans zero)
  exact h.trans (congrArg (Measure.withDensity (reference x)) reads.symm)

/-- Exact code density of a row-list `TableCertificateAt` against any s-finite
reference law assigning unit mass to every positive-weight singleton of the
block, without a first-order context premise. -/
@[trust_claim] noncomputable def tableSupportedDensityCodeAt
    (certificate : TableCertificateAt result block
      (Exact.Enumerate.Discrete.listIntegrals result result.total))
    (equality : Exact.Enumerate.Equality ty)
    {reference : X.Carrier → Measure result.space}
    (sfinite : ∀ x, Measure.SFinite (reference x))
    (unit : ∀ x point,
      lawMeasure grade result (Safe.Meaning.meaning block certificate.sourceSafe (encode x))
          (Set.singleton point) ≠ ENNReal.zero →
        reference x (Set.singleton point) = ENNReal.one) :
    Core.Law.LawAnswer
      (densityCodeAt encode ty fun x => ofMeasure result (reference x) (sfinite x)) block :=
  scalarToCode (tableSupportedDensityAt certificate equality sfinite unit)

end RePPL.Inference.Density.Table
