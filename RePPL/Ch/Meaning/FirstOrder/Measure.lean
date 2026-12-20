module

public import RePPL.Ch.Meaning.FirstOrder.Values
public import Probability.QuasiBorel.SFinite.Standard.Presentation
meta import Trust.Claim

@[expose] public section

/-!
# A measure on a first-order carrier, as a law

An s-finite measure on a first-order type's measurable carrier is a law on the
type's quasi-Borel space (`ofMeasure`): the carrier is standard Borel and
embeds into the space, so the measure is presented by Probability's standard
presentation. The law's measure on the carrier is the measure it came from
(`lawMeasure_ofMeasure`), so `ofMeasure` is a section of `lawMeasure`.

A reference measure stated on a carrier, such as a stock reference, becomes
the reference law a law-level request names.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.FirstOrder.Values

open Probability Probability.QuasiBorel

/-- An s-finite measure on a first-order carrier, as a law on the type's
space. -/
noncomputable def ofMeasure {ty : Syntax.Type.Ty} (evidence : Syntax.FirstOrder ty)
    (measure : Measure.Measure evidence.space) (sfinite : Measure.Measure.SFinite measure) :
    SFinite.Law (Space.Types.space ty) :=
  SFinite.Standard.Presentation.toLaw
    { Seed := ty.denote Carrier.Base.base
      source := evidence.space
      standard := evidence.standardBorel
      random := Space.Comparison.ofAtomic evidence
      sourceMeasure := measure
      sfinite := sfinite }

/-- The law of a measure stands for that measure on the carrier. -/
@[trust_claim] theorem lawMeasure_ofMeasure {ty : Syntax.Type.Ty} (evidence : Syntax.FirstOrder ty)
    (measure : Measure.Measure evidence.space) (sfinite : Measure.Measure.SFinite measure) :
    lawMeasure .sfin evidence (ofMeasure evidence measure sfinite) = measure := by
  have same : ∀ (function : ty.denote Carrier.Base.base → ty.denote Carrier.Base.base)
      (measurable : Measure.MeasurableMap evidence.space evidence.space function),
      function = (fun value => value) → measure.map function measurable = measure := by
    rintro _ _ rfl
    exact Measure.Measure.map_id measure
  rw [lawMeasure_eq]
  change (measure.map (Space.Comparison.ofAtomic evidence) (ofAtomic_measurable evidence)).map
    (Space.Comparison.toAtomic evidence) (toAtomic_measurable evidence) = measure
  exact (Measure.Measure.map_comp measure _ _ (ofAtomic_measurable evidence)
      (toAtomic_measurable evidence)).trans
    (same _ _ (funext (Space.Comparison.toAtomic_ofAtomic evidence)))

end RePPL.Ch.Meaning.FirstOrder.Values
