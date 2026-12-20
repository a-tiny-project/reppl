module
meta import Trust.Claim

public import RePPL.Distributions.Stick.Law
public import Probability.Measure.Extended.Limit
public import RePPL.Ch.Meaning.Safe.RegionCertificate

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Stick.Support

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

noncomputable def rawTable (input : (environment [.arrow .nat (.real .positive)]).Carrier) :
    Nat → Measure.Real.Carrier :=
  fun i => (input.1 i).val

noncomputable def coordinate (i : Nat) :
    Hom (environment [.arrow .nat (.real .positive)]) (space (.real .all)) :=
  Hom.comp (unaryValue (.widen (show Domain.positive ≤ Domain.all from rfl)))
    (Hom.comp (Space.evaluate _ _) (Space.pair (Space.first _ _) (Hom.constant _ _ i)))

@[trust_claim] theorem rawTable_measurable :
    Measure.MeasurableMap (environment [.arrow .nat (.real .positive)]).toMeasurable
      (Measure.Space.pi fun _ : Nat => Measure.Real.borel) rawTable := by
  apply Measure.Space.pi_measurable
  intro i
  exact Measure.MeasurableMap.comp
    (Measure.Space.comap_map (fun value : Carrier.Base.base.Refined .all => value.val)
      Measure.Real.borel)
    (Measure.MeasurableMap.comp (toAtomic_measurable (Syntax.FirstOrder.real .all))
      (coordinate i).toMeasurable)

def BoundedSticks : Region [.arrow .nat (.real .positive)] :=
  fun input =>
    ∀ i : Nat, Real.Construction.Dedekind.le (rawTable input i) Real.Construction.Dedekind.one

noncomputable def GoodSticks : Region [.arrow .nat (.real .positive)] :=
  fun input =>
    BoundedSticks input ∧
      Real.ENNReal.tsum (Measure.Stick.weight Measure.Stick.unitBreak (rawTable input)) =
        Real.ENNReal.one

@[trust_claim] theorem boundedSticks_measurable :
    (environment [.arrow .nat (.real .positive)]).toMeasurable.Measurable BoundedSticks := by
  apply (environment [.arrow .nat (.real .positive)]).toMeasurable.iInter
  intro i
  exact (Measure.MeasurableMap.comp
      (Measure.Space.coordinate_measurable (fun _ : Nat => Measure.Real.borel) i)
      rawTable_measurable)
    (Measure.Real.measurable_iic Real.Construction.Dedekind.one)

@[trust_claim] theorem goodSticks_measurable :
    (environment [.arrow .nat (.real .positive)]).toMeasurable.Measurable GoodSticks := by
  apply (environment [.arrow .nat (.real .positive)]).toMeasurable.inter boundedSticks_measurable
  exact (Measure.ENNRealMeasurable.tsum (fun i =>
      (Measure.Stick.weight_measurable Measure.Stick.unitBreak i).comp rawTable_measurable)).eq_set
    (Measure.ENNRealMeasurable.constant _ Real.ENNReal.one)

@[trust_claim] theorem search_probability
    (input : (environment [.arrow .nat (.real .positive)]).Carrier) (good : GoodSticks input) :
    Measure.Measure.IsProbability (meaning Code.search Code.search_safe input).val := by
  constructor
  exact (Law.search_mass input good.1).trans good.2

@[trust_claim] theorem search_promote_safe : Safe (Code.promote Code.search) GoodSticks :=
  Safe.promoteOn (safe_restrict Code.search (fun _ _ => trivial) Code.search_safe) fun point => by
    rw [meaningOn_eq_meaning Code.search Code.search_safe]
    exact search_probability point.val point.property

/-- The promoted search is safe where the sticks are bounded and their weights
sum to one. A code that runs it on a row of a table is safe where that row is
good (`RegionCertificate.regionAt?_safe`). -/
def searchCertificate : RegionCertificate where
  context := [.arrow .nat (.real .positive)]
  ty := .nat
  code := Code.promote Code.search
  region := GoodSticks
  measurable := goodSticks_measurable
  safe := search_promote_safe

@[trust_claim] theorem search_promote_law (point : GoodSticks.space.Carrier) :
    SFinite.ofProbability
        (meaningOn (Code.promote Code.search) GoodSticks search_promote_safe point) =
      meaning Code.search Code.search_safe point.val := by
  have read := promoteOn_apply Code.search search_promote_safe
    (safe_restrict Code.search (fun _ _ => trivial) Code.search_safe) point
  exact read.trans (meaningOn_eq_meaning Code.search Code.search_safe _ point)

@[trust_claim] theorem search_promote_only_good {region : Region [.arrow .nat (.real .positive)]}
    (bounded : ∀ input, region input → BoundedSticks input)
    (safe : Safe (Code.promote Code.search) region) (point : region.space.Carrier) :
    GoodSticks point.val := by
  refine ⟨bounded point.val point.property, ?_⟩
  have read := promoteOn_apply Code.search safe
    (safe_restrict Code.search (fun _ _ => trivial) Code.search_safe) point
  have same := read.trans (meaningOn_eq_meaning Code.search Code.search_safe _ point)
  have mass := congrArg (SFinite.mass (space .nat)) same
  rw [SFinite.mass_apply, (SFinite.ofProbability_probability _).univ_eq_one,
    Law.search_mass point.val (bounded point.val point.property)] at mass
  exact mass.symm

@[trust_claim] theorem search_bind_ae_safe {region : Region []}
    (source : Code [] .prob (.arrow .nat (.real .positive))) (sourceSafe : Safe source region)
    (almost : ∀ point : region.space.Carrier,
      (SFinite.ofProbability (meaningOn source region sourceSafe point)).val.AE
        (fun table => GoodSticks (table, point.val))) :
    Safe (Code.bind source (Code.promote Code.search)) region :=
  bind_safe_on source (Code.promote Code.search) sourceSafe GoodSticks
    (Region.bindRegion_measurable region goodSticks_measurable) search_promote_safe
    (fun point => almost point)

@[trust_claim] theorem search_nonexhausting_not_safe
    {region : Region [.arrow .nat (.real .positive)]}
    (bounded : ∀ input, region input → BoundedSticks input) (point : region.space.Carrier)
    (nonexhausting : Real.ENNReal.tsum
        (Measure.Stick.weight Measure.Stick.unitBreak (rawTable point.val)) ≠ Real.ENNReal.one) :
    ¬Safe (Code.promote Code.search) region := by
  intro safe
  exact nonexhausting (search_promote_only_good bounded safe point).2

end RePPL.Distributions.Stick.Support
