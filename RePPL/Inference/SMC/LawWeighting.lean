module

public import RePPL.Inference.SMC.Population.Request
public import Probability.QuasiBorel.SFinite.Weighting.Reading
public import Probability.QuasiBorel.SFinite.Weighting.Compose
public import RePPL.Inference.Weighted.Law
meta import Trust.Claim

@[expose] public section

/-!
# Counted proper weighting at the law meaning

A weighted sampler or population answer for a program with a kernel
interpretation is an answer at the canonical law subject. Its
pulled request holds at the law meaning's first-order reading, which is
`lawMeasure` of the law. On a first-order carrier, standard Borel by
construction, probability's comparison lifts that reading to the counted contract
`ProperlyWeightedLaw` for any quasi-Borel sampler that reads as the delivered
witness: count one through the pair law
(`weightedSampler_properlyWeightedLaw`), count `n` through the lanes of shape
`[n]` read as `Fin n` (`weightedPopulation_properlyWeightedLaw`).

At count one the comparison is an equivalence
(`Requests.Weighted.Law.weightedSampleLaw_iff_properlyWeightedLaw`). The kernel
relations remain presentations of the same expected empirical measure contract.
-/

open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.SMC.LawWeighting

open Probability Probability.QuasiBorel

variable {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
  {e : Ch.Carrier.Space.FirstOrderContext Γ} {o : Ch.Syntax.FirstOrder τ}
  {p : Ch.Syntax.Core.Code Γ g τ} {α : Type} {source : Measure.Space α}
  {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ}
  {measurable : Measure.MeasurableMap source e.space encode}
open RePPL.Inference.Weighted.Law (atParameter)

/-- A quasi-Borel population law that reads as a weighted population's
delivered draw, lane `i` of `Fin count` at index `(i, ())`, is
properly weighted at its count for the law meaning. -/
@[trust_claim] theorem weightedPopulation_properlyWeightedLaw {count : Nat} [NeZero count]
    {delivery : Core.Request.Interface (Measure.Kernel source
      (Inference.populationSpace (Ch.Syntax.Type.Shape.Index [count]) o.space))}
    (answer : Core.Answer (Core.Law.churchLawSubject Γ g τ)
      ((Templates.weightedPopulationRequest source o count delivery).pullback
        (Exact.Plan.familyView source e o encode measurable))
      p)
    (parameter : α)
    (sampler : Probability.Law (SFinite.Population (Ch.Meaning.Space.Types.atomic o) count))
    (reads :
      (sampler.val.val.map (SFinite.populationRead fun value => value)
            (SFinite.populationRead_measurable count (SFinite.standardRead o.standardBorel))).map
          (Inference.reindex (SMC.Forms.Population.laneIndex count).forward)
          (Inference.reindex_measurable o.space
            (SMC.Forms.Population.laneIndex count).forward) =
        (show Measure.Kernel source
            (Inference.populationSpace (Ch.Syntax.Type.Shape.Index [count]) o.space)
            from answer.witness)
          parameter) :
    SFinite.ProperlyWeightedLaw count (Nat.pos_of_neZero count)
      (atParameter (e := e) (o := o) (encode := encode) answer.target parameter) sampler := by
  apply (SFinite.properlyWeightedLaw_iff_empiricalInvariant o.standardBorel).mpr
  apply (Inference.empirical_invariant_reindex
    (other := SMC.Forms.Population.churchLanes count)
    (SMC.Forms.Population.laneIndex count)).mp
  have satisfied :=
    Templates.weightedPopulation_law (delivery := delivery) answer.satisfaction parameter
  simp only [Exact.Plan.familyView] at satisfied
  rw [Measure.Kernel.precomp_apply,
    Ch.Meaning.FirstOrder.Values.firstOrderKernel_apply] at satisfied
  rw [reads]
  exact satisfied

end RePPL.Inference.SMC.LawWeighting
