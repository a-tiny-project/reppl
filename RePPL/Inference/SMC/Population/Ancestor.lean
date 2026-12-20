module

public import RePPL.Inference.SMC.Population.Resample
public import RePPL.Inference.SMC.Population.Marked
public import RePPL.Distributions.Categorical.Law

@[expose] public section

set_option autoImplicit false

/-!
# One ancestor of a population

An ancestor is a lane's index drawn from the categorical law of the weights.
The value at one ancestor, weighed by the population's mean weight, has the
population's empirical law (`ancestor_unbiased`):

    meanWeight · law(x_a), a ~ categorical(w)  =  (1 / count) Σ_i w_i δ_(x_i).

At total weight zero both sides vanish, so the draw's fallback does not enter.
This is the unbiasedness of one resampled lane, and of a refreshed mark.

It is proven for populations of indices, which are first-order, from
Probability's `weighted_laneLaw` (`ancestor_index`), and carried to any type by
mapping the values (`Resample.empirical_map`).
-/

namespace RePPL.Inference.SMC.Population.Ancestor

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Forms.Population (populationTy populationType churchLanes)
open Resample (weights indexed values mapValues)

variable (count : Nat) [NeZero count]

/-- On the index carrier: the lane draw weighed by the mean weight is the
empirical measure of the indices at their weights. -/
theorem ancestor_measure (weight : Shape.Index [count] → Real.NNReal) :
    Measure.Measure.smul
        (Real.ENNReal.finite
          (Inference.meanWeight (churchLanes count) fun index => (index, weight index)))
        (Ch.Carrier.Lanes.laneDraw count weight) =
      Inference.empirical (churchLanes count) (Ch.Syntax.FirstOrder.index [count]).space
        (fun index => (index, weight index)) := by
  apply (Measure.Measure.eq_iff_lintegral _ _).mpr
  intro function measurable
  have right := Inference.lintegral_empirical (churchLanes count)
    (space := (Ch.Syntax.FirstOrder.index [count]).space) (fun index => (index, weight index))
    (function := function) measurable
  rw [Measure.lintegral_smul_measure, Ch.Carrier.Lanes.laneDraw_apply]
  refine Eq.trans ?_ right.symm
  exact Inference.weighted_laneLaw (Ch.Carrier.Lanes.indexLanes count) (Measure.Space.discrete Unit) _
    (Ch.Carrier.Lanes.weightDraws count weight) function

/-- At the law, for a population of indices each at its own lane. -/
theorem ancestor_index (weight : (space (.tensor [count] (.real .nonneg))).Carrier) :
    SFinite.scale (space (.index [count]))
        (Real.ENNReal.finite
          (Inference.meanWeight (churchLanes count) fun index => (index, weight index)),
          Laws.embed .prob (space (.index [count]))
            (Space.Primitive.categoricalValue count weight)) =
      Law.laneEmpirical count (.index [count])
        (Space.pair (Hom.identity (space (.index [count]))) weight) := by
  apply FirstOrder.Values.lawMeasure_injective .sfin (Ch.Syntax.FirstOrder.index [count])
  have draw : FirstOrder.Values.lawMeasure .prob (Ch.Syntax.FirstOrder.index [count])
      (Space.Primitive.categoricalValue count weight) =
      Ch.Carrier.Lanes.laneDraw count (fun index => weight index) := by
    rw [FirstOrder.Values.lawMeasure_eq]
    exact Space.Primitive.categoricalValue_toGiry count weight
  have read := Kernel.laneEmpirical_read (count := count)
    (o := Ch.Syntax.FirstOrder.index [count]) (fun index => (index, weight index))
  rw [FirstOrder.Values.lawMeasure_scale, draw, ancestor_measure]
  exact read.symm

variable {result : Ty}

/-- The value at one ancestor, weighed by the mean weight, has the
population's empirical law. -/
theorem ancestor_unbiased (draws : (space (populationTy count result)).Carrier) :
    SFinite.scale (space result)
        (Real.ENNReal.finite (Inference.meanWeight (churchLanes count) fun index => draws index),
          SFinite.map (values count draws)
            (Laws.embed .prob (space (.index [count]))
              (Space.Primitive.categoricalValue count (weights count draws)))) =
      Law.laneEmpirical count result draws := by
  have index := congrArg (SFinite.map (values count draws))
    (ancestor_index count (weights count draws))
  rw [SFinite.scale_natural] at index
  refine index.trans ?_
  exact (Resample.empirical_map count (values count draws) (indexed count draws)).symm.trans
    (congrArg (Law.laneEmpirical count result) (Resample.indexed_map count draws))

/-- A kernel on marked populations that, at every mark of a population, has
the law of the value at one ancestor binds the population's marking to its
empirical law: redrawing the mark from the weights and reading it is unbiased,
with no refreshed mark formed. -/
theorem mark_ancestor
    (kernel : Hom (space (Marked.markedTy count result)) (SFinite.object (space result)))
    (draws : (space (populationTy count result)).Carrier)
    (same : ∀ lane : Fin count, kernel (draws, (lane, ())) =
      SFinite.map (values count draws)
        (Laws.embed .prob (space (.index [count]))
          (Space.Primitive.categoricalValue count (weights count draws)))) :
    SFinite.bind (Marked.mark count result draws) kernel = Law.laneEmpirical count result draws := by
  rw [Marked.mark_constant count result kernel draws _ same, Marked.mark_mass]
  have unbiased := ancestor_unbiased count draws
  have normalized : Measure.Measure.IsProbability
      (SFinite.map (values count draws)
        (Laws.embed .prob (space (.index [count]))
          (Space.Primitive.categoricalValue count (weights count draws)))).val := by
    show Measure.Measure.IsProbability (SFinite.map (values count draws)
      (SFinite.ofProbability (Space.Primitive.categoricalValue count (weights count draws)))).val
    rw [← SFinite.ofProbability_map]
    exact SFinite.ofProbability_probability _
  refine Eq.trans ?_ unbiased
  refine (congrArg (fun law => SFinite.bind law _) unbiased.symm).trans ?_
  rw [← SFinite.scale_bind, SFinite.bind_probability_const _ normalized]

end RePPL.Inference.SMC.Population.Ancestor
