module

public import Probability.Inference.Population.Conditional
public import Probability.Measure.Exchangeable.Perm
import Probability.Measure.Kernel.Product.Transport
import Probability.Measure.Kernel.Composition.Bind.Transport

set_option autoImplicit false

/-! # Relabelling lanes

The primary object is one bijection of lane carriers, `bijection : Countable.Bijection κ ι`.
Every relabelling of the population vocabulary is derived from it: a table is read through
it (`reindex bijection.forward`, in `Population.lean`), a marked population is read through
it and keeps its marked lane (`relabelMarked`), and a kernel is carried by those maps. The
transports are stated once, for every bijection: the marked lanes (`markedLane_relabel`), the
extended target (`extended_relabel`), `HoldsAt`, `ConditionalLaw` and `ConditionalStep`, beside `pick_reindex` for the empirical measure, and a relabelled step runs
and composes as the step does (`relabelStep_bind`, `relabelStep_comp`). No construction needs a
relabelling lemma of its own.

How `Lanes` enumerates its carrier is a separate datum. A bijection of carriers says nothing
about the two lists, and the transports at the identity bijection between two enumerations of
one carrier say that nothing above depends on the order.
-/

namespace Probability.Inference

open Probability.Real Probability.Measure
open Probability.Measure.Real (nonnegativeBorel)

public section

variable {α β : Type} {space : Space α} {result : Space β}

/-! ### Marked populations -/

/-- A marked population read through a bijection of lanes: the draws are
reindexed and the mark is the lane that now holds the marked draw. -/
@[expose] def relabelMarked {ι κ : Type} (bijection : Countable.Bijection κ ι)
    (marked : (ι → α × NNReal) × ι) : (κ → α × NNReal) × κ :=
  (reindex bijection.forward marked.1, bijection.inverse marked.2)

theorem relabelMarked_measurable {ι κ : Type} (bijection : Countable.Bijection κ ι)
    (space : Space α) :
    MeasurableMap (markedSpace ι space) (markedSpace κ space) (relabelMarked bijection) :=
  Space.product_map (reindex_measurable space bijection.forward)
    (MeasurableMap.from_discrete _ bijection.inverse)

theorem reference_relabelMarked {ι κ : Type} (bijection : Countable.Bijection κ ι)
    (marked : (ι → α × NNReal) × ι) :
    reference (relabelMarked bijection marked) = reference marked := by
  show (marked.1 (bijection.forward (bijection.inverse marked.2))).1 = (marked.1 marked.2).1
  rw [bijection.forward_inverse]

/-- Marking a lane does not depend on how the lanes are indexed. -/
theorem markedLane_relabel {ι κ : Type} (lanes : Lanes ι) (other : Lanes κ)
    (bijection : Countable.Bijection κ ι) (space : Space α) (draws : ι → α × NNReal) :
    (markedLane lanes space draws).map (relabelMarked bijection)
        (relabelMarked_measurable bijection space) =
      markedLane other space (reindex bijection.forward draws) := by
  obtain ⟨permutation, sameCount⟩ := count_bijection lanes other bijection
  have sameShare : other.share = lanes.share := by
    unfold Lanes.share
    exact NNReal.ofRat_congr (congrArg (fun count : Nat => (count : Rat)⁻¹) sameCount)
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [lintegral_map _ _ (relabelMarked_measurable bijection space) measurable,
    lintegral_markedLane lanes draws (measurable.comp (relabelMarked_measurable bijection space)),
    lintegral_markedLane other _ measurable, sameShare]
  refine congrArg (ENNReal.mul _) ?_
  have reordered := permutation.map fun lane =>
    ENNReal.mul (drawWeight (draws lane)) (function (relabelMarked bijection (draws, lane)))
  rw [List.map_map] at reordered
  refine (ENNReal.additiveLaws.listSum_perm reordered).symm.trans
    (congrArg ENNReal.additiveLaws.listSum (List.map_congr_left fun lane _ => ?_))
  show ENNReal.mul (drawWeight (draws (bijection.forward lane)))
      (function (reindex bijection.forward draws, bijection.inverse (bijection.forward lane))) = _
  rw [bijection.inverse_forward]
  rfl

/-- The extended target of a relabelled population is the relabelled extended
target. -/
theorem extended_relabel {ι κ : Type} (lanes : Lanes ι) (other : Lanes κ)
    (bijection : Countable.Bijection κ ι) (population : Measure (populationSpace ι space)) :
    (extended lanes population).map (relabelMarked bijection)
        (relabelMarked_measurable bijection space) =
      extended other (population.map (reindex bijection.forward)
        (reindex_measurable space bijection.forward)) := by
  unfold extended
  rw [Measure.map_bind, Measure.bind_map]
  congr 1
  exact Kernel.ext fun draws => by
    rw [Kernel.map_apply, Kernel.precomp_apply, markedLane_relabel lanes other bijection]

/-- A measure held at `point` is held there after relabelling. -/
theorem holdsAt_relabel {ι κ : Type} (lanes : Lanes ι) (other : Lanes κ)
    (bijection : Countable.Bijection κ ι) {point : α} {measure : Measure (markedSpace ι space)}
    (holds : HoldsAt lanes point measure) :
    HoldsAt other point (measure.map (relabelMarked bijection)
      (relabelMarked_measurable bijection space)) := by
  have pairMeasurable : MeasurableMap (Space.product space (markedSpace ι space))
      (Space.product space (markedSpace κ space))
      (fun pair => (pair.1, relabelMarked bijection pair.2)) :=
    Space.product_map (MeasurableMap.identity space) (relabelMarked_measurable bijection space)
  unfold HoldsAt at holds ⊢
  calc _ = (measure.map (fun marked => (reference marked, marked))
          (readMarked_measurable lanes space)).map
          (fun pair => (pair.1, relabelMarked bijection pair.2)) pairMeasurable := by
        rw [Measure.map_comp, Measure.map_comp]
        exact Measure.map_congr_function _ _ _ (funext fun marked => by
          rw [reference_relabelMarked])
    _ = (measure.map (fun marked => (point, marked)) (Kernel.pair_left_measurable point)).map
          (fun pair => (pair.1, relabelMarked bijection pair.2)) pairMeasurable := by
        rw [holds]
    _ = _ := by
        rw [Measure.map_comp _ _ _ (Kernel.pair_left_measurable point) pairMeasurable,
          Measure.map_comp _ _ _ (relabelMarked_measurable bijection space)
            (Kernel.pair_left_measurable point)]

/-! ### Conditional laws and steps -/

/-- A conditional law carries along a bijection of lanes. -/
theorem ConditionalLaw.relabel {ι κ : Type} {lanes : Lanes ι} (other : Lanes κ)
    (bijection : Countable.Bijection κ ι) {population : Measure (populationSpace ι space)}
    {target : Measure space} {conditional : Kernel space (markedSpace ι space)}
    (law : ConditionalLaw lanes population target conditional) :
    ConditionalLaw other (population.map (reindex bijection.forward)
        (reindex_measurable space bijection.forward)) target
      (conditional.map (relabelMarked bijection) (relabelMarked_measurable bijection space)) where
  disintegrates := by
    rw [← Measure.map_bind, law.disintegrates, extended_relabel lanes other bijection]
  pinned point := by
    rw [Kernel.map_apply]
    exact holdsAt_relabel lanes other bijection (law.pinned point)

/-- A population step carried along bijections of its input and output lanes. -/
@[expose] noncomputable def relabelStep {ι κ ι' κ' : Type} (inBijection : Countable.Bijection ι' ι)
    (outBijection : Countable.Bijection κ' κ)
    (step : Kernel (populationSpace ι space) (populationSpace κ result)) :
    Kernel (populationSpace ι' space) (populationSpace κ' result) :=
  (step.precomp (reindex inBijection.inverse) (reindex_measurable space inBijection.inverse)).map
    (reindex outBijection.forward) (reindex_measurable result outBijection.forward)

/-- A conditional step carries along bijections of its input and output lanes:
its lift reads the conditional law back, lifts it, and relabels the result. -/
theorem ConditionalStep.relabel {ι κ ι' κ' : Type} {inLanes : Lanes ι} {outLanes : Lanes κ}
    (inOther : Lanes ι') (outOther : Lanes κ') (inBijection : Countable.Bijection ι' ι)
    (outBijection : Countable.Bijection κ' κ) {source : Measure space} {target : Measure result}
    {step : Kernel (populationSpace ι space) (populationSpace κ result)}
    {lift : (conditional : Kernel space (markedSpace ι space)) → Kernel.IsSFinite conditional →
      Kernel result (markedSpace κ result)}
    (conditionalStep : ConditionalStep inLanes outLanes source target step lift) :
    ConditionalStep inOther outOther source target (relabelStep inBijection outBijection step)
      (fun conditional finite =>
        (lift (conditional.map (relabelMarked inBijection.symm)
            (relabelMarked_measurable inBijection.symm space))
          (finite.map _ (relabelMarked_measurable inBijection.symm space))).map
          (relabelMarked outBijection) (relabelMarked_measurable outBijection result)) := by
  intro population conditional finite law
  have carried := (conditionalStep _ _ (finite.map _ _)
    (law.relabel inLanes inBijection.symm)).relabel outOther outBijection
  unfold relabelStep
  rw [Measure.bind_map, Measure.map_bind] at carried
  exact carried

/-- Running a relabelled step on a relabelled population is running the step
and relabelling its output. -/
theorem relabelStep_bind {ι κ ι' κ' : Type} (inBijection : Countable.Bijection ι' ι)
    (outBijection : Countable.Bijection κ' κ) (population : Measure (populationSpace ι space))
    (step : Kernel (populationSpace ι space) (populationSpace κ result)) :
    (population.map (reindex inBijection.forward) (reindex_measurable space inBijection.forward)).bind
        (relabelStep inBijection outBijection step) =
      (population.bind step).map (reindex outBijection.forward)
        (reindex_measurable result outBijection.forward) := by
  rw [Measure.bind_map, Measure.map_bind]
  refine congrArg population.bind (Kernel.ext fun draws => ?_)
  unfold relabelStep
  rw [Kernel.precomp_apply, Kernel.map_apply, Kernel.map_apply, Kernel.precomp_apply,
    show reindex inBijection.inverse (reindex inBijection.forward draws) = draws from
      reindex_forward_inverse inBijection.symm draws]
  all_goals exact reindex_measurable _ _

/-- Relabelled steps compose. -/
theorem relabelStep_comp {γ ι κ ν ι' κ' ν' : Type} {last : Space γ}
    (inBijection : Countable.Bijection ι' ι) (middleBijection : Countable.Bijection κ' κ)
    (outBijection : Countable.Bijection ν' ν)
    (first : Kernel (populationSpace ι space) (populationSpace κ result))
    (second : Kernel (populationSpace κ result) (populationSpace ν last)) :
    relabelStep inBijection outBijection (first.comp second) =
      (relabelStep inBijection middleBijection first).comp
        (relabelStep middleBijection outBijection second) := by
  refine Kernel.ext fun draws => ?_
  rw [Kernel.comp_apply]
  unfold relabelStep
  rw [Kernel.map_apply, Kernel.map_apply, Kernel.precomp_apply, Kernel.precomp_apply,
    Kernel.comp_apply]
  all_goals first
    | exact (relabelStep_bind middleBijection outBijection _ second).symm
    | exact reindex_measurable space _

end

end Probability.Inference
