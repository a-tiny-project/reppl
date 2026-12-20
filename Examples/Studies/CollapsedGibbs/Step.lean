module
meta import Trust.Claim

public import Examples.Studies.CollapsedGibbs.Target
public import Probability.Inference.Invariance
public import RePPL.Ch.Carrier.Lanes

@[expose] public section

set_option autoImplicit false

/-! # A leave-one-out collapsed Gibbs scan

Neal's Algorithm 3 at item `i` deletes the item from the current partition and
re-seats it at a slot `b` of the others' partition `w` drawn by the categorical
primitive from its weight there, `seat i w b`: its Pitman–Yor seat factor times
its posterior predictive given every other item (`siteMove`). The draw has
`n + 1` lanes, one per slot a partition of `n` items can offer, and slots past
the others' table count weigh zero. Where every slot has weight zero the draw is
uniform over the lanes, as the primitive is; the posterior gives those
partitions no weight, so any fallback would do.

Each site keeps the collapsed posterior (`siteStep_invariant`). Along the site
reindexing the posterior is a sum over the others' partitions of the others'
weight times the item's weights at the slots (`weight_site`), and the item's
weights normalized are exactly the draw: weighing the draw by the fiber's mass
gives the fiber back (`refresh_balance`). A scan over every item in order keeps
it too (`scan_invariant`).

The claim is invariance only: a chain started at the posterior stays there.
Convergence from other starts is a separate fact.
-/

namespace Examples.Studies.CollapsedGibbs.Step

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Types
open Probability Probability.Real Probability.Measure Probability.Inference Probability.Analysis
open Carrier.Lanes (indexLanes laneDraw laneTotal laneDraw_positive)
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

noncomputable section

/-- Binding a sum of measures sums the bound measures. -/
theorem listSum_bind {α β : Type} {source : Space α} {target : Space β}
    (measures : List (Measure source)) (kernel : Kernel source target) :
    (Measure.listSum measures).bind kernel =
      Measure.listSum (measures.map fun measure => measure.bind kernel) := by
  induction measures with
  | nil => exact Measure.zero_bind kernel
  | cons measure measures induction =>
      rw [Measure.listSum, Measure.add_bind, induction]
      rfl

/-- Weighing normalized weights by their total gives the weights back. -/
theorem refresh_balance (keys : List Nat) (scale : ENNReal) (weights : Nat → NNReal)
    (point : Nat → ENNReal)
    (nonzero : NNReal.additiveLaws.listSum (keys.map weights) ≠ NNReal.zero) :
    ENNReal.additiveLaws.listSum (keys.map fun a =>
        ENNReal.mul (ENNReal.mul scale (ENNReal.finite (weights a)))
          (ENNReal.additiveLaws.listSum (keys.map fun b =>
            ENNReal.mul
              (ENNReal.finite
                (NNReal.div (weights b) (NNReal.additiveLaws.listSum (keys.map weights))))
              (point b)))) =
      ENNReal.additiveLaws.listSum (keys.map fun a =>
        ENNReal.mul (ENNReal.mul scale (ENNReal.finite (weights a))) (point a)) := by
  generalize mass : NNReal.additiveLaws.listSum (keys.map weights) = total at nonzero
  generalize normalized : ENNReal.additiveLaws.listSum (keys.map fun b => ENNReal.mul
    (ENNReal.finite (NNReal.div (weights b) total)) (point b)) = again
  have sum : ENNReal.finite total =
      ENNReal.additiveLaws.listSum (keys.map fun a => ENNReal.finite (weights a)) :=
    mass ▸ NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl (fun _ _ => rfl) keys weights
  calc
    ENNReal.additiveLaws.listSum
        (keys.map fun a => ENNReal.mul (ENNReal.mul scale (ENNReal.finite (weights a))) again) =
      ENNReal.additiveLaws.listSum
        (keys.map fun a => ENNReal.mul (ENNReal.mul scale again) (ENNReal.finite (weights a))) :=
      ENNReal.additiveLaws.listSum_map_congr _
        fun a _ => by
          rw [ENNReal.mul_assoc, ENNReal.mul_comm (ENNReal.finite _), ← ENNReal.mul_assoc]
    _ = ENNReal.mul scale (ENNReal.mul (ENNReal.finite total) again) := by
      refine (ENNReal.semiring.listSum_map_mul_left keys (ENNReal.mul scale again) fun a =>
          ENNReal.finite (weights a)).trans
        ?_
      change ENNReal.mul (ENNReal.mul scale again) (ENNReal.additiveLaws.listSum _) = _
      rw [← sum, ENNReal.mul_assoc, ENNReal.mul_comm again]
    _ = ENNReal.mul scale
        (ENNReal.additiveLaws.listSum
          (keys.map fun b => ENNReal.mul (ENNReal.finite (weights b)) (point b))) := by
      congr 1
      rw [← normalized]
      refine (ENNReal.semiring.listSum_map_mul_left keys (ENNReal.finite total) fun b =>
          ENNReal.mul (ENNReal.finite (NNReal.div (weights b) total)) (point b)).symm.trans
        ?_
      exact ENNReal.additiveLaws.listSum_map_congr _ fun b _ => by
        change ENNReal.mul (ENNReal.finite total)
          (ENNReal.mul (ENNReal.finite (NNReal.div (weights b) total)) (point b)) = _
        rw [← ENNReal.mul_assoc, ENNReal.finite_mul_finite, NNReal.mul_div_cancel _ nonzero]
    _ = _ := by
      refine (ENNReal.semiring.listSum_map_mul_left keys scale fun b =>
          ENNReal.mul (ENNReal.finite (weights b)) (point b)).symm.trans
        ?_
      exact ENNReal.additiveLaws.listSum_map_congr _ fun a _ => (ENNReal.mul_assoc _ _ _).symm

/-- A vanishing sum of nonnegative terms vanishes termwise. -/
theorem listSum_eq_zero_mem {ι : Type} (keys : List ι) (values : ι → NNReal)
    (zero : NNReal.additiveLaws.listSum (keys.map values) = NNReal.zero) :
    ∀ key ∈ keys, values key = NNReal.zero := by
  induction keys with
  | nil => intro _ member; cases member
  | cons head tail induction =>
      obtain ⟨first, rest⟩ := NNReal.add_eq_zero_iff.mp zero
      intro key member
      rcases List.mem_cons.mp member with same | inner
      · exact same ▸ first
      · exact induction rest key inner

/-- The lanes of an `n + 1`-lane draw, read as slot numbers, are the first
`n + 1` slots. -/
theorem lanes_range {α : Type} (n : Nat) (term : Nat → α) :
    (indexLanes (n + 1)).list.map (fun lane => term lane.1.val) =
      (List.range (n + 1)).map term := by
  have values : (List.finRange (n + 1)).map Fin.val = List.range (n + 1) :=
    List.ext_getElem (by simp) fun _ _ _ => by simp
  have single : ∀ list : List (Fin (n + 1)),
      (list.flatMap fun coordinate => [((coordinate, ()) : Shape.Index [n + 1])]).map
          (fun lane => term lane.1.val) = (list.map Fin.val).map term := by
    intro list
    induction list with
    | nil => rfl
    | cons head tail induction =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, induction]
        rfl
  rw [← values]
  exact single _

variable {context : Ctx} {result : Ty} {n : Nat}
  (c : Likelihood.KeyCertificate context (n + 1) result) (outer : (environment context).Carrier)
  (θ d : selection.Carrier)

/-- Item `i`'s weight at each lane of an `n + 1`-lane draw: its weight at the
slot the lane numbers. -/
def lanes (i : Fin (n + 1)) (w : List Nat) : Shape.Index [n + 1] → NNReal :=
  fun lane => Target.seat c outer θ d i w lane.1.val

/-- Delete item `i` and re-seat it at a slot drawn by the categorical primitive
from its weights there: each slot with its normalized weight at positive total,
and every lane alike at total zero. -/
def siteMove (i : Fin (n + 1)) (z : List Nat) : Measure Target.Labels :=
  (laneDraw (n + 1) (lanes c outer θ d i (deleteCanon i z))).map
    (fun lane => insertCanon i.val (deleteCanon i z) lane.1.val) (MeasurableMap.from_discrete _ _)

/-- The site at item `i` as a kernel on label lists. -/
def siteStep (i : Fin (n + 1)) : Kernel Target.Labels Target.Labels where
  toFun := siteMove c outer θ d i
  measurable := fun _ =>
    ENNRealMeasurable.comp (ENNRealMeasurable.from_discrete _)
      (positions_map_measurable (Space.discrete (List Nat)) fun z => z)

omit c outer in
/-- No slot past the table count has a seat factor. -/
theorem seatFactor_beyond (w : List Nat) {b : Nat} (beyond : tables w < b) :
    seatFactor θ d w b = 0 := by
  unfold seatFactor
  split
  · rename_i empty
    subst empty
    exact ite_eq_right (by simp [tables] at beyond; omega)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- No slot past the others' table count has weight. -/
theorem seat_beyond (i : Fin (n + 1)) (w : List Nat) {b : Nat} (beyond : tables w < b) :
    Target.seat c outer θ d i w b = NNReal.zero := by
  unfold Target.seat
  rw [seatFactor_beyond θ d w beyond, ← Probability.Real.Grind.zero_eq]
  exact (congrArg (fun weight => NNReal.mul weight _) NNReal.ofReal_zero).trans (NNReal.zero_mul _)

/-- On the re-seatings of item `i` among one partition of the others, the site
moves the posterior weight onto itself. -/
theorem fiber_balance (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) (i : Fin (n + 1)) {w : List Nat}
    (member : w ∈ Target.partitions n) {set : Set (List Nat)}
    (measurable : Target.Labels.Measurable set) :
    ENNReal.additiveLaws.listSum ((List.range (tables w + 1)).map fun a =>
        ENNReal.mul (Target.weight c outer θ d (insertCanon i.val w a))
          (siteMove c outer θ d i (insertCanon i.val w a) set)) =
      ENNReal.additiveLaws.listSum ((List.range (tables w + 1)).map fun a =>
        ENNReal.mul (Target.weight c outer θ d (insertCanon i.val w a))
          (Measure.dirac Target.Labels (insertCanon i.val w a) set)) := by
  obtain ⟨valid, length⟩ := Target.mem_partitions.mp member
  have within : tables w ≤ n := length ▸ valid.tables_le_length
  have bound : ∀ a ∈ List.range (tables w + 1), a ≤ tables w := fun a below => by
    have := List.mem_range.mp below
    omega
  have back : ∀ a ∈ List.range (tables w + 1), deleteCanon i (insertCanon i.val w a) = w := fun a below =>
    congrArg Prod.fst (siteView_insert i valid length (bound a below))
  have weights :
      ∀ a ∈ List.range (tables w + 1), Target.weight c outer θ d (insertCanon i.val w a) =
          ENNReal.mul (Target.others c outer θ d i w) (ENNReal.finite (Target.seat c outer θ d i w a)) := fun a below =>
            Target.weight_site c outer θ d regime i valid length (bound a below)
  have total : laneTotal (n + 1) (lanes c outer θ d i w) =
      NNReal.additiveLaws.listSum ((List.range (n + 1)).map (Target.seat c outer θ d i w)) :=
    congrArg NNReal.additiveLaws.listSum (lanes_range n (Target.seat c outer θ d i w))
  by_cases zero : laneTotal (n + 1) (lanes c outer θ d i w) = NNReal.zero
  · have vanish := listSum_eq_zero_mem _ _ (total ▸ zero)
    refine ENNReal.additiveLaws.listSum_map_congr _ fun a below => ?_
    rw [weights a below, vanish a (List.mem_range.mpr
          (by have := bound a below; omega)),
      show ENNReal.finite NNReal.zero = ENNReal.zero from rfl, ENNReal.mul_zero, ENNReal.zero_mul,
      ENNReal.zero_mul]
  · let mass := NNReal.additiveLaws.listSum ((List.range (n + 1)).map (Target.seat c outer θ d i w))
    let point := fun b => Measure.dirac Target.Labels (insertCanon i.val w b) set
    have moved :
        ∀ a ∈ List.range (tables w + 1), siteMove c outer θ d i (insertCanon i.val w a) set =
            ENNReal.additiveLaws.listSum ((List.range (n + 1)).map fun b =>
              ENNReal.mul (ENNReal.finite (NNReal.div (Target.seat c outer θ d i w b) mass)) (point b)) := by
      intro a below
      rw [siteMove, back a below]
      refine (Measure.map_apply _ _ (MeasurableMap.from_discrete Target.Labels _) measurable).trans
        ?_
      rw [laneDraw_positive _ _ zero, categorical_apply, ← lanes_range n]
      refine ENNReal.additiveLaws.listSum_map_congr _ fun lane _ => ?_
      rw [Measure.dirac_apply _ _ (Space.discrete_measurable _)]
      show _ = ENNReal.mul _ (Measure.dirac Target.Labels (insertCanon i.val w lane.1.val) set)
      rw [Measure.dirac_apply _ _ measurable]
      unfold categoricalShare
      rw [show (indexLanes (n + 1)).list.map (lanes c outer θ d i w) = _ from lanes_range n _]
      rfl
    have extend : ∀ point : Nat → ENNReal,
        ENNReal.additiveLaws.listSum ((List.range (n + 1)).map fun a =>
            ENNReal.mul
              (ENNReal.mul (Target.others c outer θ d i w)
                (ENNReal.finite (Target.seat c outer θ d i w a)))
              (point a)) =
          ENNReal.additiveLaws.listSum ((List.range (tables w + 1)).map fun a =>
            ENNReal.mul
              (ENNReal.mul (Target.others c outer θ d i w)
                (ENNReal.finite (Target.seat c outer θ d i w a)))
              (point a)) := fun point =>
                Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum_range_extend _ _
                  (by omega)
                  fun b beyond => by
                    rw [seat_beyond c outer θ d i w beyond,
                      show ENNReal.finite NNReal.zero = ENNReal.zero from rfl, ENNReal.mul_zero,
                      ENNReal.zero_mul]
    calc
      _ = ENNReal.additiveLaws.listSum ((List.range (tables w + 1)).map fun a =>
        ENNReal.mul
          (ENNReal.mul (Target.others c outer θ d i w)
            (ENNReal.finite (Target.seat c outer θ d i w a)))
          (ENNReal.additiveLaws.listSum ((List.range (n + 1)).map fun b =>
            ENNReal.mul (ENNReal.finite (NNReal.div (Target.seat c outer θ d i w b) mass))
              (point b)))) :=
        ENNReal.additiveLaws.listSum_map_congr _
          fun a below => by rw [moved a below, weights a below]
      _ = ENNReal.additiveLaws.listSum ((List.range (tables w + 1)).map fun a =>
        ENNReal.mul
          (ENNReal.mul (Target.others c outer θ d i w)
            (ENNReal.finite (Target.seat c outer θ d i w a)))
          (point a)) := by
        rw [← extend, ← extend]
        exact refresh_balance _ _ _ _ (total ▸ zero)
      _ = _ := ENNReal.additiveLaws.listSum_map_congr _ fun a below => by rw [weights a below]

/-- Each site keeps the collapsed posterior. -/
@[trust_claim] theorem siteStep_invariant (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) (i : Fin (n + 1)) :
    KernelInvariant (Target.target c outer θ d) (siteStep c outer θ d i) := by
  unfold KernelInvariant Target.target
  rw [listSum_bind]
  apply Measure.ext
  intro set measurable
  rw [Measure.listSum_apply _ measurable, Measure.listSum_apply _ measurable]
  simp only [List.map_map]
  calc
    _ = ENNReal.additiveLaws.listSum ((Target.partitions (n + 1)).map fun z =>
      ENNReal.mul (Target.weight c outer θ d z) (siteMove c outer θ d i z set)) :=
      ENNReal.additiveLaws.listSum_map_congr _ fun z _ => by
        show ((Measure.smul _ (Measure.dirac Target.Labels z)).bind (siteStep c outer θ d i)) set =
          _
        rw [Measure.smul_bind, Measure.dirac_bind, Measure.smul_apply_measurable _ _ measurable]
        rfl
    _ = ENNReal.additiveLaws.listSum ((Target.partitions (n + 1)).map fun z =>
      ENNReal.mul (Target.weight c outer θ d z) (Measure.dirac Target.Labels z set)) := by
      rw [Target.sum_site i, Target.sum_site i]
      exact ENNReal.additiveLaws.listSum_map_congr _ fun w member =>
        fiber_balance c outer θ d regime i member measurable
    _ = _ := ENNReal.additiveLaws.listSum_map_congr _ fun z _ =>
      (Measure.smul_apply_measurable _ _ measurable).symm

/-- A kernel that moves each partition as the site does keeps the collapsed
posterior, which lives on the partitions. -/
theorem agree_invariant (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) (i : Fin (n + 1))
    (kernel : Kernel Target.Labels Target.Labels)
    (agree : ∀ z ∈ Target.partitions (n + 1), kernel z = siteMove c outer θ d i z) :
    KernelInvariant (Target.target c outer θ d) kernel := by
  have same : (Target.target c outer θ d).bind kernel =
      (Target.target c outer θ d).bind (siteStep c outer θ d i) := by
    unfold Target.target
    rw [listSum_bind, listSum_bind, List.map_map, List.map_map]
    refine congrArg Measure.listSum (List.map_congr_left fun z member => ?_)
    show (Measure.smul _ (Measure.dirac Target.Labels z)).bind kernel =
      (Measure.smul _ (Measure.dirac Target.Labels z)).bind (siteStep c outer θ d i)
    rw [Measure.smul_bind, Measure.smul_bind, Measure.dirac_bind, Measure.dirac_bind,
      agree z member]
    rfl
  exact same.trans (siteStep_invariant c outer θ d regime i)

/-- One scan: the site of every item, in item order. -/
def scan : Kernel Target.Labels Target.Labels :=
  ((List.finRange (n + 1)).map (siteStep c outer θ d)).foldr Kernel.comp (stay Target.Labels)

/-- A scan keeps the collapsed posterior. -/
@[trust_claim] theorem scan_invariant (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) :
    KernelInvariant (Target.target c outer θ d) (scan c outer θ d) :=
  invariant_cycle _ _ fun step member => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact siteStep_invariant c outer θ d regime i

end

end Examples.Studies.CollapsedGibbs.Step
