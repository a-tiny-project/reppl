module
meta import Trust.Claim

public import Examples.Studies.CollapsedGibbs.Likelihood
public import Probability.Measure.Configuration.Position

@[expose] public section

set_option autoImplicit false

/-! # The collapsed posterior over partitions

The canonical partitions of `r` items are listed by seating each item at an
open table or the next one (`partitions`). The collapsed posterior weighs each
partition by its Pitman–Yor partition probability times its collapsed
likelihood (`weight`), and `target` is the finite sum of those weights at the
partitions, on the space of label lists.

At item `i`, the partitions of `n + 1` items are exactly the re-seatings of the
item at every slot of every partition of the others (`partitions_site`). Along
that reindexing the weight disintegrates (`weight_site`): the others' weight
(`others`: their partition probability times their masses) times the item's
weight at its slot (`seat`: its seat factor times its predictive). This is the
full scored target disintegrated at the retained-state view: the item's
evidence is the predictive factor, not erased.

Every weight statement assumes the infinite-block regime `0 ≤ d < 1`,
`θ > -d`, where the seat factors are nonnegative.
-/

namespace Examples.Studies.CollapsedGibbs.Target

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Types
open Probability Probability.Real Probability.Measure
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

noncomputable section

/-- Lists of labels, each label discrete. -/
abbrev Labels : Space (List Nat) := Space.list (Space.discrete Nat)

/-- The canonical partitions of `r` items: each one of `r - 1` items with the
last item at every slot. -/
def partitions : Nat → List (List Nat)
  | 0 => [[]]
  | r + 1 => (partitions r).flatMap fun w => (List.range (tables w + 1)).map fun a => w ++ [a]

theorem mem_partitions : ∀ {r : Nat} {z : List Nat}, z ∈ partitions r ↔ Valid z ∧ z.length = r
  | 0, z => by
      rw [partitions, List.mem_singleton]
      exact ⟨fun empty => ⟨empty ▸ .nil, empty ▸ rfl⟩,
        fun ⟨_, length⟩ => List.eq_nil_of_length_eq_zero length⟩
  | r + 1, z => by
      rw [partitions, List.mem_flatMap]
      constructor
      · rintro ⟨w, member, inner⟩
        obtain ⟨a, below, rfl⟩ := List.mem_map.mp inner
        obtain ⟨valid, length⟩ := mem_partitions.mp member
        exact ⟨.snoc valid
            (by have := List.mem_range.mp below; omega),
          by rw [List.length_append, length, List.length_singleton]⟩
      · rintro ⟨valid, length⟩
        have split : z.dropLast ++ [z.getLast (List.ne_nil_of_length_pos
              (by omega))] = z := List.dropLast_concat_getLast _
        rw [← split] at valid
        obtain ⟨previous, bound⟩ := valid_snoc_iff.mp valid
        exact ⟨z.dropLast, mem_partitions.mpr ⟨previous,
            by rw [List.length_dropLast, length]; rfl⟩,
          List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), split⟩⟩

theorem partitions_nodup : ∀ r, (partitions r).Nodup
  | 0 => List.pairwise_singleton _ _
  | r + 1 => by
      rw [partitions]
      refine List.pairwise_flatMap.mpr ⟨fun w _ =>
          List.pairwise_map.mpr <| List.nodup_range.imp
            fun {a b} (differ : a ≠ b) (same : w ++ [a] = w ++ [b]) =>
              differ (List.singleton_inj.mp (List.append_inj' same rfl).2),
        (partitions_nodup r).imp fun {w v} (differ : w ≠ v) x first y second same => by
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp first
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp second
          exact differ (List.append_inj' same rfl).1⟩

/-- At item `i`, the partitions of `n + 1` items are the item's re-seatings at
every slot of every partition of the others. -/
@[trust_claim] theorem partitions_site {n : Nat} (i : Fin (n + 1)) :
    (partitions (n + 1)).Perm
      ((partitions n).flatMap fun w => (List.range (tables w + 1)).map (insertCanon i.val w)) := by
  have view : ∀ {w},
      w ∈ partitions n →
        ∀ {a},
          a ∈ List.range (tables w + 1) →
            siteView i (insertCanon i.val w a) = (w, a) := fun member _ below =>
              siteView_insert i (mem_partitions.mp member).1 (mem_partitions.mp member).2
                (by have := List.mem_range.mp below; omega)
  refine (List.perm_ext_iff_of_nodup (partitions_nodup _) ?_).mpr fun z => ?_
  · refine List.pairwise_flatMap.mpr ⟨fun w member =>
        List.pairwise_map.mpr <| List.nodup_range.imp_of_mem
          fun {a b} first second (differ : a ≠ b) same =>
            differ <|
              congrArg Prod.snd
                ((view member first).symm.trans
                  ((congrArg (siteView i) same).trans (view member second))),
      (partitions_nodup n).imp_of_mem fun {w v} first second (differ : w ≠
        v) x inner y outer same => by
        obtain ⟨a, below, rfl⟩ := List.mem_map.mp inner
        obtain ⟨b, above, rfl⟩ := List.mem_map.mp outer
        exact differ (congrArg Prod.fst
          ((view first below).symm.trans ((congrArg (siteView i) same).trans (view second above))))⟩
  · rw [mem_partitions, List.mem_flatMap]
    constructor
    · rintro ⟨valid, length⟩
      obtain ⟨others, othersLength, bound⟩ := siteView_valid i length
      exact ⟨_, mem_partitions.mpr ⟨others, othersLength⟩,
        List.mem_map.mpr ⟨_, List.mem_range.mpr (by omega), insert_siteView i valid length⟩⟩
    · rintro ⟨w, member, inner⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp inner
      exact ⟨insertCanon_valid _ _ _, insertCanon_length _ (mem_partitions.mp member).2 _⟩

/-- A sum over the partitions of `n + 1` items is a sum over the others'
partitions of the sum over the item's slots. -/
theorem sum_site {n : Nat} (i : Fin (n + 1)) (term : List Nat → ENNReal) :
    ENNReal.additiveLaws.listSum ((partitions (n + 1)).map term) =
      ENNReal.additiveLaws.listSum ((partitions n).map fun w =>
        ENNReal.additiveLaws.listSum
          ((List.range (tables w + 1)).map fun a => term (insertCanon i.val w a))) := by
  rw [ENNReal.additiveLaws.listSum_perm ((partitions_site i).map term), List.map_flatMap]
  simp only [List.map_map]
  exact ENNReal.additiveLaws.listSum_flatMap _ _ _

/-! ### Weights -/

variable {context : Ctx} {result : Ty} {n : Nat}
  (c : Likelihood.KeyCertificate context (n + 1) result) (outer : (environment context).Carrier)
  (θ d : selection.Carrier)

/-- A partition's posterior weight: its partition probability times its
collapsed likelihood. -/
def weight (z : List Nat) : ENNReal :=
  ENNReal.mul (ENNReal.ofReal (eppf θ d z)) (c.likelihood outer (Likelihood.labelsOf z))

/-- The collapsed posterior over the canonical partitions of `n + 1` items,
unnormalized. -/
def target : Measure Labels :=
  Measure.listSum
    ((partitions (n + 1)).map fun z => Measure.smul (weight c outer θ d z) (Measure.dirac Labels z))

/-- The others' weight at item `i`: their partition probability times their
masses. -/
def others (i : Fin (n + 1)) (w : List Nat) : ENNReal :=
  ENNReal.mul (ENNReal.ofReal (eppf θ d w)) (c.retained outer i w)

/-- The item's weight at slot `a`: its seat factor times its predictive. -/
def seat (i : Fin (n + 1)) (w : List Nat) (a : Nat) : NNReal :=
  NNReal.mul (NNReal.ofReal (seatFactor θ d w a)) (c.predictive outer i w a)

/-- A re-seating's weight is the others' weight times the item's weight at its
slot. -/
@[trust_claim] theorem weight_site (regime : 0 ≤ d ∧ d < 1 ∧ -d < θ) (i : Fin (n + 1))
    {w : List Nat} (valid : Valid w) (length : w.length = n) {a : Nat} (bound : a ≤ tables w) :
    weight c outer θ d (insertCanon i.val w a) =
      ENNReal.mul (others c outer θ d i w) (ENNReal.finite (seat c outer θ d i w a)) := by
  have product : NNReal.ofReal (eppf θ d w * seatFactor θ d w a) =
      NNReal.mul (NNReal.ofReal (eppf θ d w)) (NNReal.ofReal (seatFactor θ d w a)) := by
    have left := eppf_nonnegative (Or.inl regime) valid
    have right := seatFactor_nonnegative regime valid a
    rw [← Probability.Real.Grind.zero_eq] at left right
    exact NNReal.ofReal_mul left right
  unfold weight others seat ENNReal.ofReal
  rw [eppf_site (Or.inl regime) i valid bound, c.likelihood_site outer i valid length bound,
    product, ← ENNReal.finite_mul_finite, ← ENNReal.finite_mul_finite, ENNReal.mul_mul_mul_comm]

end

end Examples.Studies.CollapsedGibbs.Target
