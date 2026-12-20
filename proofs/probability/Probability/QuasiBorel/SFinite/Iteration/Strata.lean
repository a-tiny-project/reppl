module

public import Probability.Measure.Product.Countable
public import Probability.QuasiBorel.SFinite.Iteration.Cases
meta import Trust.Claim

/-!
# Counted families and their strata

A counted family keeps a natural count beside each output. Its stratum at `n` is
the part of its law whose count is exactly `n`, so the strata partition the
forgotten law. A positive map on counted families that forgets to `F` is one
reading of `F` with evidence over it: its least family forgets to `least F`, and
the strata of that family sum to `least F`. Counts add through a bind, so a
bind's stratum at `n` is the finite sum over `i + j = n`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v w z t

/-- The natural counts, with every subset measurable. -/
@[expose, reducible] noncomputable def count : Space.{0, 0} realSource :=
  Space.ofMeasurable Probability.Measure.Real.borel (Probability.Measure.Space.discrete Nat)

/-- Every set of counts is measurable. -/
theorem count_measurable (set : Set Nat) : count.toMeasurable.Measurable set :=
  fun accepted => accepted trivial

/-- Addition of counts. -/
@[expose] noncomputable def addCount : Hom (Space.product count count) count where
  toFun := fun (pair : Nat × Nat) => pair.1 + pair.2
  map_random := by
    intro random accepted
    have jointly : MeasurableMap
        (Probability.Measure.Space.product (Probability.Measure.Space.discrete Nat)
          (Probability.Measure.Space.discrete Nat))
        (Probability.Measure.Space.discrete Nat) (fun (pair : Nat × Nat) => pair.1 + pair.2) :=
      MeasurableMap.uncurry_of_countable_first id (fun _ _ equal => equal)
        (fun _ _ _ => trivial)
    have paired : MeasurableMap Probability.Measure.Real.borel
        (Probability.Measure.Space.product (Probability.Measure.Space.discrete Nat)
          (Probability.Measure.Space.discrete Nat))
        (fun value => ((random value).1, (random value).2)) :=
      Probability.Measure.Space.pair_measurable accepted.1 accepted.2
    intro set hset
    exact paired (jointly hset)

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}
  {U : Space.{0, w} realSource} {V : Space.{0, z} realSource}

/-- Forgets the count. -/
@[expose, reducible] noncomputable def uncounted (Y : Space.{0, v} realSource) :
    Hom (Space.product Y count) Y :=
  Space.first Y count

/-- Puts a fixed count beside each output. -/
@[expose] noncomputable def tag (Y : Space.{0, v} realSource) (n : Nat) :
    Hom Y (Space.product Y count) :=
  Space.pair (Hom.identity Y) (Hom.constant Y count n)

/-- Adds a fixed count to each output's. -/
@[expose] noncomputable def shift (Y : Space.{0, v} realSource) (i : Nat) :
    Hom (Space.product Y count) (Space.product Y count) :=
  Space.pair (Space.first Y count)
    (Hom.comp addCount (Space.pair (Hom.constant _ count i) (Space.second Y count)))

/-- The density of the outputs whose count is `n`. -/
@[expose] noncomputable def countIs (Y : Space.{0, v} realSource) (n : Nat) :
    Hom (Space.product Y count) weightSpace :=
  Hom.comp
    (Hom.ofMeasurable (function := fun k : Nat => if k = n then ENNReal.one else ENNReal.zero)
      (fun _ => trivial))
    (Space.second Y count)

/-- The part of a counted law whose count is exactly `n`, with the count
forgotten. -/
@[expose] noncomputable def stratumLaw (Y : Space.{0, v} realSource) (n : Nat) :
    Hom (object (Space.product Y count)) (object Y) :=
  Hom.comp (SFinite.map (uncounted Y)) (weight (countIs Y n))

/-- The stratum at `n` of a counted family. -/
@[expose] noncomputable def stratum (c : FamilyHom U (Space.product V count)) (n : Nat) :
    FamilyHom U V :=
  Hom.comp (stratumLaw V n) c

@[simp] theorem stratum_apply (c : FamilyHom U (Space.product V count)) (n : Nat)
    (x : U.Carrier) : stratum c n x = stratumLaw V n (c x) := rfl

/-- The stratum of a family read at a morphism is the stratum read there. -/
@[trust_claim] theorem stratum_comp {W : Space.{0, t} realSource}
    (c : FamilyHom U (Space.product V count)) (e : Hom W U) (n : Nat) :
    stratum (Hom.comp c e) n = Hom.comp (stratum c n) e := rfl

section Law

private theorem counted_region_measurable {A : Set Y.Carrier}
    (hA : Y.toMeasurable.Measurable A) (n : Nat) :
    (Space.product Y count).toMeasurable.Measurable
      (fun point : Y.Carrier × Nat => A point.1 ∧ point.2 = n) :=
  (Space.product Y count).toMeasurable.inter (by exact (Space.first Y count).toMeasurable @hA)
    (by exact (Space.second Y count).toMeasurable (count_measurable (fun k => k = n)))

/-- The stratum's mass on a set is the counted law's on that set at that count. -/
@[trust_claim] theorem stratumLaw_val (n : Nat) (law : Law (Space.product Y count))
    {A : Set Y.Carrier} (hA : Y.toMeasurable.Measurable A) :
    (stratumLaw Y n law).val A =
      law.val (fun point => A point.1 ∧ point.2 = n) := by
  rw [stratumLaw, Hom.comp_apply]
  have measurable : (Space.product Y count).toMeasurable.Measurable
      (Set.preimage (uncounted Y) A) := by exact (uncounted Y).toMeasurable @hA
  rw [map_val, Measure.map_apply _ _ _ @hA, weight_val,
    Measure.withDensity_apply _ _ @measurable,
    ← Measure.lintegral_indicator _ _ @measurable,
    Measure.apply_eq_lintegral_indicator _ (by exact counted_region_measurable @hA n)]
  apply congrArg
  funext point
  by_cases member : A point.1
  · have forgotten : A ((uncounted Y).apply point) := member
    by_cases same : point.2 = n
    · have counted : (Space.second Y count).apply point = n := same
      simp [Hom.apply, ennrealIndicator, ennrealPiecewise, Set.preimage, countIs, Hom.ofMeasurable,
        member, same, forgotten, counted]
    · have counted : ¬(Space.second Y count).apply point = n := same
      simp [Hom.apply, ennrealIndicator, ennrealPiecewise, Set.preimage, countIs, Hom.ofMeasurable,
        member, same, forgotten, counted]
  · have forgotten : ¬A ((uncounted Y).apply point) := member
    simp [Hom.apply, ennrealIndicator, ennrealPiecewise, Set.preimage, member, forgotten]

/-- A counted law's mass on a measurable set is the sum over counts. -/
theorem law_partition (law : Law (Space.product Y count))
    {B : Set (Y.Carrier × Nat)}
    (hB : (Space.product Y count).toMeasurable.Measurable B) :
    law.val B = ENNReal.tsum (fun n => law.val (fun point => B point ∧ point.2 = n)) := by
  have measurable : ∀ n, (Space.product Y count).toMeasurable.Measurable
      (fun point : Y.Carrier × Nat => B point ∧ point.2 = n) := fun n =>
    (Space.product Y count).toMeasurable.inter hB
      (by exact (Space.second Y count).toMeasurable (count_measurable (fun k => k = n)))
  have union : B = Set.iUnion (fun n point => B point ∧ point.2 = n) := by
    funext point
    apply propext
    exact ⟨fun member => ⟨point.2, member, rfl⟩, fun ⟨_, member, _⟩ => member⟩
  conv => lhs; rw [union]
  refine Measure.iUnion_disjoint _ _ measurable ?_
  intro first second different point inFirst inSecond
  exact different (inFirst.2.symm.trans inSecond.2)

/-- The strata partition the forgotten law. -/
@[trust_claim] theorem map_uncounted_eq_sum (law : Law (Space.product Y count)) :
    SFinite.map (uncounted Y) law = Law.sum (fun n => stratumLaw Y n law) := by
  apply Law.ext
  apply Measure.ext
  intro A hA
  rw [map_val, Measure.map_apply _ _ _ @hA, Law.sum_val, Measure.sum_apply _ @hA,
    law_partition law (by exact (uncounted Y).toMeasurable @hA)]
  exact ENNReal.tsum_congr fun n => (stratumLaw_val n law @hA).symm

/-- A counted law is the sum of its strata, each put back at its count. -/
@[trust_claim] theorem law_eq_sum_tag (law : Law (Space.product Y count)) :
    law = Law.sum (fun n => SFinite.map (tag Y n) (stratumLaw Y n law)) := by
  apply Law.ext
  apply Measure.ext
  intro B hB
  rw [Law.sum_val, Measure.sum_apply _ @hB, law_partition law @hB]
  apply ENNReal.tsum_congr
  intro n
  rw [map_val, Measure.map_apply _ _ _ @hB,
    stratumLaw_val n law (by exact (tag Y n).toMeasurable @hB)]
  apply congrArg
  funext point
  apply propext
  constructor
  · rintro ⟨member, same⟩
    exact ⟨by subst same; exact member, same⟩
  · rintro ⟨member, same⟩
    exact ⟨by subst same; exact member, same⟩

/-- Tagging and taking the same stratum is the identity. -/
@[trust_claim] theorem stratumLaw_tag_self (n : Nat) (law : Law Y) :
    stratumLaw Y n (SFinite.map (tag Y n) law) = law := by
  apply Law.ext
  apply Measure.ext
  intro A hA
  rw [stratumLaw_val n _ @hA, map_val,
    Measure.map_apply _ _ _ (by exact counted_region_measurable @hA n)]
  apply congrArg
  funext point
  exact propext ⟨fun member => member.1, fun member => ⟨member, rfl⟩⟩

/-- Tagging and taking another stratum is empty. -/
@[trust_claim] theorem stratumLaw_tag_other {n k : Nat} (different : k ≠ n) (law : Law Y) :
    stratumLaw Y k (SFinite.map (tag Y n) law) = zero Y := by
  apply Law.ext
  apply Measure.ext
  intro A hA
  rw [stratumLaw_val k _ @hA, map_val,
    Measure.map_apply _ _ _ (by exact counted_region_measurable @hA k)]
  have empty : Set.preimage (tag Y n) (fun point : Y.Carrier × Nat => A point.1 ∧ point.2 = k) =
      Set.empty := by
    funext point
    exact propext ⟨fun member => (different member.2.symm).elim, False.elim⟩
  refine (congrArg (fun set => law.val set) empty).trans ?_
  rw [Measure.empty_apply, zero_val, Measure.zero_apply]

/-- A stratum of a countable sum is the sum of the strata. -/
@[trust_claim] theorem stratumLaw_sum (n : Nat) (laws : Nat → Law (Space.product Y count)) :
    stratumLaw Y n (Law.sum laws) = Law.sum (fun i => stratumLaw Y n (laws i)) := by
  apply Law.ext
  apply Measure.ext
  intro A hA
  rw [stratumLaw_val n _ @hA, Law.sum_val, Measure.sum_apply _ (by exact counted_region_measurable @hA n),
    Law.sum_val, Measure.sum_apply _ @hA]
  exact ENNReal.tsum_congr fun i => (stratumLaw_val n _ @hA).symm

/-- A shifted law's stratum at `n` is the law's at `n - i`, and empty below `i`. -/
@[trust_claim] theorem stratumLaw_shift (n i : Nat) (law : Law (Space.product Y count)) :
    stratumLaw Y n (SFinite.map (shift Y i) law) =
      if i ≤ n then stratumLaw Y (n - i) law else zero Y := by
  apply Law.ext
  apply Measure.ext
  intro A hA
  rw [stratumLaw_val n _ @hA, map_val, Measure.map_apply _ _ _ (by exact counted_region_measurable @hA n)]
  split
  · rename_i below
    rw [stratumLaw_val _ _ @hA]
    apply congrArg
    funext point
    have shifted : ∀ (value : Y.Carrier) (remaining : Nat),
        (A value ∧ i + remaining = n) ↔ (A value ∧ remaining = n - i) := by
      intro value remaining
      constructor
      · rintro ⟨member, same⟩; exact ⟨member, by omega⟩
      · rintro ⟨member, same⟩; exact ⟨member, by omega⟩
    exact propext (shifted point.1 point.2)
  · rename_i above
    have never : ∀ remaining : Nat, i + remaining ≠ n :=
      fun remaining sum => above (by omega)
    have empty : Set.preimage (shift Y i)
        (fun point : Y.Carrier × Nat => A point.1 ∧ point.2 = n) = Set.empty := by
      funext point
      exact propext ⟨fun member => (never point.2 member.2).elim, False.elim⟩
    refine (congrArg (fun set => law.val set) empty).trans ?_
    rw [Measure.empty_apply, zero_val, Measure.zero_apply]

/-- Counts are unaffected by forgetting a tag. -/
theorem map_uncounted_tag (n : Nat) (law : Law Y) :
    SFinite.map (uncounted Y) (SFinite.map (tag Y n) law) = law := by
  apply Law.ext
  apply Measure.ext
  intro A hA
  rw [map_val, Measure.map_apply _ _ _ @hA, map_val,
    Measure.map_apply _ _ _ (by exact (uncounted Y).toMeasurable @hA)]
  rfl

/-- Shifting a count doesn't change the forgotten law. -/
theorem map_uncounted_shift (i : Nat) (law : Law (Space.product Y count)) :
    SFinite.map (uncounted Y) (SFinite.map (shift Y i) law) = SFinite.map (uncounted Y) law := by
  apply Law.ext
  apply Measure.ext
  intro A hA
  rw [map_val, Measure.map_apply _ _ _ @hA, map_val,
    Measure.map_apply _ _ _ (by exact (uncounted Y).toMeasurable @hA), map_val,
    Measure.map_apply _ _ _ @hA]
  rfl

end Law

/-- A series that vanishes from `N` on is its first `N` terms. -/
private theorem tsum_eq_partialSum (values : Nat → ENNReal) (N : Nat)
    (above : ∀ i, N ≤ i → values i = ENNReal.zero) :
    ENNReal.tsum values = ENNReal.partialSum values N := by
  have stable : ∀ k, ENNReal.partialSum values (N + k) = ENNReal.partialSum values N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        change ENNReal.partialSum values ((N + k) + 1) = _
        rw [ENNReal.partialSum, above _ (by omega), ENNReal.add_zero, ih]
  apply ENNReal.le_antisymm
  · apply ENNReal.tsum_le
    intro index
    by_cases below : index ≤ N
    · exact ENNReal.partialSum_monotone _ below
    · have equal := stable (index - N)
      rw [show N + (index - N) = index by omega] at equal
      rw [equal]
      exact ENNReal.le_refl _
  · exact ENNReal.partialSum_le_tsum _ _

/-- Partial sums depend only on the terms below their length. -/
private theorem partialSum_congr_below {left right : Nat → ENNReal} {count : Nat}
    (equal : ∀ index, index < count → left index = right index) :
    ENNReal.partialSum left count = ENNReal.partialSum right count := by
  induction count with
  | zero => rfl
  | succ count induction =>
      rw [ENNReal.partialSum, ENNReal.partialSum,
        induction (fun index below => equal index (by omega)), equal count (by omega)]

section Sum

variable {W : Space.{0, t} realSource}

/-- Bind distributes over a countable sum on the left. -/
theorem bind_sum_left (laws : Nat → Law W) (kernel : Hom W (object V)) :
    bind (Law.sum laws) kernel = Law.sum (fun i => bind (laws i) kernel) := by
  apply Law.ext
  rw [bind_val, Law.sum_val, Measure.bind_sum_left]
  rfl

/-- A stratum of a bind binds into the kernel's stratum. -/
theorem stratumLaw_bind (n : Nat) (law : Law W) (kernel : Hom W (object (Space.product V count))) :
    stratumLaw V n (bind law kernel) = bind law (Hom.comp (stratumLaw V n) kernel) := by
  change SFinite.map (uncounted V) (weight (countIs V n) (bind law kernel)) = _
  rw [weight_bind, map_bind]
  rfl

/-- A stratum of a bind out of a counted law is the sum over the source's
strata, each read with its count tagged on. -/
@[trust_claim] theorem stratumLaw_bind_counted (n : Nat) (law : Law (Space.product U count))
    (kernel : Hom (Space.product U count) (object (Space.product V count))) :
    stratumLaw V n (bind law kernel) = Law.sum (fun i =>
      bind (stratumLaw U i law) (Hom.comp (stratumLaw V n) (Hom.comp kernel (tag U i)))) := by
  conv => lhs; rw [law_eq_sum_tag law]
  rw [bind_sum_left, stratumLaw_sum]
  congr 1
  funext i
  rw [bind_map, stratumLaw_bind]

end Sum

section Bind

variable {W : Space.{0, t} realSource}

/-- Reads a counted output of a source beside its environment: the continuation
sees the output without its count. -/
@[expose] noncomputable def uncountContext (U : Space.{0, w} realSource)
    (V : Space.{0, z} realSource) :
    Hom (Space.product U (Space.product V count)) (Space.product U V) :=
  Space.pair (Space.first _ _) (Hom.comp (Space.first V count) (Space.second _ _))

/-- Adds the source's count to the continuation's. -/
@[expose] noncomputable def addCounts (U : Space.{0, w} realSource)
    (V : Space.{0, z} realSource) (W : Space.{0, t} realSource) :
    Hom (Space.product (Space.product U (Space.product V count)) (Space.product W count))
      (Space.product W count) :=
  Space.pair (Hom.comp (Space.first W count) (Space.second _ _))
    (Hom.comp addCount
      (Space.pair
        (Hom.comp (Space.second V count) (Hom.comp (Space.second U _) (Space.first _ _)))
        (Hom.comp (Space.second W count) (Space.second _ _))))

/-- The continuation of a counted bind: the continuation at the output without
its count, with the output's count added. -/
@[expose] noncomputable def countedRest (k : FamilyHom (Space.product U V) (Space.product W count)) :
    FamilyHom (Space.product U (Space.product V count)) (Space.product W count) :=
  Hom.comp (SFinite.map (addCounts U V W))
    (Hom.comp (strength _ _)
      (Space.pair (Hom.identity _) (Hom.comp k (uncountContext U V))))

/-- A contextual bind of counted families: the source's count is added to the
continuation's. -/
@[expose] noncomputable def bindCounted (c : FamilyHom U (Space.product V count))
    (k : FamilyHom (Space.product U V) (Space.product W count)) :
    FamilyHom U (Space.product W count) :=
  SFinite.bindContext c (countedRest k)

/-- The continuation at a counted output is the continuation at that output,
shifted by the output's count. -/
theorem countedRest_apply (k : FamilyHom (Space.product U V) (Space.product W count))
    (point : U.Carrier) (value : V.Carrier) (i : Nat) :
    countedRest k (point, (value, i)) = SFinite.map (shift W i) (k (point, value)) := by
  apply Law.ext
  apply Measure.ext
  intro A hA
  change (SFinite.map (addCounts U V W)
    (strength _ _ ((point, (value, i)), k (point, value)))).val A = _
  rw [map_val, Measure.map_apply _ _ _ @hA, strength_val,
    Measure.map_apply _ _ _ (by exact (addCounts U V W).toMeasurable @hA), map_val,
    Measure.map_apply _ _ _ @hA]
  rfl

/-- Forgetting the count of a counted bind binds the forgotten source into the
forgotten continuation. -/
@[trust_claim] theorem map_uncounted_bindCounted (c : FamilyHom U (Space.product V count))
    (k : FamilyHom (Space.product U V) (Space.product W count)) :
    Hom.comp (SFinite.map (uncounted W)) (bindCounted c k) =
      SFinite.bindContext (Hom.comp (SFinite.map (uncounted V)) c)
        (Hom.comp (SFinite.map (uncounted W)) k) := by
  apply Hom.ext
  intro point
  change SFinite.map (uncounted W) (bindCounted c k point) = _
  rw [bindCounted, bindContext_apply, map_bind, bindContext_apply]
  change _ = bind (SFinite.map (uncounted V) (c point)) _
  rw [bind_map]
  congr 1
  apply Hom.ext
  rintro ⟨value, i⟩
  change SFinite.map (uncounted W) (countedRest k (point, (value, i))) =
    SFinite.map (uncounted W) (k (point, value))
  rw [countedRest_apply, map_uncounted_shift]

/-- A counted bind's stratum at `n` is the sum over `i + j = n` of the source's
stratum at `i` bound into the continuation's at `j`. -/
@[trust_claim] theorem stratum_bindCounted (c : FamilyHom U (Space.product V count))
    (k : FamilyHom (Space.product U V) (Space.product W count)) (n : Nat) :
    stratum (bindCounted c k) n = prefixSum
      (fun i => SFinite.bindContext (stratum c i) (stratum k (n - i))) (n + 1) := by
  apply Hom.ext
  intro point
  apply Law.ext
  apply Measure.ext
  intro A hA
  rw [prefix_apply _ _ point @hA]
  change (stratumLaw W n (bindCounted c k point)).val A = _
  rw [bindCounted, bindContext_apply, stratumLaw_bind_counted, Law.sum_val,
    Measure.sum_apply _ @hA]
  have kernel : ∀ (i : Nat) (value : V.Carrier), stratumLaw W n (countedRest k (point, (value, i))) =
      if i ≤ n then stratumLaw W (n - i) (k (point, value)) else zero W := by
    intro i value
    rw [countedRest_apply, stratumLaw_shift]
  have term : ∀ i : Nat, (bind (stratumLaw V i (c point)) (Hom.comp (stratumLaw W n)
      (Hom.comp (Space.curry (countedRest k) point) (tag V i)))).val A =
      if i ≤ n then (SFinite.bindContext (stratum c i) (stratum k (n - i)) point).val A
      else ENNReal.zero := by
    intro i
    split
    · rename_i below
      rw [bindContext_apply]
      apply congrArg (fun law : Law W => law.val A)
      apply congrArg (bind (stratumLaw V i (c point)))
      apply Hom.ext
      intro value
      exact (kernel i value).trans (ite_eq_left below)
    · rename_i above
      have empty : Hom.comp (stratumLaw W n)
          (Hom.comp (Space.curry (countedRest k) point) (tag V i)) = zeroFamily V W := by
        apply Hom.ext
        intro value
        exact (kernel i value).trans (ite_eq_right above)
      rw [empty]
      exact (congrArg (fun law : Law W => law.val A) (bind_zero (stratumLaw V i (c point)))).trans
        (Measure.zero_apply _)
  rw [ENNReal.tsum_congr term, tsum_eq_partialSum _ (n + 1) (fun i above => ite_eq_right (by omega))]
  exact partialSum_congr_below (fun i below => ite_eq_left (by omega))

/-- A counted bind whose source holds count zero at a point is the plain bind
there: nothing is added to the continuation's count. -/
theorem bindCounted_of_tag_zero (c : FamilyHom U (Space.product V count))
    (k : FamilyHom (Space.product U V) (Space.product W count)) (point : U.Carrier)
    (law : Law V) (atZero : c point = SFinite.map (tag V 0) law) :
    bindCounted c k point = bind law (Space.curry k point) := by
  rw [bindCounted, bindContext_apply, atZero, bind_map]
  congr 1
  apply Hom.ext
  intro value
  change countedRest k (point, (value, (0 : Nat))) = k (point, value)
  have unshifted : shift W 0 = Hom.identity _ := by
    apply Hom.ext
    rintro ⟨output, i⟩
    exact Prod.ext rfl (Nat.zero_add i)
  rw [countedRest_apply, unshifted, map_id]
  rfl

/-- Two counted binds agree at two points where their sources agree and the
continuations agree at almost every counted output. -/
@[trust_claim] theorem bindCounted_congr_at {U' : Space.{0, w} realSource}
    (c : FamilyHom U (Space.product V count)) (c' : FamilyHom U' (Space.product V count))
    (k : FamilyHom (Space.product U V) (Space.product W count))
    (k' : FamilyHom (Space.product U' V) (Space.product W count))
    {point : U.Carrier} {point' : U'.Carrier} (sources : c point = c' point')
    (agree : (c point).val.NullSet
      (fun pair : V.Carrier × Nat => k (point, pair.1) ≠ k' (point', pair.1))) :
    bindCounted c k point = bindCounted c' k' point' := by
  apply Law.ext
  rw [bindCounted, bindCounted, bindContext_apply, bindContext_apply, bind_val, bind_val]
  rw [← sources]
  apply Measure.bind_congr_ae
  apply Measure.NullSet.mono agree
  rintro ⟨value, i⟩ differ same
  apply differ
  change (countedRest k (point, (value, i))).val = (countedRest k' (point', (value, i))).val
  rw [countedRest_apply, countedRest_apply, same]

end Bind

/-- A positive map on counted families that forgets to `F`. Forgetting is
evidence over the one reading, so there is no second recursion to keep in
agreement with it. -/
structure Counted (F : PositiveMap X Y U V) where
  /-- The reading on counted families. -/
  lift : PositiveMap X (Space.product Y count) U (Space.product V count)
  /-- Forgetting the output's count forgets the approximant's. -/
  forget : ∀ c : FamilyHom X (Space.product Y count),
    Hom.comp (SFinite.map (uncounted V)) (lift.operator c) =
      F.operator (Hom.comp (SFinite.map (uncounted Y)) c)

namespace Counted

variable {F : PositiveMap X Y U V}

/-- Evidence moves along an equality of operators. -/
@[expose] noncomputable def congr {G : PositiveMap X Y U V} (counted : Counted F)
    (same : ∀ f, G.operator f = F.operator f) : Counted G where
  lift := counted.lift
  forget := fun c => (counted.forget c).trans (same _).symm

/-- A child that never reads the approximant has count zero. -/
@[expose] noncomputable def constant (f : FamilyHom U V) : Counted (PositiveMap.constant X Y f) where
  lift := PositiveMap.constant X (Space.product Y count) (Hom.comp (SFinite.map (tag V 0)) f)
  forget := by
    intro _
    apply Hom.ext
    intro x
    exact map_uncounted_tag 0 (f x)

/-- A call of the approximant keeps the approximant's count. -/
@[expose] noncomputable def call (e : Hom U X) : Counted (PositiveMap.call (Y := Y) e) where
  lift := PositiveMap.call e
  forget := fun _ => rfl

/-- Reading at a morphism keeps the count. -/
@[expose] noncomputable def precomp {W : Space.{0, t} realSource} (counted : Counted F)
    (e : Hom W U) : Counted (F.precomp e) where
  lift := counted.lift.precomp e
  forget := by
    intro c
    apply Hom.ext
    intro x
    exact congrArg (fun family : FamilyHom U V => family (e x)) (counted.forget c)

/-- A contextual bind adds the source's count to the continuation's. -/
@[expose] noncomputable def bindContext {W : Space.{0, t} realSource} (source : Counted F)
    {G : PositiveMap X Y (Space.product U V) W} (rest : Counted G) :
    Counted (F.bindContext G) where
  lift := source.lift.bindContext (((rest.lift.precomp (uncountContext U V)).attach).map
    (addCounts U V W))
  forget := by
    intro c
    rw [PositiveMap.bindContext_operator, PositiveMap.bindContext_operator, ← source.forget,
      ← rest.forget]
    exact map_uncounted_bindCounted _ _

/-- A counted bind reads as the counted bind of its readings. -/
theorem bindContext_lift_operator {W : Space.{0, t} realSource} (source : Counted F)
    {G : PositiveMap X Y (Space.product U V) W} (rest : Counted G)
    (c : FamilyHom X (Space.product Y count)) :
    (source.bindContext rest).lift.operator c =
      bindCounted (source.lift.operator c) (rest.lift.operator c) :=
  PositiveMap.bindContext_operator _ _ c

/-- A source's counted output has no mass where its forgotten reading has none. -/
@[trust_claim] theorem null_off_region (counted : Counted F)
    (c : FamilyHom X (Space.product Y count)) {region : Set (Space.product U V).Carrier}
    (measurable : (Space.product U V).toMeasurable.Measurable region) {point : U.Carrier}
    (safeHere : safe (F.operator (Hom.comp (SFinite.map (uncounted Y)) c)) region point) :
    (counted.lift.operator c point).val.NullSet
      (fun pair : V.Carrier × Nat => ¬region (point, pair.1)) := by
  have forgotten := congrArg (fun family : FamilyHom U V => (family point).val
    (Set.complement (regionSection region point))) (counted.forget c)
  have null : (SFinite.map (uncounted V) (counted.lift.operator c point)).val
      (Set.complement (regionSection region point)) = ENNReal.zero :=
    forgotten.trans safeHere
  have complementMeasurable : V.toMeasurable.Measurable
      (Set.complement (regionSection region point)) :=
    V.toMeasurable.complement (regionSection_measurable measurable point)
  rw [map_val, Measure.map_apply _ _ _ (by exact @complementMeasurable)] at null
  exact null

/-- A case split keeps the selected branch's count. -/
@[expose] noncomputable def cases {region : Set U.Carrier}
    (measurable : U.toMeasurable.Measurable region)
    {inside : PositiveMap X Y (U.subtype region) V}
    {outside : PositiveMap X Y (U.subtype (Set.complement region)) V}
    (countedInside : Counted inside) (countedOutside : Counted outside) :
    Counted (PositiveMap.cases measurable inside outside) where
  lift := PositiveMap.cases measurable countedInside.lift countedOutside.lift
  forget := by
    intro c
    apply Hom.ext
    intro point
    by_cases member : region point
    · rw [PositiveMap.cases_inside measurable _ _ _ point member]
      change SFinite.map (uncounted V) _ = _
      simp only [← Hom.apply.eq_def]
      rw [PositiveMap.cases_inside measurable _ _ _ point member]
      exact congrArg (fun family : FamilyHom (U.subtype region) V => family ⟨point, member⟩)
        (countedInside.forget c)
    · rw [PositiveMap.cases_outside measurable _ _ _ point member]
      change SFinite.map (uncounted V) _ = _
      simp only [← Hom.apply.eq_def]
      rw [PositiveMap.cases_outside measurable _ _ _ point member]
      exact congrArg (fun family : FamilyHom (U.subtype (Set.complement region)) V =>
        family ⟨point, member⟩) (countedOutside.forget c)

/-- A reading on a region, extended by the empty law, has its reading's counts
on the region. -/
@[expose] noncomputable def extendZero {region : Set U.Carrier}
    (measurable : U.toMeasurable.Measurable region)
    {inside : PositiveMap X Y (U.subtype region) V} (counted : Counted inside) :
    Counted (PositiveMap.extendZero measurable inside) where
  lift := PositiveMap.extendZero measurable counted.lift
  forget := by
    intro c
    apply Hom.ext
    intro point
    by_cases member : region point
    · rw [PositiveMap.extendZero_inside measurable _ _ point member]
      change SFinite.map (uncounted V) _ = _
      simp only [← Hom.apply.eq_def]
      rw [PositiveMap.extendZero_inside measurable _ _ point member]
      exact congrArg (fun family : FamilyHom (U.subtype region) V => family ⟨point, member⟩)
        (counted.forget c)
    · rw [PositiveMap.extendZero_outside measurable _ _ point member]
      change SFinite.map (uncounted V) _ = _
      simp only [← Hom.apply.eq_def]
      rw [PositiveMap.extendZero_outside measurable _ _ point member, map_zero]

/-- Counted binds of zero-extended readings agree at two points where their
sources agree and their forgotten sources are safe, when their continuations
agree wherever both regions hold. -/
@[trust_claim] theorem bindContext_extendZero_congr_at {X' : Space.{0, u} realSource}
    {U' : Space.{0, w} realSource} {W : Space.{0, t} realSource}
    {F' : PositiveMap X' Y U' V} (source : Counted F) (source' : Counted F')
    {region : Set (Space.product U V).Carrier} {region' : Set (Space.product U' V).Carrier}
    (measurable : (Space.product U V).toMeasurable.Measurable region)
    (measurable' : (Space.product U' V).toMeasurable.Measurable region')
    {inside : PositiveMap X Y ((Space.product U V).subtype region) W}
    {inside' : PositiveMap X' Y ((Space.product U' V).subtype region') W}
    (rest : Counted inside) (rest' : Counted inside')
    (c : FamilyHom X (Space.product Y count)) (c' : FamilyHom X' (Space.product Y count))
    {point : U.Carrier} {point' : U'.Carrier}
    (sources : source.lift.operator c point = source'.lift.operator c' point')
    (safeHere : safe (F.operator (Hom.comp (SFinite.map (uncounted Y)) c)) region point)
    (safeThere : safe (F'.operator (Hom.comp (SFinite.map (uncounted Y)) c')) region' point')
    (agrees : ∀ value (member : region (point, value)) (member' : region' (point', value)),
      rest.lift.operator c ⟨(point, value), member⟩ =
        rest'.lift.operator c' ⟨(point', value), member'⟩) :
    (source.bindContext (rest.extendZero measurable)).lift.operator c point =
      (source'.bindContext (rest'.extendZero measurable')).lift.operator c' point' := by
  rw [bindContext_lift_operator, bindContext_lift_operator]
  refine bindCounted_congr_at _ _ _ _ sources ?_
  have here := source.null_off_region c measurable safeHere
  have there := source'.null_off_region c' measurable' safeThere
  rw [← sources] at there
  apply Measure.NullSet.mono (Measure.NullSet.union here there)
  rintro ⟨value, i⟩ differ
  by_cases member : region (point, value)
  · by_cases member' : region' (point', value)
    · apply absurd differ
      intro different
      apply different
      change (PositiveMap.extendZero measurable rest.lift).operator c (point, value) =
        (PositiveMap.extendZero measurable' rest'.lift).operator c' (point', value)
      rw [PositiveMap.extendZero_inside measurable _ _ _ member,
        PositiveMap.extendZero_inside measurable' _ _ _ member']
      exact agrees value member member'
    · exact Or.inr member'
  · exact Or.inl member

/-- One activation of the recursion counts one more. -/
@[expose] noncomputable def activated (counted : Counted F) : Counted F where
  lift := counted.lift.map (shift V 1)
  forget := by
    intro c
    refine Eq.trans ?_ (counted.forget c)
    apply Hom.ext
    intro x
    exact map_uncounted_shift 1 (counted.lift.operator c x)

/-- The counted least family: the least family of the reading on counted
families. -/
@[expose] noncomputable def least {F : PositiveMap X Y X Y} (counted : Counted F) :
    FamilyHom X (Space.product Y count) :=
  SFinite.least counted.lift

/-- Each finite unfolding of the reading on counted families forgets to the
same unfolding of `F`. -/
theorem map_uncounted_unroll {F : PositiveMap X Y X Y} (counted : Counted F) (n : Nat) :
    Hom.comp (SFinite.map (uncounted Y)) (unroll counted.lift n) = unroll F n := by
  induction n with
  | zero =>
      apply Hom.ext
      intro x
      exact map_zero _
  | succ n ih =>
      rw [unroll, counted.forget, ih]
      rfl

/-- The counted least family forgets to the least family of `F`. -/
@[trust_claim] theorem map_uncounted_least {F : PositiveMap X Y X Y} (counted : Counted F) :
    Hom.comp (SFinite.map (uncounted Y)) counted.least = SFinite.least F := by
  apply Hom.ext
  intro x
  apply Law.ext
  apply Measure.ext
  intro A hA
  simp only [Hom.comp_apply]
  rw [map_val, Measure.map_apply _ _ _ @hA, least_apply F x @hA, least,
    least_apply _ x (by exact (uncounted Y).toMeasurable @hA)]
  apply congrArg ENNReal.iSup
  funext n
  rw [← counted.map_uncounted_unroll n]
  simp only [Hom.comp_apply]
  rw [map_val, Measure.map_apply _ _ _ @hA]

/-- The strata of the counted least family sum to the least family of `F`. -/
@[trust_claim] theorem least_eq_sum_strata {F : PositiveMap X Y X Y} (counted : Counted F) :
    SFinite.least F = SFinite.sum (stratum counted.least) := by
  rw [← counted.map_uncounted_least]
  apply Hom.ext
  intro x
  exact map_uncounted_eq_sum (counted.least x)

/-- The least family on a measurable set is the supremum over `N` of the first
`N` strata. -/
@[trust_claim] theorem least_apply_strata {F : PositiveMap X Y X Y} (counted : Counted F)
    (x : X.Carrier) {A : Set Y.Carrier} (hA : Y.toMeasurable.Measurable A) :
    (SFinite.least F x).val A = ENNReal.iSup (fun N =>
      ENNReal.partialSum (fun n => (stratum counted.least n x).val A) N) := by
  rw [counted.least_eq_sum_strata, sum_apply_measurable _ x @hA]
  rfl

/-- The same for a nonnegative test. -/
@[trust_claim] theorem least_lintegral_strata {F : PositiveMap X Y X Y} (counted : Counted F)
    (x : X.Carrier) (test : Y.Carrier → ENNReal) :
    lintegral (SFinite.least F x).val test = ENNReal.iSup (fun N =>
      ENNReal.partialSum (fun n => lintegral (stratum counted.least n x).val test) N) := by
  rw [counted.least_eq_sum_strata, lintegral_sum]
  rfl

/-- The counted least family of an activated reading unfolds once. -/
theorem activated_least_unfold {F : PositiveMap X Y X Y} (counted : Counted F) :
    counted.activated.least =
      Hom.comp (SFinite.map (shift Y 1)) (counted.lift.operator counted.activated.least) :=
  (least_unfold counted.activated.lift).symm

/-- An activated reading has no stratum at count zero: the root counts. -/
@[trust_claim] theorem stratum_activated_zero {F : PositiveMap X Y X Y} (counted : Counted F) :
    stratum counted.activated.least 0 = zeroFamily X Y := by
  rw [activated_least_unfold]
  apply Hom.ext
  intro x
  exact (stratumLaw_shift 0 1 _).trans (ite_eq_right (by omega))

/-- An activated reading's stratum at `n + 1` is its reading's stratum at `n`
over the counted least family. -/
@[trust_claim] theorem stratum_activated_succ {F : PositiveMap X Y X Y} (counted : Counted F)
    (n : Nat) :
    stratum counted.activated.least (n + 1) =
      stratum (counted.lift.operator counted.activated.least) n := by
  conv => lhs; rw [activated_least_unfold]
  apply Hom.ext
  intro x
  exact (stratumLaw_shift (n + 1) 1 _).trans (ite_eq_left (by omega))

end Counted

/-- A constant's stratum at zero is its law. -/
@[trust_claim] theorem stratum_tag_zero (f : FamilyHom U V) :
    stratum (Hom.comp (SFinite.map (tag V 0)) f) 0 = f := by
  apply Hom.ext
  intro x
  exact stratumLaw_tag_self 0 (f x)

/-- A constant has no stratum above zero. -/
@[trust_claim] theorem stratum_tag_succ (f : FamilyHom U V) (n : Nat) :
    stratum (Hom.comp (SFinite.map (tag V 0)) f) (n + 1) = zeroFamily U V := by
  apply Hom.ext
  intro x
  exact stratumLaw_tag_other (by omega) (f x)

end

end Probability.QuasiBorel.SFinite
