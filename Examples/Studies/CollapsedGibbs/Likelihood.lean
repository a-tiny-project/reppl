module
meta import Trust.Claim

public import Examples.Studies.CollapsedGibbs.LeaveOne
public import Probability.Measure.Exchangeable.PitmanYor.Site

@[expose] public section

set_option autoImplicit false

/-! # The collapsed likelihood of a partition

A memo block over `m` items whose scored law at every key is a mass times a
posterior (`KeyCertificate`) gives each labelling of the items a collapsed
likelihood: the product of the masses at its distinct labels (`likelihood`),
which is A's collapsed weight. When the scores ignore the assignment and the
body ignores the key, the likelihood depends only on the partition the labels
induce (`likelihood_relabel`).

At a re-seating of item `i` at slot `a` of the others' canonical partition `w`,
the likelihood splits into a factor of the others alone and a factor of the
item (`likelihood_site`):

* `retained i w` is the product of the others' masses at the blocks of `w`,
  with item `i` moved to a key no other item uses. It does not depend on `a`.
* `predictive i w a` is the mass at block `a` with the item, divided by the
  mass there without it. Where the others' mass there is positive it is the
  item's score integrated against the others' posterior at the block: its
  posterior predictive given every other item (`predictive_posterior`). At the
  new slot `a = tables w` no other item is at the key, the others' mass is one,
  and the posterior is the body's law: the prior predictive.

The split is A's per-key leave-one-out (`MemoBlock.mass_reassign`). The item's
evidence stays in the likelihood: it is the predictive factor.
-/

namespace Examples.Studies.CollapsedGibbs.Likelihood

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning Examples.Studies.CollapsedFilter.Support RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel Probability.Real Probability.Measure

noncomputable section

/-- Item labels as an assignment. -/
def assignmentOf {m : Nat} (keys : Fin m → Nat) : (space (Assignment m)).Carrier :=
  ofAtomic (.tensor [m] .nat) fun index => keys index.1

/-- The labels a list gives the items, item by item. -/
def labelsOf {m : Nat} (z : List Nat) : Fin m → Nat := fun item => z.getD item.val 0

/-- A memo block whose scored law at every key is a mass times a posterior,
whose scores ignore the assignment and whose body ignores the key. -/
structure KeyCertificate (context : Ctx) (m : Nat) (result : Ty) where
  block : MemoBlock context m result
  ready : MemoBlock.Ready block
  ignores : MemoBlock.ScoresIgnore block ready
  bodyIgnores : MemoBlock.BodyIgnoresKey block ready
  mass : Val (.nat :: Assignment m :: context) (.real .nonneg)
  massS : Safe mass Set.univ
  posterior : Code (.nat :: Assignment m :: context) .prob result
  posteriorS : Safe posterior Set.univ
  scored : ∀ input, Laws.embed .sfin (space result)
      (meaning block.localScored (MemoBlock.localScored_safe ready) input) =
    SFinite.scale (space result) (ENNReal.finite (meaning mass massS input),
      Laws.embed .prob (space result) (meaning posterior posteriorS input))

namespace KeyCertificate

variable {context : Ctx} {m : Nat} {result : Ty} (c : KeyCertificate context m result)
  (outer : (environment context).Carrier)

/-- The mass at a key under a labelling. -/
def keyMass (keys : Fin m → Nat) (key : Nat) : NNReal :=
  meaning c.mass c.massS (key, (assignmentOf keys, outer))

/-- The collapsed likelihood of a labelling: one mass per distinct label. -/
def likelihood (keys : Fin m → Nat) : ENNReal :=
  Pi.massProduct (Pi.distinct ((List.finRange m).map keys)) fun key =>
    ENNReal.finite (c.keyMass outer keys key)

/-- The mass at a key is the total mass of the key's scored law. -/
theorem keyMass_total (keys : Fin m → Nat) (key : Nat) :
    ENNReal.finite (c.keyMass outer keys key) =
      lawMeasure .sfin c.ready.firstOrder
        (Laws.embed .sfin (space result)
          (meaning c.block.localScored (MemoBlock.localScored_safe c.ready)
            (key, (assignmentOf keys, outer))))
        Set.univ :=
  (MemoBlock.mass_of_scored c.ready.firstOrder (c.scored _)).symm

/-- The mass at a key depends only on which items are at the key. -/
theorem keyMass_congr {first second : Fin m → Nat} {firstKey secondKey : Nat}
    (same : ∀ item, first item = firstKey ↔ second item = secondKey) :
    c.keyMass outer first firstKey = c.keyMass outer second secondKey := by
  apply ENNReal.finite_injective
  rw [keyMass_total, keyMass_total,
    MemoBlock.localScored_congr (first := assignmentOf first) (second := assignmentOf second)
      c.ready c.ignores c.bodyIgnores outer fun item => same item]

/-- Renaming labels injectively on the labels used keeps the likelihood. -/
@[trust_claim] theorem likelihood_relabel (keys : Fin m → Nat) (rename : Nat → Nat)
    (injective : ∀ item other, rename (keys item) = rename (keys other) → keys item = keys other) :
    c.likelihood outer (rename ∘ keys) = c.likelihood outer keys := by
  let used := Pi.distinct ((List.finRange m).map keys)
  have usedOf : ∀ key ∈ used, ∃ item, keys item = key := fun key member => by
    obtain ⟨item, _, equal⟩ := List.mem_map.mp (Pi.mem_distinct.mp member)
    exact ⟨item, equal⟩
  have nodup : (used.map rename).Nodup := List.pairwise_map.mpr <|
    (Pi.nodup_distinct _).imp_of_mem fun firstMember secondMember differ same => by
      obtain ⟨item, rfl⟩ := usedOf _ firstMember
      obtain ⟨other, rfl⟩ := usedOf _ secondMember
      exact differ (injective item other same)
  have perm : (Pi.distinct ((List.finRange m).map (rename ∘ keys))).Perm (used.map rename) := by
    refine (List.perm_ext_iff_of_nodup (Pi.nodup_distinct _) nodup).mpr fun key => ?_
    simp only [Pi.mem_distinct, List.mem_map, used, List.mem_finRange, true_and, Function.comp]
    exact ⟨fun ⟨item, equal⟩ => ⟨keys item, ⟨item, rfl⟩, equal⟩,
      fun ⟨_, ⟨item, rfl⟩, equal⟩ => ⟨item, equal⟩⟩
  unfold likelihood
  rw [Pi.massProduct_perm perm, Pi.massProduct_map]
  refine Pi.massProduct_congr fun key member =>
    congrArg ENNReal.finite (c.keyMass_congr outer fun item => ?_)
  obtain ⟨other, rfl⟩ := usedOf key member
  exact ⟨injective item other, fun equal => congrArg rename equal⟩

/-! ### The others' labels at a site -/

/-- Item `j`'s position among the others of item `i`. -/
def shift {m : Nat} (i j : Fin m) : Nat := if j.val < i.val then j.val else j.val - 1

/-- Item `i` at label `a`, and every other item at its label in `w`. -/
def keysAt {m : Nat} (i : Fin m) (w : List Nat) (a : Nat) : Fin m → Nat :=
  fun j => if j = i then a else w.getD (shift i j) 0

/-- A label no item of `w` uses and no slot names. -/
def away (w : List Nat) : Nat := tables w + 1

variable {n : Nat} (c : KeyCertificate context (n + 1) result)

/-- The others' masses at the blocks of `w`, with item `i` at no other item's
key. -/
def retained (i : Fin (n + 1)) (w : List Nat) : ENNReal :=
  Pi.massProduct (List.range (tables w)) fun key =>
    ENNReal.finite (c.keyMass outer (keysAt i w (away w)) key)

/-- Item `i`'s predictive at slot `a`: the mass of block `a` with the item over
the mass there without it. -/
def predictive (i : Fin (n + 1)) (w : List Nat) (a : Nat) : NNReal :=
  NNReal.div (c.keyMass outer (keysAt i w a) a) (c.keyMass outer (keysAt i w (away w)) a)

omit c in
theorem labelsOf_insertIdx (i : Fin (n + 1)) {w : List Nat} (length : w.length = n) (a : Nat) :
    labelsOf (w.insertIdx i.val a) = keysAt i w a := by
  funext j
  unfold labelsOf keysAt shift
  rw [List.getD_eq_getElem?_getD]
  by_cases same : j = i
  · subst same
    rw [List.getElem?_insertIdx_self, ite_eq_left (by omega), ite_eq_left rfl]
    rfl
  · rw [ite_eq_right same, List.getD_eq_getElem?_getD]
    have differs : j.val ≠ i.val := fun equal => same (Fin.ext equal)
    by_cases below : j.val < i.val
    · rw [List.getElem?_insertIdx_of_lt below, ite_eq_left below]
    · rw [List.getElem?_insertIdx_of_gt (by omega), ite_eq_right below]

omit c in
theorem backward_snoc (i : Fin (n + 1)) {w : List Nat} (length : w.length = n) (a : Nat) :
    (lastShuffle i.val).backward (w ++ [a]) = w.insertIdx i.val a := by
  have forward : (lastShuffle i.val).forward (w.insertIdx i.val a) = w ++ [a] := by
    rw [show (lastShuffle i.val).forward (w.insertIdx i.val a) =
        (w.insertIdx i.val a).eraseIdx i.val ++ (w.insertIdx i.val a)[i.val]?.toList
        from moveLast_erase i.val _,
      List.eraseIdx_insertIdx_self, List.getElem?_insertIdx_self, ite_eq_left (by omega)]
    rfl
  rw [← forward, (lastShuffle i.val).left_inverse]

omit c in
theorem labelsOf_canon {m : Nat} {x : List Nat} (length : x.length = m) :
    (labelsOf (canon x) : Fin m → Nat) = (fun label => (firstUse x).idxOf label) ∘ labelsOf x := by
  funext j
  have inside : j.val < x.length := by omega
  simp only [labelsOf, canon, Function.comp, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem inside, Option.map_some, Option.getD_some]

/-- A re-seating's likelihood is the likelihood of the item at its slot and the
others at their labels in `w`. -/
theorem likelihood_insert (i : Fin (n + 1)) {w : List Nat} (length : w.length = n) (a : Nat) :
    c.likelihood outer (labelsOf (insertCanon i.val w a)) = c.likelihood outer (keysAt i w a) := by
  have joined : (w.insertIdx i.val a).length = n + 1 := by
    rw [List.length_insertIdx_of_le_length (by omega), length]
  rw [insertCanon, backward_snoc i length, labelsOf_canon joined, labelsOf_insertIdx i length]
  refine c.likelihood_relabel outer _ _ fun item other same => ?_
  have member : ∀ j : Fin (n + 1), keysAt i w a j ∈ firstUse (w.insertIdx i.val a) := fun j => by
    rw [mem_firstUse, ← labelsOf_insertIdx i length, labelsOf, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact List.getElem_mem _
  exact idxOf_injective_on _ (member item) (member other) same

/-! ### The split at a site -/

omit outer c in
theorem keysAt_reassign (i : Fin (n + 1)) (w : List Nat) (a b : Nat) :
    assignmentOf (keysAt i w b) = MemoBlock.reassign (assignmentOf (keysAt i w a)) i b := by
  unfold assignmentOf MemoBlock.reassign keysAt
  congr 1
  funext index
  by_cases same : index.1 = i
  · rw [ite_eq_left same, ite_eq_left same]
  · rw [ite_eq_right same, ite_eq_right same]
    show w.getD (shift i index.1) 0 = keysAt i w a index.1
    rw [keysAt, ite_eq_right same]

/-- The mass of block `a` with the item is the mass there without it times the
item's predictive. -/
theorem keyMass_split (i : Fin (n + 1)) {w : List Nat} {a : Nat} (bound : a ≤ tables w) :
    ENNReal.finite (c.keyMass outer (keysAt i w a) a) =
      ENNReal.mul (ENNReal.finite (c.keyMass outer (keysAt i w (away w)) a))
        (ENNReal.finite (c.predictive outer i w a)) := by
  by_cases zero : c.keyMass outer (keysAt i w (away w)) a = NNReal.zero
  · have moved : away w ≠ assignmentOf (keysAt i w a) (i, ()) := by
      show tables w + 1 ≠ keysAt i w a i
      rw [keysAt, ite_eq_left rfl]
      omega
    have split :=
      MemoBlock.mass_reassign c.ready c.ignores c.massS c.posteriorS (assignmentOf (keysAt i w a))
        outer i moved fun current => c.scored _
    rw [← keysAt_reassign i w a (away w)] at split
    change ENNReal.finite (c.keyMass outer (keysAt i w a) (keysAt i w a i)) =
      ENNReal.mul (ENNReal.finite (c.keyMass outer (keysAt i w (away w)) (keysAt i w a i))) _ at split
    rw [keysAt, ite_eq_left rfl] at split
    rw [split, zero]
    exact (ENNReal.zero_mul _).trans (ENNReal.zero_mul _).symm
  · rw [ENNReal.finite_mul_finite, predictive, NNReal.mul_div_cancel _ zero]

/-- Where the others' mass at block `a` is positive, the item's predictive is
its score integrated against the others' posterior there. -/
@[trust_claim] theorem predictive_posterior (i : Fin (n + 1)) {w : List Nat} {a : Nat}
    (bound : a ≤ tables w) (positive : c.keyMass outer (keysAt i w (away w)) a ≠ NNReal.zero) :
    ENNReal.finite (c.predictive outer i w a) =
      lintegral
        (lawMeasure .prob c.ready.firstOrder
          (meaning c.posterior c.posteriorS (a, (assignmentOf (keysAt i w (away w)), outer))))
        (MemoBlock.scoreOn c.ready (assignmentOf (keysAt i w a)) outer i) := by
  have moved : away w ≠ assignmentOf (keysAt i w a) (i, ()) := by
    show tables w + 1 ≠ keysAt i w a i
    rw [keysAt, ite_eq_left rfl]
    omega
  have split :=
    MemoBlock.mass_reassign c.ready c.ignores c.massS c.posteriorS (assignmentOf (keysAt i w a))
      outer i moved fun current => c.scored _
  rw [← keysAt_reassign i w a (away w)] at split
  change ENNReal.finite (c.keyMass outer (keysAt i w a) (keysAt i w a i)) =
    ENNReal.mul (ENNReal.finite (c.keyMass outer (keysAt i w (away w)) (keysAt i w a i))) _ at split
  have own : keysAt i w a i = a := ite_eq_left rfl
  have read : assignmentOf (keysAt i w a) (i, ()) = a := own
  rw [own, c.keyMass_split outer i bound] at split
  rw [read] at split
  refine ENNReal.mul_right_cancel_of_finite
    (factor := ENNReal.finite (c.keyMass outer (keysAt i w (away w)) a)) True.intro ?_ ?_
  · exact ⟨ENNReal.zero_le _,
      fun below => positive (ENNReal.finite_injective (ENNReal.le_zero_iff.mp below))⟩
  · rw [ENNReal.mul_comm, split, ENNReal.mul_comm]

/-! ### The likelihood at a site -/

omit c in
/-- Another item's label is a label of `w`. -/
theorem keysAt_other_mem (i : Fin (n + 1)) {w : List Nat} (length : w.length = n) (b : Nat)
    {j : Fin (n + 1)} (other : j ≠ i) : keysAt i w b j ∈ w := by
  have differs : j.val ≠ i.val := fun equal => other (Fin.ext equal)
  have inside : shift i j < w.length := by unfold shift; split <;> omega
  rw [keysAt, ite_eq_right other, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside,
    Option.getD_some]
  exact List.getElem_mem _

omit c in
/-- Every label of `w` is another item's label. -/
theorem mem_keysAt_other (i : Fin (n + 1)) {w : List Nat} (length : w.length = n) (b : Nat)
    {k : Nat} (member : k ∈ w) : ∃ j, j ≠ i ∧ keysAt i w b j = k := by
  obtain ⟨p, inside, equal⟩ := List.mem_iff_getElem.mp member
  have := i.isLt
  have fits : (if p < i.val then p else p + 1) < n + 1 := by split <;> omega
  obtain ⟨j, value⟩ : ∃ j : Fin (n + 1), j.val = if p < i.val then p else p + 1 := ⟨⟨_, fits⟩, rfl⟩
  have other : j ≠ i := fun same => by
    rw [same] at value
    split at value <;> omega
  have position : shift i j = p := by
    unfold shift
    split <;> split at value <;> omega
  refine ⟨j, other, ?_⟩
  rw [keysAt, ite_eq_right other, position, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem inside, Option.getD_some, equal]

omit c in
/-- Multiplying one listed factor multiplies the product. -/
theorem massProduct_update {keys : List Nat} (distinct : keys.Nodup) {a : Nat} (member : a ∈ keys)
    {before after : Nat → ENNReal} {factor : ENNReal}
    (same : ∀ k ∈ keys, k ≠ a → after k = before k)
    (split : after a = ENNReal.mul (before a) factor) :
    Pi.massProduct keys after = ENNReal.mul (Pi.massProduct keys before) factor := by
  induction keys with
  | nil => cases member
  | cons key rest restEqual =>
      obtain ⟨fresh, restDistinct⟩ := List.nodup_cons.mp distinct
      rw [Pi.massProduct_cons, Pi.massProduct_cons]
      by_cases here : key = a
      · subst here
        rw [split,
          Pi.massProduct_congr fun k inner =>
            same k (List.Mem.tail _ inner) fun equal => fresh (equal ▸ inner),
          ENNReal.mul_assoc, ENNReal.mul_comm factor, ← ENNReal.mul_assoc]
      · rw [same key (List.Mem.head _) here,
          restEqual restDistinct
            ((List.mem_cons.mp member).resolve_left fun equal => here equal.symm) fun k inner =>
              same k (List.Mem.tail _ inner),
          ENNReal.mul_assoc]

/-- A re-seating's likelihood is the others' masses at the blocks of `w` times
the item's predictive at its slot. -/
@[trust_claim] theorem likelihood_site (i : Fin (n + 1)) {w : List Nat} (valid : Valid w)
    (length : w.length = n) {a : Nat} (bound : a ≤ tables w) :
    c.likelihood outer (labelsOf (insertCanon i.val w a)) =
      ENNReal.mul (c.retained outer i w) (ENNReal.finite (c.predictive outer i w a)) := by
  rw [c.likelihood_insert outer i length a]
  have used : ∀ k,
      k ∈ Pi.distinct ((List.finRange (n + 1)).map (keysAt i w a)) ↔
        k = a ∨ k < tables w := fun k => by
    rw [Pi.mem_distinct, List.mem_map]
    constructor
    · rintro ⟨j, _, rfl⟩
      by_cases same : j = i
      · left; rw [keysAt, ite_eq_left same]
      · right; exact valid.label_lt _ (keysAt_other_mem i length a same)
    · rintro (rfl | below)
      · exact ⟨i, List.mem_finRange i, ite_eq_left rfl⟩
      · obtain ⟨j, _, equal⟩ := mem_keysAt_other i length a
          (List.count_pos_iff.mp (valid.count_pos k below))
        exact ⟨j, List.mem_finRange j, equal⟩
  have outside : ∀ k,
      k ≠ a →
        k < tables w →
        ENNReal.finite (c.keyMass outer (keysAt i w a) k) =
          ENNReal.finite (c.keyMass outer (keysAt i w (away w)) k) := fun k differ below =>
            congrArg ENNReal.finite (c.keyMass_congr outer fun j => by
              show (if j = i then a else w.getD (shift i j) 0) = k ↔
                (if j = i then away w else w.getD (shift i j) 0) = k
              by_cases same : j = i
              · rw [ite_eq_left same, ite_eq_left same, away]
                constructor <;> intro <;> omega
              · rw [ite_eq_right same, ite_eq_right same])
  unfold likelihood retained
  rcases Nat.lt_or_eq_of_le bound with open_ | fresh
  · have perm : (Pi.distinct ((List.finRange (n + 1)).map (keysAt i w a))).Perm
        (List.range (tables w)) :=
      (List.perm_ext_iff_of_nodup (Pi.nodup_distinct _) List.nodup_range).mpr fun k => by
        rw [used, List.mem_range]
        omega
    rw [Pi.massProduct_perm perm]
    exact massProduct_update List.nodup_range (List.mem_range.mpr open_)
      (fun k member differ => outside k differ (List.mem_range.mp member))
      (c.keyMass_split outer i bound)
  · have perm : (Pi.distinct ((List.finRange (n + 1)).map (keysAt i w a))).Perm
        (List.range (tables w + 1)) :=
      (List.perm_ext_iff_of_nodup (Pi.nodup_distinct _) List.nodup_range).mpr fun k => by
        rw [used, List.mem_range]
        omega
    have alone : ENNReal.finite (c.keyMass outer (keysAt i w (away w)) a) = ENNReal.one := by
      rw [keyMass_total, MemoBlock.localScored_alone c.ready _ outer _ fun j => ?_,
        MemoBlock.lawMeasure_prob_univ]
      show keysAt i w (away w) j ≠ a
      by_cases same : j = i
      · rw [keysAt, ite_eq_left same, away]
        omega
      · have := valid.label_lt _ (keysAt_other_mem i length (away w) same)
        omega
    rw [Pi.massProduct_perm perm, List.range_succ, Pi.massProduct_append, Pi.massProduct_cons,
      Pi.massProduct_congr fun k member =>
        outside k
          (by have := List.mem_range.mp member; omega) (List.mem_range.mp member),
      ← fresh, c.keyMass_split outer i bound, alone]
    rw [ENNReal.one_mul]
    exact congrArg (ENNReal.mul _) (ENNReal.mul_one _)

end KeyCertificate

end

end Examples.Studies.CollapsedGibbs.Likelihood
