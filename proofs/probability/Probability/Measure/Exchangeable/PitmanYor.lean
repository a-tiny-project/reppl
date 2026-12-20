module

public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

/-! Canonical partitions and their Pitman–Yor law. A valid seating opens labels
in order. First-use relabeling gives its canonical partition, and the EPPF
is invariant under relabeling and permutation. The sequential seat factors
multiply to that EPPF on every valid seating with admissible parameters. -/

set_option autoImplicit false

namespace Probability.Measure.Exchangeable.PitmanYor

open Probability.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

/-- The number of tables a seating has opened: one past its largest label. -/
def tables (seating : List Nat) : Nat :=
  seating.foldl (fun frontier label => max frontier (label + 1)) 0

/-- A valid seating: each item joins an open table or opens the next one. -/
inductive Valid : List Nat → Prop
  | nil : Valid []
  | snoc {seating : List Nat} {label : Nat} :
      Valid seating → label ≤ tables seating → Valid (seating ++ [label])

theorem tables_snoc (seating : List Nat) (label : Nat) :
    tables (seating ++ [label]) = max (tables seating) (label + 1) := by
  simp only [tables, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem foldl_tables (seating : List Nat) : ∀ start : Nat,
    seating.foldl (fun frontier label => max frontier (label + 1)) start =
      max start (seating.foldr (fun label frontier => max frontier (label + 1)) 0) := by
  induction seating with
  | nil => intro start; exact (Nat.max_zero start).symm
  | cons label rest previous =>
      intro start
      rw [List.foldl_cons, previous, List.foldr_cons]
      omega

/-- A seating with an item has an open table. -/
theorem tables_ne_zero {seating : List Nat} (nonempty : seating ≠ []) : tables seating ≠ 0 := by
  obtain ⟨label, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  rw [tables, foldl_tables, Nat.zero_max, List.foldr_cons]
  omega

namespace Valid

variable {seating : List Nat}

/-- Every label names an open table. -/
theorem label_lt (valid : Valid seating) : ∀ label ∈ seating, label < tables seating := by
  induction valid with
  | nil => intro _ member; cases member
  | @snoc seating new _ _ previous =>
      intro label member
      rw [tables_snoc]
      rcases List.mem_append.mp member with inner | last
      · have := previous label inner; omega
      · rw [List.mem_singleton.mp last]; omega

/-- Every open table holds an item. -/
theorem count_pos (valid : Valid seating) : ∀ table < tables seating, 0 < seating.count table := by
  induction valid with
  | nil => intro _ below; simp [tables] at below
  | @snoc seating new _ bound previous =>
      intro table below
      rw [tables_snoc] at below
      rw [List.count_append, List.count_singleton]
      by_cases open_ : table < tables seating
      · have := previous table open_; omega
      · have same : new = table := by omega
        simp [same]

/-- No item sits at or beyond the table count. -/
theorem count_eq_zero (valid : Valid seating) {table : Nat} (beyond : tables seating ≤ table) :
    seating.count table = 0 :=
  List.count_eq_zero.mpr fun member => by have := valid.label_lt table member; omega

/-- A seating has at most as many tables as items. -/
theorem tables_le_length (valid : Valid seating) : tables seating ≤ seating.length := by
  induction valid with
  | nil => simp [tables]
  | @snoc seating new _ bound previous =>
      rw [tables_snoc, List.length_append, List.length_singleton]; omega

/-- Seating an item at an open table or the next one keeps the seating valid,
and opens a table exactly when the item takes the next one. -/
@[trust_claim] theorem append (valid : Valid seating) {label : Nat}
    (bound : label ≤ tables seating) :
    Valid (seating ++ [label]) ∧
      tables (seating ++ [label]) =
        if label = tables seating then tables seating + 1 else tables seating := by
  refine ⟨.snoc valid bound, ?_⟩
  rw [tables_snoc]
  split <;> omega

end Valid

/-- A seating's distinct labels, in the order they were first used. -/
def firstUse : List Nat → List Nat
  | [] => []
  | label :: seating => label :: (firstUse seating).filter (fun other => decide (other ≠ label))

/-- Seating one more item adds its label when the label is new. -/
theorem firstUse_append (label : Nat) : ∀ seating : List Nat,
    firstUse (seating ++ [label]) =
      if label ∈ firstUse seating then firstUse seating else firstUse seating ++ [label]
  | [] => by simp [firstUse]
  | head :: seating => by
      have step := firstUse_append label seating
      by_cases held : label ∈ firstUse seating <;> by_cases same : label = head
      · subst same
        simp [firstUse, step, held, List.mem_filter]
      · simp [firstUse, step, held, same, List.mem_filter]
      · subst same
        simp [firstUse, step, held, List.filter_append, List.mem_filter]
      · simp [firstUse, step, held, same, List.filter_append, List.mem_filter]

/-- First-use order lists each label once. -/
theorem firstUse_nodup : ∀ seating : List Nat, (firstUse seating).Nodup
  | [] => List.nodup_nil
  | label :: seating => by
      refine List.nodup_cons.mpr ⟨fun member => ?_, ?_⟩
      · simpa using (List.mem_filter.mp member).2
      · exact (firstUse_nodup seating).sublist (List.filter_sublist ..)

/-- A valid seating's labels in first-use order are its tables in order. -/
@[trust_claim] theorem firstUse_valid {seating : List Nat} (valid : Valid seating) :
    firstUse seating = List.range (tables seating) := by
  induction valid with
  | nil => rfl
  | @snoc seating label _ bound induction =>
      rw [firstUse_append, induction, tables_snoc]
      by_cases held : label < tables seating
      · rw [ite_eq_left (List.mem_range.mpr held), Nat.max_eq_left (by omega)]
      · have next : label = tables seating := by omega
        rw [ite_eq_right (by simpa using held), next, Nat.max_eq_right (by omega), List.range_succ]

noncomputable section

/-- Replace each label by its position in first-use order. -/
def canon (z : List Nat) : List Nat := z.map (firstUse z).idxOf

theorem mem_firstUse (z : List Nat) (a : Nat) : a ∈ firstUse z ↔ a ∈ z := by
  induction z with
  | nil => simp [firstUse]
  | cons b z ih => simp [firstUse, List.mem_filter, ih]; grind

private theorem idxOf_map_injective (z : List Nat) (σ : Nat → Nat)
    (injective : Function.Injective σ) (a : Nat) :
    (z.map σ).idxOf (σ a) = z.idxOf a := by
  induction z with
  | nil => rfl
  | cons b z ih =>
      simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, injective.eq_iff, ih]

private theorem firstUse_map (z : List Nat) (σ : Nat → Nat)
    (injective : Function.Injective σ) : firstUse (z.map σ) = (firstUse z).map σ := by
  induction z with
  | nil => rfl
  | cons a z ih =>
      simp only [List.map_cons, firstUse, ih, List.filter_map]
      congr 2
      apply List.filter_congr
      intro b _
      simp [injective.eq_iff]

/-- Injective changes of names leave the partition view unchanged. -/
@[trust_claim] theorem canon_relabel (z : List Nat) (σ : Nat → Nat)
    (injective : Function.Injective σ) : canon (z.map σ) = canon z := by
  simp only [canon, firstUse_map z σ injective, List.map_map]
  apply List.map_congr_left
  intro a _
  exact idxOf_map_injective (firstUse z) σ injective a

theorem canon_snoc (z : List Nat) (a : Nat) :
    canon (z ++ [a]) = canon z ++ [(firstUse z).idxOf a] := by
  simp only [canon, List.map_append, List.map_singleton, firstUse_append]
  by_cases held : a ∈ firstUse z
  · simp only [held, ↓reduceIte]
  · simp only [held, ↓reduceIte]
    have same : z.map (firstUse z ++ [a]).idxOf = z.map (firstUse z).idxOf := by
      apply List.map_congr_left
      intro b member
      rw [List.idxOf_append, ite_eq_left ((mem_firstUse z b).mpr member)]
    rw [same, List.idxOf_append, ite_eq_right held, List.idxOf_cons_self,
      Nat.zero_add, List.idxOf_eq_length held]

/-- Canonicalization preserves the number of items. -/
theorem canon_length (z : List Nat) : (canon z).length = z.length := by simp [canon]

private theorem snoc_induction {P : List Nat → Prop} (nil : P [])
    (snoc : ∀ z a, P z → P (z ++ [a])) (z : List Nat) : P z := by
  have reverse : ∀ w : List Nat, P w.reverse := by
    intro w
    induction w with
    | nil => exact nil
    | cons a w ih => simpa only [List.reverse_cons] using snoc w.reverse a ih
  simpa only [List.reverse_reverse] using reverse z.reverse

/-- Every list represents a valid canonical seating. Its table count is the
number of distinct labels in first-use order. -/
@[trust_claim] theorem canon_valid (z : List Nat) :
    Valid (canon z) ∧ tables (canon z) = (firstUse z).length := by
  induction z using snoc_induction with
  | nil => exact ⟨.nil, rfl⟩
  | snoc z a ih =>
      rw [canon_snoc]
      have bound : (firstUse z).idxOf a ≤ tables (canon z) := by
        rw [ih.2]
        by_cases held : a ∈ firstUse z
        · exact Nat.le_of_lt (List.idxOf_lt_length_of_mem held)
        · exact Nat.le_of_eq (List.idxOf_eq_length held)
      refine ⟨Valid.snoc ih.1 bound, ?_⟩
      rw [tables_snoc, ih.2, firstUse_append]
      by_cases held : a ∈ firstUse z
      · rw [ite_eq_left held, Nat.max_eq_left]
        exact List.idxOf_lt_length_of_mem held
      · rw [ite_eq_right held, List.length_append, List.length_singleton,
          List.idxOf_eq_length held, Nat.max_eq_right (by omega)]

/-- Canonical seatings are fixed by the partition view. -/
@[trust_claim] theorem canon_eq_self {z : List Nat} (valid : Valid z) : canon z = z := by
  unfold canon
  rw [firstUse_valid valid]
  calc
    _ = z.map id := by
      apply List.map_congr_left
      intro a member
      have below := valid.label_lt a member
      have equal := (List.nodup_range (n := tables z)).idxOf_getElem a (by simpa using below)
      simpa using equal
    _ = z := List.map_id z


/-- Pitman's two parameter regimes: infinitely many possible blocks for
`0 ≤ d < 1, θ > -d`, or at most `m` blocks for `d < 0, θ = -m d`. -/
def AdmissiblePY (θ d : selection.Carrier) : Prop :=
  (0 ≤ d ∧ d < 1 ∧ -d < θ) ∨
    (d < 0 ∧ ∃ m : Nat, 0 < m ∧ θ = -(m : selection.Carrier) * d)

/-- The product `∏_{r=1}^n (a + r b)`. -/
def rising (a b : selection.Carrier) : Nat → selection.Carrier
  | 0 => 1
  | n + 1 => rising a b n * (a + ((n + 1 : Nat) : selection.Carrier) * b)

/-- All joins to a block of size `n`: `∏_{s=1}^{n-1} (s-d)`. -/
def blockFactor (d : selection.Carrier) (n : Nat) : selection.Carrier :=
  rising (-d) 1 (n - 1)

/-- A product indexed by a finite list. -/
def product (keys : List Nat) (f : Nat → selection.Carrier) : selection.Carrier :=
  keys.foldr (fun k total => f k * total) 1

/-- One factor per occupied block, regardless of its name. -/
def blockProduct (d : selection.Carrier) (z : List Nat) : selection.Carrier :=
  product (firstUse z) (fun k => blockFactor d (z.count k))

/-- The partition probability, with the empty partition given its own case. -/
def eppf (θ d : selection.Carrier) (z : List Nat) : selection.Carrier :=
  if z = [] then 1 else
    rising θ d ((firstUse z).length - 1) / rising θ 1 (z.length - 1) * blockProduct d z

/-- The predictive includes the deterministic first seat and zero padding. -/
def seatFactor (θ d : selection.Carrier) (z : List Nat) (a : Nat) : selection.Carrier :=
  if z = [] then if a = 0 then 1 else 0 else
    if a < tables z then ((z.count a : selection.Carrier) - d) / (θ + (z.length : selection.Carrier)) else
    if a = tables z then (θ + (tables z : selection.Carrier) * d) / (θ + (z.length : selection.Carrier)) else 0

/-- Multiply the sequential factors along the actual prefixes. -/
def seatingMass (θ d : selection.Carrier) (z : List Nat) : selection.Carrier :=
  (z.foldl (fun state a => (state.1 ++ [a], state.2 * seatFactor θ d state.1 a))
    (([], 1) : List Nat × selection.Carrier)).2

private theorem product_congr (keys : List Nat) {f g : Nat → selection.Carrier}
    (same : ∀ k ∈ keys, f k = g k) : product keys f = product keys g := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
      change f a * product keys f = g a * product keys g
      rw [same a (by simp), ih (fun k member => same k (by simp [member]))]

private theorem product_append (left right : List Nat) (f : Nat → selection.Carrier) :
    product (left ++ right) f = product left f * product right f := by
  induction left with
  | nil => simp only [product, List.nil_append, List.foldr_nil]; grind
  | cons a left ih =>
      simp only [List.cons_append, product, List.foldr_cons] at ih ⊢
      rw [ih]; grind

private theorem product_update (keys : List Nat) (distinct : keys.Nodup) (a : Nat)
    (member : a ∈ keys) (f : Nat → selection.Carrier) (v : selection.Carrier) :
    product keys (fun k => if k = a then f k * v else f k) = product keys f * v := by
  induction keys with
  | nil => cases member
  | cons k keys ih =>
      obtain ⟨absent, nodup⟩ := List.nodup_cons.mp distinct
      change (if k = a then f k * v else f k) * product keys _ =
        (f k * product keys f) * v
      by_cases same : k = a
      · subst k
        rw [ite_eq_left rfl]
        have unchanged : product keys (fun k => if k = a then f k * v else f k) =
            product keys f := product_congr keys fun k inside => ite_eq_right
              (fun (equal : k = a) => absent (equal ▸ inside))
        rw [unchanged]; grind
      · rw [ite_eq_right same]
        have inside : a ∈ keys := (List.mem_cons.mp member).resolve_left (Ne.symm same)
        have step := ih nodup inside
        change f k * product keys _ = (f k * product keys f) * v
        rw [step]; grind

private theorem blockFactor_succ (d : selection.Carrier) (n : Nat) (positive : 0 < n) :
    blockFactor d (n + 1) = blockFactor d n * ((n : selection.Carrier) - d) := by
  have next : n = (n - 1) + 1 := by omega
  simp only [blockFactor, Nat.add_sub_cancel]
  rw [next, rising]
  grind

private theorem blockProduct_snoc (d : selection.Carrier) {z : List Nat} (valid : Valid z) (a : Nat)
    (bound : a ≤ tables z) :
    blockProduct d (z ++ [a]) =
      if a = tables z then blockProduct d z else blockProduct d z * ((z.count a : selection.Carrier) - d) := by
  unfold blockProduct
  rw [firstUse_append]
  by_cases new : a = tables z
  · have absent : a ∉ firstUse z := by
      rw [mem_firstUse]; exact List.count_eq_zero.mp (valid.count_eq_zero (by omega))
    rw [ite_eq_right absent, ite_eq_left new, product_append]
    have same : product (firstUse z) (fun k => blockFactor d ((z ++ [a]).count k)) =
        product (firstUse z) (fun k => blockFactor d (z.count k)) := by
      apply product_congr
      intro k member
      have differs : k ≠ a := fun equal => absent (equal ▸ member)
      simp [List.count_append, Ne.symm differs]
    rw [same]
    simp only [product, List.foldr_cons, List.foldr_nil, List.count_append,
      List.count_singleton, beq_self_eq_true, ↓reduceIte, blockFactor]
    rw [valid.count_eq_zero (by omega)]
    simp only [Nat.zero_add, Nat.sub_self, rising]
    grind
  · have positive := valid.count_pos a (by omega)
    have held := (mem_firstUse z a).mpr (List.count_pos_iff.mp positive)
    rw [ite_eq_left held, ite_eq_right new]
    calc
      _ = product (firstUse z) (fun k => if k = a then
          blockFactor d (z.count k) * ((z.count a : selection.Carrier) - d) else blockFactor d (z.count k)) := by
        apply product_congr
        intro k _
        by_cases same : k = a
        · subst k
          simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte]
          exact blockFactor_succ d (z.count a) positive
        · simp [List.count_append, same, Ne.symm same]
      _ = _ := product_update _ (firstUse_nodup z) a held _ _

theorem seatingMass_snoc (θ d : selection.Carrier) (z : List Nat) (a : Nat) :
    seatingMass θ d (z ++ [a]) = seatingMass θ d z * seatFactor θ d z a := by
  have prefixEq : (z.foldl (fun state a =>
      (state.1 ++ [a], state.2 * seatFactor θ d state.1 a))
        (([], 1) : List Nat × selection.Carrier)).1 = z := by
    have general : ∀ (start : List Nat × selection.Carrier),
        (z.foldl (fun state a => (state.1 ++ [a], state.2 * seatFactor θ d state.1 a))
          start).1 = start.1 ++ z := by
      induction z with
      | nil => intro start; simp
      | cons a z ih => intro start; simp only [List.foldl_cons, ih]; simp [List.append_assoc]
    exact (general _).trans (List.nil_append z)
  simp only [seatingMass, List.foldl_append, List.foldl_cons, List.foldl_nil, prefixEq]

theorem denominator_pos {θ d : selection.Carrier} (params : AdmissiblePY θ d)
    (n : Nat) (positive : 0 < n) : 0 < θ + (n : selection.Carrier) := by
  have cast : (1 : selection.Carrier) ≤ (n : selection.Carrier) := by
    exact (ofRat_le_iff 1 n).mpr (by exact_mod_cast Nat.succ_le_of_lt positive)
  rcases params with ⟨nonnegative, below, strength⟩ | ⟨negative, m, positiveM, strength⟩
  · grind
  · have nonnegativeZero : le zero (m : selection.Carrier) := ofRat_nat_nonnegative m
    have nonnegative : (0 : selection.Carrier) ≤ (m : selection.Carrier) := by
      rw [← Probability.Real.Grind.zero_eq]; exact nonnegativeZero
    have productNonnegative : 0 ≤ -(m : selection.Carrier) * d := by
      have negNonneg : le zero (-d) := by
        rw [Probability.Real.Grind.zero_eq]; change 0 ≤ -d; grind
      have h : (0 : selection.Carrier) ≤ (m : selection.Carrier) * (-d) := by
        rw [← Probability.Real.Grind.zero_eq]; exact mul_nonnegative nonnegativeZero negNonneg
      grind
    grind

/-- Every denominator in the closed form is nonzero on Pitman's domain. -/
@[trust_claim] theorem denominator_nonzero {θ d : selection.Carrier}
    (params : AdmissiblePY θ d) (n : Nat) : rising θ 1 n ≠ 0 := by
  induction n with
  | zero => simp only [rising]; grind
  | succ n ih =>
      have positive := denominator_pos params (n + 1) (by omega)
      rw [rising]
      have nonzero : θ + ((n + 1 : Nat) : selection.Carrier) ≠ 0 := by grind
      intro h
      have hzero : rising θ 1 n = 0 := by grind
      exact ih hzero


theorem eppf_snoc {θ d : selection.Carrier} (params : AdmissiblePY θ d)
    {z : List Nat} (valid : Valid z) (a : Nat) (bound : a ≤ tables z) :
    eppf θ d (z ++ [a]) = eppf θ d z * seatFactor θ d z a := by
  have blocks := blockProduct_snoc d valid a bound
  have first := firstUse_valid valid
  have next := firstUse_valid (Valid.snoc valid bound)
  have countNext := (valid.append bound).2
  have notEmpty : z ++ [a] ≠ [] := by simp
  by_cases empty : z = []
  · subst z
    have zero : a = 0 := by simpa [tables] using bound
    subst a
    simp only [List.nil_append] at notEmpty ⊢
    simp only [eppf, notEmpty, ↓reduceIte, firstUse, List.filter_nil,
      List.length_cons, List.length_nil, Nat.sub_self, rising, blockProduct,
      product, List.foldr_cons, List.foldr_nil, List.count_cons_self,
      List.count_nil, Nat.zero_add, blockFactor, seatFactor]
    grind
  · have lengthPos : 0 < z.length := List.length_pos_iff.mpr empty
    have tablePos : 0 < tables z := by
      cases z with
      | nil => contradiction
      | cons b rest => exact Nat.zero_lt_of_lt (valid.label_lt b (by simp))
    have lengthStep : z.length = (z.length - 1) + 1 := by omega
    have tableStep : tables z = (tables z - 1) + 1 := by omega
    have denominator : rising θ 1 z.length =
        rising θ 1 (z.length - 1) * (θ + (z.length : selection.Carrier)) := by
      conv => lhs; rw [lengthStep, rising]
      rw [← lengthStep]
      grind
    have denNonzero := denominator_nonzero params (z.length - 1)
    have termPositive := denominator_pos params z.length lengthPos
    have termNonzero : θ + (z.length : selection.Carrier) ≠ 0 := by grind
    simp only [eppf, notEmpty, empty, ↓reduceIte, first, next,
      List.length_range, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      countNext, seatFactor]
    by_cases new : a = tables z
    · have numerator : rising θ d (tables z) =
          rising θ d (tables z - 1) * (θ + (tables z : selection.Carrier) * d) := by
        conv => lhs; rw [tableStep, rising]
        rw [← tableStep]
      rw [ite_eq_left new, Nat.add_sub_cancel, numerator, denominator,
        blocks, ite_eq_left new, ite_eq_right (by omega), ite_eq_left new]
      grind
    · rw [ite_eq_right new, denominator, blocks, ite_eq_right new,
        ite_eq_left (by omega)]
      grind

/-- For every finite valid seating, the sequential seat factors equal the
EPPF: creation factors, denominator factors, and one join product per block.
The statement includes unreachable traces in the finite-block regime, whose
creation product and sequential mass both vanish. -/
@[trust_claim] theorem seating_mass_eq_eppf {θ d : selection.Carrier}
    (params : AdmissiblePY θ d) {z : List Nat} (valid : Valid z) :
    seatingMass θ d z = eppf θ d z := by
  induction valid with
  | nil => simp only [seatingMass, List.foldl_nil, eppf, ↓reduceIte]
  | @snoc z a valid bound ih =>
      rw [seatingMass_snoc, ih, eppf_snoc params valid a bound]


private theorem firstUse_perm {z w : List Nat} (perm : z.Perm w) :
    (firstUse z).Perm (firstUse w) := by
  apply (List.perm_ext_iff_of_nodup (firstUse_nodup z) (firstUse_nodup w)).mpr
  intro a
  rw [mem_firstUse, mem_firstUse]
  exact perm.mem_iff

private theorem product_perm {keys other : List Nat} (perm : keys.Perm other)
    (f : Nat → selection.Carrier) : product keys f = product other f :=
  perm.foldr_eq' (fun _ _ _ _ _ => by grind) 1

/-- Reordering items preserves the block-size expression, even before
canonical labels have been chosen. -/
@[trust_claim] theorem eppf_permute (θ d : selection.Carrier) {z w : List Nat}
    (perm : z.Perm w) : eppf θ d z = eppf θ d w := by
  have sizes : blockProduct d z = blockProduct d w := by
    unfold blockProduct
    rw [product_congr (firstUse z) (fun k _ => congrArg (blockFactor d) (perm.count_eq k))]
    exact product_perm (firstUse_perm perm) _
  have length := perm.length_eq
  have empty : z = [] ↔ w = [] := by
    constructor
    · intro h; apply List.length_eq_zero_iff.mp; rw [← length, h]; rfl
    · intro h; apply List.length_eq_zero_iff.mp; rw [length, h]; rfl
  have tables := (firstUse_perm perm).length_eq
  unfold eppf
  by_cases nil : z = []
  · rw [ite_eq_left nil, ite_eq_left (empty.mp nil)]
  · rw [ite_eq_right nil, ite_eq_right (mt empty.mpr nil), length, tables, sizes]

theorem idxOf_injective_on (keys : List Nat) {a b : Nat}
    (left : a ∈ keys) (right : b ∈ keys) (same : keys.idxOf a = keys.idxOf b) : a = b := by
  have atLeft := List.getElem_idxOf (List.idxOf_lt_length_of_mem left)
  have atRight := List.getElem_idxOf (List.idxOf_lt_length_of_mem right)
  have equal : keys[keys.idxOf a]'(List.idxOf_lt_length_of_mem left) =
      keys[keys.idxOf b]'(List.idxOf_lt_length_of_mem right) := by congr 1
  exact atLeft.symm.trans (equal.trans atRight)

private theorem count_map_on (z : List Nat) (f : Nat → Nat)
    (injective : ∀ a ∈ z, ∀ b ∈ z, f a = f b → a = b) (a : Nat) (member : a ∈ z) :
    (z.map f).count (f a) = z.count a := by
  have general : ∀ w : List Nat, (∀ b ∈ w, b ∈ z) →
      (w.map f).count (f a) = w.count a := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons b w ih =>
        intro subset
        have same : f b = f a ↔ b = a :=
          ⟨injective b (subset b (by simp)) a member, congrArg f⟩
        simp only [List.map_cons, List.count_cons, beq_iff_eq, same,
          ih (fun k inside => subset k (by simp [inside]))]
  exact general z (fun _ h => h)

private theorem map_idxOf (keys : List Nat) (distinct : keys.Nodup) :
    keys.map keys.idxOf = List.range keys.length := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp only [List.getElem_map, List.getElem_range]
    exact distinct.idxOf_getElem i (by simpa using left)

/-- The block-size product is preserved by choosing canonical names. -/
@[trust_claim] theorem blockProduct_canon (d : selection.Carrier) (z : List Nat) :
    blockProduct d (canon z) = blockProduct d z := by
  have tableCount := (canon_valid z).2
  have counts : ∀ a ∈ firstUse z, (canon z).count ((firstUse z).idxOf a) = z.count a := by
    intro a member
    apply count_map_on z (firstUse z).idxOf _ a ((mem_firstUse z a).mp member)
    intro b left c right same
    exact idxOf_injective_on (firstUse z) ((mem_firstUse z b).mpr left)
      ((mem_firstUse z c).mpr right) same
  unfold blockProduct
  rw [firstUse_valid (canon_valid z).1, tableCount,
    ← map_idxOf (firstUse z) (firstUse_nodup z)]
  have mapped : ∀ keys : List Nat, product (keys.map (firstUse z).idxOf)
      (fun k => blockFactor d ((canon z).count k)) =
      product keys (fun k => blockFactor d ((canon z).count ((firstUse z).idxOf k))) := by
    intro keys; simp [product, List.foldr_map]
  rw [mapped]
  exact product_congr _ (fun a member => congrArg (blockFactor d) (counts a member))

/-- Canonical labels retain the EPPF of the represented partition. -/
@[trust_claim] theorem eppf_canon (θ d : selection.Carrier) (z : List Nat) :
    eppf θ d (canon z) = eppf θ d z := by
  have tables : (firstUse (canon z)).length = (firstUse z).length := by
    rw [firstUse_valid (canon_valid z).1, List.length_range, (canon_valid z).2]
  have empty : canon z = [] ↔ z = [] := by
    rw [← List.length_eq_zero_iff, canon_length, List.length_eq_zero_iff]
  unfold eppf
  by_cases nil : z = []
  · rw [ite_eq_left (empty.mpr nil), ite_eq_left nil]
  · rw [ite_eq_right (mt empty.mp nil), ite_eq_right nil, tables, canon_length,
      blockProduct_canon]

/-- Item permutations act through the canonical partition view. -/
@[trust_claim] theorem seating_mass_canon_permute {θ d : selection.Carrier}
    (params : AdmissiblePY θ d) {z w : List Nat} (perm : z.Perm w) :
    seatingMass θ d (canon z) = seatingMass θ d (canon w) := by
  rw [seating_mass_eq_eppf params (canon_valid z).1,
    seating_mass_eq_eppf params (canon_valid w).1, eppf_canon, eppf_canon]
  exact eppf_permute θ d perm


/-- The predictive's mass before its common denominator `θ + t`: `c_k - d` at an
open table, `θ + K d` at the next, and `0` past it, with the first seat at table
`0`. -/
def seatMass (θ d : selection.Carrier) (z : List Nat) (a : Nat) : selection.Carrier :=
  if z = [] then if a = 0 then 1 else 0 else
    if a < tables z then (z.count a : selection.Carrier) - d else
    if a = tables z then θ + (tables z : selection.Carrier) * d else 0

/-- Past the first item, the seat factor is the seat mass over `θ + t`. -/
theorem seatFactor_eq_div (θ d : selection.Carrier) {z : List Nat} (nonempty : z ≠ [])
    (a : Nat) : seatFactor θ d z a = seatMass θ d z a / (θ + (z.length : selection.Carrier)) := by
  unfold seatFactor seatMass
  rw [ite_eq_right nonempty, ite_eq_right nonempty]
  split
  · rfl
  · split
    · rfl
    · real_grind

/-- On the empty seating the seat factor is the seat mass. -/
theorem seatFactor_nil (θ d : selection.Carrier) (a : Nat) :
    seatFactor θ d [] a = seatMass θ d [] a := by
  unfold seatFactor seatMass
  rfl


end
/-- A label used first is a label of the seating. -/
public theorem mem_of_mem_firstUse : ∀ {seating : List Nat} {key : Nat},
    key ∈ Probability.Measure.Exchangeable.PitmanYor.firstUse seating → key ∈ seating
  | [], _, member => member
  | _ :: _, _, member => by
    rcases List.mem_cons.mp member with same | rest
    · exact List.mem_cons.mpr (.inl same)
    · exact List.mem_cons_of_mem _ (mem_of_mem_firstUse (List.mem_filter.mp rest).1)


end Probability.Measure.Exchangeable.PitmanYor
