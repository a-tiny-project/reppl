import RePPL.Examples.PitmanYorFilter
import Problib.Measure.Kernel.Pi.Law
import Problib.Real.Grind

/-! # Partitions in first-use order

Canonical labels number the occupied blocks in their first-use order. The
restaurant factors multiply to Pitman's partition probability (TR 621,
§3.2, Theorem 25, equation (155)), including the empty partition.

These claims concern the seat-factor product and the runtime `seatWeights`
factors. Identifying the categorical seating program's law at every horizon
and arbitrary-item deletion consistency remain separate obligations.
-/

set_option autoImplicit false
namespace RePPL.Examples.PitmanYor
open Problib.Real.Construction.Dedekind
open scoped Problib.Real.Grind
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

private theorem seatingMass_snoc (θ d : selection.Carrier) (z : List Nat) (a : Nat) :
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

private theorem denominator_pos {θ d : selection.Carrier} (params : AdmissiblePY θ d)
    (n : Nat) (positive : 0 < n) : 0 < θ + (n : selection.Carrier) := by
  have cast : (1 : selection.Carrier) ≤ (n : selection.Carrier) := by
    exact (ofRat_le_iff 1 n).mpr (by exact_mod_cast Nat.succ_le_of_lt positive)
  rcases params with ⟨nonnegative, below, strength⟩ | ⟨negative, m, positiveM, strength⟩
  · grind
  · have nonnegative : (0 : selection.Carrier) ≤ (m : selection.Carrier) := ofRat_nat_nonnegative m
    have productNonnegative : 0 ≤ -(m : selection.Carrier) * d := by
      have negNonneg : le zero (-d) := by change 0 ≤ -d; grind
      have h : (0 : selection.Carrier) ≤ (m : selection.Carrier) * (-d) :=
        mul_nonnegative nonnegative negNonneg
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


/-- An iid memo product is invariant under injective reindexing. Surjectivity
is unnecessary because discarded iid coordinates integrate to one. -/
@[trust_claim] theorem iid_product_relabel {α : Type} {s : Problib.Measure.Space α}
    {μ : Problib.Measure.Measure (Problib.Measure.Space.pi fun _ : Nat => s)}
    {ν : Problib.Measure.Measure s}
    (iid : Problib.Measure.Pi.IsProduct μ (fun _ => ν)) (σ : Nat → Nat)
    (injective : Function.Injective σ) :
    μ.map (fun point k => point (σ k))
      (Problib.Measure.Space.pi_reindex (fun _ : Nat => s) σ) = μ :=
  Problib.Measure.Pi.IsProduct.ext (iid.reindex σ injective) iid

/-- The memoizer itself has the iid renaming law when its captured body law
ignores the key. This statement reads the existing QBS memo law on its
first-order measurable carrier. -/
@[trust_claim] theorem memValue_iid_relabel {context : RePPL.Ch.Ctx} {result : RePPL.Ch.Ty}
    (resultEvidence : RePPL.Ch.Semantics.FirstOrder result)
    (body : Problib.QuasiBorel.Hom
      (RePPL.Ch.HigherOrder.environment (.nat :: context))
      (RePPL.Ch.HigherOrder.laws .prob (RePPL.Ch.HigherOrder.space result)))
    (input : (RePPL.Ch.HigherOrder.environment context).Carrier)
    (ν : Problib.Measure.Measure resultEvidence.space)
    (iid : ∀ k, (Problib.QuasiBorel.Probability.StandardBorel.toGiry
      resultEvidence.standardBorel (Problib.QuasiBorel.Probability.map
        (RePPL.Ch.HigherOrder.toAtomic resultEvidence) (body (k, input)))).val = ν)
    (σ : Nat → Nat) (injective : Function.Injective σ) :
    let μ := (Problib.QuasiBorel.Probability.StandardBorel.toGiry
      (RePPL.Ch.Semantics.FirstOrder.memo .nat resultEvidence).standardBorel
      (Problib.QuasiBorel.Probability.map
        (RePPL.Ch.HigherOrder.toAtomic (.memo .nat resultEvidence))
        (RePPL.Ch.HigherOrder.memValue .nat resultEvidence body input))).val
    μ.map (fun point k => point (σ k))
      (Problib.Measure.Space.pi_reindex (fun _ : Nat => resultEvidence.space) σ) = μ := by
  dsimp only
  apply iid_product_relabel (σ := σ) (injective := injective)
  have product := RePPL.Ch.HigherOrder.memValue_isProduct .nat resultEvidence body input
  simp only [RePPL.Ch.HigherOrder.ofAtomic, iid] at product
  exact product


/-- The Appendix D parameters lie in Pitman's infinite-block domain. -/
theorem appendix_params : AdmissiblePY (1 : selection.Carrier) (1 / 2) := by
  apply Or.inl
  grind

private theorem nat_eq (n : Nat) :
    selection.ofRat (n : Rat) = (n : selection.Carrier) := rfl

private theorem half_eq : selection.ofRat (1 / 2) = (1 / 2 : selection.Carrier) := by
  rw [ofRat_div]
  rfl

/-- The actual runtime seat weights equal the specialized general predictive,
including the first seat and the zero padding. -/
@[trust_claim] theorem seatWeights_factor {n : Nat} {z : List Nat} (valid : Valid z)
    (fits : z.length ≤ n) (lane : Lane n) :
    (weightsAt n z lane).toReal = seatFactor 1 (1 / 2) z lane.1.val := by
  by_cases empty : z = []
  · subst z
    by_cases zero : lane.1.val = 0
    · have next : lane.1.val = tables [] := zero
      rw [seatWeights_new valid fits lane next]
      simp only [seatFactor, ↓reduceIte, zero, tables, List.foldl_nil]
      have rational : (1 + (1 / 2 : Rat) * (0 : Nat)) /
          ((([] : List Nat).length : Rat) + 1) = 1 := by decide +kernel
      rw [rational]
      rfl
    · rw [seatWeights_padding valid lane (by simpa [tables] using Nat.zero_lt_of_ne_zero zero),
        Problib.Real.NNReal.toReal_zero]
      simp only [seatFactor, ↓reduceIte, zero]
      rfl
  · unfold seatFactor
    rw [ite_eq_right empty]
    by_cases occupied : lane.1.val < tables z
    · rw [ite_eq_left occupied, seatWeights_occupied valid lane occupied]
      simp only [count]
      rw [ofRat_div, ofRat_sub, ofRat_add, half_eq, nat_eq, nat_eq]
      real_grind
    · rw [ite_eq_right occupied]
      by_cases next : lane.1.val = tables z
      · rw [ite_eq_left next, seatWeights_new valid fits lane next]
        rw [ofRat_div, ofRat_add, ofRat_mul, ofRat_add, half_eq, nat_eq, nat_eq]
        real_grind
      · rw [ite_eq_right next, seatWeights_padding valid lane (by omega),
          Problib.Real.NNReal.toReal_zero]
        rfl

end
end RePPL.Examples.PitmanYor
