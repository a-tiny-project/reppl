module

public import Probability.Measure.Exchangeable.Franchise
public import Probability.Measure.Exchangeable.Franchise.Dirichlet
public import Probability.Measure.Exchangeable.PitmanYor.Predictive
public import Probability.Measure.Exchangeable.PitmanYor.Site
public import Probability.Measure.Exchangeable.PitmanYor.Urn
public import Probability.Measure.Exchangeable.CopyUrn.Marked
public import Probability.Analysis.Exponential
public import Probability.Analysis.Real.Absolute
import Probability.Measure.Integral.Density.AlmostEverywhere
import Probability.Measure.Integral.Density.Change
import Probability.Measure.Integral.Density.Dirac
import Probability.Real.Grind
meta import Trust.Claim

set_option autoImplicit false

/-!
# Discounted Pitman-Yor and Interpolated Kneser-Ney Franchises

This module extends the franchise collapse framework from Dirichlet (`d = 0`)
count stores to discounted Pitman-Yor (`0 ≤ d < 1`, `θ > -d`) restaurant stores
carrying customer and table counts `(c_k, m_k)` per category `k : Fin (V + 1)`.

Key results:
1. Exact single-restaurant predictive probability
   `((c_k - d · m_k) + (θ + d · M) · P_parent(k)) / (C + θ)` (`restaurantPredictive`),
   non-negativity, normalization to `1` (`restaurantPredictive_sum_one`), exact
   specialization to interpolated Kneser-Ney (`m_k = 1_{c_k > 0}`,
   `kneserNey_predictive_eq`), and exact recovery of Dirichlet at `d = 0`.
2. Exact aggregation from Pitman-Yor table seatings (`seating_aggregate_predictive`)
   and marked urn steps (`markedStep_aggregate_predictive` via `Marked.markedStep_mass`).
3. Exact customer insertion and deletion weight ratios at both the EPPF seating
   level (`eppf_add_existing_ratio`, `eppf_add_new_ratio`, `eppf_remove_ratio`,
   `eppf_add_remove_roundtrip`) and the `(c, m)` restaurant / hierarchical path
   levels (`addStay_removeStay_weight_eq`, `addNew_removeClose_weight_eq`,
   `sum_pathBranchWeights_eq_pathPredictive`, `pathAdd_pathRemove_roundtrip`).
4. Hierarchical backoff predictive recursion (`hierarchicalPredictive_step`,
   `hierarchicalPredictive_sum_one`) and a measure-theoretic `Franchise` /
   `TwoBranchFranchise` instance (`discountedFranchise`).
5. Surprise-gated admission (`shouldAdmit`, `shouldAdmit_iff_lt_exp`,
   `unmaterialized_zero_discrepancy`) and explicit typed bounded-memory eviction
   error bounds (`EvictionPremise`, `eviction_predictive_error_le`,
   `eviction_child_contraction`).
-/

namespace Probability.Measure.Exchangeable.Franchise.PitmanYor

public section

open Probability.Real Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis Probability.Analysis.Logarithm Probability.Analysis.Real
open Probability.Measure Probability.Measure.Real
open Probability.Measure.Kernel Probability.Measure.Kernel.Residual
open Probability.Measure.Exchangeable
open Probability.Measure.Exchangeable.PitmanYor
open Probability.Measure.Exchangeable.CopyUrn
open scoped Probability.Real.Grind

/-! ### Finite Natural Sums -/

/-- Sum of a `Nat`-valued function over `Fin n`. -/
@[expose] def finSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f 0 + finSumNat n (fun i => f i.succ)

theorem finSumNat_zero (n : Nat) : finSumNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.zero_add _ |>.trans ih

theorem finSumNat_le {n : Nat} {f g : Fin n → Nat} (bound : ∀ i, f i ≤ g i) :
    finSumNat n f ≤ finSumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      exact Nat.add_le_add (bound 0) (ih fun i => bound i.succ)

theorem finSumNat_le_elem {n : Nat} (f : Fin n → Nat) (k : Fin n) : f k ≤ finSumNat n f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      refine Fin.cases ?_ ?_ k
      · exact Nat.le_add_right _ _
      · intro i
        exact Nat.le_trans (ih (fun j => f j.succ) i) (Nat.le_add_left _ _)

theorem exists_pos_of_finSumNat_pos {n : Nat} {f : Fin n → Nat} (pos : 0 < finSumNat n f) :
    ∃ k : Fin n, 0 < f k := by
  induction n with
  | zero => simp [finSumNat] at pos
  | succ n ih =>
      by_cases h0 : 0 < f 0
      · exact ⟨0, h0⟩
      · have restPos : 0 < finSumNat n (fun i => f i.succ) := by
          simp only [finSumNat] at pos
          omega
        obtain ⟨i, hi⟩ := ih restPos
        exact ⟨i.succ, hi⟩

theorem finSumNat_pos_of_elem_pos {n : Nat} {f : Fin n → Nat} {k : Fin n} (pos : 0 < f k) :
    0 < finSumNat n f :=
  Nat.lt_of_lt_of_le pos (finSumNat_le_elem f k)

theorem finSumNat_replace_add {n : Nat} (f : Fin n → Nat) (k : Fin n) (delta : Nat) :
    finSumNat n (Pi.replace f k (f k + delta)) = finSumNat n f + delta := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      refine Fin.cases ?_ ?_ k
      · show Pi.replace f 0 (f 0 + delta) 0 +
            finSumNat n (fun i => Pi.replace f 0 (f 0 + delta) i.succ) =
          (f 0 + finSumNat n (fun i => f i.succ)) + delta
        rw [Pi.replace_same]
        have tail : (fun i : Fin n => Pi.replace f 0 (f 0 + delta) i.succ) = fun i => f i.succ :=
          funext fun i => Pi.replace_other f (f 0 + delta) (Fin.succ_ne_zero i)
        rw [tail]
        omega
      · intro j
        show Pi.replace f j.succ (f j.succ + delta) 0 +
            finSumNat n (fun i => Pi.replace f j.succ (f j.succ + delta) i.succ) =
          (f 0 + finSumNat n (fun i => f i.succ)) + delta
        rw [Pi.replace_other f _ (Fin.succ_ne_zero j).symm]
        have tail : (fun i : Fin n => Pi.replace f j.succ (f j.succ + delta) i.succ) =
            Pi.replace (fun i => f i.succ) j (f j.succ + delta) := by
          funext i
          by_cases h : i = j
          · subst h
            rw [Pi.replace_same, Pi.replace_same]
          · rw [Pi.replace_other _ _ (fun eq => h (Fin.succ_inj.mp eq)), Pi.replace_other _ _ h]
        rw [tail, ih (fun i => f i.succ) j]
        omega

theorem finSumNat_replace_sub {n : Nat} (f : Fin n → Nat) (k : Fin n) (pos : 0 < f k) :
    finSumNat n (Pi.replace f k (f k - 1)) + 1 = finSumNat n f := by
  have restored : Pi.replace (Pi.replace f k (f k - 1)) k ((Pi.replace f k (f k - 1)) k + 1) = f := by
    funext i
    by_cases h : i = k
    · subst h
      rw [Pi.replace_same, Pi.replace_same]
      omega
    · rw [Pi.replace_other _ _ h, Pi.replace_other _ _ h]
  have h := finSumNat_replace_add (Pi.replace f k (f k - 1)) k 1
  rw [restored] at h
  exact h.symm

theorem finSum_natCast (n : Nat) (f : Fin n → Nat) :
    additiveLaws.finSum n (fun i => ((f i : Nat) : Carrier)) = ((finSumNat n f : Nat) : Carrier) := by
  induction n with
  | zero =>
      show Dedekind.zero = Dedekind.selection.ofRat ((0 : Nat) : Rat)
      exact Dedekind.ofRat_zero.symm
  | succ n ih =>
      show Dedekind.add ((f 0 : Nat) : Carrier)
          (additiveLaws.finSum n fun i => ((f i.succ : Nat) : Carrier)) =
        ((f 0 + finSumNat n fun i => f i.succ : Nat) : Carrier)
      rw [ih (fun i => f i.succ)]
      show Dedekind.add (selection.ofRat (f 0 : Rat))
          (selection.ofRat (finSumNat n (fun i => f i.succ) : Rat)) =
        selection.ofRat (((f 0 + finSumNat n fun i => f i.succ : Nat) : Rat))
      rw [Rat.natCast_add, Dedekind.ofRat_add]

theorem finSum_add_grind (n : Nat) (f g : Fin n → Carrier) :
    additiveLaws.finSum n (fun i => f i + g i) =
      additiveLaws.finSum n f + additiveLaws.finSum n g := by
  show additiveLaws.finSum n (fun i => Dedekind.add (f i) (g i)) =
    Dedekind.add (additiveLaws.finSum n f) (additiveLaws.finSum n g)
  exact additiveLaws.finSum_add n f g

theorem finSum_sub_distrib (n : Nat) (f g : Fin n → Carrier) :
    additiveLaws.finSum n (fun i => f i - g i) =
      additiveLaws.finSum n f - additiveLaws.finSum n g := by
  induction n with
  | zero =>
      show Dedekind.zero = Dedekind.zero - Dedekind.zero
      real_grind
  | succ n ih =>
      show Dedekind.add (f 0 - g 0) (additiveLaws.finSum n fun i => f i.succ - g i.succ) =
        Dedekind.add (f 0) (additiveLaws.finSum n fun i => f i.succ) -
          Dedekind.add (g 0) (additiveLaws.finSum n fun i => g i.succ)
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      real_grind

theorem finSum_mul_left (n : Nat) (c : Carrier) (f : Fin n → Carrier) :
    additiveLaws.finSum n (fun i => c * f i) = c * additiveLaws.finSum n f := by
  induction n with
  | zero =>
      show Dedekind.zero = c * Dedekind.zero
      real_grind
  | succ n ih =>
      show Dedekind.add (c * f 0) (additiveLaws.finSum n fun i => c * f i.succ) =
        c * Dedekind.add (f 0) (additiveLaws.finSum n fun i => f i.succ)
      rw [ih (fun i => f i.succ)]
      real_grind

theorem finSum_div_right (n : Nat) (f : Fin n → Carrier) (denom : Carrier) :
    additiveLaws.finSum n (fun i => f i / denom) = additiveLaws.finSum n f / denom := by
  induction n with
  | zero =>
      show Dedekind.zero = Dedekind.zero / denom
      real_grind
  | succ n ih =>
      show Dedekind.add (f 0 / denom) (additiveLaws.finSum n fun i => f i.succ / denom) =
        Dedekind.add (f 0) (additiveLaws.finSum n fun i => f i.succ) / denom
      rw [ih (fun i => f i.succ)]
      real_grind

theorem finSum_congr {n : Nat} {f g : Fin n → Carrier} (eq : ∀ i, f i = g i) :
    additiveLaws.finSum n f = additiveLaws.finSum n g := by
  have h : f = g := funext eq
  rw [h]

private theorem natCast_le {a b : Nat} (h : a ≤ b) : (a : Carrier) ≤ (b : Carrier) :=
  (ofRat_le_iff a b).mpr (by exact_mod_cast h)

private theorem natCast_nonneg (a : Nat) : (0 : Carrier) ≤ (a : Carrier) := by
  have h := ofRat_nat_nonnegative a
  rwa [Probability.Real.Grind.zero_eq] at h

private theorem le_zero_to_dedekind {x : Carrier} (h : (0 : Carrier) ≤ x) :
    Dedekind.le Dedekind.zero x := by
  rwa [← Probability.Real.Grind.zero_eq] at h

private theorem prod_nonneg {a b : Carrier} (ha : (0 : Carrier) ≤ a) (hb : (0 : Carrier) ≤ b) :
    (0 : Carrier) ≤ a * b := by
  rw [← Probability.Real.Grind.zero_eq] at ha hb ⊢
  exact mul_nonnegative ha hb

private theorem div_nonneg' {a b : Carrier} (ha : (0 : Carrier) ≤ a) (hb : (0 : Carrier) ≤ b) :
    (0 : Carrier) ≤ a / b := by
  rw [← Probability.Real.Grind.zero_eq] at ha hb ⊢
  exact div_nonnegative ha hb

/-! ### Discounted Pitman-Yor Restaurant `(c, m)` Count Store -/

/-- A single restaurant's `(customer, table)` count store over `dimension + 1`
discrete dishes (categories). -/
structure Restaurant (dimension : Nat) where
  /-- Number of customers seated at tables serving each dish (`c_k`). -/
  customers : Fin (dimension + 1) → Nat
  /-- Number of open tables serving each dish (`m_k`). -/
  tables : Fin (dimension + 1) → Nat

namespace Restaurant

variable {dimension : Nat}

/-- The empty restaurant with zero customers and zero tables. -/
@[expose] def empty : Restaurant dimension where
  customers := fun _ => 0
  tables := fun _ => 0

/-- Total customer count `C = ∑_k c_k`. -/
@[expose] def totalCustomersNat (r : Restaurant dimension) : Nat :=
  finSumNat (dimension + 1) r.customers

/-- Total open table count `M = ∑_k m_k`. -/
@[expose] def totalTablesNat (r : Restaurant dimension) : Nat :=
  finSumNat (dimension + 1) r.tables

/-- Total customer count `C` as a Dedekind real. -/
@[expose] noncomputable def totalCustomers (r : Restaurant dimension) : Carrier :=
  (r.totalCustomersNat : Carrier)

/-- Total table count `M` as a Dedekind real. -/
@[expose] noncomputable def totalTables (r : Restaurant dimension) : Carrier :=
  (r.totalTablesNat : Carrier)

/-- Validity invariant of a Pitman-Yor restaurant count store: every dish has at
most as many tables as customers (`m_k ≤ c_k`), and every dish with at least one
customer has at least one table (`c_k > 0 → m_k > 0`). -/
@[expose] def Valid (r : Restaurant dimension) : Prop :=
  (∀ k, r.tables k ≤ r.customers k) ∧ (∀ k, 0 < r.customers k → 0 < r.tables k)

/-- Exact interpolated Kneser-Ney regime: each dish has exactly one table iff it
has at least one customer (`m_k = 1_{c_k > 0}`). -/
@[expose] def IsKneserNey (r : Restaurant dimension) : Prop :=
  ∀ k, r.tables k = if 0 < r.customers k then 1 else 0

theorem empty_totalCustomersNat : (empty (dimension := dimension)).totalCustomersNat = 0 :=
  finSumNat_zero (dimension + 1)

theorem empty_totalTablesNat : (empty (dimension := dimension)).totalTablesNat = 0 :=
  finSumNat_zero (dimension + 1)

theorem empty_valid : (empty (dimension := dimension)).Valid :=
  ⟨fun _ => Nat.le_refl 0, fun _ h => absurd h (Nat.lt_irrefl 0)⟩

theorem empty_isKneserNey : (empty (dimension := dimension)).IsKneserNey :=
  fun _ => rfl

/-- Every interpolated Kneser-Ney count store is a valid Pitman-Yor restaurant. -/
@[trust_claim] theorem IsKneserNey.valid {r : Restaurant dimension} (kn : r.IsKneserNey) :
    r.Valid := by
  refine ⟨fun k => ?_, fun k pos => ?_⟩
  · rw [kn k]
    split
    · omega
    · exact Nat.zero_le _
  · rw [kn k, ite_eq_left pos]
    exact Nat.zero_lt_one

theorem Valid.tables_eq_zero {r : Restaurant dimension} (valid : r.Valid)
    {k : Fin (dimension + 1)} (zero : r.customers k = 0) : r.tables k = 0 :=
  Nat.eq_zero_of_le_zero (zero ▸ valid.1 k)

theorem Valid.totalTables_le_totalCustomers {r : Restaurant dimension} (valid : r.Valid) :
    r.totalTablesNat ≤ r.totalCustomersNat :=
  finSumNat_le valid.1

theorem Valid.totalTables_pos_of_totalCustomers_pos {r : Restaurant dimension} (valid : r.Valid)
    (pos : 0 < r.totalCustomersNat) : 0 < r.totalTablesNat := by
  obtain ⟨k, hk⟩ := exists_pos_of_finSumNat_pos pos
  exact finSumNat_pos_of_elem_pos (valid.2 k hk)

theorem Valid.totalCustomers_eq_zero_iff_totalTables {r : Restaurant dimension} (valid : r.Valid) :
    r.totalCustomersNat = 0 ↔ r.totalTablesNat = 0 := by
  constructor
  · intro h
    have le := valid.totalTables_le_totalCustomers
    omega
  · intro h
    by_cases pos : 0 < r.totalCustomersNat
    · have := valid.totalTables_pos_of_totalCustomers_pos pos
      omega
    · omega

/-- Seat a customer of dish `k` at an existing table of dish `k` (`c_k ↦ c_k + 1`, `m_k` unchanged). -/
@[expose] noncomputable def addStay (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    Restaurant dimension where
  customers := Pi.replace r.customers k (r.customers k + 1)
  tables := r.tables

/-- Seat a customer of dish `k` at a newly opened table (`c_k ↦ c_k + 1`, `m_k ↦ m_k + 1`). -/
@[expose] noncomputable def addNew (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    Restaurant dimension where
  customers := Pi.replace r.customers k (r.customers k + 1)
  tables := Pi.replace r.tables k (r.tables k + 1)

/-- Remove a customer of dish `k` from a multi-customer table (`c_k ↦ c_k - 1`, `m_k` unchanged). -/
@[expose] noncomputable def removeStay (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    Restaurant dimension where
  customers := Pi.replace r.customers k (r.customers k - 1)
  tables := r.tables

/-- Remove the sole customer from a singleton table of dish `k`, closing that table
(`c_k ↦ c_k - 1`, `m_k ↦ m_k - 1`). -/
@[expose] noncomputable def removeClose (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    Restaurant dimension where
  customers := Pi.replace r.customers k (r.customers k - 1)
  tables := Pi.replace r.tables k (r.tables k - 1)

theorem addStay_totalCustomersNat (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    (r.addStay k).totalCustomersNat = r.totalCustomersNat + 1 :=
  finSumNat_replace_add r.customers k 1

theorem addStay_totalTablesNat (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    (r.addStay k).totalTablesNat = r.totalTablesNat :=
  rfl

theorem addNew_totalCustomersNat (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    (r.addNew k).totalCustomersNat = r.totalCustomersNat + 1 :=
  finSumNat_replace_add r.customers k 1

theorem addNew_totalTablesNat (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    (r.addNew k).totalTablesNat = r.totalTablesNat + 1 :=
  finSumNat_replace_add r.tables k 1

theorem removeStay_totalCustomersNat (r : Restaurant dimension) (k : Fin (dimension + 1))
    (pos : 0 < r.customers k) :
    (r.removeStay k).totalCustomersNat + 1 = r.totalCustomersNat :=
  finSumNat_replace_sub r.customers k pos

theorem removeStay_totalTablesNat (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    (r.removeStay k).totalTablesNat = r.totalTablesNat :=
  rfl

theorem removeClose_totalCustomersNat (r : Restaurant dimension) (k : Fin (dimension + 1))
    (pos : 0 < r.customers k) :
    (r.removeClose k).totalCustomersNat + 1 = r.totalCustomersNat :=
  finSumNat_replace_sub r.customers k pos

theorem removeClose_totalTablesNat (r : Restaurant dimension) (k : Fin (dimension + 1))
    (pos : 0 < r.tables k) :
    (r.removeClose k).totalTablesNat + 1 = r.totalTablesNat :=
  finSumNat_replace_sub r.tables k pos

theorem addStay_valid {r : Restaurant dimension} (valid : r.Valid) {k : Fin (dimension + 1)}
    (present : 0 < r.tables k) : (r.addStay k).Valid := by
  refine ⟨fun j => ?_, fun j pos => ?_⟩
  · by_cases h : j = k
    · subst h
      change r.tables j ≤ Pi.replace r.customers j (r.customers j + 1) j
      rw [Pi.replace_same]
      exact Nat.le_trans (valid.1 j) (Nat.le_succ _)
    · change r.tables j ≤ Pi.replace r.customers k (r.customers k + 1) j
      rw [Pi.replace_other _ _ h]
      exact valid.1 j
  · by_cases h : j = k
    · subst h; exact present
    · change 0 < Pi.replace r.customers k (r.customers k + 1) j at pos
      rw [Pi.replace_other _ _ h] at pos
      exact valid.2 j pos

theorem addNew_valid {r : Restaurant dimension} (valid : r.Valid) (k : Fin (dimension + 1)) :
    (r.addNew k).Valid := by
  refine ⟨fun j => ?_, fun j pos => ?_⟩
  · by_cases h : j = k
    · subst h
      change Pi.replace r.tables j (r.tables j + 1) j ≤ Pi.replace r.customers j (r.customers j + 1) j
      rw [Pi.replace_same, Pi.replace_same]
      exact Nat.succ_le_succ (valid.1 j)
    · change Pi.replace r.tables k (r.tables k + 1) j ≤ Pi.replace r.customers k (r.customers k + 1) j
      rw [Pi.replace_other _ _ h, Pi.replace_other _ _ h]
      exact valid.1 j
  · by_cases h : j = k
    · subst h
      change 0 < Pi.replace r.tables j (r.tables j + 1) j
      rw [Pi.replace_same]
      exact Nat.succ_pos _
    · change 0 < Pi.replace r.customers k (r.customers k + 1) j at pos
      rw [Pi.replace_other _ _ h] at pos
      change 0 < Pi.replace r.tables k (r.tables k + 1) j
      rw [Pi.replace_other _ _ h]
      exact valid.2 j pos

theorem removeStay_valid {r : Restaurant dimension} (valid : r.Valid) {k : Fin (dimension + 1)}
    (room : r.tables k < r.customers k) : (r.removeStay k).Valid := by
  refine ⟨fun j => ?_, fun j pos => ?_⟩
  · by_cases h : j = k
    · subst h
      change r.tables j ≤ Pi.replace r.customers j (r.customers j - 1) j
      rw [Pi.replace_same]
      omega
    · change r.tables j ≤ Pi.replace r.customers k (r.customers k - 1) j
      rw [Pi.replace_other _ _ h]
      exact valid.1 j
  · by_cases h : j = k
    · subst h
      exact valid.2 j (by omega)
    · change 0 < Pi.replace r.customers k (r.customers k - 1) j at pos
      rw [Pi.replace_other _ _ h] at pos
      exact valid.2 j pos

theorem removeClose_valid {r : Restaurant dimension} (valid : r.Valid) {k : Fin (dimension + 1)}
    (hasTable : 0 < r.tables k) (closesCleanly : r.tables k = 1 → r.customers k = 1) :
    (r.removeClose k).Valid := by
  have hasCust : 0 < r.customers k := Nat.lt_of_lt_of_le hasTable (valid.1 k)
  refine ⟨fun j => ?_, fun j pos => ?_⟩
  · by_cases h : j = k
    · subst h
      change Pi.replace r.tables j (r.tables j - 1) j ≤ Pi.replace r.customers j (r.customers j - 1) j
      rw [Pi.replace_same, Pi.replace_same]
      have le := valid.1 j
      omega
    · change Pi.replace r.tables k (r.tables k - 1) j ≤ Pi.replace r.customers k (r.customers k - 1) j
      rw [Pi.replace_other _ _ h, Pi.replace_other _ _ h]
      exact valid.1 j
  · by_cases h : j = k
    · subst h
      change 0 < Pi.replace r.customers j (r.customers j - 1) j at pos
      rw [Pi.replace_same] at pos
      change 0 < Pi.replace r.tables j (r.tables j - 1) j
      rw [Pi.replace_same]
      by_cases oneTable : r.tables j = 1
      · have := closesCleanly oneTable; omega
      · omega
    · change 0 < Pi.replace r.customers k (r.customers k - 1) j at pos
      rw [Pi.replace_other _ _ h] at pos
      change 0 < Pi.replace r.tables k (r.tables k - 1) j
      rw [Pi.replace_other _ _ h]
      exact valid.2 j pos

/-- Exact state round-trip: `removeStay (addStay r k) k = r`. -/
@[trust_claim] theorem removeStay_addStay (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    (r.addStay k).removeStay k = r := by
  cases r with
  | mk customers tables =>
      simp only [addStay, removeStay]
      congr 1
      funext j
      by_cases h : j = k
      · subst h
        rw [Pi.replace_same, Pi.replace_same, Nat.add_sub_cancel]
      · rw [Pi.replace_other _ _ h, Pi.replace_other _ _ h]

/-- Exact state round-trip: `removeClose (addNew r k) k = r`. -/
@[trust_claim] theorem removeClose_addNew (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    (r.addNew k).removeClose k = r := by
  cases r with
  | mk customers tables =>
      simp only [addNew, removeClose]
      congr 1
      · funext j
        by_cases h : j = k
        · subst h; rw [Pi.replace_same, Pi.replace_same, Nat.add_sub_cancel]
        · rw [Pi.replace_other _ _ h, Pi.replace_other _ _ h]
      · funext j
        by_cases h : j = k
        · subst h; rw [Pi.replace_same, Pi.replace_same, Nat.add_sub_cancel]
        · rw [Pi.replace_other _ _ h, Pi.replace_other _ _ h]

/-- Exact state round-trip in the reverse order: `addStay (removeStay r k) k = r` when `c_k > 0`. -/
@[trust_claim] theorem addStay_removeStay (r : Restaurant dimension) {k : Fin (dimension + 1)}
    (pos : 0 < r.customers k) : (r.removeStay k).addStay k = r := by
  cases r with
  | mk customers tables =>
      dsimp only at pos
      simp only [addStay, removeStay]
      congr 1
      funext j
      by_cases h : j = k
      · subst h
        rw [Pi.replace_same, Pi.replace_same]
        omega
      · rw [Pi.replace_other _ _ h, Pi.replace_other _ _ h]

/-- Exact state round-trip in the reverse order: `addNew (removeClose r k) k = r`
when `c_k > 0` and `m_k > 0`. -/
@[trust_claim] theorem addNew_removeClose (r : Restaurant dimension) {k : Fin (dimension + 1)}
    (posC : 0 < r.customers k) (posM : 0 < r.tables k) : (r.removeClose k).addNew k = r := by
  cases r with
  | mk customers tables =>
      dsimp only at posC posM
      simp only [addNew, removeClose]
      congr 1
      · funext j
        by_cases h : j = k
        · subst h; rw [Pi.replace_same, Pi.replace_same]; omega
        · rw [Pi.replace_other _ _ h, Pi.replace_other _ _ h]
      · funext j
        by_cases h : j = k
        · subst h; rw [Pi.replace_same, Pi.replace_same]; omega
        · rw [Pi.replace_other _ _ h, Pi.replace_other _ _ h]

end Restaurant

/-! ### Exact Pitman-Yor Restaurant Predictive Law -/

noncomputable section Predictive

variable {dimension : Nat}

/-- Stay mass `(c_k - d · m_k) / (C + θ)` for dish `k` in restaurant `r` (zero
when the restaurant is empty). -/
@[expose] def stayWeight (θ d : Carrier) (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    Carrier :=
  if r.totalCustomersNat = 0 then 0
  else ((r.customers k : Carrier) - d * (r.tables k : Carrier)) / (r.totalCustomers + θ)

/-- Backoff / rise mass `(θ + d · M) / (C + θ)` for restaurant `r` (one when
the restaurant is empty). -/
@[expose] def riseWeight (θ d : Carrier) (r : Restaurant dimension) : Carrier :=
  if r.totalCustomersNat = 0 then 1
  else (θ + d * r.totalTables) / (r.totalCustomers + θ)

/-- Exact discounted Pitman-Yor restaurant predictive probability:
`((c_k - d · m_k) + (θ + d · M) · P_parent(k)) / (C + θ)` for nonempty `r`,
and `P_parent(k)` for an empty restaurant. -/
@[expose] def restaurantPredictive (θ d : Carrier) (r : Restaurant dimension)
    (parentDist : Fin (dimension + 1) → Carrier) (k : Fin (dimension + 1)) : Carrier :=
  stayWeight θ d r k + riseWeight θ d r * parentDist k

theorem denominator_pos_of_pos {θ d : Carrier} (regime : InfinitePY θ d)
    {r : Restaurant dimension} (pos : 0 < r.totalCustomersNat) :
    (0 : Carrier) < r.totalCustomers + θ := by
  have cGe1 : (1 : Carrier) ≤ r.totalCustomers := natCast_le pos
  obtain ⟨_, dLt1, negDLtθ⟩ := regime
  grind

theorem creation_pos_of_pos {θ d : Carrier} (regime : InfinitePY θ d)
    {r : Restaurant dimension} (valid : r.Valid) (pos : 0 < r.totalCustomersNat) :
    (0 : Carrier) < θ + d * r.totalTables := by
  have mPos : 0 < r.totalTablesNat := valid.totalTables_pos_of_totalCustomers_pos pos
  have mGe1 : (1 : Carrier) ≤ r.totalTables := natCast_le mPos
  obtain ⟨dNonneg, _, negDLtθ⟩ := regime
  have prod := prod_nonneg dNonneg (show (0 : Carrier) ≤ r.totalTables - 1 by grind)
  grind

theorem stayNumerator_nonneg {d : Carrier} (dLt1 : d < 1) {r : Restaurant dimension}
    (valid : r.Valid) (k : Fin (dimension + 1)) :
    (0 : Carrier) ≤ (r.customers k : Carrier) - d * (r.tables k : Carrier) := by
  have mLeC : (r.tables k : Carrier) ≤ (r.customers k : Carrier) := natCast_le (valid.1 k)
  have mNonneg : (0 : Carrier) ≤ (r.tables k : Carrier) := natCast_nonneg (r.tables k)
  have prod := prod_nonneg (show (0 : Carrier) ≤ 1 - d by grind) mNonneg
  grind

/-- Every stay weight is nonnegative in the infinite-block Pitman-Yor regime. -/
@[trust_claim] theorem stayWeight_nonneg {θ d : Carrier} (regime : InfinitePY θ d)
    {r : Restaurant dimension} (valid : r.Valid) (k : Fin (dimension + 1)) :
    (0 : Carrier) ≤ stayWeight θ d r k := by
  unfold stayWeight
  split
  · exact le_refl 0
  · rename_i neZero
    have pos : 0 < r.totalCustomersNat := Nat.pos_of_ne_zero neZero
    exact div_nonneg' (stayNumerator_nonneg regime.2.1 valid k)
      (denominator_pos_of_pos regime pos).1

/-- Every rise weight is strictly positive in the infinite-block Pitman-Yor regime. -/
@[trust_claim] theorem riseWeight_pos {θ d : Carrier} (regime : InfinitePY θ d)
    {r : Restaurant dimension} (valid : r.Valid) :
    (0 : Carrier) < riseWeight θ d r := by
  unfold riseWeight
  split
  · grind
  · rename_i neZero
    have pos : 0 < r.totalCustomersNat := Nat.pos_of_ne_zero neZero
    have numPos := creation_pos_of_pos regime valid pos
    have denPos := denominator_pos_of_pos regime pos
    rw [← Probability.Real.Grind.zero_eq] at numPos denPos ⊢
    exact div_positive numPos denPos

theorem riseWeight_nonneg {θ d : Carrier} (regime : InfinitePY θ d)
    {r : Restaurant dimension} (valid : r.Valid) :
    (0 : Carrier) ≤ riseWeight θ d r :=
  (riseWeight_pos regime valid).1

/-- The sum of all stay weights plus the rise weight equals `1`. -/
@[trust_claim] theorem sum_stayWeight_add_riseWeight {θ d : Carrier} (regime : InfinitePY θ d)
    (r : Restaurant dimension) :
    additiveLaws.finSum (dimension + 1) (stayWeight θ d r) + riseWeight θ d r = 1 := by
  by_cases empty : r.totalCustomersNat = 0
  · have allZero : ∀ k, stayWeight θ d r k = 0 := fun k => by
      simp [stayWeight, empty]
    rw [finSum_congr allZero, show additiveLaws.finSum (dimension + 1) (fun _ => (0 : Carrier)) = 0 by
      have h := finSum_natCast (dimension + 1) (fun _ => 0)
      rw [finSumNat_zero] at h
      exact h]
    simp [riseWeight, empty]
    grind
  · have pos : 0 < r.totalCustomersNat := Nat.pos_of_ne_zero empty
    have denPos := denominator_pos_of_pos regime pos
    have denNe : r.totalCustomers + θ ≠ 0 := by grind
    have expand : ∀ k, stayWeight θ d r k =
        ((r.customers k : Carrier) - d * (r.tables k : Carrier)) / (r.totalCustomers + θ) := fun k => by
      simp [stayWeight, empty]
    rw [finSum_congr expand, finSum_div_right, finSum_sub_distrib, finSum_natCast,
      finSum_mul_left, finSum_natCast]
    change (r.totalCustomers - d * r.totalTables) / (r.totalCustomers + θ) +
      (if r.totalCustomersNat = 0 then 1 else (θ + d * r.totalTables) / (r.totalCustomers + θ)) = 1
    rw [ite_eq_right empty]
    grind

/-- The rise weight never exceeds `1`. -/
@[trust_claim] theorem riseWeight_le_one {θ d : Carrier} (regime : InfinitePY θ d)
    {r : Restaurant dimension} (valid : r.Valid) :
    riseWeight θ d r ≤ 1 := by
  have hSum := sum_stayWeight_add_riseWeight regime r
  have staySumNonneg : (0 : Carrier) ≤ additiveLaws.finSum (dimension + 1) (stayWeight θ d r) := by
    have h := finSum_nonnegative (dimension + 1) (stayWeight θ d r) fun k => by
      have hk := stayWeight_nonneg regime valid k
      rwa [← Probability.Real.Grind.zero_eq] at hk
    rwa [Probability.Real.Grind.zero_eq] at h
  grind

/-- Closed-form fraction identity on any nonempty restaurant:
`P(k) = ((c_k - d · m_k) + (θ + d · M) · P_parent(k)) / (C + θ)`. -/
@[trust_claim] theorem restaurantPredictive_eq_fraction (θ d : Carrier)
    {r : Restaurant dimension} (nonempty : 0 < r.totalCustomersNat)
    (parentDist : Fin (dimension + 1) → Carrier) (k : Fin (dimension + 1)) :
    restaurantPredictive θ d r parentDist k =
      (((r.customers k : Carrier) - d * (r.tables k : Carrier)) +
        (θ + d * r.totalTables) * parentDist k) / (r.totalCustomers + θ) := by
  have neZero : r.totalCustomersNat ≠ 0 := Nat.ne_of_gt nonempty
  unfold restaurantPredictive stayWeight riseWeight
  rw [ite_eq_right neZero, ite_eq_right neZero]
  grind

/-- An empty (unmaterialized) restaurant backs off with zero change to its parent. -/
@[trust_claim] theorem restaurantPredictive_empty (θ d : Carrier)
    (parentDist : Fin (dimension + 1) → Carrier) (k : Fin (dimension + 1)) :
    restaurantPredictive θ d .empty parentDist k = parentDist k := by
  unfold restaurantPredictive stayWeight riseWeight
  rw [Restaurant.empty_totalCustomersNat, ite_eq_left rfl, ite_eq_left rfl]
  grind

/-- Non-negativity of the discounted Pitman-Yor restaurant predictive. -/
@[trust_claim] theorem restaurantPredictive_nonneg {θ d : Carrier} (regime : InfinitePY θ d)
    {r : Restaurant dimension} (valid : r.Valid)
    {parentDist : Fin (dimension + 1) → Carrier} (parentNonneg : ∀ k, (0 : Carrier) ≤ parentDist k)
    (k : Fin (dimension + 1)) :
    (0 : Carrier) ≤ restaurantPredictive θ d r parentDist k := by
  have h1 := stayWeight_nonneg regime valid k
  have h2 := prod_nonneg (riseWeight_nonneg regime valid) (parentNonneg k)
  unfold restaurantPredictive
  grind

/-- Exact normalization of the discounted Pitman-Yor restaurant predictive:
`∑_k P(k) = 1` whenever `∑_k P_parent(k) = 1`. -/
@[trust_claim] theorem restaurantPredictive_sum_one {θ d : Carrier} (regime : InfinitePY θ d)
    (r : Restaurant dimension) {parentDist : Fin (dimension + 1) → Carrier}
    (parentSum : additiveLaws.finSum (dimension + 1) parentDist = 1) :
    additiveLaws.finSum (dimension + 1) (restaurantPredictive θ d r parentDist) = 1 := by
  unfold restaurantPredictive
  rw [finSum_add_grind, finSum_mul_left, parentSum]
  have h := sum_stayWeight_add_riseWeight regime r
  grind

/-- Exact specialization to interpolated Kneser-Ney when `m_k = 1_{c_k > 0}`:
each seen dish has stay weight `(c_k - d) / (C + θ)`, each unseen dish has stay
weight `0`, and backoff weight is `(θ + d · M_distinct) / (C + θ)`. -/
@[trust_claim] theorem kneserNey_predictive_eq (θ d : Carrier) {r : Restaurant dimension}
    (kn : r.IsKneserNey) (nonempty : 0 < r.totalCustomersNat)
    (parentDist : Fin (dimension + 1) → Carrier) (k : Fin (dimension + 1)) :
    restaurantPredictive θ d r parentDist k =
      ((if 0 < r.customers k then (r.customers k : Carrier) - d else 0) +
        (θ + d * r.totalTables) * parentDist k) / (r.totalCustomers + θ) := by
  rw [restaurantPredictive_eq_fraction θ d nonempty parentDist k, kn k]
  by_cases pos : 0 < r.customers k
  · rw [ite_eq_left pos, ite_eq_left pos]
    grind
  · have zero : r.customers k = 0 := Nat.eq_zero_of_not_pos pos
    rw [ite_eq_right pos, ite_eq_right pos, zero]
    grind

/-- Exact specialization to Dirichlet (`d = 0`, `θ > 0`): recovers
`(c_k + θ · P_parent(k)) / (C + θ)` even when `C = 0`. -/
@[trust_claim] theorem dirichlet_predictive_eq {θ : Carrier} (θPos : (0 : Carrier) < θ)
    (r : Restaurant dimension) (parentDist : Fin (dimension + 1) → Carrier)
    (k : Fin (dimension + 1)) :
    restaurantPredictive θ 0 r parentDist k =
      ((r.customers k : Carrier) + θ * parentDist k) / (r.totalCustomers + θ) := by
  by_cases empty : r.totalCustomersNat = 0
  · have custZero : r.customers k = 0 :=
      Nat.eq_zero_of_le_zero (empty ▸ finSumNat_le_elem r.customers k)
    have θNe : θ ≠ 0 := by grind
    unfold restaurantPredictive stayWeight riseWeight Restaurant.totalCustomers
    rw [ite_eq_left empty, ite_eq_left empty, empty, custZero]
    grind
  · rw [restaurantPredictive_eq_fraction θ 0 (Nat.pos_of_ne_zero empty) parentDist k]
    grind

end Predictive

/-! ### Exact Bridge to Pitman-Yor Seatings, EPPF, and `Marked.markedStep_mass` -/

section SeatingBridge

variable {dimension : Nat}

private theorem finSumNat_filter_length {α : Type} (f : α → Fin (dimension + 1)) (xs : List α) :
    finSumNat (dimension + 1) (fun k => (xs.filter (fun x => decide (f x = k))).length) =
      xs.length := by
  induction xs with
  | nil => exact finSumNat_zero (dimension + 1)
  | cons x rest ih =>
      have step : (fun k : Fin (dimension + 1) =>
          ((x :: rest).filter (fun y => decide (f y = k))).length) =
          Pi.replace (fun k => (rest.filter (fun y => decide (f y = k))).length) (f x)
            ((rest.filter (fun y => decide (f y = f x))).length + 1) := by
        funext k
        by_cases h : k = f x
        · subst h
          rw [Pi.replace_same, List.filter_cons]
          simp [Nat.add_comm]
        · rw [Pi.replace_other _ _ h, List.filter_cons]
          have ne : ¬ (f x = k) := fun eq => h eq.symm
          simp [ne]
      rw [step, finSumNat_replace_add, ih, List.length_cons]

/-- Aggregate a Pitman-Yor table seating `z` with table-to-dish map `dish` into
a `(c_k, m_k)` restaurant count store. -/
@[expose] def Restaurant.ofSeating (z : List Nat) (dish : Nat → Fin (dimension + 1)) :
    Restaurant dimension where
  customers k := (z.filter (fun t => decide (dish t = k))).length
  tables k := ((List.range (PitmanYor.tables z)).filter (fun t => decide (dish t = k))).length

theorem ofSeating_totalCustomersNat (z : List Nat) (dish : Nat → Fin (dimension + 1)) :
    (Restaurant.ofSeating z dish).totalCustomersNat = z.length :=
  finSumNat_filter_length dish z

theorem ofSeating_totalTablesNat (z : List Nat) (dish : Nat → Fin (dimension + 1)) :
    (Restaurant.ofSeating z dish).totalTablesNat = PitmanYor.tables z := by
  unfold Restaurant.totalTablesNat Restaurant.ofSeating
  simpa [List.length_range] using finSumNat_filter_length dish (List.range (PitmanYor.tables z))

private theorem foldr_count_nil : ∀ l : List Nat,
    l.foldr (fun t acc => ([] : List Nat).count t + acc) 0 = 0
  | [] => rfl
  | _ :: rest => by
      rw [List.foldr_cons, List.count_nil, Nat.zero_add]
      exact foldr_count_nil rest

private theorem foldr_count_cons_absent (a : Nat) (rest : List Nat) :
    ∀ l : List Nat, a ∉ l →
      l.foldr (fun t acc => (a :: rest).count t + acc) 0 =
        l.foldr (fun t acc => rest.count t + acc) 0
  | [], _ => rfl
  | b :: l', absent => by
      have ab : a ≠ b := fun eq => absent (eq ▸ List.mem_cons_self ..)
      have absent' : a ∉ l' := fun m => absent (List.mem_cons_of_mem b m)
      rw [List.foldr_cons, List.foldr_cons, List.count_cons,
        show (a == b) = false by simp [ab], ite_eq_right Bool.false_ne_true, Nat.add_zero,
        foldr_count_cons_absent a rest l' absent']

private theorem foldr_count_cons_mem (a : Nat) (rest : List Nat) :
    ∀ l : List Nat, l.Nodup → a ∈ l →
      l.foldr (fun t acc => (a :: rest).count t + acc) 0 =
        l.foldr (fun t acc => rest.count t + acc) 0 + 1
  | [], _, mem => by cases mem
  | b :: l', nd, mem => by
      obtain ⟨notMem, nd'⟩ := List.nodup_cons.mp nd
      rw [List.foldr_cons, List.foldr_cons, List.count_cons]
      by_cases hb : b = a
      · subst hb
        rw [beq_self_eq_true, ite_eq_left rfl, foldr_count_cons_absent b rest l' notMem]
        omega
      · have ab : (a == b) = false := by simp [Ne.symm hb]
        have mem' : a ∈ l' := (List.mem_cons.mp mem).resolve_left (Ne.symm hb)
        rw [ab, ite_eq_right Bool.false_ne_true, Nat.add_zero,
          foldr_count_cons_mem a rest l' nd' mem']
        omega

private theorem sum_count_filtered (z : List Nat) (dish : Nat → Fin (dimension + 1))
    (k : Fin (dimension + 1)) :
    ∀ ts : List Nat, ts.Nodup → (∀ t ∈ z, dish t = k → t ∈ ts) →
      (ts.filter (fun t => decide (dish t = k))).foldr (fun t acc => z.count t + acc) 0 =
        (z.filter (fun t => decide (dish t = k))).length := by
  intro ts nodup cover
  induction z with
  | nil => exact foldr_count_nil _
  | cons a rest ih =>
      have restCover : ∀ t ∈ rest, dish t = k → t ∈ ts :=
        fun t mem eq => cover t (List.mem_cons_of_mem a mem) eq
      have ihEq := ih restCover
      rw [List.filter_cons]
      by_cases hda : dish a = k
      · rw [show decide (dish a = k) = true from decide_eq_true hda,
          ite_eq_left rfl, List.length_cons]
        have aIn : a ∈ ts.filter (fun t => decide (dish t = k)) :=
          List.mem_filter.mpr ⟨cover a (List.mem_cons_self ..) hda, decide_eq_true hda⟩
        have nodupF : (ts.filter (fun t => decide (dish t = k))).Nodup :=
          nodup.sublist (List.filter_sublist)
        rw [foldr_count_cons_mem a rest _ nodupF aIn, ihEq]
      · rw [show decide (dish a = k) = false from decide_eq_false hda,
          ite_eq_right Bool.false_ne_true]
        have aNotIn : a ∉ ts.filter (fun t => decide (dish t = k)) := fun mem =>
          hda (of_decide_eq_true (List.mem_filter.mp mem).2)
        rw [foldr_count_cons_absent a rest _ aNotIn, ihEq]

/-- Every valid Pitman-Yor table seating induces a valid `(c, m)` restaurant store. -/
@[trust_claim] theorem ofSeating_valid {z : List Nat} (valid : PitmanYor.Valid z)
    (dish : Nat → Fin (dimension + 1)) : (Restaurant.ofSeating z dish).Valid := by
  refine ⟨fun k => ?_, fun k pos => ?_⟩
  · unfold Restaurant.ofSeating
    dsimp only
    have hSum := sum_count_filtered z dish k (List.range (PitmanYor.tables z)) List.nodup_range
      (fun t mem _ => List.mem_range.mpr (valid.label_lt t mem))
    rw [← hSum]
    have eachPos : ∀ t ∈ (List.range (PitmanYor.tables z)).filter (fun t => decide (dish t = k)),
        1 ≤ z.count t := fun t mem =>
      valid.count_pos t (List.mem_range.mp (List.mem_filter.mp mem).1)
    generalize (List.range (PitmanYor.tables z)).filter (fun t => decide (dish t = k)) = l at eachPos ⊢
    induction l with
    | nil => exact Nat.le_refl 0
    | cons t rest ih =>
        simp only [List.length_cons, List.foldr_cons]
        have h1 := eachPos t (List.mem_cons_self ..)
        have h2 := ih fun s m => eachPos s (List.mem_cons_of_mem t m)
        omega
  · obtain ⟨t, mem⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨tInZ, eqK⟩ := List.mem_filter.mp mem
    have tInRange : t ∈ (List.range (PitmanYor.tables z)).filter (fun s => decide (dish s = k)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (valid.label_lt t tInZ), eqK⟩
    exact List.length_pos_of_mem tInRange

noncomputable section SeatingSums

/-- Sum of `seatFactor θ d z t` across all open tables `t < tables z` serving dish `k`. -/
@[expose] def seatingDishStaySum (θ d : Carrier) (z : List Nat)
    (dish : Nat → Fin (dimension + 1)) (k : Fin (dimension + 1)) : Carrier :=
  ((List.range (PitmanYor.tables z)).filter (fun t => decide (dish t = k))).foldr
    (fun t acc => seatFactor θ d z t + acc) 0

private theorem foldr_add_sub_const (θ d : Carrier) (z : List Nat) :
    ∀ l : List Nat, (∀ t ∈ l, t < PitmanYor.tables z) → z ≠ [] →
      l.foldr (fun t acc => seatFactor θ d z t + acc) 0 =
        ((l.foldr (fun t acc => z.count t + acc) 0 : Nat) - (l.length : Carrier) * d) /
          (θ + (z.length : Carrier)) := by
  intro l
  induction l with
  | nil =>
      intro _ _
      simp only [List.foldr_nil, List.length_nil]
      grind
  | cons t rest ih =>
      intro below nonempty
      simp only [List.foldr_cons, List.length_cons]
      rw [ih (fun s m => below s (List.mem_cons_of_mem t m)) nonempty]
      unfold seatFactor
      rw [ite_eq_right nonempty, ite_eq_left (below t (List.mem_cons_self ..))]
      rw [show (((z.count t + rest.foldr (fun s acc => z.count s + acc) 0 : Nat) : Carrier)) =
          (z.count t : Carrier) + ((rest.foldr (fun s acc => z.count s + acc) 0 : Nat) : Carrier) by
        show selection.ofRat _ = Dedekind.add (selection.ofRat _) (selection.ofRat _)
        rw [Rat.natCast_add, Dedekind.ofRat_add]]
      rw [show ((rest.length + 1 : Nat) : Carrier) = (rest.length : Carrier) + 1 by
        show selection.ofRat _ = Dedekind.add (selection.ofRat _) (selection.ofRat (1 : Rat))
        rw [Rat.natCast_add, Rat.natCast_ofNat, Dedekind.ofRat_add]]
      grind

/-- Exact aggregation theorem: summing the Pitman-Yor table `seatFactor` over
all open tables serving dish `k`, plus the new-table factor weighted by
`parentDist k`, equals `restaurantPredictive` on `Restaurant.ofSeating z dish`. -/
@[trust_claim] theorem seating_aggregate_predictive (θ d : Carrier) {z : List Nat}
    (valid : PitmanYor.Valid z) (dish : Nat → Fin (dimension + 1))
    (parentDist : Fin (dimension + 1) → Carrier) (k : Fin (dimension + 1)) :
    seatingDishStaySum θ d z dish k + seatFactor θ d z (PitmanYor.tables z) * parentDist k =
      restaurantPredictive θ d (Restaurant.ofSeating z dish) parentDist k := by
  by_cases empty : z = []
  · subst empty
    have zeroT : PitmanYor.tables ([] : List Nat) = 0 := rfl
    have zeroC : (Restaurant.ofSeating [] dish).totalCustomersNat = 0 :=
      ofSeating_totalCustomersNat [] dish
    unfold seatingDishStaySum restaurantPredictive stayWeight riseWeight seatFactor
    rw [zeroT, zeroC, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    simp only [List.range_zero, List.filter_nil, List.foldr_nil]
  · have lenPos : 0 < (Restaurant.ofSeating z dish).totalCustomersNat := by
      rw [ofSeating_totalCustomersNat]
      exact List.length_pos_iff.mpr empty
    have neZero : (Restaurant.ofSeating z dish).totalCustomersNat ≠ 0 := Nat.ne_of_gt lenPos
    unfold seatingDishStaySum
    rw [foldr_add_sub_const θ d z _
      (fun t mem => List.mem_range.mp (List.mem_filter.mp mem).1) empty]
    rw [sum_count_filtered z dish k (List.range (PitmanYor.tables z)) List.nodup_range
      (fun t mem _ => List.mem_range.mpr (valid.label_lt t mem))]
    unfold seatFactor
    rw [ite_eq_right empty, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
    unfold restaurantPredictive stayWeight riseWeight Restaurant.totalCustomers Restaurant.totalTables
    rw [ite_eq_right neZero, ite_eq_right neZero, ofSeating_totalCustomersNat, ofSeating_totalTablesNat]
    change (((Restaurant.ofSeating z dish).customers k : Carrier) -
          ((Restaurant.ofSeating z dish).tables k : Carrier) * d) / (θ + (z.length : Carrier)) +
        (θ + (PitmanYor.tables z : Carrier) * d) / (θ + (z.length : Carrier)) * parentDist k =
      (((Restaurant.ofSeating z dish).customers k : Carrier) -
          d * ((Restaurant.ofSeating z dish).tables k : Carrier)) / ((z.length : Carrier) + θ) +
        (θ + d * (PitmanYor.tables z : Carrier)) / ((z.length : Carrier) + θ) * parentDist k
    grind

private theorem foldr_ennreal_ofReal {l : List Nat} {f : Nat → Carrier}
    (nonneg : ∀ t ∈ l, (0 : Carrier) ≤ f t) :
    l.foldr (fun t acc => ENNReal.add (ENNReal.ofReal (f t)) acc) ENNReal.zero =
      ENNReal.ofReal (l.foldr (fun t acc => f t + acc) 0) := by
  induction l with
  | nil =>
      show ENNReal.zero = ENNReal.ofReal (0 : Carrier)
      rw [← Probability.Real.Grind.zero_eq]
      exact ENNReal.ofReal_zero.symm
  | cons t rest ih =>
      simp only [List.foldr_cons]
      have headNonneg : (0 : Carrier) ≤ f t := nonneg t (List.mem_cons_self ..)
      have tailNonneg : (0 : Carrier) ≤ rest.foldr (fun s acc => f s + acc) 0 := by
        have h : ∀ xs : List Nat, (∀ s ∈ xs, (0 : Carrier) ≤ f s) →
            (0 : Carrier) ≤ xs.foldr (fun s acc => f s + acc) 0 := by
          intro xs
          induction xs with
          | nil => intro _; exact le_refl 0
          | cons a xs' ihx =>
              intro hn
              have h1 := hn a (List.mem_cons_self ..)
              have h2 := ihx fun s m => hn s (List.mem_cons_of_mem a m)
              show (0 : Carrier) ≤ f a + xs'.foldr (fun s acc => f s + acc) 0
              grind
        exact h rest fun s m => nonneg s (List.mem_cons_of_mem t m)
      rw [ih fun s m => nonneg s (List.mem_cons_of_mem t m)]
      have h1 : Dedekind.le Dedekind.zero (f t) := le_zero_to_dedekind headNonneg
      have h2 : Dedekind.le Dedekind.zero (rest.foldr (fun s acc => f s + acc) 0) :=
        le_zero_to_dedekind tailNonneg
      exact (ENNReal.ofReal_add h1 h2).symm

/-- Direct bridge to `CopyUrn.Marked.markedStep_mass`: summing the marked urn
transition probabilities over all open tables of dish `k`, plus the new-table
transition probability times `parentDist k`, yields the exact discounted
Pitman-Yor restaurant predictive at `θ = 1` and discount `δ ∈ [0, 1)`. -/
@[trust_claim] theorem markedStep_aggregate_predictive {δ : Carrier}
    (regime : 0 ≤ δ ∧ δ < 1) {z : List Nat} (valid : PitmanYor.Valid z)
    (dish : Nat → Fin (dimension + 1)) {parentDist : Fin (dimension + 1) → Carrier}
    (parentNonneg : ∀ k, (0 : Carrier) ≤ parentDist k) (k : Fin (dimension + 1)) :
    ENNReal.add
        (((List.range (PitmanYor.tables z)).filter (fun t => decide (dish t = k))).foldr
          (fun t acc =>
            ENNReal.add
              (lintegral (markedDraw δ z.length)
                (fun draw => ENNReal.ofReal (if markedStep z draw = t then 1 else 0)))
              acc)
          ENNReal.zero)
        (ENNReal.mul
          (lintegral (markedDraw δ z.length)
            (fun draw => ENNReal.ofReal (if markedStep z draw = PitmanYor.tables z then 1 else 0)))
          (ENNReal.ofReal (parentDist k))) =
      ENNReal.ofReal (restaurantPredictive 1 δ (Restaurant.ofSeating z dish) parentDist k) := by
  have infRegime : InfinitePY 1 δ := ⟨regime.1, regime.2, by grind⟩
  have params : AdmissiblePY 1 δ := Or.inl infRegime
  have reach : Reachable 1 δ z := reachable_of_infinite infRegime valid
  have replaceStep :
      ((List.range (PitmanYor.tables z)).filter (fun t => decide (dish t = k))).foldr
        (fun t acc =>
          ENNReal.add
            (lintegral (markedDraw δ z.length)
              (fun draw => ENNReal.ofReal (if markedStep z draw = t then 1 else 0)))
            acc)
        ENNReal.zero =
      ((List.range (PitmanYor.tables z)).filter (fun t => decide (dish t = k))).foldr
        (fun t acc => ENNReal.add (ENNReal.ofReal (seatFactor 1 δ z t)) acc)
        ENNReal.zero := by
    have congrFold : ∀ l : List Nat, (∀ t ∈ l, t ≤ PitmanYor.tables z) →
        l.foldr
          (fun t acc =>
            ENNReal.add
              (lintegral (markedDraw δ z.length)
                (fun draw => ENNReal.ofReal (if markedStep z draw = t then 1 else 0)))
              acc)
          ENNReal.zero =
        l.foldr (fun t acc => ENNReal.add (ENNReal.ofReal (seatFactor 1 δ z t)) acc)
          ENNReal.zero := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons t rest ih =>
          intro bound
          simp only [List.foldr_cons]
          rw [markedStep_mass regime valid (bound t (List.mem_cons_self ..)),
            ih fun s m => bound s (List.mem_cons_of_mem t m)]
    exact congrFold _ fun t mem => Nat.le_of_lt (List.mem_range.mp (List.mem_filter.mp mem).1)
  rw [replaceStep,
    foldr_ennreal_ofReal (fun t _ => reach.seatFactor_nonnegative params t),
    markedStep_mass regime valid (Nat.le_refl _)]
  have stayNonneg : (0 : Carrier) ≤ seatingDishStaySum 1 δ z dish k := by
    unfold seatingDishStaySum
    have h : ∀ l : List Nat, (0 : Carrier) ≤ l.foldr (fun t acc => seatFactor 1 δ z t + acc) 0 := by
      intro l
      induction l with
      | nil => exact le_refl 0
      | cons t rest ih =>
          have ht := reach.seatFactor_nonnegative params t
          show (0 : Carrier) ≤ seatFactor 1 δ z t + rest.foldr (fun s acc => seatFactor 1 δ z s + acc) 0
          grind
    exact h _
  have newNonneg : (0 : Carrier) ≤ seatFactor 1 δ z (PitmanYor.tables z) :=
    reach.seatFactor_nonnegative params (PitmanYor.tables z)
  have newProdNonneg : (0 : Carrier) ≤ seatFactor 1 δ z (PitmanYor.tables z) * parentDist k :=
    prod_nonneg newNonneg (parentNonneg k)
  have pNonneg := parentNonneg k
  have stayD : Dedekind.le Dedekind.zero (seatingDishStaySum 1 δ z dish k) := by
    rwa [← Probability.Real.Grind.zero_eq] at stayNonneg
  have newD : Dedekind.le Dedekind.zero (seatFactor 1 δ z (PitmanYor.tables z)) := by
    rwa [← Probability.Real.Grind.zero_eq] at newNonneg
  have pD : Dedekind.le Dedekind.zero (parentDist k) := by
    rwa [← Probability.Real.Grind.zero_eq] at pNonneg
  have prodD : Dedekind.le Dedekind.zero (Dedekind.mul (seatFactor 1 δ z (PitmanYor.tables z)) (parentDist k)) :=
    Dedekind.mul_nonnegative newD pD
  change ENNReal.add (ENNReal.ofReal (seatingDishStaySum 1 δ z dish k))
      (ENNReal.mul (ENNReal.ofReal (seatFactor 1 δ z (PitmanYor.tables z)))
        (ENNReal.ofReal (parentDist k))) = _
  rw [← ofReal_mul newD pD, ← ENNReal.ofReal_add stayD prodD]
  exact congrArg ENNReal.ofReal (seating_aggregate_predictive 1 δ valid dish parentDist k)

end SeatingSums

/-! ### Exact Customer Insertion & Deletion Weight Ratios (EPPF & Restaurant) -/

noncomputable section AddRemove

/-- Exact EPPF weight ratio when adding a customer to an existing table `t < tables z`. -/
@[trust_claim] theorem eppf_add_existing_ratio {θ d : Carrier} (params : AdmissiblePY θ d)
    {z : List Nat} (valid : PitmanYor.Valid z) (nonempty : z ≠ []) {t : Nat}
    (existing : t < PitmanYor.tables z) :
    eppf θ d (z ++ [t]) =
      eppf θ d z * (((z.count t : Carrier) - d) / (θ + (z.length : Carrier))) := by
  rw [eppf_snoc params valid t (Nat.le_of_lt existing)]
  unfold seatFactor
  rw [ite_eq_right nonempty, ite_eq_left existing]

/-- Exact EPPF weight ratio when adding a customer to a new table `tables z`. -/
@[trust_claim] theorem eppf_add_new_ratio {θ d : Carrier} (params : AdmissiblePY θ d)
    {z : List Nat} (valid : PitmanYor.Valid z) (nonempty : z ≠ []) :
    eppf θ d (z ++ [PitmanYor.tables z]) =
      eppf θ d z * ((θ + (PitmanYor.tables z : Carrier) * d) / (θ + (z.length : Carrier))) := by
  rw [eppf_snoc params valid (PitmanYor.tables z) (Nat.le_refl _)]
  unfold seatFactor
  rw [ite_eq_right nonempty, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]

/-- Exact EPPF factorization for deleting any customer at index `i` of a valid
seating `z` of length `n + 1`: `eppf(z) = eppf(deleteCanon i z) * seatFactor(deleteCanon i z, slot i z)`. -/
@[trust_claim] theorem eppf_remove_ratio {θ d : Carrier} (params : AdmissiblePY θ d)
    {n : Nat} (i : Fin (n + 1)) {z : List Nat} (length : z.length = n + 1) :
    eppf θ d z =
      eppf θ d (deleteCanon i z) * seatFactor θ d (deleteCanon i z) (slot i z) := by
  have perm := (lastShuffle i.val).forward_perm z
  have moved := canon_moveLast i length
  have validMoved : PitmanYor.Valid (deleteCanon i z ++ [slot i z]) := by
    rw [← moved]
    exact (canon_valid _).1
  obtain ⟨validDel, boundSlot⟩ := valid_snoc_iff.mp validMoved
  calc
    eppf θ d z = eppf θ d ((lastShuffle i.val).forward z) := (eppf_permute θ d perm).symm
    _ = eppf θ d (canon ((lastShuffle i.val).forward z)) := (eppf_canon θ d _).symm
    _ = eppf θ d (deleteCanon i z ++ [slot i z]) := congrArg (eppf θ d) moved
    _ = eppf θ d (deleteCanon i z) * seatFactor θ d (deleteCanon i z) (slot i z) :=
      eppf_snoc params validDel (slot i z) boundSlot

/-- Exact EPPF add-then-remove round-trip: inserting customer `i` at slot `a`
into a valid seating `w` and then deleting at `i` recovers `w` and `a`, and the
forward insertion ratio equals the reverse deletion ratio identically. -/
@[trust_claim] theorem eppf_add_remove_roundtrip {θ d : Carrier} (params : AdmissiblePY θ d)
    {n : Nat} (i : Fin (n + 1)) {w : List Nat} (valid : PitmanYor.Valid w)
    (length : w.length = n) {a : Nat} (bound : a ≤ PitmanYor.tables w) :
    let inserted := insertCanon i.val w a
    deleteCanon i inserted = w ∧
      slot i inserted = a ∧
      eppf θ d inserted = eppf θ d w * seatFactor θ d w a := by
  intro inserted
  have sv := siteView_insert i valid length bound
  have hDel : deleteCanon i inserted = w := congrArg Prod.fst sv
  have hSlot : slot i inserted = a := congrArg Prod.snd sv
  have hRatio := eppf_remove_ratio params i (insertCanon_length i.val length a)
  rw [hDel, hSlot] at hRatio
  exact ⟨hDel, hSlot, hRatio⟩

/-- Inverse weight ratio for removing a customer from an existing multi-customer
table of dish `k` in a `(c, m)` restaurant store. -/
@[expose] def removeStayWeight (θ d : Carrier) (r : Restaurant dimension)
    (k : Fin (dimension + 1)) : Carrier :=
  stayWeight θ d (r.removeStay k) k

/-- Inverse weight ratio for removing the sole customer of a closing table of
dish `k` in a `(c, m)` restaurant store. -/
@[expose] def removeCloseWeight (θ d : Carrier) (r : Restaurant dimension)
    (k : Fin (dimension + 1)) : Carrier :=
  riseWeight θ d (r.removeClose k)

/-- Exact `(c, m)` stay add/remove weight round-trip: removing a customer just
added via `addStay` produces the exact same weight factor as the insertion. -/
@[trust_claim] theorem addStay_removeStay_weight_eq (θ d : Carrier)
    (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    removeStayWeight θ d (r.addStay k) k = stayWeight θ d r k := by
  unfold removeStayWeight
  rw [r.removeStay_addStay k]

/-- Exact `(c, m)` new-table add/remove weight round-trip: closing the table
just opened via `addNew` produces the exact same weight factor as opening it. -/
@[trust_claim] theorem addNew_removeClose_weight_eq (θ d : Carrier)
    (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    removeCloseWeight θ d (r.addNew k) k = riseWeight θ d r := by
  unfold removeCloseWeight
  rw [r.removeClose_addNew k]

/-- Converse stay remove/add weight round-trip for retraction moves. -/
@[trust_claim] theorem removeStay_addStay_weight_eq (θ d : Carrier)
    (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    stayWeight θ d (r.removeStay k) k = removeStayWeight θ d r k :=
  rfl

/-- Converse closing-table remove/add weight round-trip for retraction moves. -/
@[trust_claim] theorem removeClose_addNew_weight_eq (θ d : Carrier)
    (r : Restaurant dimension) (k : Fin (dimension + 1)) :
    riseWeight θ d (r.removeClose k) = removeCloseWeight θ d r k :=
  rfl

/-- Explicit closed-form removal ratio for a non-singleton stay removal when `C ≥ 2`. -/
@[trust_claim] theorem removeStayWeight_eq_fraction (θ d : Carrier)
    {r : Restaurant dimension} {k : Fin (dimension + 1)}
    (hasTwo : 1 < r.totalCustomersNat) (posK : 0 < r.customers k) :
    removeStayWeight θ d r k =
      (((r.customers k - 1 : Nat) : Carrier) - d * (r.tables k : Carrier)) /
        (((r.totalCustomersNat - 1 : Nat) : Carrier) + θ) := by
  have subEq := r.removeStay_totalCustomersNat k posK
  have remPos : (r.removeStay k).totalCustomersNat ≠ 0 := by omega
  have remEq : (r.removeStay k).totalCustomersNat = r.totalCustomersNat - 1 := by omega
  unfold removeStayWeight stayWeight Restaurant.totalCustomers
  rw [ite_eq_right remPos, remEq]
  simp only [Restaurant.removeStay, Pi.replace_same]

/-- Explicit closed-form removal ratio for closing a singleton table when `C ≥ 2`. -/
@[trust_claim] theorem removeCloseWeight_eq_fraction (θ d : Carrier)
    {r : Restaurant dimension} {k : Fin (dimension + 1)}
    (hasTwo : 1 < r.totalCustomersNat) (posC : 0 < r.customers k) (posM : 0 < r.tables k) :
    removeCloseWeight θ d r k =
      (θ + d * ((r.totalTablesNat - 1 : Nat) : Carrier)) /
        (((r.totalCustomersNat - 1 : Nat) : Carrier) + θ) := by
  have subC := r.removeClose_totalCustomersNat k posC
  have subM := r.removeClose_totalTablesNat k posM
  have remPos : (r.removeClose k).totalCustomersNat ≠ 0 := by omega
  have remCEq : (r.removeClose k).totalCustomersNat = r.totalCustomersNat - 1 := by omega
  have remMEq : (r.removeClose k).totalTablesNat = r.totalTablesNat - 1 := by omega
  unfold removeCloseWeight riseWeight Restaurant.totalCustomers Restaurant.totalTables
  rw [ite_eq_right remPos, remCEq, remMEq]

end AddRemove

end SeatingBridge

/-! ### Hierarchical Backoff Pitman-Yor Franchise -/

universe v x

/-- A hierarchy of backed-off Pitman-Yor restaurants indexed by `κ`, ordered by a
well-order `order` on ranks `rank : κ → ι`. -/
structure Hierarchy (κ : Type v) (ι : Type x) (dimension : Nat) where
  /-- Well-order certifying acyclic parent chains. -/
  order : WellOrder ι
  /-- Rank of each context key. -/
  rank : κ → ι
  /-- Backoff parent of each context key, or `none` at a root context. -/
  parent : κ → Option κ
  /-- Every parent strictly lowers rank. -/
  lowers : ∀ key above, parent key = some above → order.lt (rank above) (rank key)
  /-- Per-key Pitman-Yor strength `θ_u`. -/
  strength : κ → Carrier
  /-- Per-key Pitman-Yor discount `d_u`. -/
  discount : κ → Carrier
  /-- Every key lies in the infinite-block Pitman-Yor regime `0 ≤ d_u < 1`, `θ_u > -d_u`. -/
  admissible : ∀ key, InfinitePY (strength key) (discount key)
  /-- Base distribution at root contexts (`P_0`). -/
  root : Fin (dimension + 1) → Carrier
  /-- Base distribution entries are nonnegative. -/
  rootNonneg : ∀ k, (0 : Carrier) ≤ root k
  /-- Base distribution sums to `1`. -/
  rootSum : additiveLaws.finSum (dimension + 1) root = 1

noncomputable section Hierarchical

variable {κ : Type v} {ι : Type x} {dimension : Nat}

/-- Well-founded recursion worker for `hierarchicalPredictive`. -/
@[expose] def hierarchicalPredictiveAux (H : Hierarchy κ ι dimension)
    (store : κ → Restaurant dimension) (k : Fin (dimension + 1)) :
    (bound : ι) → (key : κ) → H.rank key = bound → Carrier :=
  H.order.wf.fix fun _bound rec key ranked =>
    let parentPred : Carrier :=
      match found : H.parent key with
      | none => H.root k
      | some above => rec (H.rank above) (ranked ▸ H.lowers key above found) above rfl
    stayWeight (H.strength key) (H.discount key) (store key) k +
      riseWeight (H.strength key) (H.discount key) (store key) * parentPred

/-- Exact recursive predictive probability of dish `k` at context `key` in a
backed-off Pitman-Yor / HPYP / Kneser-Ney hierarchy. -/
@[expose] def hierarchicalPredictive (H : Hierarchy κ ι dimension)
    (store : κ → Restaurant dimension) (key : κ) (k : Fin (dimension + 1)) : Carrier :=
  hierarchicalPredictiveAux H store k (H.rank key) key rfl

/-- One-step backoff recursion for `hierarchicalPredictive`:
`P(u, k) = stay_u(k) + rise_u · P_parent(u, k)`. -/
@[trust_claim] theorem hierarchicalPredictive_step (H : Hierarchy κ ι dimension)
    (store : κ → Restaurant dimension) (key : κ) (k : Fin (dimension + 1)) :
    hierarchicalPredictive H store key k =
      restaurantPredictive (H.strength key) (H.discount key) (store key)
        (fun j => match H.parent key with
          | none => H.root j
          | some above => hierarchicalPredictive H store above j) k := by
  unfold hierarchicalPredictive hierarchicalPredictiveAux restaurantPredictive
  rw [WellFounded.fix_eq]
  split
  · next found => simp only [found]
  · next above found => simp only [found]

/-- Non-negativity of the hierarchical predictive at every context key and dish. -/
@[trust_claim] theorem hierarchicalPredictive_nonneg (H : Hierarchy κ ι dimension)
    {store : κ → Restaurant dimension} (valid : ∀ key, (store key).Valid)
    (key : κ) (k : Fin (dimension + 1)) :
    (0 : Carrier) ≤ hierarchicalPredictive H store key k := by
  have rising : ∀ bound,
      (∀ below, H.order.lt below bound → ∀ entry, H.rank entry = below →
        ∀ j, (0 : Carrier) ≤ hierarchicalPredictive H store entry j) →
      ∀ entry, H.rank entry = bound →
        ∀ j, (0 : Carrier) ≤ hierarchicalPredictive H store entry j := by
    intro bound ih entry ranked j
    rw [hierarchicalPredictive_step]
    refine restaurantPredictive_nonneg (H.admissible entry) (valid entry) ?_ j
    intro j'
    cases found : H.parent entry with
    | none => exact H.rootNonneg j'
    | some above =>
        exact ih (H.rank above) (ranked ▸ H.lowers entry above found) above rfl j'
  exact H.order.wf.induction (C := fun bound => ∀ entry, H.rank entry = bound →
    ∀ j, (0 : Carrier) ≤ hierarchicalPredictive H store entry j)
    (H.rank key) rising key rfl k

/-- Exact normalization of the hierarchical Pitman-Yor predictive:
`∑_k P(u, k) = 1` at every context `u` in the hierarchy. -/
@[trust_claim] theorem hierarchicalPredictive_sum_one (H : Hierarchy κ ι dimension)
    (store : κ → Restaurant dimension) (key : κ) :
    additiveLaws.finSum (dimension + 1) (hierarchicalPredictive H store key) = 1 := by
  have rising : ∀ bound,
      (∀ below, H.order.lt below bound → ∀ entry, H.rank entry = below →
        additiveLaws.finSum (dimension + 1) (hierarchicalPredictive H store entry) = 1) →
      ∀ entry, H.rank entry = bound →
        additiveLaws.finSum (dimension + 1) (hierarchicalPredictive H store entry) = 1 := by
    intro bound ih entry ranked
    rw [finSum_congr (fun j => hierarchicalPredictive_step H store entry j)]
    refine restaurantPredictive_sum_one (H.admissible entry) (store entry) ?_
    cases found : H.parent entry with
    | none => exact H.rootSum
    | some above =>
        exact ih (H.rank above) (ranked ▸ H.lowers entry above found) above rfl
  exact H.order.wf.induction (C := fun bound => ∀ entry, H.rank entry = bound →
    additiveLaws.finSum (dimension + 1) (hierarchicalPredictive H store entry) = 1)
    (H.rank key) rising key rfl

/-- An unmaterialized (empty) context node in the hierarchy evaluates
identically to its parent predictive (or root base distribution). -/
@[trust_claim] theorem hierarchicalPredictive_empty_eq_parent (H : Hierarchy κ ι dimension)
    (store : κ → Restaurant dimension) {key : κ} (empty : store key = .empty)
    (k : Fin (dimension + 1)) :
    hierarchicalPredictive H store key k =
      match H.parent key with
      | none => H.root k
      | some above => hierarchicalPredictive H store above k := by
  rw [hierarchicalPredictive_step, empty, restaurantPredictive_empty]

/-! ### Finite-Path Decomposition & Multi-Level Add/Remove Moves (`SMCP3` / Gibbs) -/

/-- Exact predictive probability folded along an explicit backoff chain
`path = [u_0, u_1, ..., u_{L-1}]` from deepest context `u_0` up to root base `rootProb`. -/
@[expose] def pathPredictive (strength discount : κ → Carrier)
    (store : κ → Restaurant dimension) (rootProb : Carrier) (k : Fin (dimension + 1)) :
    List κ → Carrier
  | [] => rootProb
  | u :: rest =>
      stayWeight (strength u) (discount u) (store u) k +
        riseWeight (strength u) (discount u) (store u) *
          pathPredictive strength discount store rootProb k rest

/-- Exact weight of the seating branch that rises through the first `stop`
levels of `path` (opening a new table at each) and stays at level `stop`
(or reaches the root base when `stop = path.length`). -/
@[expose] def pathBranchWeight (strength discount : κ → Carrier)
    (store : κ → Restaurant dimension) (rootProb : Carrier) (k : Fin (dimension + 1)) :
    List κ → Nat → Carrier
  | [], 0 => rootProb
  | [], _ + 1 => 0
  | u :: _, 0 => stayWeight (strength u) (discount u) (store u) k
  | u :: rest, stop + 1 =>
      riseWeight (strength u) (discount u) (store u) *
        pathBranchWeight strength discount store rootProb k rest stop

/-- Sum of `pathBranchWeight` over stopping levels `0, ..., count - 1`. -/
@[expose] def sumPathBranches (strength discount : κ → Carrier)
    (store : κ → Restaurant dimension) (rootProb : Carrier) (k : Fin (dimension + 1))
    (path : List κ) : Nat → Carrier
  | 0 => 0
  | count + 1 =>
      sumPathBranches strength discount store rootProb k path count +
        pathBranchWeight strength discount store rootProb k path count

/-- Summing all seating-level branch weights along a backoff chain equals the
exact hierarchical predictive `pathPredictive`. -/
@[trust_claim] theorem sum_pathBranchWeights_eq_pathPredictive (strength discount : κ → Carrier)
    (store : κ → Restaurant dimension) (rootProb : Carrier) (k : Fin (dimension + 1))
    (path : List κ) :
    sumPathBranches strength discount store rootProb k path (path.length + 1) =
      pathPredictive strength discount store rootProb k path := by
  induction path with
  | nil =>
      show 0 + rootProb = rootProb
      grind
  | cons u rest ih =>
      have shift : ∀ m : Nat,
          sumPathBranches strength discount store rootProb k (u :: rest) (m + 1) =
            stayWeight (strength u) (discount u) (store u) k +
              riseWeight (strength u) (discount u) (store u) *
                sumPathBranches strength discount store rootProb k rest m := by
        intro m
        induction m with
        | zero =>
            show (0 + stayWeight (strength u) (discount u) (store u) k) =
              stayWeight (strength u) (discount u) (store u) k +
                riseWeight (strength u) (discount u) (store u) * 0
            grind
        | succ m ihm =>
            show sumPathBranches strength discount store rootProb k (u :: rest) (m + 1) +
                riseWeight (strength u) (discount u) (store u) *
                  pathBranchWeight strength discount store rootProb k rest m =
              stayWeight (strength u) (discount u) (store u) k +
                riseWeight (strength u) (discount u) (store u) *
                  (sumPathBranches strength discount store rootProb k rest m +
                    pathBranchWeight strength discount store rootProb k rest m)
            rw [ihm]
            grind
      rw [List.length_cons, shift (rest.length + 1), ih]
      rfl

/-- Multi-level customer insertion along a nodup backoff path `path`: opens a new
table at the first `stop` levels and joins an existing table at level `stop`
(or reaches the root when `stop ≥ path.length`). -/
@[expose] def pathAdd [DecidableEq κ] (store : κ → Restaurant dimension)
    (k : Fin (dimension + 1)) : List κ → Nat → (κ → Restaurant dimension)
  | [], _ => store
  | u :: _, 0 => fun key => if key = u then (store u).addStay k else store key
  | u :: rest, stop + 1 =>
      let updated := fun key => if key = u then (store u).addNew k else store key
      pathAdd updated k rest stop

/-- Multi-level customer deletion reversing `pathAdd` along `path` for stopping
level `stop`: closes the opened tables at the first `stop` levels and decrements
the customer count at level `stop`. -/
@[expose] def pathRemove [DecidableEq κ] (store : κ → Restaurant dimension)
    (k : Fin (dimension + 1)) : List κ → Nat → (κ → Restaurant dimension)
  | [], _ => store
  | u :: _, 0 => fun key => if key = u then (store u).removeStay k else store key
  | u :: rest, stop + 1 =>
      let removed := pathRemove store k rest stop
      fun key => if key = u then (removed u).removeClose k else removed key

/-- Exact multi-level add-then-remove state round-trip along any acyclic
(nodup) backoff path `path`: `pathRemove (pathAdd store k path stop) k path stop = store`. -/
@[trust_claim] theorem pathAdd_pathRemove_roundtrip [DecidableEq κ]
    (store : κ → Restaurant dimension) (k : Fin (dimension + 1)) :
    ∀ (path : List κ) (_nodup : path.Nodup) (stop : Nat),
      pathRemove (pathAdd store k path stop) k path stop = store
  | [], _, _ => rfl
  | u :: _, _, 0 => by
      funext key
      by_cases h : key = u
      · subst h
        simp only [pathRemove, pathAdd, ↓reduceIte]
        exact (store key).removeStay_addStay k
      · simp [pathRemove, pathAdd, h]
  | u :: rest, nodup, stop + 1 => by
      obtain ⟨_, nodupRest⟩ := List.nodup_cons.mp nodup
      let updated := fun key => if key = u then (store u).addNew k else store key
      have ih := pathAdd_pathRemove_roundtrip updated k rest nodupRest stop
      funext key
      simp only [pathRemove, pathAdd]
      rw [ih]
      by_cases h : key = u
      · subst h
        simp only [updated, ↓reduceIte]
        exact (store key).removeClose_addNew k
      · simp [updated, h]

/-- Exact multi-level branch weight identity: after `pathAdd`, the reverse
retraction branch weight evaluated at the pre-addition state matches the
forward `pathBranchWeight` identically. -/
@[trust_claim] theorem pathAdd_removeBranchWeight_eq [DecidableEq κ]
    (strength discount : κ → Carrier) (store : κ → Restaurant dimension)
    (rootProb : Carrier) (k : Fin (dimension + 1))
    {path : List κ} (nodup : path.Nodup) (stop : Nat) :
    pathBranchWeight strength discount
        (pathRemove (pathAdd store k path stop) k path stop) rootProb k path stop =
      pathBranchWeight strength discount store rootProb k path stop := by
  rw [pathAdd_pathRemove_roundtrip store k path nodup stop]

end Hierarchical

/-! ### Measure-Theoretic Discounted `Franchise` Instance -/

noncomputable section DiscountedFranchiseInstance

universe u w

variable {α : Type u} {κ : Type v} {β : Type w} {ι : Type x}
  {source : Space α} {keySpace : Space κ} {target : Space β} {dimension : Nat}

/-- Discounted Dirichlet-parameterized concentration vector matching the exact
Pitman-Yor restaurant predictive:
`α_k = (c_k - d · m_k) + (θ + d · M) · P_parent(k)`. -/
@[expose] def discountedConcentration (coding : Franchise.Dirichlet.Coding dimension target)
    (strength discount : κ → Carrier) (root : Fin (dimension + 1) → Carrier)
    (parent : κ → Option κ) (store : κ → Restaurant dimension)
    (point : κ × Masked κ β × α) : Fin (dimension + 1) → Carrier := fun index =>
  add
    (mul (add (strength point.1) (mul (discount point.1) (store point.1).totalTables))
      (Franchise.Dirichlet.center coding root (parent point.1) point.2.1 index))
    (sub (selection.ofRat ((store point.1).customers index : Rat))
      (mul (discount point.1) (selection.ofRat ((store point.1).tables index : Rat))))

theorem discountedConcentration_measurable (coding : Franchise.Dirichlet.Coding dimension target)
    (keyed : Keyed keySpace) (strength discount : κ → Carrier)
    (root : Fin (dimension + 1) → Carrier) (parent : κ → Option κ)
    (store : κ → Restaurant dimension) :
    MeasurableMap (RecSource keySpace source target)
      (Space.pi fun _ : Fin (dimension + 1) => borel)
      (discountedConcentration coding strength discount root parent store) :=
  keyed.cases_measurable (keyOf := Prod.fst) (Space.first_measurable _ _)
    (family := fun key (point : κ × Masked κ β × α) => fun index =>
      add
        (mul (add (strength key) (mul (discount key) (store key).totalTables))
          (Franchise.Dirichlet.center coding root (parent key) point.2.1 index))
        (sub (selection.ofRat ((store key).customers index : Rat))
          (mul (discount key) (selection.ofRat ((store key).tables index : Rat)))))
    (fun key => Space.pi_measurable fun index =>
      measurable_add
        (measurable_mul (MeasurableMap.constant _ borel _)
          (MeasurableMap.comp
            (Space.coordinate_measurable (fun _ : Fin (dimension + 1) => borel) index)
            (MeasurableMap.comp (Franchise.Dirichlet.center_measurable coding root (parent key))
              (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))))
        (MeasurableMap.constant _ borel _))

/-- Measure-theoretic discounted restaurant cell: Dirichlet law whose
concentration matches the exact discounted Pitman-Yor `(c, m)` predictive,
stored through `coding`. -/
@[expose] def discountedCell (coding : Franchise.Dirichlet.Coding dimension target)
    (source : Space α) (keyed : Keyed keySpace) (strength discount : κ → Carrier)
    (root : Fin (dimension + 1) → Carrier) (parent : κ → Option κ)
    (store : κ → Restaurant dimension) : Kernel (RecSource keySpace source target) target :=
  ((Analysis.Dirichlet.kernel dimension).precomp
    (discountedConcentration coding strength discount root parent store)
    (discountedConcentration_measurable coding keyed strength discount root parent store)).map
      coding.encode coding.encodeMeasurable

/-- Discounted store validity predicate for positive-strength Pitman-Yor cells:
every dish satisfies `m_k ≤ c_k`. -/
@[expose] def StoreBounded (store : κ → Restaurant dimension) : Prop :=
  ∀ key k, (store key).tables k ≤ (store key).customers k

theorem discountedConcentration_positive {coding : Franchise.Dirichlet.Coding dimension target}
    {strength discount : κ → Carrier}
    (strengthPos : ∀ key, lt Dedekind.zero (strength key))
    (discountRegime : ∀ key, (0 : Carrier) ≤ discount key ∧ discount key < 1)
    {root : Fin (dimension + 1) → Carrier} {parent : κ → Option κ}
    {store : κ → Restaurant dimension} (bounded : StoreBounded store)
    {key : κ} {lower : Masked κ β} (input : α)
    {point : Fin (dimension + 1) → Carrier}
    (reads : Franchise.Dirichlet.Reads coding root (parent key) lower point)
    (opened : Franchise.Dirichlet.Open point) (index : Fin (dimension + 1)) :
    lt Dedekind.zero (discountedConcentration coding strength discount root parent store
      (key, lower, input) index) := by
  unfold discountedConcentration
  rw [Franchise.Dirichlet.center_of_reads reads]
  have dNonneg : (0 : Carrier) ≤ discount key := (discountRegime key).1
  have dLt1 : discount key < 1 := (discountRegime key).2
  have mNonneg : (0 : Carrier) ≤ (store key).totalTables := natCast_nonneg _
  have riseNumPos : (0 : Carrier) < strength key + discount key * (store key).totalTables := by
    have sPos : (0 : Carrier) < strength key := by
      have h := strengthPos key
      rwa [Probability.Real.Grind.zero_eq] at h
    have prod := prod_nonneg dNonneg mNonneg
    grind
  have stayNumNonneg :
      (0 : Carrier) ≤ ((store key).customers index : Carrier) -
        discount key * ((store key).tables index : Carrier) := by
    have mLeC : ((store key).tables index : Carrier) ≤ ((store key).customers index : Carrier) :=
      natCast_le (bounded key index)
    have tkNonneg : (0 : Carrier) ≤ ((store key).tables index : Carrier) := natCast_nonneg _
    have prod := prod_nonneg (show (0 : Carrier) ≤ 1 - discount key by grind) tkNonneg
    grind
  have pPos : (0 : Carrier) < point index := by
    have h := opened.1 index
    rwa [Probability.Real.Grind.zero_eq] at h
  have firstPos : (0 : Carrier) < (strength key + discount key * (store key).totalTables) * point index := by
    rw [← Probability.Real.Grind.zero_eq] at riseNumPos pPos ⊢
    exact mul_positive riseNumPos pPos
  have totalPos :
      (0 : Carrier) < (strength key + discount key * (store key).totalTables) * point index +
        (((store key).customers index : Carrier) - discount key * ((store key).tables index : Carrier)) := by
    grind
  rwa [← Probability.Real.Grind.zero_eq] at totalPos

theorem finSum_discountedConcentration {coding : Franchise.Dirichlet.Coding dimension target}
    (strength discount : κ → Carrier) (root : Fin (dimension + 1) → Carrier)
    (parent : κ → Option κ) (store : κ → Restaurant dimension)
    (key : κ) (lower : Masked κ β) (input : α)
    {point : Fin (dimension + 1) → Carrier}
    (reads : Franchise.Dirichlet.Reads coding root (parent key) lower point)
    (total : additiveLaws.finSum (dimension + 1) point = one) :
    additiveLaws.finSum (dimension + 1)
        (discountedConcentration coding strength discount root parent store (key, lower, input)) =
      add (strength key) (store key).totalCustomers := by
  unfold discountedConcentration
  rw [Franchise.Dirichlet.center_of_reads reads, additiveLaws.finSum_add]
  have h1 : additiveLaws.finSum (dimension + 1)
      (fun index => mul (add (strength key) (mul (discount key) (store key).totalTables)) (point index)) =
      add (strength key) (mul (discount key) (store key).totalTables) := by
    have h := finSum_mul_left (dimension + 1)
      (strength key + discount key * (store key).totalTables) point
    rw [total] at h
    have eqOne : mul (add (strength key) (mul (discount key) (store key).totalTables)) one =
        add (strength key) (mul (discount key) (store key).totalTables) := mul_one _
    exact h.trans eqOne
  have h2 : additiveLaws.finSum (dimension + 1)
      (fun index => sub (selection.ofRat ((store key).customers index : Rat))
        (mul (discount key) (selection.ofRat ((store key).tables index : Rat)))) =
      sub (store key).totalCustomers (mul (discount key) (store key).totalTables) := by
    show additiveLaws.finSum (dimension + 1)
      (fun index => ((store key).customers index : Carrier) -
        discount key * ((store key).tables index : Carrier)) = _
    rw [finSum_sub_distrib, finSum_natCast, finSum_mul_left, finSum_natCast]
    rfl
  rw [h1, h2]
  real_grind

/-- Seat one more customer of `observed` into the bounded store at `key`. -/
@[expose] def seatDiscounted (observed : Fin (dimension + 1)) (key : κ)
    (store : Subtype (StoreBounded (κ := κ) (dimension := dimension))) :
    Subtype (StoreBounded (κ := κ) (dimension := dimension)) :=
  ⟨Pi.replace store.val key ((store.val key).addStay observed), fun entry j => by
    by_cases h : entry = key
    · subst h
      rw [Pi.replace_same]
      by_cases jk : j = observed
      · subst jk
        change (store.val entry).tables j ≤ Pi.replace (store.val entry).customers j
          ((store.val entry).customers j + 1) j
        rw [Pi.replace_same]
        exact Nat.le_trans (store.property entry j) (Nat.le_succ _)
      · change (store.val entry).tables j ≤ Pi.replace (store.val entry).customers observed
          ((store.val entry).customers observed + 1) j
        rw [Pi.replace_other _ _ jk]
        exact store.property entry j
    · rw [Pi.replace_other _ _ h]
      exact store.property entry j⟩

/-- Stay mass `(c_k - d · m_k) / (C + θ)` as an `ENNReal` for `discountedFranchise`. -/
@[expose] def discountedStayENN (strength discount : κ → Carrier)
    (observed : Fin (dimension + 1)) (key : κ)
    (store : Subtype (StoreBounded (κ := κ) (dimension := dimension))) : ENNReal :=
  ENNReal.ofReal
    ((((store.val key).customers observed : Carrier) -
        discount key * ((store.val key).tables observed : Carrier)) /
      (strength key + (store.val key).totalCustomers))

/-- Rise mass `(θ + d · M) / (C + θ)` as an `ENNReal` for `discountedFranchise`. -/
@[expose] def discountedRiseENN (strength discount : κ → Carrier) (key : κ)
    (store : Subtype (StoreBounded (κ := κ) (dimension := dimension))) : ENNReal :=
  ENNReal.ofReal
    ((strength key + discount key * (store.val key).totalTables) /
      (strength key + (store.val key).totalCustomers))

/-- Exact cell absorption identity for the discounted Pitman-Yor cell:
weighting the cell by category `observed`'s probability splits into
`(c_k - d · m_k) / (C + θ)` stay mass plus `(θ + d · M) / (C + θ)` rise mass
times the parent's probability, scaling the seated cell. -/
@[trust_claim] theorem discountedStep {coding : Franchise.Dirichlet.Coding dimension target}
    (keyed : Keyed keySpace) {strength discount : κ → Carrier}
    (strengthPos : ∀ key, lt Dedekind.zero (strength key))
    (discountRegime : ∀ key, (0 : Carrier) ≤ discount key ∧ discount key < 1)
    (root : Fin (dimension + 1) → Carrier) {parent : κ → Option κ} (input : α)
    (observed : Fin (dimension + 1)) (key : κ)
    (store : Subtype (StoreBounded (κ := κ) (dimension := dimension)))
    (lower : Masked κ β)
    (valid : ∃ point, Franchise.Dirichlet.Reads coding root (parent key) lower point ∧
      Franchise.Dirichlet.Open point) :
    (discountedCell coding source keyed strength discount root parent store.val
        (key, lower, input)).withDensity (Franchise.Dirichlet.score coding observed) =
      Measure.smul
        (ENNReal.add (discountedStayENN strength discount observed key store)
          (ENNReal.mul (discountedRiseENN strength discount key store)
            (parentScore (Franchise.Dirichlet.score coding observed)
              (ENNReal.ofReal (root observed)) (parent key) lower)))
        (discountedCell coding source keyed strength discount root parent
          (seatDiscounted observed key store).val (key, lower, input)) := by
  obtain ⟨point, reads, opened⟩ := valid
  have positive := discountedConcentration_positive strengthPos discountRegime store.property
    input reads opened
  have conjugate := Analysis.Dirichlet.step positive observed
  have next : discountedConcentration coding strength discount root parent
        (seatDiscounted observed key store).val (key, lower, input) =
      Analysis.Dirichlet.increment
        (discountedConcentration coding strength discount root parent store.val (key, lower, input))
        observed := by
    funext idx
    unfold discountedConcentration seatDiscounted Analysis.Dirichlet.increment
    dsimp only
    rw [Pi.replace_same]
    have custEq : ((store.val key).addStay observed).customers idx =
        Pi.replace (store.val key).customers observed ((store.val key).customers observed + 1) idx :=
      rfl
    have tabEq : ((store.val key).addStay observed).tables = (store.val key).tables := rfl
    have totTabEq : ((store.val key).addStay observed).totalTables = (store.val key).totalTables := rfl
    rw [custEq, tabEq, totTabEq]
    by_cases h : idx = observed
    · subst h
      rw [Pi.replace_same, ite_eq_left rfl]
      have castSucc : selection.ofRat (((store.val key).customers idx + 1 : Nat) : Rat) =
          add (selection.ofRat ((store.val key).customers idx : Rat)) one := by
        rw [Rat.natCast_add, Rat.natCast_ofNat, Dedekind.ofRat_add, Dedekind.ofRat_one]
      rw [castSucc]
      real_grind
    · rw [Pi.replace_other _ _ h, ite_eq_right h]
  have mass : ENNReal.ofReal
        (div (discountedConcentration coding strength discount root parent store.val
              (key, lower, input) observed)
          (additiveLaws.finSum (dimension + 1)
            (discountedConcentration coding strength discount root parent store.val
              (key, lower, input)))) =
      ENNReal.add (discountedStayENN strength discount observed key store)
        (ENNReal.mul (discountedRiseENN strength discount key store)
          (parentScore (Franchise.Dirichlet.score coding observed)
            (ENNReal.ofReal (root observed)) (parent key) lower)) := by
    rw [finSum_discountedConcentration strength discount root parent store.val key lower input
        reads opened.2,
      Franchise.Dirichlet.parentScore_of_reads reads observed]
    unfold discountedConcentration discountedStayENN discountedRiseENN
    rw [Franchise.Dirichlet.center_of_reads reads]
    have dNonneg : (0 : Carrier) ≤ discount key := (discountRegime key).1
    have dLt1 : discount key < 1 := (discountRegime key).2
    have sPos : (0 : Carrier) < strength key := by
      have h := strengthPos key; rwa [Probability.Real.Grind.zero_eq] at h
    have mNonneg : (0 : Carrier) ≤ (store.val key).totalTables := natCast_nonneg _
    have cNonneg : (0 : Carrier) ≤ (store.val key).totalCustomers := natCast_nonneg _
    have riseNumPos : (0 : Carrier) < strength key + discount key * (store.val key).totalTables := by
      have p := prod_nonneg dNonneg mNonneg; grind
    have stayNumNonneg :
        (0 : Carrier) ≤ ((store.val key).customers observed : Carrier) -
          discount key * ((store.val key).tables observed : Carrier) := by
      have mLeC : ((store.val key).tables observed : Carrier) ≤
          ((store.val key).customers observed : Carrier) := natCast_le (store.property key observed)
      have tkNonneg : (0 : Carrier) ≤ ((store.val key).tables observed : Carrier) := natCast_nonneg _
      have p := prod_nonneg (show (0 : Carrier) ≤ 1 - discount key by grind) tkNonneg
      grind
    have denNonneg : (0 : Carrier) ≤ strength key + (store.val key).totalCustomers := by grind
    have pNonneg : (0 : Carrier) ≤ point observed := by
      have h := (opened.1 observed).1; rwa [Probability.Real.Grind.zero_eq] at h
    have riseWNonneg : Dedekind.le Dedekind.zero
        ((strength key + discount key * (store.val key).totalTables) /
          (strength key + (store.val key).totalCustomers)) := by
      have h := div_nonneg' riseNumPos.1 denNonneg
      rwa [← Probability.Real.Grind.zero_eq] at h
    have stayWNonneg : Dedekind.le Dedekind.zero
        ((((store.val key).customers observed : Carrier) -
            discount key * ((store.val key).tables observed : Carrier)) /
          (strength key + (store.val key).totalCustomers)) := by
      have h := div_nonneg' stayNumNonneg denNonneg
      rwa [← Probability.Real.Grind.zero_eq] at h
    have pD : Dedekind.le Dedekind.zero (point observed) := (opened.1 observed).1
    have denPos : (0 : Carrier) < strength key + (store.val key).totalCustomers := by grind
    have denNe : strength key + (store.val key).totalCustomers ≠ 0 := by grind
    have riseProdNonneg := Dedekind.mul_nonnegative riseWNonneg pD
    rw [← ofReal_mul riseWNonneg pD, ← ENNReal.ofReal_add stayWNonneg riseProdNonneg]
    congr 1
    show ((strength key + discount key * (store.val key).totalTables) * point observed +
          (((store.val key).customers observed : Carrier) -
            discount key * ((store.val key).tables observed : Carrier))) /
        (strength key + (store.val key).totalCustomers) =
      (((store.val key).customers observed : Carrier) -
          discount key * ((store.val key).tables observed : Carrier)) /
        (strength key + (store.val key).totalCustomers) +
        (strength key + discount key * (store.val key).totalTables) /
          (strength key + (store.val key).totalCustomers) * point observed
    grind
  have readBack : (Analysis.Dirichlet.law
        (discountedConcentration coding strength discount root parent store.val
          (key, lower, input))).AEEq
      (fun entry => ENNReal.ofReal (entry observed))
      (fun entry => Franchise.Dirichlet.score coding observed (coding.encode entry)) := by
    rw [Analysis.Dirichlet.law_eq_withDensity positive]
    exact (Measure.AE.withDensity
      ((simplex_ae_positive dimension).and (simplex_ae_total dimension)) _).mono
        fun entry inside => by
          show _ = ENNReal.ofReal (coding.lanes (coding.encode entry) observed)
          rw [coding.lanes_encode entry inside]
  unfold discountedCell
  change ((Analysis.Dirichlet.law _).map coding.encode coding.encodeMeasurable).withDensity _ = _
  refine (Measure.map_withDensity _ _ coding.encodeMeasurable
    (Franchise.Dirichlet.score_measurable coding observed)).symm.trans ?_
  rw [← Measure.withDensity_congr_ae readBack, conjugate, Measure.map_smul, mass, ← next]
  rfl

theorem discountedFrame {coding : Franchise.Dirichlet.Coding dimension target}
    (keyed : Keyed keySpace) (strength discount : κ → Carrier)
    (root : Fin (dimension + 1) → Carrier) (parent : κ → Option κ) (input : α)
    (observed : Fin (dimension + 1)) (key : κ)
    (store : Subtype (StoreBounded (κ := κ) (dimension := dimension)))
    (entry : κ) (different : entry ≠ key) (lower : Masked κ β) :
    discountedCell coding source keyed strength discount root parent store.val (entry, lower, input) =
      discountedCell coding source keyed strength discount root parent
        (seatDiscounted observed key store).val (entry, lower, input) := by
  unfold discountedCell
  have eqConc : discountedConcentration coding strength discount root parent store.val
        (entry, lower, input) =
      discountedConcentration coding strength discount root parent
        (seatDiscounted observed key store).val (entry, lower, input) := by
    funext idx
    unfold discountedConcentration seatDiscounted
    dsimp only
    rw [Pi.replace_other store.val _ different]
  exact congrArg (fun c => (Analysis.Dirichlet.law c).map coding.encode coding.encodeMeasurable) eqConc

theorem discountedEntry_open (order : WellOrder ι) (rank : κ → ι)
    {coding : Franchise.Dirichlet.Coding dimension target}
    (keyed : Keyed keySpace) {strength discount : κ → Carrier}
    (strengthPos : ∀ key, lt Dedekind.zero (strength key))
    (discountRegime : ∀ key, (0 : Carrier) ≤ discount key ∧ discount key < 1)
    {root : Fin (dimension + 1) → Carrier} (rootOpen : Franchise.Dirichlet.Open root)
    {parent : κ → Option κ}
    (lowers : ∀ key above, parent key = some above → order.lt (rank above) (rank key))
    (randomizer : ∀ store : Subtype (StoreBounded (κ := κ) (dimension := dimension)),
      Randomizer (discountedCell coding source keyed strength discount root parent store.val))
    (input : α) (store : Subtype (StoreBounded (κ := κ) (dimension := dimension))) (key : κ) :
    (tableLaw order rank keyed randomizer input store).AE
      (fun table => Franchise.Dirichlet.Open (coding.lanes (table key))) := by
  have rising : ∀ bound,
      (∀ below, order.lt below bound → ∀ entry, rank entry = below →
        (tableLaw order rank keyed randomizer input store).AE
          (fun table => Franchise.Dirichlet.Open (coding.lanes (table entry)))) →
      ∀ entry, rank entry = bound →
        (tableLaw order rank keyed randomizer input store).AE
          (fun table => Franchise.Dirichlet.Open (coding.lanes (table entry))) := by
    intro bound previous entry ranked
    subst ranked
    have valid : (tableLaw order rank keyed randomizer input store).AE (fun table =>
        ∃ point, Franchise.Dirichlet.Reads coding root (parent entry)
          (lowerTable order rank (rank entry) table) point ∧ Franchise.Dirichlet.Open point) := by
      cases above : parent entry with
      | none => exact Measure.ae_of_forall fun _ => ⟨root, rfl, rootOpen⟩
      | some higher =>
          exact (previous _ (lowers entry higher above) higher rfl).mono fun table opened =>
            ⟨coding.lanes (table higher),
              ⟨table higher, lowerTable_below (lowers entry higher above) table, rfl⟩, opened⟩
    refine tableLaw_ae_entry order rank keyed randomizer input store entry
      (Franchise.Dirichlet.lanesOpen_measurable coding)
      (valid := fun lower => ∃ point, Franchise.Dirichlet.Reads coding root (parent entry) lower point ∧
        Franchise.Dirichlet.Open point)
      valid ?_
    rintro lower ⟨point, reads, opened⟩
    unfold discountedCell
    change ((Analysis.Dirichlet.law _).map coding.encode coding.encodeMeasurable).AE _
    rw [Measure.ae_map_iff _ _ (Franchise.Dirichlet.lanesOpen_measurable coding),
      Analysis.Dirichlet.law_eq_withDensity
        (discountedConcentration_positive strengthPos discountRegime store.property input reads opened)]
    exact (Measure.AE.withDensity
      ((simplex_ae_positive dimension).and (simplex_ae_total dimension)) _).mono
        fun entry inside => by
          show Franchise.Dirichlet.Open (coding.lanes (coding.encode entry))
          rw [coding.lanes_encode entry inside]
          exact inside
  exact order.wf.induction (C := fun bound => ∀ entry, rank entry = bound →
    (tableLaw order rank keyed randomizer input store).AE
      (fun table => Franchise.Dirichlet.Open (coding.lanes (table entry))))
    (rank key) rising key rfl

/-- Measure-theoretic discounted Pitman-Yor `Franchise` instance (and hence
`TwoBranchFranchise` via `.toTwoBranch`) over `Subtypes` of bounded `(c, m)`
restaurant stores. -/
@[expose] def discountedFranchise (order : WellOrder ι) (rank : κ → ι)
    {coding : Franchise.Dirichlet.Coding dimension target}
    (keyed : Keyed keySpace) {strength discount : κ → Carrier}
    (strengthPos : ∀ key, lt Dedekind.zero (strength key))
    (discountRegime : ∀ key, (0 : Carrier) ≤ discount key ∧ discount key < 1)
    {root : Fin (dimension + 1) → Carrier} (rootOpen : Franchise.Dirichlet.Open root)
    {parent : κ → Option κ}
    (lowers : ∀ key above, parent key = some above → order.lt (rank above) (rank key))
    (randomizer : ∀ store : Subtype (StoreBounded (κ := κ) (dimension := dimension)),
      Randomizer (discountedCell coding source keyed strength discount root parent store.val))
    (input : α) (observed : Fin (dimension + 1)) :
    Franchise order rank keyed
      (fun store : Subtype (StoreBounded (κ := κ) (dimension := dimension)) =>
        discountedCell coding source keyed strength discount root parent store.val)
      randomizer input (Franchise.Dirichlet.score coding observed) where
  parent := parent
  lowers := lowers
  seat := seatDiscounted observed
  base _ _ := ENNReal.ofReal (root observed)
  stay := discountedStayENN strength discount observed
  rise := discountedRiseENN strength discount
  valid key lower := ∃ point, Franchise.Dirichlet.Reads coding root (parent key) lower point ∧
    Franchise.Dirichlet.Open point
  frame key store entry different lower :=
    discountedFrame keyed strength discount root parent input observed key store entry different lower
  step key store lower valid :=
    discountedStep keyed strengthPos discountRegime root input observed key store lower valid
  support key store := by
    cases above : parent key with
    | none => exact Measure.ae_of_forall fun _ => ⟨root, rfl, rootOpen⟩
    | some higher =>
        exact (discountedEntry_open order rank keyed strengthPos discountRegime rootOpen lowers
          randomizer input store higher).mono fun table opened =>
            ⟨coding.lanes (table higher),
              ⟨table higher, lowerTable_below (lowers key higher above) table, rfl⟩, opened⟩

/-- Exact predictive recursion for the measure-theoretic discounted Pitman-Yor
franchise: `P(u, k) = (c_k - d · m_k)/(C + θ) + ((θ + d · M)/(C + θ)) · P_parent(u, k)`. -/
@[trust_claim] theorem discountedFranchise_predictive (order : WellOrder ι) (rank : κ → ι)
    {coding : Franchise.Dirichlet.Coding dimension target}
    (keyed : Keyed keySpace) {strength discount : κ → Carrier}
    (strengthPos : ∀ key, lt Dedekind.zero (strength key))
    (discountRegime : ∀ key, (0 : Carrier) ≤ discount key ∧ discount key < 1)
    {root : Fin (dimension + 1) → Carrier} (rootOpen : Franchise.Dirichlet.Open root)
    {parent : κ → Option κ}
    (lowers : ∀ key above, parent key = some above → order.lt (rank above) (rank key))
    (randomizer : ∀ store : Subtype (StoreBounded (κ := κ) (dimension := dimension)),
      Randomizer (discountedCell coding source keyed strength discount root parent store.val))
    (input : α) (observed : Fin (dimension + 1)) (key : κ)
    (store : Subtype (StoreBounded (κ := κ) (dimension := dimension))) :
    Franchise.predictive order rank keyed randomizer input
        (Franchise.Dirichlet.score coding observed) store key =
      ENNReal.add (discountedStayENN strength discount observed key store)
        (ENNReal.mul (discountedRiseENN strength discount key store)
          (aboveMass (ENNReal.ofReal (root observed)) (parent key)
            (Franchise.predictive order rank keyed randomizer input
              (Franchise.Dirichlet.score coding observed) store))) :=
  predictive_step
    (discountedFranchise order rank keyed strengthPos discountRegime rootOpen lowers randomizer
      input observed)
    (Franchise.Dirichlet.score_measurable coding observed) key store

end DiscountedFranchiseInstance

/-! ### Surprise-Gated Admission & Typed Bounded-Memory Eviction Bounds -/

noncomputable section SurpriseGated

variable {dimension : Nat}

/-- Predictive surprisal `-log(p)` in nats for a predictive probability `p`. -/
@[expose] def surprisal (p : Carrier) : Carrier :=
  neg (logIntegral p)

/-- Surprise-gated admission predicate: materialize a deeper context node only
when predictive surprisal exceeds threshold `τ`. -/
@[expose] def shouldAdmit (threshold p : Carrier) : Prop :=
  lt threshold (surprisal p)

/-- Threshold equivalence avoiding logarithm evaluation at runtime: for `p > 0`,
`-log(p) > τ` holds if and only if `p < exp(-τ)`. -/
@[trust_claim] theorem shouldAdmit_iff_lt_exp {threshold p : Carrier} (pPos : lt Dedekind.zero p) :
    shouldAdmit threshold p ↔ lt p (exp (neg threshold)) := by
  unfold shouldAdmit surprisal
  constructor
  · intro h
    have logLt : lt (logIntegral p) (neg threshold) := by
      have := neg_lt_neg_iff.mpr h
      have dn : neg (neg (logIntegral p)) = logIntegral p := by real_grind
      rwa [dn] at this
    have expLt := exp_strict logLt
    rwa [exp_log p pPos] at expLt
  · intro h
    have logLt := log_strict p (exp (neg threshold)) pPos h
    rw [log_exp] at logLt
    have negGt := neg_lt_neg_iff.mpr logLt
    have dn : neg (neg threshold) = threshold := by real_grind
    rwa [dn] at negGt

/-- Surprise-gated node admission combinator: updates an already materialized
restaurant unconditionally, and materializes an empty restaurant only when
predictive surprisal exceeds `threshold`. -/
@[expose] def surpriseGatedAdmit (threshold p : Carrier)
    [Decidable (shouldAdmit threshold p)] (r : Restaurant dimension)
    (onAdmit : Restaurant dimension → Restaurant dimension) : Restaurant dimension :=
  if 0 < r.totalCustomersNat ∨ shouldAdmit threshold p then onAdmit r else r

/-- Zero discrepancy when surprise gating skips materializing an empty node:
an unmaterialized empty node predicts identically to its parent distribution. -/
@[trust_claim] theorem unmaterialized_zero_discrepancy (θ d : Carrier)
    (parentDist : Fin (dimension + 1) → Carrier) (k : Fin (dimension + 1)) :
    abs (restaurantPredictive θ d (.empty : Restaurant dimension) parentDist k - parentDist k) = 0 := by
  rw [restaurantPredictive_empty]
  have z : parentDist k - parentDist k = Dedekind.zero := by real_grind
  rw [z, abs_zero]
  exact Probability.Real.Grind.zero_eq

/-- Explicit typed approximation premise required whenever bounded-memory
eviction replaces a nonempty restaurant `r` with `.empty`: `slack` upper-bounds
the evicted node's total stay mass `1 - riseWeight θ d r = (C - d · M) / (C + θ)`. -/
structure EvictionPremise (θ d : Carrier) (r : Restaurant dimension) where
  admissible : InfinitePY θ d
  valid : r.Valid
  slack : Carrier
  slackGe : 1 - riseWeight θ d r ≤ slack

/-- Canonical tight `EvictionPremise` with `slack = 1 - riseWeight θ d r`. -/
@[expose] def EvictionPremise.tight {θ d : Carrier} (admissible : InfinitePY θ d)
    {r : Restaurant dimension} (valid : r.Valid) : EvictionPremise θ d r where
  admissible := admissible
  valid := valid
  slack := 1 - riseWeight θ d r
  slackGe := le_refl _

private theorem single_le_finSum : ∀ (n : Nat) (f : Fin n → Carrier) (idx : Fin n),
    (∀ j, (0 : Carrier) ≤ f j) → f idx ≤ additiveLaws.finSum n f
  | 0, _, idx, _ => Fin.elim0 idx
  | n + 1, f, idx, fn => by
      refine Fin.cases ?_ ?_ idx
      · have tailNN : (0 : Carrier) ≤ additiveLaws.finSum n (fun i => f i.succ) := by
          have h := finSum_nonnegative n (fun i => f i.succ) fun i => by
            have hi := fn i.succ; rwa [← Probability.Real.Grind.zero_eq] at hi
          rwa [Probability.Real.Grind.zero_eq] at h
        show f 0 ≤ Dedekind.add (f 0) (additiveLaws.finSum n fun i => f i.succ)
        real_grind
      · intro i
        have h0 := fn 0
        have ht := single_le_finSum n (fun j => f j.succ) i (fun j => fn j.succ)
        show f i.succ ≤ Dedekind.add (f 0) (additiveLaws.finSum n fun j => f j.succ)
        real_grind

/-- Exact pointwise predictive perturbation bound under bounded-memory eviction:
replacing restaurant `r` with `.empty` changes `P(k)` by at most `premise.slack`
(tightly `(C - d · M) / (C + θ) = 1 - riseWeight θ d r`). -/
@[trust_claim] theorem eviction_predictive_error_le {θ d : Carrier} {r : Restaurant dimension}
    (premise : EvictionPremise θ d r) {parentDist : Fin (dimension + 1) → Carrier}
    (parentNonneg : ∀ j, (0 : Carrier) ≤ parentDist j)
    (parentSum : additiveLaws.finSum (dimension + 1) parentDist = 1)
    (k : Fin (dimension + 1)) :
    abs (restaurantPredictive θ d r parentDist k -
        restaurantPredictive θ d .empty parentDist k) ≤ premise.slack := by
  rw [restaurantPredictive_empty]
  unfold restaurantPredictive
  have hSum := sum_stayWeight_add_riseWeight premise.admissible r
  have stayNonneg := stayWeight_nonneg premise.admissible premise.valid k
  have stayLeSum : stayWeight θ d r k ≤ additiveLaws.finSum (dimension + 1) (stayWeight θ d r) :=
    single_le_finSum (dimension + 1) (stayWeight θ d r) k
      (fun j => stayWeight_nonneg premise.admissible premise.valid j)
  have stayLeGap : stayWeight θ d r k ≤ 1 - riseWeight θ d r := by grind
  have parentLeOne : parentDist k ≤ 1 := by
    rw [← parentSum]
    exact single_le_finSum (dimension + 1) parentDist k parentNonneg
  have gapNonneg : (0 : Carrier) ≤ 1 - riseWeight θ d r := by
    have := riseWeight_le_one premise.admissible premise.valid
    grind
  have pNonneg := parentNonneg k
  have pGapNonneg := prod_nonneg gapNonneg pNonneg
  have pGapLeGap : (1 - riseWeight θ d r) * parentDist k ≤ 1 - riseWeight θ d r := by
    have h := prod_nonneg gapNonneg (show (0 : Carrier) ≤ 1 - parentDist k by grind)
    grind
  have slackGe := premise.slackGe
  have diffEq :
      stayWeight θ d r k + riseWeight θ d r * parentDist k - parentDist k =
        stayWeight θ d r k - (1 - riseWeight θ d r) * parentDist k := by grind
  rw [diffEq]
  exact abs_le.mpr ⟨by real_grind, by real_grind⟩

/-- Contraction of parent eviction errors through a child restaurant: if the
parent predictive shifts by at most `ε`, the child predictive shifts by at most
`riseWeight θ d r * ε ≤ ε`. -/
@[trust_claim] theorem eviction_child_contraction {θ d : Carrier} (regime : InfinitePY θ d)
    {r : Restaurant dimension} (valid : r.Valid)
    {p₁ p₂ : Fin (dimension + 1) → Carrier} {ε : Carrier} (k : Fin (dimension + 1))
    (parentErr : abs (p₁ k - p₂ k) ≤ ε) :
    abs (restaurantPredictive θ d r p₁ k - restaurantPredictive θ d r p₂ k) ≤
      riseWeight θ d r * ε := by
  unfold restaurantPredictive
  have diff :
      stayWeight θ d r k + riseWeight θ d r * p₁ k - (stayWeight θ d r k + riseWeight θ d r * p₂ k) =
        riseWeight θ d r * (p₁ k - p₂ k) := by grind
  rw [diff]
  have rNonneg := riseWeight_nonneg regime valid
  have ⟨bLo, bHi⟩ := abs_le.mp parentErr
  have lo : -(riseWeight θ d r * ε) ≤ riseWeight θ d r * (p₁ k - p₂ k) := by
    have h := prod_nonneg rNonneg (show (0 : Carrier) ≤ (p₁ k - p₂ k) + ε by real_grind)
    real_grind
  have hi : riseWeight θ d r * (p₁ k - p₂ k) ≤ riseWeight θ d r * ε := by
    have h := prod_nonneg rNonneg (show (0 : Carrier) ≤ ε - (p₁ k - p₂ k) by real_grind)
    real_grind
  exact abs_le.mpr ⟨by real_grind, by real_grind⟩

end SurpriseGated

end

end Probability.Measure.Exchangeable.Franchise.PitmanYor
