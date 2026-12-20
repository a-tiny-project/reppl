module

public import Probability.Inference.Derivative.Continuous.Integral
public import Probability.Measure.Exchangeable.Power
public import Probability.Measure.Kernel.Product.Transport
import Probability.Real.Grind
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Inference.Stein

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Exchangeable
open Probability.Inference.Derivative.Continuous

public section

universe u

/-- Ordered off-diagonal index pairs `(i, j) : Fin n × Fin n` with `i ≠ j`. -/
@[expose] def offDiagPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (j ≠ i)).map fun j => (i, j)

/-- Sum of `h (xs i) (xs j)` over all ordered off-diagonal pairs `i ≠ j`. -/
@[expose] noncomputable def uStatSum {α : Type u} (n : Nat) (h : α → α → Carrier)
    (xs : Fin n → α) : Carrier :=
  additiveLaws.listSum ((offDiagPairs n).map fun pair => h (xs pair.1) (xs pair.2))

/-- Full double sum `∑_i ∑_j h (xs i) (xs j)`. -/
@[expose] noncomputable def vStatSum {α : Type u} (n : Nat) (h : α → α → Carrier)
    (xs : Fin n → α) : Carrier :=
  additiveLaws.listSum ((List.finRange n).map fun i =>
    additiveLaws.listSum ((List.finRange n).map fun j => h (xs i) (xs j)))

/-- Diagonal sum `∑_i h (xs i) (xs i)`. -/
@[expose] noncomputable def diagSum {α : Type u} (n : Nat) (h : α → α → Carrier)
    (xs : Fin n → α) : Carrier :=
  additiveLaws.listSum ((List.finRange n).map fun i => h (xs i) (xs i))

/-- One-sample pairwise U-statistic `(1 / (n (n - 1))) ∑_{i ≠ j} h(X_i, X_j)`. -/
@[expose] noncomputable def uStatistic {α : Type u} (n : Nat) (h : α → α → Carrier)
    (xs : Fin n → α) : Carrier :=
  div (uStatSum n h xs) (selection.ofRat ((n * (n - 1) : Nat) : Rat))

/-- One-sample pairwise V-statistic `(1 / n²) ∑_{i, j} h(X_i, X_j)`. -/
@[expose] noncomputable def vStatistic {α : Type u} (n : Nat) (h : α → α → Carrier)
    (xs : Fin n → α) : Carrier :=
  div (vStatSum n h xs) (selection.ofRat ((n * n : Nat) : Rat))

@[trust_claim] theorem filter_ne_length {β : Type} [DecidableEq β] :
    ∀ (l : List β) (x : β), l.Nodup → x ∈ l →
      (l.filter fun y => decide (y ≠ x)).length + 1 = l.length
  | [], _, _, hmem => nomatch hmem
  | a :: t, x, hnd, hmem => by
      have ⟨hnot, hndt⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons, List.length_cons]
      by_cases hax : a = x
      · subst hax
        have hF : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
        rw [hF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have allKeep : t.filter (fun y => decide (y ≠ a)) = t := by
          apply List.filter_eq_self.mpr
          intro y hy
          exact decide_eq_true (fun eq => hnot (eq ▸ hy))
        rw [allKeep]
      · have hT : decide (a ≠ x) = true := decide_eq_true hax
        rw [hT]
        simp only [↓reduceIte, List.length_cons]
        have hxt : x ∈ t := by
          cases List.mem_cons.mp hmem with
          | inl eq => exact absurd eq.symm hax
          | inr mem => exact mem
        have ih := filter_ne_length t x hndt hxt
        omega

/-- Every pair in `offDiagPairs n` has distinct indices. -/
@[trust_claim] theorem offDiagPairs_ne {n : Nat} {pair : Fin n × Fin n}
    (mem : pair ∈ offDiagPairs n) : pair.1 ≠ pair.2 := by
  unfold offDiagPairs at mem
  rcases List.mem_flatMap.mp mem with ⟨i, _, hmap⟩
  rcases List.mem_map.mp hmap with ⟨j, hj, hEq⟩
  have hne : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
  cases hEq
  exact hne.symm

/-- `offDiagPairs n` has exact length `n * (n - 1)`. -/
@[trust_claim] theorem offDiagPairs_length (n : Nat) :
    (offDiagPairs n).length = n * (n - 1) := by
  unfold offDiagPairs
  rw [List.length_flatMap]
  have each : ∀ i : Fin n, i ∈ List.finRange n →
      (((List.finRange n).filter fun j => decide (j ≠ i)).map fun j => (i, j)).length = n - 1 := by
    intro i _
    rw [List.length_map]
    have hlen := filter_ne_length (List.finRange n) i (List.nodup_finRange n) (List.mem_finRange i)
    rw [List.length_finRange] at hlen
    omega
  have mapConst : (List.finRange n).map (fun i =>
        (((List.finRange n).filter fun j => decide (j ≠ i)).map fun j => (i, j)).length) =
      List.replicate n (n - 1) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, List.length_replicate]
    · intro k hk _
      rw [List.getElem_map, List.getElem_replicate]
      exact each _ (List.mem_finRange _)
  have sumRep : ∀ k m : Nat, (List.replicate k m).sum = k * m := by
    intro k m
    induction k with
    | zero => simp
    | succ k' ih =>
        rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]
  rw [mapConst, sumRep]

@[trust_claim] theorem listSum_append (l₁ l₂ : List Carrier) :
    additiveLaws.listSum (l₁ ++ l₂) = add (additiveLaws.listSum l₁) (additiveLaws.listSum l₂) := by
  induction l₁ with
  | nil =>
      show additiveLaws.listSum l₂ = add zero (additiveLaws.listSum l₂)
      rw [zero_add]
  | cons a t ih =>
      show add a (additiveLaws.listSum (t ++ l₂)) = add (add a (additiveLaws.listSum t)) (additiveLaws.listSum l₂)
      rw [ih, add_assoc]

private theorem listSum_flatMap {β γ : Type} (l : List β) (f : β → List γ) (g : γ → Carrier) :
    additiveLaws.listSum ((l.flatMap f).map g) =
      additiveLaws.listSum (l.map fun x => additiveLaws.listSum ((f x).map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.flatMap_cons, List.map_append, listSum_append, ih]
      rfl

private theorem listSum_map_add {β : Type} (l : List β) (f g : β → Carrier) :
    additiveLaws.listSum (l.map fun x => add (f x) (g x)) =
      add (additiveLaws.listSum (l.map f)) (additiveLaws.listSum (l.map g)) := by
  induction l with
  | nil => exact (add_zero zero).symm
  | cons a t ih =>
      show add (add (f a) (g a)) (additiveLaws.listSum (t.map fun x => add (f x) (g x))) =
        add (add (f a) (additiveLaws.listSum (t.map f))) (add (g a) (additiveLaws.listSum (t.map g)))
      rw [ih]
      real_grind

@[trust_claim] theorem listSum_split_at {β : Type} [DecidableEq β] :
    ∀ (l : List β) (x : β) (f : β → Carrier), l.Nodup → x ∈ l →
      additiveLaws.listSum (l.map f) =
        add (additiveLaws.listSum ((l.filter fun y => decide (y ≠ x)).map f)) (f x)
  | [], _, _, _, hmem => nomatch hmem
  | a :: t, x, f, hnd, hmem => by
      have ⟨hnot, hndt⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons]
      by_cases hax : a = x
      · subst hax
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        have allKeep : t.filter (fun y => decide (y ≠ a)) = t := by
          apply List.filter_eq_self.mpr
          intro y hy
          exact decide_eq_true (fun eq => hnot (eq ▸ hy))
        rw [allKeep]
        show add (f a) (additiveLaws.listSum (t.map f)) = add (additiveLaws.listSum (t.map f)) (f a)
        exact add_comm _ _
      · simp only [ne_eq, hax, not_false_eq_true, decide_true, ↓reduceIte]
        have hxt : x ∈ t := by
          cases List.mem_cons.mp hmem with
          | inl eq => exact absurd eq.symm hax
          | inr mem => exact mem
        show add (f a) (additiveLaws.listSum (t.map f)) =
          add (add (f a) (additiveLaws.listSum ((t.filter fun y => decide (y ≠ x)).map f))) (f x)
        rw [listSum_split_at t x f hndt hxt, add_assoc]

/-- Exact algebraic decomposition of the V-statistic double sum into off-diagonal
U-statistic sum plus diagonal sum. -/
@[trust_claim] theorem vStatSum_eq_uStatSum_add_diagSum {α : Type u} (n : Nat)
    (h : α → α → Carrier) (xs : Fin n → α) :
    vStatSum n h xs = add (uStatSum n h xs) (diagSum n h xs) := by
  unfold vStatSum uStatSum diagSum offDiagPairs
  rw [listSum_flatMap, ← listSum_map_add]
  congr 1
  apply List.map_congr_left
  intro i _
  have split := listSum_split_at (List.finRange n) i (fun j => h (xs i) (xs j))
    (List.nodup_finRange n) (List.mem_finRange i)
  rw [List.map_map]
  exact split

/-- Pointwise identity `uStatSum = vStatSum - diagSum` (no diagonal integrability
needed when transferring `HasRealIntegral` via `.congr`). -/
@[trust_claim] theorem uStatSum_eq_vStatSum_sub_diagSum {α : Type u} (n : Nat)
    (h : α → α → Carrier) (xs : Fin n → α) :
    uStatSum n h xs = sub (vStatSum n h xs) (diagSum n h xs) := by
  rw [vStatSum_eq_uStatSum_add_diagSum]
  real_grind

/-- Finite-sample V-statistic / U-statistic identity:
`n² V_n(h) = n (n - 1) U_n(h) + ∑_i h(X_i, X_i)` for `n ≥ 2`. -/
@[trust_claim] theorem vStatistic_eq_uStatistic_add_diag {α : Type u} {n : Nat}
    (hn : 2 ≤ n) (h : α → α → Carrier) (xs : Fin n → α) :
    mul (selection.ofRat ((n * n : Nat) : Rat)) (vStatistic n h xs) =
      add (mul (selection.ofRat ((n * (n - 1) : Nat) : Rat)) (uStatistic n h xs))
        (diagSum n h xs) := by
  have hnn : 0 < n * n := Nat.mul_pos (by omega) (by omega)
  have hnm : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have ne1 : selection.ofRat ((n * n : Nat) : Rat) ≠ zero := by
    apply nonzero_of_positive
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 ((n * n : Nat) : Rat)).mpr (by exact_mod_cast hnn)
  have ne2 : selection.ofRat ((n * (n - 1) : Nat) : Rat) ≠ zero := by
    apply nonzero_of_positive
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 ((n * (n - 1) : Nat) : Rat)).mpr (by exact_mod_cast hnm)
  unfold vStatistic uStatistic
  rw [mul_div_cancel _ ne1, mul_div_cancel _ ne2]
  exact vStatSum_eq_uStatSum_add_diagSum n h xs

private theorem listSum_const {β : Type} (l : List β) (c : Carrier) :
    additiveLaws.listSum (l.map fun _ => c) = mul (selection.ofRat (l.length : Rat)) c := by
  induction l with
  | nil =>
      show zero = mul (selection.ofRat ((0 : Nat) : Rat)) c
      rw [show ((0 : Nat) : Rat) = 0 by decide, ofRat_zero, zero_mul]
  | cons _ t ih =>
      show add c (additiveLaws.listSum (t.map fun _ => c)) =
        mul (selection.ofRat ((t.length + 1 : Nat) : Rat)) c
      rw [ih, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide, ofRat_add, ofRat_one, add_mul, one_mul, add_comm]

/-- A finite product of copies of a probability measure is a probability measure. -/
@[trust_claim] theorem power_isProbability {α : Type u} {space : Space α}
    {q : Measure space} (hProb : Measure.IsProbability q) (n : Nat) :
    Measure.IsProbability (power q (Measure.SFinite.ofFinite hProb.to_finite) n) := by
  induction n with
  | zero =>
      rw [power_zero]
      exact Measure.IsProbability.dirac _ _
  | succ k ih =>
      rw [power_succ]
      have hProd : Measure.IsProbability
          (Measure.prod (power q (Measure.SFinite.ofFinite hProb.to_finite) k) q
            (Measure.SFinite.ofFinite hProb.to_finite)) := by
        constructor
        rw [Measure.prod_apply _ _ _ (Space.product _ _).univ]
        change lintegral _ (fun _ => q Set.univ) = ENNReal.one
        rw [hProb.univ_eq_one, lintegral_const, ih.univ_eq_one, ENNReal.mul_one]
      exact hProd.map _ _

/-- Single-coordinate marginal of `power q qSF n` is `q`. -/
@[trust_claim] theorem power_map_coord {α : Type u} {space : Space α}
    {q : Measure space} (hProb : Measure.IsProbability q) (n : Nat) (i : Fin n) :
    (power q (Measure.SFinite.ofFinite hProb.to_finite) n).map (fun xs => xs i)
      (Space.coordinate_measurable (fun _ : Fin n => space) i) = q := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
      let qSF := Measure.SFinite.ofFinite hProb.to_finite
      have hSplit := Kernel.finProduct_split m
        (fun _ : Fin (m + 1) => Kernel.const (Space.discrete Unit) q)
        (fun _ : Fin (m + 1) => Kernel.IsSFinite.const (Space.discrete Unit) qSF) i ()
      have hTailEq : Kernel.finProduct m
          (fun _ : Fin m => Kernel.const (Space.discrete Unit) q)
          (fun _ : Fin m => Kernel.IsSFinite.const (Space.discrete Unit) qSF) () =
          power q qSF m :=
        (power_eq_finProduct q qSF m).symm
      have hTailProb : Measure.IsProbability (power q qSF m) := power_isProbability hProb m
      have eqComp : (fun xs : Fin (m + 1) → α => xs i) =
          fun xs => (Kernel.laneSplit i xs).1 := rfl
      rw [power_eq_finProduct q qSF (m + 1)]
      calc
        (Kernel.finProduct (m + 1) (fun _ => Kernel.const (Space.discrete Unit) q)
            (fun _ => Kernel.IsSFinite.const (Space.discrete Unit) qSF) ()).map
            (fun xs => xs i) (Space.coordinate_measurable (fun _ : Fin (m + 1) => space) i)
            = ((Kernel.finProduct (m + 1) (fun _ => Kernel.const (Space.discrete Unit) q)
                (fun _ => Kernel.IsSFinite.const (Space.discrete Unit) qSF) ()).map
                (Kernel.laneSplit i) (Kernel.laneSplit_measurable i)).map
                Prod.fst (Space.first_measurable _ _) := by
              rw [Measure.map_comp]
              exact Measure.map_congr_function _ _ _ eqComp
        _ = (Measure.prod q (power q qSF m) (power_sfinite q qSF m)).map
              Prod.fst (Space.first_measurable _ _) := by
              rw [hSplit]
              exact congrArg (fun μ => μ.map Prod.fst (Space.first_measurable _ _))
                (Measure.prod_congr_right q _ (power_sfinite q qSF m) hTailEq)
        _ = q := by
              apply Measure.ext
              intro E hE
              rw [Measure.map_apply _ _ _ hE, Measure.prod_apply _ _ _ (Space.first_measurable _ _ hE)]
              have slice : ∀ a : α, (power q qSF m)
                    (Set.preimage (fun b => (a, b)) (Set.preimage Prod.fst E)) =
                  ennrealIndicator E (fun _ => ENNReal.one) a := by
                intro a
                classical
                by_cases ha : E a
                · have eqU : Set.preimage (fun b : Fin m → α => (a, b)) (Set.preimage Prod.fst E) = Set.univ :=
                    Set.ext fun _ => ⟨fun _ => True.intro, fun _ => ha⟩
                  rw [eqU, hTailProb.univ_eq_one, ennrealIndicator_of_mem ha]
                · have eqE : Set.preimage (fun b : Fin m → α => (a, b)) (Set.preimage Prod.fst E) = Set.empty :=
                    Set.ext fun _ => ⟨fun h => ha h, False.elim⟩
                  rw [eqE, Measure.empty_apply, ennrealIndicator_of_not_mem ha]
              rw [lintegral_congr q slice, lintegral_indicator q E hE, lintegral_const,
                Measure.restrict_apply_univ, ENNReal.one_mul]

/-- Distinct-pair marginal of `power q qSF n` is `q ⊗ q`. -/
@[trust_claim] theorem power_map_pair {α : Type u} {space : Space α}
    {q : Measure space} (hProb : Measure.IsProbability q) {n : Nat}
    {i j : Fin n} (hne : i ≠ j) :
    (power q (Measure.SFinite.ofFinite hProb.to_finite) n).map
      (fun xs => (xs i, xs j))
      (Space.pair_measurable (Space.coordinate_measurable (fun _ : Fin n => space) i)
        (Space.coordinate_measurable (fun _ : Fin n => space) j)) =
      Measure.prod q q (Measure.SFinite.ofFinite hProb.to_finite) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
      let qSF := Measure.SFinite.ofFinite hProb.to_finite
      have hOther : ∃ j' : Fin m, Kernel.laneSkip i j' = j := by
        unfold Kernel.laneSkip
        by_cases hlt : j.val < i.val
        · refine ⟨⟨j.val, by have := i.isLt; omega⟩, ?_⟩
          apply Fin.ext
          simp only [hlt, ↓reduceIte]
        · have hgt : i.val < j.val := by
            have hneVal : i.val ≠ j.val := fun eq => hne (Fin.ext eq)
            omega
          refine ⟨⟨j.val - 1, by have := j.isLt; omega⟩, ?_⟩
          apply Fin.ext
          have notLt : ¬ j.val - 1 < i.val := by omega
          simp only [notLt, ↓reduceIte]
          omega
      obtain ⟨j', hj'⟩ := hOther
      have hSplit := Kernel.finProduct_split m
        (fun _ : Fin (m + 1) => Kernel.const (Space.discrete Unit) q)
        (fun _ : Fin (m + 1) => Kernel.IsSFinite.const (Space.discrete Unit) qSF) i ()
      have hTailEq : Kernel.finProduct m
          (fun _ : Fin m => Kernel.const (Space.discrete Unit) q)
          (fun _ : Fin m => Kernel.IsSFinite.const (Space.discrete Unit) qSF) () =
          power q qSF m :=
        (power_eq_finProduct q qSF m).symm
      have eqPair : (fun xs : Fin (m + 1) → α => (xs i, xs j)) =
          fun xs => ((Kernel.laneSplit i xs).1, (Kernel.laneSplit i xs).2 j') := by
        funext xs
        show (xs i, xs j) = (xs i, xs (Kernel.laneSkip i j'))
        rw [hj']
      rw [power_eq_finProduct q qSF (m + 1)]
      calc
        (Kernel.finProduct (m + 1) (fun _ => Kernel.const (Space.discrete Unit) q)
            (fun _ => Kernel.IsSFinite.const (Space.discrete Unit) qSF) ()).map
            (fun xs => (xs i, xs j))
            (Space.pair_measurable (Space.coordinate_measurable (fun _ : Fin (m + 1) => space) i)
              (Space.coordinate_measurable (fun _ : Fin (m + 1) => space) j))
            = ((Kernel.finProduct (m + 1) (fun _ => Kernel.const (Space.discrete Unit) q)
                (fun _ => Kernel.IsSFinite.const (Space.discrete Unit) qSF) ()).map
                (Kernel.laneSplit i) (Kernel.laneSplit_measurable i)).map
                (fun pair => (pair.1, pair.2 j'))
                (Space.product_map (MeasurableMap.identity space)
                  (Space.coordinate_measurable (fun _ : Fin m => space) j')) := by
              rw [Measure.map_comp]
              exact Measure.map_congr_function _ _ _ eqPair
        _ = (Measure.prod q (power q qSF m) (power_sfinite q qSF m)).map
              (fun pair => (pair.1, pair.2 j'))
              (Space.product_map (MeasurableMap.identity space)
                (Space.coordinate_measurable (fun _ : Fin m => space) j')) := by
              rw [hSplit]
              exact congrArg (fun μ => μ.map (fun pair => (pair.1, pair.2 j'))
                  (Space.product_map (MeasurableMap.identity space)
                    (Space.coordinate_measurable (fun _ : Fin m => space) j')))
                (Measure.prod_congr_right q _ (power_sfinite q qSF m) hTailEq)
        _ = Measure.prod (q.map (fun value => value) (MeasurableMap.identity space))
              ((power q qSF m).map (fun rest => rest j')
                (Space.coordinate_measurable (fun _ : Fin m => space) j'))
              ((power_sfinite q qSF m).map (fun rest => rest j')
                (Space.coordinate_measurable (fun _ : Fin m => space) j')) :=
              Measure.prod_map q (power q qSF m) (power_sfinite q qSF m)
                (fun value => value) (fun rest => rest j') (MeasurableMap.identity space)
                (Space.coordinate_measurable (fun _ : Fin m => space) j')
        _ = Measure.prod q q qSF := by
              rw [Measure.map_id q]
              exact Measure.prod_congr_right q _ qSF (power_map_coord hProb m j')

/-- Exact unbiasedness of the pairwise U-statistic on `n ≥ 2` i.i.d. draws:
`E_{X_1..X_n ~ q}[(1 / (n (n - 1))) ∑_{i ≠ j} h(X_i, X_j)] = E_{X, Y ~ q}[h(X, Y)]`. -/
@[trust_claim] theorem uStatistic_unbiased {α : Type u} {space : Space α}
    {q : Measure space} (hProb : Measure.IsProbability q)
    {n : Nat} (hn : 2 ≤ n)
    {h : α → α → Carrier} {mean : Carrier}
    (pairIntegral : HasRealIntegral
      (Measure.prod q q (Measure.SFinite.ofFinite hProb.to_finite))
      (fun pair => h pair.1 pair.2) mean) :
    HasRealIntegral (power q (Measure.SFinite.ofFinite hProb.to_finite) n)
      (uStatistic n h) mean := by
  let qSF := Measure.SFinite.ofFinite hProb.to_finite
  have powProb : Measure.IsProbability (power q qSF n) := power_isProbability hProb n
  have eachPair : ∀ pair : Fin n × Fin n, pair ∈ offDiagPairs n →
      HasRealIntegral (power q qSF n) (fun xs => h (xs pair.1) (xs pair.2)) mean := by
    intro pair hmem
    have hne := offDiagPairs_ne hmem
    have hmap := power_map_pair hProb hne
    rw [← hmap] at pairIntegral
    exact hasRealIntegral_of_map (power q qSF n) (fun xs => (xs pair.1, xs pair.2))
      (Space.pair_measurable (Space.coordinate_measurable (fun _ : Fin n => space) pair.1)
        (Space.coordinate_measurable (fun _ : Fin n => space) pair.2))
      pairIntegral
  have listSumInt : ∀ (l : List (Fin n × Fin n)),
      (∀ pair, pair ∈ l → HasRealIntegral (power q qSF n) (fun xs => h (xs pair.1) (xs pair.2)) mean) →
      HasRealIntegral (power q qSF n)
        (fun xs => additiveLaws.listSum (l.map fun pair => h (xs pair.1) (xs pair.2)))
        (mul (selection.ofRat (l.length : Rat)) mean) := by
    intro l hl
    induction l with
    | nil =>
        have hzero : mul (selection.ofRat ((0 : Nat) : Rat)) mean = zero := by
          rw [show ((0 : Nat) : Rat) = 0 by decide, ofRat_zero, zero_mul]
        show HasRealIntegral (power q qSF n) (fun _ => zero)
          (mul (selection.ofRat ((0 : Nat) : Rat)) mean)
        rw [hzero]
        exact HasRealIntegral.const powProb zero
    | cons p rest ih =>
        have hp := hl p (List.mem_cons_self ..)
        have hrest := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        have summed := hp.add hrest
        have valEq : add mean (mul (selection.ofRat (rest.length : Rat)) mean) =
            mul (selection.ofRat ((rest.length + 1 : Nat) : Rat)) mean := by
          rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide, ofRat_add, ofRat_one, add_mul, one_mul, add_comm]
        rwa [valEq] at summed
  have sumInt := listSumInt (offDiagPairs n) eachPair
  rw [offDiagPairs_length n] at sumInt
  have denomPos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have denomNe : selection.ofRat ((n * (n - 1) : Nat) : Rat) ≠ zero := by
    apply nonzero_of_positive
    rw [← ofRat_zero]
    exact (ofRat_lt_iff 0 ((n * (n - 1) : Nat) : Rat)).mpr (by exact_mod_cast denomPos)
  have scaled := sumInt.smul (inverse (selection.ofRat ((n * (n - 1) : Nat) : Rat)))
  have cancel : mul (inverse (selection.ofRat ((n * (n - 1) : Nat) : Rat)))
      (mul (selection.ofRat ((n * (n - 1) : Nat) : Rat)) mean) = mean := by
    rw [← mul_assoc, inverse_mul_cancel denomNe, one_mul]
  rw [cancel] at scaled
  exact scaled.congr fun xs => by
    unfold uStatistic uStatSum
    rw [div_eq_mul_inverse, mul_comm]

end

end Probability.Inference.Stein
