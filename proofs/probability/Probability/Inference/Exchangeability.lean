module

public import Probability.Analysis.Categorical
public import Probability.FiniteEnumeration
public import Probability.Measure.Disintegration.Reconstruction
public import Probability.Measure.Exchangeable.Power
public import Probability.Measure.Kernel.Product.Parallel
public import Probability.Measure.Kernel.Product.Transport
public import Probability.Measure.Real.Order
public import Probability.Measure.Uniform
public import Probability.Real.Extended.Natural
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Inference

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Exchangeable
open Probability.Analysis

universe u v

public section

/-- Product of two probability measures is a probability measure. -/
theorem prod_isProbability {α : Type u} {β : Type v}
    {first : Space α} {second : Space β}
    {μ : Measure first} {ν : Measure second}
    (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν) :
    Measure.IsProbability (Measure.prod μ ν (Measure.SFinite.ofFinite hν.to_finite)) := by
  constructor
  rw [Measure.prod_apply μ ν (Measure.SFinite.ofFinite hν.to_finite) (Space.product first second).univ]
  change lintegral μ (fun _ => ν Set.univ) = ENNReal.one
  rw [hν.univ_eq_one, lintegral_const, hμ.univ_eq_one, ENNReal.mul_one]

private theorem prod_dirac_dirac {α : Type u} {β : Type v}
    {first : Space α} {second : Space β}
    (a : α) (b : β) (fin : Measure.SFinite (Measure.dirac second b)) :
    Measure.prod (Measure.dirac first a) (Measure.dirac second b) fin =
      Measure.dirac (Space.product first second) (a, b) := by
  rw [Measure.prod_dirac_left, Measure.map_dirac]

private theorem ennreal_natural_succ (n : Nat) :
    ENNReal.natural (n + 1) = ENNReal.add (ENNReal.natural n) ENNReal.one := by
  rw [ENNReal.natural_add, ENNReal.natural_one]

private theorem ennreal_natural_injective {a b : Nat}
    (eq : ENNReal.natural a = ENNReal.natural b) : a = b := by
  apply Nat.le_antisymm
  · have le1 : ENNReal.le (ENNReal.natural a) (ENNReal.natural b) := by
      rw [eq]; exact ENNReal.le_refl _
    exact Rat.natCast_le_natCast.mp ((ENNReal.ofRat_le_iff _ _ _ _).mp le1)
  · have le2 : ENNReal.le (ENNReal.natural b) (ENNReal.natural a) := by
      rw [eq]; exact ENNReal.le_refl _
    exact Rat.natCast_le_natCast.mp ((ENNReal.ofRat_le_iff _ _ _ _).mp le2)

private theorem nodup_filter {β : Type} (p : β → Bool) :
    ∀ {l : List β}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | h :: t, nd => by
      rw [List.filter_cons]
      have ⟨notMem, ndT⟩ := List.nodup_cons.mp nd
      cases p h
      · exact nodup_filter p ndT
      · exact List.nodup_cons.mpr ⟨fun m => notMem (List.mem_filter.mp m).1, nodup_filter p ndT⟩

private theorem nodup_map {β γ : Type} {f : β → γ} (inj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List β}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | h :: t, nd => by
      rw [List.map_cons]
      have ⟨notMem, ndT⟩ := List.nodup_cons.mp nd
      refine List.nodup_cons.mpr ⟨fun m => ?_, nodup_map inj ndT⟩
      rcases List.mem_map.mp m with ⟨x, hx, hEq⟩
      exact notMem (inj x h hEq ▸ hx)

/-- Discrete uniform probability law on `Fin n` (valid for `n ≥ 1`, where every
singleton carries mass `1 / n`). -/
@[expose] noncomputable def discreteUniform (n : Nat) : Measure (Space.discrete (Fin n)) :=
  categorical (List.finRange n) (fun _ => NNReal.one)

/-- Sum of `n` ones in `NNReal` equals `NNReal.ofRat (n : Rat)`. -/
private theorem listSum_ones_nnreal (n : Nat) :
    NNReal.additiveLaws.listSum ((List.finRange n).map (fun _ => NNReal.one)) =
      NNReal.ofRat (n : Rat) Rat.natCast_nonneg := by
  have mapConst : ((List.finRange n).map (fun _ : Fin n => NNReal.one)) = List.replicate n NNReal.one := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, List.length_replicate]
    · intro i hi _
      rw [List.getElem_map, List.getElem_replicate]
  rw [mapConst]
  clear mapConst
  induction n with
  | zero =>
      apply NNReal.ext
      rw [List.replicate_zero]
      show zero = (NNReal.ofRat ((0 : Nat) : Rat) _).toReal
      rw [NNReal.toReal_ofRat, show ((0 : Nat) : Rat) = 0 by decide, ofRat_zero]
  | succ k ih =>
      rw [List.replicate_succ]
      show NNReal.add NNReal.one (NNReal.additiveLaws.listSum (List.replicate k NNReal.one)) = _
      rw [ih]
      apply NNReal.ext
      rw [NNReal.toReal_add, NNReal.toReal_one, NNReal.toReal_ofRat, NNReal.toReal_ofRat,
        Rat.natCast_add, ofRat_add, show ((1 : Nat) : Rat) = 1 by decide, ofRat_one, add_comm]

private theorem listSum_ones_succ_ne_zero (L : Nat) :
    NNReal.additiveLaws.listSum ((List.finRange (L + 1)).map (fun _ => NNReal.one)) ≠ NNReal.zero := by
  rw [listSum_ones_nnreal (L + 1)]
  intro eq0
  have valEq := congrArg NNReal.toReal eq0
  rw [NNReal.toReal_ofRat, NNReal.toReal_zero, ← ofRat_zero] at valEq
  have ltZero : lt (selection.ofRat 0) (selection.ofRat ((L + 1 : Nat) : Rat)) := by
    apply (ofRat_lt_iff 0 ((L + 1 : Nat) : Rat)).mpr
    have h0 : (0 : Rat) = ((0 : Nat) : Rat) := by decide
    rw [h0]
    exact Rat.natCast_lt_natCast.mpr (Nat.succ_pos L)
  exact ltZero.2 (valEq ▸ le_refl _)

/-- Every singleton `{r}` under `discreteUniform (L + 1)` has mass `1 / (L + 1)`. -/
@[trust_claim] theorem discreteUniform_singleton (L : Nat) (r : Fin (L + 1)) :
    discreteUniform (L + 1) (fun other => other = r) =
      ENNReal.finite (NNReal.div NNReal.one
        (NNReal.additiveLaws.listSum ((List.finRange (L + 1)).map (fun _ => NNReal.one)))) := by
  exact categorical_apply_category (FiniteEnumeration.finRange (L + 1)) (fun _ => NNReal.one) r

/-- `discreteUniform (L + 1)` is a probability measure. -/
@[trust_claim] theorem discreteUniform_isProbability (L : Nat) :
    Measure.IsProbability (discreteUniform (L + 1)) := by
  constructor
  rw [discreteUniform, categorical_apply]
  have diracOne : ∀ k : Fin (L + 1),
      ENNReal.mul (categoricalShare (List.finRange (L + 1)) (fun _ => NNReal.one) k)
        (Measure.dirac (Space.discrete (Fin (L + 1))) k Set.univ) =
      categoricalShare (List.finRange (L + 1)) (fun _ => NNReal.one) k := fun k => by
    rw [Measure.dirac_apply_univ, ENNReal.mul_one]
  rw [List.map_congr_left (fun k _ => diracOne k)]
  have sumFiniteGen : ∀ (c : NNReal) (l : List (Fin (L + 1))),
      ENNReal.additiveLaws.listSum (l.map fun _ => ENNReal.finite c) =
        ENNReal.finite (NNReal.additiveLaws.listSum (l.map fun _ => c)) := by
    intro c l
    induction l with
    | nil => rfl
    | cons _ tail ih =>
        show ENNReal.add (ENNReal.finite c) (ENNReal.additiveLaws.listSum (tail.map fun _ => ENNReal.finite c)) =
          ENNReal.finite (NNReal.add c (NNReal.additiveLaws.listSum (tail.map fun _ => c)))
        rw [ih]
        rfl
  exact (sumFiniteGen _ (List.finRange (L + 1))).trans (congrArg ENNReal.finite
    (listSum_shares (List.finRange (L + 1)) (listSum_ones_succ_ne_zero L)))

/-- Strict lexicographic order on `(score, tieBreaker) : Carrier × UnitInterval`. -/
@[expose] def lexLt (a b : Carrier × UnitInterval) : Prop :=
  lt a.1 b.1 ∨ (a.1 = b.1 ∧ lt a.2.val b.2.val)

theorem lexLt_irrefl (a : Carrier × UnitInterval) : ¬ lexLt a a := by
  rintro (h | ⟨_, h⟩)
  · exact h.2 (le_refl a.1)
  · exact h.2 (le_refl a.2.val)

theorem lexLt_trans {a b c : Carrier × UnitInterval}
    (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  rcases hab with h1 | ⟨eq1, u1⟩
  · rcases hbc with h2 | ⟨eq2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (eq2 ▸ h1)
  · rcases hbc with h2 | ⟨eq2, u2⟩
    · exact Or.inl (eq1.symm ▸ h2)
    · exact Or.inr ⟨eq1.trans eq2, lt_trans u1 u2⟩

theorem lexLt_trichotomy (a b : Carrier × UnitInterval) :
    lexLt a b ∨ a = b ∨ lexLt b a := by
  rcases le_total a.1 b.1 with le1 | ge1
  · by_cases eq1 : a.1 = b.1
    · rcases le_total a.2.val b.2.val with le2 | ge2
      · by_cases eq2 : a.2.val = b.2.val
        · exact Or.inr (Or.inl (Prod.ext eq1 (Subtype.ext eq2)))
        · exact Or.inl (Or.inr ⟨eq1, ⟨le2, fun rev => eq2 (le_antisymm le2 rev)⟩⟩)
      · by_cases eq2 : b.2.val = a.2.val
        · exact Or.inr (Or.inl (Prod.ext eq1 (Subtype.ext eq2.symm)))
        · exact Or.inr (Or.inr (Or.inr ⟨eq1.symm, ⟨ge2, fun rev => eq2 (le_antisymm ge2 rev)⟩⟩))
    · exact Or.inl (Or.inl ⟨le1, fun rev => eq1 (le_antisymm le1 rev)⟩)
  · by_cases eq1 : b.1 = a.1
    · rcases le_total a.2.val b.2.val with le2 | ge2
      · by_cases eq2 : a.2.val = b.2.val
        · exact Or.inr (Or.inl (Prod.ext eq1.symm (Subtype.ext eq2)))
        · exact Or.inl (Or.inr ⟨eq1.symm, ⟨le2, fun rev => eq2 (le_antisymm le2 rev)⟩⟩)
      · by_cases eq2 : b.2.val = a.2.val
        · exact Or.inr (Or.inl (Prod.ext eq1.symm (Subtype.ext eq2.symm)))
        · exact Or.inr (Or.inr (Or.inr ⟨eq1, ⟨ge2, fun rev => eq2 (le_antisymm ge2 rev)⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨ge1, fun rev => eq1 (le_antisymm ge1 rev)⟩))

/-- Count of entries in `Fin (L + 1)` strictly below slot `i` in the
lexicographic order on `(s (table j).1, (table j).2)`. -/
@[expose] noncomputable def lexRankNat {α : Type u} {L : Nat} (s : α → Carrier)
    (table : Fin (L + 1) → α × UnitInterval) (i : Fin (L + 1)) : Nat := by
  classical
  exact ((List.finRange (L + 1)).filter fun j =>
    decide (lexLt (s (table j).1, (table j).2) (s (table i).1, (table i).2))).length

private theorem filter_length_lt_of_not_mem {β : Type} (l : List β) (p : β → Bool)
    {x : β} (mem : x ∈ l) (px : p x = false) :
    (l.filter p).length < l.length := by
  induction l with
  | nil => cases mem
  | cons head tail ih =>
      rw [List.filter_cons, List.length_cons]
      cases mem with
      | head _ =>
          rw [px]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.lt_succ_of_le (List.length_filter_le p tail)
      | tail _ htail =>
          cases hp : p head
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact Nat.lt_succ_of_le (Nat.le_of_lt (ih htail))
          · simp only [↓reduceIte, List.length_cons]
            exact Nat.succ_lt_succ (ih htail)

theorem lexRankNat_lt {α : Type u} {L : Nat} (s : α → Carrier)
    (table : Fin (L + 1) → α × UnitInterval) (i : Fin (L + 1)) :
    lexRankNat s table i < L + 1 := by
  classical
  unfold lexRankNat
  exact Nat.lt_of_lt_of_eq
    (filter_length_lt_of_not_mem (List.finRange (L + 1)) _ (List.mem_finRange i)
      (decide_eq_false (lexLt_irrefl _)))
    List.length_finRange

/-- Strict lexicographic rank of slot `i` among `L + 1` draws `(Y_j, U_j)`. -/
@[expose] noncomputable def lexRankAt {α : Type u} {L : Nat} (s : α → Carrier)
    (table : Fin (L + 1) → α × UnitInterval) (i : Fin (L + 1)) : Fin (L + 1) :=
  ⟨lexRankNat s table i, lexRankNat_lt s table i⟩

/-- Strict lexicographic rank of slot `0` against slots `1..L`:
`#{j ∈ 1..L | s(Y_j) < s(Y_0) ∨ (s(Y_j) = s(Y_0) ∧ U_j < U_0)}`. -/
@[expose] noncomputable def lexRank {α : Type u} {L : Nat} (s : α → Carrier)
    (table : Fin (L + 1) → α × UnitInterval) : Fin (L + 1) :=
  lexRankAt s table 0

private theorem count_filter_eq_of_perm {n : Nat} (σ : Perm n) (p : Fin n → Bool) :
    ((List.finRange n).filter (fun j => p (σ.inverse j))).length =
      ((List.finRange n).filter p).length := by
  have bijective : ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → l₂.Nodup →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.length = l₂.length := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ _ _ equiv
        cases l₂ with
        | nil => rfl
        | cons h _ => exact False.elim ((equiv h).mpr (List.mem_cons_self ..) |> fun m => nomatch m)
    | cons a t ih =>
        intro l₂ nd1 nd2 equiv
        have aIn2 : a ∈ l₂ := (equiv a).mp (List.mem_cons_self ..)
        have split2 : l₂.length = (l₂.erase a).length + 1 := by
          have := List.length_erase_of_mem aIn2
          have pos : 0 < l₂.length := List.length_pos_of_mem aIn2
          omega
        rw [List.length_cons, split2]
        apply congrArg (· + 1)
        apply ih (l₂.erase a) (List.nodup_cons.mp nd1).2 (nd2.erase a)
        intro x
        constructor
        · intro hx
          have xNeA : x ≠ a := fun eq => (List.nodup_cons.mp nd1).1 (eq ▸ hx)
          exact (List.mem_erase_of_ne xNeA).mpr ((equiv x).mp (List.mem_cons_of_mem a hx))
        · intro hx
          have xNeA : x ≠ a := ((List.Nodup.mem_erase_iff nd2).mp hx).1
          have xIn2 : x ∈ l₂ := List.mem_of_mem_erase hx
          rcases List.mem_cons.mp ((equiv x).mpr xIn2) with rfl | htail
          · exact False.elim (xNeA rfl)
          · exact htail
  have mapLen : (((List.finRange n).filter (fun j => p (σ.inverse j))).map σ.inverse).length =
      ((List.finRange n).filter (fun j => p (σ.inverse j))).length :=
    List.length_map ..
  rw [← mapLen]
  apply bijective
  · exact nodup_map (fun _ _ eq => σ.inverse_injective eq)
      (nodup_filter _ (Relation.List.finRange_nodup n))
  · exact nodup_filter _ (Relation.List.finRange_nodup n)
  · intro x
    constructor
    · intro hx
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp hj).2⟩
    · intro hx
      apply List.mem_map.mpr
      refine ⟨σ.forward x, ?_, σ.inverse_forward x⟩
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _, ?_⟩
      rw [σ.inverse_forward x]
      exact (List.mem_filter.mp hx).2

/-- `lexRankAt` is equivariant under permutations of the `L + 1` slots. -/
@[trust_claim] theorem lexRankAt_permute {α : Type u} {L : Nat} (s : α → Carrier)
    (σ : Perm (L + 1)) (table : Fin (L + 1) → α × UnitInterval) (i : Fin (L + 1)) :
    lexRankAt s (permute σ table) i = lexRankAt s table (σ.inverse i) := by
  classical
  apply Fin.ext
  exact count_filter_eq_of_perm σ fun j =>
    decide (lexLt (s (table j).1, (table j).2) (s (table (σ.inverse i)).1, (table (σ.inverse i)).2))

private theorem filter_length_lt_of_subset_strict {β : Type} (l : List β) (p q : β → Bool)
    (sub : ∀ x ∈ l, p x = true → q x = true)
    {w : β} (wMem : w ∈ l) (pw : p w = false) (qw : q w = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases wMem
  | cons head tail ih =>
      rw [List.filter_cons, List.filter_cons]
      have subTail : ∀ x ∈ tail, p x = true → q x = true := fun x hx => sub x (List.mem_cons_of_mem _ hx)
      cases wMem with
      | head _ =>
          rw [pw, qw]
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have leTail : (tail.filter p).length ≤ (tail.filter q).length := by
            clear ih pw qw sub
            induction tail with
            | nil => exact Nat.le_refl 0
            | cons h t iht =>
                rw [List.filter_cons, List.filter_cons]
                have st : ∀ x ∈ t, p x = true → q x = true := fun x hx => subTail x (List.mem_cons_of_mem _ hx)
                cases hp : p h
                · cases hq : q h
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact iht st
                  · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; exact Nat.le_succ_of_le (iht st)
                · rw [subTail h (List.mem_cons_self ..) hp]
                  simp only [↓reduceIte, List.length_cons]
                  exact Nat.succ_le_succ (iht st)
          exact Nat.lt_succ_of_le leTail
      | tail _ htail =>
          cases hp : p head
          · cases hq : q head
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih subTail htail
            · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
              exact Nat.lt_succ_of_le (Nat.le_of_lt (ih subTail htail))
          · rw [sub head (List.mem_cons_self ..) hp]
            simp only [↓reduceIte, List.length_cons]
            exact Nat.succ_lt_succ (ih subTail htail)

/-- Whenever all `L + 1` tie-breakers are pairwise distinct, `i ↦ lexRankAt s table i`
is strictly monotone in the lexicographic order, hence injective on `Fin (L + 1)`. -/
theorem lexRankAt_injective_of_distinct {α : Type u} {L : Nat} (s : α → Carrier)
    (table : Fin (L + 1) → α × UnitInterval)
    (distinct : ∀ i j : Fin (L + 1), i ≠ j → (table i).2 ≠ (table j).2)
    {i k : Fin (L + 1)} (eqRank : lexRankAt s table i = lexRankAt s table k) : i = k := by
  classical
  apply Classical.byContradiction
  intro neIK
  have pairNe : (s (table i).1, (table i).2) ≠ (s (table k).1, (table k).2) := fun eq =>
    distinct i k neIK (congrArg (Prod.snd : Carrier × UnitInterval → UnitInterval) eq)
  have rankValEq : lexRankNat s table i = lexRankNat s table k := congrArg Fin.val eqRank
  rcases lexLt_trichotomy (s (table i).1, (table i).2) (s (table k).1, (table k).2) with
    ltIK | eqIK | ltKI
  · have strict : lexRankNat s table i < lexRankNat s table k := by
      unfold lexRankNat
      refine filter_length_lt_of_subset_strict (List.finRange (L + 1)) _ _ ?_ (List.mem_finRange i)
        (decide_eq_false (lexLt_irrefl _)) (decide_eq_true ltIK)
      intro j _ hj
      exact decide_eq_true (lexLt_trans (of_decide_eq_true hj) ltIK)
    omega
  · exact pairNe eqIK
  · have strict : lexRankNat s table k < lexRankNat s table i := by
      unfold lexRankNat
      refine filter_length_lt_of_subset_strict (List.finRange (L + 1)) _ _ ?_ (List.mem_finRange k)
        (decide_eq_false (lexLt_irrefl _)) (decide_eq_true ltKI)
      intro j _ hj
      exact decide_eq_true (lexLt_trans (of_decide_eq_true hj) ltKI)
    omega

private theorem fin_surjective_of_injective {n : Nat} {f : Fin n → Fin n}
    (inj : ∀ i j, f i = f j → i = j) : ∀ r : Fin n, ∃ i : Fin n, f i = r := by
  have mappedNodup : ((List.finRange n).map f).Nodup :=
    nodup_map inj (Relation.List.finRange_nodup n)
  have mappedLen : ((List.finRange n).map f).length = n := by
    rw [List.length_map, List.length_finRange]
  intro r
  apply Classical.byContradiction
  intro notMem
  have notIn : r ∉ (List.finRange n).map f := by
    intro h
    rcases List.mem_map.mp h with ⟨i, _, hi⟩
    exact notMem ⟨i, hi⟩
  have ndCons : (r :: (List.finRange n).map f).Nodup := List.nodup_cons.mpr ⟨notIn, mappedNodup⟩
  have sub : ∀ x ∈ (r :: (List.finRange n).map f), x ∈ List.finRange n := fun x _ => List.mem_finRange x
  have lenBound : ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
        intro l₂ nd hsub
        have aIn : a ∈ l₂ := hsub a (List.mem_cons_self ..)
        have split : l₂.length = (l₂.erase a).length + 1 := by
          have := List.length_erase_of_mem aIn
          have pos : 0 < l₂.length := List.length_pos_of_mem aIn
          omega
        rw [List.length_cons, split]
        apply Nat.succ_le_succ
        apply ih (l₂.erase a) (List.nodup_cons.mp nd).2
        intro x hx
        have xNe : x ≠ a := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hx)
        exact (List.mem_erase_of_ne xNe).mpr (hsub x (List.mem_cons_of_mem a hx))
  have leN := lenBound _ (List.finRange n) ndCons sub
  rw [List.length_cons, mappedLen, List.length_finRange] at leN
  omega

/-- The transposition permutation swapping `0` and `i` in `Fin (L + 1)`. -/
@[expose] def swapZero {L : Nat} (i : Fin (L + 1)) : Perm (L + 1) where
  forward := fun k => if k = 0 then i else if k = i then 0 else k
  inverse := fun k => if k = 0 then i else if k = i then 0 else k
  inverse_forward := fun k => by
    by_cases h0 : k = 0
    · subst h0
      by_cases hi : (0 : Fin (L + 1)) = i
      · subst hi; simp
      · have : i ≠ 0 := fun h => hi h.symm
        simp [this]
    · by_cases hi : k = i
      · subst hi; simp [h0]
      · simp [h0, hi]
  forward_inverse := fun k => by
    by_cases h0 : k = 0
    · subst h0
      by_cases hi : (0 : Fin (L + 1)) = i
      · subst hi; simp
      · have : i ≠ 0 := fun h => hi h.symm
        simp [this]
    · by_cases hi : k = i
      · subst hi; simp [h0]
      · simp [h0, hi]

theorem swapZero_inverse_zero {L : Nat} (i : Fin (L + 1)) : (swapZero i).inverse 0 = i := by
  simp [swapZero]

/-- Measurability of the lexicographic comparison event between slots `j` and `i`. -/
theorem lexLt_slots_measurable {α : Type u} {Y : Space α} {L : Nat}
    {s : α → Carrier} (sMeas : MeasurableMap Y borel s) (j i : Fin (L + 1)) :
    (historySpace (Space.product Y unitBorel) (L + 1)).Measurable
      (fun table => lexLt (s (table j).1, (table j).2) (s (table i).1, (table i).2)) := by
  let H := historySpace (Space.product Y unitBorel) (L + 1)
  have coordJ : MeasurableMap H (Space.product Y unitBorel) (fun table => table j) :=
    Space.coordinate_measurable (fun _ => Space.product Y unitBorel) j
  have coordI : MeasurableMap H (Space.product Y unitBorel) (fun table => table i) :=
    Space.coordinate_measurable (fun _ => Space.product Y unitBorel) i
  have sJ : MeasurableMap H borel (fun table => s (table j).1) :=
    MeasurableMap.comp sMeas (MeasurableMap.comp (Space.first_measurable Y unitBorel) coordJ)
  have sI : MeasurableMap H borel (fun table => s (table i).1) :=
    MeasurableMap.comp sMeas (MeasurableMap.comp (Space.first_measurable Y unitBorel) coordI)
  have uJ : MeasurableMap H borel (fun table => (table j).2.val) :=
    MeasurableMap.comp unitInclusion_measurable
      (MeasurableMap.comp (Space.second_measurable Y unitBorel) coordJ)
  have uI : MeasurableMap H borel (fun table => (table i).2.val) :=
    MeasurableMap.comp unitInclusion_measurable
      (MeasurableMap.comp (Space.second_measurable Y unitBorel) coordI)
  have eqScore : H.Measurable (fun table => s (table j).1 = s (table i).1) := by
    have eqSet : (fun table : Fin (L + 1) → α × UnitInterval => s (table j).1 = s (table i).1) =
        Set.inter (fun table : Fin (L + 1) → α × UnitInterval => le (s (table j).1) (s (table i).1))
          (fun table : Fin (L + 1) → α × UnitInterval => le (s (table i).1) (s (table j).1)) :=
      Set.ext fun table => ⟨fun h => ⟨by dsimp only; rw [h]; exact le_refl _,
          by dsimp only; rw [h]; exact le_refl _⟩,
        fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
    rw [eqSet]
    exact H.inter (measurable_le sJ sI) (measurable_le sI sJ)
  exact H.union (measurable_lt sJ sI) (H.inter eqScore (measurable_lt uJ uI))

/-- Measurability of `lexRankAt s · i` into discrete `Fin (L + 1)`. -/
@[trust_claim] theorem lexRankAt_measurable {α : Type u} {Y : Space α} {L : Nat}
    {s : α → Carrier} (sMeas : MeasurableMap Y borel s) (i : Fin (L + 1)) :
    MeasurableMap (historySpace (Space.product Y unitBorel) (L + 1))
      (Space.discrete (Fin (L + 1))) (fun table => lexRankAt s table i) := by
  classical
  let H := historySpace (Space.product Y unitBorel) (L + 1)
  have indicatorMeas : ∀ j : Fin (L + 1),
      ENNRealMeasurable H (fun table =>
        if lexLt (s (table j).1, (table j).2) (s (table i).1, (table i).2) then ENNReal.one else ENNReal.zero) := by
    intro j
    have eqInd : (fun table : Fin (L + 1) → α × UnitInterval =>
        if lexLt (s (table j).1, (table j).2) (s (table i).1, (table i).2) then ENNReal.one else ENNReal.zero) =
        ennrealIndicator (fun table : Fin (L + 1) → α × UnitInterval =>
            lexLt (s (table j).1, (table j).2) (s (table i).1, (table i).2))
          (fun _ => ENNReal.one) := funext fun _ => rfl
    rw [eqInd]
    exact ENNRealMeasurable.indicator (lexLt_slots_measurable sMeas j i)
      (ENNRealMeasurable.constant H ENNReal.one)
  have countNatMeas : ∀ (l : List (Fin (L + 1))),
      ENNRealMeasurable H (fun table =>
        ENNReal.natural (l.filter fun j =>
          decide (lexLt (s (table j).1, (table j).2) (s (table i).1, (table i).2))).length) := by
    intro l
    induction l with
    | nil =>
        have eqZ : (fun table : Fin (L + 1) → α × UnitInterval =>
              ENNReal.natural ((List.filter (fun j =>
                decide (lexLt (s (table j).1, (table j).2) (s (table i).1, (table i).2))) []).length)) =
            fun _ => ENNReal.natural 0 := funext fun _ => rfl
        rw [eqZ]
        exact ENNRealMeasurable.constant H _
    | cons j tail ih =>
        have eqAdd : (fun table : Fin (L + 1) → α × UnitInterval => ENNReal.natural
              (((j :: tail).filter fun k =>
                decide (lexLt (s (table k).1, (table k).2) (s (table i).1, (table i).2))).length)) =
            fun table : Fin (L + 1) → α × UnitInterval => ENNReal.add
              (if lexLt (s (table j).1, (table j).2) (s (table i).1, (table i).2) then ENNReal.one else ENNReal.zero)
              (ENNReal.natural ((tail.filter fun k =>
                decide (lexLt (s (table k).1, (table k).2) (s (table i).1, (table i).2))).length)) := by
          funext table
          rw [List.filter_cons]
          by_cases hj : lexLt (s (table j).1, (table j).2) (s (table i).1, (table i).2)
          · rw [decide_eq_true hj, ite_eq_left hj]
            simp only [↓reduceIte, List.length_cons, ennreal_natural_succ, ENNReal.add_comm]
          · rw [decide_eq_false hj, ite_eq_right hj]
            simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.zero_add]
        rw [eqAdd]
        exact (indicatorMeas j).add ih
  have rankFiberMeas : ∀ r : Fin (L + 1), H.Measurable (fun table => lexRankAt s table i = r) := by
    intro r
    have eqSet : (fun table : Fin (L + 1) → α × UnitInterval => lexRankAt s table i = r) =
        fun table : Fin (L + 1) → α × UnitInterval =>
          ENNReal.natural (lexRankNat s table i) = ENNReal.natural r.val := by
      apply Set.ext
      intro table
      constructor
      · intro eq; rw [← eq]; rfl
      · intro eq
        apply Fin.ext
        exact ennreal_natural_injective eq
    rw [eqSet]
    exact (countNatMeas (List.finRange (L + 1))).eq_set (ENNRealMeasurable.constant H (ENNReal.natural r.val))
  intro S _
  have unionEq : Set.preimage (fun table => lexRankAt s table i) S =
      Set.iUnion (fun k : Nat =>
        if h : k < L + 1 then
          if S ⟨k, h⟩ then (fun table => lexRankAt s table i = ⟨k, h⟩) else Set.empty
        else Set.empty) := by
    apply Set.ext
    intro table
    constructor
    · intro hS
      refine ⟨(lexRankAt s table i).val, ?_⟩
      dsimp only
      have hS' : S ⟨(lexRankAt s table i).val, (lexRankAt s table i).isLt⟩ := hS
      rw [dite_eq_left (lexRankAt s table i).isLt, ite_eq_left hS']
    · rintro ⟨k, hk⟩
      by_cases hlt : k < L + 1
      · rw [dite_eq_left hlt] at hk
        by_cases hS : S ⟨k, hlt⟩
        · rw [ite_eq_left hS] at hk
          change S (lexRankAt s table i)
          rw [hk]
          exact hS
        · rw [ite_eq_right hS] at hk
          exact False.elim hk
      · rw [dite_eq_right hlt] at hk
        exact False.elim hk
  rw [unionEq]
  apply H.iUnion
  intro k
  by_cases hlt : k < L + 1
  · rw [dite_eq_left hlt]
    by_cases hS : S ⟨k, hlt⟩
    · rw [ite_eq_left hS]; exact rankFiberMeas ⟨k, hlt⟩
    · rw [ite_eq_right hS]; exact H.empty
  · rw [dite_eq_right hlt]; exact H.empty

/-- Measurability of `lexRank s` into discrete `Fin (L + 1)`. -/
@[trust_claim] theorem lexRank_measurable {α : Type u} {Y : Space α} {L : Nat}
    {s : α → Carrier} (sMeas : MeasurableMap Y borel s) :
    MeasurableMap (historySpace (Space.product Y unitBorel) (L + 1))
      (Space.discrete (Fin (L + 1))) (lexRank s) :=
  lexRankAt_measurable sMeas 0

private theorem uniform01_diagonal_null :
    (Measure.prod uniform01 uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite))
      (fun pair : UnitInterval × UnitInterval => pair.1 = pair.2) = ENNReal.zero := by
  have diagMeas : (Space.product unitBorel unitBorel).Measurable
      (fun pair : UnitInterval × UnitInterval => pair.1 = pair.2) := by
    have eqSet : (fun pair : UnitInterval × UnitInterval => pair.1 = pair.2) =
        Set.inter
          (fun pair : UnitInterval × UnitInterval => le pair.1.val pair.2.val)
          (fun pair : UnitInterval × UnitInterval => le pair.2.val pair.1.val) :=
      Set.ext fun pair => ⟨fun h => ⟨by dsimp only; rw [h]; exact le_refl _,
          by dsimp only; rw [h]; exact le_refl _⟩,
        fun ⟨h1, h2⟩ => Subtype.ext (le_antisymm h1 h2)⟩
    rw [eqSet]
    have f1 : MeasurableMap (Space.product unitBorel unitBorel) borel (fun pair => pair.1.val) :=
      MeasurableMap.comp unitInclusion_measurable (Space.first_measurable unitBorel unitBorel)
    have f2 : MeasurableMap (Space.product unitBorel unitBorel) borel (fun pair => pair.2.val) :=
      MeasurableMap.comp unitInclusion_measurable (Space.second_measurable unitBorel unitBorel)
    exact (Space.product unitBorel unitBorel).inter (measurable_le f1 f2) (measurable_le f2 f1)
  rw [Measure.prod_apply uniform01 uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) diagMeas]
  have zeroSlice : (fun u : UnitInterval =>
      uniform01 (Set.preimage (fun v => (u, v)) (fun pair => pair.1 = pair.2))) =
      fun _ => ENNReal.zero := by
    funext u
    have eqSing : Set.preimage (fun v : UnitInterval => (u, v)) (fun pair => pair.1 = pair.2) =
        Set.singleton u := Set.ext fun v => ⟨fun h => h.symm, fun h => h.symm⟩
    rw [eqSing, uniform01_singleton u]
  rw [zeroSlice, lintegral_zero]

private theorem power_isProbability {α : Type u} {Y : Space α}
    {base : Measure Y} (hBase : Measure.IsProbability base) :
    ∀ n : Nat, Measure.IsProbability (power base (Measure.SFinite.ofFinite hBase.to_finite) n)
  | 0 => Measure.IsProbability.dirac _ empty
  | n + 1 => by
      rw [power_succ]
      exact (prod_isProbability (power_isProbability hBase n) hBase).map _ _

private theorem pair_tie_null {α : Type u} {Y : Space α} {μ : Measure Y}
    (hμ : Measure.IsProbability μ) {L : Nat} {i j : Fin (L + 1)} (neIJ : i ≠ j) :
    let aug := Measure.prod μ uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)
    let augProb := prod_isProbability hμ uniform01_isProbability
    (power aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1))
      (fun table => (table i).2 = (table j).2) = ENNReal.zero := by
  intro aug augProb
  let H := historySpace (Space.product Y unitBorel) (L + 1)
  have diagMeas : (Space.product unitBorel unitBorel).Measurable
      (fun pair : UnitInterval × UnitInterval => pair.1 = pair.2) := by
    have eqSet : (fun pair : UnitInterval × UnitInterval => pair.1 = pair.2) =
        Set.inter (fun pair : UnitInterval × UnitInterval => le pair.1.val pair.2.val)
          (fun pair : UnitInterval × UnitInterval => le pair.2.val pair.1.val) :=
      Set.ext fun pair => ⟨fun h => ⟨by dsimp only; rw [h]; exact le_refl _,
          by dsimp only; rw [h]; exact le_refl _⟩,
        fun ⟨h1, h2⟩ => Subtype.ext (le_antisymm h1 h2)⟩
    rw [eqSet]
    have f1 : MeasurableMap (Space.product unitBorel unitBorel) borel (fun pair => pair.1.val) :=
      MeasurableMap.comp unitInclusion_measurable (Space.first_measurable unitBorel unitBorel)
    have f2 : MeasurableMap (Space.product unitBorel unitBorel) borel (fun pair => pair.2.val) :=
      MeasurableMap.comp unitInclusion_measurable (Space.second_measurable unitBorel unitBorel)
    exact (Space.product unitBorel unitBorel).inter (measurable_le f1 f2) (measurable_le f2 f1)
  let projIJ : (Fin (L + 1) → α × UnitInterval) → UnitInterval × UnitInterval :=
    fun table => ((table i).2, (table j).2)
  have projIJMeas : MeasurableMap (Space.pi fun _ : Fin (L + 1) => Space.product Y unitBorel)
      (Space.product unitBorel unitBorel) projIJ :=
    Space.pair_measurable
      (MeasurableMap.comp (Space.second_measurable Y unitBorel)
        (Space.coordinate_measurable (fun _ => Space.product Y unitBorel) i))
      (MeasurableMap.comp (Space.second_measurable Y unitBorel)
        (Space.coordinate_measurable (fun _ => Space.product Y unitBorel) j))
  have marginalU : aug.map Prod.snd (Space.second_measurable Y unitBorel) = uniform01 := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply aug Prod.snd (Space.second_measurable Y unitBorel) hB,
      Measure.prod_apply μ uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)
        (Space.second_measurable Y unitBorel hB)]
    change lintegral μ (fun _ => uniform01 B) = uniform01 B
    rw [lintegral_const, hμ.univ_eq_one, ENNReal.mul_one]
  have pushPair : (power aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1)).map projIJ projIJMeas =
      Measure.prod uniform01 uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) := by
    have eqFin := power_eq_finProduct aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1)
    let fam : Fin (L + 1) → Kernel (Space.discrete Unit) (Space.product Y unitBorel) :=
      fun _ => Kernel.const (Space.discrete Unit) aug
    let famFin : ∀ lane, Kernel.IsSFinite (fam lane) :=
      fun _ => Kernel.IsSFinite.const _ (Measure.SFinite.ofFinite augProb.to_finite)
    have splitI := Kernel.finProduct_split L fam famFin i ()
    cases L with
    | zero =>
        have hi : i = 0 := Fin.ext (by omega)
        have hj : j = 0 := Fin.ext (by omega)
        exact False.elim (neIJ (hi.trans hj.symm))
    | succ M =>
        let j' : Fin (M + 1) := unskip i j neIJ.symm
        have jEq : Kernel.laneSkip i j' = j := skip_unskip i j neIJ.symm
        let restFam : Fin (M + 1) → Kernel (Space.discrete Unit) (Space.product Y unitBorel) :=
          fun pos => fam (Kernel.laneSkip i pos)
        let restFamFin : ∀ pos, Kernel.IsSFinite (restFam pos) := fun pos => famFin (Kernel.laneSkip i pos)
        have splitJ := Kernel.finProduct_split M restFam restFamFin j' ()
        let projRestJ : (Fin (M + 1) → α × UnitInterval) → UnitInterval := fun rest => (rest j').2
        have projRestJMeas : MeasurableMap (Space.pi fun _ : Fin (M + 1) => Space.product Y unitBorel)
            unitBorel projRestJ :=
          MeasurableMap.comp (Space.second_measurable Y unitBorel)
            (Space.coordinate_measurable (fun _ => Space.product Y unitBorel) j')
        have restProjEq : (Kernel.finProduct (M + 1) restFam restFamFin ()).map projRestJ projRestJMeas =
            uniform01 := by
          have factor : projRestJ = fun rest => (Kernel.laneSplit j' rest).1.2 := funext fun _ => rfl
          have headSnd : MeasurableMap
              (Space.product (Space.product Y unitBorel) (Space.pi fun _ : Fin M => Space.product Y unitBorel))
              unitBorel (fun pair => pair.1.2) :=
            MeasurableMap.comp (Space.second_measurable Y unitBorel) (Space.first_measurable _ _)
          rw [Measure.map_congr_function _ projRestJMeas
              (MeasurableMap.comp headSnd (Kernel.laneSplit_measurable j')) factor,
            ← Measure.map_comp _ _ _ (Kernel.laneSplit_measurable j') headSnd,
            splitJ]
          apply Measure.ext
          intro B hB
          rw [Measure.map_apply _ _ _ hB, Measure.prod_apply _ _ _ (headSnd hB)]
          have restProb : Measure.IsProbability
              (Kernel.finProduct M (fun p => restFam (Kernel.laneSkip j' p))
                (fun p => restFamFin (Kernel.laneSkip j' p)) ()) := by
            have eqPow : Kernel.finProduct M (fun p => restFam (Kernel.laneSkip j' p))
                (fun p => restFamFin (Kernel.laneSkip j' p)) () =
                power aug (Measure.SFinite.ofFinite augProb.to_finite) M :=
              (power_eq_finProduct aug (Measure.SFinite.ofFinite augProb.to_finite) M).symm
            rw [eqPow]
            exact power_isProbability augProb M
          have sliceEq : (fun a : α × UnitInterval =>
              (Kernel.finProduct M (fun p => restFam (Kernel.laneSkip j' p))
                (fun p => restFamFin (Kernel.laneSkip j' p)) ())
                (Set.preimage (fun b => (a, b)) (Set.preimage (fun pair => pair.1.2) B))) =
              ennrealIndicator (Set.preimage Prod.snd B) (fun _ => ENNReal.one) := by
            funext a
            classical
            by_cases ha : B a.2
            · rw [ennrealIndicator_of_mem (region := Set.preimage Prod.snd B) ha]
              have preU : Set.preimage (fun b : Fin M → α × UnitInterval => (a, b))
                  (Set.preimage (fun pair => pair.1.2) B) = Set.univ :=
                Set.ext fun _ => ⟨fun _ => True.intro, fun _ => ha⟩
              rw [preU, restProb.univ_eq_one]
            · rw [ennrealIndicator_of_not_mem (region := Set.preimage Prod.snd B) ha]
              have preE : Set.preimage (fun b : Fin M → α × UnitInterval => (a, b))
                  (Set.preimage (fun pair => pair.1.2) B) = Set.empty :=
                Set.ext fun _ => ⟨fun h => ha h, False.elim⟩
              rw [preE, Measure.empty_apply]
          rw [sliceEq]
          change lintegral aug (ennrealIndicator (Set.preimage Prod.snd B) (fun _ => ENNReal.one)) = uniform01 B
          rw [lintegral_indicator aug _ (Space.second_measurable Y unitBorel hB),
            lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul,
            ← Measure.map_apply aug Prod.snd (Space.second_measurable Y unitBorel) hB, marginalU]
        have factorIJ : projIJ = fun table =>
            ((Kernel.laneSplit i table).1.2, projRestJ (Kernel.laneSplit i table).2) := by
          funext table
          show ((table i).2, (table j).2) = ((table i).2, (table (Kernel.laneSkip i j')).2)
          rw [jEq]
        have eqFin' : power aug (Measure.SFinite.ofFinite augProb.to_finite) (M + 1 + 1) =
            Kernel.finProduct (M + 1 + 1) fam famFin () :=
          eqFin.trans (Kernel.finProduct_congr_at (M + 1 + 1) _ _ fam famFin () () (fun _ => rfl))
        have mapPower :
            (power aug (Measure.SFinite.ofFinite augProb.to_finite) (M + 1 + 1)).map projIJ projIJMeas =
              (Kernel.finProduct (M + 1 + 1) fam famFin ()).map projIJ projIJMeas :=
          congrArg (fun m : Measure (Space.pi fun _ : Fin (M + 1 + 1) => Space.product Y unitBorel) =>
            m.map projIJ projIJMeas) eqFin'
        have eqCongr :
            (Kernel.finProduct (M + 1 + 1) fam famFin ()).map projIJ projIJMeas =
              (Kernel.finProduct (M + 1 + 1) fam famFin ()).map
                (fun table => ((Kernel.laneSplit i table).1.2, projRestJ (Kernel.laneSplit i table).2))
                (MeasurableMap.comp (Space.product_map (Space.second_measurable Y unitBorel) projRestJMeas)
                  (Kernel.laneSplit_measurable i)) :=
          Measure.map_congr_function (Kernel.finProduct (M + 1 + 1) fam famFin ())
            (fun {set} => projIJMeas)
            (MeasurableMap.comp (Space.product_map (Space.second_measurable Y unitBorel) projRestJMeas)
              (Kernel.laneSplit_measurable i)) factorIJ
        rw [mapPower, eqCongr,
          ← Measure.map_comp _ _ _ (Kernel.laneSplit_measurable i)
            (Space.product_map (Space.second_measurable Y unitBorel) projRestJMeas),
          splitI]
        change (Measure.prod aug (Kernel.finProduct (M + 1) restFam restFamFin ())
            ((Kernel.IsSFinite.finProduct (M + 1) restFam restFamFin).measure ())).map
            (fun value => (value.1.2, projRestJ value.2))
            (Space.product_map (Space.second_measurable Y unitBorel) projRestJMeas) = _
        rw [Measure.prod_map aug (Kernel.finProduct (M + 1) restFam restFamFin ())
            ((Kernel.IsSFinite.finProduct (M + 1) restFam restFamFin).measure ())
            Prod.snd projRestJ (Space.second_measurable Y unitBorel) projRestJMeas,
          marginalU]
        exact Measure.prod_congr_right uniform01 _
          (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) restProjEq
  have preEq : Set.preimage projIJ (fun pair => pair.1 = pair.2) =
      fun table => (table i).2 = (table j).2 := rfl
  have hMap := Measure.map_apply
    (power aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1)) projIJ projIJMeas diagMeas
  rw [← preEq]
  exact hMap.symm.trans ((congrArg (fun m : Measure _ => m (fun pair => pair.1 = pair.2)) pushPair).trans
    uniform01_diagonal_null)

/-- Under `(L + 1)` i.i.d. draws from `μ ⊗ Uniform[0, 1]`, the tie-breakers
`U_0, ..., U_L` are pairwise distinct almost surely. -/
@[trust_claim] theorem distinct_tieBreakers_ae {α : Type u} {Y : Space α} {μ : Measure Y}
    (hμ : Measure.IsProbability μ) (L : Nat) :
    let aug := Measure.prod μ uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)
    let augProb := prod_isProbability hμ uniform01_isProbability
    (power aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1)).AE
      (fun table => ∀ i j : Fin (L + 1), i ≠ j → (table i).2 ≠ (table j).2) := by
  intro aug augProb
  let P := power aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1)
  have finNull : ∀ (pairs : List (Fin (L + 1) × Fin (L + 1))),
      (∀ p ∈ pairs, p.1 ≠ p.2) →
      P.NullSet (fun table => ∃ p ∈ pairs, (table p.1).2 = (table p.2).2) := by
    intro pairs
    induction pairs with
    | nil =>
        intro _
        exact P.null_empty.mono fun _ ⟨_, hMem, _⟩ => nomatch hMem
    | cons head tail ih =>
        intro hne
        have headNull : P.NullSet (fun table => (table head.1).2 = (table head.2).2) :=
          pair_tie_null hμ (hne head (List.mem_cons_self ..))
        have tailNull := ih fun p hp => hne p (List.mem_cons_of_mem _ hp)
        exact (Measure.NullSet.union headNull tailNull).mono fun table ⟨p, hp, hEq⟩ => by
          cases hp with
          | head _ => exact Or.inl hEq
          | tail _ htail => exact Or.inr ⟨p, htail, hEq⟩
  let allPairs : List (Fin (L + 1) × Fin (L + 1)) :=
    ((List.finRange (L + 1)).flatMap fun i => (List.finRange (L + 1)).map fun j => (i, j)).filter
      fun p => decide (p.1 ≠ p.2)
  have allNe : ∀ p ∈ allPairs, p.1 ≠ p.2 := fun p hp =>
    of_decide_eq_true (List.mem_filter.mp hp).2
  apply (finNull allPairs allNe).mono
  intro table notDistinct
  have existsTie : ∃ i j : Fin (L + 1), i ≠ j ∧ (table i).2 = (table j).2 := by
    apply Classical.byContradiction
    intro noTie
    apply notDistinct
    intro i j hij hEq
    exact noTie ⟨i, j, hij, hEq⟩
  rcases existsTie with ⟨i, j, hij, hEq⟩
  refine ⟨(i, j), ?_, hEq⟩
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true hij⟩
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

private theorem measure_listSum_disjoint {α : Type u} {space : Space α}
    (μ : Measure space) :
    ∀ (sets : List (Set α)),
      (∀ s ∈ sets, space.Measurable s) →
      sets.Pairwise (fun a b => ∀ x, a x → ¬ b x) →
      μ (fun x => ∃ s ∈ sets, s x) = ENNReal.additiveLaws.listSum (sets.map μ)
  | [], _, _ => by
      have eqE : (fun x : α => ∃ s ∈ ([] : List (Set α)), s x) = Set.empty :=
        Set.ext fun _ => ⟨(fun ⟨_, h, _⟩ => nomatch h), False.elim⟩
      rw [eqE, Measure.empty_apply]
      rfl
  | head :: tail, meas, pw => by
      have headMeas : space.Measurable head := meas head (List.mem_cons_self ..)
      have tailMeasAll : ∀ s ∈ tail, space.Measurable s := fun s hs => meas s (List.mem_cons_of_mem _ hs)
      have tailUnionMeas : space.Measurable (fun x => ∃ s ∈ tail, s x) := by
        clear pw meas headMeas
        induction tail with
        | nil =>
            have eqE : (fun x : α => ∃ s ∈ ([] : List (Set α)), s x) = Set.empty :=
              Set.ext fun _ => ⟨(fun ⟨_, h, _⟩ => nomatch h), False.elim⟩
            rw [eqE]; exact space.empty
        | cons a t iht =>
            have eqU : (fun x : α => ∃ s ∈ a :: t, s x) = Set.union a (fun x => ∃ s ∈ t, s x) :=
              Set.ext fun x => ⟨fun ⟨s, hs, hx⟩ => by
                  cases hs with
                  | head _ => exact Or.inl hx
                  | tail _ ht => exact Or.inr ⟨s, ht, hx⟩,
                fun h => by
                  rcases h with ha | ⟨s, hs, hx⟩
                  · exact ⟨a, List.mem_cons_self .., ha⟩
                  · exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩⟩
            rw [eqU]
            exact space.union (tailMeasAll a (List.mem_cons_self ..))
              (iht fun s hs => tailMeasAll s (List.mem_cons_of_mem _ hs))
      have eqU : (fun x : α => ∃ s ∈ head :: tail, s x) = Set.union head (fun x => ∃ s ∈ tail, s x) :=
        Set.ext fun x => ⟨fun ⟨s, hs, hx⟩ => by
            cases hs with
            | head _ => exact Or.inl hx
            | tail _ ht => exact Or.inr ⟨s, ht, hx⟩,
          fun h => by
            rcases h with ha | ⟨s, hs, hx⟩
            · exact ⟨head, List.mem_cons_self .., ha⟩
            · exact ⟨s, List.mem_cons_of_mem _ hs, hx⟩⟩
      have disj : Set.Disjoint head (fun x => ∃ s ∈ tail, s x) := by
        intro x hxH ⟨s, hsT, hxS⟩
        exact (List.pairwise_cons.mp pw).1 s hsT x hxH hxS
      rw [eqU, Measure.union_disjoint μ headMeas tailUnionMeas disj,
        measure_listSum_disjoint μ tail tailMeasAll (List.pairwise_cons.mp pw).2]
      rfl

/-- Exact finite-sample uniformity of lexicographically tie-broken ranks:
for ANY probability measure `μ` (continuous, discrete, or mixed), ANY measurable
score `s : Y → ℝ`, and ANY `L : Nat`, drawing `L + 1` i.i.d. pairs
`(Y_j, U_j) ~ μ ⊗ Uniform[0, 1]` yields exact rank distribution
`discreteUniform (L + 1)`. -/
@[trust_claim] theorem lexRank_uniform {α : Type u} {Y : Space α}
    {μ : Measure Y} (hμ : Measure.IsProbability μ)
    {s : α → Carrier} (sMeas : MeasurableMap Y borel s) (L : Nat) :
    let aug := Measure.prod μ uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)
    let augProb := prod_isProbability hμ uniform01_isProbability
    (power aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1)).map
        (lexRank s) (lexRank_measurable sMeas) =
      discreteUniform (L + 1) := by
  intro aug augProb
  let P := power aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1)
  have PProb : Measure.IsProbability P := power_isProbability augProb (L + 1)
  let rankLaw := P.map (lexRank s) (lexRank_measurable sMeas)
  have singletonMass : ∀ r : Fin (L + 1),
      rankLaw (fun other => other = r) =
        ENNReal.finite (NNReal.div NNReal.one
          (NNReal.additiveLaws.listSum ((List.finRange (L + 1)).map (fun _ => NNReal.one)))) := by
    intro r
    let E : Fin (L + 1) → Set (Fin (L + 1) → α × UnitInterval) :=
      fun i table => lexRankAt s table i = r
    have EMeas : ∀ i, (historySpace (Space.product Y unitBorel) (L + 1)).Measurable (E i) := fun i =>
      lexRankAt_measurable sMeas i (Space.discrete_measurable (fun other => other = r))
    have allEqual : ∀ i : Fin (L + 1), P (E i) = P (E 0) := by
      intro i
      have permEq : P.map (permute (swapZero i)) (permute_measurable _ (swapZero i)) = P :=
        power_permute aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1) (swapZero i)
      have preEq : Set.preimage (permute (swapZero i)) (E 0) = E i := by
        apply Set.ext
        intro table
        change lexRankAt s (permute (swapZero i) table) 0 = r ↔ lexRankAt s table i = r
        rw [lexRankAt_permute, swapZero_inverse_zero]
      calc
        P (E i) = P (Set.preimage (permute (swapZero i)) (E 0)) := by rw [preEq]
        _ = (P.map (permute (swapZero i)) (permute_measurable _ (swapZero i))) (E 0) :=
            (Measure.map_apply P (permute (swapZero i)) (permute_measurable _ (swapZero i)) (EMeas 0)).symm
        _ = P (E 0) := by rw [permEq]
    let D : Set (Fin (L + 1) → α × UnitInterval) :=
      fun table => ∀ i j : Fin (L + 1), i ≠ j → (table i).2 ≠ (table j).2
    have DNull : P (Set.complement D) = ENNReal.zero := distinct_tieBreakers_ae hμ L
    have DMeas : (historySpace (Space.product Y unitBorel) (L + 1)).Measurable D := by
      let H := historySpace (Space.product Y unitBorel) (L + 1)
      have eqPair : ∀ i j : Fin (L + 1), H.Measurable (fun table => (table i).2 ≠ (table j).2) := by
        intro i j
        have uI : MeasurableMap H borel (fun table => (table i).2.val) :=
          MeasurableMap.comp unitInclusion_measurable
            (MeasurableMap.comp (Space.second_measurable Y unitBorel)
              (Space.coordinate_measurable (fun _ => Space.product Y unitBorel) i))
        have uJ : MeasurableMap H borel (fun table => (table j).2.val) :=
          MeasurableMap.comp unitInclusion_measurable
            (MeasurableMap.comp (Space.second_measurable Y unitBorel)
              (Space.coordinate_measurable (fun _ => Space.product Y unitBorel) j))
        have eqSet : (fun table : Fin (L + 1) → α × UnitInterval => (table i).2 = (table j).2) =
            Set.inter (fun table : Fin (L + 1) → α × UnitInterval => le (table i).2.val (table j).2.val)
              (fun table : Fin (L + 1) → α × UnitInterval => le (table j).2.val (table i).2.val) :=
          Set.ext fun table => ⟨fun h => ⟨by dsimp only; rw [h]; exact le_refl _,
              by dsimp only; rw [h]; exact le_refl _⟩,
            fun ⟨h1, h2⟩ => Subtype.ext (le_antisymm h1 h2)⟩
        have measEq : H.Measurable (fun table => (table i).2 = (table j).2) := by
          rw [eqSet]; exact H.inter (measurable_le uI uJ) (measurable_le uJ uI)
        exact H.complement measEq
      have DAsIInter : D = Set.complement (Set.iUnion fun k : Nat =>
          if h1 : k < (L + 1) * (L + 1) then
            let i : Fin (L + 1) := ⟨k / (L + 1), Nat.div_lt_of_lt_mul h1⟩
            let j : Fin (L + 1) := ⟨k % (L + 1), Nat.mod_lt k (Nat.succ_pos L)⟩
            if i ≠ j then Set.complement (fun table => (table i).2 ≠ (table j).2) else Set.empty
          else Set.empty) := by
        apply Set.ext
        intro table
        constructor
        · intro hD ⟨k, hk⟩
          dsimp only at hk
          by_cases h1 : k < (L + 1) * (L + 1)
          · rw [dite_eq_left h1] at hk
            let i : Fin (L + 1) := ⟨k / (L + 1), Nat.div_lt_of_lt_mul h1⟩
            let j : Fin (L + 1) := ⟨k % (L + 1), Nat.mod_lt k (Nat.succ_pos L)⟩
            by_cases hij : i ≠ j
            · rw [ite_eq_left hij] at hk
              exact hk (hD i j hij)
            · rw [ite_eq_right hij] at hk
              exact hk
          · rw [dite_eq_right h1] at hk
            exact hk
        · intro hNot i j hij hEq
          apply hNot
          let k := (L + 1) * i.val + j.val
          have hkLt : k < (L + 1) * (L + 1) := by
            have step1 : k < (L + 1) * (i.val + 1) := by
              rw [Nat.mul_succ]
              exact Nat.add_lt_add_left j.isLt ((L + 1) * i.val)
            exact Nat.lt_of_lt_of_le step1 (Nat.mul_le_mul_left (L + 1) i.isLt)
          refine ⟨k, ?_⟩
          dsimp only
          rw [dite_eq_left hkLt]
          have divEq : k / (L + 1) = i.val := by
            have h1 : ((L + 1) * i.val + j.val) / (L + 1) = i.val + j.val / (L + 1) :=
              Nat.mul_add_div (Nat.succ_pos L) i.val j.val
            have h2 : j.val / (L + 1) = 0 := Nat.div_eq_of_lt j.isLt
            exact h1.trans (by rw [h2, Nat.add_zero])
          have modEq : k % (L + 1) = j.val := by
            show ((L + 1) * i.val + j.val) % (L + 1) = j.val
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have iEq : (⟨k / (L + 1), Nat.div_lt_of_lt_mul hkLt⟩ : Fin (L + 1)) = i := Fin.ext divEq
          have jEq : (⟨k % (L + 1), Nat.mod_lt k (Nat.succ_pos L)⟩ : Fin (L + 1)) = j := Fin.ext modEq
          have hij' : (⟨k / (L + 1), Nat.div_lt_of_lt_mul hkLt⟩ : Fin (L + 1)) ≠
              ⟨k % (L + 1), Nat.mod_lt k (Nat.succ_pos L)⟩ := by
            rw [iEq, jEq]; exact hij
          rw [ite_eq_left hij']
          intro neq
          rw [iEq, jEq] at neq
          exact neq hEq
      rw [DAsIInter]
      apply H.complement
      apply H.iUnion
      intro k
      by_cases h1 : k < (L + 1) * (L + 1)
      · rw [dite_eq_left h1]
        by_cases hij : (⟨k / (L + 1), Nat.div_lt_of_lt_mul h1⟩ : Fin (L + 1)) ≠
            ⟨k % (L + 1), Nat.mod_lt k (Nat.succ_pos L)⟩
        · rw [ite_eq_left hij]; exact H.complement (eqPair _ _)
        · rw [ite_eq_right hij]; exact H.empty
      · rw [dite_eq_right h1]; exact H.empty
    let ED : Fin (L + 1) → Set (Fin (L + 1) → α × UnitInterval) :=
      fun i => Set.inter (E i) D
    have EDMeas : ∀ i, (historySpace (Space.product Y unitBorel) (L + 1)).Measurable (ED i) :=
      fun i => (historySpace _ _).inter (EMeas i) DMeas
    have EDEqE : ∀ i, P (ED i) = P (E i) := by
      intro i
      calc
        P (ED i) = (P.restrict D) (E i) := (P.restrict_apply D (EMeas i)).symm
        _ = P (E i) := by rw [P.restrict_eq_self_of_complement_null DNull]
    have pairwiseDisj : ((List.finRange (L + 1)).map ED).Pairwise (fun a b => ∀ x, a x → ¬ b x) := by
      apply List.pairwise_map.mpr
      apply (Relation.List.finRange_nodup (L + 1)).imp
      intro i j neIJ table ⟨hEi, hD⟩ ⟨hEj, _⟩
      exact neIJ (lexRankAt_injective_of_distinct s table hD (hEi.trans hEj.symm))
    have unionEqD : (fun table => ∃ A ∈ (List.finRange (L + 1)).map ED, A table) = D := by
      apply Set.ext
      intro table
      constructor
      · rintro ⟨A, hA, hTable⟩
        rcases List.mem_map.mp hA with ⟨i, _, rfl⟩
        exact hTable.2
      · intro hD
        have surj := fin_surjective_of_injective (fun i k eq => lexRankAt_injective_of_distinct s table hD eq)
        rcases surj r with ⟨i, hi⟩
        exact ⟨ED i, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ⟨hi, hD⟩⟩
    have massD : P D = ENNReal.one := by
      have := P.restrict_eq_self_of_complement_null DNull
      have u := congrArg (fun m : Measure _ => m Set.univ) this
      rwa [P.restrict_apply_univ, PProb.univ_eq_one] at u
    have sumEqOne : ENNReal.one =
        ENNReal.additiveLaws.listSum ((List.finRange (L + 1)).map fun _ => P (E 0)) := by
      calc
        ENNReal.one = P D := massD.symm
        _ = P (fun table => ∃ A ∈ (List.finRange (L + 1)).map ED, A table) := by rw [unionEqD]
        _ = ENNReal.additiveLaws.listSum (((List.finRange (L + 1)).map ED).map P) :=
            measure_listSum_disjoint P _ (fun A hA => by
              rcases List.mem_map.mp hA with ⟨i, _, rfl⟩; exact EDMeas i) pairwiseDisj
        _ = ENNReal.additiveLaws.listSum ((List.finRange (L + 1)).map fun _ => P (E 0)) := by
            rw [List.map_map]
            apply congrArg ENNReal.additiveLaws.listSum
            apply List.map_congr_left
            intro i _
            exact (EDEqE i).trans (allEqual i)
    let denom := NNReal.additiveLaws.listSum ((List.finRange (L + 1)).map (fun _ => NNReal.one))
    have sumConst : ENNReal.additiveLaws.listSum ((List.finRange (L + 1)).map fun _ => P (E 0)) =
        ENNReal.mul (ENNReal.finite denom) (P (E 0)) := by
      have mulDist : ∀ (l : List (Fin (L + 1))),
          ENNReal.additiveLaws.listSum (l.map fun _ => P (E 0)) =
            ENNReal.mul (ENNReal.finite (NNReal.additiveLaws.listSum (l.map fun _ => NNReal.one))) (P (E 0)) := by
        intro l
        induction l with
        | nil =>
            show ENNReal.zero = ENNReal.mul ENNReal.zero (P (E 0))
            rw [ENNReal.zero_mul]
        | cons _ t ih =>
            show ENNReal.add (P (E 0)) (ENNReal.additiveLaws.listSum (t.map fun _ => P (E 0))) =
              ENNReal.mul (ENNReal.finite (NNReal.add NNReal.one
                (NNReal.additiveLaws.listSum (t.map fun _ => NNReal.one)))) (P (E 0))
            have hAdd : ENNReal.finite (NNReal.add NNReal.one
                (NNReal.additiveLaws.listSum (t.map fun _ => NNReal.one))) =
              ENNReal.add ENNReal.one (ENNReal.finite (NNReal.additiveLaws.listSum (t.map fun _ => NNReal.one))) := rfl
            rw [hAdd, ih, ENNReal.mul_comm (ENNReal.add ENNReal.one _), ENNReal.mul_add,
              ENNReal.mul_one, ENNReal.mul_comm (P (E 0))]
      exact mulDist (List.finRange (L + 1))
    rw [sumConst] at sumEqOne
    have pe0Eq : P (E 0) = ENNReal.finite (NNReal.div NNReal.one denom) := by
      have denomNe : denom ≠ NNReal.zero := listSum_ones_succ_ne_zero L
      have denomPos : ENNReal.lt ENNReal.zero (ENNReal.finite denom) :=
        ENNReal.zero_lt_iff_ne_zero.mpr (fun eq => denomNe (ENNReal.finite_injective eq))
      have mulEq : ENNReal.mul (ENNReal.finite denom) (P (E 0)) =
          ENNReal.mul (ENNReal.finite denom) (ENNReal.finite (NNReal.div NNReal.one denom)) := by
        rw [← sumEqOne, ENNReal.finite_mul_finite, NNReal.mul_div_cancel NNReal.one denomNe]
        rfl
      apply ENNReal.le_antisymm
      · exact (ENNReal.mul_le_mul_left_iff (show ENNReal.Finite (ENNReal.finite denom) from True.intro)
          denomPos).mp (mulEq ▸ ENNReal.le_refl _)
      · exact (ENNReal.mul_le_mul_left_iff (show ENNReal.Finite (ENNReal.finite denom) from True.intro)
          denomPos).mp (mulEq.symm ▸ ENNReal.le_refl _)
    change (P.map (lexRank s) (lexRank_measurable sMeas)) (fun other => other = r) = _
    rw [Measure.map_apply P (lexRank s) (lexRank_measurable sMeas) (Space.discrete_measurable _)]
    exact pe0Eq
  apply Measure.ext
  intro S _
  rw [discrete_apply rankLaw (FiniteEnumeration.finRange (L + 1)) S,
    discrete_apply (discreteUniform (L + 1)) (FiniteEnumeration.finRange (L + 1)) S]
  apply congrArg ENNReal.additiveLaws.listSum
  apply List.map_congr_left
  intro r _
  rw [singletonMass r, discreteUniform_singleton L r]

/-- Separate-draw coupling: drawing `(Y_0, ..., Y_L) ~ μ^{⊗(L+1)}` and
`(U_0, ..., U_L) ~ Uniform[0, 1]^{⊗(L+1)}` independently and zipping them
yields the exact law `power (μ ⊗ Uniform[0, 1]) (L + 1)`. -/
@[trust_claim] theorem zip_power_eq_power_prod {α : Type u} {Y : Space α}
    {μ : Measure Y} (hμ : Measure.IsProbability μ) :
    ∀ n : Nat,
      (Measure.prod (power μ (Measure.SFinite.ofFinite hμ.to_finite) n)
        (power uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) n)
        (power_sfinite uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) n)).map
        (fun pair i => (pair.1 i, pair.2 i))
        (Space.pi_measurable fun i =>
          Space.pair_measurable
            (MeasurableMap.comp (Space.coordinate_measurable (fun _ => Y) i) (Space.first_measurable _ _))
            (MeasurableMap.comp (Space.coordinate_measurable (fun _ => unitBorel) i) (Space.second_measurable _ _))) =
      power (Measure.prod μ uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite))
        (Measure.SFinite.ofFinite (prod_isProbability hμ uniform01_isProbability).to_finite) n := by
  intro n
  let hμSF := Measure.SFinite.ofFinite hμ.to_finite
  let hUSF := Measure.SFinite.ofFinite uniform01_isProbability.to_finite
  let aug := Measure.prod μ uniform01 hUSF
  let augProb := prod_isProbability hμ uniform01_isProbability
  let augSF := Measure.SFinite.ofFinite augProb.to_finite
  induction n with
  | zero =>
      have eqR : Measure.prod (power μ hμSF 0) (power uniform01 hUSF 0) (power_sfinite uniform01 hUSF 0) =
          Measure.prod (Measure.dirac (historySpace Y 0) empty)
            (Measure.dirac (historySpace unitBorel 0) empty)
            (Measure.SFinite.ofFinite (Measure.IsProbability.dirac _ empty).to_finite) := by
        rw [power_zero]
        exact Measure.prod_congr_right _ _ _ (power_zero uniform01 hUSF)
      let zip0Meas : MeasurableMap (Space.product (historySpace Y 0) (historySpace unitBorel 0))
          (historySpace (Space.product Y unitBorel) 0) (fun pair i => (pair.1 i, pair.2 i)) :=
        Space.pi_measurable fun i =>
          Space.pair_measurable
            (MeasurableMap.comp (Space.coordinate_measurable (fun _ => Y) i) (Space.first_measurable _ _))
            (MeasurableMap.comp (Space.coordinate_measurable (fun _ => unitBorel) i) (Space.second_measurable _ _))
      change (Measure.prod (power μ hμSF 0) (power uniform01 hUSF 0) (power_sfinite uniform01 hUSF 0)).map
          (fun pair i => (pair.1 i, pair.2 i)) zip0Meas = power aug augSF 0
      rw [eqR, prod_dirac_dirac, Measure.map_dirac, power_zero]
      exact congrArg (Measure.dirac _) (funext fun i => i.elim0)
  | succ k ih =>
      have eqL : Measure.prod (power μ hμSF (k + 1)) (power uniform01 hUSF (k + 1))
            (power_sfinite uniform01 hUSF (k + 1)) =
          Measure.prod
            ((Measure.prod (power μ hμSF k) μ hμSF).map
              (fun p => snoc p.1 p.2) (snoc_measurable Y k))
            ((Measure.prod (power uniform01 hUSF k) uniform01 hUSF).map
              (fun p => snoc p.1 p.2) (snoc_measurable unitBorel k))
            ((Measure.SFinite.prod (power_sfinite uniform01 hUSF k) hUSF).map
              (fun p => snoc p.1 p.2) (snoc_measurable unitBorel k)) := by
        rw [power_succ (base := μ)]
        exact Measure.prod_congr_right _ _ _ (power_succ (base := uniform01) hUSF k)
      rw [eqL, power_succ (base := aug)]
      let zipK : (Fin k → α) × (Fin k → UnitInterval) → (Fin k → α × UnitInterval) :=
        fun pair i => (pair.1 i, pair.2 i)
      have zipKMeas : MeasurableMap (Space.product (historySpace Y k) (historySpace unitBorel k))
          (historySpace (Space.product Y unitBorel) k) zipK :=
        Space.pi_measurable fun i =>
          Space.pair_measurable
            (MeasurableMap.comp (Space.coordinate_measurable (fun _ => Y) i) (Space.first_measurable _ _))
            (MeasurableMap.comp (Space.coordinate_measurable (fun _ => unitBorel) i) (Space.second_measurable _ _))
      let zipSucc : (Fin (k + 1) → α) × (Fin (k + 1) → UnitInterval) → (Fin (k + 1) → α × UnitInterval) :=
        fun pair i => (pair.1 i, pair.2 i)
      have zipSuccMeas : MeasurableMap (Space.product (historySpace Y (k + 1)) (historySpace unitBorel (k + 1)))
          (historySpace (Space.product Y unitBorel) (k + 1)) zipSucc :=
        Space.pi_measurable fun i =>
          Space.pair_measurable
            (MeasurableMap.comp (Space.coordinate_measurable (fun _ => Y) i) (Space.first_measurable _ _))
            (MeasurableMap.comp (Space.coordinate_measurable (fun _ => unitBorel) i) (Space.second_measurable _ _))
      let reGroup : ((Fin k → α) × α) × ((Fin k → UnitInterval) × UnitInterval) →
          ((Fin k → α) × (Fin k → UnitInterval)) × (α × UnitInterval) :=
        fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
      have reGroupMeas : MeasurableMap
          (Space.product (Space.product (historySpace Y k) Y) (Space.product (historySpace unitBorel k) unitBorel))
          (Space.product (Space.product (historySpace Y k) (historySpace unitBorel k)) (Space.product Y unitBorel))
          reGroup :=
        Space.pair_measurable
          (Space.pair_measurable
            (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))
            (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
          (Space.pair_measurable
            (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))
            (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)))
      have stepSnoc : ∀ (p : ((Fin k → α) × α) × ((Fin k → UnitInterval) × UnitInterval)),
          zipSucc (snoc p.1.1 p.1.2, snoc p.2.1 p.2.2) =
            snoc (zipK (p.1.1, p.2.1)) (p.1.2, p.2.2) := by
        intro p
        funext i
        unfold zipSucc zipK snoc
        by_cases hlt : i.val < k
        · simp [hlt]
        · simp [hlt]
      have reGroupProd :
          (Measure.prod
            (Measure.prod (power μ hμSF k) μ hμSF)
            (Measure.prod (power uniform01 hUSF k) uniform01 hUSF)
            (Measure.SFinite.prod (power_sfinite uniform01 hUSF k) hUSF)).map reGroup reGroupMeas =
          Measure.prod
            (Measure.prod (power μ hμSF k) (power uniform01 hUSF k) (power_sfinite uniform01 hUSF k))
            aug augSF := by
        apply Measure.ext
        intro E hE
        let f := ennrealIndicator E (fun _ => ENNReal.one)
        have fMeas : ENNRealMeasurable
            (Space.product (Space.product (historySpace Y k) (historySpace unitBorel k)) (Space.product Y unitBorel)) f :=
          ENNRealMeasurable.indicator hE (ENNRealMeasurable.constant _ ENNReal.one)
        have evalInd : ∀ (M : Measure (Space.product (Space.product (historySpace Y k) (historySpace unitBorel k))
              (Space.product Y unitBorel))), M E = lintegral M f := fun M => by
          rw [lintegral_indicator M E hE, lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]
        rw [evalInd, evalInd, lintegral_map _ _ _ fMeas,
          lintegral_prod _ _ _ (fMeas.comp reGroupMeas),
          lintegral_prod _ _ _ fMeas]
        have swap1 : ∀ (a : Fin k → α) (y : α),
            lintegral (Measure.prod (power uniform01 hUSF k) uniform01 hUSF)
              (fun p2 => f ((a, p2.1), (y, p2.2))) =
            lintegral (power uniform01 hUSF k) (fun u =>
              lintegral uniform01 (fun v => f ((a, u), (y, v)))) := fun a y =>
          lintegral_prod _ _ _ ((fMeas.comp reGroupMeas).comp (Kernel.pair_left_measurable (a, y)))
        have lhsExpand : lintegral (Measure.prod (power μ hμSF k) μ hμSF)
            (fun p1 => lintegral (Measure.prod (power uniform01 hUSF k) uniform01 hUSF)
              (fun p2 => f (reGroup (p1, p2)))) =
            lintegral (power μ hμSF k) (fun a =>
              lintegral μ (fun y =>
                lintegral (power uniform01 hUSF k) (fun u =>
                  lintegral uniform01 (fun v => f ((a, u), (y, v)))))) := by
          have outerMeas : ENNRealMeasurable (Space.product (historySpace Y k) Y)
              (fun p1 => lintegral (Measure.prod (power uniform01 hUSF k) uniform01 hUSF)
                (fun p2 => f (reGroup (p1, p2)))) :=
            Kernel.lintegral_measurable_joint
              (Kernel.const (Space.product (historySpace Y k) Y)
                (Measure.prod (power uniform01 hUSF k) uniform01 hUSF))
              (Kernel.IsSFinite.const _ (Measure.SFinite.prod (power_sfinite uniform01 hUSF k) hUSF))
              (function := fun p1 p2 => f (reGroup (p1, p2)))
              (fMeas.comp reGroupMeas)
          rw [lintegral_prod (power μ hμSF k) μ hμSF outerMeas]
          apply lintegral_congr
          intro a
          apply lintegral_congr
          intro y
          exact swap1 a y
        have rhsExpand : lintegral (Measure.prod (power μ hμSF k)
              (power uniform01 hUSF k) (power_sfinite uniform01 hUSF k))
            (fun p1 => lintegral aug (fun p2 => f (p1, p2))) =
            lintegral (power μ hμSF k) (fun a =>
              lintegral (power uniform01 hUSF k) (fun u =>
                lintegral μ (fun y =>
                  lintegral uniform01 (fun v => f ((a, u), (y, v)))))) := by
          have outerMeas : ENNRealMeasurable (Space.product (historySpace Y k) (historySpace unitBorel k))
              (fun p1 => lintegral aug (fun p2 => f (p1, p2))) :=
            Kernel.lintegral_measurable_joint
              (Kernel.const (Space.product (historySpace Y k) (historySpace unitBorel k)) aug)
              (Kernel.IsSFinite.const _ augSF)
              (function := fun p1 p2 => f (p1, p2))
              fMeas
          rw [lintegral_prod (power μ hμSF k) (power uniform01 hUSF k)
            (power_sfinite uniform01 hUSF k) outerMeas]
          apply lintegral_congr
          intro a
          apply lintegral_congr
          intro u
          exact lintegral_prod μ uniform01 hUSF
            (fMeas.comp (Kernel.pair_left_measurable (a, u)))
        rw [lhsExpand, rhsExpand]
        apply lintegral_congr
        intro a
        let g : α × (Fin k → UnitInterval) → ENNReal := fun p =>
          lintegral uniform01 (fun v => f ((a, p.2), (p.1, v)))
        have gMeas : ENNRealMeasurable (Space.product Y (historySpace unitBorel k)) g := by
          let embed : (α × (Fin k → UnitInterval)) × UnitInterval →
              ((Fin k → α) × (Fin k → UnitInterval)) × (α × UnitInterval) :=
            fun q => ((a, q.1.2), (q.1.1, q.2))
          have embedMeas : MeasurableMap
              (Space.product (Space.product Y (historySpace unitBorel k)) unitBorel)
              (Space.product (Space.product (historySpace Y k) (historySpace unitBorel k))
                (Space.product Y unitBorel)) embed :=
            Space.pair_measurable
              (Space.pair_measurable (MeasurableMap.constant _ _ a)
                (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _)))
              (Space.pair_measurable
                (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))
                (Space.second_measurable _ _))
          exact Kernel.lintegral_measurable_joint (Kernel.const _ uniform01)
            (Kernel.IsSFinite.const _ hUSF) (fMeas.comp embedMeas)
        exact (lintegral_prod μ (power uniform01 hUSF k) (power_sfinite uniform01 hUSF k) gMeas).symm.trans
          (lintegral_prod_symm μ (power uniform01 hUSF k) hμSF (power_sfinite uniform01 hUSF k) gMeas)
      have pushBoth := Measure.prod_map
        (Measure.prod (power μ hμSF k) μ hμSF)
        (Measure.prod (power uniform01 hUSF k) uniform01 hUSF)
        (Measure.SFinite.prod (power_sfinite uniform01 hUSF k) hUSF)
        (fun p => snoc p.1 p.2) (fun p => snoc p.1 p.2)
        (snoc_measurable Y k) (snoc_measurable unitBorel k)
      have pushZip := Measure.prod_map_left
        (Measure.prod (power μ hμSF k) (power uniform01 hUSF k) (power_sfinite uniform01 hUSF k))
        aug augSF zipK zipKMeas
      have ih' : (Measure.prod (power μ hμSF k) (power uniform01 hUSF k) (power_sfinite uniform01 hUSF k)).map
          zipK zipKMeas = power aug augSF k := ih
      rw [ih'] at pushZip
      calc
        (Measure.prod
            ((Measure.prod (power μ hμSF k) μ hμSF).map
              (fun p => snoc p.1 p.2) (snoc_measurable Y k))
            ((Measure.prod (power uniform01 hUSF k) uniform01 hUSF).map
              (fun p => snoc p.1 p.2) (snoc_measurable unitBorel k))
            ((Measure.SFinite.prod (power_sfinite uniform01 hUSF k) hUSF).map
              (fun p => snoc p.1 p.2) (snoc_measurable unitBorel k))).map
          zipSucc zipSuccMeas
          = (((Measure.prod
              (Measure.prod (power μ hμSF k) μ hμSF)
              (Measure.prod (power uniform01 hUSF k) uniform01 hUSF)
              (Measure.SFinite.prod (power_sfinite uniform01 hUSF k) hUSF)).map
              (fun p => (snoc p.1.1 p.1.2, snoc p.2.1 p.2.2))
              (Space.product_map (snoc_measurable Y k) (snoc_measurable unitBorel k)))).map
            zipSucc zipSuccMeas := by rw [← pushBoth]
        _ = (Measure.prod
              (Measure.prod (power μ hμSF k) μ hμSF)
              (Measure.prod (power uniform01 hUSF k) uniform01 hUSF)
              (Measure.SFinite.prod (power_sfinite uniform01 hUSF k) hUSF)).map
              (fun p => snoc (zipK (reGroup p).1) (reGroup p).2)
              (MeasurableMap.comp (snoc_measurable (Space.product Y unitBorel) k)
                (MeasurableMap.comp (Space.product_map zipKMeas (MeasurableMap.identity _)) reGroupMeas)) := by
              rw [Measure.map_comp]
              exact Measure.map_congr_function _ _ _ (funext stepSnoc)
        _ = (((Measure.prod
              (Measure.prod (power μ hμSF k) μ hμSF)
              (Measure.prod (power uniform01 hUSF k) uniform01 hUSF)
              (Measure.SFinite.prod (power_sfinite uniform01 hUSF k) hUSF)).map reGroup reGroupMeas).map
              (fun p => (zipK p.1, p.2))
              (Space.product_map zipKMeas (MeasurableMap.identity _))).map
              (fun p => snoc p.1 p.2) (snoc_measurable (Space.product Y unitBorel) k) := by
              rw [Measure.map_comp, Measure.map_comp]
        _ = (Measure.prod (power aug augSF k) aug augSF).map
              (fun p => snoc p.1 p.2) (snoc_measurable (Space.product Y unitBorel) k) := by
              rw [reGroupProd, ← pushZip]

/-- Conditional rank experiment kernel at context `c`: draw `(Y_0, ..., Y_L)`
i.i.d. from `K c` together with independent `U_0, ..., U_L ~ Uniform[0, 1]`,
and return the strict lexicographic rank of slot `0` under `s(c, ·)`. -/
@[expose] noncomputable def conditionalRankLaw {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    (K : Kernel C Y) (hK : ∀ c, Measure.IsProbability (K c))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L : Nat) (c : α) : Measure (Space.discrete (Fin (L + 1))) :=
  let aug := Measure.prod (K c) uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)
  let augProb := prod_isProbability (hK c) uniform01_isProbability
  (power aug (Measure.SFinite.ofFinite augProb.to_finite) (L + 1)).map
    (lexRank (fun y => s (c, y)))
    (lexRank_measurable (MeasurableMap.comp sMeas (Kernel.pair_left_measurable c)))

/-- Fiberwise tie-broken rank uniformity: at every conditioning context `c`,
`conditionalRankLaw K hK sMeas L c = discreteUniform (L + 1)`. -/
@[trust_claim] theorem conditionalRankLaw_eq_uniform {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    (K : Kernel C Y) (hK : ∀ c, Measure.IsProbability (K c))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L : Nat) (c : α) :
    conditionalRankLaw K hK sMeas L c = discreteUniform (L + 1) :=
  lexRank_uniform (hK c) (MeasurableMap.comp sMeas (Kernel.pair_left_measurable c)) L

/-- Conditional rank kernel as a genuine measurable Markov kernel from context
`C` to discrete `Fin (L + 1)`. -/
@[expose] noncomputable def conditionalRankKernel {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    (K : Kernel C Y) (hK : ∀ c, Measure.IsProbability (K c))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L : Nat) : Kernel C (Space.discrete (Fin (L + 1))) where
  toFun := conditionalRankLaw K hK sMeas L
  measurable := by
    intro E _
    have eqConst : (fun c => conditionalRankLaw K hK sMeas L c E) =
        fun _ => discreteUniform (L + 1) E :=
      funext fun c => congrArg (fun m : Measure _ => m E) (conditionalRankLaw_eq_uniform K hK sMeas L c)
    rw [eqConst]
    exact ENNRealMeasurable.constant C _

/-- Fiberwise conditional exchangeability lift over a context marginal `ν`:
binding any context probability measure `ν` into `conditionalRankKernel`
produces exact `discreteUniform (L + 1)`. -/
@[trust_claim] theorem conditional_rank_uniform {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    {ν : Measure C} (hν : Measure.IsProbability ν)
    (K : Kernel C Y) (hK : ∀ c, Measure.IsProbability (K c))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L : Nat) :
    ν.bind (conditionalRankKernel K hK sMeas L) = discreteUniform (L + 1) := by
  apply Measure.ext
  intro E hE
  rw [Measure.bind_apply ν (conditionalRankKernel K hK sMeas L) hE]
  have eqConst : (fun c => conditionalRankKernel K hK sMeas L c E) =
      fun _ => discreteUniform (L + 1) E :=
    funext fun c => congrArg (fun m : Measure _ => m E) (conditionalRankLaw_eq_uniform K hK sMeas L c)
  rw [eqConst, lintegral_const, hν.univ_eq_one, ENNReal.mul_one]

/-- Joint measurability of `(c, table) ↦ lexRank (fun y => s (c, y)) table` on
`C × (Fin (L + 1) → Y × UnitInterval)`. -/
@[trust_claim] theorem jointLexRank_measurable {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β} {L : Nat}
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s) :
    MeasurableMap (Space.product C (historySpace (Space.product Y unitBorel) (L + 1)))
      (Space.discrete (Fin (L + 1)))
      (fun pair => lexRank (fun y => s (pair.1, y)) pair.2) := by
  classical
  let H := Space.product C (historySpace (Space.product Y unitBorel) (L + 1))
  have scoreAt : ∀ j : Fin (L + 1), MeasurableMap H borel (fun pair => s (pair.1, (pair.2 j).1)) := fun j =>
    MeasurableMap.comp sMeas (Space.pair_measurable (Space.first_measurable _ _)
      (MeasurableMap.comp (Space.first_measurable Y unitBorel)
        (MeasurableMap.comp (Space.coordinate_measurable (fun _ => Space.product Y unitBorel) j)
          (Space.second_measurable _ _))))
  have uAt : ∀ j : Fin (L + 1), MeasurableMap H borel (fun pair => (pair.2 j).2.val) := fun j =>
    MeasurableMap.comp unitInclusion_measurable
      (MeasurableMap.comp (Space.second_measurable Y unitBorel)
        (MeasurableMap.comp (Space.coordinate_measurable (fun _ => Space.product Y unitBorel) j)
          (Space.second_measurable _ _)))
  have cmpMeas : ∀ j : Fin (L + 1), H.Measurable (fun pair =>
      lexLt (s (pair.1, (pair.2 j).1), (pair.2 j).2) (s (pair.1, (pair.2 0).1), (pair.2 0).2)) := by
    intro j
    have eqScore : H.Measurable (fun pair => s (pair.1, (pair.2 j).1) = s (pair.1, (pair.2 0).1)) := by
      have eqSet : (fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
            s (pair.1, (pair.2 j).1) = s (pair.1, (pair.2 0).1)) =
          Set.inter (fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
              le (s (pair.1, (pair.2 j).1)) (s (pair.1, (pair.2 0).1)))
            (fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
              le (s (pair.1, (pair.2 0).1)) (s (pair.1, (pair.2 j).1))) :=
        Set.ext fun pair => ⟨fun h => ⟨by dsimp only; rw [h]; exact le_refl _,
            by dsimp only; rw [h]; exact le_refl _⟩,
          fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
      rw [eqSet]
      exact H.inter (measurable_le (scoreAt j) (scoreAt 0)) (measurable_le (scoreAt 0) (scoreAt j))
    exact H.union (measurable_lt (scoreAt j) (scoreAt 0))
      (H.inter eqScore (measurable_lt (uAt j) (uAt 0)))
  have countNatMeas : ∀ (l : List (Fin (L + 1))),
      ENNRealMeasurable H (fun pair =>
        ENNReal.natural (l.filter fun j =>
          decide (lexLt (s (pair.1, (pair.2 j).1), (pair.2 j).2)
            (s (pair.1, (pair.2 0).1), (pair.2 0).2))).length) := by
    intro l
    induction l with
    | nil =>
        have eqZ : (fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
              ENNReal.natural ((List.filter (fun j =>
                decide (lexLt (s (pair.1, (pair.2 j).1), (pair.2 j).2)
                  (s (pair.1, (pair.2 0).1), (pair.2 0).2))) []).length)) =
            fun _ => ENNReal.natural 0 := funext fun _ => rfl
        rw [eqZ]
        exact ENNRealMeasurable.constant H _
    | cons j tail ih =>
        have indMeas : ENNRealMeasurable H (fun pair =>
            if lexLt (s (pair.1, (pair.2 j).1), (pair.2 j).2)
              (s (pair.1, (pair.2 0).1), (pair.2 0).2) then ENNReal.one else ENNReal.zero) := by
          have eqInd : (fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
              if lexLt (s (pair.1, (pair.2 j).1), (pair.2 j).2)
                (s (pair.1, (pair.2 0).1), (pair.2 0).2) then ENNReal.one else ENNReal.zero) =
              ennrealIndicator (fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
                lexLt (s (pair.1, (pair.2 j).1), (pair.2 j).2)
                (s (pair.1, (pair.2 0).1), (pair.2 0).2)) (fun _ => ENNReal.one) := funext fun _ => rfl
          rw [eqInd]
          exact ENNRealMeasurable.indicator (cmpMeas j) (ENNRealMeasurable.constant H ENNReal.one)
        have eqAdd : (fun pair : α × (Fin (L + 1) → β × UnitInterval) => ENNReal.natural (((j :: tail).filter fun k =>
              decide (lexLt (s (pair.1, (pair.2 k).1), (pair.2 k).2)
                (s (pair.1, (pair.2 0).1), (pair.2 0).2))).length)) =
            fun pair : α × (Fin (L + 1) → β × UnitInterval) => ENNReal.add
              (if lexLt (s (pair.1, (pair.2 j).1), (pair.2 j).2)
                (s (pair.1, (pair.2 0).1), (pair.2 0).2) then ENNReal.one else ENNReal.zero)
              (ENNReal.natural ((tail.filter fun k =>
                decide (lexLt (s (pair.1, (pair.2 k).1), (pair.2 k).2)
                  (s (pair.1, (pair.2 0).1), (pair.2 0).2))).length)) := by
          funext pair
          rw [List.filter_cons]
          by_cases hj : lexLt (s (pair.1, (pair.2 j).1), (pair.2 j).2)
              (s (pair.1, (pair.2 0).1), (pair.2 0).2)
          · rw [decide_eq_true hj, ite_eq_left hj]
            simp only [↓reduceIte, List.length_cons, ennreal_natural_succ, ENNReal.add_comm]
          · rw [decide_eq_false hj, ite_eq_right hj]
            simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.zero_add]
        rw [eqAdd]
        exact indMeas.add ih
  have rankFiberMeas : ∀ r : Fin (L + 1),
      H.Measurable (fun pair => lexRank (fun y => s (pair.1, y)) pair.2 = r) := by
    intro r
    have eqSet : (fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
          lexRank (fun y => s (pair.1, y)) pair.2 = r) =
        fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
          ENNReal.natural (lexRankNat (fun y => s (pair.1, y)) pair.2 0) = ENNReal.natural r.val := by
      apply Set.ext
      intro pair
      constructor
      · intro eq; rw [← eq]; rfl
      · intro eq; exact Fin.ext (ennreal_natural_injective eq)
    rw [eqSet]
    exact (countNatMeas (List.finRange (L + 1))).eq_set (ENNRealMeasurable.constant H (ENNReal.natural r.val))
  intro S _
  have unionEq : Set.preimage (fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
        lexRank (fun y => s (pair.1, y)) pair.2) S =
      Set.iUnion (fun k : Nat =>
        if h : k < L + 1 then
          if S ⟨k, h⟩ then
            (fun pair : α × (Fin (L + 1) → β × UnitInterval) =>
              lexRank (fun y => s (pair.1, y)) pair.2 = ⟨k, h⟩)
          else Set.empty
        else Set.empty) := by
    apply Set.ext
    intro pair
    constructor
    · intro hS
      refine ⟨(lexRank (fun y => s (pair.1, y)) pair.2).val, ?_⟩
      dsimp only
      have hS' : S ⟨(lexRank (fun y => s (pair.1, y)) pair.2).val,
          (lexRank (fun y => s (pair.1, y)) pair.2).isLt⟩ := hS
      rw [dite_eq_left (lexRank (fun y => s (pair.1, y)) pair.2).isLt, ite_eq_left hS']
    · rintro ⟨k, hk⟩
      by_cases hlt : k < L + 1
      · rw [dite_eq_left hlt] at hk
        by_cases hS : S ⟨k, hlt⟩
        · rw [ite_eq_left hS] at hk
          change S (lexRank (fun y => s (pair.1, y)) pair.2)
          rw [hk]
          exact hS
        · rw [ite_eq_right hS] at hk; exact False.elim hk
      · rw [dite_eq_right hlt] at hk; exact False.elim hk
  rw [unionEq]
  apply H.iUnion
  intro k
  by_cases hlt : k < L + 1
  · rw [dite_eq_left hlt]
    by_cases hS : S ⟨k, hlt⟩
    · rw [ite_eq_left hS]; exact rankFiberMeas ⟨k, hlt⟩
    · rw [ite_eq_right hS]; exact H.empty
  · rw [dite_eq_right hlt]; exact H.empty

/-- Augment a Markov kernel `M : C ⇝ Y` with an independent `Uniform[0, 1]`
tie-breaker draw at each context `c`. -/
@[expose] noncomputable def augmentUniformKernel {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    (M : Kernel C Y) (hM : ∀ c, Measure.IsProbability (M c)) :
    Kernel C (Space.product Y unitBorel) :=
  (Kernel.parallel M (Kernel.const C uniform01)
    (fun c => (hM c).to_finite) (fun _ => uniform01_isProbability.to_finite)).precomp
    (fun c => (c, c)) (Space.pair_measurable (MeasurableMap.identity C) (MeasurableMap.identity C))

theorem augmentUniformKernel_apply {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    (M : Kernel C Y) (hM : ∀ c, Measure.IsProbability (M c)) (c : α) :
    augmentUniformKernel M hM c =
      Measure.prod (M c) uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) :=
  Measure.prod_certificate_irrelevant _ _ _ _

theorem augmentUniformKernel_markov {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    (M : Kernel C Y) (hM : ∀ c, Measure.IsProbability (M c)) (c : α) :
    Measure.IsProbability (augmentUniformKernel M hM c) := by
  rw [augmentUniformKernel_apply]
  exact prod_isProbability (hM c) uniform01_isProbability

/-- Distribution of the rank statistic in a conditional calibration test: draw an
observation context `c ~ ν`, draw the reference parameter from `K(c)` and `L`
candidate posterior draws from `Q(c)` (each paired with an independent uniform
tie-breaker), and record how many candidates score below the reference draw.

Defined for arbitrary Markov kernels `K` and `Q` and measurable joint score
`s : α × β → Carrier`. When `Q(c) = K(c)` almost surely, this distribution is
exact `discreteUniform (L + 1)` (`joint_proposal_rank_uniform`). -/
@[expose] noncomputable def jointProposalRankMeasure {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    (ν : Measure C)
    (K Q : Kernel C Y)
    (hK : ∀ c, Measure.IsProbability (K c))
    (hQ : ∀ c, Measure.IsProbability (Q c))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L : Nat) : Measure (Space.discrete (Fin (L + 1))) :=
  let family : Fin (L + 1) → Kernel C (Space.product Y unitBorel) :=
    Fin.cases (augmentUniformKernel K hK) (fun _ => augmentUniformKernel Q hQ)
  let famMarkov : ∀ i c, Measure.IsProbability (family i c) := fun i c =>
    Fin.cases (augmentUniformKernel_markov K hK c) (fun _ => augmentUniformKernel_markov Q hQ c) i
  let famSFin : ∀ i, Kernel.IsSFinite (family i) := fun i =>
    Kernel.IsSFinite.ofMarkov (famMarkov i)
  let tableKernel := Kernel.finProduct (L + 1) family famSFin
  (ν.semiproduct tableKernel (Kernel.IsSFinite.finProduct (L + 1) family famSFin)).map
    (fun pair => lexRank (fun y => s (pair.1, y)) pair.2)
    (jointLexRank_measurable sMeas)

/-- Mathematical foundation of Simulation-Based Calibration (SBC): when a
posterior sampler `Q` matches the true conditional distribution `K` for
almost every simulated dataset `c ~ ν`, the tie-broken rank of the true latent
draw among `L` posterior samples is distributed exactly uniformly on
`{0, ..., L}`.

Full joint-draw conditional exchangeability theorem: proves
`jointProposalRankMeasure ν K Q hK hQ sMeas L = discreteUniform (L + 1)` under
`Measure.IsProbability ν`, Markov kernels `K, Q`, `ν.AE (fun c => Q c = K c)`,
and measurable score `s`. -/
@[trust_claim] theorem joint_proposal_rank_uniform {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    {ν : Measure C} (hν : Measure.IsProbability ν)
    {K Q : Kernel C Y}
    (hK : ∀ c, Measure.IsProbability (K c))
    (hQ : ∀ c, Measure.IsProbability (Q c))
    (agreeAE : ν.AE (fun c => Q c = K c))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L : Nat) :
    jointProposalRankMeasure ν K Q hK hQ sMeas L = discreteUniform (L + 1) := by
  let family : Fin (L + 1) → Kernel C (Space.product Y unitBorel) :=
    Fin.cases (augmentUniformKernel K hK) (fun _ => augmentUniformKernel Q hQ)
  let famMarkov : ∀ i c, Measure.IsProbability (family i c) := fun i c =>
    Fin.cases (augmentUniformKernel_markov K hK c) (fun _ => augmentUniformKernel_markov Q hQ c) i
  let famSFin : ∀ i, Kernel.IsSFinite (family i) := fun i =>
    Kernel.IsSFinite.ofMarkov (famMarkov i)
  let tableKernel := Kernel.finProduct (L + 1) family famSFin
  have mapMeas : MeasurableMap (Space.product C (Space.pi fun _ : Fin (L + 1) => Space.product Y unitBorel))
      (Space.discrete (Fin (L + 1))) (fun pair => lexRank (fun y => s (pair.1, y)) pair.2) :=
    fun {set} => jointLexRank_measurable sMeas
  apply Measure.ext
  intro E hE
  change ((ν.semiproduct tableKernel (Kernel.IsSFinite.finProduct (L + 1) family famSFin)).map
      (fun pair => lexRank (fun y => s (pair.1, y)) pair.2) mapMeas) E = discreteUniform (L + 1) E
  rw [Measure.map_apply _ _ mapMeas hE,
    Measure.semiproduct_apply _ _ _ (mapMeas hE)]
  have fiberAE : ν.AEEq
      (fun c => tableKernel c
        (Set.preimage (fun table => (c, table))
          (Set.preimage (fun pair => lexRank (fun y => s (pair.1, y)) pair.2) E)))
      (fun _ => discreteUniform (L + 1) E) := by
    refine agreeAE.mono fun c hEq => ?_
    let augK := Measure.prod (K c) uniform01 (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)
    let augKProb := prod_isProbability (hK c) uniform01_isProbability
    have tableEq : tableKernel c = power augK (Measure.SFinite.ofFinite augKProb.to_finite) (L + 1) := by
      rw [power_eq_finProduct augK (Measure.SFinite.ofFinite augKProb.to_finite) (L + 1)]
      apply Kernel.finProduct_congr_at (L + 1) family famSFin
        (fun _ => Kernel.const (Space.discrete Unit) augK)
        (fun _ => Kernel.IsSFinite.const _ (Measure.SFinite.ofFinite augKProb.to_finite)) c ()
      intro i
      cases i using Fin.cases with
      | zero => exact augmentUniformKernel_apply K hK c
      | succ j =>
          show augmentUniformKernel Q hQ c = augK
          rw [augmentUniformKernel_apply Q hQ c, hEq]
    have lhsEq : tableKernel c (Set.preimage (lexRank (fun y => s (c, y))) E) =
        (power augK (Measure.SFinite.ofFinite augKProb.to_finite) (L + 1))
          (Set.preimage (lexRank (fun y => s (c, y))) E) :=
      congrArg (fun m : Measure (historySpace (Space.product Y unitBorel) (L + 1)) =>
        m (Set.preimage (lexRank (fun y => s (c, y))) E)) tableEq
    change tableKernel c (Set.preimage (lexRank (fun y => s (c, y))) E) = discreteUniform (L + 1) E
    rw [lhsEq,
      ← Measure.map_apply (power augK (Measure.SFinite.ofFinite augKProb.to_finite) (L + 1))
        (lexRank (fun y => s (c, y)))
        (lexRank_measurable (MeasurableMap.comp sMeas (Kernel.pair_left_measurable c))) hE,
      lexRank_uniform (hK c) (MeasurableMap.comp sMeas (Kernel.pair_left_measurable c)) L]
  rw [lintegral_congr_ae fiberAE, lintegral_const, hν.univ_eq_one, ENNReal.mul_one]

/-- Executable Simulation-Based Calibration (SBC) rank experiment: simulate a
latent parameter and synthetic dataset `(y₀, c)` jointly from the generative
model `joint`, run the inference algorithm `proposal(c)` `L` independent times
on `c`, and compute the tie-broken rank of `y₀` among those `L` posterior draws.

Depends only on `joint` and `proposal` without requiring access to the
intractable true posterior kernel. Whenever `conditional` disintegrates `joint`,
this equals `jointProposalRankMeasure`
(`jointDrawRankMeasure_eq_jointProposalRankMeasure`). -/
@[expose] noncomputable def jointDrawRankMeasure {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    (joint : Measure (Space.product Y C))
    (proposal : Kernel C Y)
    (hProp : ∀ c, Measure.IsProbability (proposal c))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L : Nat) : Measure (Space.discrete (Fin (L + 1))) :=
  let restFam : Fin L → Kernel C (Space.product Y unitBorel) :=
    fun _ => augmentUniformKernel proposal hProp
  let restSFin : ∀ j, Kernel.IsSFinite (restFam j) :=
    fun _ => Kernel.IsSFinite.ofMarkov (augmentUniformKernel_markov proposal hProp)
  let restKernel : Kernel (Space.product Y C)
      (Space.pi fun _ : Fin L => Space.product Y unitBorel) :=
    (Kernel.finProduct L restFam restSFin).precomp Prod.snd (Space.second_measurable Y C)
  let restKernelSFin : Kernel.IsSFinite restKernel :=
    (Kernel.IsSFinite.finProduct L restFam restSFin).precomp Prod.snd (Space.second_measurable Y C)
  let tieKernel : Kernel (Space.product Y C) unitBorel :=
    Kernel.const (Space.product Y C) uniform01
  let tieKernelSFin : Kernel.IsSFinite tieKernel :=
    Kernel.IsSFinite.const (Space.product Y C)
      (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)
  let auxKernel := Kernel.pair tieKernel tieKernelSFin restKernel restKernelSFin
  let auxSFin := tieKernelSFin.pair restKernelSFin
  let pairToTable :
      (β × α) × (UnitInterval × (Fin L → β × UnitInterval)) →
        α × (Fin (L + 1) → β × UnitInterval) :=
    fun draw => (draw.1.2, Fin.cases (draw.1.1, draw.2.1) draw.2.2)
  let pairToTableMeas : MeasurableMap
      (Space.product (Space.product Y C)
        (Space.product unitBorel (Space.pi fun _ : Fin L => Space.product Y unitBorel)))
      (Space.product C (Space.pi fun _ : Fin (L + 1) => Space.product Y unitBorel))
      pairToTable :=
    Space.pair_measurable
      (MeasurableMap.comp (Space.second_measurable Y C) (Space.first_measurable _ _))
      (MeasurableMap.comp
        (Kernel.cons_measurable (fun _ : Fin (L + 1) => Space.product Y unitBorel))
        (Space.pair_measurable
          (Space.pair_measurable
            (MeasurableMap.comp (Space.first_measurable Y C) (Space.first_measurable _ _))
            (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
          (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))))
  (joint.semiproduct auxKernel auxSFin).map
    (fun draw => lexRank (fun y => s (draw.1.2, y)) (Fin.cases (draw.1.1, draw.2.1) draw.2.2))
    (MeasurableMap.comp (jointLexRank_measurable sMeas) pairToTableMeas)

/-- Disintegration equivalence: whenever `conditional` disintegrates `joint`
over its second marginal `ν = Measure.secondMarginal joint`, the joint-draw
rank experiment `jointDrawRankMeasure joint proposal ...` equals
`jointProposalRankMeasure ν conditional proposal ...`. -/
@[trust_claim] theorem jointDrawRankMeasure_eq_jointProposalRankMeasure
    {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    {joint : Measure (Space.product Y C)}
    {conditional proposal : Kernel C Y}
    (hCond : ∀ c, Measure.IsProbability (conditional c))
    (hProp : ∀ c, Measure.IsProbability (proposal c))
    (disint : Measure.Disintegrates joint conditional (Kernel.IsSFinite.ofMarkov hCond))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L : Nat) :
    jointDrawRankMeasure joint proposal hProp sMeas L =
      jointProposalRankMeasure (Measure.secondMarginal joint) conditional proposal
        hCond hProp sMeas L := by
  let restFam : Fin L → Kernel C (Space.product Y unitBorel) :=
    fun _ => augmentUniformKernel proposal hProp
  let restSFin : ∀ j, Kernel.IsSFinite (restFam j) :=
    fun _ => Kernel.IsSFinite.ofMarkov (augmentUniformKernel_markov proposal hProp)
  let restProdKernel := Kernel.finProduct L restFam restSFin
  let restProdSFin := Kernel.IsSFinite.finProduct L restFam restSFin
  let restKernel : Kernel (Space.product Y C)
      (Space.pi fun _ : Fin L => Space.product Y unitBorel) :=
    restProdKernel.precomp Prod.snd (Space.second_measurable Y C)
  let restKernelSFin : Kernel.IsSFinite restKernel :=
    restProdSFin.precomp Prod.snd (Space.second_measurable Y C)
  let tieKernel : Kernel (Space.product Y C) unitBorel :=
    Kernel.const (Space.product Y C) uniform01
  let tieKernelSFin : Kernel.IsSFinite tieKernel :=
    Kernel.IsSFinite.const (Space.product Y C)
      (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)
  let auxKernel := Kernel.pair tieKernel tieKernelSFin restKernel restKernelSFin
  let auxSFin := tieKernelSFin.pair restKernelSFin
  let pairToTable :
      (β × α) × (UnitInterval × (Fin L → β × UnitInterval)) →
        α × (Fin (L + 1) → β × UnitInterval) :=
    fun draw => (draw.1.2, Fin.cases (draw.1.1, draw.2.1) draw.2.2)
  let pairToTableMeas : MeasurableMap
      (Space.product (Space.product Y C)
        (Space.product unitBorel (Space.pi fun _ : Fin L => Space.product Y unitBorel)))
      (Space.product C (Space.pi fun _ : Fin (L + 1) => Space.product Y unitBorel))
      pairToTable :=
    Space.pair_measurable
      (MeasurableMap.comp (Space.second_measurable Y C) (Space.first_measurable _ _))
      (MeasurableMap.comp
        (Kernel.cons_measurable (fun _ : Fin (L + 1) => Space.product Y unitBorel))
        (Space.pair_measurable
          (Space.pair_measurable
            (MeasurableMap.comp (Space.first_measurable Y C) (Space.first_measurable _ _))
            (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
          (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))))
  let lhsMapMeas : MeasurableMap
      (Space.product (Space.product Y C)
        (Space.product unitBorel (Space.pi fun _ : Fin L => Space.product Y unitBorel)))
      (Space.discrete (Fin (L + 1)))
      (fun draw => lexRank (fun y => s (draw.1.2, y)) (Fin.cases (draw.1.1, draw.2.1) draw.2.2)) :=
    fun {set} => MeasurableMap.comp (jointLexRank_measurable sMeas) pairToTableMeas
  let family : Fin (L + 1) → Kernel C (Space.product Y unitBorel) :=
    Fin.cases (augmentUniformKernel conditional hCond) (fun _ => augmentUniformKernel proposal hProp)
  let famMarkov : ∀ i c, Measure.IsProbability (family i c) := fun i c =>
    Fin.cases (augmentUniformKernel_markov conditional hCond c)
      (fun _ => augmentUniformKernel_markov proposal hProp c) i
  let famSFin : ∀ i, Kernel.IsSFinite (family i) := fun i =>
    Kernel.IsSFinite.ofMarkov (famMarkov i)
  let tableKernel := Kernel.finProduct (L + 1) family famSFin
  let tableSFin := Kernel.IsSFinite.finProduct (L + 1) family famSFin
  let rhsMapMeas : MeasurableMap
      (Space.product C (Space.pi fun _ : Fin (L + 1) => Space.product Y unitBorel))
      (Space.discrete (Fin (L + 1))) (fun pair => lexRank (fun y => s (pair.1, y)) pair.2) :=
    fun {set} => jointLexRank_measurable sMeas
  apply Measure.ext
  intro E hE
  let indE : Fin (L + 1) → ENNReal := ennrealIndicator E (fun _ => ENNReal.one)
  have indEMeas : ENNRealMeasurable (Space.discrete (Fin (L + 1))) indE :=
    ENNRealMeasurable.indicator hE (ENNRealMeasurable.constant _ ENNReal.one)
  have lhsIntegrandMeas : ENNRealMeasurable
      (Space.product (Space.product Y C)
        (Space.product unitBorel (Space.pi fun _ : Fin L => Space.product Y unitBorel)))
      (fun draw => indE (lexRank (fun y => s (draw.1.2, y)) (Fin.cases (draw.1.1, draw.2.1) draw.2.2))) :=
    ENNRealMeasurable.comp indEMeas lhsMapMeas
  have rhsIntegrandMeas : ENNRealMeasurable
      (Space.product C (Space.pi fun _ : Fin (L + 1) => Space.product Y unitBorel))
      (fun pair => indE (lexRank (fun y => s (pair.1, y)) pair.2)) :=
    ENNRealMeasurable.comp indEMeas rhsMapMeas
  have lhsOuterMeas : ENNRealMeasurable (Space.product Y C)
      (fun yc => lintegral (auxKernel yc) (fun aux =>
        indE (lexRank (fun y => s (yc.2, y)) (Fin.cases (yc.1, aux.1) aux.2)))) :=
    Kernel.lintegral_measurable_joint auxKernel auxSFin lhsIntegrandMeas
  have lhsEq : jointDrawRankMeasure joint proposal hProp sMeas L E =
      lintegral (Measure.secondMarginal joint) (fun c =>
        lintegral (conditional c) (fun y₀ =>
          lintegral uniform01 (fun u₀ =>
            lintegral (restProdKernel c) (fun rest =>
              indE (lexRank (fun y => s (c, y)) (Fin.cases (y₀, u₀) rest)))))) := by
    change ((joint.semiproduct auxKernel auxSFin).map
        (fun draw => lexRank (fun y => s (draw.1.2, y)) (Fin.cases (draw.1.1, draw.2.1) draw.2.2))
        lhsMapMeas) E = _
    have revEq : lintegral joint (fun yc => lintegral (auxKernel yc) (fun aux =>
        indE (lexRank (fun y => s (yc.2, y)) (Fin.cases (yc.1, aux.1) aux.2)))) =
        lintegral (Measure.secondMarginal joint) (fun c =>
          lintegral (conditional c) (fun y₀ =>
            lintegral (auxKernel (y₀, c)) (fun aux =>
              indE (lexRank (fun y => s (c, y)) (Fin.cases (y₀, aux.1) aux.2))))) := by
      have step1 := congrArg (fun m : Measure (Space.product Y C) =>
        lintegral m (fun yc => lintegral (auxKernel yc) (fun aux =>
          indE (lexRank (fun y => s (yc.2, y)) (Fin.cases (yc.1, aux.1) aux.2))))) disint.symm
      exact step1.trans (lintegral_reverseSemiproduct (Measure.secondMarginal joint) conditional
        (Kernel.IsSFinite.ofMarkov hCond) lhsOuterMeas)
    rw [apply_eq_lintegral_indicator _ hE,
      lintegral_map _ _ lhsMapMeas indEMeas,
      lintegral_semiproduct joint auxKernel auxSFin lhsIntegrandMeas,
      revEq]
    apply lintegral_congr
    intro c
    apply lintegral_congr
    intro y₀
    have auxEq : auxKernel (y₀, c) =
        Measure.prod uniform01 (restProdKernel c) (restKernelSFin.measure (y₀, c)) :=
      Kernel.pair_apply tieKernel tieKernelSFin restKernel restKernelSFin (y₀, c)
    have innerMeas : ENNRealMeasurable
        (Space.product unitBorel (Space.pi fun _ : Fin L => Space.product Y unitBorel))
        (fun aux => indE (lexRank (fun y => s (c, y)) (Fin.cases (y₀, aux.1) aux.2))) := by
      have pairLeft : MeasurableMap
          (Space.product unitBorel (Space.pi fun _ : Fin L => Space.product Y unitBorel))
          (Space.product (Space.product Y C)
            (Space.product unitBorel (Space.pi fun _ : Fin L => Space.product Y unitBorel)))
          (fun aux => ((y₀, c), aux)) :=
        fun {set} => Kernel.pair_left_measurable (y₀, c)
      exact ENNRealMeasurable.comp (before := fun aux => ((y₀, c), aux))
        lhsIntegrandMeas pairLeft
    rw [auxEq, lintegral_prod uniform01 (restProdKernel c) (restKernelSFin.measure (y₀, c)) innerMeas]
  have rhsEq : jointProposalRankMeasure (Measure.secondMarginal joint) conditional proposal
        hCond hProp sMeas L E =
      lintegral (Measure.secondMarginal joint) (fun c =>
        lintegral (conditional c) (fun y₀ =>
          lintegral uniform01 (fun u₀ =>
            lintegral (restProdKernel c) (fun rest =>
              indE (lexRank (fun y => s (c, y)) (Fin.cases (y₀, u₀) rest)))))) := by
    change (((Measure.secondMarginal joint).semiproduct tableKernel tableSFin).map
        (fun pair => lexRank (fun y => s (pair.1, y)) pair.2) rhsMapMeas) E = _
    rw [apply_eq_lintegral_indicator _ hE,
      lintegral_map _ _ rhsMapMeas indEMeas,
      lintegral_semiproduct (Measure.secondMarginal joint) tableKernel tableSFin rhsIntegrandMeas]
    apply lintegral_congr
    intro c
    have sliceMeas : ENNRealMeasurable (Space.pi fun _ : Fin (L + 1) => Space.product Y unitBorel)
        (fun table => indE (lexRank (fun y => s (c, y)) table)) := by
      have pairLeft : MeasurableMap
          (Space.pi fun _ : Fin (L + 1) => Space.product Y unitBorel)
          (Space.product C (Space.pi fun _ : Fin (L + 1) => Space.product Y unitBorel))
          (fun table => (c, table)) :=
        fun {set} => Kernel.pair_left_measurable c
      exact ENNRealMeasurable.comp (before := fun table => (c, table))
        rhsIntegrandMeas pairLeft
    have prodMeas : ENNRealMeasurable
        (Space.product (Space.product Y unitBorel)
          (Space.pi fun _ : Fin L => Space.product Y unitBorel))
        (fun pair => indE (lexRank (fun y => s (c, y)) (Fin.cases pair.1 pair.2))) :=
      ENNRealMeasurable.comp
        (before := fun pair : (β × UnitInterval) × (Fin L → β × UnitInterval) =>
          Fin.cases pair.1 pair.2)
        sliceMeas
        (Kernel.cons_measurable (fun _ : Fin (L + 1) => Space.product Y unitBorel))
    have restOuterMeas : ENNRealMeasurable (Space.product Y unitBorel)
        (fun yu₀ => lintegral (restProdKernel c) (fun rest =>
          indE (lexRank (fun y => s (c, y)) (Fin.cases yu₀ rest)))) :=
      Kernel.lintegral_measurable_joint
        (Kernel.const (Space.product Y unitBorel) (restProdKernel c))
        (Kernel.IsSFinite.const (Space.product Y unitBorel) (restProdSFin.measure c))
        prodMeas
    rw [Kernel.finProduct_succ_apply L family famSFin c,
      lintegral_map _ _ (Kernel.cons_measurable (fun _ : Fin (L + 1) => Space.product Y unitBorel)) sliceMeas,
      lintegral_prod _ _ _ prodMeas]
    change lintegral (augmentUniformKernel conditional hCond c) (fun yu₀ =>
        lintegral (restProdKernel c) (fun rest =>
          indE (lexRank (fun y => s (c, y)) (Fin.cases yu₀ rest)))) = _
    rw [augmentUniformKernel_apply conditional hCond c,
      lintegral_prod (conditional c) uniform01
        (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) restOuterMeas]
  rw [lhsEq, rhsEq]

/-- Posterior-agreement rank uniformity from a disintegration `Disintegrates joint conditional`:
when `proposal` agrees with `conditional` almost everywhere under the observation
marginal, the joint-draw rank experiment `jointDrawRankMeasure joint proposal hProp sMeas L`
is exact `discreteUniform (L + 1)`. -/
@[trust_claim] theorem disintegration_rank_uniform {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    {joint : Measure (Space.product Y C)} (hJoint : Measure.IsProbability joint)
    {conditional proposal : Kernel C Y}
    (hCond : ∀ c, Measure.IsProbability (conditional c))
    (hProp : ∀ c, Measure.IsProbability (proposal c))
    (disint : Measure.Disintegrates joint conditional (Kernel.IsSFinite.ofMarkov hCond))
    (agreeAE : (Measure.secondMarginal joint).AE (fun c => proposal c = conditional c))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L : Nat) :
    jointDrawRankMeasure joint proposal hProp sMeas L =
      discreteUniform (L + 1) := by
  rw [jointDrawRankMeasure_eq_jointProposalRankMeasure hCond hProp disint sMeas L]
  exact joint_proposal_rank_uniform (hJoint.map Prod.snd (Space.second_measurable Y C))
    hCond hProp agreeAE sMeas L

/-- Replicated `M`-trial uniformity: `M` independent replicates of any exact
`discreteUniform (L + 1)` rank experiment follow the product law
`power (discreteUniform (L + 1)) _ M`. -/
@[trust_claim] theorem conditional_rank_replicates_uniform {α : Type u} {β : Type v}
    {C : Space α} {Y : Space β}
    {ν : Measure C} (hν : Measure.IsProbability ν)
    (K : Kernel C Y) (hK : ∀ c, Measure.IsProbability (K c))
    {s : α × β → Carrier} (sMeas : MeasurableMap (Space.product C Y) borel s)
    (L M : Nat) :
    power (ν.bind (conditionalRankKernel K hK sMeas L))
      ((conditional_rank_uniform hν K hK sMeas L) ▸
        Measure.SFinite.ofFinite (discreteUniform_isProbability L).to_finite) M =
      power (discreteUniform (L + 1))
        (Measure.SFinite.ofFinite (discreteUniform_isProbability L).to_finite) M := by
  have eqLaw := conditional_rank_uniform hν K hK sMeas L
  rw [power_eq_finProduct, power_eq_finProduct]
  exact Kernel.finProduct_congr_at M _ _ _ _ () () (fun _ => eqLaw)

end

end Probability.Inference
