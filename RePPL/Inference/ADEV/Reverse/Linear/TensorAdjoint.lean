module

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Carrier.Reduce
public import RePPL.Inference.ADEV.Reverse.Interface
meta import Trust.Claim

@[expose] public section

/-! Finite-sum algebra and axis-routing proofs for bulk tensor linear adjoints.

This module supplies:
1. Finite-sum identities over `Shape.fold` and `List.foldr` (swapping nested
   sums, distributing multiplication, reindexing along a finite bijection, and
   collapsing indicator sums for `scatterAdd` / `gather` adjointness).
2. Index decomposition and reconstruction helpers for `DotGeneralSpec`
   (`castIndex`, `indexJoin`, `getCoord`, `extractAlong`,
   `shapeAlong_eq_of_matchingExtents`), yielding exact bijections for left and
   right `dotGeneral` transposes and closed-form `DotGeneralSpec` adjoint
   specifications (`lhsGradSpec`, `rhsGradSpec`, `rhsGradSwapSpec`) with an
   `O(rank)` canonical-order check that avoids permutation `tabulate` wrappers
   on standard contractions. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Linear.TensorAdjoint

open Probability.Real.Construction
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Reduce
open RePPL.Inference.ADEV.Reverse.Interface

/-! ### Finite-sum algebra over `Dedekind` reals -/

theorem foldr_congr {ι : Type} {f g : ι → base.real}
    (same : ∀ i, f i = g i) :
    (xs : List ι) →
      xs.foldr (fun i s => Dedekind.add (f i) s) Dedekind.zero =
        xs.foldr (fun i s => Dedekind.add (g i) s) Dedekind.zero
  | [] => rfl
  | x :: rest => by
      show Dedekind.add (f x) _ = Dedekind.add (g x) _
      rw [same x, foldr_congr same rest]

theorem foldr_zero {ι : Type} :
    (xs : List ι) →
      xs.foldr (fun (_ : ι) s => Dedekind.add Dedekind.zero s) Dedekind.zero =
        (Dedekind.zero : base.real)
  | [] => rfl
  | _ :: rest => by
      show Dedekind.add Dedekind.zero _ = Dedekind.zero
      rw [foldr_zero rest, Dedekind.add_zero]

theorem foldr_add_split {ι : Type} (f g : ι → base.real) :
    (xs : List ι) →
      xs.foldr (fun i s => Dedekind.add (Dedekind.add (f i) (g i)) s) Dedekind.zero =
        Dedekind.add
          (xs.foldr (fun i s => Dedekind.add (f i) s) Dedekind.zero)
          (xs.foldr (fun i s => Dedekind.add (g i) s) Dedekind.zero)
  | [] => (Dedekind.add_zero Dedekind.zero).symm
  | x :: rest => by
      show Dedekind.add (Dedekind.add (f x) (g x)) _ =
        Dedekind.add (Dedekind.add (f x) _) (Dedekind.add (g x) _)
      rw [foldr_add_split f g rest, Dedekind.add_assoc, Dedekind.add_left_comm (g x),
        ← Dedekind.add_assoc]

theorem foldr_mul_left {ι : Type} (c : base.real) (f : ι → base.real) :
    (xs : List ι) →
      Dedekind.mul c (xs.foldr (fun i s => Dedekind.add (f i) s) Dedekind.zero) =
        xs.foldr (fun i s => Dedekind.add (Dedekind.mul c (f i)) s) Dedekind.zero
  | [] => Dedekind.mul_zero c
  | x :: rest => by
      show Dedekind.mul c (Dedekind.add (f x) _) = Dedekind.add (Dedekind.mul c (f x)) _
      rw [Dedekind.mul_add, foldr_mul_left c f rest]

theorem foldr_mul_right {ι : Type} (f : ι → base.real) (c : base.real) :
    (xs : List ι) →
      Dedekind.mul (xs.foldr (fun i s => Dedekind.add (f i) s) Dedekind.zero) c =
        xs.foldr (fun i s => Dedekind.add (Dedekind.mul (f i) c) s) Dedekind.zero
  | [] => Dedekind.zero_mul c
  | x :: rest => by
      show Dedekind.mul (Dedekind.add (f x) _) c = Dedekind.add (Dedekind.mul (f x) c) _
      rw [Dedekind.add_mul, foldr_mul_right f c rest]

theorem foldr_swap {α β : Type} (f : α → β → base.real) :
    (xs : List α) → (ys : List β) →
      xs.foldr
          (fun a s => Dedekind.add (ys.foldr (fun b t => Dedekind.add (f a b) t) Dedekind.zero) s)
          Dedekind.zero =
        ys.foldr
          (fun b t => Dedekind.add (xs.foldr (fun a s => Dedekind.add (f a b) s) Dedekind.zero) t)
          Dedekind.zero
  | [], ys => (foldr_zero ys).symm
  | x :: rest, ys => by
      show Dedekind.add (ys.foldr (fun b t => Dedekind.add (f x b) t) Dedekind.zero) _ = _
      rw [foldr_swap f rest ys, ← foldr_add_split]
      rfl

theorem foldr_append {ι : Type} (f : ι → base.real) :
    (xs ys : List ι) →
      (xs ++ ys).foldr (fun i s => Dedekind.add (f i) s) Dedekind.zero =
        Dedekind.add
          (xs.foldr (fun i s => Dedekind.add (f i) s) Dedekind.zero)
          (ys.foldr (fun i s => Dedekind.add (f i) s) Dedekind.zero)
  | [], _ => (Dedekind.zero_add _).symm
  | x :: rest, ys => by
      rw [List.cons_append, List.foldr_cons, List.foldr_cons, foldr_append f rest ys,
        Dedekind.add_assoc]

theorem foldr_flatMap {α β : Type} (g : α → List β) (f : β → base.real) :
    (xs : List α) →
      (xs.flatMap g).foldr (fun b s => Dedekind.add (f b) s) Dedekind.zero =
        xs.foldr
          (fun a s => Dedekind.add ((g a).foldr (fun b t => Dedekind.add (f b) t) Dedekind.zero) s)
          Dedekind.zero
  | [] => rfl
  | x :: rest => by
      rw [List.flatMap_cons, foldr_append, foldr_flatMap g f rest]
      rfl

theorem foldr_map {α β : Type} (g : α → β) (f : β → base.real) :
    (xs : List α) →
      (xs.map g).foldr (fun b s => Dedekind.add (f b) s) Dedekind.zero =
        xs.foldr (fun a s => Dedekind.add (f (g a)) s) Dedekind.zero
  | [] => rfl
  | x :: rest => by
      show Dedekind.add (f (g x)) _ = Dedekind.add (f (g x)) _
      rw [foldr_map g f rest]

theorem foldr_erase {β : Type} [BEq β] [LawfulBEq β] (f : β → base.real) (y : β) :
    (ys : List β) →
      y ∈ ys →
      ys.foldr (fun b s => Dedekind.add (f b) s) Dedekind.zero =
        Dedekind.add (f y) ((ys.erase y).foldr (fun b s => Dedekind.add (f b) s) Dedekind.zero)
  | [], h => nomatch h
  | head :: tail, h => by
      by_cases eq : head = y
      · subst eq
        simp only [List.erase_cons_head]
        rfl
      · have hne : (head == y) = false := beq_false_of_ne eq
        have hmem : y ∈ tail := by
          cases List.mem_cons.mp h with
          | inl same => exact absurd same.symm eq
          | inr later => exact later
        simp only [List.erase_cons, hne]
        show Dedekind.add (f head) _ = Dedekind.add (f y) (Dedekind.add (f head) _)
        rw [foldr_erase f y tail hmem, Dedekind.add_left_comm]

theorem foldr_bijection_aux {α β : Type} [BEq β] [LawfulBEq β]
    (fwd : α → β) (h : β → base.real) :
    (xs : List α) → (ys : List β) →
      xs.Nodup →
      ys.Nodup →
      (∀ x ∈ xs, fwd x ∈ ys) →
      (∀ x1 ∈ xs, ∀ x2 ∈ xs, fwd x1 = fwd x2 → x1 = x2) →
      (∀ y ∈ ys, ∃ x ∈ xs, fwd x = y) →
      xs.foldr (fun a s => Dedekind.add (h (fwd a)) s) Dedekind.zero =
        ys.foldr (fun b s => Dedekind.add (h b) s) Dedekind.zero
  | [], ys, _, _, _, _, surj => by
      cases ys with
      | nil => rfl
      | cons y _ =>
          obtain ⟨x, hx, _⟩ := surj y List.mem_cons_self
          exact nomatch hx
  | x :: rest, ys, xNodup, yNodup, mapsInto, inj, surj => by
      have xSplit := List.nodup_cons.mp xNodup
      have fxMem : fwd x ∈ ys := mapsInto x List.mem_cons_self
      rw [foldr_erase h (fwd x) ys fxMem]
      show Dedekind.add (h (fwd x)) _ = Dedekind.add (h (fwd x)) _
      apply congrArg (Dedekind.add (h (fwd x)))
      apply foldr_bijection_aux fwd h rest (ys.erase (fwd x)) xSplit.2 (yNodup.erase (fwd x))
      · intro a ha
        have faMem : fwd a ∈ ys := mapsInto a (List.mem_cons_of_mem _ ha)
        have faNe : fwd a ≠ fwd x := fun same =>
          xSplit.1 (inj a (List.mem_cons_of_mem _ ha) x List.mem_cons_self same ▸ ha)
        exact (List.mem_erase_of_ne faNe).mpr faMem
      · intro a1 ha1 a2 ha2 same
        exact inj a1 (List.mem_cons_of_mem _ ha1) a2 (List.mem_cons_of_mem _ ha2) same
      · intro y hy
        have hyNe : y ≠ fwd x := by
          intro same
          subst same
          exact (List.Nodup.mem_erase_iff yNodup).mp hy |>.1 rfl
        have hyMem : y ∈ ys := List.mem_of_mem_erase hy
        obtain ⟨a, ha, hfa⟩ := surj y hyMem
        cases List.mem_cons.mp ha with
        | inl headEq => exact absurd (headEq ▸ hfa.symm) hyNe
        | inr inRest => exact ⟨a, inRest, hfa⟩

private theorem nodup_map {α β : Type} {f : α → β} (inj : ∀ x y, f x = f y → x = y) :
    {xs : List α} → xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: rest, h => by
      have split := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨?_, nodup_map inj split.2⟩
      intro hm
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      exact split.1 (inj x y hfy.symm ▸ hy)

private theorem nodup_flatMap_prod {α β : Type} :
    (xs : List α) → (ys : List β) → xs.Nodup → ys.Nodup →
    (xs.flatMap fun x => ys.map fun y => (x, y)).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: rest, ys, xNodup, yNodup => by
      have xSplit := List.nodup_cons.mp xNodup
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_, nodup_flatMap_prod rest ys xSplit.2 yNodup, ?_⟩
      · exact nodup_map (fun _ _ h => (Prod.mk.inj h).2) yNodup
      · intro p hp1 q hq2 eq
        subst eq
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨x2, hx2, hmap⟩ := List.mem_flatMap.mp hq2
        obtain ⟨_, _, hpair⟩ := List.mem_map.mp hmap
        exact xSplit.1 ((Prod.mk.inj hpair).1 ▸ hx2)

theorem fold_swap {s1 s2 : Shape} (f : Shape.Index s1 → Shape.Index s2 → base.real) :
    Shape.fold Dedekind.add Dedekind.zero (fun i => Shape.fold Dedekind.add Dedekind.zero (f i)) =
      Shape.fold Dedekind.add Dedekind.zero
        (fun j => Shape.fold Dedekind.add Dedekind.zero (fun i => f i j)) :=
  foldr_swap f (Shape.enumerate s1) (Shape.enumerate s2)

theorem fold_mul_left {shape : Shape} (c : base.real) (f : Shape.Index shape → base.real) :
    Dedekind.mul c (Shape.fold Dedekind.add Dedekind.zero f) =
      Shape.fold Dedekind.add Dedekind.zero (fun i => Dedekind.mul c (f i)) :=
  foldr_mul_left c f (Shape.enumerate shape)

theorem fold_mul_right {shape : Shape} (f : Shape.Index shape → base.real) (c : base.real) :
    Dedekind.mul (Shape.fold Dedekind.add Dedekind.zero f) c =
      Shape.fold Dedekind.add Dedekind.zero (fun i => Dedekind.mul (f i) c) :=
  foldr_mul_right f c (Shape.enumerate shape)

theorem fold_congr {shape : Shape} {f g : Shape.Index shape → base.real}
    (same : ∀ i, f i = g i) :
    Shape.fold Dedekind.add Dedekind.zero f = Shape.fold Dedekind.add Dedekind.zero g :=
  foldr_congr same (Shape.enumerate shape)

/-- Reindex a double `Shape.fold` along a bijection between two pairs of index spaces. -/
theorem fold_pair_bijection {a1 a2 b1 b2 : Shape}
    (fwd : Shape.Index a1 → Shape.Index a2 → Shape.Index b1 × Shape.Index b2)
    (bwd : Shape.Index b1 → Shape.Index b2 → Shape.Index a1 × Shape.Index a2)
    (leftInv : ∀ i j, bwd (fwd i j).1 (fwd i j).2 = (i, j))
    (rightInv : ∀ u v, fwd (bwd u v).1 (bwd u v).2 = (u, v))
    (h : Shape.Index b1 → Shape.Index b2 → base.real) :
    Shape.fold Dedekind.add Dedekind.zero
        (fun i => Shape.fold Dedekind.add Dedekind.zero (fun j => h (fwd i j).1 (fwd i j).2)) =
      Shape.fold Dedekind.add Dedekind.zero
        (fun u => Shape.fold Dedekind.add Dedekind.zero (fun v => h u v)) := by
  letI : DecidableEq (Shape.Index b1) := Shape.decideEq b1
  letI : DecidableEq (Shape.Index b2) := Shape.decideEq b2
  let xs : List (Shape.Index a1 × Shape.Index a2) :=
    (Shape.enumerate a1).flatMap fun i => (Shape.enumerate a2).map fun j => (i, j)
  let ys : List (Shape.Index b1 × Shape.Index b2) :=
    (Shape.enumerate b1).flatMap fun u => (Shape.enumerate b2).map fun v => (u, v)
  have hxNodup : xs.Nodup :=
    nodup_flatMap_prod _ _ (RePPL.Ch.Syntax.Shape.enumerate_nodup a1)
      (RePPL.Ch.Syntax.Shape.enumerate_nodup a2)
  have hyNodup : ys.Nodup :=
    nodup_flatMap_prod _ _ (RePPL.Ch.Syntax.Shape.enumerate_nodup b1)
      (RePPL.Ch.Syntax.Shape.enumerate_nodup b2)
  have hxMem : ∀ p : Shape.Index a1 × Shape.Index a2, p ∈ xs := fun ⟨i, j⟩ =>
    List.mem_flatMap.mpr ⟨i, Shape.mem_enumerate a1 i,
      List.mem_map.mpr ⟨j, Shape.mem_enumerate a2 j, rfl⟩⟩
  have hyMem : ∀ q : Shape.Index b1 × Shape.Index b2, q ∈ ys := fun ⟨u, v⟩ =>
    List.mem_flatMap.mpr ⟨u, Shape.mem_enumerate b1 u,
      List.mem_map.mpr ⟨v, Shape.mem_enumerate b2 v, rfl⟩⟩
  have lhsEq :
      Shape.fold Dedekind.add Dedekind.zero
          (fun i => Shape.fold Dedekind.add Dedekind.zero (fun j => h (fwd i j).1 (fwd i j).2)) =
        xs.foldr (fun p s => Dedekind.add (h (fwd p.1 p.2).1 (fwd p.1 p.2).2) s) Dedekind.zero := by
    rw [foldr_flatMap]
    refine foldr_congr (fun i => ?_) (Shape.enumerate a1)
    rw [foldr_map]
    rfl
  have rhsEq :
      Shape.fold Dedekind.add Dedekind.zero
          (fun u => Shape.fold Dedekind.add Dedekind.zero (fun v => h u v)) =
        ys.foldr (fun q s => Dedekind.add (h q.1 q.2) s) Dedekind.zero := by
    rw [foldr_flatMap]
    refine foldr_congr (fun u => ?_) (Shape.enumerate b1)
    rw [foldr_map]
    rfl
  rw [lhsEq, rhsEq]
  exact foldr_bijection_aux (fun p => fwd p.1 p.2) (fun q => h q.1 q.2) xs ys hxNodup hyNodup
    (fun p _ => hyMem _)
    (fun p1 _ p2 _ same => by
      have h1 := leftInv p1.1 p1.2
      have h2 := leftInv p2.1 p2.2
      rw [same] at h1
      exact h1.symm.trans h2)
    (fun q _ => ⟨bwd q.1 q.2, hxMem _, rightInv q.1 q.2⟩)

/-- `reduceAt .sum .all rfl` agrees with `Shape.fold Dedekind.add Dedekind.zero`. -/
theorem reduceAt_all_eq_fold {shape : Shape}
    (entries : Shape.Index shape → (Ty.real .all).denote base) :
    (base.reduceAt .sum .all rfl entries).val =
      Shape.fold Dedekind.add Dedekind.zero (fun i => (entries i).val) := by
  rw [reduceAt_val (domain := .all) rfl]
  change (Shape.enumerate shape).foldr (fun i s => Dedekind.add (entries i).val s)
      (base.rat 0) =
    (Shape.enumerate shape).foldr (fun i s => Dedekind.add (entries i).val s) Dedekind.zero
  rw [show base.rat 0 = Dedekind.zero from Dedekind.ofRat_zero]

/-! ### `scatterAdd` and `gather` adjointness -/

theorem fold_indicator {targetShape : Shape} (target : Shape.Index targetShape)
    (val : Shape.Index targetShape → base.real) :
    Shape.fold Dedekind.add Dedekind.zero
        (fun position =>
          if Shape.indexEqual targetShape target position then val position else Dedekind.zero) =
      val target := by
  have single :
      ∀ (entries : List (Shape.Index targetShape)),
        entries.Nodup →
        (target ∈ entries →
          entries.foldr
            (fun position s => Dedekind.add
              (if Shape.indexEqual targetShape target position then val position else Dedekind.zero) s)
            Dedekind.zero = val target) ∧
        (target ∉ entries →
          entries.foldr
            (fun position s => Dedekind.add
              (if Shape.indexEqual targetShape target position then val position else Dedekind.zero) s)
            Dedekind.zero = Dedekind.zero) := by
    intro entries
    induction entries with
    | nil =>
        intro _
        exact ⟨(fun h => nomatch h), (fun _ => rfl)⟩
    | cons head tail ih =>
        intro nodup
        have split := List.nodup_cons.mp nodup
        have tailRes := ih split.2
        refine ⟨fun hmem => ?_, fun hnot => ?_⟩
        · show Dedekind.add
              (if Shape.indexEqual targetShape target head then val head else Dedekind.zero) _ =
            val target
          by_cases heq : target = head
          · subst heq
            rw [Shape.indexEqual_iff.mpr rfl, ite_eq_left rfl, tailRes.2 split.1, Dedekind.add_zero]
          · have hfalse : Shape.indexEqual targetShape target head = false :=
              Bool.eq_false_iff.mpr fun h => heq (Shape.indexEqual_iff.mp h)
            have hinTail : target ∈ tail := by
              cases List.mem_cons.mp hmem with
              | inl h => exact absurd h heq
              | inr h => exact h
            rw [hfalse, ite_eq_right (by decide), tailRes.1 hinTail, Dedekind.zero_add]
        · show Dedekind.add
              (if Shape.indexEqual targetShape target head then val head else Dedekind.zero) _ =
            Dedekind.zero
          have hne : target ≠ head := fun h => hnot (List.mem_cons.mpr (Or.inl h))
          have hnotTail : target ∉ tail := fun h => hnot (List.mem_cons_of_mem _ h)
          have hfalse : Shape.indexEqual targetShape target head = false :=
            Bool.eq_false_iff.mpr fun h => hne (Shape.indexEqual_iff.mp h)
          rw [hfalse, ite_eq_right (by decide), tailRes.2 hnotTail, Dedekind.add_zero]
  exact (single (Shape.enumerate targetShape)
    (RePPL.Ch.Syntax.Shape.enumerate_nodup targetShape)).1 (Shape.mem_enumerate targetShape target)

/-- Scalar sum adjointness between `scatterAdd` into `updates` and `gather` at `indices`. -/
@[trust_claim] theorem scatterAdd_sum_adjoint {targetShape updateShape : Shape}
    (indices : Shape.Index updateShape → Shape.Index targetShape)
    (dUpdates : Shape.Index updateShape → base.real)
    (dTarget : Shape.Index targetShape → base.real) :
    Shape.fold Dedekind.add Dedekind.zero
        (fun position =>
          Dedekind.mul
            (Shape.fold Dedekind.add Dedekind.zero fun u =>
              if Shape.indexEqual targetShape (indices u) position then dUpdates u else Dedekind.zero)
            (dTarget position)) =
      Shape.fold Dedekind.add Dedekind.zero fun u =>
        Dedekind.mul (dUpdates u) (dTarget (indices u)) := by
  have distribute :
      Shape.fold Dedekind.add Dedekind.zero
          (fun position =>
            Dedekind.mul
              (Shape.fold Dedekind.add Dedekind.zero fun u =>
                if Shape.indexEqual targetShape (indices u) position then dUpdates u else Dedekind.zero)
              (dTarget position)) =
        Shape.fold Dedekind.add Dedekind.zero
          (fun position =>
            Shape.fold Dedekind.add Dedekind.zero fun u =>
              if Shape.indexEqual targetShape (indices u) position then
                Dedekind.mul (dUpdates u) (dTarget position)
              else Dedekind.zero) := by
    refine fold_congr fun position => ?_
    rw [fold_mul_right]
    refine fold_congr fun u => ?_
    cases Shape.indexEqual targetShape (indices u) position
    · exact Dedekind.zero_mul _
    · rfl
  rw [distribute, fold_swap]
  refine fold_congr fun u => ?_
  exact fold_indicator (indices u) (fun position => Dedekind.mul (dUpdates u) (dTarget position))

/-! ### `Shape.Index` casting, joining, coordinate extraction, and `DotGeneralSpec` routing -/

/-- Cast a `Shape.Index` along a shape equality. -/
def castIndex {s1 s2 : Shape} (h : s1 = s2) (i : Shape.Index s1) : Shape.Index s2 :=
  h ▸ i

theorem castIndex_refl {s : Shape} (h : s = s) (i : Shape.Index s) :
    castIndex h i = i :=
  rfl

theorem castIndex_trans {s1 s2 s3 : Shape} (h12 : s1 = s2) (h23 : s2 = s3) (i : Shape.Index s1) :
    castIndex h23 (castIndex h12 i) = castIndex (h12.trans h23) i := by
  cases h12
  cases h23
  rfl

theorem castIndex_symm_cancel {s1 s2 : Shape} (h : s1 = s2) (i : Shape.Index s1) :
    castIndex h.symm (castIndex h i) = i := by
  cases h
  rfl

theorem castIndex_cancel_symm {s1 s2 : Shape} (h : s1 = s2) (i : Shape.Index s2) :
    castIndex h (castIndex h.symm i) = i := by
  cases h
  rfl

theorem castIndex_cancel {s1 s2 : Shape} (h1 : s1 = s2) (h2 : s2 = s1) (i : Shape.Index s1) :
    castIndex h2 (castIndex h1 i) = i := by
  cases h1
  rfl

theorem castIndex_trans3 {s1 s2 s3 s4 : Shape}
    (h12 : s1 = s2) (h23 : s2 = s3) (h34 : s3 = s4) (h14 : s1 = s4) (i : Shape.Index s1) :
    castIndex h34 (castIndex h23 (castIndex h12 i)) = castIndex h14 i := by
  cases h12
  cases h23
  cases h34
  rfl

theorem castIndex_cons {d1 d2 : Nat} {t1 t2 : Shape}
    (hd : d1 = d2) (ht : t1 = t2) (c : Fin d1) (tail : Shape.Index t1) :
    castIndex (congrBoth List.cons hd ht) (c, tail) = (hd ▸ c, castIndex ht tail) := by
  cases hd
  cases ht
  rfl

theorem fin_cast_val {n m : Nat} (h : n = m) (x : Fin n) :
    (h ▸ x : Fin m).val = x.val := by
  cases h
  rfl

/-- Join indices of two concatenated shapes (inverse to `DotGeneralSpec.indexSplit`). -/
def indexJoin : {left right : Shape} → Shape.Index left → Shape.Index right →
    Shape.Index (left ++ right)
  | [], _, (), r => r
  | _ :: _, _, (c, l), r => (c, indexJoin l r)

theorem indexSplit_join :
    {left right : Shape} → (l : Shape.Index left) → (r : Shape.Index right) →
    DotGeneralSpec.indexSplit (indexJoin l r) = (l, r)
  | [], _, (), _ => rfl
  | _ :: _, _, (c, l), r => by
      simp only [indexJoin, DotGeneralSpec.indexSplit, indexSplit_join l r]

theorem indexJoin_split :
    {left right : Shape} → (idx : Shape.Index (left ++ right)) →
    indexJoin (DotGeneralSpec.indexSplit (left := left) (right := right) idx).1
      (DotGeneralSpec.indexSplit (left := left) (right := right) idx).2 = idx
  | [], _, _ => rfl
  | _ :: _, _, (c, rest) => by
      simp only [DotGeneralSpec.indexSplit, indexJoin]
      exact congrArg (Prod.mk c) (indexJoin_split rest)

/-- Read a single axis coordinate from a `Shape.Index` (inverse to `DotGeneralSpec.ofCoords`). -/
def getCoord : (shape : Shape) → Shape.Index shape →
    (axis : Fin shape.length) → Fin (shape.getD axis.val 0)
  | _ :: _, (c, _), ⟨0, _⟩ => c
  | _ :: rest, (_, tail), ⟨axis + 1, h⟩ => getCoord rest tail ⟨axis, Nat.lt_of_succ_lt_succ h⟩

theorem getCoord_val_congr (shape : Shape) (idx : Shape.Index shape)
    {k1 k2 : Nat} (hk1 : k1 < shape.length) (hk2 : k2 < shape.length) (h : k1 = k2) :
    (getCoord shape idx ⟨k1, hk1⟩).val = (getCoord shape idx ⟨k2, hk2⟩).val := by
  subst h
  rfl

theorem getCoord_ofCoords :
    (shape : Shape) →
    (f : (axis : Fin shape.length) → Fin (shape.getD axis.val 0)) →
    (axis : Fin shape.length) →
    getCoord shape (DotGeneralSpec.ofCoords shape f) axis = f axis
  | _ :: _, _, ⟨0, _⟩ => rfl
  | _ :: rest, f, ⟨axis + 1, h⟩ =>
      getCoord_ofCoords rest (fun a => f ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩)
        ⟨axis, Nat.lt_of_succ_lt_succ h⟩

theorem ofCoords_getCoord :
    (shape : Shape) → (idx : Shape.Index shape) →
    DotGeneralSpec.ofCoords shape (getCoord shape idx) = idx
  | [], () => rfl
  | _ :: rest, (c, tail) => congrArg (Prod.mk c) (ofCoords_getCoord rest tail)

theorem index_ext_getCoord {shape : Shape} {i j : Shape.Index shape}
    (h : ∀ axis : Fin shape.length, getCoord shape i axis = getCoord shape j axis) :
    i = j := by
  rw [← ofCoords_getCoord shape i, ← ofCoords_getCoord shape j]
  exact congrArg (DotGeneralSpec.ofCoords shape) (funext h)

/-- Extract the coordinates along `axes` from an index of `shape`. -/
def extractAlong (shape : Shape) (idx : Shape.Index shape) :
    (axes : List Nat) → (∀ a ∈ axes, a < shape.length) →
    Shape.Index (DotGeneralSpec.shapeAlong shape axes)
  | [], _ => ()
  | axis :: rest, h =>
      (getCoord shape idx ⟨axis, h axis List.mem_cons_self⟩,
        extractAlong shape idx rest (fun a ha => h a (List.mem_cons_of_mem _ ha)))

private theorem axesDistinctIn_go_bounds {rank : Nat} :
    (seen axes : List Nat) →
    DotGeneralSpec.axesDistinctIn.go rank seen axes = true →
    (∀ a ∈ axes, a < rank) ∧ (∀ a ∈ axes, a ∉ seen) ∧ axes.Nodup
  | _, [], _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), List.nodup_nil⟩
  | seen, axis :: rest, h => by
      simp only [DotGeneralSpec.axesDistinctIn.go, Bool.and_eq_true, decide_eq_true_eq] at h
      have hNotSeen : axis ∉ seen := by
        intro hm
        have hElem : seen.contains axis = true := by
          simp only [List.contains_eq_mem, decide_eq_true_eq]
          exact hm
        rw [hElem] at h
        exact Bool.false_ne_true h.1.2
      have ⟨hBounds, hDisj, hNodup⟩ := axesDistinctIn_go_bounds (axis :: seen) rest h.2
      refine ⟨?_, ?_, List.nodup_cons.mpr ⟨?_, hNodup⟩⟩
      · intro a ha
        cases List.mem_cons.mp ha with
        | inl eq => exact eq ▸ h.1.1
        | inr hr => exact hBounds a hr
      · intro a ha
        cases List.mem_cons.mp ha with
        | inl eq => exact eq ▸ hNotSeen
        | inr hr => exact fun hs => hDisj a hr (List.mem_cons_of_mem _ hs)
      · intro hr
        exact hDisj axis hr List.mem_cons_self

theorem axesDistinctIn_bounds {rank : Nat} {axes : List Nat}
    (h : DotGeneralSpec.axesDistinctIn rank axes = true) :
    (∀ a ∈ axes, a < rank) ∧ axes.Nodup :=
  let ⟨hb, _, hn⟩ := axesDistinctIn_go_bounds [] axes h
  ⟨hb, hn⟩

theorem lhsAxesDistinct_of_valid {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    DotGeneralSpec.axesDistinctIn lhsShape.length (spec.lhsBatch ++ spec.lhsContract) = true := by
  have hv := DotGeneralSpec.validShapes_of_outputShape? valid
  simp only [DotGeneralSpec.validShapes, Bool.and_eq_true] at hv
  exact hv.1.1.1

theorem rhsAxesDistinct_of_valid {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    DotGeneralSpec.axesDistinctIn rhsShape.length (spec.rhsBatch ++ spec.rhsContract) = true := by
  have hv := DotGeneralSpec.validShapes_of_outputShape? valid
  simp only [DotGeneralSpec.validShapes, Bool.and_eq_true] at hv
  exact hv.1.1.2

theorem lhsBatch_bounds {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    ∀ a ∈ spec.lhsBatch, a < lhsShape.length := fun a ha =>
  (axesDistinctIn_bounds (lhsAxesDistinct_of_valid valid)).1 a (List.mem_append_left _ ha)

theorem lhsContract_bounds {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    ∀ a ∈ spec.lhsContract, a < lhsShape.length := fun a ha =>
  (axesDistinctIn_bounds (lhsAxesDistinct_of_valid valid)).1 a (List.mem_append_right _ ha)

theorem rhsBatch_bounds {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    ∀ a ∈ spec.rhsBatch, a < rhsShape.length := fun a ha =>
  (axesDistinctIn_bounds (rhsAxesDistinct_of_valid valid)).1 a (List.mem_append_left _ ha)

theorem rhsContract_bounds {spec : DotGeneralSpec} {lhsShape rhsShape outShape : Shape}
    (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    ∀ a ∈ spec.rhsContract, a < rhsShape.length := fun a ha =>
  (axesDistinctIn_bounds (rhsAxesDistinct_of_valid valid)).1 a (List.mem_append_right _ ha)

theorem freeAxes_bounds (rank : Nat) (used : List Nat) :
    ∀ a ∈ DotGeneralSpec.freeAxes rank used, a < rank := by
  intro a ha
  simp only [DotGeneralSpec.freeAxes, List.mem_filter, List.mem_range] at ha
  exact ha.1

theorem freeAxes_nodup (rank : Nat) (used : List Nat) :
    (DotGeneralSpec.freeAxes rank used).Nodup :=
  List.nodup_range.filter _

theorem mem_freeAxes_iff {rank : Nat} {used : List Nat} {a : Nat} :
    a ∈ DotGeneralSpec.freeAxes rank used ↔ a < rank ∧ a ∉ used := by
  simp only [DotGeneralSpec.freeAxes, List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not]

theorem shapeAlong_eq_of_matchingExtents {lhsShape rhsShape : Shape} :
    {lhsAxes rhsAxes : List Nat} →
    DotGeneralSpec.matchingExtents lhsShape rhsShape lhsAxes rhsAxes = true →
    DotGeneralSpec.shapeAlong lhsShape lhsAxes = DotGeneralSpec.shapeAlong rhsShape rhsAxes
  | [], [], _ => rfl
  | _ :: _, _ :: _, h =>
      let ⟨heq, htail⟩ := DotGeneralSpec.matchingExtents_head h
      congrBoth List.cons heq (shapeAlong_eq_of_matchingExtents htail)
  | [], _ :: _, h => absurd h (by simp [DotGeneralSpec.matchingExtents])
  | _ :: _, [], h => absurd h (by simp [DotGeneralSpec.matchingExtents])

theorem findAxisCoord_extractAlong {shape : Shape} (idx : Shape.Index shape)
    (target : Fin shape.length) :
    (axes : List Nat) → (hBounds : ∀ a ∈ axes, a < shape.length) →
    target.val ∈ axes →
    DotGeneralSpec.findAxisCoord shape target.val axes (extractAlong shape idx axes hBounds) =
      some (getCoord shape idx target)
  | [], _, hmem => nomatch hmem
  | axis :: rest, hBounds, hmem => by
      simp only [extractAlong, DotGeneralSpec.findAxisCoord]
      by_cases eq : axis = target.val
      · subst eq
        exact dite_eq_left rfl
      · rw [dite_eq_right eq]
        have inRest : target.val ∈ rest := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm eq
          | inr h => exact h
        exact findAxisCoord_extractAlong idx target rest _ inRest

theorem findAxisCoord_get_mem {shape : Shape} (axes : List Nat) (hNodup : axes.Nodup)
    (hBounds : ∀ a ∈ axes, a < shape.length) (coords : Shape.Index (DotGeneralSpec.shapeAlong shape axes)) :
    (a : Nat) → (ha : a ∈ axes) →
    ∃ c, DotGeneralSpec.findAxisCoord shape a axes coords = some c := by
  induction axes with
  | nil => intro _ ha; exact nomatch ha
  | cons head tail ih =>
      intro a ha
      rcases coords with ⟨c0, rest⟩
      simp only [DotGeneralSpec.findAxisCoord]
      by_cases eq : head = a
      · subst eq
        exact ⟨c0, dite_eq_left rfl⟩
      · rw [dite_eq_right eq]
        have inTail : a ∈ tail := by
          cases List.mem_cons.mp ha with
          | inl h => exact absurd h.symm eq
          | inr h => exact h
        exact ih (List.nodup_cons.mp hNodup).2 (fun x hx => hBounds x (List.mem_cons_of_mem _ hx))
          rest a inTail

theorem extractAlong_of_findAxisCoord {shape : Shape}
    (f : (axis : Fin shape.length) → Fin (shape.getD axis.val 0)) :
    (axes : List Nat) → (hNodup : axes.Nodup) → (hBounds : ∀ a ∈ axes, a < shape.length) →
    (coords : Shape.Index (DotGeneralSpec.shapeAlong shape axes)) →
    (∀ (axis : Fin shape.length), axis.val ∈ axes →
      DotGeneralSpec.findAxisCoord shape axis.val axes coords = some (f axis)) →
    extractAlong shape (DotGeneralSpec.ofCoords shape f) axes hBounds = coords
  | [], _, _, (), _ => rfl
  | axis :: rest, hNodup, hBounds, (c0, tailCoords), hMatch => by
      have split := List.nodup_cons.mp hNodup
      simp only [extractAlong, getCoord_ofCoords]
      have hHead := hMatch ⟨axis, hBounds axis List.mem_cons_self⟩ List.mem_cons_self
      simp only [DotGeneralSpec.findAxisCoord, dite_true] at hHead
      have hc : f ⟨axis, hBounds axis List.mem_cons_self⟩ = c0 := (Option.some.inj hHead).symm
      refine Prod.ext hc ?_
      refine extractAlong_of_findAxisCoord f rest split.2 _ tailCoords fun a ha => ?_
      have hne : axis ≠ a.val := fun eq => split.1 (eq ▸ ha)
      have hTail := hMatch a (List.mem_cons_of_mem _ ha)
      simp only [DotGeneralSpec.findAxisCoord] at hTail
      rw [dite_eq_right hne] at hTail
      exact hTail

theorem findPairedAxisCoord_eq_findAxisCoord {lhsShape rhsShape : Shape} (target : Nat) :
    (lhsAxes rhsAxes : List Nat) →
    (hmatch : DotGeneralSpec.matchingExtents lhsShape rhsShape lhsAxes rhsAxes = true) →
    (coords : Shape.Index (DotGeneralSpec.shapeAlong lhsShape lhsAxes)) →
    DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape target lhsAxes rhsAxes hmatch coords =
      DotGeneralSpec.findAxisCoord rhsShape target rhsAxes
        (castIndex (shapeAlong_eq_of_matchingExtents hmatch) coords)
  | [], [], _, () => rfl
  | a :: as, b :: bs, hmatch, (c, tail) => by
      have ⟨heq, htail⟩ := DotGeneralSpec.matchingExtents_head hmatch
      have hTailShape : DotGeneralSpec.shapeAlong lhsShape as = DotGeneralSpec.shapeAlong rhsShape bs :=
        shapeAlong_eq_of_matchingExtents htail
      have hcast :
          castIndex (shapeAlong_eq_of_matchingExtents hmatch) (c, tail) =
            (Fin.cast heq c, castIndex hTailShape tail) := by
        have h1 := castIndex_cons heq hTailShape c tail
        refine h1.trans (Prod.ext (Fin.ext (fin_cast_val heq c)) rfl)
      rw [hcast]
      simp only [DotGeneralSpec.findPairedAxisCoord, DotGeneralSpec.findAxisCoord]
      by_cases hb : b = target
      · subst hb
        rw [dite_eq_left rfl, dite_eq_left rfl]
        congr 1
        apply Fin.ext
        rw [fin_cast_val]
        rfl
      · rw [dite_eq_right hb, dite_eq_right hb]
        exact findPairedAxisCoord_eq_findAxisCoord target as bs htail tail
  | [], _ :: _, hmatch, _ => absurd hmatch (by simp [DotGeneralSpec.matchingExtents])
  | _ :: _, [], hmatch, _ => absurd hmatch (by simp [DotGeneralSpec.matchingExtents])

/-! ### Coordinate reading lemmas for `DotGeneralSpec.lhsIndex` and `rhsIndex` -/

theorem getCoord_lhsIndex_batch {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape))
    (axis : Fin lhsShape.length) (hb : axis.val ∈ spec.lhsBatch) :
    some (getCoord lhsShape (spec.lhsIndex valid outIdx kIdx) axis) =
      DotGeneralSpec.findAxisCoord lhsShape axis.val spec.lhsBatch
        (DotGeneralSpec.indexSplit
          (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)).1 := by
  have hDist := (axesDistinctIn_bounds (lhsAxesDistinct_of_valid valid)).2
  have hBatchNodup : spec.lhsBatch.Nodup := (List.nodup_append.mp hDist).1
  let s1 := DotGeneralSpec.indexSplit
    (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)
  obtain ⟨c, hc⟩ := findAxisCoord_get_mem spec.lhsBatch hBatchNodup (lhsBatch_bounds valid)
    s1.1 axis.val hb
  unfold DotGeneralSpec.lhsIndex
  rw [getCoord_ofCoords]
  split
  · rename_i coord hcoord
    exact hcoord.symm
  · rename_i hnone
    exact absurd (hnone.symm.trans hc) (by simp)

theorem getCoord_lhsIndex_contract {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape))
    (axis : Fin lhsShape.length) (hc : axis.val ∈ spec.lhsContract) :
    some (getCoord lhsShape (spec.lhsIndex valid outIdx kIdx) axis) =
      DotGeneralSpec.findAxisCoord lhsShape axis.val spec.lhsContract kIdx := by
  have hDist := (axesDistinctIn_bounds (lhsAxesDistinct_of_valid valid)).2
  have hContractNodup : spec.lhsContract.Nodup := (List.nodup_append.mp hDist).2.1
  have hNotB : axis.val ∉ spec.lhsBatch :=
    fun hb => (List.nodup_append.mp hDist).2.2 axis.val hb axis.val hc rfl
  let s1 := DotGeneralSpec.indexSplit
    (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)
  have hBNone : DotGeneralSpec.findAxisCoord lhsShape axis.val spec.lhsBatch s1.1 = none :=
    (DotGeneralSpec.findAxisCoord_none_iff lhsShape axis.val spec.lhsBatch s1.1).mpr hNotB
  obtain ⟨c, hfc⟩ := findAxisCoord_get_mem spec.lhsContract hContractNodup (lhsContract_bounds valid)
    kIdx axis.val hc
  unfold DotGeneralSpec.lhsIndex
  rw [getCoord_ofCoords]
  split
  · rename_i coord hcoord
    exact absurd (hcoord.symm.trans hBNone) (by simp)
  · split
    · rename_i coord hcoord
      exact hcoord.symm
    · rename_i hnone
      exact absurd (hnone.symm.trans hfc) (by simp)

theorem getCoord_lhsIndex_free {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape))
    (axis : Fin lhsShape.length) (hf : axis.val ∈ spec.lhsFreeAxes lhsShape) :
    some (getCoord lhsShape (spec.lhsIndex valid outIdx kIdx) axis) =
      DotGeneralSpec.findAxisCoord lhsShape axis.val (spec.lhsFreeAxes lhsShape)
        (DotGeneralSpec.indexSplit
          (DotGeneralSpec.indexSplit
            (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)).2).1 := by
  have ⟨_, hNotUsed⟩ := mem_freeAxes_iff.mp hf
  have hNotB : axis.val ∉ spec.lhsBatch := fun hb => hNotUsed (List.mem_append_left _ hb)
  have hNotC : axis.val ∉ spec.lhsContract := fun hc => hNotUsed (List.mem_append_right _ hc)
  let s1 := DotGeneralSpec.indexSplit
    (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)
  let s2 := DotGeneralSpec.indexSplit s1.2
  have hBNone : DotGeneralSpec.findAxisCoord lhsShape axis.val spec.lhsBatch s1.1 = none :=
    (DotGeneralSpec.findAxisCoord_none_iff lhsShape axis.val spec.lhsBatch s1.1).mpr hNotB
  have hCNone : DotGeneralSpec.findAxisCoord lhsShape axis.val spec.lhsContract kIdx = none :=
    (DotGeneralSpec.findAxisCoord_none_iff lhsShape axis.val spec.lhsContract kIdx).mpr hNotC
  obtain ⟨c, hff⟩ := findAxisCoord_get_mem (spec.lhsFreeAxes lhsShape) (freeAxes_nodup _ _)
    (freeAxes_bounds lhsShape.length _) s2.1 axis.val hf
  unfold DotGeneralSpec.lhsIndex
  rw [getCoord_ofCoords]
  split
  · rename_i coord hcoord
    exact absurd (hcoord.symm.trans hBNone) (by simp)
  · split
    · rename_i coord hcoord
      exact absurd (hcoord.symm.trans hCNone) (by simp)
    · split
      · rename_i coord hcoord
        exact hcoord.symm
      · rename_i hnone
        exact absurd (hnone.symm.trans hff) (by simp)

theorem getCoord_rhsIndex_batch {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape))
    (axis : Fin rhsShape.length) (hb : axis.val ∈ spec.rhsBatch) :
    some (getCoord rhsShape (spec.rhsIndex valid outIdx kIdx) axis) =
      DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape axis.val spec.lhsBatch spec.rhsBatch
        (DotGeneralSpec.matchingBatch_of_valid valid)
        (DotGeneralSpec.indexSplit
          (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)).1 := by
  have hBatchMatch := DotGeneralSpec.matchingBatch_of_valid valid
  have hDist := (axesDistinctIn_bounds (rhsAxesDistinct_of_valid valid)).2
  have hBatchNodup : spec.rhsBatch.Nodup := (List.nodup_append.mp hDist).1
  let s1 := DotGeneralSpec.indexSplit
    (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)
  obtain ⟨c, hc⟩ := findAxisCoord_get_mem spec.rhsBatch hBatchNodup (rhsBatch_bounds valid)
    (castIndex (shapeAlong_eq_of_matchingExtents hBatchMatch) s1.1) axis.val hb
  have hPaired : DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape axis.val
      spec.lhsBatch spec.rhsBatch hBatchMatch s1.1 = some c :=
    (findPairedAxisCoord_eq_findAxisCoord axis.val spec.lhsBatch spec.rhsBatch hBatchMatch s1.1).trans hc
  unfold DotGeneralSpec.rhsIndex
  rw [getCoord_ofCoords]
  split
  · rename_i coord hcoord
    exact hcoord.symm
  · rename_i hnone
    exact absurd (hnone.symm.trans hPaired) (by simp)

theorem getCoord_rhsIndex_contract {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape))
    (axis : Fin rhsShape.length) (hc : axis.val ∈ spec.rhsContract) :
    some (getCoord rhsShape (spec.rhsIndex valid outIdx kIdx) axis) =
      DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape axis.val spec.lhsContract spec.rhsContract
        (DotGeneralSpec.matchingContract_of_valid valid) kIdx := by
  have hBatchMatch := DotGeneralSpec.matchingBatch_of_valid valid
  have hContractMatch := DotGeneralSpec.matchingContract_of_valid valid
  have hDist := (axesDistinctIn_bounds (rhsAxesDistinct_of_valid valid)).2
  have hContractNodup : spec.rhsContract.Nodup := (List.nodup_append.mp hDist).2.1
  have hNotB : axis.val ∉ spec.rhsBatch :=
    fun hb => (List.nodup_append.mp hDist).2.2 axis.val hb axis.val hc rfl
  let s1 := DotGeneralSpec.indexSplit
    (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)
  have hBNone : DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape axis.val
      spec.lhsBatch spec.rhsBatch hBatchMatch s1.1 = none :=
    (DotGeneralSpec.findPairedAxisCoord_none_iff ..).mpr hNotB
  obtain ⟨c, hfc⟩ := findAxisCoord_get_mem spec.rhsContract hContractNodup (rhsContract_bounds valid)
    (castIndex (shapeAlong_eq_of_matchingExtents hContractMatch) kIdx) axis.val hc
  have hPaired : DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape axis.val
      spec.lhsContract spec.rhsContract hContractMatch kIdx = some c :=
    (findPairedAxisCoord_eq_findAxisCoord axis.val spec.lhsContract spec.rhsContract hContractMatch kIdx).trans hfc
  unfold DotGeneralSpec.rhsIndex
  rw [getCoord_ofCoords]
  split
  · rename_i coord hcoord
    exact absurd (hcoord.symm.trans hBNone) (by simp)
  · split
    · rename_i coord hcoord
      exact hcoord.symm
    · rename_i hnone
      exact absurd (hnone.symm.trans hPaired) (by simp)

theorem getCoord_rhsIndex_free {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape))
    (axis : Fin rhsShape.length) (hf : axis.val ∈ spec.rhsFreeAxes rhsShape) :
    some (getCoord rhsShape (spec.rhsIndex valid outIdx kIdx) axis) =
      DotGeneralSpec.findAxisCoord rhsShape axis.val (spec.rhsFreeAxes rhsShape)
        (DotGeneralSpec.indexSplit
          (DotGeneralSpec.indexSplit
            (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)).2).2 := by
  have hBatchMatch := DotGeneralSpec.matchingBatch_of_valid valid
  have hContractMatch := DotGeneralSpec.matchingContract_of_valid valid
  have ⟨_, hNotUsed⟩ := mem_freeAxes_iff.mp hf
  have hNotB : axis.val ∉ spec.rhsBatch := fun hb => hNotUsed (List.mem_append_left _ hb)
  have hNotC : axis.val ∉ spec.rhsContract := fun hc => hNotUsed (List.mem_append_right _ hc)
  let s1 := DotGeneralSpec.indexSplit
    (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)
  let s2 := DotGeneralSpec.indexSplit s1.2
  have hBNone : DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape axis.val
      spec.lhsBatch spec.rhsBatch hBatchMatch s1.1 = none :=
    (DotGeneralSpec.findPairedAxisCoord_none_iff ..).mpr hNotB
  have hCNone : DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape axis.val
      spec.lhsContract spec.rhsContract hContractMatch kIdx = none :=
    (DotGeneralSpec.findPairedAxisCoord_none_iff ..).mpr hNotC
  obtain ⟨c, hff⟩ := findAxisCoord_get_mem (spec.rhsFreeAxes rhsShape) (freeAxes_nodup _ _)
    (freeAxes_bounds rhsShape.length _) s2.2 axis.val hf
  unfold DotGeneralSpec.rhsIndex
  rw [getCoord_ofCoords]
  split
  · rename_i coord hcoord
    exact absurd (hcoord.symm.trans hBNone) (by simp)
  · split
    · rename_i coord hcoord
      exact absurd (hcoord.symm.trans hCNone) (by simp)
    · split
      · rename_i coord hcoord
        exact hcoord.symm
      · rename_i hnone
        exact absurd (hnone.symm.trans hff) (by simp)

/-! ### Left and right `DotGeneralSpec` index bijections -/

/-- Inverse routing for left-operand transpose: map `(lhsIdx, rhsFreeIdx)` to
`(outIdx, contractIdx)`. -/
def bwdL {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (lhsIdx : Shape.Index lhsShape) (rFreeIdx : Shape.Index (spec.rhsFreeShape rhsShape)) :
    Shape.Index outShape × Shape.Index (spec.contractShape lhsShape) :=
  let batchIdx := extractAlong lhsShape lhsIdx spec.lhsBatch (lhsBatch_bounds valid)
  let kIdx := extractAlong lhsShape lhsIdx spec.lhsContract (lhsContract_bounds valid)
  let lFreeIdx := extractAlong lhsShape lhsIdx (spec.lhsFreeAxes lhsShape)
    (freeAxes_bounds lhsShape.length _)
  let outIdx : Shape.Index outShape :=
    castIndex (DotGeneralSpec.outputShape_of_outputShape? valid)
      (indexJoin batchIdx (indexJoin lFreeIdx rFreeIdx))
  (outIdx, kIdx)

/-- Forward routing for left-operand transpose: map `(outIdx, contractIdx)` to
`(lhsIdx, rhsFreeIdx)`. -/
def fwdL {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape)) :
    Shape.Index lhsShape × Shape.Index (spec.rhsFreeShape rhsShape) :=
  let s1 := DotGeneralSpec.indexSplit
    (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)
  let s2 := DotGeneralSpec.indexSplit s1.2
  (spec.lhsIndex valid outIdx kIdx, s2.2)

theorem bwdL_fwdL {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape)) :
    bwdL spec valid (fwdL spec valid outIdx kIdx).1 (fwdL spec valid outIdx kIdx).2 = (outIdx, kIdx) := by
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  have hDist := (axesDistinctIn_bounds (lhsAxesDistinct_of_valid valid)).2
  have hBatchNodup : spec.lhsBatch.Nodup := (List.nodup_append.mp hDist).1
  have hContractNodup : spec.lhsContract.Nodup := (List.nodup_append.mp hDist).2.1
  let s1 := DotGeneralSpec.indexSplit (castIndex hOutEq.symm outIdx)
  let s2 := DotGeneralSpec.indexSplit s1.2
  have hBatchExt : extractAlong lhsShape (spec.lhsIndex valid outIdx kIdx) spec.lhsBatch
      (lhsBatch_bounds valid) = s1.1 := by
    rw [← ofCoords_getCoord lhsShape (spec.lhsIndex valid outIdx kIdx)]
    exact extractAlong_of_findAxisCoord _ spec.lhsBatch hBatchNodup (lhsBatch_bounds valid) s1.1
      fun axis ha => (getCoord_lhsIndex_batch spec valid outIdx kIdx axis ha).symm
  have hContractExt : extractAlong lhsShape (spec.lhsIndex valid outIdx kIdx) spec.lhsContract
      (lhsContract_bounds valid) = kIdx := by
    rw [← ofCoords_getCoord lhsShape (spec.lhsIndex valid outIdx kIdx)]
    exact extractAlong_of_findAxisCoord _ spec.lhsContract hContractNodup (lhsContract_bounds valid) kIdx
      fun axis ha => (getCoord_lhsIndex_contract spec valid outIdx kIdx axis ha).symm
  have hFreeExt : extractAlong lhsShape (spec.lhsIndex valid outIdx kIdx) (spec.lhsFreeAxes lhsShape)
      (freeAxes_bounds lhsShape.length _) = s2.1 := by
    rw [← ofCoords_getCoord lhsShape (spec.lhsIndex valid outIdx kIdx)]
    exact extractAlong_of_findAxisCoord _ (spec.lhsFreeAxes lhsShape) (freeAxes_nodup _ _)
      (freeAxes_bounds lhsShape.length _) s2.1
      fun axis ha => (getCoord_lhsIndex_free spec valid outIdx kIdx axis ha).symm
  simp only [bwdL, fwdL, hBatchExt, hContractExt, hFreeExt]
  refine Prod.ext ?_ rfl
  change castIndex hOutEq (indexJoin s1.1 (indexJoin s2.1 s2.2)) = outIdx
  rw [indexJoin_split s1.2, indexJoin_split (castIndex hOutEq.symm outIdx)]
  exact castIndex_cancel _ _ outIdx

theorem fwdL_bwdL {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (lhsIdx : Shape.Index lhsShape) (rFreeIdx : Shape.Index (spec.rhsFreeShape rhsShape)) :
    fwdL spec valid (bwdL spec valid lhsIdx rFreeIdx).1 (bwdL spec valid lhsIdx rFreeIdx).2 =
      (lhsIdx, rFreeIdx) := by
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  let bExt : Shape.Index (spec.batchShape lhsShape) :=
    extractAlong lhsShape lhsIdx spec.lhsBatch (lhsBatch_bounds valid)
  let lfExt : Shape.Index (spec.lhsFreeShape lhsShape) :=
    extractAlong lhsShape lhsIdx (spec.lhsFreeAxes lhsShape) (freeAxes_bounds lhsShape.length _)
  have hUnwrap :
      castIndex (s2 := spec.batchShape lhsShape ++
          (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))
          hOutEq.symm (bwdL spec valid lhsIdx rFreeIdx).1 =
        indexJoin bExt (indexJoin lfExt rFreeIdx) :=
    castIndex_cancel _ _ _
  refine Prod.ext ?_ ?_
  · apply index_ext_getCoord
    intro axis
    apply Option.some.inj
    dsimp only [fwdL]
    by_cases hb : axis.val ∈ spec.lhsBatch
    · rw [getCoord_lhsIndex_batch spec valid _ _ axis hb, hUnwrap, indexSplit_join]
      exact findAxisCoord_extractAlong lhsIdx axis spec.lhsBatch (lhsBatch_bounds valid) hb
    · by_cases hc : axis.val ∈ spec.lhsContract
      · rw [getCoord_lhsIndex_contract spec valid _ _ axis hc]
        exact findAxisCoord_extractAlong lhsIdx axis spec.lhsContract (lhsContract_bounds valid) hc
      · have hf : axis.val ∈ spec.lhsFreeAxes lhsShape :=
          mem_freeAxes_iff.mpr ⟨axis.isLt, fun h => (List.mem_append.mp h).elim hb hc⟩
        rw [getCoord_lhsIndex_free spec valid _ _ axis hf, hUnwrap, indexSplit_join, indexSplit_join]
        exact findAxisCoord_extractAlong lhsIdx axis (spec.lhsFreeAxes lhsShape)
          (freeAxes_bounds lhsShape.length _) hf
  · change (DotGeneralSpec.indexSplit
        (DotGeneralSpec.indexSplit
          (castIndex (s2 := spec.batchShape lhsShape ++
            (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))
            hOutEq.symm (bwdL spec valid lhsIdx rFreeIdx).1)).2).2 =
      rFreeIdx
    rw [hUnwrap, indexSplit_join, indexSplit_join]

/-- Inverse routing for right-operand transpose: map `(rhsIdx, lhsFreeIdx)` to
`(outIdx, contractIdx)`. -/
def bwdR {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (rhsIdx : Shape.Index rhsShape) (lFreeIdx : Shape.Index (spec.lhsFreeShape lhsShape)) :
    Shape.Index outShape × Shape.Index (spec.contractShape lhsShape) :=
  let hBatchEq : spec.batchShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsBatch :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingBatch_of_valid valid)
  let hContractEq : spec.contractShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsContract :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingContract_of_valid valid)
  let batchIdx : Shape.Index (spec.batchShape lhsShape) :=
    castIndex hBatchEq.symm (extractAlong rhsShape rhsIdx spec.rhsBatch (rhsBatch_bounds valid))
  let kIdx : Shape.Index (spec.contractShape lhsShape) :=
    castIndex hContractEq.symm (extractAlong rhsShape rhsIdx spec.rhsContract (rhsContract_bounds valid))
  let rFreeIdx := extractAlong rhsShape rhsIdx (spec.rhsFreeAxes rhsShape)
    (freeAxes_bounds rhsShape.length _)
  let outIdx : Shape.Index outShape :=
    castIndex (DotGeneralSpec.outputShape_of_outputShape? valid)
      (indexJoin batchIdx (indexJoin lFreeIdx rFreeIdx))
  (outIdx, kIdx)

/-- Forward routing for right-operand transpose: map `(outIdx, contractIdx)` to
`(rhsIdx, lhsFreeIdx)`. -/
def fwdR {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape)) :
    Shape.Index rhsShape × Shape.Index (spec.lhsFreeShape lhsShape) :=
  let s1 := DotGeneralSpec.indexSplit
    (castIndex (DotGeneralSpec.outputShape_of_outputShape? valid).symm outIdx)
  let s2 := DotGeneralSpec.indexSplit s1.2
  (spec.rhsIndex valid outIdx kIdx, s2.1)

theorem bwdR_fwdR {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (outIdx : Shape.Index outShape) (kIdx : Shape.Index (spec.contractShape lhsShape)) :
    bwdR spec valid (fwdR spec valid outIdx kIdx).1 (fwdR spec valid outIdx kIdx).2 = (outIdx, kIdx) := by
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  have hBatchEq : spec.batchShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsBatch :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingBatch_of_valid valid)
  have hContractEq : spec.contractShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsContract :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingContract_of_valid valid)
  have hDist := (axesDistinctIn_bounds (rhsAxesDistinct_of_valid valid)).2
  have hBatchNodup : spec.rhsBatch.Nodup := (List.nodup_append.mp hDist).1
  have hContractNodup : spec.rhsContract.Nodup := (List.nodup_append.mp hDist).2.1
  let s1 := DotGeneralSpec.indexSplit (castIndex hOutEq.symm outIdx)
  let s2 := DotGeneralSpec.indexSplit s1.2
  have hBatchExt : extractAlong rhsShape (spec.rhsIndex valid outIdx kIdx) spec.rhsBatch
      (rhsBatch_bounds valid) = castIndex hBatchEq s1.1 := by
    rw [← ofCoords_getCoord rhsShape (spec.rhsIndex valid outIdx kIdx)]
    exact extractAlong_of_findAxisCoord _ spec.rhsBatch hBatchNodup (rhsBatch_bounds valid)
      (castIndex hBatchEq s1.1) fun axis ha =>
        (findPairedAxisCoord_eq_findAxisCoord axis.val spec.lhsBatch spec.rhsBatch
          (DotGeneralSpec.matchingBatch_of_valid valid) s1.1).symm.trans
          (getCoord_rhsIndex_batch spec valid outIdx kIdx axis ha).symm
  have hContractExt : extractAlong rhsShape (spec.rhsIndex valid outIdx kIdx) spec.rhsContract
      (rhsContract_bounds valid) = castIndex hContractEq kIdx := by
    rw [← ofCoords_getCoord rhsShape (spec.rhsIndex valid outIdx kIdx)]
    exact extractAlong_of_findAxisCoord _ spec.rhsContract hContractNodup (rhsContract_bounds valid)
      (castIndex hContractEq kIdx) fun axis ha =>
        (findPairedAxisCoord_eq_findAxisCoord axis.val spec.lhsContract spec.rhsContract
          (DotGeneralSpec.matchingContract_of_valid valid) kIdx).symm.trans
          (getCoord_rhsIndex_contract spec valid outIdx kIdx axis ha).symm
  have hFreeExt : extractAlong rhsShape (spec.rhsIndex valid outIdx kIdx) (spec.rhsFreeAxes rhsShape)
      (freeAxes_bounds rhsShape.length _) = s2.2 := by
    rw [← ofCoords_getCoord rhsShape (spec.rhsIndex valid outIdx kIdx)]
    exact extractAlong_of_findAxisCoord _ (spec.rhsFreeAxes rhsShape) (freeAxes_nodup _ _)
      (freeAxes_bounds rhsShape.length _) s2.2
      fun axis ha => (getCoord_rhsIndex_free spec valid outIdx kIdx axis ha).symm
  simp only [bwdR, fwdR, hBatchExt, hContractExt, hFreeExt, castIndex_symm_cancel]
  refine Prod.ext ?_ rfl
  change castIndex hOutEq (indexJoin s1.1 (indexJoin s2.1 s2.2)) = outIdx
  rw [indexJoin_split s1.2, indexJoin_split (castIndex hOutEq.symm outIdx)]
  exact castIndex_cancel _ _ outIdx

theorem fwdR_bwdR {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (rhsIdx : Shape.Index rhsShape) (lFreeIdx : Shape.Index (spec.lhsFreeShape lhsShape)) :
    fwdR spec valid (bwdR spec valid rhsIdx lFreeIdx).1 (bwdR spec valid rhsIdx lFreeIdx).2 =
      (rhsIdx, lFreeIdx) := by
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  have hBatchEq : spec.batchShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsBatch :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingBatch_of_valid valid)
  have hContractEq : spec.contractShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsContract :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingContract_of_valid valid)
  let bExt : Shape.Index (spec.batchShape lhsShape) :=
    castIndex hBatchEq.symm (extractAlong rhsShape rhsIdx spec.rhsBatch (rhsBatch_bounds valid))
  let rfExt : Shape.Index (spec.rhsFreeShape rhsShape) :=
    extractAlong rhsShape rhsIdx (spec.rhsFreeAxes rhsShape) (freeAxes_bounds rhsShape.length _)
  have hUnwrap :
      castIndex (s2 := spec.batchShape lhsShape ++
          (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))
          hOutEq.symm (bwdR spec valid rhsIdx lFreeIdx).1 =
        indexJoin bExt (indexJoin lFreeIdx rfExt) :=
    castIndex_cancel _ _ _
  refine Prod.ext ?_ ?_
  · apply index_ext_getCoord
    intro axis
    apply Option.some.inj
    dsimp only [fwdR]
    by_cases hb : axis.val ∈ spec.rhsBatch
    · rw [getCoord_rhsIndex_batch spec valid _ _ axis hb, hUnwrap, indexSplit_join]
      refine (findPairedAxisCoord_eq_findAxisCoord axis.val spec.lhsBatch spec.rhsBatch
        (DotGeneralSpec.matchingBatch_of_valid valid) bExt).trans ?_
      change DotGeneralSpec.findAxisCoord rhsShape axis.val spec.rhsBatch
        (castIndex hBatchEq (castIndex hBatchEq.symm _)) = _
      rw [castIndex_cancel_symm]
      exact findAxisCoord_extractAlong rhsIdx axis spec.rhsBatch (rhsBatch_bounds valid) hb
    · by_cases hc : axis.val ∈ spec.rhsContract
      · rw [getCoord_rhsIndex_contract spec valid _ _ axis hc]
        refine (findPairedAxisCoord_eq_findAxisCoord axis.val spec.lhsContract spec.rhsContract
          (DotGeneralSpec.matchingContract_of_valid valid) (bwdR spec valid rhsIdx lFreeIdx).2).trans ?_
        change DotGeneralSpec.findAxisCoord rhsShape axis.val spec.rhsContract
          (castIndex hContractEq (castIndex hContractEq.symm _)) = _
        rw [castIndex_cancel_symm]
        exact findAxisCoord_extractAlong rhsIdx axis spec.rhsContract (rhsContract_bounds valid) hc
      · have hf : axis.val ∈ spec.rhsFreeAxes rhsShape :=
          mem_freeAxes_iff.mpr ⟨axis.isLt, fun h => (List.mem_append.mp h).elim hb hc⟩
        rw [getCoord_rhsIndex_free spec valid _ _ axis hf, hUnwrap, indexSplit_join, indexSplit_join]
        exact findAxisCoord_extractAlong rhsIdx axis (spec.rhsFreeAxes rhsShape)
          (freeAxes_bounds rhsShape.length _) hf
  · change (DotGeneralSpec.indexSplit
        (DotGeneralSpec.indexSplit
          (castIndex (s2 := spec.batchShape lhsShape ++
            (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))
            hOutEq.symm (bwdR spec valid rhsIdx lFreeIdx).1)).2).1 =
      lFreeIdx
    rw [hUnwrap, indexSplit_join, indexSplit_join]

/-- Scalar pairing adjointness for `dotGeneral` in its left operand. -/
@[trust_claim] theorem dotGeneralLeft_sum_adjoint {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (rhs : Shape.Index rhsShape → base.real)
    (dA : Shape.Index lhsShape → base.real)
    (dC : Shape.Index outShape → base.real) :
    Shape.fold Dedekind.add Dedekind.zero
        (fun outIdx =>
          Dedekind.mul
            (Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
              Dedekind.mul (dA (spec.lhsIndex valid outIdx kIdx))
                (rhs (spec.rhsIndex valid outIdx kIdx)))
            (dC outIdx)) =
      Shape.fold Dedekind.add Dedekind.zero
        (fun lhsIdx =>
          Dedekind.mul (dA lhsIdx)
            (Shape.fold Dedekind.add Dedekind.zero fun rFreeIdx =>
              let bk := bwdL spec valid lhsIdx rFreeIdx
              Dedekind.mul (dC bk.1) (rhs (spec.rhsIndex valid bk.1 bk.2)))) := by
  have lhsDist :
      Shape.fold Dedekind.add Dedekind.zero
          (fun outIdx =>
            Dedekind.mul
              (Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
                Dedekind.mul (dA (spec.lhsIndex valid outIdx kIdx))
                  (rhs (spec.rhsIndex valid outIdx kIdx)))
              (dC outIdx)) =
        Shape.fold Dedekind.add Dedekind.zero
          (fun outIdx =>
            Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
              let p := fwdL spec valid outIdx kIdx
              let bk := bwdL spec valid p.1 p.2
              Dedekind.mul (dA p.1) (Dedekind.mul (dC bk.1) (rhs (spec.rhsIndex valid bk.1 bk.2)))) := by
    refine fold_congr fun outIdx => ?_
    rw [fold_mul_right]
    refine fold_congr fun kIdx => ?_
    have hbk := bwdL_fwdL spec valid outIdx kIdx
    change Dedekind.mul (Dedekind.mul (dA (spec.lhsIndex valid outIdx kIdx))
        (rhs (spec.rhsIndex valid outIdx kIdx))) (dC outIdx) =
      Dedekind.mul (dA (fwdL spec valid outIdx kIdx).1)
        (Dedekind.mul (dC (bwdL spec valid (fwdL spec valid outIdx kIdx).1 (fwdL spec valid outIdx kIdx).2).1)
          (rhs (spec.rhsIndex valid
            (bwdL spec valid (fwdL spec valid outIdx kIdx).1 (fwdL spec valid outIdx kIdx).2).1
            (bwdL spec valid (fwdL spec valid outIdx kIdx).1 (fwdL spec valid outIdx kIdx).2).2)))
    rw [hbk]
    change Dedekind.mul (Dedekind.mul (dA (spec.lhsIndex valid outIdx kIdx))
        (rhs (spec.rhsIndex valid outIdx kIdx))) (dC outIdx) =
      Dedekind.mul (dA (spec.lhsIndex valid outIdx kIdx))
        (Dedekind.mul (dC outIdx) (rhs (spec.rhsIndex valid outIdx kIdx)))
    rw [Dedekind.mul_assoc, Dedekind.mul_comm (rhs _)]
  have rhsDist :
      Shape.fold Dedekind.add Dedekind.zero
          (fun lhsIdx =>
            Dedekind.mul (dA lhsIdx)
              (Shape.fold Dedekind.add Dedekind.zero fun rFreeIdx =>
                let bk := bwdL spec valid lhsIdx rFreeIdx
                Dedekind.mul (dC bk.1) (rhs (spec.rhsIndex valid bk.1 bk.2)))) =
        Shape.fold Dedekind.add Dedekind.zero
          (fun lhsIdx =>
            Shape.fold Dedekind.add Dedekind.zero fun rFreeIdx =>
              let bk := bwdL spec valid lhsIdx rFreeIdx
              Dedekind.mul (dA lhsIdx) (Dedekind.mul (dC bk.1) (rhs (spec.rhsIndex valid bk.1 bk.2)))) :=
    fold_congr fun lhsIdx => fold_mul_left (dA lhsIdx) _
  rw [lhsDist, rhsDist]
  exact fold_pair_bijection (fwdL spec valid) (bwdL spec valid)
    (bwdL_fwdL spec valid) (fwdL_bwdL spec valid)
    (fun lhsIdx rFreeIdx =>
      let bk := bwdL spec valid lhsIdx rFreeIdx
      Dedekind.mul (dA lhsIdx) (Dedekind.mul (dC bk.1) (rhs (spec.rhsIndex valid bk.1 bk.2))))

/-- Scalar pairing adjointness for `dotGeneral` in its right operand. -/
@[trust_claim] theorem dotGeneralRight_sum_adjoint {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (lhs : Shape.Index lhsShape → base.real)
    (dB : Shape.Index rhsShape → base.real)
    (dC : Shape.Index outShape → base.real) :
    Shape.fold Dedekind.add Dedekind.zero
        (fun outIdx =>
          Dedekind.mul
            (Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
              Dedekind.mul (lhs (spec.lhsIndex valid outIdx kIdx))
                (dB (spec.rhsIndex valid outIdx kIdx)))
            (dC outIdx)) =
      Shape.fold Dedekind.add Dedekind.zero
        (fun rhsIdx =>
          Dedekind.mul (dB rhsIdx)
            (Shape.fold Dedekind.add Dedekind.zero fun lFreeIdx =>
              let bk := bwdR spec valid rhsIdx lFreeIdx
              Dedekind.mul (lhs (spec.lhsIndex valid bk.1 bk.2)) (dC bk.1))) := by
  have lhsDist :
      Shape.fold Dedekind.add Dedekind.zero
          (fun outIdx =>
            Dedekind.mul
              (Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
                Dedekind.mul (lhs (spec.lhsIndex valid outIdx kIdx))
                  (dB (spec.rhsIndex valid outIdx kIdx)))
              (dC outIdx)) =
        Shape.fold Dedekind.add Dedekind.zero
          (fun outIdx =>
            Shape.fold Dedekind.add Dedekind.zero fun kIdx =>
              let p := fwdR spec valid outIdx kIdx
              let bk := bwdR spec valid p.1 p.2
              Dedekind.mul (dB p.1) (Dedekind.mul (lhs (spec.lhsIndex valid bk.1 bk.2)) (dC bk.1))) := by
    refine fold_congr fun outIdx => ?_
    rw [fold_mul_right]
    refine fold_congr fun kIdx => ?_
    have hbk := bwdR_fwdR spec valid outIdx kIdx
    change Dedekind.mul (Dedekind.mul (lhs (spec.lhsIndex valid outIdx kIdx))
        (dB (spec.rhsIndex valid outIdx kIdx))) (dC outIdx) =
      Dedekind.mul (dB (fwdR spec valid outIdx kIdx).1)
        (Dedekind.mul
          (lhs (spec.lhsIndex valid
            (bwdR spec valid (fwdR spec valid outIdx kIdx).1 (fwdR spec valid outIdx kIdx).2).1
            (bwdR spec valid (fwdR spec valid outIdx kIdx).1 (fwdR spec valid outIdx kIdx).2).2))
          (dC (bwdR spec valid (fwdR spec valid outIdx kIdx).1 (fwdR spec valid outIdx kIdx).2).1))
    rw [hbk]
    change Dedekind.mul (Dedekind.mul (lhs (spec.lhsIndex valid outIdx kIdx))
        (dB (spec.rhsIndex valid outIdx kIdx))) (dC outIdx) =
      Dedekind.mul (dB (spec.rhsIndex valid outIdx kIdx))
        (Dedekind.mul (lhs (spec.lhsIndex valid outIdx kIdx)) (dC outIdx))
    rw [Dedekind.mul_comm (lhs _), Dedekind.mul_assoc]
  have rhsDist :
      Shape.fold Dedekind.add Dedekind.zero
          (fun rhsIdx =>
            Dedekind.mul (dB rhsIdx)
              (Shape.fold Dedekind.add Dedekind.zero fun lFreeIdx =>
                let bk := bwdR spec valid rhsIdx lFreeIdx
                Dedekind.mul (lhs (spec.lhsIndex valid bk.1 bk.2)) (dC bk.1))) =
        Shape.fold Dedekind.add Dedekind.zero
          (fun rhsIdx =>
            Shape.fold Dedekind.add Dedekind.zero fun lFreeIdx =>
              let bk := bwdR spec valid rhsIdx lFreeIdx
              Dedekind.mul (dB rhsIdx) (Dedekind.mul (lhs (spec.lhsIndex valid bk.1 bk.2)) (dC bk.1))) :=
    fold_congr fun rhsIdx => fold_mul_left (dB rhsIdx) _
  rw [lhsDist, rhsDist]
  exact fold_pair_bijection (fwdR spec valid) (bwdR spec valid)
    (bwdR_fwdR spec valid) (fwdR_bwdR spec valid)
    (fun rhsIdx lFreeIdx =>
      let bk := bwdR spec valid rhsIdx lFreeIdx
      Dedekind.mul (dB rhsIdx) (Dedekind.mul (lhs (spec.lhsIndex valid bk.1 bk.2)) (dC bk.1)))

/-! ### Closed-form `DotGeneralSpec` adjoint specifications for `Phrase.dotGeneral` emission -/

/-- `DotGeneralSpec` contracting `dC` with `rhs` to compute the left-operand gradient `dA`. -/
def lhsGradSpec (spec : DotGeneralSpec) (lhsShape rhsShape : Shape) : DotGeneralSpec :=
  let nB := spec.lhsBatch.length
  let nLF := (spec.lhsFreeAxes lhsShape).length
  let nRF := (spec.rhsFreeAxes rhsShape).length
  { lhsBatch := List.range nB
    rhsBatch := spec.rhsBatch
    lhsContract := (List.range nRF).map (· + (nB + nLF))
    rhsContract := spec.rhsFreeAxes rhsShape }

/-- `DotGeneralSpec` contracting `lhs` with `dC` to compute the right-operand gradient `dB`. -/
def rhsGradSpec (spec : DotGeneralSpec) (lhsShape : Shape) : DotGeneralSpec :=
  let nB := spec.lhsBatch.length
  let nLF := (spec.lhsFreeAxes lhsShape).length
  { lhsBatch := spec.lhsBatch
    rhsBatch := List.range nB
    lhsContract := spec.lhsFreeAxes lhsShape
    rhsContract := (List.range nLF).map (· + nB) }

/-- Swapped `DotGeneralSpec` contracting `dC` with `lhs` to compute `dB` when
`batch ++ rhsFree ++ contract` matches `rhsShape` directly (such as `Q @ K^T`). -/
def rhsGradSwapSpec (spec : DotGeneralSpec) (lhsShape : Shape) : DotGeneralSpec :=
  let nB := spec.lhsBatch.length
  let nLF := (spec.lhsFreeAxes lhsShape).length
  { lhsBatch := List.range nB
    rhsBatch := spec.lhsBatch
    lhsContract := (List.range nLF).map (· + nB)
    rhsContract := spec.lhsFreeAxes lhsShape }

private theorem axesDistinctIn_go_of_bounds_nodup {rank : Nat} :
    (seen axes : List Nat) →
    (∀ a ∈ axes, a < rank) →
    (∀ a ∈ axes, a ∉ seen) →
    axes.Nodup →
    DotGeneralSpec.axesDistinctIn.go rank seen axes = true
  | _, [], _, _, _ => rfl
  | seen, a :: rest, hB, hD, hN => by
      have hSplit := List.nodup_cons.mp hN
      have haLt : a < rank := hB a List.mem_cons_self
      have haNotSeen : seen.contains a = false := by
        cases hc : seen.contains a with
        | false => rfl
        | true =>
            have hmem : a ∈ seen := by
              rw [List.contains_eq_mem, decide_eq_true_eq] at hc
              exact hc
            exact absurd hmem (hD a List.mem_cons_self)
      simp only [DotGeneralSpec.axesDistinctIn.go, haLt, haNotSeen, decide_true, Bool.not_false,
        Bool.and_self, Bool.true_and]
      refine axesDistinctIn_go_of_bounds_nodup (a :: seen) rest
        (fun x hx => hB x (List.mem_cons_of_mem _ hx))
        (fun x hx hmem => by
          cases List.mem_cons.mp hmem with
          | inl eq => exact hSplit.1 (eq ▸ hx)
          | inr hs => exact hD x (List.mem_cons_of_mem _ hx) hs)
        hSplit.2

theorem axesDistinctIn_of_bounds_nodup {rank : Nat} {axes : List Nat}
    (hB : ∀ a ∈ axes, a < rank) (hN : axes.Nodup) :
    DotGeneralSpec.axesDistinctIn rank axes = true :=
  axesDistinctIn_go_of_bounds_nodup [] axes hB (fun _ _ h => nomatch h) hN

private theorem matchingExtents_of_getElem? {s1 s2 : Shape} :
    (a1 a2 : List Nat) →
    a1.length = a2.length →
    (∀ i (hi1 : i < a1.length) (hi2 : i < a2.length),
      ∃ d, s1[a1[i]]? = some d ∧ s2[a2[i]]? = some d) →
    DotGeneralSpec.matchingExtents s1 s2 a1 a2 = true
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hmatch => by
      obtain ⟨d, hx, hy⟩ := hmatch 0 (Nat.succ_pos _) (Nat.succ_pos _)
      simp only [List.getElem_cons_zero] at hx hy
      simp only [DotGeneralSpec.matchingExtents, hx, hy, beq_self_eq_true, Bool.true_and]
      refine matchingExtents_of_getElem? xs ys (Nat.succ.inj hlen) fun i hi1 hi2 =>
        hmatch (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen

private theorem getElem?_shapeAlong {shape : Shape} (axes : List Nat)
    (hBounds : ∀ a ∈ axes, a < shape.length) {i : Nat} (hi : i < axes.length) :
    (DotGeneralSpec.shapeAlong shape axes)[i]? = shape[axes[i]]? := by
  have ha : axes[i] < shape.length := hBounds axes[i] (List.getElem_mem hi)
  simp only [DotGeneralSpec.shapeAlong, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, List.getElem?_eq_getElem ha, List.getD_eq_getElem?_getD, Option.getD_some]

private theorem matchingExtents_length {s1 s2 : Shape} :
    {a1 a2 : List Nat} → DotGeneralSpec.matchingExtents s1 s2 a1 a2 = true →
    a1.length = a2.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h =>
      congrArg Nat.succ (matchingExtents_length (DotGeneralSpec.matchingExtents_head h).2)
  | [], _ :: _, h => absurd h (by simp [DotGeneralSpec.matchingExtents])
  | _ :: _, [], h => absurd h (by simp [DotGeneralSpec.matchingExtents])

private theorem matchingExtents_getElem? {s1 s2 : Shape} :
    {a1 a2 : List Nat} → DotGeneralSpec.matchingExtents s1 s2 a1 a2 = true →
    ∀ i (hi1 : i < a1.length) (hi2 : i < a2.length),
      ∃ d, s1[a1[i]]? = some d ∧ s2[a2[i]]? = some d
  | a :: _, b :: _, h, 0, _, _ => by
      simp only [DotGeneralSpec.matchingExtents] at h
      cases ha : s1[a]? with
      | none => simp [ha] at h
      | some d1 =>
          cases hb : s2[b]? with
          | none => simp [ha, hb] at h
          | some d2 =>
              simp only [ha, hb, Bool.and_eq_true, beq_iff_eq] at h
              exact ⟨d1, ha, h.1 ▸ hb⟩
  | _ :: _, _ :: _, h, i + 1, hi1, hi2 =>
      matchingExtents_getElem? (DotGeneralSpec.matchingExtents_head h).2 i
        (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)
  | [], _, _, _, hi1, _ => nomatch hi1
  | _ :: _, [], h, _, _, _ => absurd h (by simp [DotGeneralSpec.matchingExtents])

private theorem shapeAlong_length (shape : Shape) (axes : List Nat) :
    (DotGeneralSpec.shapeAlong shape axes).length = axes.length :=
  List.length_map _

/-- `lhsGradSpec` is valid on `(outShape, rhsShape)` whenever `spec` is valid on `(lhsShape, rhsShape)`. -/
@[trust_claim] theorem lhsGradSpec_validShapes {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    (lhsGradSpec spec lhsShape rhsShape).validShapes outShape rhsShape = true := by
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  subst hOutEq
  have hBatchMatch := DotGeneralSpec.matchingBatch_of_valid valid
  have hBatchLen : spec.lhsBatch.length = spec.rhsBatch.length :=
    matchingExtents_length hBatchMatch
  have hRhsDist := (axesDistinctIn_bounds (rhsAxesDistinct_of_valid valid)).2
  have hRhsBatchNodup : spec.rhsBatch.Nodup := (List.nodup_append.mp hRhsDist).1
  let nB := spec.lhsBatch.length
  let nLF := (spec.lhsFreeAxes lhsShape).length
  let nRF := (spec.rhsFreeAxes rhsShape).length
  have hOutLen : (spec.outputShape lhsShape rhsShape).length = nB + (nLF + nRF) := by
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape, List.length_append, shapeAlong_length, nB, nLF, nRF]
  simp only [DotGeneralSpec.validShapes, lhsGradSpec, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply axesDistinctIn_of_bounds_nodup
    · intro a ha
      rw [hOutLen]
      cases List.mem_append.mp ha with
      | inl h =>
          have := List.mem_range.mp h
          omega
      | inr h =>
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
          have := List.mem_range.mp hk
          omega
    · refine List.nodup_append.mpr ⟨List.nodup_range, ?_, ?_⟩
      · exact nodup_map (fun _ _ h => Nat.add_right_cancel h) List.nodup_range
      · intro a ha b hb eq
        have h1 := List.mem_range.mp ha
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
        omega
  · apply axesDistinctIn_of_bounds_nodup
    · intro a ha
      cases List.mem_append.mp ha with
      | inl h => exact rhsBatch_bounds valid a h
      | inr h => exact freeAxes_bounds rhsShape.length _ a h
    · refine List.nodup_append.mpr ⟨hRhsBatchNodup, freeAxes_nodup _ _, ?_⟩
      intro a ha b hb eq
      subst eq
      exact (mem_freeAxes_iff.mp hb).2 (List.mem_append_left _ ha)
  · apply matchingExtents_of_getElem?
    · rw [List.length_range, hBatchLen]
    · intro i hi1 hi2
      have hiB : i < nB := by simpa [List.length_range] using hi1
      obtain ⟨d, hL, hR⟩ := matchingExtents_getElem? hBatchMatch i hiB hi2
      refine ⟨d, ?_, hR⟩
      have hIdx : (List.range nB)[i] = i := List.getElem_range (by rw [List.length_range]; exact hiB)
      rw [hIdx]
      change (spec.batchShape lhsShape ++ (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))[i]? = some d
      have hiLen : i < (spec.batchShape lhsShape).length := by
        rw [DotGeneralSpec.batchShape, shapeAlong_length]; exact hiB
      rw [List.getElem?_append_left hiLen, DotGeneralSpec.batchShape,
        getElem?_shapeAlong spec.lhsBatch (lhsBatch_bounds valid) hiB]
      exact hL
  · apply matchingExtents_of_getElem?
    · rw [List.length_map, List.length_range]
    · intro i hi1 hi2
      have hAxisLt : (spec.rhsFreeAxes rhsShape)[i] < rhsShape.length :=
        freeAxes_bounds rhsShape.length _ _ (List.getElem_mem hi2)
      refine ⟨rhsShape[(spec.rhsFreeAxes rhsShape)[i]], ?_, List.getElem?_eq_getElem hAxisLt⟩
      have hIdx : ((List.range nRF).map (· + (nB + nLF)))[i] = i + (nB + nLF) := by simp
      rw [hIdx]
      change (spec.batchShape lhsShape ++ (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))[i + (nB + nLF)]? = _
      have hLenB : (spec.batchShape lhsShape).length = nB := shapeAlong_length _ _
      have hLenLF : (spec.lhsFreeShape lhsShape).length = nLF := shapeAlong_length _ _
      rw [List.getElem?_append_right (by omega), hLenB]
      have hOff : i + (nB + nLF) - nB = i + nLF := by omega
      rw [hOff, List.getElem?_append_right (by omega), hLenLF]
      have hOff2 : i + nLF - nLF = i := by omega
      rw [hOff2, DotGeneralSpec.rhsFreeShape,
        getElem?_shapeAlong (spec.rhsFreeAxes rhsShape) (freeAxes_bounds rhsShape.length _) hi2,
        List.getElem?_eq_getElem hAxisLt]

theorem lhsGradSpec_outputShape? {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    (lhsGradSpec spec lhsShape rhsShape).outputShape? outShape rhsShape =
      some ((lhsGradSpec spec lhsShape rhsShape).outputShape outShape rhsShape) := by
  simp only [DotGeneralSpec.outputShape?, lhsGradSpec_validShapes spec valid, ite_true]

/-- `rhsGradSpec` is valid on `(lhsShape, outShape)` whenever `spec` is valid on `(lhsShape, rhsShape)`. -/
@[trust_claim] theorem rhsGradSpec_validShapes {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    (rhsGradSpec spec lhsShape).validShapes lhsShape outShape = true := by
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  subst hOutEq
  have hLhsDist := (axesDistinctIn_bounds (lhsAxesDistinct_of_valid valid)).2
  have hLhsBatchNodup : spec.lhsBatch.Nodup := (List.nodup_append.mp hLhsDist).1
  let nB := spec.lhsBatch.length
  let nLF := (spec.lhsFreeAxes lhsShape).length
  let nRF := (spec.rhsFreeAxes rhsShape).length
  have hOutLen : (spec.outputShape lhsShape rhsShape).length = nB + (nLF + nRF) := by
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape, List.length_append, shapeAlong_length, nB, nLF, nRF]
  simp only [DotGeneralSpec.validShapes, rhsGradSpec, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply axesDistinctIn_of_bounds_nodup
    · intro a ha
      cases List.mem_append.mp ha with
      | inl h => exact lhsBatch_bounds valid a h
      | inr h => exact freeAxes_bounds lhsShape.length _ a h
    · refine List.nodup_append.mpr ⟨hLhsBatchNodup, freeAxes_nodup _ _, ?_⟩
      intro a ha b hb eq
      subst eq
      exact (mem_freeAxes_iff.mp hb).2 (List.mem_append_left _ ha)
  · apply axesDistinctIn_of_bounds_nodup
    · intro a ha
      rw [hOutLen]
      cases List.mem_append.mp ha with
      | inl h =>
          have := List.mem_range.mp h
          omega
      | inr h =>
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
          have := List.mem_range.mp hk
          omega
    · refine List.nodup_append.mpr ⟨List.nodup_range, ?_, ?_⟩
      · exact nodup_map (fun _ _ h => Nat.add_right_cancel h) List.nodup_range
      · intro a ha b hb eq
        have h1 := List.mem_range.mp ha
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
        omega
  · apply matchingExtents_of_getElem?
    · rw [List.length_range]
    · intro i hi1 hi2
      have hAxisLt : spec.lhsBatch[i] < lhsShape.length :=
        lhsBatch_bounds valid _ (List.getElem_mem hi1)
      refine ⟨lhsShape[spec.lhsBatch[i]], List.getElem?_eq_getElem hAxisLt, ?_⟩
      have hIdx : (List.range nB)[i] = i := List.getElem_range (by rw [List.length_range]; exact hi1)
      rw [hIdx]
      change (spec.batchShape lhsShape ++ (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))[i]? = _
      have hiLen : i < (spec.batchShape lhsShape).length := by
        rw [DotGeneralSpec.batchShape, shapeAlong_length]; exact hi1
      rw [List.getElem?_append_left hiLen, DotGeneralSpec.batchShape,
        getElem?_shapeAlong spec.lhsBatch (lhsBatch_bounds valid) hi1,
        List.getElem?_eq_getElem hAxisLt]
  · apply matchingExtents_of_getElem?
    · rw [List.length_map, List.length_range]
    · intro i hi1 hi2
      have hAxisLt : (spec.lhsFreeAxes lhsShape)[i] < lhsShape.length :=
        freeAxes_bounds lhsShape.length _ _ (List.getElem_mem hi1)
      refine ⟨lhsShape[(spec.lhsFreeAxes lhsShape)[i]], List.getElem?_eq_getElem hAxisLt, ?_⟩
      have hIdx : ((List.range nLF).map (· + nB))[i] = i + nB := by simp
      rw [hIdx]
      change (spec.batchShape lhsShape ++ (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))[i + nB]? = _
      have hLenB : (spec.batchShape lhsShape).length = nB := shapeAlong_length _ _
      have hLenLF : (spec.lhsFreeShape lhsShape).length = nLF := shapeAlong_length _ _
      rw [List.getElem?_append_right (by omega), hLenB]
      have hOff : i + nB - nB = i := by omega
      rw [hOff, List.getElem?_append_left (by omega), DotGeneralSpec.lhsFreeShape,
        getElem?_shapeAlong (spec.lhsFreeAxes lhsShape) (freeAxes_bounds lhsShape.length _) hi1,
        List.getElem?_eq_getElem hAxisLt]

theorem rhsGradSpec_outputShape? {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    (rhsGradSpec spec lhsShape).outputShape? lhsShape outShape =
      some ((rhsGradSpec spec lhsShape).outputShape lhsShape outShape) := by
  simp only [DotGeneralSpec.outputShape?, rhsGradSpec_validShapes spec valid, ite_true]

/-- `rhsGradSwapSpec` is valid on `(outShape, lhsShape)` whenever `spec` is valid. -/
@[trust_claim] theorem rhsGradSwapSpec_validShapes {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    (rhsGradSwapSpec spec lhsShape).validShapes outShape lhsShape = true := by
  have hR := rhsGradSpec_validShapes spec valid
  simp only [DotGeneralSpec.validShapes, rhsGradSpec, rhsGradSwapSpec, Bool.and_eq_true] at hR ⊢
  refine ⟨⟨⟨hR.1.1.2, hR.1.1.1⟩, ?_⟩, ?_⟩
  · apply matchingExtents_of_getElem?
    · exact (matchingExtents_length hR.1.2).symm
    · intro i hi1 hi2
      obtain ⟨d, h1, h2⟩ := matchingExtents_getElem? hR.1.2 i hi2 hi1
      exact ⟨d, h2, h1⟩
  · apply matchingExtents_of_getElem?
    · exact (matchingExtents_length hR.2).symm
    · intro i hi1 hi2
      obtain ⟨d, h1, h2⟩ := matchingExtents_getElem? hR.2 i hi2 hi1
      exact ⟨d, h2, h1⟩

theorem rhsGradSwapSpec_outputShape? {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    (rhsGradSwapSpec spec lhsShape).outputShape? outShape lhsShape =
      some ((rhsGradSwapSpec spec lhsShape).outputShape outShape lhsShape) := by
  simp only [DotGeneralSpec.outputShape?, rhsGradSwapSpec_validShapes spec valid, ite_true]

/-! ### Exact equivalence between `Base.dotGeneralAt` on the adjoint specs and the transpose sums -/

/-- Pair a `rhsShape` axis back to its paired `lhsShape` axis when it lies in `spec.rhsContract`. -/
def pairedLhsContractAxis : List Nat → List Nat → Nat → Nat
  | a :: as, b :: bs, target => if b = target then a else pairedLhsContractAxis as bs target
  | _, _, _ => 0

/-- Pair a `lhsShape` axis back to its paired `rhsShape` axis when it lies in `spec.lhsContract`. -/
def pairedRhsContractAxis : List Nat → List Nat → Nat → Nat
  | a :: as, b :: bs, target => if a = target then b else pairedRhsContractAxis as bs target
  | _, _, _ => 0

theorem pairedLhsContractAxis_mem_and_extent {lhsShape rhsShape : Shape} :
    (as bs : List Nat) →
    DotGeneralSpec.matchingExtents lhsShape rhsShape as bs = true →
    (target : Nat) → target ∈ bs →
    pairedLhsContractAxis as bs target ∈ as ∧
      lhsShape.getD (pairedLhsContractAxis as bs target) 0 = rhsShape.getD target 0
  | [], [], _, _, h => nomatch h
  | a :: as, b :: bs, hmatch, target, hmem => by
      have ⟨heq, htail⟩ := DotGeneralSpec.matchingExtents_head hmatch
      simp only [pairedLhsContractAxis]
      by_cases eq : b = target
      · subst eq
        rw [ite_eq_left rfl]
        exact ⟨List.mem_cons_self, heq⟩
      · rw [ite_eq_right eq]
        have inTail : target ∈ bs := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm eq
          | inr h => exact h
        have ⟨hm, hx⟩ := pairedLhsContractAxis_mem_and_extent as bs htail target inTail
        exact ⟨List.mem_cons_of_mem _ hm, hx⟩
  | [], _ :: _, hmatch, _, _ => absurd hmatch (by simp [DotGeneralSpec.matchingExtents])
  | _ :: _, [], hmatch, _, _ => absurd hmatch (by simp [DotGeneralSpec.matchingExtents])

theorem pairedRhsContractAxis_mem_and_extent {lhsShape rhsShape : Shape} :
    (as bs : List Nat) →
    DotGeneralSpec.matchingExtents lhsShape rhsShape as bs = true →
    (target : Nat) → target ∈ as →
    pairedRhsContractAxis as bs target ∈ bs ∧
      rhsShape.getD (pairedRhsContractAxis as bs target) 0 = lhsShape.getD target 0
  | [], [], _, _, h => nomatch h
  | a :: as, b :: bs, hmatch, target, hmem => by
      have ⟨heq, htail⟩ := DotGeneralSpec.matchingExtents_head hmatch
      simp only [pairedRhsContractAxis]
      by_cases eq : a = target
      · subst eq
        rw [ite_eq_left rfl]
        exact ⟨List.mem_cons_self, heq.symm⟩
      · rw [ite_eq_right eq]
        have inTail : target ∈ as := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm eq
          | inr h => exact h
        have ⟨hm, hx⟩ := pairedRhsContractAxis_mem_and_extent as bs htail target inTail
        exact ⟨List.mem_cons_of_mem _ hm, hx⟩
  | [], _ :: _, hmatch, _, _ => absurd hmatch (by simp [DotGeneralSpec.matchingExtents])
  | _ :: _, [], hmatch, _, _ => absurd hmatch (by simp [DotGeneralSpec.matchingExtents])

private theorem shapeAlong_append (shape : Shape) (a b : List Nat) :
    DotGeneralSpec.shapeAlong shape (a ++ b) =
      DotGeneralSpec.shapeAlong shape a ++ DotGeneralSpec.shapeAlong shape b :=
  List.map_append ..

private theorem extractAlong_append (shape : Shape) (idx : Shape.Index shape)
    (a b : List Nat) (hA : ∀ x ∈ a, x < shape.length) (hB : ∀ x ∈ b, x < shape.length) :
    extractAlong shape idx (a ++ b)
        (fun x hx => (List.mem_append.mp hx).elim (hA x) (hB x)) =
      castIndex (shapeAlong_append shape a b).symm
        (indexJoin (extractAlong shape idx a hA) (extractAlong shape idx b hB)) := by
  induction a with
  | nil => rfl
  | cons head tail ih =>
      have hTail := ih (fun x hx => hA x (List.mem_cons_of_mem _ hx))
      have hApp := shapeAlong_append shape tail b
      change (getCoord shape idx ⟨head, hA head List.mem_cons_self⟩,
        extractAlong shape idx (tail ++ b) _) = _
      rw [hTail]
      exact (castIndex_cons rfl hApp.symm
        (getCoord shape idx ⟨head, hA head List.mem_cons_self⟩)
        (indexJoin (extractAlong shape idx tail (fun x hx => hA x (List.mem_cons_of_mem _ hx)))
          (extractAlong shape idx b hB))).symm

theorem shapeAlong_range :
    (shape : Shape) → DotGeneralSpec.shapeAlong shape (List.range shape.length) = shape
  | [] => rfl
  | d :: rest => by
      simp only [DotGeneralSpec.shapeAlong, List.length_cons, List.range_succ_eq_map,
        List.map_cons, List.map_map, List.getD_cons_zero]
      exact congrArg (List.cons d) (by
        simpa only [DotGeneralSpec.shapeAlong, Function.comp_def, List.getD_cons_succ] using
          shapeAlong_range rest)

private theorem shapeAlong_map_succ (d : Nat) (rest : Shape) (axes : List Nat) :
    DotGeneralSpec.shapeAlong (d :: rest) (axes.map (· + 1)) =
      DotGeneralSpec.shapeAlong rest axes := by
  simp only [DotGeneralSpec.shapeAlong, List.map_map, Function.comp_def, List.getD_cons_succ]

private theorem extractAlong_map_succ (d : Nat) (rest : Shape) (c : Fin d) (tail : Shape.Index rest) :
    (axes : List Nat) → (h : ∀ a ∈ axes.map (· + 1), a < (d :: rest).length) →
    extractAlong (d :: rest) (c, tail) (axes.map (· + 1)) h =
      castIndex (shapeAlong_map_succ d rest axes).symm
        (extractAlong rest tail axes (fun a ha =>
          Nat.lt_of_succ_lt_succ (h (a + 1) (List.mem_map.mpr ⟨a, ha, rfl⟩))))
  | [], _ => rfl
  | axis :: more, h => by
      have hTail := extractAlong_map_succ d rest c tail more
        (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have hEq := shapeAlong_map_succ d rest more
      change (getCoord rest tail ⟨axis, _⟩, extractAlong (d :: rest) (c, tail) (more.map (· + 1)) _) = _
      rw [hTail]
      exact (castIndex_cons rfl hEq.symm
        (getCoord rest tail ⟨axis, Nat.lt_of_succ_lt_succ (h (axis + 1) List.mem_cons_self)⟩)
        (extractAlong rest tail more (fun a ha =>
          Nat.lt_of_succ_lt_succ (h (a + 1) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, ha, rfl⟩)))))).symm

private theorem extractAlong_congr_axes (shape : Shape) (idx : Shape.Index shape)
    {a1 a2 : List Nat} (hEq : a1 = a2) (h1 : ∀ a ∈ a1, a < shape.length)
    (h2 : ∀ a ∈ a2, a < shape.length) (hShape1 : DotGeneralSpec.shapeAlong shape a1 = shape)
    (hShape2 : DotGeneralSpec.shapeAlong shape a2 = shape)
    (hBody : extractAlong shape idx a2 h2 = castIndex hShape2.symm idx) :
    extractAlong shape idx a1 h1 = castIndex hShape1.symm idx := by
  subst hEq
  exact hBody

theorem extractAlong_range :
    (shape : Shape) → (idx : Shape.Index shape) →
    (h : ∀ a ∈ List.range shape.length, a < shape.length) →
    extractAlong shape idx (List.range shape.length) h = castIndex (shapeAlong_range shape).symm idx
  | [], (), _ => rfl
  | d :: rest, (c, tail), h => by
      have hRange : List.range (d :: rest).length = 0 :: (List.range rest.length).map (· + 1) := by
        simp only [List.length_cons, List.range_succ_eq_map]
      have hRest := extractAlong_range rest tail (fun a ha => List.mem_range.mp ha)
      have hStep := extractAlong_map_succ d rest c tail (List.range rest.length)
        (fun a ha => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
          exact Nat.succ_lt_succ (List.mem_range.mp hk))
      have hEq : DotGeneralSpec.shapeAlong (d :: rest) (0 :: (List.range rest.length).map (· + 1)) =
          d :: rest := by
        simpa only [hRange] using shapeAlong_range (d :: rest)
      refine extractAlong_congr_axes (d :: rest) (c, tail) hRange h
        (fun a ha => h a (hRange ▸ ha)) (shapeAlong_range (d :: rest)) hEq ?_
      have h1 := shapeAlong_map_succ d rest (List.range rest.length)
      have h2 := shapeAlong_range rest
      have h12 : DotGeneralSpec.shapeAlong (d :: rest) ((List.range rest.length).map (· + 1)) = rest :=
        h1.trans h2
      change (c, extractAlong (d :: rest) (c, tail) ((List.range rest.length).map (· + 1)) _) = _
      rw [hStep, hRest, castIndex_trans]
      exact (castIndex_cons rfl h12.symm c tail).symm

/-- Output axis order of `lhsGradSpec` expressed as axes of `lhsShape`. -/
def lhsGradAxisOrder (spec : DotGeneralSpec) (lhsShape rhsShape : Shape) : List Nat :=
  spec.lhsBatch ++ spec.lhsFreeAxes lhsShape ++
    ((lhsGradSpec spec lhsShape rhsShape).rhsFreeAxes rhsShape).map
      (pairedLhsContractAxis spec.lhsContract spec.rhsContract)

/-- Output axis order of `rhsGradSpec` expressed as axes of `rhsShape`. -/
def rhsGradAxisOrder (spec : DotGeneralSpec) (lhsShape rhsShape : Shape) : List Nat :=
  spec.rhsBatch ++
    ((rhsGradSpec spec lhsShape).lhsFreeAxes lhsShape).map
      (pairedRhsContractAxis spec.lhsContract spec.rhsContract) ++
    spec.rhsFreeAxes rhsShape

/-- Output axis order of `rhsGradSwapSpec` expressed as axes of `rhsShape`. -/
def rhsGradSwapAxisOrder (spec : DotGeneralSpec) (lhsShape rhsShape : Shape) : List Nat :=
  spec.rhsBatch ++
    spec.rhsFreeAxes rhsShape ++
    ((rhsGradSwapSpec spec lhsShape).rhsFreeAxes lhsShape).map
      (pairedRhsContractAxis spec.lhsContract spec.rhsContract)

/-- Fast `O(rank)` check that `lhsGradSpec` directly outputs `lhsShape` with identity axis order. -/
def lhsGradIsCanonical (spec : DotGeneralSpec) (lhsShape rhsShape : Shape) : Bool :=
  lhsGradAxisOrder spec lhsShape rhsShape == List.range lhsShape.length

/-- Fast `O(rank)` check that `rhsGradSpec` directly outputs `rhsShape` with identity axis order. -/
def rhsGradIsCanonical (spec : DotGeneralSpec) (lhsShape rhsShape : Shape) : Bool :=
  rhsGradAxisOrder spec lhsShape rhsShape == List.range rhsShape.length

/-- Fast `O(rank)` check that `rhsGradSwapSpec` directly outputs `rhsShape` with identity axis order. -/
def rhsGradSwapIsCanonical (spec : DotGeneralSpec) (lhsShape rhsShape : Shape) : Bool :=
  rhsGradSwapAxisOrder spec lhsShape rhsShape == List.range rhsShape.length

private theorem range_split3 (a b c : Nat) :
    List.range (a + (b + c)) =
      List.range a ++ (List.range b).map (· + a) ++ (List.range c).map (· + (a + b)) := by
  rw [List.range_add, List.range_add, List.map_append, List.map_map, ← List.append_assoc]
  congr 1
  · congr 1
    exact List.map_congr_left fun x _ => Nat.add_comm a x
  · exact List.map_congr_left fun x _ => by simp only [Function.comp_def]; omega

private theorem freeAxes_range_block (nB nLF nRF : Nat) :
    DotGeneralSpec.freeAxes (nB + (nLF + nRF))
        (List.range nB ++ (List.range nRF).map (· + (nB + nLF))) =
      (List.range nLF).map (· + nB) := by
  simp only [DotGeneralSpec.freeAxes, range_split3 nB nLF nRF, List.filter_append]
  have h1 : (List.range nB).filter (fun x =>
      !(List.range nB ++ (List.range nRF).map (· + (nB + nLF))).contains x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hmem : (List.range nB ++ (List.range nRF).map (· + (nB + nLF))).contains x = true := by
      rw [List.contains_eq_mem, decide_eq_true_eq]
      exact List.mem_append_left _ hx
    rw [hmem]
    decide
  have h2 : ((List.range nLF).map (· + nB)).filter (fun x =>
      !(List.range nB ++ (List.range nRF).map (· + (nB + nLF))).contains x) =
      (List.range nLF).map (· + nB) := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hkLt := List.mem_range.mp hk
    have hnot : (List.range nB ++ (List.range nRF).map (· + (nB + nLF))).contains (k + nB) = false := by
      rw [List.contains_eq_mem, decide_eq_false_iff_not]
      intro hm
      cases List.mem_append.mp hm with
      | inl h => have := List.mem_range.mp h; omega
      | inr h => obtain ⟨m, _, heq⟩ := List.mem_map.mp h; omega
    rw [hnot]
    rfl
  have h3 : ((List.range nRF).map (· + (nB + nLF))).filter (fun x =>
      !(List.range nB ++ (List.range nRF).map (· + (nB + nLF))).contains x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hmem : (List.range nB ++ (List.range nRF).map (· + (nB + nLF))).contains x = true := by
      rw [List.contains_eq_mem, decide_eq_true_eq]
      exact List.mem_append_right _ hx
    rw [hmem]
    decide
  rw [h1, h2, h3, List.nil_append, List.append_nil]

private theorem freeAxes_range_tail (nB nLF nRF : Nat) :
    DotGeneralSpec.freeAxes (nB + (nLF + nRF))
        (List.range nB ++ (List.range nLF).map (· + nB)) =
      (List.range nRF).map (· + (nB + nLF)) := by
  simp only [DotGeneralSpec.freeAxes, range_split3 nB nLF nRF, List.filter_append]
  have h1 : (List.range nB).filter (fun x =>
      !(List.range nB ++ (List.range nLF).map (· + nB)).contains x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hmem : (List.range nB ++ (List.range nLF).map (· + nB)).contains x = true := by
      rw [List.contains_eq_mem, decide_eq_true_eq]
      exact List.mem_append_left _ hx
    rw [hmem]
    decide
  have h2 : ((List.range nLF).map (· + nB)).filter (fun x =>
      !(List.range nB ++ (List.range nLF).map (· + nB)).contains x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have hmem : (List.range nB ++ (List.range nLF).map (· + nB)).contains x = true := by
      rw [List.contains_eq_mem, decide_eq_true_eq]
      exact List.mem_append_right _ hx
    rw [hmem]
    decide
  have h3 : ((List.range nRF).map (· + (nB + nLF))).filter (fun x =>
      !(List.range nB ++ (List.range nLF).map (· + nB)).contains x) =
      (List.range nRF).map (· + (nB + nLF)) := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hnot : (List.range nB ++ (List.range nLF).map (· + nB)).contains (k + (nB + nLF)) = false := by
      rw [List.contains_eq_mem, decide_eq_false_iff_not]
      intro hm
      cases List.mem_append.mp hm with
      | inl h => have := List.mem_range.mp h; omega
      | inr h =>
          obtain ⟨m, hm2, heq⟩ := List.mem_map.mp h
          have := List.mem_range.mp hm2
          omega
    rw [hnot]
    rfl
  rw [h1, h2, h3, List.nil_append, List.nil_append]

private theorem shapeAlong_range_prefix (a b : Shape) :
    DotGeneralSpec.shapeAlong (a ++ b) (List.range a.length) = a := by
  apply List.ext_getElem
  · simp [DotGeneralSpec.shapeAlong]
  · intro i _ h2
    simp only [DotGeneralSpec.shapeAlong, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
    rfl

private theorem shapeAlong_range_shifted (a b c : Shape) :
    DotGeneralSpec.shapeAlong (a ++ (b ++ c)) ((List.range b.length).map (· + a.length)) = b := by
  apply List.ext_getElem
  · simp [DotGeneralSpec.shapeAlong]
  · intro i _ h2
    simp only [DotGeneralSpec.shapeAlong, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show i + a.length - a.length = i by omega, List.getElem?_append_left h2,
      List.getElem?_eq_getElem h2]
    rfl

private theorem shapeAlong_range_suffix (a b c : Shape) :
    DotGeneralSpec.shapeAlong (a ++ (b ++ c))
        ((List.range c.length).map (· + (a.length + b.length))) = c := by
  apply List.ext_getElem
  · simp [DotGeneralSpec.shapeAlong]
  · intro i _ h2
    simp only [DotGeneralSpec.shapeAlong, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show i + (a.length + b.length) - a.length = i + b.length by omega,
      List.getElem?_append_right (by omega),
      show i + b.length - b.length = i by omega, List.getElem?_eq_getElem h2]
    rfl

theorem lhsGrad_rhsFreeAxes_subset {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (_valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    ∀ b ∈ (lhsGradSpec spec lhsShape rhsShape).rhsFreeAxes rhsShape, b ∈ spec.rhsContract := by
  intro b hb
  have ⟨hLt, hNotUsed⟩ := mem_freeAxes_iff.mp hb
  simp only [lhsGradSpec, List.mem_append, not_or] at hNotUsed
  exact Classical.byContradiction fun hNotC =>
    hNotUsed.2 (mem_freeAxes_iff.mpr ⟨hLt, fun h => (List.mem_append.mp h).elim hNotUsed.1 hNotC⟩)

theorem rhsGrad_lhsFreeAxes_subset {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (_valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    ∀ a ∈ (rhsGradSpec spec lhsShape).lhsFreeAxes lhsShape, a ∈ spec.lhsContract := by
  intro a ha
  have ⟨hLt, hNotUsed⟩ := mem_freeAxes_iff.mp ha
  simp only [rhsGradSpec, List.mem_append, not_or] at hNotUsed
  exact Classical.byContradiction fun hNotC =>
    hNotUsed.2 (mem_freeAxes_iff.mpr ⟨hLt, fun h => (List.mem_append.mp h).elim hNotUsed.1 hNotC⟩)

theorem lhsGradAxisOrder_bounds {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    ∀ a ∈ lhsGradAxisOrder spec lhsShape rhsShape, a < lhsShape.length := by
  intro a ha
  simp only [lhsGradAxisOrder, List.mem_append] at ha
  rcases ha with (hb | hf) | hm
  · exact lhsBatch_bounds valid a hb
  · exact freeAxes_bounds lhsShape.length _ a hf
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    have hInC := lhsGrad_rhsFreeAxes_subset spec valid b hb
    have ⟨hMem, _⟩ := pairedLhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
      (DotGeneralSpec.matchingContract_of_valid valid) b hInC
    exact lhsContract_bounds valid _ hMem

theorem rhsGradAxisOrder_bounds {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    ∀ b ∈ rhsGradAxisOrder spec lhsShape rhsShape, b < rhsShape.length := by
  intro b hb
  simp only [rhsGradAxisOrder, List.mem_append] at hb
  rcases hb with (hb1 | hm) | hf
  · exact rhsBatch_bounds valid b hb1
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    have hInC := rhsGrad_lhsFreeAxes_subset spec valid a ha
    have ⟨hMem, _⟩ := pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
      (DotGeneralSpec.matchingContract_of_valid valid) a hInC
    exact rhsContract_bounds valid _ hMem
  · exact freeAxes_bounds rhsShape.length _ b hf

theorem rhsGradSwapAxisOrder_bounds {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    ∀ b ∈ rhsGradSwapAxisOrder spec lhsShape rhsShape, b < rhsShape.length := by
  intro b hb
  simp only [rhsGradSwapAxisOrder, List.mem_append] at hb
  rcases hb with (hb1 | hf) | hm
  · exact rhsBatch_bounds valid b hb1
  · exact freeAxes_bounds rhsShape.length _ b hf
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    have hInC : a ∈ spec.lhsContract := rhsGrad_lhsFreeAxes_subset spec valid a ha
    have ⟨hMem, _⟩ := pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
      (DotGeneralSpec.matchingContract_of_valid valid) a hInC
    exact rhsContract_bounds valid _ hMem

/-- The output shape of `lhsGradSpec` is `shapeAlong lhsShape (lhsGradAxisOrder ...)`. -/
theorem lhsGradSpec_outputShape_eq {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    (lhsGradSpec spec lhsShape rhsShape).outputShape outShape rhsShape =
      DotGeneralSpec.shapeAlong lhsShape (lhsGradAxisOrder spec lhsShape rhsShape) := by
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  subst hOutEq
  let g := lhsGradSpec spec lhsShape rhsShape
  have hOutLen : (spec.outputShape lhsShape rhsShape).length =
      spec.lhsBatch.length + ((spec.lhsFreeAxes lhsShape).length + (spec.rhsFreeAxes rhsShape).length) := by
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape, List.length_append, shapeAlong_length]
  have hB : g.batchShape (spec.outputShape lhsShape rhsShape) = spec.batchShape lhsShape := by
    simp only [g, lhsGradSpec, DotGeneralSpec.batchShape, DotGeneralSpec.outputShape]
    have hLen : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    rw [hLen]
    exact shapeAlong_range_prefix _ _
  have hLF : g.lhsFreeShape (spec.outputShape lhsShape rhsShape) = spec.lhsFreeShape lhsShape := by
    have hAxes : g.lhsFreeAxes (spec.outputShape lhsShape rhsShape) =
        (List.range (spec.lhsFreeAxes lhsShape).length).map (· + spec.lhsBatch.length) := by
      simp only [g, lhsGradSpec, DotGeneralSpec.lhsFreeAxes, hOutLen]
      exact freeAxes_range_block _ _ _
    rw [DotGeneralSpec.lhsFreeShape, hAxes]
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape]
    have hLen1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    have hLen2 : (spec.lhsFreeAxes lhsShape).length =
        (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
      (shapeAlong_length _ _).symm
    rw [hLen1, hLen2]
    exact shapeAlong_range_shifted _ _ _
  have hRF : g.rhsFreeShape rhsShape =
      DotGeneralSpec.shapeAlong lhsShape
        ((g.rhsFreeAxes rhsShape).map (pairedLhsContractAxis spec.lhsContract spec.rhsContract)) := by
    simp only [DotGeneralSpec.rhsFreeShape, DotGeneralSpec.shapeAlong, List.map_map]
    refine List.map_congr_left fun b hb => ?_
    have hInC := lhsGrad_rhsFreeAxes_subset spec valid b hb
    exact (pairedLhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
      (DotGeneralSpec.matchingContract_of_valid valid) b hInC).2.symm
  change g.batchShape (spec.outputShape lhsShape rhsShape) ++
    (g.lhsFreeShape (spec.outputShape lhsShape rhsShape) ++ g.rhsFreeShape rhsShape) = _
  rw [hB, hLF, hRF]
  simp only [lhsGradAxisOrder, shapeAlong_append, DotGeneralSpec.batchShape,
    DotGeneralSpec.lhsFreeShape, List.append_assoc, g]

/-- The output shape of `rhsGradSpec` is `shapeAlong rhsShape (rhsGradAxisOrder ...)`. -/
theorem rhsGradSpec_outputShape_eq {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    (rhsGradSpec spec lhsShape).outputShape lhsShape outShape =
      DotGeneralSpec.shapeAlong rhsShape (rhsGradAxisOrder spec lhsShape rhsShape) := by
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  subst hOutEq
  let g := rhsGradSpec spec lhsShape
  have hOutLen : (spec.outputShape lhsShape rhsShape).length =
      spec.lhsBatch.length + ((spec.lhsFreeAxes lhsShape).length + (spec.rhsFreeAxes rhsShape).length) := by
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape, List.length_append, shapeAlong_length]
  have hB : g.batchShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsBatch :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingBatch_of_valid valid)
  have hLF : g.lhsFreeShape lhsShape =
      DotGeneralSpec.shapeAlong rhsShape
        ((g.lhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract)) := by
    simp only [DotGeneralSpec.lhsFreeShape, DotGeneralSpec.shapeAlong, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have hInC := rhsGrad_lhsFreeAxes_subset spec valid a ha
    exact (pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
      (DotGeneralSpec.matchingContract_of_valid valid) a hInC).2.symm
  have hRF : g.rhsFreeShape (spec.outputShape lhsShape rhsShape) = spec.rhsFreeShape rhsShape := by
    have hAxes : g.rhsFreeAxes (spec.outputShape lhsShape rhsShape) =
        (List.range (spec.rhsFreeAxes rhsShape).length).map
          (· + (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length)) := by
      simp only [g, rhsGradSpec, DotGeneralSpec.rhsFreeAxes, hOutLen]
      exact freeAxes_range_tail _ _ _
    rw [DotGeneralSpec.rhsFreeShape, hAxes]
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape]
    have hLen1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    have hLen2 : (spec.lhsFreeAxes lhsShape).length =
        (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
      (shapeAlong_length _ _).symm
    have hLen3 : (spec.rhsFreeAxes rhsShape).length =
        (DotGeneralSpec.shapeAlong rhsShape (spec.rhsFreeAxes rhsShape)).length :=
      (shapeAlong_length _ _).symm
    rw [hLen1, hLen2, hLen3]
    exact shapeAlong_range_suffix _ _ _
  change g.batchShape lhsShape ++
    (g.lhsFreeShape lhsShape ++ g.rhsFreeShape (spec.outputShape lhsShape rhsShape)) = _
  rw [hB, hLF, hRF]
  simp only [rhsGradAxisOrder, shapeAlong_append, DotGeneralSpec.rhsFreeShape, List.append_assoc, g]

/-- The output shape of `rhsGradSwapSpec` is `shapeAlong rhsShape (rhsGradSwapAxisOrder ...)`. -/
theorem rhsGradSwapSpec_outputShape_eq {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape) :
    (rhsGradSwapSpec spec lhsShape).outputShape outShape lhsShape =
      DotGeneralSpec.shapeAlong rhsShape (rhsGradSwapAxisOrder spec lhsShape rhsShape) := by
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  subst hOutEq
  let g := rhsGradSwapSpec spec lhsShape
  have hOutLen : (spec.outputShape lhsShape rhsShape).length =
      spec.lhsBatch.length + ((spec.lhsFreeAxes lhsShape).length + (spec.rhsFreeAxes rhsShape).length) := by
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape, List.length_append, shapeAlong_length]
  have hB : g.batchShape (spec.outputShape lhsShape rhsShape) =
      DotGeneralSpec.shapeAlong rhsShape spec.rhsBatch := by
    have h1 : g.batchShape (spec.outputShape lhsShape rhsShape) = spec.batchShape lhsShape := by
      simp only [g, rhsGradSwapSpec, DotGeneralSpec.batchShape, DotGeneralSpec.outputShape]
      have hLen : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
        (shapeAlong_length _ _).symm
      rw [hLen]
      exact shapeAlong_range_prefix _ _
    exact h1.trans (shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingBatch_of_valid valid))
  have hLF : g.lhsFreeShape (spec.outputShape lhsShape rhsShape) = spec.rhsFreeShape rhsShape := by
    have hAxes : g.lhsFreeAxes (spec.outputShape lhsShape rhsShape) =
        (List.range (spec.rhsFreeAxes rhsShape).length).map
          (· + (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length)) := by
      simp only [g, rhsGradSwapSpec, DotGeneralSpec.lhsFreeAxes, hOutLen]
      exact freeAxes_range_tail _ _ _
    rw [DotGeneralSpec.lhsFreeShape, hAxes]
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape]
    have hLen1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    have hLen2 : (spec.lhsFreeAxes lhsShape).length =
        (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
      (shapeAlong_length _ _).symm
    have hLen3 : (spec.rhsFreeAxes rhsShape).length =
        (DotGeneralSpec.shapeAlong rhsShape (spec.rhsFreeAxes rhsShape)).length :=
      (shapeAlong_length _ _).symm
    rw [hLen1, hLen2, hLen3]
    exact shapeAlong_range_suffix _ _ _
  have hRF : g.rhsFreeShape lhsShape =
      DotGeneralSpec.shapeAlong rhsShape
        ((g.rhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract)) := by
    simp only [DotGeneralSpec.rhsFreeShape, DotGeneralSpec.shapeAlong, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    have hInC : a ∈ spec.lhsContract := rhsGrad_lhsFreeAxes_subset spec valid a ha
    exact (pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
      (DotGeneralSpec.matchingContract_of_valid valid) a hInC).2.symm
  change g.batchShape (spec.outputShape lhsShape rhsShape) ++
    (g.lhsFreeShape (spec.outputShape lhsShape rhsShape) ++ g.rhsFreeShape lhsShape) = _
  rw [hB, hLF, hRF]
  simp only [rhsGradSwapAxisOrder, shapeAlong_append, DotGeneralSpec.rhsFreeShape,
    List.append_assoc, g]

/-- Map a `lhsShape` index into the output shape of `lhsGradSpec`. -/
def lhsGradOutIdx {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (i : Shape.Index lhsShape) :
    Shape.Index ((lhsGradSpec spec lhsShape rhsShape).outputShape outShape rhsShape) :=
  castIndex (lhsGradSpec_outputShape_eq spec valid).symm
    (extractAlong lhsShape i (lhsGradAxisOrder spec lhsShape rhsShape)
      (lhsGradAxisOrder_bounds spec valid))

/-- Map a `rhsShape` index into the output shape of `rhsGradSpec`. -/
def rhsGradOutIdx {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (j : Shape.Index rhsShape) :
    Shape.Index ((rhsGradSpec spec lhsShape).outputShape lhsShape outShape) :=
  castIndex (rhsGradSpec_outputShape_eq spec valid).symm
    (extractAlong rhsShape j (rhsGradAxisOrder spec lhsShape rhsShape)
      (rhsGradAxisOrder_bounds spec valid))

/-- Map a `rhsShape` index into the output shape of `rhsGradSwapSpec`. -/
def rhsGradSwapOutIdx {lhsShape rhsShape outShape : Shape} (spec : DotGeneralSpec)
    (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (j : Shape.Index rhsShape) :
    Shape.Index ((rhsGradSwapSpec spec lhsShape).outputShape outShape lhsShape) :=
  castIndex (rhsGradSwapSpec_outputShape_eq spec valid).symm
    (extractAlong rhsShape j (rhsGradSwapAxisOrder spec lhsShape rhsShape)
      (rhsGradSwapAxisOrder_bounds spec valid))

theorem lhsGradSpec_outputShape_canonical {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (canon : lhsGradIsCanonical spec lhsShape rhsShape = true) :
    (lhsGradSpec spec lhsShape rhsShape).outputShape outShape rhsShape = lhsShape := by
  have hOrder : lhsGradAxisOrder spec lhsShape rhsShape = List.range lhsShape.length :=
    beq_iff_eq.mp canon
  rw [lhsGradSpec_outputShape_eq spec valid, hOrder, shapeAlong_range]

theorem rhsGradSpec_outputShape_canonical {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (canon : rhsGradIsCanonical spec lhsShape rhsShape = true) :
    (rhsGradSpec spec lhsShape).outputShape lhsShape outShape = rhsShape := by
  have hOrder : rhsGradAxisOrder spec lhsShape rhsShape = List.range rhsShape.length :=
    beq_iff_eq.mp canon
  rw [rhsGradSpec_outputShape_eq spec valid, hOrder, shapeAlong_range]

theorem rhsGradSwapSpec_outputShape_canonical {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (canon : rhsGradSwapIsCanonical spec lhsShape rhsShape = true) :
    (rhsGradSwapSpec spec lhsShape).outputShape outShape lhsShape = rhsShape := by
  have hOrder : rhsGradSwapAxisOrder spec lhsShape rhsShape = List.range rhsShape.length :=
    beq_iff_eq.mp canon
  rw [rhsGradSwapSpec_outputShape_eq spec valid, hOrder, shapeAlong_range]

private theorem castIndex_extractAlong_range {s1 s2 : Shape} (axes : List Nat)
    (hOrder : axes = List.range s1.length) (hb : ∀ a ∈ axes, a < s1.length)
    (h1 : DotGeneralSpec.shapeAlong s1 axes = s2) (h2 : s1 = s2) (i : Shape.Index s1) :
    castIndex h1 (extractAlong s1 i axes hb) = castIndex h2 i := by
  subst hOrder
  rw [extractAlong_range s1 i hb, castIndex_trans]

theorem lhsGradOutIdx_canonical {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (canon : lhsGradIsCanonical spec lhsShape rhsShape = true)
    (i : Shape.Index lhsShape) :
    lhsGradOutIdx spec valid i = castIndex (lhsGradSpec_outputShape_canonical spec valid canon).symm i :=
  castIndex_extractAlong_range (lhsGradAxisOrder spec lhsShape rhsShape) (beq_iff_eq.mp canon)
    (lhsGradAxisOrder_bounds spec valid) (lhsGradSpec_outputShape_eq spec valid).symm
    (lhsGradSpec_outputShape_canonical spec valid canon).symm i

theorem rhsGradOutIdx_canonical {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (canon : rhsGradIsCanonical spec lhsShape rhsShape = true)
    (j : Shape.Index rhsShape) :
    rhsGradOutIdx spec valid j = castIndex (rhsGradSpec_outputShape_canonical spec valid canon).symm j :=
  castIndex_extractAlong_range (rhsGradAxisOrder spec lhsShape rhsShape) (beq_iff_eq.mp canon)
    (rhsGradAxisOrder_bounds spec valid) (rhsGradSpec_outputShape_eq spec valid).symm
    (rhsGradSpec_outputShape_canonical spec valid canon).symm j

theorem rhsGradSwapOutIdx_canonical {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (canon : rhsGradSwapIsCanonical spec lhsShape rhsShape = true)
    (j : Shape.Index rhsShape) :
    rhsGradSwapOutIdx spec valid j =
      castIndex (rhsGradSwapSpec_outputShape_canonical spec valid canon).symm j :=
  castIndex_extractAlong_range (rhsGradSwapAxisOrder spec lhsShape rhsShape) (beq_iff_eq.mp canon)
    (rhsGradSwapAxisOrder_bounds spec valid) (rhsGradSwapSpec_outputShape_eq spec valid).symm
    (rhsGradSwapSpec_outputShape_canonical spec valid canon).symm j


/-! ### Pointwise agreement of `Base.dotGeneralAt` on the adjoint specs -/

private theorem indexSplit_castIndex_append {a1 a2 b1 b2 : Shape}
    (ha : a1 = a2) (hb : b1 = b2) (idx : Shape.Index (a1 ++ b1)) :
    DotGeneralSpec.indexSplit (castIndex (congrBoth List.append ha hb) idx) =
      (castIndex ha (DotGeneralSpec.indexSplit idx).1,
       castIndex hb (DotGeneralSpec.indexSplit idx).2) := by
  cases ha
  cases hb
  rfl

private theorem getCoord_castIndex_val {s1 s2 : Shape} (h : s1 = s2) (i : Shape.Index s1)
    (axis : Fin s2.length) :
    (getCoord s2 (castIndex h i) axis).val =
      (getCoord s1 i ⟨axis.val, h ▸ axis.isLt⟩).val := by
  cases h
  rfl

private theorem getCoord_indexJoin_left_val {left right : Shape}
    (l : Shape.Index left) (r : Shape.Index right)
    (axis : Fin (left ++ right).length) (hl : axis.val < left.length) :
    (getCoord (left ++ right) (indexJoin l r) axis).val =
      (getCoord left l ⟨axis.val, hl⟩).val := by
  induction left with
  | nil => exact absurd hl (Nat.not_lt_zero _)
  | cons d rest ih =>
      rcases l with ⟨c, lTail⟩
      rcases axis with ⟨k, hk⟩
      cases k with
      | zero => rfl
      | succ m =>
          exact ih lTail ⟨m, Nat.lt_of_succ_lt_succ hk⟩ (Nat.lt_of_succ_lt_succ hl)

private theorem getCoord_indexJoin_right_val {left right : Shape}
    (l : Shape.Index left) (r : Shape.Index right)
    (axis : Fin (left ++ right).length) (hr : left.length ≤ axis.val) :
    (getCoord (left ++ right) (indexJoin l r) axis).val =
      (getCoord right r ⟨axis.val - left.length, by
        have hlt : axis.val < left.length + right.length := List.length_append ▸ axis.isLt
        omega⟩).val := by
  induction left with
  | nil =>
      rcases l with ⟨⟩
      rfl
  | cons d rest ih =>
      rcases l with ⟨c, lTail⟩
      rcases axis with ⟨k, hk⟩
      cases k with
      | zero => exact absurd hr (Nat.not_le.mpr (Nat.succ_pos _))
      | succ m =>
          exact (ih lTail ⟨m, Nat.lt_of_succ_lt_succ hk⟩ (Nat.le_of_succ_le_succ hr)).trans
            (getCoord_val_congr right r _ _ (Nat.succ_sub_succ m rest.length).symm)

private theorem findAxisCoord_axes_val_congr (shape : Shape) (target : Nat)
    {a1 a2 : List Nat} (hEq : a1 = a2)
    (c1 : Shape.Index (DotGeneralSpec.shapeAlong shape a1))
    (k : Nat) (hk1 : k < (DotGeneralSpec.shapeAlong shape a1).length)
    (hk2 : k < (DotGeneralSpec.shapeAlong shape a2).length)
    (hBody : ∃ c, DotGeneralSpec.findAxisCoord shape target a2 (castIndex (by rw [hEq]) c1) = some c ∧
      c.val = (getCoord _ (castIndex (by rw [hEq]) c1) ⟨k, hk2⟩).val) :
    ∃ c, DotGeneralSpec.findAxisCoord shape target a1 c1 = some c ∧
      c.val = (getCoord _ c1 ⟨k, hk1⟩).val := by
  subst hEq
  exact hBody

private theorem findAxisCoord_range_shift_val (shape : Shape) (offset n target : Nat)
    (coords : Shape.Index (DotGeneralSpec.shapeAlong shape ((List.range n).map (· + offset))))
    (hLo : offset ≤ target) (hHi : target < offset + n) :
    ∃ c, DotGeneralSpec.findAxisCoord shape target ((List.range n).map (· + offset)) coords = some c ∧
      c.val = (getCoord _ coords ⟨target - offset, by
        rw [shapeAlong_length, List.length_map, List.length_range]; omega⟩).val := by
  induction n generalizing offset with
  | zero => omega
  | succ m ih =>
      have hList : (List.range (m + 1)).map (· + offset) =
          offset :: (List.range m).map (· + (offset + 1)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrBoth List.cons (Nat.zero_add offset) ?_
        exact List.map_congr_left fun x _ => by
          show (x + 1) + offset = x + (offset + 1)
          omega
      refine findAxisCoord_axes_val_congr shape target hList coords (target - offset)
        (by rw [shapeAlong_length, List.length_map, List.length_range]; omega)
        (by rw [shapeAlong_length, List.length_cons, List.length_map, List.length_range]; omega) ?_
      rcases castIndex (by rw [hList]) coords with ⟨c0, tail⟩
      let sCons := DotGeneralSpec.shapeAlong shape (offset :: (List.range m).map (· + (offset + 1)))
      let idxCons : Shape.Index sCons := (c0, tail)
      simp only [DotGeneralSpec.findAxisCoord]
      by_cases eq : offset = target
      · subst eq
        rw [dite_eq_left rfl]
        refine ⟨c0, rfl, ?_⟩
        exact (getCoord_val_congr sCons idxCons
          (by rw [shapeAlong_length, List.length_cons, List.length_map, List.length_range]; omega)
          (by rw [shapeAlong_length, List.length_cons]; exact Nat.succ_pos _)
          (Nat.sub_self offset)).symm
      · rw [dite_eq_right eq]
        obtain ⟨c, hc, hval⟩ := ih (offset + 1) tail (by omega) (by omega)
        refine ⟨c, hc, hval.trans ?_⟩
        have hSub : target - offset = (target - (offset + 1)) + 1 := by omega
        exact (getCoord_val_congr sCons idxCons
          (by rw [shapeAlong_length, List.length_cons, List.length_map, List.length_range]; omega)
          (by rw [shapeAlong_length, List.length_cons, List.length_map, List.length_range]; omega)
          hSub).symm

private theorem findAxisCoord_range_prefix_val (shape : Shape) (n target : Nat)
    (coords : Shape.Index (DotGeneralSpec.shapeAlong shape (List.range n)))
    (hHi : target < n) :
    ∃ c, DotGeneralSpec.findAxisCoord shape target (List.range n) coords = some c ∧
      c.val = (getCoord _ coords ⟨target, by
        rw [shapeAlong_length, List.length_range]; exact hHi⟩).val := by
  have hMap : List.range n = (List.range n).map (· + 0) := by simp
  refine findAxisCoord_axes_val_congr shape target hMap coords target
    (by rw [shapeAlong_length, List.length_range]; exact hHi)
    (by rw [shapeAlong_length, List.length_map, List.length_range]; exact hHi) ?_
  obtain ⟨c, hc, hval⟩ := findAxisCoord_range_shift_val shape 0 n target
    (castIndex (congrArg (DotGeneralSpec.shapeAlong shape) hMap) coords) (Nat.zero_le _) (by omega)
  exact ⟨c, hc, hval.trans (getCoord_val_congr _ _ _ _ (Nat.sub_zero target))⟩

private theorem findPairedAxisCoord_pairedLhs {lhsShape rhsShape : Shape}
    (as bs : List Nat) (hmatch : DotGeneralSpec.matchingExtents lhsShape rhsShape as bs = true)
    (i : Shape.Index lhsShape) (hAs : ∀ a ∈ as, a < lhsShape.length)
    (target : Nat) (hMem : target ∈ bs) :
    DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape target as bs hmatch
        (extractAlong lhsShape i as hAs) =
      some ((pairedLhsContractAxis_mem_and_extent as bs hmatch target hMem).2 ▸
        getCoord lhsShape i ⟨pairedLhsContractAxis as bs target,
          hAs _ (pairedLhsContractAxis_mem_and_extent as bs hmatch target hMem).1⟩) := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => exact nomatch hMem
      | cons _ _ => exact absurd hmatch (by simp [DotGeneralSpec.matchingExtents])
  | cons a0 asTail ih =>
      cases bs with
      | nil => exact absurd hmatch (by simp [DotGeneralSpec.matchingExtents])
      | cons b0 bsTail =>
          have ⟨_, htail⟩ := DotGeneralSpec.matchingExtents_head hmatch
          simp only [DotGeneralSpec.findPairedAxisCoord, extractAlong]
          by_cases hb : b0 = target
          · subst hb
            rw [dite_eq_left rfl]
            have hPair : pairedLhsContractAxis (a0 :: asTail) (b0 :: bsTail) b0 = a0 := by
              simp [pairedLhsContractAxis]
            congr 1
            apply Fin.ext
            rw [fin_cast_val, fin_cast_val]
            exact getCoord_val_congr lhsShape i _ _ hPair.symm
          · rw [dite_eq_right hb]
            have inTail : target ∈ bsTail := by
              cases List.mem_cons.mp hMem with
              | inl h => exact absurd h.symm hb
              | inr h => exact h
            have hPair : pairedLhsContractAxis (a0 :: asTail) (b0 :: bsTail) target =
                pairedLhsContractAxis asTail bsTail target := by
              simp [pairedLhsContractAxis, hb]
            rw [ih bsTail htail (fun a ha => hAs a (List.mem_cons_of_mem _ ha)) inTail]
            congr 1
            apply Fin.ext
            rw [fin_cast_val, fin_cast_val]
            exact getCoord_val_congr lhsShape i _ _ hPair.symm

private theorem findAxisCoord_map_pairedLhs {lhsShape rhsShape : Shape}
    (as bs : List Nat) (hmatch : DotGeneralSpec.matchingExtents lhsShape rhsShape as bs = true)
    (i : Shape.Index lhsShape) (hAs : ∀ a ∈ as, a < lhsShape.length)
    (axes : List Nat) (hSub : ∀ b ∈ axes, b ∈ bs)
    (hAxesB : ∀ a ∈ axes.map (pairedLhsContractAxis as bs), a < lhsShape.length)
    (target : Fin rhsShape.length) (hTarget : target.val ∈ axes) :
    DotGeneralSpec.findAxisCoord rhsShape target.val axes
        (castIndex (show DotGeneralSpec.shapeAlong lhsShape (axes.map (pairedLhsContractAxis as bs)) =
            DotGeneralSpec.shapeAlong rhsShape axes by
          simp only [DotGeneralSpec.shapeAlong, List.map_map]
          exact List.map_congr_left fun b hb =>
            (pairedLhsContractAxis_mem_and_extent as bs hmatch b (hSub b hb)).2)
          (extractAlong lhsShape i (axes.map (pairedLhsContractAxis as bs)) hAxesB)) =
      DotGeneralSpec.findPairedAxisCoord lhsShape rhsShape target.val as bs hmatch
        (extractAlong lhsShape i as hAs) := by
  induction axes with
  | nil => exact nomatch hTarget
  | cons b0 more ih =>
      have hHead := pairedLhsContractAxis_mem_and_extent as bs hmatch b0 (hSub b0 List.mem_cons_self)
      have hTailShape :
          DotGeneralSpec.shapeAlong lhsShape (more.map (pairedLhsContractAxis as bs)) =
            DotGeneralSpec.shapeAlong rhsShape more := by
        simp only [DotGeneralSpec.shapeAlong, List.map_map]
        exact List.map_congr_left fun b hb =>
          (pairedLhsContractAxis_mem_and_extent as bs hmatch b (hSub b (List.mem_cons_of_mem _ hb))).2
      have hCastSplit :
          castIndex (show DotGeneralSpec.shapeAlong lhsShape ((b0 :: more).map (pairedLhsContractAxis as bs)) =
              DotGeneralSpec.shapeAlong rhsShape (b0 :: more) by
            exact congrBoth List.cons hHead.2 hTailShape)
            (extractAlong lhsShape i ((b0 :: more).map (pairedLhsContractAxis as bs)) hAxesB) =
          (Fin.cast hHead.2 (getCoord lhsShape i ⟨pairedLhsContractAxis as bs b0, hAxesB _ List.mem_cons_self⟩),
            castIndex hTailShape (extractAlong lhsShape i (more.map (pairedLhsContractAxis as bs))
              (fun a ha => hAxesB a (List.mem_cons_of_mem _ ha)))) := by
        have h1 := castIndex_cons hHead.2 hTailShape
          (getCoord lhsShape i ⟨pairedLhsContractAxis as bs b0, hAxesB _ List.mem_cons_self⟩)
          (extractAlong lhsShape i (more.map (pairedLhsContractAxis as bs))
            (fun a ha => hAxesB a (List.mem_cons_of_mem _ ha)))
        exact h1.trans (Prod.ext (Fin.ext (fin_cast_val hHead.2 _)) rfl)
      rw [hCastSplit]
      simp only [DotGeneralSpec.findAxisCoord]
      by_cases eq : b0 = target.val
      · subst eq
        rw [dite_eq_left rfl,
          findPairedAxisCoord_pairedLhs as bs hmatch i hAs target.val (hSub target.val List.mem_cons_self)]
        congr 1
        apply Fin.ext
        rw [fin_cast_val]
        rfl
      · rw [dite_eq_right eq]
        have inMore : target.val ∈ more := by
          cases List.mem_cons.mp hTarget with
          | inl h => exact absurd h.symm eq
          | inr h => exact h
        exact ih (fun b hb => hSub b (List.mem_cons_of_mem _ hb))
          (fun a ha => hAxesB a (List.mem_cons_of_mem _ ha)) inMore

private theorem matchingExtents_symm {s1 s2 : Shape} (as bs : List Nat)
    (h : DotGeneralSpec.matchingExtents s1 s2 as bs = true) :
    DotGeneralSpec.matchingExtents s2 s1 bs as = true :=
  matchingExtents_of_getElem? bs as (matchingExtents_length h).symm fun i hi1 hi2 =>
    let ⟨d, h1, h2⟩ := matchingExtents_getElem? h i hi2 hi1
    ⟨d, h2, h1⟩

private theorem pairedRhsContractAxis_eq_pairedLhs :
    (as bs : List Nat) → (target : Nat) →
    pairedRhsContractAxis as bs target = pairedLhsContractAxis bs as target
  | [], [], _ => rfl
  | a :: as, b :: bs, target => by
      simp only [pairedRhsContractAxis, pairedLhsContractAxis]
      by_cases h : a = target
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
        exact pairedRhsContractAxis_eq_pairedLhs as bs target
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

private theorem findPairedAxisCoord_ext {s1 s1' s2 : Shape}
    (as as' bs : List Nat)
    (h1 : DotGeneralSpec.matchingExtents s1 s2 as bs = true)
    (h2 : DotGeneralSpec.matchingExtents s1' s2 as' bs = true)
    (target : Nat)
    (c1 : Shape.Index (DotGeneralSpec.shapeAlong s1 as))
    (c2 : Shape.Index (DotGeneralSpec.shapeAlong s1' as'))
    (hShape : DotGeneralSpec.shapeAlong s1 as = DotGeneralSpec.shapeAlong s1' as')
    (hc : castIndex hShape c1 = c2) :
    DotGeneralSpec.findPairedAxisCoord s1 s2 target as bs h1 c1 =
      DotGeneralSpec.findPairedAxisCoord s1' s2 target as' bs h2 c2 := by
  rw [findPairedAxisCoord_eq_findAxisCoord target as bs h1 c1,
      findPairedAxisCoord_eq_findAxisCoord target as' bs h2 c2]
  congr 1
  rw [← hc, castIndex_trans]

private theorem castIndex_extractAlong_axes_congr {s1 s2 : Shape} (i : Shape.Index s1)
    {a1 a2 : List Nat} (hEq : a1 = a2)
    (h1 : ∀ a ∈ a1, a < s1.length) (h2 : ∀ a ∈ a2, a < s1.length)
    (hs1 : DotGeneralSpec.shapeAlong s1 a1 = s2) (hs2 : DotGeneralSpec.shapeAlong s1 a2 = s2) :
    castIndex hs1 (extractAlong s1 i a1 h1) = castIndex hs2 (extractAlong s1 i a2 h2) := by
  subst hEq
  rfl

private theorem extractAlong_append3 (shape : Shape) (idx : Shape.Index shape)
    (a b c : List Nat)
    (hA : ∀ x ∈ a, x < shape.length)
    (hB : ∀ x ∈ b, x < shape.length)
    (hC : ∀ x ∈ c, x < shape.length)
    (hAll : ∀ x ∈ a ++ b ++ c, x < shape.length) :
    extractAlong shape idx (a ++ b ++ c) hAll =
      castIndex (show DotGeneralSpec.shapeAlong shape a ++
          (DotGeneralSpec.shapeAlong shape b ++ DotGeneralSpec.shapeAlong shape c) =
          DotGeneralSpec.shapeAlong shape (a ++ b ++ c) by
        simp only [shapeAlong_append, List.append_assoc])
        (indexJoin (extractAlong shape idx a hA)
          (indexJoin (extractAlong shape idx b hB) (extractAlong shape idx c hC))) := by
  have hAssoc : a ++ b ++ c = a ++ (b ++ c) := List.append_assoc a b c
  have hBbc : ∀ x ∈ b ++ c, x < shape.length := fun x hx => (List.mem_append.mp hx).elim (hB x) (hC x)
  have hAabc : ∀ x ∈ a ++ (b ++ c), x < shape.length :=
    fun x hx => (List.mem_append.mp hx).elim (hA x) (hBbc x)
  have h1 := extractAlong_append shape idx a (b ++ c) hA hBbc
  have h2 := extractAlong_append shape idx b c hB hC
  have hStep : extractAlong shape idx (a ++ (b ++ c)) hAabc =
      castIndex (show DotGeneralSpec.shapeAlong shape a ++
          (DotGeneralSpec.shapeAlong shape b ++ DotGeneralSpec.shapeAlong shape c) =
          DotGeneralSpec.shapeAlong shape (a ++ (b ++ c)) by
        simp only [shapeAlong_append])
        (indexJoin (extractAlong shape idx a hA)
          (indexJoin (extractAlong shape idx b hB) (extractAlong shape idx c hC))) := by
    rw [h1, h2]
    have hs1 := shapeAlong_append shape b c
    have hs2 := shapeAlong_append shape a (b ++ c)
    have hJoin :
        ∀ {s1 s2 : Shape} (hEq : s1 = s2) (l : Shape.Index (DotGeneralSpec.shapeAlong shape a))
          (r : Shape.Index s1),
          indexJoin l (castIndex hEq r) =
            castIndex (congrArg (DotGeneralSpec.shapeAlong shape a ++ ·) hEq) (indexJoin l r) := by
      intro s1 s2 hEq l r
      cases hEq
      rfl
    rw [hJoin hs1.symm, castIndex_trans]
  have hCongr :
      castIndex (by rw [hAssoc]) (extractAlong shape idx (a ++ b ++ c) hAll) =
        extractAlong shape idx (a ++ (b ++ c)) hAabc := by
    have := castIndex_extractAlong_axes_congr idx hAssoc hAll hAabc
      (by rw [hAssoc]) rfl
    exact this
  rw [← castIndex_cancel (by rw [hAssoc]) (by rw [hAssoc]) (extractAlong shape idx (a ++ b ++ c) hAll),
    hCongr, hStep, castIndex_trans]

private theorem fold_castIndex {s1 s2 : Shape} (h : s1 = s2)
    (f : Shape.Index s2 → base.real) :
    Shape.fold Dedekind.add Dedekind.zero (fun idx => f (castIndex h idx)) =
      Shape.fold Dedekind.add Dedekind.zero f := by
  cases h
  rfl

private theorem dotGeneralLeft_indices_eq {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (i : Shape.Index lhsShape) (rFreeIdx : Shape.Index (spec.rhsFreeShape rhsShape)) :
    let g := lhsGradSpec spec lhsShape rhsShape
    let validG := lhsGradSpec_outputShape? spec valid
    let hContractL : g.contractShape outShape = spec.rhsFreeShape rhsShape := by
      have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
      rw [← hOutEq]
      simp only [g, lhsGradSpec, DotGeneralSpec.contractShape, DotGeneralSpec.outputShape,
        DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape, DotGeneralSpec.rhsFreeShape]
      have hL1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
        (shapeAlong_length _ _).symm
      have hL2 : (spec.lhsFreeAxes lhsShape).length =
          (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
        (shapeAlong_length _ _).symm
      have hL3 : (spec.rhsFreeAxes rhsShape).length =
          (DotGeneralSpec.shapeAlong rhsShape (spec.rhsFreeAxes rhsShape)).length :=
        (shapeAlong_length _ _).symm
      rw [hL1, hL2, hL3]
      exact shapeAlong_range_suffix _ _ _
    let gOutIdx := lhsGradOutIdx spec valid i
    let gkIdx := castIndex hContractL.symm rFreeIdx
    let bk := bwdL spec valid i rFreeIdx
    g.lhsIndex validG gOutIdx gkIdx = bk.1 ∧
      g.rhsIndex validG gOutIdx gkIdx = spec.rhsIndex valid bk.1 bk.2 := by
  intro g validG hContractL gOutIdx gkIdx bk
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  have hOutLen : outShape.length =
      spec.lhsBatch.length + ((spec.lhsFreeAxes lhsShape).length + (spec.rhsFreeAxes rhsShape).length) := by
    rw [← hOutEq]
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape, List.length_append, shapeAlong_length]
  have hGOutEq := DotGeneralSpec.outputShape_of_outputShape? validG
  have hGLFreeAxes : g.lhsFreeAxes outShape =
      (List.range (spec.lhsFreeAxes lhsShape).length).map (· + spec.lhsBatch.length) := by
    simp only [g, lhsGradSpec, DotGeneralSpec.lhsFreeAxes, hOutLen]
    exact freeAxes_range_block _ _ _
  have hGBatchShape : g.batchShape outShape = spec.batchShape lhsShape := by
    rw [← hOutEq]
    simp only [g, lhsGradSpec, DotGeneralSpec.batchShape, DotGeneralSpec.outputShape]
    have hL1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    rw [hL1]
    exact shapeAlong_range_prefix _ _
  have hGLFreeShape : g.lhsFreeShape outShape = spec.lhsFreeShape lhsShape := by
    rw [DotGeneralSpec.lhsFreeShape, hGLFreeAxes, ← hOutEq]
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape]
    have hL1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    have hL2 : (spec.lhsFreeAxes lhsShape).length =
        (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
      (shapeAlong_length _ _).symm
    rw [hL1, hL2]
    exact shapeAlong_range_shifted _ _ _
  have hGRFreeShape : g.rhsFreeShape rhsShape =
      DotGeneralSpec.shapeAlong lhsShape
        ((g.rhsFreeAxes rhsShape).map (pairedLhsContractAxis spec.lhsContract spec.rhsContract)) := by
    simp only [DotGeneralSpec.rhsFreeShape, DotGeneralSpec.shapeAlong, List.map_map]
    refine List.map_congr_left fun b hb => ?_
    exact (pairedLhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
      (DotGeneralSpec.matchingContract_of_valid valid) b
      (lhsGrad_rhsFreeAxes_subset spec valid b hb)).2.symm
  have hRFreeMapBounds :
      ∀ a ∈ (g.rhsFreeAxes rhsShape).map (pairedLhsContractAxis spec.lhsContract spec.rhsContract),
        a < lhsShape.length := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact lhsContract_bounds valid _
      (pairedLhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
        (DotGeneralSpec.matchingContract_of_valid valid) b
        (lhsGrad_rhsFreeAxes_subset spec valid b hb)).1
  let batchExt : Shape.Index (spec.batchShape lhsShape) :=
    extractAlong lhsShape i spec.lhsBatch (lhsBatch_bounds valid)
  let lFreeExt : Shape.Index (spec.lhsFreeShape lhsShape) :=
    extractAlong lhsShape i (spec.lhsFreeAxes lhsShape) (freeAxes_bounds lhsShape.length _)
  let rFreeMapExt := extractAlong lhsShape i
    ((g.rhsFreeAxes rhsShape).map (pairedLhsContractAxis spec.lhsContract spec.rhsContract))
    hRFreeMapBounds
  have hSplit1 :
      DotGeneralSpec.indexSplit (castIndex hGOutEq.symm gOutIdx) =
        (castIndex hGBatchShape.symm batchExt,
          indexJoin (castIndex hGLFreeShape.symm lFreeExt) (castIndex hGRFreeShape.symm rFreeMapExt)) := by
    have hRaw : castIndex hGOutEq.symm gOutIdx =
        castIndex (congrBoth List.append hGBatchShape.symm
          (congrBoth List.append hGLFreeShape.symm hGRFreeShape.symm))
          (indexJoin batchExt (indexJoin lFreeExt rFreeMapExt)) := by
      have hExt := extractAlong_append3 lhsShape i spec.lhsBatch (spec.lhsFreeAxes lhsShape)
        ((g.rhsFreeAxes rhsShape).map (pairedLhsContractAxis spec.lhsContract spec.rhsContract))
        (lhsBatch_bounds valid) (freeAxes_bounds lhsShape.length _) hRFreeMapBounds
        (lhsGradAxisOrder_bounds spec valid)
      dsimp only [gOutIdx, lhsGradOutIdx, lhsGradAxisOrder]
      rw [hExt]
      exact castIndex_trans3 _ _ _ _ _
    have hSp := indexSplit_castIndex_append hGBatchShape.symm
      (congrBoth List.append hGLFreeShape.symm hGRFreeShape.symm)
      (indexJoin batchExt (indexJoin lFreeExt rFreeMapExt))
    rw [indexSplit_join (left := spec.batchShape lhsShape)] at hSp
    exact (congrArg DotGeneralSpec.indexSplit hRaw).trans (hSp.trans (Prod.ext rfl (by
      have hCastJoin :
          ∀ {s1 s2 t1 t2 : Shape} (hs : s1 = s2) (ht : t1 = t2)
            (x : Shape.Index s1) (y : Shape.Index t1),
            castIndex (congrBoth List.append hs ht) (indexJoin x y) =
              indexJoin (castIndex hs x) (castIndex ht y) := by
        intro _ _ _ _ hs ht _ _
        cases hs
        cases ht
        rfl
      exact hCastJoin hGLFreeShape.symm hGRFreeShape.symm lFreeExt rFreeMapExt)))
  have hS1 : (DotGeneralSpec.indexSplit (castIndex hGOutEq.symm gOutIdx)).1 =
      castIndex hGBatchShape.symm batchExt := congrArg Prod.fst hSplit1
  have hS2 : DotGeneralSpec.indexSplit (DotGeneralSpec.indexSplit (castIndex hGOutEq.symm gOutIdx)).2 =
      (castIndex hGLFreeShape.symm lFreeExt, castIndex hGRFreeShape.symm rFreeMapExt) := by
    rw [congrArg Prod.snd hSplit1, indexSplit_join]
  constructor
  · apply index_ext_getCoord
    intro axis
    apply Option.some.inj
    have hBkVal : (getCoord outShape bk.1 axis).val =
        (getCoord (spec.batchShape lhsShape ++ (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))
          (indexJoin batchExt (indexJoin lFreeExt rFreeIdx)) ⟨axis.val, hOutEq ▸ axis.isLt⟩).val :=
      getCoord_castIndex_val hOutEq _ axis
    by_cases h1 : axis.val < spec.lhsBatch.length
    · have hMem : axis.val ∈ g.lhsBatch := List.mem_range.mpr h1
      rw [getCoord_lhsIndex_batch g validG gOutIdx gkIdx axis hMem, hS1]
      obtain ⟨c, hc, hval⟩ := findAxisCoord_range_prefix_val outShape spec.lhsBatch.length
        axis.val (castIndex hGBatchShape.symm batchExt) h1
      change DotGeneralSpec.findAxisCoord outShape axis.val (List.range spec.lhsBatch.length)
        (castIndex hGBatchShape.symm batchExt) = _
      rw [hc]
      refine congrArg some (Fin.ext ?_)
      have hLeft : axis.val < (spec.batchShape lhsShape).length := by
        rw [DotGeneralSpec.batchShape, shapeAlong_length]; exact h1
      rw [hBkVal, getCoord_indexJoin_left_val _ _ _ hLeft, hval]
      exact getCoord_castIndex_val (s2 := DotGeneralSpec.shapeAlong outShape (List.range spec.lhsBatch.length))
        hGBatchShape.symm batchExt _
    · by_cases h2 : axis.val < spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length
      · have hMem : axis.val ∈ g.lhsFreeAxes outShape := by
          rw [hGLFreeAxes]
          exact List.mem_map.mpr ⟨axis.val - spec.lhsBatch.length,
            List.mem_range.mpr (by omega), by omega⟩
        rw [getCoord_lhsIndex_free g validG gOutIdx gkIdx axis hMem, congrArg Prod.fst hS2]
        let hShapeShifted :
            spec.lhsFreeShape lhsShape =
              DotGeneralSpec.shapeAlong outShape
                ((List.range (spec.lhsFreeAxes lhsShape).length).map (· + spec.lhsBatch.length)) :=
          hGLFreeShape.symm.trans (congrArg (DotGeneralSpec.shapeAlong outShape) hGLFreeAxes)
        have hShift := findAxisCoord_range_shift_val outShape spec.lhsBatch.length
          (spec.lhsFreeAxes lhsShape).length axis.val
          (castIndex hShapeShifted lFreeExt) (by omega) h2
        obtain ⟨c, hc, hval⟩ := findAxisCoord_axes_val_congr outShape axis.val hGLFreeAxes
          (castIndex hGLFreeShape.symm lFreeExt) (axis.val - spec.lhsBatch.length)
          (by rw [← DotGeneralSpec.lhsFreeShape, hGLFreeShape, DotGeneralSpec.lhsFreeShape,
            shapeAlong_length]; omega)
          (by rw [shapeAlong_length, List.length_map, List.length_range]; omega)
          (by
            obtain ⟨c0, hc0, hv0⟩ := hShift
            have hT : castIndex (congrArg (DotGeneralSpec.shapeAlong outShape) hGLFreeAxes)
                (castIndex hGLFreeShape.symm lFreeExt) =
                castIndex hShapeShifted lFreeExt :=
              castIndex_trans hGLFreeShape.symm
                (congrArg (DotGeneralSpec.shapeAlong outShape) hGLFreeAxes) lFreeExt
            exact ⟨c0, hT.symm ▸ hc0, hT.symm ▸ hv0⟩)
        change DotGeneralSpec.findAxisCoord outShape axis.val (g.lhsFreeAxes outShape)
          (castIndex hGLFreeShape.symm lFreeExt) = _
        rw [hc]
        refine congrArg some (Fin.ext ?_)
        have hBLen : (spec.batchShape lhsShape).length = spec.lhsBatch.length := shapeAlong_length _ _
        have hRight : (spec.batchShape lhsShape).length ≤ axis.val := by omega
        have hLeft2 : axis.val - (spec.batchShape lhsShape).length < (spec.lhsFreeShape lhsShape).length := by
          rw [DotGeneralSpec.lhsFreeShape, shapeAlong_length]; omega
        rw [hBkVal, getCoord_indexJoin_right_val _ _ _ hRight,
          getCoord_indexJoin_left_val _ _ _ hLeft2, hval]
        exact (getCoord_castIndex_val (s2 := DotGeneralSpec.shapeAlong outShape (g.lhsFreeAxes outShape))
          hGLFreeShape.symm lFreeExt _).trans (getCoord_val_congr _ lFreeExt _ _ (by dsimp only; omega))
      · have hMem : axis.val ∈ g.lhsContract := by
          simp only [g, lhsGradSpec]
          exact List.mem_map.mpr ⟨axis.val - (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length),
            List.mem_range.mpr (by omega), by omega⟩
        rw [getCoord_lhsIndex_contract g validG gOutIdx gkIdx axis hMem]
        obtain ⟨c, hc, hval⟩ := findAxisCoord_range_shift_val outShape
          (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length)
          (spec.rhsFreeAxes rhsShape).length axis.val gkIdx (by omega) (by omega)
        change DotGeneralSpec.findAxisCoord outShape axis.val
          ((List.range (spec.rhsFreeAxes rhsShape).length).map
            (· + (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length))) gkIdx = _
        rw [hc]
        refine congrArg some (Fin.ext ?_)
        have hBLen : (spec.batchShape lhsShape).length = spec.lhsBatch.length := shapeAlong_length _ _
        have hLFLen : (spec.lhsFreeShape lhsShape).length = (spec.lhsFreeAxes lhsShape).length :=
          shapeAlong_length _ _
        have hRight1 : (spec.batchShape lhsShape).length ≤ axis.val := by omega
        have hRight2 : (spec.lhsFreeShape lhsShape).length ≤
            axis.val - (spec.batchShape lhsShape).length := by omega
        rw [hBkVal, getCoord_indexJoin_right_val _ _ _ hRight1,
          getCoord_indexJoin_right_val _ _ _ hRight2, hval]
        exact (getCoord_castIndex_val
          (s2 := DotGeneralSpec.shapeAlong outShape
            ((List.range (spec.rhsFreeAxes rhsShape).length).map
              (· + (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length))))
          hContractL.symm rFreeIdx _).trans (getCoord_val_congr _ rFreeIdx _ _ (by dsimp only; omega))
  · apply index_ext_getCoord
    intro axis
    apply Option.some.inj
    have hBkUnwrap :
        castIndex (s2 := spec.batchShape lhsShape ++
            (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)) hOutEq.symm bk.1 =
          indexJoin batchExt (indexJoin lFreeExt rFreeIdx) :=
      castIndex_cancel _ _ _
    have hBkSplit1 : (DotGeneralSpec.indexSplit (castIndex hOutEq.symm bk.1)).1 = batchExt := by
      change (DotGeneralSpec.indexSplit
        (castIndex (s2 := spec.batchShape lhsShape ++
          (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)) hOutEq.symm bk.1)).1 = _
      rw [hBkUnwrap, indexSplit_join]
    have hBkSplit2 : (DotGeneralSpec.indexSplit (DotGeneralSpec.indexSplit (castIndex hOutEq.symm bk.1)).2).2 =
        rFreeIdx := by
      change (DotGeneralSpec.indexSplit (DotGeneralSpec.indexSplit
        (castIndex (s2 := spec.batchShape lhsShape ++
          (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)) hOutEq.symm bk.1)).2).2 = _
      rw [hBkUnwrap, indexSplit_join, indexSplit_join]
    by_cases hb : axis.val ∈ spec.rhsBatch
    · rw [getCoord_rhsIndex_batch g validG gOutIdx gkIdx axis hb,
          getCoord_rhsIndex_batch spec valid bk.1 bk.2 axis hb, hS1, hBkSplit1]
      exact findPairedAxisCoord_ext g.lhsBatch spec.lhsBatch spec.rhsBatch
        (DotGeneralSpec.matchingBatch_of_valid validG)
        (DotGeneralSpec.matchingBatch_of_valid valid)
        axis.val (castIndex hGBatchShape.symm batchExt) batchExt hGBatchShape
        (castIndex_cancel_symm hGBatchShape batchExt)
    · by_cases hf : axis.val ∈ spec.rhsFreeAxes rhsShape
      · rw [getCoord_rhsIndex_contract g validG gOutIdx gkIdx axis hf,
            getCoord_rhsIndex_free spec valid bk.1 bk.2 axis hf, hBkSplit2]
        refine (findPairedAxisCoord_eq_findAxisCoord axis.val g.lhsContract (spec.rhsFreeAxes rhsShape)
          (DotGeneralSpec.matchingContract_of_valid validG) gkIdx).trans ?_
        congr 1
        exact castIndex_cancel hContractL.symm _ rFreeIdx
      · have hc : axis.val ∈ spec.rhsContract := by
          apply Classical.byContradiction
          intro hnc
          exact hf (mem_freeAxes_iff.mpr ⟨axis.isLt, fun h => (List.mem_append.mp h).elim hb hnc⟩)
        have hGFree : axis.val ∈ g.rhsFreeAxes rhsShape :=
          mem_freeAxes_iff.mpr ⟨axis.isLt, fun h => (List.mem_append.mp h).elim hb hf⟩
        rw [getCoord_rhsIndex_free g validG gOutIdx gkIdx axis hGFree,
            getCoord_rhsIndex_contract spec valid bk.1 bk.2 axis hc, congrArg Prod.snd hS2]
        exact findAxisCoord_map_pairedLhs spec.lhsContract spec.rhsContract
          (DotGeneralSpec.matchingContract_of_valid valid) i (lhsContract_bounds valid)
          (g.rhsFreeAxes rhsShape) (lhsGrad_rhsFreeAxes_subset spec valid)
          hRFreeMapBounds axis hGFree

/-- Pointwise agreement between `lhsGradSpec` and the left-operand transpose sum. -/
theorem dotGeneralAt_lhsGradSpec {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (dC : Shape.Index outShape → base.Refined .all)
    (rhs : Shape.Index rhsShape → base.Refined .all)
    (i : Shape.Index lhsShape) :
    (base.dotGeneralAt (lhsGradSpec spec lhsShape rhsShape)
        (lhsGradSpec_outputShape? spec valid) .all rfl dC rhs
        (lhsGradOutIdx spec valid i)).val =
      Shape.fold Dedekind.add Dedekind.zero fun rFreeIdx =>
        let bk := bwdL spec valid i rFreeIdx
        Dedekind.mul (dC bk.1).val (rhs (spec.rhsIndex valid bk.1 bk.2)).val := by
  let g := lhsGradSpec spec lhsShape rhsShape
  let validG := lhsGradSpec_outputShape? spec valid
  have hContractL : g.contractShape outShape = spec.rhsFreeShape rhsShape := by
    have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
    rw [← hOutEq]
    simp only [g, lhsGradSpec, DotGeneralSpec.contractShape, DotGeneralSpec.outputShape,
      DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape, DotGeneralSpec.rhsFreeShape]
    have hL1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    have hL2 : (spec.lhsFreeAxes lhsShape).length =
        (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
      (shapeAlong_length _ _).symm
    have hL3 : (spec.rhsFreeAxes rhsShape).length =
        (DotGeneralSpec.shapeAlong rhsShape (spec.rhsFreeAxes rhsShape)).length :=
      (shapeAlong_length _ _).symm
    rw [hL1, hL2, hL3]
    exact shapeAlong_range_suffix _ _ _
  simp only [Base.dotGeneralAt, reduceAt_all_eq_fold]
  rw [← fold_castIndex hContractL.symm]
  refine fold_congr fun rFreeIdx => ?_
  have ⟨hL, hR⟩ := dotGeneralLeft_indices_eq spec valid i rFreeIdx
  change Dedekind.mul (dC (g.lhsIndex validG (lhsGradOutIdx spec valid i) (castIndex hContractL.symm rFreeIdx))).val
      (rhs (g.rhsIndex validG (lhsGradOutIdx spec valid i) (castIndex hContractL.symm rFreeIdx))).val = _
  rw [hL, hR]

/-- Canonical-axis-order corollary: `lhsGradSpec` outputs the transpose directly at `i`. -/
theorem dotGeneralAt_lhsGradSpec_canonical {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (canon : lhsGradIsCanonical spec lhsShape rhsShape = true)
    (dC : Shape.Index outShape → base.Refined .all)
    (rhs : Shape.Index rhsShape → base.Refined .all)
    (i : Shape.Index lhsShape) :
    (base.dotGeneralAt (lhsGradSpec spec lhsShape rhsShape)
        (lhsGradSpec_outputShape? spec valid) .all rfl dC rhs
        (castIndex (lhsGradSpec_outputShape_canonical spec valid canon).symm i)).val =
      Shape.fold Dedekind.add Dedekind.zero fun rFreeIdx =>
        let bk := bwdL spec valid i rFreeIdx
        Dedekind.mul (dC bk.1).val (rhs (spec.rhsIndex valid bk.1 bk.2)).val := by
  rw [← lhsGradOutIdx_canonical spec valid canon i]
  exact dotGeneralAt_lhsGradSpec spec valid dC rhs i

private theorem dotGeneralRight_indices_eq {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (j : Shape.Index rhsShape) (lFreeIdx : Shape.Index (spec.lhsFreeShape lhsShape)) :
    let g := rhsGradSpec spec lhsShape
    let validG := rhsGradSpec_outputShape? spec valid
    let gOutIdx := rhsGradOutIdx spec valid j
    let bk := bwdR spec valid j lFreeIdx
    g.lhsIndex validG gOutIdx lFreeIdx = spec.lhsIndex valid bk.1 bk.2 ∧
      g.rhsIndex validG gOutIdx lFreeIdx = bk.1 := by
  intro g validG gOutIdx bk
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  have hOutLen : outShape.length =
      spec.lhsBatch.length + ((spec.lhsFreeAxes lhsShape).length + (spec.rhsFreeAxes rhsShape).length) := by
    rw [← hOutEq]
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape, List.length_append, shapeAlong_length]
  have hGOutEq := DotGeneralSpec.outputShape_of_outputShape? validG
  have hBatchEq : spec.batchShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsBatch :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingBatch_of_valid valid)
  have hContractEq : spec.contractShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsContract :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingContract_of_valid valid)
  have hGRFreeAxes : g.rhsFreeAxes outShape =
      (List.range (spec.rhsFreeAxes rhsShape).length).map
        (· + (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length)) := by
    simp only [g, rhsGradSpec, DotGeneralSpec.rhsFreeAxes, hOutLen]
    exact freeAxes_range_tail _ _ _
  have hGLFreeShape : g.lhsFreeShape lhsShape =
      DotGeneralSpec.shapeAlong rhsShape
        ((g.lhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract)) := by
    simp only [DotGeneralSpec.lhsFreeShape, DotGeneralSpec.shapeAlong, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    exact (pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
      (DotGeneralSpec.matchingContract_of_valid valid) a
      (rhsGrad_lhsFreeAxes_subset spec valid a ha)).2.symm
  have hGRFreeShape : g.rhsFreeShape outShape = spec.rhsFreeShape rhsShape := by
    rw [DotGeneralSpec.rhsFreeShape, hGRFreeAxes, ← hOutEq]
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape]
    have hL1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    have hL2 : (spec.lhsFreeAxes lhsShape).length =
        (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
      (shapeAlong_length _ _).symm
    have hL3 : (spec.rhsFreeAxes rhsShape).length =
        (DotGeneralSpec.shapeAlong rhsShape (spec.rhsFreeAxes rhsShape)).length :=
      (shapeAlong_length _ _).symm
    rw [hL1, hL2, hL3]
    exact shapeAlong_range_suffix _ _ _
  have hLFreeMapBounds :
      ∀ b ∈ (g.lhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract),
        b < rhsShape.length := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact rhsContract_bounds valid _
      (pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
        (DotGeneralSpec.matchingContract_of_valid valid) a
        (rhsGrad_lhsFreeAxes_subset spec valid a ha)).1
  let batchExt := extractAlong rhsShape j spec.rhsBatch (rhsBatch_bounds valid)
  let lFreeMapExt := extractAlong rhsShape j
    ((g.lhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract))
    hLFreeMapBounds
  let rFreeExt : Shape.Index (spec.rhsFreeShape rhsShape) :=
    extractAlong rhsShape j (spec.rhsFreeAxes rhsShape) (freeAxes_bounds rhsShape.length _)
  have hSplit1 :
      DotGeneralSpec.indexSplit (castIndex hGOutEq.symm gOutIdx) =
        (castIndex hBatchEq.symm batchExt,
          indexJoin (castIndex hGLFreeShape.symm lFreeMapExt) (castIndex hGRFreeShape.symm rFreeExt)) := by
    have hRaw : castIndex hGOutEq.symm gOutIdx =
        castIndex (congrBoth List.append hBatchEq.symm
          (congrBoth List.append hGLFreeShape.symm hGRFreeShape.symm))
          (indexJoin batchExt (indexJoin lFreeMapExt rFreeExt)) := by
      have hExt := extractAlong_append3 rhsShape j spec.rhsBatch
        ((g.lhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract))
        (spec.rhsFreeAxes rhsShape) (rhsBatch_bounds valid) hLFreeMapBounds
        (freeAxes_bounds rhsShape.length _) (rhsGradAxisOrder_bounds spec valid)
      dsimp only [gOutIdx, rhsGradOutIdx, rhsGradAxisOrder]
      rw [hExt]
      exact castIndex_trans3 _ _ _ _ _
    have hSp := indexSplit_castIndex_append hBatchEq.symm
      (congrBoth List.append hGLFreeShape.symm hGRFreeShape.symm)
      (indexJoin batchExt (indexJoin lFreeMapExt rFreeExt))
    rw [indexSplit_join] at hSp
    exact (congrArg DotGeneralSpec.indexSplit hRaw).trans (hSp.trans (Prod.ext rfl (by
      have hCastJoin :
          ∀ {s1 s2 t1 t2 : Shape} (hs : s1 = s2) (ht : t1 = t2)
            (x : Shape.Index s1) (y : Shape.Index t1),
            castIndex (congrBoth List.append hs ht) (indexJoin x y) =
              indexJoin (castIndex hs x) (castIndex ht y) := by
        intro _ _ _ _ hs ht _ _
        cases hs
        cases ht
        rfl
      exact hCastJoin hGLFreeShape.symm hGRFreeShape.symm lFreeMapExt rFreeExt)))
  have hS1 : (DotGeneralSpec.indexSplit (castIndex hGOutEq.symm gOutIdx)).1 =
      castIndex hBatchEq.symm batchExt := congrArg Prod.fst hSplit1
  have hS2 : DotGeneralSpec.indexSplit (DotGeneralSpec.indexSplit (castIndex hGOutEq.symm gOutIdx)).2 =
      (castIndex hGLFreeShape.symm lFreeMapExt, castIndex hGRFreeShape.symm rFreeExt) := by
    rw [congrArg Prod.snd hSplit1, indexSplit_join]
  have hBkUnwrap :
      castIndex (s2 := spec.batchShape lhsShape ++
          (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)) hOutEq.symm bk.1 =
        indexJoin (castIndex hBatchEq.symm batchExt) (indexJoin lFreeIdx rFreeExt) :=
    castIndex_cancel _ _ _
  have hBkSplit1 : (DotGeneralSpec.indexSplit (castIndex hOutEq.symm bk.1)).1 =
      castIndex hBatchEq.symm batchExt := by
    change (DotGeneralSpec.indexSplit
      (castIndex (s2 := spec.batchShape lhsShape ++
        (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)) hOutEq.symm bk.1)).1 = _
    rw [hBkUnwrap, indexSplit_join]
  have hBkSplit2 : (DotGeneralSpec.indexSplit (DotGeneralSpec.indexSplit (castIndex hOutEq.symm bk.1)).2).1 =
      lFreeIdx := by
    change (DotGeneralSpec.indexSplit (DotGeneralSpec.indexSplit
      (castIndex (s2 := spec.batchShape lhsShape ++
        (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)) hOutEq.symm bk.1)).2).1 = _
    rw [hBkUnwrap, indexSplit_join, indexSplit_join]
  constructor
  · apply index_ext_getCoord
    intro axis
    apply Option.some.inj
    by_cases hb : axis.val ∈ spec.lhsBatch
    · rw [getCoord_lhsIndex_batch g validG gOutIdx lFreeIdx axis hb,
          getCoord_lhsIndex_batch spec valid bk.1 bk.2 axis hb, hS1, hBkSplit1]
      rfl
    · by_cases hf : axis.val ∈ spec.lhsFreeAxes lhsShape
      · rw [getCoord_lhsIndex_contract g validG gOutIdx lFreeIdx axis hf,
            getCoord_lhsIndex_free spec valid bk.1 bk.2 axis hf, hBkSplit2]
        rfl
      · have hc : axis.val ∈ spec.lhsContract := by
          apply Classical.byContradiction
          intro hnc
          exact hf (mem_freeAxes_iff.mpr ⟨axis.isLt, fun h => (List.mem_append.mp h).elim hb hnc⟩)
        have hGFree : axis.val ∈ g.lhsFreeAxes lhsShape :=
          mem_freeAxes_iff.mpr ⟨axis.isLt, fun h => (List.mem_append.mp h).elim hb hf⟩
        rw [getCoord_lhsIndex_free g validG gOutIdx lFreeIdx axis hGFree,
            getCoord_lhsIndex_contract spec valid bk.1 bk.2 axis hc, congrArg Prod.fst hS2]
        have hSym := matchingExtents_symm spec.lhsContract spec.rhsContract
          (DotGeneralSpec.matchingContract_of_valid valid)
        have hEqPaired : DotGeneralSpec.findAxisCoord lhsShape axis.val spec.lhsContract bk.2 =
            DotGeneralSpec.findPairedAxisCoord rhsShape lhsShape axis.val spec.rhsContract
              spec.lhsContract hSym (extractAlong rhsShape j spec.rhsContract (rhsContract_bounds valid)) :=
          (findPairedAxisCoord_eq_findAxisCoord axis.val spec.rhsContract spec.lhsContract hSym
            (extractAlong rhsShape j spec.rhsContract (rhsContract_bounds valid))).symm
        rw [hEqPaired]
        have hMapEq : (g.lhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract) =
            (g.lhsFreeAxes lhsShape).map (pairedLhsContractAxis spec.rhsContract spec.lhsContract) :=
          List.map_congr_left fun a _ => pairedRhsContractAxis_eq_pairedLhs spec.lhsContract spec.rhsContract a
        have hGoal := findAxisCoord_map_pairedLhs spec.rhsContract spec.lhsContract hSym j
          (rhsContract_bounds valid) (g.lhsFreeAxes lhsShape)
          (rhsGrad_lhsFreeAxes_subset spec valid)
          (fun b hb' => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb'
            rw [← pairedRhsContractAxis_eq_pairedLhs]
            exact rhsContract_bounds valid _
              (pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
                (DotGeneralSpec.matchingContract_of_valid valid) a
                (rhsGrad_lhsFreeAxes_subset spec valid a ha)).1)
          axis hGFree
        rw [← hGoal]
        congr 1
        exact castIndex_extractAlong_axes_congr j hMapEq hLFreeMapBounds _ hGLFreeShape.symm _
  · apply index_ext_getCoord
    intro axis
    apply Option.some.inj
    have hBkVal : (getCoord outShape bk.1 axis).val =
        (getCoord (spec.batchShape lhsShape ++ (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))
          (indexJoin (castIndex hBatchEq.symm batchExt) (indexJoin lFreeIdx rFreeExt))
          ⟨axis.val, hOutEq ▸ axis.isLt⟩).val :=
      getCoord_castIndex_val hOutEq _ axis
    by_cases h1 : axis.val < spec.lhsBatch.length
    · have hMem : axis.val ∈ g.rhsBatch := List.mem_range.mpr h1
      rw [getCoord_rhsIndex_batch g validG gOutIdx lFreeIdx axis hMem, hS1]
      refine (findPairedAxisCoord_eq_findAxisCoord axis.val g.lhsBatch g.rhsBatch
        (DotGeneralSpec.matchingBatch_of_valid validG) (castIndex hBatchEq.symm batchExt)).trans ?_
      let bCast := castIndex (shapeAlong_eq_of_matchingExtents
        (DotGeneralSpec.matchingBatch_of_valid validG)) (castIndex hBatchEq.symm batchExt)
      obtain ⟨c, hc, hval⟩ := findAxisCoord_range_prefix_val outShape spec.lhsBatch.length
        axis.val bCast h1
      change DotGeneralSpec.findAxisCoord outShape axis.val (List.range spec.lhsBatch.length) bCast = _
      rw [hc]
      refine congrArg some (Fin.ext ?_)
      have hLeft : axis.val < (spec.batchShape lhsShape).length := by
        rw [DotGeneralSpec.batchShape, shapeAlong_length]; exact h1
      rw [hBkVal, getCoord_indexJoin_left_val _ _ _ hLeft, hval]
      dsimp only [bCast]
      exact (getCoord_castIndex_val (s2 := DotGeneralSpec.shapeAlong outShape (List.range spec.lhsBatch.length))
        _ (castIndex hBatchEq.symm batchExt) _).trans rfl
    · by_cases h2 : axis.val < spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length
      · have hMem : axis.val ∈ g.rhsContract := by
          simp only [g, rhsGradSpec]
          exact List.mem_map.mpr ⟨axis.val - spec.lhsBatch.length,
            List.mem_range.mpr (by omega), by omega⟩
        rw [getCoord_rhsIndex_contract g validG gOutIdx lFreeIdx axis hMem]
        refine (findPairedAxisCoord_eq_findAxisCoord axis.val g.lhsContract g.rhsContract
          (DotGeneralSpec.matchingContract_of_valid validG) lFreeIdx).trans ?_
        let kCast := castIndex (shapeAlong_eq_of_matchingExtents
          (DotGeneralSpec.matchingContract_of_valid validG)) lFreeIdx
        obtain ⟨c, hc, hval⟩ := findAxisCoord_range_shift_val outShape spec.lhsBatch.length
          (spec.lhsFreeAxes lhsShape).length axis.val kCast (by omega) h2
        change DotGeneralSpec.findAxisCoord outShape axis.val
          ((List.range (spec.lhsFreeAxes lhsShape).length).map (· + spec.lhsBatch.length)) kCast = _
        rw [hc]
        refine congrArg some (Fin.ext ?_)
        have hBLen : (spec.batchShape lhsShape).length = spec.lhsBatch.length := shapeAlong_length _ _
        have hRight : (spec.batchShape lhsShape).length ≤ axis.val := by omega
        have hLeft2 : axis.val - (spec.batchShape lhsShape).length < (spec.lhsFreeShape lhsShape).length := by
          rw [DotGeneralSpec.lhsFreeShape, shapeAlong_length]; omega
        rw [hBkVal, getCoord_indexJoin_right_val _ _ _ hRight,
          getCoord_indexJoin_left_val _ _ _ hLeft2, hval]
        dsimp only [kCast]
        exact (getCoord_castIndex_val
          (s2 := DotGeneralSpec.shapeAlong outShape
            ((List.range (spec.lhsFreeAxes lhsShape).length).map (· + spec.lhsBatch.length)))
          _ lFreeIdx _).trans (getCoord_val_congr _ lFreeIdx _ _ (by dsimp only; omega))
      · have hMem : axis.val ∈ g.rhsFreeAxes outShape := by
          rw [hGRFreeAxes]
          exact List.mem_map.mpr
            ⟨axis.val - (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length),
              List.mem_range.mpr (by omega), by omega⟩
        rw [getCoord_rhsIndex_free g validG gOutIdx lFreeIdx axis hMem, congrArg Prod.snd hS2]
        let hShapeShifted :
            spec.rhsFreeShape rhsShape =
              DotGeneralSpec.shapeAlong outShape
                ((List.range (spec.rhsFreeAxes rhsShape).length).map
                  (· + (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length))) :=
          hGRFreeShape.symm.trans (congrArg (DotGeneralSpec.shapeAlong outShape) hGRFreeAxes)
        have hShift := findAxisCoord_range_shift_val outShape
          (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length)
          (spec.rhsFreeAxes rhsShape).length axis.val
          (castIndex hShapeShifted rFreeExt) (by omega) (by omega)
        obtain ⟨c, hc, hval⟩ := findAxisCoord_axes_val_congr outShape axis.val hGRFreeAxes
          (castIndex hGRFreeShape.symm rFreeExt)
          (axis.val - (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length))
          (by rw [← DotGeneralSpec.rhsFreeShape, hGRFreeShape, DotGeneralSpec.rhsFreeShape,
            shapeAlong_length]; omega)
          (by rw [shapeAlong_length, List.length_map, List.length_range]; omega)
          (by
            obtain ⟨c0, hc0, hv0⟩ := hShift
            have hT : castIndex (congrArg (DotGeneralSpec.shapeAlong outShape) hGRFreeAxes)
                (castIndex hGRFreeShape.symm rFreeExt) =
                castIndex hShapeShifted rFreeExt :=
              castIndex_trans hGRFreeShape.symm
                (congrArg (DotGeneralSpec.shapeAlong outShape) hGRFreeAxes) rFreeExt
            exact ⟨c0, hT.symm ▸ hc0, hT.symm ▸ hv0⟩)
        change DotGeneralSpec.findAxisCoord outShape axis.val (g.rhsFreeAxes outShape)
          (castIndex hGRFreeShape.symm rFreeExt) = _
        rw [hc]
        refine congrArg some (Fin.ext ?_)
        have hBLen : (spec.batchShape lhsShape).length = spec.lhsBatch.length := shapeAlong_length _ _
        have hLFLen : (spec.lhsFreeShape lhsShape).length = (spec.lhsFreeAxes lhsShape).length :=
          shapeAlong_length _ _
        have hRight1 : (spec.batchShape lhsShape).length ≤ axis.val := by omega
        have hRight2 : (spec.lhsFreeShape lhsShape).length ≤
            axis.val - (spec.batchShape lhsShape).length := by omega
        rw [hBkVal, getCoord_indexJoin_right_val _ _ _ hRight1,
          getCoord_indexJoin_right_val _ _ _ hRight2, hval]
        exact (getCoord_castIndex_val (s2 := DotGeneralSpec.shapeAlong outShape (g.rhsFreeAxes outShape))
          hGRFreeShape.symm rFreeExt _).trans (getCoord_val_congr _ rFreeExt _ _ (by dsimp only; omega))

/-- Pointwise agreement between `rhsGradSpec` and the right-operand transpose sum. -/
theorem dotGeneralAt_rhsGradSpec {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (lhs : Shape.Index lhsShape → base.Refined .all)
    (dC : Shape.Index outShape → base.Refined .all)
    (j : Shape.Index rhsShape) :
    (base.dotGeneralAt (rhsGradSpec spec lhsShape)
        (rhsGradSpec_outputShape? spec valid) .all rfl lhs dC
        (rhsGradOutIdx spec valid j)).val =
      Shape.fold Dedekind.add Dedekind.zero fun lFreeIdx =>
        let bk := bwdR spec valid j lFreeIdx
        Dedekind.mul (lhs (spec.lhsIndex valid bk.1 bk.2)).val (dC bk.1).val := by
  simp only [Base.dotGeneralAt, reduceAt_all_eq_fold]
  refine fold_congr fun lFreeIdx => ?_
  have ⟨hL, hR⟩ := dotGeneralRight_indices_eq spec valid j lFreeIdx
  change Dedekind.mul
      (lhs ((rhsGradSpec spec lhsShape).lhsIndex (rhsGradSpec_outputShape? spec valid)
        (rhsGradOutIdx spec valid j) lFreeIdx)).val
      (dC ((rhsGradSpec spec lhsShape).rhsIndex (rhsGradSpec_outputShape? spec valid)
        (rhsGradOutIdx spec valid j) lFreeIdx)).val = _
  rw [hL, hR]

/-- Canonical-axis-order corollary: `rhsGradSpec` outputs the transpose directly at `j`. -/
theorem dotGeneralAt_rhsGradSpec_canonical {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (canon : rhsGradIsCanonical spec lhsShape rhsShape = true)
    (lhs : Shape.Index lhsShape → base.Refined .all)
    (dC : Shape.Index outShape → base.Refined .all)
    (j : Shape.Index rhsShape) :
    (base.dotGeneralAt (rhsGradSpec spec lhsShape)
        (rhsGradSpec_outputShape? spec valid) .all rfl lhs dC
        (castIndex (rhsGradSpec_outputShape_canonical spec valid canon).symm j)).val =
      Shape.fold Dedekind.add Dedekind.zero fun lFreeIdx =>
        let bk := bwdR spec valid j lFreeIdx
        Dedekind.mul (lhs (spec.lhsIndex valid bk.1 bk.2)).val (dC bk.1).val := by
  rw [← rhsGradOutIdx_canonical spec valid canon j]
  exact dotGeneralAt_rhsGradSpec spec valid lhs dC j

private theorem dotGeneralRightSwap_indices_eq {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (j : Shape.Index rhsShape) (lFreeIdx : Shape.Index (spec.lhsFreeShape lhsShape)) :
    let g := rhsGradSwapSpec spec lhsShape
    let validG := rhsGradSwapSpec_outputShape? spec valid
    let hContractRS : g.contractShape outShape = spec.lhsFreeShape lhsShape := by
      have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
      rw [← hOutEq]
      simp only [g, rhsGradSwapSpec, DotGeneralSpec.contractShape, DotGeneralSpec.outputShape,
        DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape, DotGeneralSpec.rhsFreeShape]
      have hL1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
        (shapeAlong_length _ _).symm
      have hL2 : (spec.lhsFreeAxes lhsShape).length =
          (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
        (shapeAlong_length _ _).symm
      rw [hL1, hL2]
      exact shapeAlong_range_shifted _ _ _
    let gOutIdx := rhsGradSwapOutIdx spec valid j
    let gkIdx := castIndex hContractRS.symm lFreeIdx
    let bk := bwdR spec valid j lFreeIdx
    g.lhsIndex validG gOutIdx gkIdx = bk.1 ∧
      g.rhsIndex validG gOutIdx gkIdx = spec.lhsIndex valid bk.1 bk.2 := by
  intro g validG hContractRS gOutIdx gkIdx bk
  have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
  have hOutLen : outShape.length =
      spec.lhsBatch.length + ((spec.lhsFreeAxes lhsShape).length + (spec.rhsFreeAxes rhsShape).length) := by
    rw [← hOutEq]
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape, List.length_append, shapeAlong_length]
  have hGOutEq := DotGeneralSpec.outputShape_of_outputShape? validG
  have hBatchEq : spec.batchShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsBatch :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingBatch_of_valid valid)
  have hContractEq : spec.contractShape lhsShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsContract :=
    shapeAlong_eq_of_matchingExtents (DotGeneralSpec.matchingContract_of_valid valid)
  have hGBatchShape : g.batchShape outShape = DotGeneralSpec.shapeAlong rhsShape spec.rhsBatch := by
    have h1 : g.batchShape outShape = spec.batchShape lhsShape := by
      rw [← hOutEq]
      simp only [g, rhsGradSwapSpec, DotGeneralSpec.batchShape, DotGeneralSpec.outputShape]
      have hL1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
        (shapeAlong_length _ _).symm
      rw [hL1]
      exact shapeAlong_range_prefix _ _
    exact h1.trans hBatchEq
  have hGLFreeAxes : g.lhsFreeAxes outShape =
      (List.range (spec.rhsFreeAxes rhsShape).length).map
        (· + (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length)) := by
    simp only [g, rhsGradSwapSpec, DotGeneralSpec.lhsFreeAxes, hOutLen]
    exact freeAxes_range_tail _ _ _
  have hGLFreeShape : g.lhsFreeShape outShape = spec.rhsFreeShape rhsShape := by
    rw [DotGeneralSpec.lhsFreeShape, hGLFreeAxes, ← hOutEq]
    simp only [DotGeneralSpec.outputShape, DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape,
      DotGeneralSpec.rhsFreeShape]
    have hL1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    have hL2 : (spec.lhsFreeAxes lhsShape).length =
        (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
      (shapeAlong_length _ _).symm
    have hL3 : (spec.rhsFreeAxes rhsShape).length =
        (DotGeneralSpec.shapeAlong rhsShape (spec.rhsFreeAxes rhsShape)).length :=
      (shapeAlong_length _ _).symm
    rw [hL1, hL2, hL3]
    exact shapeAlong_range_suffix _ _ _
  have hGRFreeShape : g.rhsFreeShape lhsShape =
      DotGeneralSpec.shapeAlong rhsShape
        ((g.rhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract)) := by
    simp only [DotGeneralSpec.rhsFreeShape, DotGeneralSpec.shapeAlong, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    exact (pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
      (DotGeneralSpec.matchingContract_of_valid valid) a
      (rhsGrad_lhsFreeAxes_subset spec valid a ha)).2.symm
  have hRFreeMapBounds :
      ∀ b ∈ (g.rhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract),
        b < rhsShape.length := fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact rhsContract_bounds valid _
      (pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
        (DotGeneralSpec.matchingContract_of_valid valid) a
        (rhsGrad_lhsFreeAxes_subset spec valid a ha)).1
  let batchExt := extractAlong rhsShape j spec.rhsBatch (rhsBatch_bounds valid)
  let rFreeExt : Shape.Index (spec.rhsFreeShape rhsShape) :=
    extractAlong rhsShape j (spec.rhsFreeAxes rhsShape) (freeAxes_bounds rhsShape.length _)
  let rFreeMapExt := extractAlong rhsShape j
    ((g.rhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract))
    hRFreeMapBounds
  have hSplit1 :
      DotGeneralSpec.indexSplit (castIndex hGOutEq.symm gOutIdx) =
        (castIndex hGBatchShape.symm batchExt,
          indexJoin (castIndex hGLFreeShape.symm rFreeExt) (castIndex hGRFreeShape.symm rFreeMapExt)) := by
    have hRaw : castIndex hGOutEq.symm gOutIdx =
        castIndex (congrBoth List.append hGBatchShape.symm
          (congrBoth List.append hGLFreeShape.symm hGRFreeShape.symm))
          (indexJoin batchExt (indexJoin rFreeExt rFreeMapExt)) := by
      have hExt := extractAlong_append3 rhsShape j spec.rhsBatch (spec.rhsFreeAxes rhsShape)
        ((g.rhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract))
        (rhsBatch_bounds valid) (freeAxes_bounds rhsShape.length _) hRFreeMapBounds
        (rhsGradSwapAxisOrder_bounds spec valid)
      dsimp only [gOutIdx, rhsGradSwapOutIdx, rhsGradSwapAxisOrder]
      rw [hExt]
      exact castIndex_trans3 _ _ _ _ _
    have hSp := indexSplit_castIndex_append hGBatchShape.symm
      (congrBoth List.append hGLFreeShape.symm hGRFreeShape.symm)
      (indexJoin batchExt (indexJoin rFreeExt rFreeMapExt))
    rw [indexSplit_join] at hSp
    exact (congrArg DotGeneralSpec.indexSplit hRaw).trans (hSp.trans (Prod.ext rfl (by
      have hCastJoin :
          ∀ {s1 s2 t1 t2 : Shape} (hs : s1 = s2) (ht : t1 = t2)
            (x : Shape.Index s1) (y : Shape.Index t1),
            castIndex (congrBoth List.append hs ht) (indexJoin x y) =
              indexJoin (castIndex hs x) (castIndex ht y) := by
        intro _ _ _ _ hs ht _ _
        cases hs
        cases ht
        rfl
      exact hCastJoin hGLFreeShape.symm hGRFreeShape.symm rFreeExt rFreeMapExt)))
  have hS1 : (DotGeneralSpec.indexSplit (castIndex hGOutEq.symm gOutIdx)).1 =
      castIndex hGBatchShape.symm batchExt := congrArg Prod.fst hSplit1
  have hS2 : DotGeneralSpec.indexSplit (DotGeneralSpec.indexSplit (castIndex hGOutEq.symm gOutIdx)).2 =
      (castIndex hGLFreeShape.symm rFreeExt, castIndex hGRFreeShape.symm rFreeMapExt) := by
    rw [congrArg Prod.snd hSplit1, indexSplit_join]
  have hBkUnwrap :
      castIndex (s2 := spec.batchShape lhsShape ++
          (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)) hOutEq.symm bk.1 =
        indexJoin (castIndex hBatchEq.symm batchExt) (indexJoin lFreeIdx rFreeExt) :=
    castIndex_cancel _ _ _
  have hBkSplit1 : (DotGeneralSpec.indexSplit (castIndex hOutEq.symm bk.1)).1 =
      castIndex hBatchEq.symm batchExt := by
    change (DotGeneralSpec.indexSplit
      (castIndex (s2 := spec.batchShape lhsShape ++
        (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)) hOutEq.symm bk.1)).1 = _
    rw [hBkUnwrap, indexSplit_join]
  have hBkSplit2 : (DotGeneralSpec.indexSplit (DotGeneralSpec.indexSplit (castIndex hOutEq.symm bk.1)).2).1 =
      lFreeIdx := by
    change (DotGeneralSpec.indexSplit (DotGeneralSpec.indexSplit
      (castIndex (s2 := spec.batchShape lhsShape ++
        (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape)) hOutEq.symm bk.1)).2).1 = _
    rw [hBkUnwrap, indexSplit_join, indexSplit_join]
  constructor
  · apply index_ext_getCoord
    intro axis
    apply Option.some.inj
    have hBkVal : (getCoord outShape bk.1 axis).val =
        (getCoord (spec.batchShape lhsShape ++ (spec.lhsFreeShape lhsShape ++ spec.rhsFreeShape rhsShape))
          (indexJoin (castIndex hBatchEq.symm batchExt) (indexJoin lFreeIdx rFreeExt))
          ⟨axis.val, hOutEq ▸ axis.isLt⟩).val :=
      getCoord_castIndex_val hOutEq _ axis
    by_cases h1 : axis.val < spec.lhsBatch.length
    · have hMem : axis.val ∈ g.lhsBatch := List.mem_range.mpr h1
      rw [getCoord_lhsIndex_batch g validG gOutIdx gkIdx axis hMem, hS1]
      obtain ⟨c, hc, hval⟩ := findAxisCoord_range_prefix_val outShape spec.lhsBatch.length
        axis.val (castIndex hGBatchShape.symm batchExt) h1
      change DotGeneralSpec.findAxisCoord outShape axis.val (List.range spec.lhsBatch.length)
        (castIndex hGBatchShape.symm batchExt) = _
      rw [hc]
      refine congrArg some (Fin.ext ?_)
      have hLeft : axis.val < (spec.batchShape lhsShape).length := by
        rw [DotGeneralSpec.batchShape, shapeAlong_length]; exact h1
      rw [hBkVal, getCoord_indexJoin_left_val _ _ _ hLeft, getCoord_castIndex_val hBatchEq.symm, hval]
      exact getCoord_castIndex_val (s2 := DotGeneralSpec.shapeAlong outShape (List.range spec.lhsBatch.length))
        hGBatchShape.symm batchExt _
    · by_cases h2 : axis.val < spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length
      · have hMem : axis.val ∈ g.lhsContract := by
          simp only [g, rhsGradSwapSpec]
          exact List.mem_map.mpr ⟨axis.val - spec.lhsBatch.length,
            List.mem_range.mpr (by omega), by omega⟩
        rw [getCoord_lhsIndex_contract g validG gOutIdx gkIdx axis hMem]
        obtain ⟨c, hc, hval⟩ := findAxisCoord_range_shift_val outShape spec.lhsBatch.length
          (spec.lhsFreeAxes lhsShape).length axis.val gkIdx (by omega) h2
        change DotGeneralSpec.findAxisCoord outShape axis.val
          ((List.range (spec.lhsFreeAxes lhsShape).length).map (· + spec.lhsBatch.length)) gkIdx = _
        rw [hc]
        refine congrArg some (Fin.ext ?_)
        have hBLen : (spec.batchShape lhsShape).length = spec.lhsBatch.length := shapeAlong_length _ _
        have hRight : (spec.batchShape lhsShape).length ≤ axis.val := by omega
        have hLeft2 : axis.val - (spec.batchShape lhsShape).length < (spec.lhsFreeShape lhsShape).length := by
          rw [DotGeneralSpec.lhsFreeShape, shapeAlong_length]; omega
        rw [hBkVal, getCoord_indexJoin_right_val _ _ _ hRight,
          getCoord_indexJoin_left_val _ _ _ hLeft2, hval]
        exact (getCoord_castIndex_val
          (s2 := DotGeneralSpec.shapeAlong outShape
            ((List.range (spec.lhsFreeAxes lhsShape).length).map (· + spec.lhsBatch.length)))
          hContractRS.symm lFreeIdx _).trans (getCoord_val_congr _ lFreeIdx _ _ (by dsimp only; omega))
      · have hMem : axis.val ∈ g.lhsFreeAxes outShape := by
          rw [hGLFreeAxes]
          exact List.mem_map.mpr
            ⟨axis.val - (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length),
              List.mem_range.mpr (by omega), by omega⟩
        rw [getCoord_lhsIndex_free g validG gOutIdx gkIdx axis hMem, congrArg Prod.fst hS2]
        let hShapeShifted :
            spec.rhsFreeShape rhsShape =
              DotGeneralSpec.shapeAlong outShape
                ((List.range (spec.rhsFreeAxes rhsShape).length).map
                  (· + (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length))) :=
          hGLFreeShape.symm.trans (congrArg (DotGeneralSpec.shapeAlong outShape) hGLFreeAxes)
        have hShift := findAxisCoord_range_shift_val outShape
          (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length)
          (spec.rhsFreeAxes rhsShape).length axis.val
          (castIndex hShapeShifted rFreeExt) (by omega) (by omega)
        obtain ⟨c, hc, hval⟩ := findAxisCoord_axes_val_congr outShape axis.val hGLFreeAxes
          (castIndex hGLFreeShape.symm rFreeExt)
          (axis.val - (spec.lhsBatch.length + (spec.lhsFreeAxes lhsShape).length))
          (by rw [← DotGeneralSpec.lhsFreeShape, hGLFreeShape, DotGeneralSpec.rhsFreeShape,
            shapeAlong_length]; omega)
          (by rw [shapeAlong_length, List.length_map, List.length_range]; omega)
          (by
            obtain ⟨c0, hc0, hv0⟩ := hShift
            have hT : castIndex (congrArg (DotGeneralSpec.shapeAlong outShape) hGLFreeAxes)
                (castIndex hGLFreeShape.symm rFreeExt) =
                castIndex hShapeShifted rFreeExt :=
              castIndex_trans hGLFreeShape.symm
                (congrArg (DotGeneralSpec.shapeAlong outShape) hGLFreeAxes) rFreeExt
            exact ⟨c0, hT.symm ▸ hc0, hT.symm ▸ hv0⟩)
        change DotGeneralSpec.findAxisCoord outShape axis.val (g.lhsFreeAxes outShape)
          (castIndex hGLFreeShape.symm rFreeExt) = _
        rw [hc]
        refine congrArg some (Fin.ext ?_)
        have hBLen : (spec.batchShape lhsShape).length = spec.lhsBatch.length := shapeAlong_length _ _
        have hLFLen : (spec.lhsFreeShape lhsShape).length = (spec.lhsFreeAxes lhsShape).length :=
          shapeAlong_length _ _
        have hRight1 : (spec.batchShape lhsShape).length ≤ axis.val := by omega
        have hRight2 : (spec.lhsFreeShape lhsShape).length ≤
            axis.val - (spec.batchShape lhsShape).length := by omega
        rw [hBkVal, getCoord_indexJoin_right_val _ _ _ hRight1,
          getCoord_indexJoin_right_val _ _ _ hRight2, hval]
        exact (getCoord_castIndex_val (s2 := DotGeneralSpec.shapeAlong outShape (g.lhsFreeAxes outShape))
          hGLFreeShape.symm rFreeExt _).trans (getCoord_val_congr _ rFreeExt _ _ (by dsimp only; omega))
  · apply index_ext_getCoord
    intro axis
    apply Option.some.inj
    by_cases hb : axis.val ∈ spec.lhsBatch
    · rw [getCoord_rhsIndex_batch g validG gOutIdx gkIdx axis hb,
          getCoord_lhsIndex_batch spec valid bk.1 bk.2 axis hb, hS1, hBkSplit1]
      refine (findPairedAxisCoord_eq_findAxisCoord axis.val g.lhsBatch spec.lhsBatch
        (DotGeneralSpec.matchingBatch_of_valid validG) (castIndex hGBatchShape.symm batchExt)).trans ?_
      congr 1
      exact castIndex_trans _ _ batchExt
    · by_cases hf : axis.val ∈ spec.lhsFreeAxes lhsShape
      · rw [getCoord_rhsIndex_contract g validG gOutIdx gkIdx axis hf,
            getCoord_lhsIndex_free spec valid bk.1 bk.2 axis hf, hBkSplit2]
        refine (findPairedAxisCoord_eq_findAxisCoord axis.val g.lhsContract (spec.lhsFreeAxes lhsShape)
          (DotGeneralSpec.matchingContract_of_valid validG) gkIdx).trans ?_
        congr 1
        exact castIndex_cancel hContractRS.symm _ lFreeIdx
      · have hc : axis.val ∈ spec.lhsContract := by
          apply Classical.byContradiction
          intro hnc
          exact hf (mem_freeAxes_iff.mpr ⟨axis.isLt, fun h => (List.mem_append.mp h).elim hb hnc⟩)
        have hGFree : axis.val ∈ g.rhsFreeAxes lhsShape :=
          mem_freeAxes_iff.mpr ⟨axis.isLt, fun h => (List.mem_append.mp h).elim hb hf⟩
        rw [getCoord_rhsIndex_free g validG gOutIdx gkIdx axis hGFree,
            getCoord_lhsIndex_contract spec valid bk.1 bk.2 axis hc, congrArg Prod.snd hS2]
        have hSym := matchingExtents_symm spec.lhsContract spec.rhsContract
          (DotGeneralSpec.matchingContract_of_valid valid)
        have hEqPaired : DotGeneralSpec.findAxisCoord lhsShape axis.val spec.lhsContract bk.2 =
            DotGeneralSpec.findPairedAxisCoord rhsShape lhsShape axis.val spec.rhsContract
              spec.lhsContract hSym (extractAlong rhsShape j spec.rhsContract (rhsContract_bounds valid)) :=
          (findPairedAxisCoord_eq_findAxisCoord axis.val spec.rhsContract spec.lhsContract hSym
            (extractAlong rhsShape j spec.rhsContract (rhsContract_bounds valid))).symm
        rw [hEqPaired]
        have hMapEq : (g.rhsFreeAxes lhsShape).map (pairedRhsContractAxis spec.lhsContract spec.rhsContract) =
            (g.rhsFreeAxes lhsShape).map (pairedLhsContractAxis spec.rhsContract spec.lhsContract) :=
          List.map_congr_left fun a _ => pairedRhsContractAxis_eq_pairedLhs spec.lhsContract spec.rhsContract a
        have hGoal := findAxisCoord_map_pairedLhs spec.rhsContract spec.lhsContract hSym j
          (rhsContract_bounds valid) (g.rhsFreeAxes lhsShape)
          (rhsGrad_lhsFreeAxes_subset spec valid)
          (fun b hb' => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb'
            rw [← pairedRhsContractAxis_eq_pairedLhs]
            exact rhsContract_bounds valid _
              (pairedRhsContractAxis_mem_and_extent spec.lhsContract spec.rhsContract
                (DotGeneralSpec.matchingContract_of_valid valid) a
                (rhsGrad_lhsFreeAxes_subset spec valid a ha)).1)
          axis hGFree
        rw [← hGoal]
        congr 1
        exact castIndex_extractAlong_axes_congr j hMapEq hRFreeMapBounds _ hGRFreeShape.symm _

/-- Pointwise agreement between `rhsGradSwapSpec` and the right-operand transpose sum. -/
theorem dotGeneralAt_rhsGradSwapSpec {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (lhs : Shape.Index lhsShape → base.Refined .all)
    (dC : Shape.Index outShape → base.Refined .all)
    (j : Shape.Index rhsShape) :
    (base.dotGeneralAt (rhsGradSwapSpec spec lhsShape)
        (rhsGradSwapSpec_outputShape? spec valid) .all rfl dC lhs
        (rhsGradSwapOutIdx spec valid j)).val =
      Shape.fold Dedekind.add Dedekind.zero fun lFreeIdx =>
        let bk := bwdR spec valid j lFreeIdx
        Dedekind.mul (lhs (spec.lhsIndex valid bk.1 bk.2)).val (dC bk.1).val := by
  let g := rhsGradSwapSpec spec lhsShape
  let validG := rhsGradSwapSpec_outputShape? spec valid
  have hContractRS : g.contractShape outShape = spec.lhsFreeShape lhsShape := by
    have hOutEq := DotGeneralSpec.outputShape_of_outputShape? valid
    rw [← hOutEq]
    simp only [g, rhsGradSwapSpec, DotGeneralSpec.contractShape, DotGeneralSpec.outputShape,
      DotGeneralSpec.batchShape, DotGeneralSpec.lhsFreeShape, DotGeneralSpec.rhsFreeShape]
    have hL1 : spec.lhsBatch.length = (DotGeneralSpec.shapeAlong lhsShape spec.lhsBatch).length :=
      (shapeAlong_length _ _).symm
    have hL2 : (spec.lhsFreeAxes lhsShape).length =
        (DotGeneralSpec.shapeAlong lhsShape (spec.lhsFreeAxes lhsShape)).length :=
      (shapeAlong_length _ _).symm
    rw [hL1, hL2]
    exact shapeAlong_range_shifted _ _ _
  simp only [Base.dotGeneralAt, reduceAt_all_eq_fold]
  rw [← fold_castIndex hContractRS.symm]
  refine fold_congr fun lFreeIdx => ?_
  have ⟨hL, hR⟩ := dotGeneralRightSwap_indices_eq spec valid j lFreeIdx
  change Dedekind.mul (dC (g.lhsIndex validG (rhsGradSwapOutIdx spec valid j) (castIndex hContractRS.symm lFreeIdx))).val
      (lhs (g.rhsIndex validG (rhsGradSwapOutIdx spec valid j) (castIndex hContractRS.symm lFreeIdx))).val = _
  rw [hL, hR, Dedekind.mul_comm]

/-- Canonical-axis-order corollary: `rhsGradSwapSpec` outputs the transpose directly at `j`. -/
theorem dotGeneralAt_rhsGradSwapSpec_canonical {lhsShape rhsShape outShape : Shape}
    (spec : DotGeneralSpec) (valid : spec.outputShape? lhsShape rhsShape = some outShape)
    (canon : rhsGradSwapIsCanonical spec lhsShape rhsShape = true)
    (lhs : Shape.Index lhsShape → base.Refined .all)
    (dC : Shape.Index outShape → base.Refined .all)
    (j : Shape.Index rhsShape) :
    (base.dotGeneralAt (rhsGradSwapSpec spec lhsShape)
        (rhsGradSwapSpec_outputShape? spec valid) .all rfl dC lhs
        (castIndex (rhsGradSwapSpec_outputShape_canonical spec valid canon).symm j)).val =
      Shape.fold Dedekind.add Dedekind.zero fun lFreeIdx =>
        let bk := bwdR spec valid j lFreeIdx
        Dedekind.mul (lhs (spec.lhsIndex valid bk.1 bk.2)).val (dC bk.1).val := by
  rw [← rhsGradSwapOutIdx_canonical spec valid canon j]
  exact dotGeneralAt_rhsGradSwapSpec spec valid lhs dC j

end RePPL.Inference.ADEV.Reverse.Linear.TensorAdjoint
