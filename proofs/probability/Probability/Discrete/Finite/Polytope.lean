module

public import Probability.Discrete.Finite.Expectation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Discrete.FinitePMF

universe u

variable {Ω : Type u} {M : FinitePMF Ω → Prop}

def Convex (M : FinitePMF Ω → Prop) : Prop :=
  ∀ {p q}, M p → M q → ∀ t lo hi, M (p.mix q t lo hi)

structure Polytope (M : FinitePMF Ω → Prop) where
  points : List (FinitePMF Ω)
  convex : Convex M
  sound : ∀ p ∈ points, M p
  complete : ∀ f, (∀ p ∈ points, 0 ≤ p.expectation f) → ∀ p, M p → 0 ≤ p.expectation f

namespace Polytope

variable (P : Polytope M)

theorem empty_iff : P.points = [] ↔ ¬ ∃ p, M p := by
  constructor
  · rintro empty ⟨p, ok⟩
    have h := P.complete (fun _ => -1) (by simp [empty]) p ok
    rw [expectation_constant] at h
    grind
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun p hp => h ⟨p, P.sound p hp⟩

theorem weight_bounds {a b : Rat} (ha : a ≤ 0) (hb : 0 ≤ b) (lt : a < b) :
    0 ≤ b / (b-a) ∧ b / (b-a) ≤ 1 := by
  have pos : 0 < b-a := by grind
  have eq := Rat.div_mul_cancel (a := b) (Rat.ne_of_gt pos)
  exact ⟨Rat.le_of_mul_le_mul_right (by rw [eq, Rat.zero_mul]; exact hb) pos,
    Rat.le_of_mul_le_mul_right (by rw [eq, Rat.one_mul]; grind) pos⟩

variable (h : Ω → Rat) (p q : FinitePMF Ω)

def boundary (hp : p.expectation h < 0) (hq : 0 < q.expectation h) : FinitePMF Ω :=
  let bounds := weight_bounds (Rat.le_of_lt hp) (Rat.le_of_lt hq) (by grind)
  p.mix q _ bounds.1 bounds.2

theorem boundary_expectation (hp : p.expectation h < 0) (hq : 0 < q.expectation h)
    (f : Ω → Rat) :
    (boundary h p q hp hq).expectation f * (q.expectation h - p.expectation h) =
    q.expectation h * p.expectation f - p.expectation h * q.expectation f := by
  have nz : q.expectation h - p.expectation h ≠ 0 := by grind
  have eq := Rat.div_mul_cancel (a := q.expectation h) nz
  rw [boundary, expectation_mix]
  grind

theorem boundary_zero (hp : p.expectation h < 0) (hq : 0 < q.expectation h) :
    (boundary h p q hp hq).expectation h = 0 := by
  have := boundary_expectation h p q hp hq h
  have nz : q.expectation h - p.expectation h ≠ 0 := by grind
  grind

def clipPoints : List (FinitePMF Ω) :=
  let below := P.points.filter (fun x => decide (x.expectation h < 0))
  let above := P.points.filter (fun x => decide (0 < x.expectation h))
  let keep := P.points.filter (fun x => decide (0 ≤ x.expectation h))
  keep ++ below.attach.flatMap fun x => above.attach.map fun y =>
    boundary h x.val y.val
      (by have neg := (List.mem_filter.mp x.property).2; exact of_decide_eq_true neg)
      (by have pos := (List.mem_filter.mp y.property).2; exact of_decide_eq_true pos)

theorem mem_clip (z : FinitePMF Ω) :
    z ∈ P.clipPoints h ↔ z ∈ P.points ∧ 0 ≤ z.expectation h ∨
      ∃ x ∈ P.points, ∃ y ∈ P.points,
        ∃ (hx : x.expectation h < 0) (hy : 0 < y.expectation h), boundary h x y hx hy = z := by
  unfold clipPoints
  rw [List.mem_append]
  apply or_congr (by simp)
  simp only [List.mem_flatMap, List.mem_map, List.mem_attach, true_and]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩
    obtain ⟨xmem, neg⟩ := List.mem_filter.mp hx
    obtain ⟨ymem, pos⟩ := List.mem_filter.mp hy
    exact ⟨x, xmem, y, ymem, of_decide_eq_true neg, of_decide_eq_true pos, rfl⟩
  · rintro ⟨x, hx, y, hy, neg, pos, rfl⟩
    exact ⟨⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true neg⟩⟩,
      ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true pos⟩⟩, rfl⟩

def slope (f : Ω → Rat) : List (FinitePMF Ω) → Rat
  | [] => 0
  | x :: xs =>
    let c := slope f xs
    let a := x.expectation h
    if a < 0 ∧ c < x.expectation f / a then x.expectation f / a else c

private theorem slope_spec (xs : List (FinitePMF Ω)) (f : Ω → Rat) :
    let c := slope h f xs
    0 ≤ c ∧
      (c = 0 ∨ ∃ x ∈ xs, x.expectation h < 0 ∧ c = x.expectation f / x.expectation h) ∧
      ∀ x ∈ xs, x.expectation h < 0 → x.expectation f / x.expectation h ≤ c := by
  induction xs with
  | nil => exact ⟨Rat.le_refl, .inl rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨hc, eq, bound⟩ := ih
    simp only [slope]
    split
    next select =>
      refine ⟨Rat.le_trans hc (Rat.le_of_lt select.2), .inr ⟨x, List.mem_cons_self,
        select.1, rfl⟩, ?_⟩
      intro y mem neg
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Rat.le_refl
      · exact Rat.le_trans (bound y tail neg) (Rat.le_of_lt select.2)
    next select =>
      refine ⟨hc, ?_, ?_⟩
      · rcases eq with eq | ⟨y, mem, neg, defn⟩
        · exact .inl eq
        · exact .inr ⟨y, List.mem_cons_of_mem _ mem, neg, defn⟩
      · intro y mem neg
        rcases List.mem_cons.mp mem with rfl | tail
        · exact Rat.not_lt.mp fun gt => select ⟨neg, gt⟩
        · exact bound y tail neg

private theorem lift_bound (f : Ω → Rat) (ok : ∀ z ∈ P.clipPoints h, 0 ≤ z.expectation f) :
    let c := slope h f P.points
    0 ≤ c ∧ ∀ x, M x → c * x.expectation h ≤ x.expectation f := by
  let c := slope h f P.points
  obtain ⟨nonneg, selected, maximal⟩ := slope_spec h P.points f
  refine ⟨nonneg, ?_⟩
  suffices bound : ∀ x ∈ P.points, c * x.expectation h ≤ x.expectation f by
    intro x hx
    have proof := P.complete (fun ω => f ω - c * h ω) (by
      intro y hy
      rw [expectation_sub, expectation_scale]
      exact (Rat.le_iff_sub_nonneg _ _).mp (bound y hy)) x hx
    rw [expectation_sub, expectation_scale] at proof
    exact (Rat.le_iff_sub_nonneg _ _).mpr proof
  intro x hx
  by_cases neg : x.expectation h < 0
  · have le := Rat.mul_le_mul_of_nonneg_right (maximal x hx neg)
      (show 0 ≤ -x.expectation h by grind)
    have eq := Rat.div_mul_cancel (a := x.expectation f) (Rat.ne_of_lt neg)
    grind
  have keep := ok x ((P.mem_clip h x).mpr (.inl ⟨hx, Rat.not_lt.mp neg⟩))
  by_cases pos : 0 < x.expectation h
  · unfold c
    rcases selected with eq | ⟨y, hy, ny, eq⟩
    · rw [eq, Rat.zero_mul]
      exact keep
    rw [eq]
    have ge := ok _ ((P.mem_clip h _).mpr (.inr ⟨y, hy, x, hx, ny, pos, rfl⟩))
    have cross := Rat.mul_nonneg ge (show 0 ≤ x.expectation h - y.expectation h by grind)
    rw [boundary_expectation] at cross
    have eq := Rat.div_mul_cancel (a := y.expectation f) (Rat.ne_of_lt ny)
    apply Rat.le_of_mul_le_mul_right (c := -y.expectation h) _ (by grind)
    rw [Rat.mul_neg, Rat.mul_assoc, Rat.mul_comm (x.expectation h), ← Rat.mul_assoc, eq,
      Rat.mul_neg]
    grind
  · have zero : x.expectation h = 0 := by grind
    rw [zero, Rat.mul_zero]
    exact keep

@[trust_claim] def clip : Polytope (fun x => M x ∧ 0 ≤ x.expectation h) where
  points := P.clipPoints h
  convex := by
    intro x y hx hy t lo hi
    refine ⟨P.convex hx.1 hy.1 t lo hi, ?_⟩
    rw [expectation_mix]
    exact Rat.add_nonneg (Rat.mul_nonneg lo hx.2) (Rat.mul_nonneg (by grind) hy.2)
  sound := by
    intro z hz
    rcases (P.mem_clip h z).mp hz with ⟨mem, ge⟩ | ⟨x, hx, y, hy, neg, pos, rfl⟩
    · exact ⟨P.sound z mem, ge⟩
    · refine ⟨?_, by rw [boundary_zero]; exact Rat.le_refl⟩
      unfold boundary
      apply P.convex (P.sound _ hx) (P.sound _ hy)
  complete := by
    intro f hf x hx
    obtain ⟨hc, bound⟩ := P.lift_bound h f hf
    exact Rat.le_trans (Rat.mul_nonneg hc hx.2) (bound x hx.1)

def reindex {N : FinitePMF Ω → Prop} (iff : ∀ p, M p ↔ N p) : Polytope N where
  points := P.points
  convex := fun hp hq t lo hi => (iff _).mp
    (P.convex ((iff _).mpr hp) ((iff _).mpr hq) t lo hi)
  sound := fun p h => (iff p).mp (P.sound p h)
  complete := fun f hf p hp => P.complete f hf p ((iff p).mpr hp)

def slice : Polytope (fun x => M x ∧ x.expectation h = 0) :=
  ((P.clip h).clip fun x => 0 - h x).reindex fun x => by
    rw [expectation_sub, expectation_zero]
    grind

def multiplier (f : Ω → Rat) : Rat :=
  let b := slope (fun x => 0 - h x) f (P.clip h).points
  slope h (fun x => f x - b * (0 - h x)) P.points - b

@[trust_claim] theorem multiplier_le (f : Ω → Rat)
    (bound : ∀ x, M x → x.expectation h = 0 → 0 ≤ x.expectation f) :
    ∀ x, M x → P.multiplier h f * x.expectation h ≤ x.expectation f := by
  let g := fun x => 0 - h x
  let b := slope g f (P.clip h).points
  have lo : ∀ x, M x ∧ 0 ≤ x.expectation h → b * x.expectation g ≤ x.expectation f := by
    apply ((P.clip h).lift_bound g f ?_).2
    intro x hx
    obtain ⟨⟨ok, ge⟩, le⟩ := ((P.clip h).clip g).sound x hx
    unfold g at le
    rw [expectation_sub, expectation_zero] at le
    apply bound x ok
    grind
  let r := fun x => f x - b * g x
  have ge : ∀ x ∈ P.clipPoints h, 0 ≤ x.expectation r := by
    intro x hx
    unfold r
    rw [expectation_sub, expectation_scale]
    exact (Rat.le_iff_sub_nonneg _ _).mp (lo x ((P.clip h).sound x hx))
  intro x hx
  have le := (P.lift_bound h r ge).2 x hx
  change (slope h r P.points - b) * x.expectation h ≤ x.expectation f
  unfold r g at le ⊢
  rw [expectation_sub, expectation_scale, expectation_sub, expectation_zero] at le
  grind

def clipAll {M : FinitePMF Ω → Prop} (P : Polytope M) (constraints : List (Ω → Rat)) :
    Polytope (fun x => M x ∧ ∀ g ∈ constraints, 0 ≤ x.expectation g) :=
  match constraints with
  | [] => P.reindex fun _ => by simp
  | g :: gs => (clipAll (P.clip g) gs).reindex fun _ => by simp [and_assoc]

end Polytope

end Probability.Discrete.FinitePMF
