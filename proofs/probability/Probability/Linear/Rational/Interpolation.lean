module

public import Probability.Linear.Rational.Matrix
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Linear.Rational

universe u

variable {n : Nat} {ι : Type u}

abbrev Table (n : Nat) (α : Type u) := _root_.Vector α n

def tabulate {α : Type u} (f : Fin n → α) : Table n α :=
  _root_.Vector.ofFn f

@[simp] theorem tabulate_eq {α : Type u} (f : Fin n → α) : (tabulate f).get = f := by
  funext i
  simp [tabulate, _root_.Vector.get]
  rfl

theorem Vector.dot_basis (x : Fin n) (f : Vector n) : (Vector.basis x).dot f = f x := by
  unfold dot basis
  rw [← finSum_indicator x f]
  apply finSum_congr
  intro i
  by_cases h : i = x <;> simp [h]

theorem Vector.dot_sub (u v f : Vector n) :
    Vector.dot (fun i => u i - v i) f = u.dot f - v.dot f := by
  unfold dot
  simp only [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
  rw [finSum_add]
  have hn : finSum (fun i => -(v i * f i)) = -finSum (fun i => v i * f i) := by
    simpa only [Rat.neg_mul, Rat.one_mul] using finSum_scale_left (-1) (fun i => v i * f i)
  rw [hn]

theorem Vector.dot_scale (c : Rat) (u f : Vector n) :
    (u.scale c).dot f = c * u.dot f := by
  unfold dot scale
  simp only [Rat.mul_assoc, finSum_scale_left]

structure Formula (ι : Type u) where
  terms : List (ι × Rat)
  deriving Repr, DecidableEq

def Formula.eval (a : Formula ι) (read : ι → Rat) : Rat :=
  listSum a.terms fun t => t.2 * read t.1

theorem Formula.eval_sub (a : Formula ι) (f g : ι → Rat) :
    a.eval (fun i => f i - g i) = a.eval f - a.eval g := by
  obtain ⟨terms⟩ := a
  induction terms with
  | nil => exact (by decide +kernel : (0 : Rat) = 0 - 0)
  | cons t ts ih =>
    change t.2 * (f t.1 - g t.1) + (Formula.mk ts).eval (fun i => f i - g i) =
      t.2 * f t.1 + (Formula.mk ts).eval f - (t.2 * g t.1 + (Formula.mk ts).eval g)
    rw [ih]
    grind

def Formula.compact (a : Formula ι) : Formula ι :=
  ⟨a.terms.filter fun t => t.2 != 0⟩

@[simp] theorem Formula.eval_compact (a : Formula ι) (read : ι → Rat) :
    a.compact.eval read = a.eval read := by
  obtain ⟨terms⟩ := a
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.2 = 0
    · simp only [compact, List.filter_cons, h, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      change (Formula.mk ts).compact.eval read = t.2 * read t.1 + (Formula.mk ts).eval read
      rw [ih, h, Rat.zero_mul, Rat.zero_add]
    · simp only [compact, List.filter_cons, bne_iff_ne, h, ne_eq, not_false_eq_true, ↓reduceIte]
      change t.2 * read t.1 + (Formula.mk ts).compact.eval read =
        t.2 * read t.1 + (Formula.mk ts).eval read
      rw [ih]

structure Interpolation (ι : Type u) (n : Nat) where
  rows : List (ι × Vector n)

namespace Interpolation

variable (b : Interpolation ι n) (obs : ι → Vector n)

def formula (f : Vector n) : Formula ι :=
  ⟨b.rows.map fun r => (r.1, r.2.dot f)⟩

def project (f : Vector n) : Vector n :=
  let a := b.formula f
  fun x => a.eval fun i => obs i x

theorem project_eq (f : Vector n) (x : Fin n) :
    b.project obs f x = listSum b.rows (fun r => r.2.dot f * obs r.1 x) := by
  simp only [project, formula, Formula.eval, listSum, List.map_map, Function.comp_def]

def Covers (f : Vector n) : Prop := b.project obs f = f

def Fixed (x : Fin n) : Prop := ∀ f, b.project obs f x = f x

def pivot? (f : Vector n) : Option (Fin n) :=
  let a := b.formula f
  (List.finRange n).find? fun x => decide (a.eval (fun i => obs i x) ≠ f x)

theorem pivot_none {f : Vector n} :
    b.pivot? obs f = none ↔ b.Covers obs f := by
  simp only [pivot?, project, List.find?_eq_none, decide_eq_true_eq, Decidable.not_not,
    List.mem_finRange, forall_const, Covers, funext_iff]

theorem pivot_ne {f : Vector n} {p : Fin n} (h : b.pivot? obs f = some p) :
    b.project obs f p ≠ f p :=
  of_decide_eq_true (List.find?_some (p := fun x => decide (b.project obs f x ≠ f x))
    (l := List.finRange n) h)

def residual (p : Fin n) : Vector n :=
  fun x => Vector.basis p x - listSum b.rows (fun r => r.2 x * obs r.1 p)

@[trust_claim] theorem residual_dot (p : Fin n) (f : Vector n) :
    (b.residual obs p).dot f = f p - b.project obs f p := by
  unfold residual
  rw [Vector.dot_sub, Vector.dot_basis, project_eq]
  congr 1
  unfold Vector.dot finSum
  simp only [← listSum_scale_right]
  rw [listSum_swap]
  apply listSum_congr
  intro r _
  apply listSum_congr
  intro x _
  grind

def adjust (rows : List (ι × Vector n)) (g w : Vector n) : List (ι × Vector n) :=
  rows.map fun r =>
    let a := r.2.dot g
    (r.1, (tabulate fun x => r.2 x - a * w x).get)

def extend (i : ι) (p : Fin n) : Interpolation ι n :=
  let v : Vector n := (tabulate (b.residual obs p)).get
  let w : Vector n := (tabulate (v.scale (1 / v.dot (obs i)))).get
  ⟨(i, w) :: adjust b.rows (obs i) w⟩

private theorem adjust_eq (rows : List (ι × Vector n)) (f g w : Vector n) (y : ι → Rat) :
    listSum (adjust rows g w) (fun r => r.2.dot f * y r.1) =
      listSum rows (fun r => r.2.dot f * y r.1) -
        listSum rows (fun r => r.2.dot g * y r.1) * w.dot f := by
  induction rows with
  | nil =>
    change (0 : Rat) = 0 - 0 * w.dot f
    grind
  | cons r rs ih =>
    have h : adjust (r :: rs) g w =
        (r.1, (tabulate fun x => r.2 x - (w.scale (r.2.dot g)) x).get) :: adjust rs g w := by
      rfl
    rw [h, tabulate_eq]
    change (Vector.dot (fun x => r.2 x - (w.scale (r.2.dot g)) x) f * y r.1 +
          listSum (adjust rs g w) (fun t => t.2.dot f * y t.1)) =
      r.2.dot f * y r.1 + listSum rs (fun t => t.2.dot f * y t.1) -
        (r.2.dot g * y r.1 + listSum rs (fun t => t.2.dot g * y t.1)) * w.dot f
    rw [Vector.dot_sub, Vector.dot_scale, ih]
    grind

@[trust_claim] theorem project_extend (i : ι) (p : Fin n) (f : Vector n) (x : Fin n) :
    (b.extend obs i p).project obs f x =
      b.project obs f x + (obs i x - b.project obs (obs i) x) *
        ((1 / (obs i p - b.project obs (obs i) p)) * (f p - b.project obs f p)) := by
  let v := b.residual obs p
  let w := v.scale (1 / v.dot (obs i))
  have hw : w.dot f =
      1 / (obs i p - b.project obs (obs i) p) * (f p - b.project obs f p) := by
    unfold w v
    rw [Vector.dot_scale, residual_dot, residual_dot]
  rw [project_eq]
  simp only [extend, tabulate_eq]
  change w.dot f * obs i x +
    listSum (adjust b.rows (obs i) w) (fun r => r.2.dot f * obs r.1 x) = _
  rw [adjust_eq _ _ _ _ (fun j => obs j x), ← project_eq, ← project_eq, hw]
  grind

theorem covers_extend {f : Vector n} (hf : b.Covers obs f) (i : ι) (p : Fin n) :
    (b.extend obs i p).Covers obs f := by
  unfold Covers at *
  funext x
  rw [project_extend, hf]
  grind

theorem fixed_extend {x : Fin n} (hx : b.Fixed obs x) (i : ι) (p : Fin n) :
    (b.extend obs i p).Fixed obs x := by
  intro f
  rw [project_extend, hx f, hx (obs i)]
  grind

theorem covers_new {i : ι} {p : Fin n} (pivot : b.pivot? obs (obs i) = some p) :
    (b.extend obs i p).Covers obs (obs i) := by
  have h : obs i p - b.project obs (obs i) p ≠ 0 := by
    have := b.pivot_ne obs pivot
    grind
  unfold Covers
  funext x
  rw [project_extend, Rat.div_mul_cancel h]
  grind

theorem fixed_new {i : ι} {p : Fin n} (pivot : b.pivot? obs (obs i) = some p) :
    (b.extend obs i p).Fixed obs p := by
  have h : obs i p - b.project obs (obs i) p ≠ 0 := by
    have := b.pivot_ne obs pivot
    grind
  intro f
  rw [project_extend, ← Rat.mul_assoc, Rat.mul_comm _ (1 / _), Rat.div_mul_cancel h]
  grind

structure Span (obs : ι → Vector n) where
  basis : Interpolation ι n
  covers : ∀ i, basis.Covers obs (obs i)

inductive Result (obs : ι → Vector n) (f : Vector n) where
  | formula (a : Formula ι) (correct : ∀ x, a.eval (fun i => obs i x) = f x)
  | separation (v : Vector n) (vanishes : ∀ i, v.dot (obs i) = 0) (separates : v.dot f ≠ 0)

@[trust_claim] def Span.solve {obs : ι → Vector n} (s : Span obs)
    (f : Vector n) : Result obs f :=
  let basis := s.basis
  match h : basis.pivot? obs f with
  | none => .formula (basis.formula f).compact fun x =>
      (Formula.eval_compact _ _).trans (congrFun ((basis.pivot_none obs).mp h) x)
  | some p => .separation (basis.residual obs p)
      (by
        intro i
        have fitted : basis.project obs (obs i) = obs i := s.covers i
        rw [residual_dot, fitted]
        grind)
      (by
        rw [residual_dot]
        have := basis.pivot_ne obs h
        grind)

end Interpolation

end Probability.Linear.Rational
