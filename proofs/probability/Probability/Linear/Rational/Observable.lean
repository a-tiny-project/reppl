module

public import Probability.Discrete.Finite.Expectation
public import Probability.Linear.Rational.Interpolation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Probability.Linear.Rational

open Discrete

universe u v

variable {Ω : Type u} {ι : Type v} {n : Nat}

@[trust_claim] theorem Formula.expectation (a : Formula ι) (law : FiniteMeasure Ω)
    (obs : ι → Ω → Rat) :
    a.eval (fun i => law.expectation (obs i)) =
      law.expectation (fun x => a.eval (fun i => obs i x)) := by
  obtain ⟨terms⟩ := a
  induction terms with
  | nil => exact (law.expectation_zero).symm
  | cons t ts ih =>
    change t.2 * law.expectation (obs t.1) +
      (Formula.mk ts).eval (fun i => law.expectation (obs i)) =
        law.expectation (fun x => t.2 * obs t.1 x + (Formula.mk ts).eval (fun i => obs i x))
    rw [law.expectation_add, law.expectation_scale, ih]

theorem listSum_get {α : Type u} (xs : List α) (f : α → Rat) :
    finSum (fun j : Fin xs.length => f (xs.get j)) = listSum xs f := by
  have eq : (List.finRange xs.length).map xs.get = xs := by
    apply List.ext_getElem
    · simp
    · intros
      simp [List.get_eq_getElem]
  unfold finSum listSum
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun ys => semiring.additive.listSum (ys.map f)) eq

def Interpolation.coordinates (b : Interpolation ι n) (f : Vector n) :
    Vector b.rows.length :=
  fun j => (b.rows.get j).2.dot f

@[trust_claim] theorem Interpolation.coordinates_apply (b : Interpolation ι n)
    (obs : ι → Vector n) {f : Vector n} (fit : b.Covers obs f) (μ : FiniteMeasure (Fin n)) :
    (b.coordinates f).dot (fun j => μ.expectation (obs (b.rows.get j).1)) = μ.expectation f := by
  have eq : b.project obs f = f := fit
  have linear : (b.formula f).eval (fun i => μ.expectation (obs i)) =
      μ.expectation (b.project obs f) := (b.formula f).expectation μ obs
  rw [eq] at linear
  unfold coordinates
  rw [Vector.dot]
  rw [listSum_get b.rows (fun r => r.2.dot f * μ.expectation (obs r.1))]
  simpa only [formula, Formula.eval, listSum, List.map_map, Function.comp_def] using linear

namespace Vector

def positiveMeasure (v : Vector n) : FiniteMeasure (Fin n) :=
  ⟨(List.finRange n).map fun i => (i, NNRat.positivePart (v i))⟩

theorem positive_difference (v f : Vector n) :
    v.positiveMeasure.expectation f -
      (positiveMeasure fun i => -v i).expectation f = v.dot f := by
  unfold positiveMeasure dot finSum
  induction List.finRange n with
  | nil => exact (by decide +kernel : (0 : Rat) - 0 = 0)
  | cons i is ih =>
    rw [List.map_cons, List.map_cons, FiniteMeasure.expectation_weights_cons,
      FiniteMeasure.expectation_weights_cons]
    have h := NNRat.positivePart_sub_negative_part (v i)
    change _ = v i * f i + listSum is (fun j => v j * f j)
    grind

structure Separation (v : Vector n) where
  left : FinitePMF (Fin n)
  right : FinitePMF (Fin n)
  agree : ∀ g, left.expectation g = right.expectation g ↔ v.dot g = 0

@[trust_claim] def separate (v : Vector n) (balanced : v.dot (fun _ => 1) = 0)
    {f : Vector n} (different : v.dot f ≠ 0) : Separation v :=
  let left := v.positiveMeasure
  let right := positiveMeasure fun i => -v i
  have diff : ∀ g, left.expectation g - right.expectation g = v.dot g :=
    v.positive_difference
  have mass : left.total = right.total := by
    apply NNRat.ext
    have h := diff (fun _ => 1)
    rw [FiniteMeasure.expectation_one, FiniteMeasure.expectation_one, balanced] at h
    grind
  have live : left.total ≠ 0 := by
    intro empty
    apply different
    rw [← diff, left.expectation_of_total_zero empty,
      right.expectation_of_total_zero (mass.symm.trans empty)]
    grind
  ⟨FinitePMF.normalize left live, FinitePMF.normalize right (mass ▸ live), by
    intro g
    rw [FinitePMF.expectation_normalize, FinitePMF.expectation_normalize, ← mass, ← diff]
    constructor
    · intro h
      have eq := congrArg (fun x => x * (left.total : Rat)) h
      rw [Rat.div_mul_cancel (NNRat.val_ne_zero_of_ne_zero live),
        Rat.div_mul_cancel (NNRat.val_ne_zero_of_ne_zero live)] at eq
      grind
    · intro h
      have eq : left.expectation g = right.expectation g := by grind
      rw [eq]⟩

end Vector

end Probability.Linear.Rational
