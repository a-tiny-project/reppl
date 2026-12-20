module

public import Init.Data.Rat.Lemmas
public import Probability.Algebra.Sum
public import Probability.Relation.List

/-! Exact rational sums: the algebraic list sum at the rational semiring, with the
order fact `listSum_nonneg` that a semiring does not supply. -/

@[expose] public section

namespace Probability.Linear.Rational

universe u v

/-- Exact rationals as a commutative semiring. -/
@[reducible] def semiring : Algebra.CommutativeSemiringLaws Rat where
  additive :=
    { zero := 0
      add := (· + ·)
      add_comm := Rat.add_comm
      add_assoc := Rat.add_assoc
      add_zero := Rat.add_zero }
  multiplicative :=
    { one := 1
      mul := (· * ·)
      mul_comm := Rat.mul_comm
      mul_assoc := Rat.mul_assoc
      mul_one := Rat.mul_one }
  zero_mul := Rat.zero_mul
  mul_add := Rat.mul_add

def listSum {α : Type u} (values : List α) (term : α → Rat) : Rat :=
  semiring.additive.listSum (values.map term)

theorem listSum_congr {α : Type u} (values : List α) {left right : α → Rat}
    (equal : ∀ value ∈ values, left value = right value) :
    listSum values left = listSum values right :=
  semiring.additive.listSum_map_congr values equal

theorem listSum_zero {α : Type u} (values : List α) :
    listSum values (fun _ => 0) = 0 :=
  semiring.additive.listSum_map_zero values

theorem listSum_add {α : Type u} (values : List α) (left right : α → Rat) :
    listSum values (fun value => left value + right value) =
      listSum values left + listSum values right :=
  semiring.additive.listSum_map_add values left right

theorem listSum_scale_left {α : Type u} (values : List α)
    (constant : Rat) (term : α → Rat) :
    listSum values (fun value => constant * term value) = constant * listSum values term :=
  semiring.listSum_map_mul_left values constant term

theorem listSum_scale_right {α : Type u} (values : List α)
    (term : α → Rat) (constant : Rat) :
    listSum values (fun value => term value * constant) = listSum values term * constant := by
  rw [listSum_congr values fun value _ => Rat.mul_comm (term value) constant,
    listSum_scale_left, Rat.mul_comm]

theorem listSum_nonneg {α : Type u} (values : List α) (term : α → Rat)
    (nonnegative : ∀ value ∈ values, 0 ≤ term value) : 0 ≤ listSum values term := by
  induction values with
  | nil => exact Rat.le_refl
  | cons head tail ih =>
      exact Rat.add_nonneg (nonnegative head List.mem_cons_self)
        (ih fun value member => nonnegative value (List.mem_cons_of_mem head member))

theorem listSum_indicator {α : Type u} [DecidableEq α]
    (values : List α) (target : α) (term : α → Rat)
    (nodup : values.Nodup) (present : target ∈ values) :
    listSum values (fun value => if value = target then term value else 0) = term target :=
  (semiring.additive.listSum_map_eq_single values target nodup present _
    fun _ _ unequal => ite_eq_right unequal).trans (ite_eq_left rfl)

theorem listSum_swap {α : Type u} {β : Type v}
    (leftValues : List α) (rightValues : List β) (term : α → β → Rat) :
    listSum leftValues (fun left => listSum rightValues (term left)) =
      listSum rightValues (fun right => listSum leftValues fun left => term left right) :=
  semiring.additive.listSum_comm leftValues rightValues term

def finSum {n : Nat} (term : Fin n → Rat) : Rat :=
  listSum (List.finRange n) term

theorem finSum_congr {n : Nat} {left right : Fin n → Rat}
    (equal : ∀ index, left index = right index) : finSum left = finSum right :=
  listSum_congr (List.finRange n) fun value _ => equal value

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => 0) = 0 :=
  listSum_zero (List.finRange n)

theorem finSum_one_dimension (term : Fin 1 → Rat) :
    finSum term = term ⟨0, by decide⟩ := by
  rw [finSum, List.finRange_succ, List.finRange_zero]
  change term ⟨0, by decide⟩ + 0 = term ⟨0, by decide⟩
  rw [Rat.add_zero]

theorem finSum_indicator {n : Nat} (target : Fin n) (term : Fin n → Rat) :
    finSum (fun index => if index = target then term index else 0) = term target :=
  listSum_indicator (List.finRange n) target term (Relation.List.finRange_nodup n) (List.mem_finRange target)

theorem finSum_add {n : Nat} (left right : Fin n → Rat) :
    finSum (fun index => left index + right index) = finSum left + finSum right :=
  listSum_add (List.finRange n) left right

theorem finSum_scale_left {n : Nat} (constant : Rat) (term : Fin n → Rat) :
    finSum (fun index => constant * term index) = constant * finSum term :=
  listSum_scale_left (List.finRange n) constant term

theorem finSum_scale_right {n : Nat} (term : Fin n → Rat) (constant : Rat) :
    finSum (fun index => term index * constant) = finSum term * constant :=
  listSum_scale_right (List.finRange n) term constant

theorem finSum_swap {rows columns : Nat} (term : Fin rows → Fin columns → Rat) :
    finSum (fun row => finSum fun column => term row column) =
      finSum (fun column => finSum fun row => term row column) :=
  listSum_swap (List.finRange rows) (List.finRange columns) term

end Probability.Linear.Rational
