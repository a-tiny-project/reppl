module

public import Probability.Algebra.Product

/-! Products over the spans of a list, read without walking the span.

`Spans.build` halves a list until one value is left. At each halving it keeps
the products of the first half's suffixes and of the second half's prefixes, so
a span that crosses the middle is one product of two stored entries, and a span
on one side is a span of that half. The table holds one entry for each value at
each halving, and a read descends through the halvings to the one its span
crosses. Nothing is divided, so the reads are exact in any commutative monoid.
-/

set_option autoImplicit false

namespace Probability.Algebra

namespace MultiplicativeCommutativeMonoidLaws

variable {α : Type}

/-- The products of a list's suffixes: the entry at a position is the product
of the values from it on, and the last entry is one. -/
@[expose] public def suffixProducts (laws : MultiplicativeCommutativeMonoidLaws α) :
    List α → List α
  | [] => [laws.one]
  | value :: values =>
      let rest := suffixProducts laws values
      laws.mul value (rest.headD laws.one) :: rest

/-- The products of a list's prefixes after `before`: the entry at a position
is `before` times the product of the values ahead of it. -/
@[expose] public def prefixProducts (laws : MultiplicativeCommutativeMonoidLaws α) :
    α → List α → List α
  | before, [] => [before]
  | before, value :: values => before :: prefixProducts laws (laws.mul before value) values

public theorem suffixProducts_getElem? (laws : MultiplicativeCommutativeMonoidLaws α) :
    (values : List α) → (position : Nat) → position ≤ values.length →
      (laws.suffixProducts values)[position]? = some (laws.listProduct (values.drop position))
  | [], 0, _ => rfl
  | [], _ + 1, inside => absurd inside (Nat.not_succ_le_zero _)
  | value :: values, 0, _ => by
      have head := suffixProducts_getElem? laws values 0 (Nat.zero_le _)
      rw [List.drop_zero] at head
      rw [suffixProducts, List.getElem?_cons_zero, List.drop_zero, listProduct_cons,
        List.headD_eq_head?_getD, List.head?_eq_getElem?, head, Option.getD_some]
  | value :: values, position + 1, inside => by
      rw [suffixProducts, List.getElem?_cons_succ, List.drop_succ_cons]
      exact suffixProducts_getElem? laws values position (Nat.le_of_succ_le_succ inside)

public theorem prefixProducts_getElem? (laws : MultiplicativeCommutativeMonoidLaws α) :
    (before : α) → (values : List α) → (position : Nat) → position ≤ values.length →
      (laws.prefixProducts before values)[position]? =
        some (laws.mul before (laws.listProduct (values.take position)))
  | before, [], 0, _ => by
      rw [prefixProducts, List.getElem?_cons_zero, List.take_zero, listProduct_nil, laws.mul_one]
  | _, [], _ + 1, inside => absurd inside (Nat.not_succ_le_zero _)
  | before, value :: values, 0, _ => by
      rw [prefixProducts, List.getElem?_cons_zero, List.take_zero, listProduct_nil, laws.mul_one]
  | before, value :: values, position + 1, inside => by
      rw [prefixProducts, List.getElem?_cons_succ, List.take_succ_cons, listProduct_cons,
        ← laws.mul_assoc]
      exact prefixProducts_getElem? laws (laws.mul before value) values position
        (Nat.le_of_succ_le_succ inside)

/-- The products of a list's spans. A leaf keeps its values. A node keeps where
its values were halved, the products from each position of the first half to
the middle, the products from the middle to each position of the second half,
and the two halves. -/
public inductive Spans (α : Type) where
  | leaf (values : List α)
  | node (middle : Nat) (before after : Array α) (first second : Spans α)

/-- The spans of a list, halved at most `depth` times. -/
@[expose] public def Spans.build (laws : MultiplicativeCommutativeMonoidLaws α) :
    Nat → List α → Spans α
  | 0, values => .leaf values
  | depth + 1, values =>
      if values.length ≤ 1 then .leaf values
      else
        .node (values.length / 2) (laws.suffixProducts (values.take (values.length / 2))).toArray
          (laws.prefixProducts laws.one (values.drop (values.length / 2))).toArray
          (Spans.build laws depth (values.take (values.length / 2)))
          (Spans.build laws depth (values.drop (values.length / 2)))

/-- The product of the values from `start` up to `stop`. -/
@[expose] public def Spans.product (laws : MultiplicativeCommutativeMonoidLaws α) :
    Spans α → Nat → Nat → α
  | .leaf values, start, stop => laws.listProduct ((values.drop start).take (stop - start))
  | .node middle before after first second, start, stop =>
      if stop < middle then first.product laws start stop
      else if middle < start then second.product laws (start - middle) (stop - middle)
      else laws.mul (before[start]?.getD laws.one) (after[stop - middle]?.getD laws.one)

/-- A read of the table is the product of the span it names. -/
public theorem Spans.product_build (laws : MultiplicativeCommutativeMonoidLaws α) :
    (depth : Nat) → (values : List α) → (start stop : Nat) → start ≤ stop →
      stop ≤ values.length →
      (Spans.build laws depth values).product laws start stop =
        laws.listProduct ((values.drop start).take (stop - start))
  | 0, _, _, _, _, _ => rfl
  | depth + 1, values, start, stop, ordered, inside => by
      rw [Spans.build]
      split
      · rfl
      · rename_i long
        have halved : values.length / 2 ≤ values.length := Nat.div_le_self _ _
        have firstLength : (values.take (values.length / 2)).length = values.length / 2 :=
          List.length_take_of_le halved
        rw [Spans.product]
        split
        · rename_i early
          rw [Spans.product_build laws depth _ start stop ordered (by omega), List.drop_take,
            List.take_take, Nat.min_eq_left (by omega)]
        · split
          · rename_i late
            rw [Spans.product_build laws depth _ (start - values.length / 2)
              (stop - values.length / 2) (by omega) (by rw [List.length_drop]; omega),
              List.drop_drop, show values.length / 2 + (start - values.length / 2) = start by omega,
              show stop - values.length / 2 - (start - values.length / 2) = stop - start by omega]
          · have crossed : stop - start =
                (values.length / 2 - start) + (stop - values.length / 2) := by omega
            rw [List.getElem?_toArray, List.getElem?_toArray,
              suffixProducts_getElem? laws _ start (by omega),
              prefixProducts_getElem? laws laws.one _ (stop - values.length / 2)
                (by rw [List.length_drop]; omega),
              Option.getD_some, Option.getD_some, laws.one_mul, ← listProduct_append, crossed,
              List.take_add, List.drop_take, List.drop_drop,
              show start + (values.length / 2 - start) = values.length / 2 by omega]

end MultiplicativeCommutativeMonoidLaws

end Probability.Algebra
