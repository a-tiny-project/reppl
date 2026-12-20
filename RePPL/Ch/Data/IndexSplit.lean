module

public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Surface.Derived.Index
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data

open Probability Probability.QuasiBorel Syntax.Core Syntax.Type Meaning Meaning.Safe.Meaning
open Meaning.Safe.Values Meaning.Safe.Rules

structure IndexSplit (keys rows columns : Shape) where
  row : Val [.index keys] (.index rows)
  column : Val [.index keys] (.index columns)
  rowSafe : Safe row Measure.Set.univ
  columnSafe : Safe column Measure.Set.univ
  injective : ∀ i j, meaning row rowSafe (i, ()) = meaning row rowSafe (j, ()) →
    meaning column columnSafe (i, ()) = meaning column columnSafe (j, ()) → i = j

namespace IndexSplit

variable {a b n : Nat}

def residue (positive : 0 < a) : Val [.index [n]] (.index [a]) :=
  let zero : Fin a := ⟨0, positive⟩
  ch% key ⊢ wrap ((zero : Fin [a]) + key)

theorem residue_safe (positive : 0 < a) : Safe (residue (n := n) positive) Measure.Set.univ :=
  Safe.valueSumCases (Safe.indexArith .add (Safe.literal _ _) (Safe.var _))
    (Safe.valueSumCases (Safe.var _) (Safe.var _) (Safe.var _)) (Safe.var _)

theorem residue_apply (positive : 0 < a) (i : Shape.Index [n]) :
    (meaning (residue positive) (residue_safe positive) (i, ())).1.val = i.1.val % a := by
  let op : Val [.index [n]] (Checked a) :=
    .indexArith .add (.literal (.index [a]) (⟨0, positive⟩, ())) (.var .head)
  have h : Safe op Measure.Set.univ := Safe.indexArith .add (Safe.literal _ _) (Safe.var _)
  have wrap : meaning (residue positive) (residue_safe positive) (i, ()) =
      Checked.wrap (meaning op h (i, ())) := by
    unfold residue Val.wrap
    erw [valueSumCases_apply op _ _ _ h
      (Safe.valueSumCases (Safe.var _) (Safe.var _) (Safe.var _)) (Safe.var _),
      Space.Operations.sumCases_apply]
    cases meaning op h (i, ()) with
    | inl outside =>
      change meaning (Val.sumCases (.var .head) (.var .head) (.var .head) :
        Val [.sum (.index [a]) (.index [a]), .index [n]] (.index [a]))
        (Safe.valueSumCases (Safe.var _) (Safe.var _) (Safe.var _)) (outside, i, ()) = _
      erw [valueSumCases_apply _ _ _ _ (Safe.var _) (Safe.var _) (Safe.var _),
        Space.Operations.sumCases_apply, var_apply]
      cases outside <;> simp only [var_apply, Space.Types.lookup, Space.first, Checked.wrap]
    | inr inside => simp only [var_apply, Space.Types.lookup, Space.first, Checked.wrap]
  erw [wrap, indexArith_apply .add _ _ _ (Safe.literal _ _) (Safe.var _), literal_apply, var_apply]
  exact (IndexArith.wrap_add (n := a) (⟨0, positive⟩, ()) i).trans (by rw [Nat.zero_add])

theorem divides_difference {x y m : Nat} (same : x % m = y % m) : m ∣ x - y := by
  have left := Nat.mod_add_div x m
  have right := Nat.mod_add_div y m
  have diff : x - y = m * (x / m) - m * (y / m) := by omega
  rw [diff]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem residues_unique {x y : Nat} (coprime : Nat.gcd a b = 1)
    (hx : x < a * b) (hy : y < a * b) (row : x % a = y % a) (column : x % b = y % b) :
    x = y := by
  have le : ∀ {p q : Nat}, p < a * b → p % a = q % a → p % b = q % b → p ≤ q := by
    intro p q bound r c
    have dvd := Nat.lcm_dvd (divides_difference r) (divides_difference c)
    rw [Nat.lcm_eq_mul_iff.mpr (.inr (.inr coprime))] at dvd
    by_cases eq : p - q = 0
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero eq) dvd
      omega
  exact Nat.le_antisymm (le hx row column) (le hy row.symm column.symm)

@[trust_claim] def residues (ha : 0 < a) (hb : 0 < b) (coprime : Nat.gcd a b = 1)
    (capacity : n ≤ a * b) : IndexSplit [n] [a] [b] where
  row := residue ha
  column := residue hb
  rowSafe := residue_safe ha
  columnSafe := residue_safe hb
  injective i j r c := by
    refine Prod.ext (Fin.ext (residues_unique coprime
      (Nat.lt_of_lt_of_le i.1.isLt capacity) (Nat.lt_of_lt_of_le j.1.isLt capacity) ?_ ?_))
      (@Subsingleton.elim Unit _ _ _)
    · erw [← residue_apply ha i, ← residue_apply ha j, r]
    · erw [← residue_apply hb i, ← residue_apply hb j, c]

end IndexSplit
end RePPL.Ch.Data
