module

public import RePPL.Ch.Data.IndexSplit
public import RePPL.Ch.Data.RadixWord
public import RePPL.Ch.Meaning.Safe.ClosedCall
public import RePPL.Ch.Meaning.Safe.ValueCalls
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.RadixKey

open Probability Syntax.Core Syntax.Type Meaning Meaning.Space.Types Meaning.Safe.Meaning
open Meaning.Safe.Values Meaning.Safe.Rules Meaning.Safe.ClosedCall

namespace Binary

variable {n width : Nat} {context : Ctx}

def bit (k : Nat) : Val [.index [n]] .bool :=
  let zero : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos _⟩
  let residue := IndexSplit.residue (n := n) (Nat.two_pow_pos (k + 1))
  ch% key ⊢ match (zero : Fin [2 ^ k]) + residue key with
  | inl _ => true
  | inr _ => false

theorem bit_safe (k : Nat) : Safe (bit (n := n) k) Measure.Set.univ :=
  Safe.valueSumCases (Safe.indexArith .add (Safe.literal _ _)
    (IndexSplit.residue_safe (Nat.two_pow_pos (k + 1)))) (Safe.bool true) (Safe.bool false)

theorem bit_apply (k : Nat) (i : Shape.Index [n]) :
    meaning (bit k) (bit_safe k) (i, ()) = i.1.val.testBit k := by
  let zero : Shape.Index [2 ^ k] := (⟨0, Nat.two_pow_pos _⟩, ())
  let rem := IndexSplit.residue (n := n) (Nat.two_pow_pos (k + 1))
  have sr := IndexSplit.residue_safe (n := n) (Nat.two_pow_pos (k + 1))
  let j := meaning rem sr (i, ())
  have eq : j.1.val.testBit k = i.1.val.testBit k := by
    unfold j rem
    rw [IndexSplit.residue_apply, Nat.testBit_mod_two_pow, decide_eq_true (Nat.lt_succ_self _)]
    rfl
  have eval : Space.Atoms.indexArith (m := 2 ^ (k + 1)) (n := 2 ^ k) .add
      (Space.Values.literalPoint (place := .top) (.index [2 ^ k]) zero, j) = IndexArith.add.eval zero j := rfl
  unfold bit
  erw [valueSumCases_apply _ _ _ _ (Safe.indexArith .add (Safe.literal _ _) sr)
      (Safe.bool true) (Safe.bool false), Space.Operations.sumCases_apply,
    indexArith_apply .add _ _ _ (Safe.literal _ _) sr, literal_apply, eval, ← eq]
  by_cases inside : j.1.val < 2 ^ k
  · erw [IndexArith.add_inside zero j (by simpa [zero] using inside), Nat.testBit_lt_two_pow inside]
    simp only [bool_apply]
  · have outside := Nat.le_of_not_gt inside
    erw [IndexArith.add_above zero j (by simpa [zero] using outside),
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt outside j.1.isLt]
    simp only [bool_apply]

def path : List (Shape.Index [width]) → Val (.index [n] :: context) (.list .bool)
  | [] => ch% []
  | i :: rest => ch% key ⊢ bit i.1.val key :: path rest

theorem path_safe (positions : List (Shape.Index [width])) :
    Safe (path (context := context) (n := n) positions) Measure.Set.univ := by
  induction positions with
  | nil => exact Safe.listNil
  | cons i rest ih => exact Safe.listCons (one_safe (bit_safe _) (Safe.var _)) ih

theorem path_apply (positions : List (Shape.Index [width])) (i : Shape.Index [n])
    (input : (environment context).Carrier) :
    FirstOrder.List.decode (meaning (path positions) (path_safe positions) (i, input)) =
      positions.map fun j => i.1.val.testBit (0 + j.1.val) := by
  induction positions with
  | nil =>
    exact (congrArg FirstOrder.List.decode
      (listNil_apply (context := .index [n] :: context) (element := .bool) Safe.listNil (i, input))).trans
        (FirstOrder.List.decode_encode [])
  | cons j rest ih =>
    have head := one_safe (context := .index [n] :: context) (bit_safe j.1.val) (x := .var .head) (Safe.var _)
    have tail := path_safe (n := n) (context := context) rest
    refine (congrArg FirstOrder.List.decode
      (listCons_apply _ _ (Safe.listCons head tail) head tail (i, input))).trans ?_
    erw [FirstOrder.List.decode_encode, one_apply (bit_safe _) (Safe.var _), var_apply]
    change meaning (bit j.1.val) (bit_safe j.1.val) (i, ()) :: _ = _
    rw [bit_apply, ih]
    simp only [List.map_cons, Nat.zero_add]

def widthOf (n : Nat) : Nat := (n - 1).log2 + 1

theorem bound (i : Fin n) : i.val < 2 ^ widthOf n :=
  Nat.lt_of_le_of_lt (by omega : i.val ≤ n - 1) Nat.lt_log2_self

end Binary

open Binary

def binaryIndex (n : Nat) : KeyEncoding (.index [n]) where
  encode idx :=
    let positions := Shape.enumerate [widthOf n]
    ch% let key := idx; path positions

@[trust_claim] theorem binaryIndex_sound (n : Nat) :
    (binaryIndex n).Sound (fun i => wordBits (widthOf n) 0 i.1.val) where
  safe h := Safe.app (Safe.lam (path_safe _)) h
  apply idx h s input := by
    unfold binaryIndex at s ⊢
    erw [bindVal s (path_safe _) h, path_apply]
    rfl
  injective a b _ _ same :=
    Prod.ext (Fin.ext ((wordEncoding_sound (widthOf n)).injective _ _
      (bound a.1) (bound b.1) same)) (@Subsingleton.elim Unit _ _ _)

end RePPL.Ch.Data.RadixKey
