module

public import RePPL.Ch.Data.IndexedStore.Blocks
public import RePPL.Ch.Data.IndexedStore.Packed
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.IndexedStore

def wordCount (n : Nat) := 2 * ((n + 31) / 64) + 1

theorem wordCount_coprime (n : Nat) : Nat.gcd (wordCount n) 32 = 1 := by
  apply Nat.gcd_pow_right_of_gcd_eq_one (k := 5) (m := 2)
  simp [wordCount, Nat.gcd_mul_left_add_left]

theorem wordCount_capacity (n : Nat) : n ≤ wordCount n * 32 := by
  unfold wordCount
  omega

@[trust_claim] def packedWords (n : Nat) : IndexedStore [n] .bool :=
  blocks (IndexSplit.residues (by unfold wordCount; omega) (by decide)
    (wordCount_coprime n) (wordCount_capacity n)) (packedBool 32 (by decide))

def packed (n : Nat) : IndexedStore [n] .bool :=
  if small : n ≤ 32 then packedBool n small else packedWords n

end RePPL.Ch.Data.IndexedStore
