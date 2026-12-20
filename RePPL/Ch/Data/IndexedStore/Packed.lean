module

public import RePPL.Ch.Data.Codec.OptionalBool
public import RePPL.Ch.Data.Digits
public import RePPL.Ch.Data.IndexedStore
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.IndexedStore

open Probability Syntax.Core Syntax.Type
open Meaning Meaning.Space.Types Meaning.Safe.Meaning Meaning.Safe.ClosedCall
open Meaning.Safe.Rules Meaning.Safe.Values

namespace Packed

variable {context : Ctx} {n : Nat} {value : Ty} (base : Nat)
  (codec : Codec (.sum .unit value) .nat)

def place (i : Val context (.index [n])) : Val context .nat :=
  let powers (j : Fin n) := base ^ j.val
  ch% (powers : ℕ^[n])[i]

theorem place_safe {i : Val context (.index [n])} (h : Safe i Measure.Set.univ) :
    Safe (place base i) Measure.Set.univ :=
  Safe.tensorIndex (Safe.literal _ _) h

theorem place_apply (i : Val context (.index [n])) (h : Safe i Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (place base i) (place_safe base h) input = base ^ (meaning i h input).1.val := by
  unfold place
  erw [tensorIndex_apply _ i _ (Safe.literal _ _) h, literal_apply]
  rfl

def digit : Val [.index [n], .nat] .nat := ch% word, key ⊢ word / place base key % base

theorem digit_safe : Safe (digit base (n := n)) Measure.Set.univ :=
  Safe.binary .natMod (Safe.binary .natDiv (Safe.var _) (place_safe base (Safe.var _))) (Safe.nat _)

theorem digit_apply (i : Shape.Index [n]) (word : Nat) :
    meaning (digit base) (digit_safe base) (i, word, ()) = Digits.get base word i.1.val := by
  unfold digit
  erw [binary_apply .natMod _ _ _ (Safe.binary .natDiv (Safe.var _) (place_safe base (Safe.var _))) (Safe.nat _),
    binary_apply .natDiv _ _ _ (Safe.var _) (place_safe base (Safe.var _)), place_apply base _ (Safe.var _)]
  simp only [var_apply, nat_apply, lookup]
  rfl

ch def replaceDigit (radix : ℕ) (word : ℕ) (power : ℕ) (next : ℕ) ⊢ ℕ :=
  word % power + power * (next + radix * (word / power / radix))

def write : Val [value, .index [n], .nat] .nat :=
  ch% word, key, item ⊢ replaceDigit base word (place base key) (codec.encode (some item))

theorem write_safe : Safe (write base codec (n := n)) Measure.Set.univ :=
  Safe.binary .natAdd (Safe.binary .natMod (Safe.var _) (place_safe base (Safe.var _)))
    (Safe.binary .natMul (place_safe base (Safe.var _))
      (Safe.binary .natAdd (one_safe codec.encodeSafe (Safe.inr (Safe.var _)))
        (Safe.binary .natMul (Safe.nat _) (Safe.binary .natDiv
          (Safe.binary .natDiv (Safe.var _) (place_safe base (Safe.var _))) (Safe.nat _)))))

theorem write_apply (i : Shape.Index [n]) (word : Nat) (v : (space value).Carrier) :
    meaning (write base codec) (write_safe base codec) (v, i, word, ()) =
      Digits.put base word i.1.val (meaning codec.encode codec.encodeSafe (.inr v, ())) := by
  have w : Safe (Val.var (context := [value, .index [n], .nat]) (.tail (.tail .head)))
      Measure.Set.univ := Safe.var _
  have p := place_safe base (n := n) (context := [value, .index [n], .nat])
    (i := .var (.tail .head)) (Safe.var _)
  have d := one_safe (context := [value, .index [n], .nat]) codec.encodeSafe
    (x := .inr (.var .head)) (Safe.inr (Safe.var _))
  have b := Safe.nat (region := Measure.Set.univ) (context := [value, .index [n], .nat]) base
  have hi := Safe.binary .natDiv (Safe.binary .natDiv w p) b
  have rest := Safe.binary .natAdd d (Safe.binary .natMul b hi)
  unfold write
  erw [binary_apply _ _ _ _ (Safe.binary .natMod w p) (Safe.binary .natMul p rest),
    binary_apply _ _ _ _ w p, binary_apply _ _ _ _ p rest,
    binary_apply _ _ _ _ d (Safe.binary .natMul b hi), binary_apply _ _ _ _ b hi,
    binary_apply _ _ _ _ (Safe.binary .natDiv w p) b, binary_apply _ _ _ _ w p,
    one_apply codec.encodeSafe (Safe.inr (Safe.var _)), inr_apply _ _ (Safe.var _),
    place_apply base _ (Safe.var _)]
  simp only [var_apply, nat_apply, lookup]
  rfl

end Packed

open Packed

def packedWith (n base : Nat) {value : Ty} (codec : Codec (.sum .unit value) .nat)
    (positive : 0 < base) (miss : meaning codec.decode codec.decodeSafe ((0 : Nat), ()) = .inl ())
    (fits : ∀ v, (show Nat from meaning codec.encode codec.encodeSafe (.inr v, ())) < base) :
    IndexedStore [n] value where
  Store := .nat
  empty := ch% 0
  read := ch% word, key ⊢ codec.decode (digit base word key)
  put := write base codec
  emptySafe := Safe.nat _
  readSafe := one_safe codec.decodeSafe (digit_safe base)
  putSafe := write_safe base codec
  readEmpty i := by
    erw [one_apply codec.decodeSafe (digit_safe base), digit_apply base, nat_apply]
    simpa only [Digits.get, Nat.zero_div, Nat.zero_mod] using miss
  readPut s i v j := by
    erw [one_apply codec.decodeSafe (digit_safe base),
      one_apply codec.decodeSafe (digit_safe base),
      digit_apply base, digit_apply base, write_apply base codec, Digits.get_put positive (fits v)]
    by_cases eq : j = i
    · erw [Shape.indexEqual_iff.mpr eq, ite_eq_left (congrArg (fun x : Shape.Index [n] => x.1.val) eq)]
      exact codec.roundtrip (.inr v)
    · have ne : j.1.val ≠ i.1.val := fun h => eq (Prod.ext (Fin.ext h) (@Subsingleton.elim Unit _ _ _))
      erw [Bool.eq_false_iff.mpr (mt Shape.indexEqual_iff.mp eq), ite_eq_right ne]
      rfl

theorem bit_fits (v : Bool) :
    (show Nat from meaning Codec.optionalBool.encode Codec.optionalBool.encodeSafe (.inr v, ())) < 4 := by
  rw [show meaning Codec.optionalBool.encode Codec.optionalBool.encodeSafe (.inr v, ()) = (cond v 2 1 : Nat)
    from Codec.OptionalBool.encode_bit v]
  cases v <;> decide

def packedBool (n : Nat) (_ : n ≤ 32) : IndexedStore [n] .bool :=
  packedWith n 4 Codec.optionalBool (by decide) (Codec.OptionalBool.decode_word 0) bit_fits

@[trust_claim] theorem packedBool_fits {n : Nat} (small : n ≤ 32) (i : Shape.Index [n])
    (v : Bool) (word : Nat) (fits : word < 4 ^ n) :
    (show Nat from meaning (packedBool n small).put (packedBool n small).putSafe (v, i, word, ())) < 2 ^ 64 := by
  erw [write_apply 4 Codec.optionalBool]
  exact Nat.lt_of_lt_of_le (Digits.put_lt (by decide) (bit_fits v) i.1.isLt fits)
    (Nat.pow_le_pow_right (n := 4) (by decide) small)

end RePPL.Ch.Data.IndexedStore
