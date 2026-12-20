module

public import RePPL.Choir.Binary64.Polar
public import Init.Data.UInt.Lemmas
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Binary64.Word

open Polar

def fraction (word : UInt64) : Nat := word.toNat % 4503599627370496

def exponent (word : UInt64) : Nat := word.toNat / 4503599627370496 % 2048

def negative (word : UInt64) : Prop := 9223372036854775808 ≤ word.toNat

instance (word : UInt64) : Decidable (negative word) := inferInstanceAs (Decidable (_ ≤ _))

def significand (word : UInt64) : Int :=
  let magnitude := if exponent word = 0 then fraction word else 4503599627370496 + fraction word
  if negative word then -(magnitude : Int) else magnitude

def finiteExponent (word : UInt64) : Int :=
  if exponent word = 0 then -1074 else (exponent word : Int) - 1075

def meaning (word : UInt64) : Value :=
  if exponent word = 2047 then
    if fraction word = 0 then if negative word then .negativeInfinity else .positiveInfinity
    else .nan
  else .finite ((significand word : Rat) * power (finiteExponent word))

def signed (word : UInt64) : Int :=
  if word.toNat < 9223372036854775808 then word.toNat else (word.toNat : Int) - 18446744073709551616

def scaledMeaning (significandBits exponentBits : UInt64) : Value :=
  match meaning significandBits with
  | .finite value => .finite (value * power (signed exponentBits))
  | .positiveInfinity => .positiveInfinity
  | .negativeInfinity => .negativeInfinity
  | .nan => .nan

@[trust_claim] theorem signed_bounds (word : UInt64) :
    -9223372036854775808 ≤ signed word ∧ signed word < 9223372036854775808 := by
  have bounded := word.toNat_lt
  change word.toNat < 18446744073709551616 at bounded
  unfold signed
  split <;> omega

theorem fraction_lt (word : UInt64) : fraction word < 4503599627370496 := Nat.mod_lt _ (by decide)

theorem exponent_lt (word : UInt64) : exponent word < 2048 := Nat.mod_lt _ (by decide)

theorem significand_bound (word : UInt64) : (significand word).natAbs < 2 ^ 53 := by
  have small := fraction_lt word
  change (significand word).natAbs < 9007199254740992
  have absolute (magnitude : Nat) : (if negative word then -(magnitude : Int)
      else magnitude).natAbs = magnitude := by
    by_cases sign : negative word
    · rw [ite_eq_left sign, Int.natAbs_neg]
      rfl
    · rw [ite_eq_right sign]
      rfl
  dsimp only [significand]
  rw [absolute]
  split <;> omega

theorem finiteExponent_bounds (word : UInt64) (finite : exponent word ≠ 2047) :
    -1074 ≤ finiteExponent word ∧ finiteExponent word ≤ 971 := by
  have bounded := exponent_lt word
  unfold finiteExponent
  split <;> omega

theorem meaning_finite (word : UInt64) (finite : exponent word ≠ 2047) :
    meaning word = .finite ((significand word : Rat) * power (finiteExponent word)) := by
  simp only [meaning, finite, ↓reduceIte]

@[trust_claim] theorem finite_value {word : UInt64} {value : Rat}
    (decoded : meaning word = .finite value) : FiniteValue value := by
  by_cases finite : exponent word = 2047
  · simp only [meaning, finite, ↓reduceIte] at decoded
    split at decoded
    · split at decoded <;> cases decoded
    · cases decoded
  · rw [meaning_finite word finite] at decoded
    have equal := Value.finite.inj decoded
    rw [← equal]
    exact ⟨significand word, finiteExponent word, significand_bound word,
      (finiteExponent_bounds word finite).1, (finiteExponent_bounds word finite).2, rfl⟩

/-- Format-generic IEEE-754 bit decoding to `Polar.Value`. -/
def meaningOf (fmt : Format.IEEEFormat) (raw : Nat) : Value :=
  if fmt.exponentBits raw = fmt.maxBiasedExponent then
    if fmt.fractionBits raw = 0 then
      if fmt.negativeBit raw then .negativeInfinity else .positiveInfinity
    else .nan
  else .finite (fmt.finiteValueRat raw)

@[trust_claim] theorem meaningOf_finite_value (fmt : Format.IEEEFormat) {raw : Nat} {value : Rat}
    (decoded : meaningOf fmt raw = .finite value) : fmt.toFloatSpec.FiniteValue value := by
  by_cases finite : fmt.exponentBits raw = fmt.maxBiasedExponent
  · simp only [meaningOf, finite, ↓reduceIte] at decoded
    split at decoded
    · split at decoded <;> cases decoded
    · cases decoded
  · simp only [meaningOf, finite, ↓reduceIte] at decoded
    have equal := Value.finite.inj decoded
    rw [← equal]
    exact fmt.finiteValueRat_finite raw finite

/-- IEEE-754 binary32 (`UInt32`) word decoding. -/
def meaning32 (word : UInt32) : Value := meaningOf Format.IEEEFormat.binary32 word.toNat

/-- IEEE-754 binary16 (`UInt16`) word decoding. -/
def meaning16 (word : UInt16) : Value := meaningOf Format.IEEEFormat.binary16 word.toNat

@[trust_claim] theorem finite_value32 {word : UInt32} {value : Rat}
    (decoded : meaning32 word = .finite value) : Format.FloatSpec.binary32.FiniteValue value := by
  have h := meaningOf_finite_value Format.IEEEFormat.binary32 decoded
  rwa [Format.IEEEFormat.binary32_toFloatSpec] at h

@[trust_claim] theorem finite_value16 {word : UInt16} {value : Rat}
    (decoded : meaning16 word = .finite value) : Format.FloatSpec.binary16.FiniteValue value := by
  have h := meaningOf_finite_value Format.IEEEFormat.binary16 decoded
  rwa [Format.IEEEFormat.binary16_toFloatSpec] at h

@[trust_claim] theorem meaning_eq_meaningOf_binary64 (word : UInt64) :
    meaning word = meaningOf Format.IEEEFormat.binary64 word.toNat := by
  have hlt : word.toNat < 2 ^ (1 + Format.IEEEFormat.binary64.expBits + Format.IEEEFormat.binary64.fracBits) :=
    word.toNat_lt
  have hmod : word.toNat % (2 ^ (1 + Format.IEEEFormat.binary64.expBits + Format.IEEEFormat.binary64.fracBits)) =
      word.toNat := Nat.mod_eq_of_lt hlt
  have hFrac : Format.IEEEFormat.binary64.fractionBits word.toNat = fraction word := rfl
  have hExp : Format.IEEEFormat.binary64.exponentBits word.toNat = exponent word := rfl
  have hNeg : Format.IEEEFormat.binary64.negativeBit word.toNat ↔ negative word := by
    unfold Format.IEEEFormat.negativeBit negative
    rw [hmod]
    rfl
  have hSig : Format.IEEEFormat.binary64.significand word.toNat = significand word := by
    unfold Format.IEEEFormat.significand significand
    rw [hExp, hFrac]
    by_cases hn : negative word
    · rw [ite_eq_left (hNeg.mpr hn), ite_eq_left hn]; rfl
    · rw [ite_eq_right (fun h => hn (hNeg.mp h)), ite_eq_right hn]; rfl
  have hFinExp : Format.IEEEFormat.binary64.finiteExponent word.toNat = finiteExponent word := by
    unfold Format.IEEEFormat.finiteExponent finiteExponent
    rw [hExp]
    split
    · rfl
    · unfold Format.IEEEFormat.bias Format.IEEEFormat.binary64
      dsimp only
      omega
  unfold meaning meaningOf Format.IEEEFormat.finiteValueRat
  rw [hExp, hFrac, hSig, hFinExp]
  change (if exponent word = 2047 then
      if fraction word = 0 then if negative word then Value.negativeInfinity else Value.positiveInfinity
      else Value.nan
    else Value.finite ((significand word : Rat) * power (finiteExponent word))) =
    if exponent word = 2047 then
      if fraction word = 0 then
        if Format.IEEEFormat.binary64.negativeBit word.toNat then Value.negativeInfinity
        else Value.positiveInfinity
      else Value.nan
    else Value.finite ((significand word : Rat) * power (finiteExponent word))
  by_cases hn : negative word
  · simp [hNeg.mpr hn, hn]
  · simp [show ¬ Format.IEEEFormat.binary64.negativeBit word.toNat from fun h => hn (hNeg.mp h), hn]

end RePPL.Choir.Binary64.Word

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
