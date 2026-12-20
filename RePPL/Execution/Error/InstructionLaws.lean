module

public import RePPL.Execution.ProfileSemantics
public import RePPL.Execution.Primitive
public import Init.Data.BitVec.Lemmas
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.InstructionLaws

open RePPL.Choir.Binary64

theorem signed_eq_toInt (word : UInt64) : Word.signed word = word.toBitVec.toInt := by
  rw [BitVec.toInt_eq_toNat_cond]
  change Word.signed word =
    if 2 * word.toNat < 18446744073709551616 then (word.toNat : Int)
    else (word.toNat : Int) - 18446744073709551616
  unfold Word.signed
  split <;> split <;> omega

def BitcastLaw (input output : UInt64) : Prop := output = input

theorem BitcastLaw.meaning {input output : UInt64} (law : BitcastLaw input output) :
    Word.meaning output = Word.meaning input :=
  congrArg Word.meaning law

def SignedLiteralLaw (literal : Int) (output : UInt64) : Prop :=
  output.toBitVec = BitVec.ofInt 64 literal

theorem SignedLiteralLaw.value {literal : Int} {output : UInt64}
    (law : SignedLiteralLaw literal output) : Word.signed output = literal.bmod (2 ^ 64) := by
  rw [signed_eq_toInt, law, BitVec.toInt_ofInt]

theorem SignedLiteralLaw.exact {literal : Int} {output : UInt64}
    (law : SignedLiteralLaw literal output) (lower : -9223372036854775808 ≤ literal)
    (upper : literal < 9223372036854775808) : Word.signed output = literal := by
  rw [signed_eq_toInt, law]
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · exact lower
  · exact upper

def ShiftLeftLaw (input : UInt64) (count : Nat) (output : UInt64) : Prop :=
  count < 64 ∧ output.toBitVec = input.toBitVec <<< count

def ShiftRightLaw (input : UInt64) (count : Nat) (output : UInt64) : Prop :=
  count < 64 ∧ output.toBitVec = input.toBitVec >>> count

theorem ShiftLeftLaw.value {input output : UInt64} {count : Nat}
    (law : ShiftLeftLaw input count output) :
    output.toNat = (input.toNat * 2 ^ count) % 2 ^ 64 := by
  rw [← UInt64.toNat_toBitVec output, law.2, BitVec.toNat_shiftLeft, UInt64.toNat_toBitVec,
    Nat.shiftLeft_eq]

theorem ShiftRightLaw.value {input output : UInt64} {count : Nat}
    (law : ShiftRightLaw input count output) : output.toNat = input.toNat / 2 ^ count := by
  rw [← UInt64.toNat_toBitVec output, law.2, BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec,
    Nat.shiftRight_eq_div_pow]

def MaskAndLaw (input mask output : UInt64) : Prop :=
  output.toBitVec = input.toBitVec &&& mask.toBitVec

def MaskOrLaw (input mask output : UInt64) : Prop :=
  output.toBitVec = input.toBitVec ||| mask.toBitVec

theorem MaskAndLaw.value {input mask output : UInt64} (law : MaskAndLaw input mask output) :
    output.toNat = input.toNat &&& mask.toNat := by
  rw [← UInt64.toNat_toBitVec output, law, BitVec.toNat_and, UInt64.toNat_toBitVec,
    UInt64.toNat_toBitVec]

theorem MaskOrLaw.value {input mask output : UInt64} (law : MaskOrLaw input mask output) :
    output.toNat = input.toNat ||| mask.toNat := by
  rw [← UInt64.toNat_toBitVec output, law, BitVec.toNat_or, UInt64.toNat_toBitVec,
    UInt64.toNat_toBitVec]

def AddLaw (left right output : UInt64) : Prop := output = left + right

def SubLaw (left right output : UInt64) : Prop := output = left - right

def MulLaw (left right output : UInt64) : Prop := output = left * right

theorem AddLaw.modular {left right output : UInt64} (law : AddLaw left right output) :
    output.toNat = (left.toNat + right.toNat) % 2 ^ 64 := by
  rw [law, UInt64.toNat_add]

theorem SubLaw.modular {left right output : UInt64} (law : SubLaw left right output) :
    output.toNat = (2 ^ 64 - right.toNat + left.toNat) % 2 ^ 64 := by
  rw [law, UInt64.toNat_sub]

theorem MulLaw.modular {left right output : UInt64} (law : MulLaw left right output) :
    output.toNat = (left.toNat * right.toNat) % 2 ^ 64 := by
  rw [law, UInt64.toNat_mul]

theorem AddLaw.unsigned_exact {left right output : UInt64} (law : AddLaw left right output)
    (fits : left.toNat + right.toNat < 2 ^ 64) : output.toNat = left.toNat + right.toNat := by
  rw [law.modular, Nat.mod_eq_of_lt fits]

theorem SubLaw.unsigned_exact {left right output : UInt64} (law : SubLaw left right output)
    (ordered : right.toNat ≤ left.toNat) : output.toNat = left.toNat - right.toNat := by
  rw [law]
  exact UInt64.toNat_sub_of_le left right ((UInt64.le_iff_toNat_le).mpr ordered)

theorem MulLaw.unsigned_exact {left right output : UInt64} (law : MulLaw left right output)
    (fits : left.toNat * right.toNat < 2 ^ 64) : output.toNat = left.toNat * right.toNat := by
  rw [law.modular, Nat.mod_eq_of_lt fits]

@[trust_claim] theorem AddLaw.signed_exact {left right output : UInt64}
    (law : AddLaw left right output) (fits : ¬ left.toBitVec.saddOverflow right.toBitVec) :
    Word.signed output = Word.signed left + Word.signed right := by
  rw [law, signed_eq_toInt, UInt64.toBitVec_add, BitVec.toInt_add_of_not_saddOverflow fits,
    ← signed_eq_toInt left, ← signed_eq_toInt right]

@[trust_claim] theorem SubLaw.signed_exact {left right output : UInt64}
    (law : SubLaw left right output) (fits : ¬ left.toBitVec.ssubOverflow right.toBitVec) :
    Word.signed output = Word.signed left - Word.signed right := by
  rw [law, signed_eq_toInt, UInt64.toBitVec_sub, BitVec.toInt_sub_of_not_ssubOverflow fits,
    ← signed_eq_toInt left, ← signed_eq_toInt right]

@[trust_claim] theorem MulLaw.signed_exact {left right output : UInt64}
    (law : MulLaw left right output) (fits : ¬ left.toBitVec.smulOverflow right.toBitVec) :
    Word.signed output = Word.signed left * Word.signed right := by
  rw [law, signed_eq_toInt, UInt64.toBitVec_mul, BitVec.toInt_mul_of_not_smulOverflow fits,
    ← signed_eq_toInt left, ← signed_eq_toInt right]

def UnsignedLessLaw (left right : UInt64) (output : Bool) : Prop :=
  output = decide (left.toNat < right.toNat)

def SignedLessLaw (left right : UInt64) (output : Bool) : Prop :=
  output = decide (Word.signed left < Word.signed right)

theorem UnsignedLessLaw.correct {left right : UInt64} {output : Bool}
    (law : UnsignedLessLaw left right output) : output = true ↔ left.toNat < right.toNat := by
  rw [law]
  exact decide_eq_true_iff

theorem SignedLessLaw.correct {left right : UInt64} {output : Bool}
    (law : SignedLessLaw left right output) :
    output = true ↔ Word.signed left < Word.signed right := by
  rw [law]
  exact decide_eq_true_iff

def SelectLaw (condition : Bool) (yes no output : UInt64) : Prop :=
  output = if condition then yes else no

theorem SelectLaw.yes {yes no output : UInt64} (law : SelectLaw true yes no output) :
    output = yes :=
  law

theorem SelectLaw.no {yes no output : UInt64} (law : SelectLaw false yes no output) : output = no :=
  law

def LinearWeightLaw (input : UInt64) (output : Storage.WideWeight) : Prop :=
  output.significandBits = input ∧ output.exponentBits = 0

@[trust_claim] theorem LinearWeightLaw.meaning {input : UInt64} {output : Storage.WideWeight}
    (law : LinearWeightLaw input output) : output.meaning = Word.meaning input := by
  unfold Storage.WideWeight.meaning Word.scaledMeaning
  rw [law.1, law.2]
  cases Word.meaning input <;> simp [Word.signed, Format.power]

end RePPL.Execution.Error.InstructionLaws
