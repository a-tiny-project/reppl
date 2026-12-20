module

public import RePPL.Ch.Data.Codec
public import RePPL.Ch.Meaning.Safe.Rules
import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.Codec

open Probability Syntax.Core Syntax.Type Meaning Meaning.Space.Types Meaning.Safe.Meaning
open Meaning.Safe.Values Meaning.Safe.Rules

namespace OptionalBool

def encode : Val [.sum .unit .bool] .nat :=
  ch% flag ⊢ match flag with
  | none => 0
  | some bit => if bit then 2 else 1

def decode : Val [.nat] (.sum .unit .bool) :=
  ch% digit ⊢ if digit == 0 then none else some (digit == 2)

theorem encode_safe : Safe encode Measure.Set.univ := by
  unfold encode
  safe

theorem decode_safe : Safe decode Measure.Set.univ := by
  unfold decode
  safe

theorem encode_empty :
    meaning encode encode_safe (.inl (), ()) = (0 : Nat) := by
  unfold encode
  erw [valueSumCases_apply _ _ _ _ (Safe.var _) (Safe.nat 0)
    (Safe.iteOn (Safe.var _) (Safe.nat 2) (Safe.nat 1)), Space.Operations.sumCases_apply, var_apply]
  exact nat_apply (context := [.unit, .sum .unit .bool]) 0 (Safe.nat 0) ((), .inl (), ())

theorem encode_bit (b : Bool) :
    meaning encode encode_safe (.inr b, ()) = (cond b 2 1 : Nat) := by
  unfold encode
  erw [valueSumCases_apply _ _ _ _ (Safe.var _) (Safe.nat 0)
    (Safe.iteOn (Safe.var _) (Safe.nat 2) (Safe.nat 1)),
    Space.Operations.sumCases_apply, var_apply]
  change meaning (.ite (.var .head) (.nat 2) (.nat 1) : Val [.bool, .sum .unit .bool] .nat)
    (Safe.iteOn (Safe.var _) (Safe.nat 2) (Safe.nat 1)) (b, .inr b, ()) = _
  erw [ite_apply _ _ _ _ (Safe.var _) (Safe.nat 2) (Safe.nat 1), var_apply, nat_apply, nat_apply]
  rfl

theorem decode_word (n : Nat) :
    meaning decode decode_safe (n, ()) = cond (n == 0) (.inl ()) (.inr (n == 2)) := by
  unfold decode
  erw [ite_apply _ _ _ _ (Safe.binary .natEq (Safe.var _) (Safe.nat 0)) (Safe.inl Safe.unit)
    (Safe.inr (Safe.binary .natEq (Safe.var _) (Safe.nat 2))),
    inl_apply _ _ Safe.unit, inr_apply _ _ (Safe.binary .natEq (Safe.var _) (Safe.nat 2)),
    binary_apply .natEq _ _ _ (Safe.var _) (Safe.nat 0),
    binary_apply .natEq _ _ _ (Safe.var _) (Safe.nat 2)]
  simp only [var_apply, nat_apply, unit_apply]
  rfl

theorem roundtrip (x : (space (.sum .unit .bool)).Carrier) :
    meaning decode decode_safe (meaning encode encode_safe (x, ()), ()) = x := by
  rw [decode_word]
  cases x with
  | inl u =>
    cases u
    rw [encode_empty]
    rfl
  | inr b =>
    rw [encode_bit]
    cases b <;> rfl

end OptionalBool

def optionalBool : Codec (.sum .unit .bool) .nat where
  encode := OptionalBool.encode
  decode := OptionalBool.decode
  encodeSafe := OptionalBool.encode_safe
  decodeSafe := OptionalBool.decode_safe
  roundtrip := OptionalBool.roundtrip

end RePPL.Ch.Data.Codec
