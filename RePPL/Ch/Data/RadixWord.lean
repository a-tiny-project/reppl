module

public import RePPL.Ch.Data.RadixView
import RePPL.Ch.Surface
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.RadixKey

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning
open RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Safe.Rules
open Probability Probability.QuasiBorel

variable {ctx : Ctx}

def wordBits (width offset : Nat) (key : Nat) : List Bool :=
  (Shape.enumerate [width]).map fun i => key.testBit (offset + i.1.val)

abbrev WordContext (width : Nat) (ctx : Ctx) :=
  Ty.list .bool :: .index [width] :: .nat :: ctx

@[reducible] def factor (width : Nat) (shift : Nat → Nat) : Val (WordContext width ctx) .nat :=
  let powers (i : Fin width) := 2 ^ shift i.val
  ch% position, bits ⊢ (powers : ℕ^[width])[position]

@[reducible] def power (width offset : Nat) : Val (WordContext width ctx) .nat :=
  let low := factor (ctx := ctx) width (fun i => min 32 (offset + i))
  let high := factor (ctx := ctx) width (fun i => offset + i - 32)
  ch% low * high

private theorem factor_safe (width : Nat) (shift : Nat → Nat) :
    Safe (factor (ctx := ctx) width shift) Measure.Set.univ :=
  Safe.tensorIndex (Safe.literal _ _) (Safe.var _)

private theorem power_safe (width offset : Nat) :
    Safe (power (ctx := ctx) width offset) Measure.Set.univ :=
  Safe.binary _ (factor_safe _ _) (factor_safe _ _)

private theorem power_apply (width offset : Nat) (i : Shape.Index [width]) (k : Nat)
    (rest : (space (.list .bool)).Carrier) (input : (environment ctx).Carrier) :
    meaning (power width offset) (power_safe width offset) (rest, i, k, input) =
      (2 ^ (offset + i.1.val) : Nat) := by
  rw [binary_apply _ _ _ (power_safe width offset) (factor_safe _ _) (factor_safe _ _),
    tensorIndex_apply _ _ (factor_safe (ctx := ctx) width (fun i => min 32 (offset + i)))
      (Safe.literal _ _) (Safe.var _),
    tensorIndex_apply _ _ (factor_safe (ctx := ctx) width (fun i => offset + i - 32))
      (Safe.literal _ _) (Safe.var _),
    literal_apply, literal_apply, var_apply]
  change 2 ^ min 32 (offset + i.1.val) * 2 ^ (offset + i.1.val - 32) =
    (2 ^ (offset + i.1.val) : Nat)
  rw [← Nat.pow_add]
  congr 1
  omega

@[reducible] def wordStep (width offset : Nat) : Val (WordContext width ctx) (.list .bool) :=
  ch% key, position, bits ⊢ (key / power width offset % 2 == 1) :: bits

def wordEncoding (width offset : Nat) : KeyEncoding .nat where
  encode k :=
    ch%
      let word := k
      foldr (fun position bits => wordStep width offset) [] (range width)

private theorem wordStep_safe (width offset : Nat) :
    Safe (wordStep (ctx := ctx) width offset) Measure.Set.univ :=
  Safe.listCons
    (Safe.binary _ (Safe.binary _ (Safe.binary _ (Safe.var _)
      (power_safe _ _)) (Safe.literal _ _)) (Safe.literal _ _))
    (Safe.var _)

private theorem wordStep_apply (width offset : Nat)
    (i : Shape.Index [width]) (k : Nat) (rest : (space (.list .bool)).Carrier)
    (input : (environment ctx).Carrier) :
    FirstOrder.List.decode (meaning (wordStep width offset) (wordStep_safe width offset)
      (rest, i, k, input)) =
      k.testBit (offset + i.1.val) :: FirstOrder.List.decode rest := by
  have p := power_safe (ctx := ctx) width offset
  have d : Safe (Phrase.binary .natDiv (.var (.tail (.tail .head)))
      (power (ctx := ctx) width offset)) Measure.Set.univ := Safe.binary _ (Safe.var _) p
  have m := Safe.binary .natMod d (Safe.literal .nat 2)
  have b := Safe.binary .natEq m (Safe.literal .nat 1)
  rw [listCons_apply _ _ (wordStep_safe width offset) b (Safe.var _), FirstOrder.List.decode_encode,
    binary_apply _ _ _ b m (Safe.literal _ _), binary_apply _ _ _ m d (Safe.literal _ _),
    binary_apply _ _ _ d (Safe.var _) p]
  rw [power_apply, var_apply, var_apply, nat_apply, nat_apply, Nat.testBit_eq_decide_div_mod_eq]
  rfl

@[trust_claim] theorem wordEncoding_ready (width offset : Nat) :
    (wordEncoding width offset).Ready (wordBits width offset) where
  safe kS := Safe.app (Safe.lam (Safe.listFold
    (Safe.lam (Safe.lam (wordStep_safe _ _))) Safe.listNil (Safe.nullary _))) kS
  apply {ctx} k kS s input := by
    have body := wordStep_safe (ctx := ctx) width offset
    have step := Safe.lam (Safe.lam body)
    have fold := Safe.listFold step Safe.listNil (Safe.nullary (.positions [width]))
    change Safe (Phrase.app (.lam (.listFold (.lam (.lam (wordStep width offset))) .listNil
      (.nullary (.positions [width])))) k) Measure.Set.univ at s
    change FirstOrder.List.decode (meaning _ s input) = _
    rw [app_apply _ _ s (Safe.lam fold) kS, lam_apply _ (Safe.lam fold) fold,
      listFold_apply _ _ _ fold step Safe.listNil (Safe.nullary _), listNil_apply, nullary_apply]
    have positions : FirstOrder.List.decode
        (Space.Operations.nullaryValue (.positions [width])) = Shape.enumerate [width] :=
      FirstOrder.List.decode_encode _
    rw [positions, wordBits]
    generalize Shape.enumerate [width] = indices
    induction indices with
    | nil => rw [List.foldr_nil, FirstOrder.List.decode_encode, List.map_nil]
    | cons i indices ih =>
      rw [List.foldr_cons, lam_apply _ step (Safe.lam body), lam_apply _ (Safe.lam body) body,
        wordStep_apply, ih, List.map_cons]

@[trust_claim] theorem wordEncoding_sound (width : Nat) :
    (wordEncoding width 0).SoundOn (fun (k : Nat) => k < 2 ^ width) (wordBits width 0) where
  toReady := wordEncoding_ready width 0
  injective (a b : Nat) ha hb same := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < width
    · unfold wordBits at same
      have h := List.map_inj_left.mp same (⟨i, hi⟩, ()) (Shape.mem_enumerate _ _)
      simpa only [Nat.zero_add] using h
    · have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha pow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb pow)]

end RePPL.Ch.Data.RadixKey
