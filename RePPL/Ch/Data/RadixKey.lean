module

public import RePPL.Ch.Data.RadixMap
public import RePPL.Ch.Syntax.Shape
import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Verified Bit-Path Key Encodings for `RadixMap`

Composable, injective pure `Val` encodings from Church key types into `List 𝔹`
bit-paths:
- `bitsEncoding`, `unitEncoding`, `boolEncoding` (unconditionally injective),
- `natEncoding width` and `nat64Encoding` (bijective base-2 stopping as soon as the
  quotient reaches `0`, injective on `{k | k < 2 ^ width}`),
- `indexEncoding n` (injective on all `Fin n`),
- `sumEncoding`, `productEncoding`, and `listEncoding` (prefix-free self-delimiting
  combinators preserving unconditional injectivity across arbitrary products, sums,
  and variable-length lists such as n-gram contexts `List (Fin [V])`).
-/

namespace RePPL.Ch.Data.RadixKey

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning
open RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Safe.Rules
open RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Data.RadixMap (lookup_head lookup_tail)
open Probability Probability.QuasiBorel

/-- A pure Church key encoder mapping values of `key` to `List 𝔹` bit-paths. -/
structure KeyEncoding (key : Ty) where
  encode : {context : Ctx} → Val context key → Val context (.list .bool)

namespace KeyEncoding

/-- Safety and carrier evaluation specification for a key encoding. -/
structure Ready {key : Ty} (enc : KeyEncoding key)
    (toBits : (space key).Carrier → List Bool) : Prop where
  safe : ∀ {context : Ctx} {v : Val context key},
    Safe v Measure.Set.univ → Safe (enc.encode v) Measure.Set.univ
  apply : ∀ {context : Ctx} (v : Val context key) (vS : Safe v Measure.Set.univ)
    (s : Safe (enc.encode v) Measure.Set.univ) (input : (environment context).Carrier),
    FirstOrder.List.decode (meaning (enc.encode v) s input) = toBits (meaning v vS input)

/-- Soundness of a key encoding on a carrier subset `domain`: `Ready` for a host map
`toBits` that is injective on `domain`. -/
structure SoundOn {key : Ty} (enc : KeyEncoding key)
    (domain : (space key).Carrier → Prop)
    (toBits : (space key).Carrier → List Bool) : Prop extends enc.Ready toBits where
  injective : ∀ a b, domain a → domain b → toBits a = toBits b → a = b

/-- Unconditional soundness across all points of `(space key).Carrier`. -/
abbrev Sound {key : Ty} (enc : KeyEncoding key)
    (toBits : (space key).Carrier → List Bool) : Prop :=
  enc.SoundOn (fun _ => True) toBits

end KeyEncoding

/-! ### Identity, Unit, and Bool Encodings -/

@[reducible] def bitsEncoding : KeyEncoding (.list .bool) where
  encode v := v

@[trust_claim] theorem bitsEncoding_sound :
    bitsEncoding.Sound FirstOrder.List.decode where
  safe vS := vS
  apply _ _ _ _ := rfl
  injective a b _ _ h := by
    have encEq := congrArg (FirstOrder.List.encode (element := .bool)) h
    rwa [FirstOrder.List.encode_decode, FirstOrder.List.encode_decode] at encEq

@[reducible] def unitEncoding : KeyEncoding .unit where
  encode _ := ch% []

@[trust_claim] theorem unitEncoding_sound :
    unitEncoding.Sound (fun _ => []) where
  safe _ := Safe.listNil
  apply _ _ s input := by
    rw [listNil_apply s input, FirstOrder.List.decode_encode]
  injective a b _ _ _ := by
    cases a
    cases b
    rfl

@[reducible] def boolEncoding : KeyEncoding .bool where
  encode b := ch% [b]

@[trust_claim] theorem boolEncoding_sound :
    boolEncoding.Sound (fun b => [b]) where
  safe bS := Safe.listCons bS Safe.listNil
  apply b bS s input := by
    rw [listCons_apply _ _ s bS Safe.listNil input, listNil_apply,
      FirstOrder.List.decode_encode, FirstOrder.List.decode_encode]
  injective _ _ _ _ h := List.cons.inj h |>.1

/-! ### Bijective Base-2 Natural & Finite-Index Encodings -/

/-- One step of bijective base-2 extraction: leaves `0` unchanged and otherwise maps
`n > 0` to `((n - 1) / 2, ((n - 1) % 2 == 1) :: bits)`. -/
def natStepHost (state : Nat × List Bool) : Nat × List Bool :=
  if state.1 == 0 then state
  else ((state.1 - 1) / 2, ((state.1 - 1) % 2 == 1) :: state.2)

/-- Iterate `natStepHost` `w` times from `(k, [])`. -/
def encodeNatIter : Nat → Nat × List Bool → Nat × List Bool
  | 0, state => state
  | w + 1, state => natStepHost (encodeNatIter w state)

def encodeNatHost (width : Nat) (k : Nat) : List Bool :=
  (encodeNatIter width (k, [])).2

/-- Left inverse of bijective base-2 bit lists. -/
def decodeBijective : List Bool → Nat
  | [] => 0
  | bit :: rest => (if bit then 2 else 1) * 2 ^ rest.length + decodeBijective rest

private theorem natStepHost_invariant (state : Nat × List Bool) :
    let next := natStepHost state
    next.1 * 2 ^ next.2.length + decodeBijective next.2 =
      state.1 * 2 ^ state.2.length + decodeBijective state.2 := by
  rcases state with ⟨n, bits⟩
  cases n with
  | zero => rfl
  | succ m =>
      change (m / 2) * 2 ^ (((m % 2 == 1) :: bits).length) +
          decodeBijective ((m % 2 == 1) :: bits) =
        (m + 1) * 2 ^ bits.length + decodeBijective bits
      rw [List.length_cons, decodeBijective, Nat.pow_succ]
      have digitVal : (if (m % 2 == 1) then 2 else 1) = m % 2 + 1 := by
        rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
        · rw [h0]
          rfl
        · rw [h1]
          rfl
      rw [digitVal]
      have mEq : m / 2 * 2 + (m % 2 + 1) = m + 1 := by omega
      have stepMul : m / 2 * (2 ^ bits.length * 2) = (m / 2 * 2) * 2 ^ bits.length := by
        rw [← Nat.mul_assoc, Nat.mul_right_comm]
      rw [stepMul, ← Nat.add_assoc, ← Nat.add_mul, mEq]

private theorem encodeNatIter_invariant :
    ∀ (w : Nat) (state : Nat × List Bool),
      let out := encodeNatIter w state
      out.1 * 2 ^ out.2.length + decodeBijective out.2 =
        state.1 * 2 ^ state.2.length + decodeBijective state.2
  | 0, _ => rfl
  | w + 1, state =>
      (natStepHost_invariant (encodeNatIter w state)).trans (encodeNatIter_invariant w state)

private theorem encodeNatIter_fst_bound :
    ∀ (w : Nat) (state : Nat × List Bool),
      (encodeNatIter w state).1 ≤ state.1 / 2 ^ w
  | 0, state => by simp [encodeNatIter]
  | w + 1, state => by
      dsimp only [encodeNatIter]
      have ih := encodeNatIter_fst_bound w state
      rcases h : encodeNatIter w state with ⟨m, bs⟩
      rw [h] at ih
      cases m with
      | zero =>
          change 0 ≤ _
          exact Nat.zero_le _
      | succ k =>
          change k / 2 ≤ state.1 / 2 ^ (w + 1)
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
          exact Nat.le_trans (Nat.div_le_div_right (Nat.le_succ k)) (Nat.div_le_div_right ih)

private theorem encodeNatIter_fst_zero (width k : Nat) (fits : k < 2 ^ width) :
    (encodeNatIter width (k, [])).1 = 0 := by
  have le := encodeNatIter_fst_bound width (k, [])
  rw [Nat.div_eq_of_lt fits] at le
  exact Nat.eq_zero_of_le_zero le

@[trust_claim] theorem decodeBijective_encodeNatHost (width k : Nat) (fits : k < 2 ^ width) :
    decodeBijective (encodeNatHost width k) = k := by
  have inv := encodeNatIter_invariant width (k, [])
  dsimp only at inv
  rw [encodeNatIter_fst_zero width k fits, Nat.zero_mul, Nat.zero_add,
    List.length_nil, Nat.pow_zero, Nat.mul_one, decodeBijective, Nat.add_zero] at inv
  exact inv

def natStepVal {context : Ctx} {elem : Ty} :
    Val (.product .nat (.list .bool) :: elem :: context) (.product .nat (.list .bool)) :=
  ch% position, state ⊢
    if state.1 == 0 then state
    else ((state.1 - 1) / 2, ((state.1 - 1) % 2 == 1) :: state.2)

/-- Pure Church bijective base-2 key encoding over `positions [width]`. -/
@[reducible] def natEncoding (width : Nat) : KeyEncoding .nat where
  encode k :=
    ch% (foldr (fun position state => natStepVal) (k, []) (range width)).2

/-- Default 65-step bijective base-2 encoding covering all 64-bit naturals (`k ≤ 2 ^ 64`). -/
@[reducible] def nat64Encoding : KeyEncoding .nat := natEncoding 65

private theorem natStepVal_safe {context : Ctx} {elem : Ty} :
    Safe (natStepVal (context := context) (elem := elem)) Measure.Set.univ :=
  Safe.ite (Safe.binary _ (Safe.projectFirst (Safe.var _)) (Safe.literal _ _))
    (Safe.var _)
    (Safe.pair
      (Safe.binary _ (Safe.binary _ (Safe.projectFirst (Safe.var _)) (Safe.literal _ _))
        (Safe.literal _ _))
      (Safe.listCons
        (Safe.binary _
          (Safe.binary _ (Safe.binary _ (Safe.projectFirst (Safe.var _)) (Safe.literal _ _))
            (Safe.literal _ _))
          (Safe.literal _ _))
        (Safe.projectSecond (Safe.var _))))

private theorem natStepVal_apply {context : Ctx} {elem : Ty}
    (safe : Safe (natStepVal (context := context) (elem := elem)) Measure.Set.univ)
    (state : (space (.product .nat (.list .bool))).Carrier)
    (item : (space elem).Carrier) (input : (environment context).Carrier) :
    meaning natStepVal safe (state, item, input) =
      let next := natStepHost (state.1, FirstOrder.List.decode state.2)
      (next.1, FirstOrder.List.encode (element := .bool) next.2) := by
  let sCtx := .product .nat (.list .bool) :: elem :: context
  have remS : Safe (Phrase.projectFirst (.var .head) : Val sCtx .nat) Measure.Set.univ :=
    Safe.projectFirst (Safe.var _)
  have predS : Safe (Phrase.binary .natSub (.projectFirst (.var .head)) (.nat 1) : Val sCtx .nat)
      Measure.Set.univ :=
    Safe.binary _ remS (Safe.literal _ _)
  have condS : Safe (Phrase.binary .natEq (.projectFirst (.var .head)) (.nat 0) : Val sCtx .bool)
      Measure.Set.univ :=
    Safe.binary _ remS (Safe.literal _ _)
  have divS : Safe
      (Phrase.binary .natDiv (.binary .natSub (.projectFirst (.var .head)) (.nat 1)) (.nat 2) :
        Val sCtx .nat)
      Measure.Set.univ :=
    Safe.binary _ predS (Safe.literal _ _)
  have modS : Safe
      (Phrase.binary .natMod (.binary .natSub (.projectFirst (.var .head)) (.nat 1)) (.nat 2) :
        Val sCtx .nat)
      Measure.Set.univ :=
    Safe.binary _ predS (Safe.literal _ _)
  have bitS : Safe
      (Phrase.binary .natEq
        (.binary .natMod (.binary .natSub (.projectFirst (.var .head)) (.nat 1)) (.nat 2))
        (.nat 1) : Val sCtx .bool)
      Measure.Set.univ :=
    Safe.binary _ modS (Safe.literal _ _)
  have consS : Safe
      (Phrase.listCons
        (.binary .natEq
          (.binary .natMod (.binary .natSub (.projectFirst (.var .head)) (.nat 1)) (.nat 2))
          (.nat 1))
        (.projectSecond (.var .head)) : Val sCtx (.list .bool))
      Measure.Set.univ :=
    Safe.listCons bitS (Safe.projectSecond (Safe.var _))
  have pairS := Safe.pair divS consS
  refine (ite_apply _ _ _ safe condS (Safe.var _) pairS (state, item, input)).trans ?_
  rw [binary_apply _ _ _ condS remS (Safe.literal _ _),
    projectFirst_apply _ remS (Safe.var _), var_apply, nat_apply]
  let nVal : Nat := state.1
  change cond (Nat.beq nVal 0) _ _ = _
  unfold natStepHost
  have beqEq : (nVal == 0) = Nat.beq nVal 0 := rfl
  change _ =
    (let next := if (nVal == 0) then (nVal, FirstOrder.List.decode state.2)
      else ((nVal - 1) / 2, ((nVal - 1) % 2 == 1) :: FirstOrder.List.decode state.2)
     (next.1, FirstOrder.List.encode (element := .bool) next.2))
  rw [beqEq]
  cases Nat.beq nVal 0
  · dsimp only [Bool.cond_false]
    rw [pair_apply _ _ pairS divS consS,
      binary_apply _ _ _ divS predS (Safe.literal _ _),
      binary_apply _ _ _ predS remS (Safe.literal _ _),
      listCons_apply _ _ consS bitS (Safe.projectSecond (Safe.var _)),
      binary_apply _ _ _ bitS modS (Safe.literal _ _),
      binary_apply _ _ _ modS predS (Safe.literal _ _),
      binary_apply _ _ _ predS remS (Safe.literal _ _),
      projectFirst_apply _ remS (Safe.var _),
      projectSecond_apply _ _ (Safe.var _),
      var_apply, nat_apply, nat_apply]
    rfl
  · dsimp only [Bool.cond_true]
    exact Prod.ext rfl (FirstOrder.List.encode_decode state.2).symm

@[trust_claim] theorem natEncoding_ready (width : Nat) :
    (natEncoding width).Ready (encodeNatHost width) where
  safe kS :=
    Safe.projectSecond
      (Safe.listFold (Safe.lam (Safe.lam natStepVal_safe))
        (Safe.pair kS Safe.listNil)
        (Safe.nullary _))
  apply {ctx} k kS s input := by
    have foldS := Safe.listFold (Safe.lam (Safe.lam natStepVal_safe))
      (Safe.pair kS Safe.listNil) (Safe.nullary (.positions [width]))
    rw [projectSecond_apply _ s foldS,
      listFold_apply _ _ _ foldS (Safe.lam (Safe.lam natStepVal_safe))
        (Safe.pair kS Safe.listNil) (Safe.nullary _),
      pair_apply _ _ (Safe.pair kS Safe.listNil) kS Safe.listNil,
      listNil_apply, nullary_apply]
    have posDec : FirstOrder.List.decode
        (Space.Operations.nullaryValue (.positions [width])) = Shape.enumerate [width] :=
      FirstOrder.List.decode_encode _
    rw [posDec]
    have lenEq : (Shape.enumerate [width]).length = width := by
      rw [Shape.length_enumerate]
      exact Nat.mul_one width
    suffices ∀ (items : List (Shape.Index [width])),
        List.foldr
            (fun head rest =>
              (((meaning (Phrase.lam (Phrase.lam
                    (natStepVal (context := ctx) (elem := .index [width]))))
                  (Safe.lam (Safe.lam natStepVal_safe))).apply input).apply head).apply rest)
            (meaning k kS input, FirstOrder.List.encode (element := .bool) []) items =
          let out := encodeNatIter items.length (meaning k kS input, [])
          (out.1, FirstOrder.List.encode (element := .bool) out.2) by
      rw [this (Shape.enumerate [width]), lenEq, FirstOrder.List.decode_encode]
      rfl
    intro items
    induction items with
    | nil => rfl
    | cons head rest ih =>
        rw [List.foldr_cons, ih,
          lam_apply _ (Safe.lam (Safe.lam natStepVal_safe)) (Safe.lam natStepVal_safe),
          lam_apply _ (Safe.lam natStepVal_safe) natStepVal_safe,
          natStepVal_apply, FirstOrder.List.decode_encode, List.length_cons]
        rfl

@[trust_claim] theorem natEncoding_soundOn (width : Nat) :
    (natEncoding width).SoundOn (fun (k : Nat) => k < 2 ^ width) (encodeNatHost width) where
  toReady := natEncoding_ready width
  injective (a : Nat) (b : Nat) ha hb eq := by
    have decEq := congrArg decodeBijective eq
    rwa [decodeBijective_encodeNatHost width a ha, decodeBijective_encodeNatHost width b hb]
      at decEq

/-- Minimal bit-width `w` satisfying `n < 2 ^ w`. -/
def bitWidth : Nat → Nat
  | 0 => 1
  | n + 1 =>
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
      bitWidth ((n + 1) / 2) + 1

private theorem lt_two_pow_bitWidth (n : Nat) : n < 2 ^ bitWidth n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      rw [bitWidth]
      decide
    | succ m =>
      have halfLt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have step := ih ((m + 1) / 2) halfLt
      rw [bitWidth, Nat.pow_succ]
      omega

def indexNat {context : Ctx} {n : Nat} (idx : Val context (.index [n])) : Val context .nat :=
  let values (i : Fin n) := i.val
  ch% (values : ℕ^[n])[idx]

@[trust_claim, safe_rule] theorem indexNat_safe {ctx : Ctx} {n : Nat}
    {idx : Val ctx (.index [n])} (i : Safe idx Measure.Set.univ) :
    Safe (indexNat idx) Measure.Set.univ :=
  Safe.tensorIndex (Safe.literal _ _) i

@[trust_claim] theorem indexNat_apply {ctx : Ctx} {n : Nat}
    (idx : Val ctx (.index [n])) (i : Safe idx Measure.Set.univ)
    (s : Safe (indexNat idx) Measure.Set.univ) (input : (environment ctx).Carrier) :
    meaning (indexNat idx) s input = (meaning idx i input).1.val := by
  unfold indexNat at s ⊢
  rw [tensorIndex_apply _ idx s (Safe.literal _ _) i, literal_apply]
  rfl

/-- Unconditionally sound key encoding for finite indices `Fin [n]`. -/
@[reducible] def indexEncoding (n : Nat) : KeyEncoding (.index [n]) where
  encode idx := (natEncoding (bitWidth n)).encode (indexNat idx)

@[trust_claim] theorem indexEncoding_sound (n : Nat) :
    (indexEncoding n).Sound (fun idx => encodeNatHost (bitWidth n) idx.1.val) where
  safe idxS := (natEncoding_ready (bitWidth n)).safe (indexNat_safe idxS)
  apply {ctx} idx idxS s input := by
    refine ((natEncoding_ready (bitWidth n)).apply _ (indexNat_safe idxS) s input).trans ?_
    rw [indexNat_apply idx idxS]
  injective a b _ _ eq := by
    have bound : n < 2 ^ bitWidth n := lt_two_pow_bitWidth n
    have valEq := (natEncoding_soundOn (bitWidth n)).injective a.1.val b.1.val
      (Nat.lt_trans a.1.isLt bound) (Nat.lt_trans b.1.isLt bound) eq
    cases a.2
    cases b.2
    exact Prod.ext (Fin.ext valEq) rfl

/-! ### Prefix-Free Sum, Product, and List Combinators -/

/-- Self-delimiting bit interleaving: `[] ↦ false :: rest`, `b :: bs ↦ true :: b :: delimit bs rest`. -/
def delimitHost : List Bool → List Bool → List Bool
  | [], rest => false :: rest
  | b :: bs, rest => true :: b :: delimitHost bs rest

@[trust_claim] theorem delimitHost_injective :
    ∀ (b₁ b₂ r₁ r₂ : List Bool),
      delimitHost b₁ r₁ = delimitHost b₂ r₂ → b₁ = b₂ ∧ r₁ = r₂
  | [], [], r₁, r₂, h => ⟨rfl, List.cons.inj h |>.2⟩
  | [], _ :: _, _, _, h => Bool.noConfusion (List.cons.inj h |>.1)
  | _ :: _, [], _, _, h => Bool.noConfusion (List.cons.inj h |>.1)
  | x₁ :: s₁, x₂ :: s₂, r₁, r₂, h => by
      have c1 := List.cons.inj h
      have c2 := List.cons.inj c1.2
      have ih := delimitHost_injective s₁ s₂ r₁ r₂ c2.2
      exact ⟨congr (congrArg List.cons c2.1) ih.1, ih.2⟩

@[reducible] def delimitVal {context : Ctx} (bits rest : Val context (.list .bool)) :
    Val context (.list .bool) :=
  ch% foldr (fun bit tail => true :: bit :: tail) (false :: rest) bits

@[trust_claim, safe_rule] theorem delimitVal_safe {context : Ctx}
    {bits rest : Val context (.list .bool)}
    (bitsS : Safe bits Measure.Set.univ) (restS : Safe rest Measure.Set.univ) :
    Safe (delimitVal bits rest) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.listCons (Safe.literal _ _)
      (Safe.listCons (Safe.var _) (Safe.var _)))))
    (Safe.listCons (Safe.literal _ _) restS)
    bitsS

@[trust_claim] theorem delimitVal_apply {context : Ctx}
    {bits rest : Val context (.list .bool)}
    (safe : Safe (delimitVal bits rest) Measure.Set.univ)
    (bitsS : Safe bits Measure.Set.univ) (restS : Safe rest Measure.Set.univ)
    (input : (environment context).Carrier) :
    FirstOrder.List.decode (meaning (delimitVal bits rest) safe input) =
      delimitHost
        (FirstOrder.List.decode (meaning bits bitsS input))
        (FirstOrder.List.decode (meaning rest restS input)) := by
  let cellCtx := .list .bool :: .bool :: context
  have innerConsS : Safe (Phrase.listCons (.var (.tail .head)) (.var .head) :
      Val cellCtx (.list .bool)) Measure.Set.univ :=
    Safe.listCons (Safe.var _) (Safe.var _)
  have cellS : Safe
      (Phrase.listCons (.bool true) (.listCons (.var (.tail .head)) (.var .head)) :
        Val cellCtx (.list .bool))
      Measure.Set.univ :=
    Safe.listCons (Safe.literal _ _) innerConsS
  have baseS := Safe.listCons (Safe.literal (.bool) false) restS
  rw [listFold_apply _ _ _ safe (Safe.lam (Safe.lam cellS)) baseS bitsS,
    listCons_apply _ _ baseS (Safe.literal _ _) restS, bool_apply]
  generalize FirstOrder.List.decode (meaning bits bitsS input) = bitList
  induction bitList with
  | nil =>
      rw [List.foldr_nil, FirstOrder.List.decode_encode]
      rfl
  | cons b bs ih =>
      rw [List.foldr_cons,
        lam_apply _ (Safe.lam (Safe.lam cellS)) (Safe.lam cellS),
        lam_apply _ (Safe.lam cellS) cellS,
        listCons_apply _ _ cellS (Safe.literal _ _) innerConsS,
        listCons_apply _ _ innerConsS (Safe.var _) (Safe.var _),
        bool_apply, var_apply, var_apply, lookup_tail, lookup_head, lookup_head,
        FirstOrder.List.decode_encode, FirstOrder.List.decode_encode, ih]
      rfl

@[reducible] def sumEncoding {left right : Ty} (leftEnc : KeyEncoding left)
    (rightEnc : KeyEncoding right) : KeyEncoding (.sum left right) where
  encode s :=
    ch% match s with
    | inl x => false :: leftEnc.encode x
    | inr y => true :: rightEnc.encode y

@[trust_claim] theorem sumEncoding_sound {left right : Ty}
    {leftEnc : KeyEncoding left} {rightEnc : KeyEncoding right}
    {leftBits : (space left).Carrier → List Bool}
    {rightBits : (space right).Carrier → List Bool}
    (leftS : leftEnc.Sound leftBits) (rightS : rightEnc.Sound rightBits) :
    (sumEncoding leftEnc rightEnc).Sound
      (fun | .inl a => false :: leftBits a | .inr b => true :: rightBits b) where
  safe sS :=
    Safe.valueSumCases sS
      (Safe.listCons (Safe.literal _ _) (leftS.safe (Safe.var _)))
      (Safe.listCons (Safe.literal _ _) (rightS.safe (Safe.var _)))
  apply {ctx} v vS s input := by
    have lArmS : Safe
        (Phrase.listCons (.bool false) (leftEnc.encode (.var .head)) :
          Val (left :: ctx) (.list .bool))
        Measure.Set.univ :=
      Safe.listCons (Safe.literal _ _) (leftS.safe (Safe.var _))
    have rArmS : Safe
        (Phrase.listCons (.bool true) (rightEnc.encode (.var .head)) :
          Val (right :: ctx) (.list .bool))
        Measure.Set.univ :=
      Safe.listCons (Safe.literal _ _) (rightS.safe (Safe.var _))
    rw [valueSumCases_apply _ _ _ s vS lArmS rArmS, Space.Operations.sumCases_apply]
    change FirstOrder.List.decode (match meaning v vS input with | .inl _ => _ | .inr _ => _) = _
    cases meaning v vS input with
    | inl a =>
        dsimp only
        rw [listCons_apply _ _ lArmS (Safe.literal _ _) (leftS.safe (Safe.var _)),
          bool_apply, FirstOrder.List.decode_encode,
          leftS.apply (.var .head) (Safe.var _) (leftS.safe (Safe.var _)), var_apply]
        rfl
    | inr b =>
        dsimp only
        rw [listCons_apply _ _ rArmS (Safe.literal _ _) (rightS.safe (Safe.var _)),
          bool_apply, FirstOrder.List.decode_encode,
          rightS.apply (.var .head) (Safe.var _) (rightS.safe (Safe.var _)), var_apply]
        rfl
  injective a b _ _ eq := by
    cases a with
    | inl x =>
        cases b with
        | inl y => exact congrArg Sum.inl (leftS.injective x y trivial trivial (List.cons.inj eq |>.2))
        | inr _ => exact Bool.noConfusion (List.cons.inj eq |>.1)
    | inr x =>
        cases b with
        | inl _ => exact Bool.noConfusion (List.cons.inj eq |>.1)
        | inr y => exact congrArg Sum.inr (rightS.injective x y trivial trivial (List.cons.inj eq |>.2))

@[reducible] def productEncoding {left right : Ty} (leftEnc : KeyEncoding left)
    (rightEnc : KeyEncoding right) : KeyEncoding (.product left right) where
  encode p := ch% delimitVal (leftEnc.encode p.1) (rightEnc.encode p.2)

@[trust_claim] theorem productEncoding_sound {left right : Ty}
    {leftEnc : KeyEncoding left} {rightEnc : KeyEncoding right}
    {leftBits : (space left).Carrier → List Bool}
    {rightBits : (space right).Carrier → List Bool}
    (leftS : leftEnc.Sound leftBits) (rightS : rightEnc.Sound rightBits) :
    (productEncoding leftEnc rightEnc).Sound
      (fun p => delimitHost (leftBits p.1) (rightBits p.2)) where
  safe pS := delimitVal_safe (leftS.safe (Safe.projectFirst pS))
    (rightS.safe (Safe.projectSecond pS))
  apply p pS s input := by
    have lS := leftS.safe (Safe.projectFirst pS)
    have rS := rightS.safe (Safe.projectSecond pS)
    rw [delimitVal_apply s lS rS,
      leftS.apply (.projectFirst p) (Safe.projectFirst pS) lS,
      rightS.apply (.projectSecond p) (Safe.projectSecond pS) rS,
      projectFirst_apply _ _ pS, projectSecond_apply _ _ pS]
  injective a b _ _ eq := by
    have parts := delimitHost_injective _ _ _ _ eq
    exact Prod.ext
      (leftS.injective a.1 b.1 trivial trivial parts.1)
      (rightS.injective a.2 b.2 trivial trivial parts.2)

def encodeListHost {α : Type} (elemBits : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: delimitHost (elemBits x) (encodeListHost elemBits xs)

@[trust_claim] theorem encodeListHost_injective {α : Type} {elemBits : α → List Bool}
    (inj : ∀ a b, elemBits a = elemBits b → a = b) :
    ∀ xs ys : List α, encodeListHost elemBits xs = encodeListHost elemBits ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion (List.cons.inj h |>.1)
  | _ :: _, [], h => Bool.noConfusion (List.cons.inj h |>.1)
  | x :: xs, y :: ys, h => by
      have parts := delimitHost_injective _ _ _ _ (List.cons.inj h |>.2)
      exact congr (congrArg List.cons (inj x y parts.1)) (encodeListHost_injective inj xs ys parts.2)

/-- Unconditionally sound key encoding for variable-length lists `List elem`
(such as arbitrary-order n-gram contexts `List (Fin [V])`). -/
@[reducible] def listEncoding {elem : Ty} (elemEnc : KeyEncoding elem) : KeyEncoding (.list elem) where
  encode xs :=
    ch% foldr (fun item rest => true :: delimitVal (elemEnc.encode item) rest) [false] xs

@[trust_claim] theorem listEncoding_sound {elem : Ty} {elemEnc : KeyEncoding elem}
    {elemBits : (space elem).Carrier → List Bool}
    (elemS : elemEnc.Sound elemBits) :
    (listEncoding elemEnc).Sound
      (fun xs => encodeListHost elemBits (FirstOrder.List.decode xs)) where
  safe xsS :=
    Safe.listFold
      (Safe.lam (Safe.lam
        (Safe.listCons (Safe.literal _ _)
          (delimitVal_safe (elemS.safe (Safe.var _)) (Safe.var _)))))
      (Safe.listCons (Safe.literal _ _) Safe.listNil)
      xsS
  apply {ctx} xs xsS s input := by
    let cellCtx := .list .bool :: elem :: ctx
    have delS : Safe
        (delimitVal (elemEnc.encode (.var (.tail .head))) (.var .head) :
          Val cellCtx (.list .bool))
        Measure.Set.univ :=
      delimitVal_safe (elemS.safe (Safe.var _)) (Safe.var _)
    have cellS : Safe
        (Phrase.listCons (.bool true)
          (delimitVal (elemEnc.encode (.var (.tail .head))) (.var .head)) :
          Val cellCtx (.list .bool))
        Measure.Set.univ :=
      Safe.listCons (Safe.literal _ _) delS
    have baseS : Safe (Phrase.listCons (.bool false) .listNil : Val ctx (.list .bool))
        Measure.Set.univ :=
      Safe.listCons (Safe.literal _ _) Safe.listNil
    rw [listFold_apply _ _ _ s (Safe.lam (Safe.lam cellS)) baseS xsS]
    generalize FirstOrder.List.decode (meaning xs xsS input) = items
    induction items with
    | nil =>
        rw [List.foldr_nil, listCons_apply _ _ baseS (Safe.literal _ _) Safe.listNil,
          bool_apply, listNil_apply,
          FirstOrder.List.decode_encode, FirstOrder.List.decode_encode]
        rfl
    | cons item rest ih =>
        rw [List.foldr_cons,
          lam_apply _ (Safe.lam (Safe.lam cellS)) (Safe.lam cellS),
          lam_apply _ (Safe.lam cellS) cellS,
          listCons_apply _ _ cellS (Safe.literal _ _) delS,
          bool_apply, FirstOrder.List.decode_encode,
          delimitVal_apply delS (elemS.safe (Safe.var _)) (Safe.var _),
          elemS.apply (.var (.tail .head)) (Safe.var _) (elemS.safe (Safe.var _)),
          var_apply, var_apply, lookup_tail, lookup_head, lookup_head, ih]
        rfl
  injective a b _ _ eq := by
    have listEq := encodeListHost_injective
      (fun x y h => elemS.injective x y trivial trivial h) _ _ eq
    have encEq := congrArg (FirstOrder.List.encode (element := elem)) listEq
    rwa [FirstOrder.List.encode_decode, FirstOrder.List.encode_decode] at encEq

end RePPL.Ch.Data.RadixKey
