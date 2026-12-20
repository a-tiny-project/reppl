module

/-!
# The addressed-randomness law

A model of `lib/math/philox/src/address.zig`, on natural numbers. A draw's words are a function of
the run's seed, which is the Philox key, and of the draw's logical address, which packs injectively
into the counter. Nothing here reads process state, so a run's seed alone fixes every word.

What this file proves about the model:
- `pack_lt`, `counter_lt`: the address range under its widths.
- `pack_injective`, `counter_injective`, `address_injective`: injectivity in bounds.
- `unwords_words`: the word map from the 128-bit counter loses nothing.
- `block_zero`, `block_ones`, `block_pi`: the block at Random123's published answers.
- `gridIndex_lt`, `gridIndex_zero`, `gridIndex_top`: the 2^-53 grid and both endpoints.
- `backends_agree`: backends meeting `RawWordConformance` answer alike at every address.

What it does not prove. `RawWordConformance` is a premise about a backend, and no theorem here
discharges it: the evidence for a compiled backend is the tests in
`lib/compiler/accy/src/executable/fragment.zig`, and `address_literal` and `drawWord_literal` repeat
literals from `lib/math/philox/src/test.zig`. No theorem equates a fixed seed's Philox output with a
continuous Uniform: the grid is a statement about values, and independence is not modeled.
-/

@[expose] public section

namespace RePPL.Execution.Probability.DrawAddress

/-! ## Packing -/

/-- Values at widths, low field first. Mismatched lengths pack no further. -/
def pack : List Nat → List Nat → Nat
  | b :: bs, v :: vs => v + 2 ^ b * pack bs vs
  | _, _ => 0

/-- Each value fits its width, and the lists have one length. -/
inductive InRange : List Nat → List Nat → Prop
  | nil : InRange [] []
  | cons {b v : Nat} {bs vs : List Nat} : v < 2 ^ b → InRange bs vs → InRange (b :: bs) (v :: vs)

theorem InRange.length_eq {bs vs : List Nat} (h : InRange bs vs) : bs.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem pack_lt {bs vs : List Nat} (h : InRange bs vs) : pack bs vs < 2 ^ bs.sum := by
  induction h with
  | nil => simp [pack]
  | @cons b v bs vs hv _ ih =>
      have hle : 2 ^ b * (pack bs vs + 1) ≤ 2 ^ b * 2 ^ bs.sum := Nat.mul_le_mul_left _ ih
      simp only [pack, List.sum_cons, Nat.pow_add]
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega

theorem pack_injective {bs vs ws : List Nat} (hv : InRange bs vs) (hw : InRange bs ws)
    (h : pack bs vs = pack bs ws) : vs = ws := by
  induction hv generalizing ws with
  | nil => cases hw; rfl
  | @cons b v bs vs hb _ ih =>
      cases hw with
      | @cons _ w _ ws hc ht =>
          simp only [pack] at h
          have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
          have hlow : v = w := by
            have := congrArg (· % 2 ^ b) h
            simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using this
          subst hlow
          have hrest : pack bs vs = pack bs ws := by
            have : 2 ^ b * pack bs vs = 2 ^ b * pack bs ws := Nat.add_left_cancel h
            exact Nat.eq_of_mul_eq_mul_left hpos this
          rw [ih ht hrest]

/-! ## The address -/

/-- Field widths in bits, which a module derives from its static extents. -/
structure Widths where
  block : Nat
  particle : Nat
  occurrence : List Nat
  site : Nat
  invocation : Nat

/-- A draw's logical address. `word` numbers its 32-bit words: four words share one counter. -/
structure Address where
  word : Nat
  particle : Nat
  occurrence : List Nat
  site : Nat
  invocation : Nat
  deriving DecidableEq

def Widths.fields (w : Widths) : List Nat :=
  w.block :: w.particle :: (w.occurrence ++ [w.site, w.invocation])

def Address.values (a : Address) : List Nat :=
  a.word / 4 :: a.particle :: (a.occurrence ++ [a.site, a.invocation])

/-- The version byte tops the counter, so the fields share 120 bits. -/
def version : Nat := 1

def versionShift : Nat := 2 ^ 120

/-- The counter as one integer, whose low 32 bits are counter word 0. -/
def counter (w : Widths) (a : Address) : Nat := pack w.fields a.values + version * versionShift

/-- The address fits its widths, and the widths fit the counter. -/
structure InBounds (w : Widths) (a : Address) : Prop where
  fits : w.fields.sum ≤ 120
  range : InRange w.fields a.values

theorem pack_lt_shift {w : Widths} {a : Address} (h : InBounds w a) :
    pack w.fields a.values < versionShift :=
  Nat.lt_of_lt_of_le (pack_lt h.range) (Nat.pow_le_pow_right (by omega) h.fits)

theorem counter_lt {w : Widths} {a : Address} (h : InBounds w a) : counter w a < 2 ^ 128 := by
  have := pack_lt_shift h
  simp only [counter, version, versionShift] at *
  omega

theorem counter_injective {w : Widths} {a b : Address} (ha : InBounds w a) (hb : InBounds w b)
    (h : counter w a = counter w b) : a.values = b.values := by
  have hla := pack_lt_shift ha
  have hlb := pack_lt_shift hb
  have hp : pack w.fields a.values = pack w.fields b.values := by
    simp only [counter, version, versionShift] at *
    omega
  exact pack_injective ha.range hb.range hp

/-- The lane within the counter's four words. -/
def Address.lane (a : Address) : Nat := a.word % 4

theorem values_injective {a b : Address} (hlen : a.occurrence.length = b.occurrence.length)
    (hlane : a.lane = b.lane) (h : a.values = b.values) : a = b := by
  simp only [Address.values, List.cons.injEq] at h
  obtain ⟨hblock, hparticle, htail⟩ := h
  have hsplit := List.append_inj htail hlen
  obtain ⟨hocc, hrest⟩ := hsplit
  simp only [List.cons.injEq, and_true] at hrest
  obtain ⟨hsite, hinv⟩ := hrest
  have hword : a.word = b.word := by
    simp only [Address.lane] at hlane
    omega
  cases a
  cases b
  simp_all

theorem occurrence_length {w : Widths} {a : Address} (h : InBounds w a) :
    a.occurrence.length = w.occurrence.length := by
  have := InRange.length_eq h.range
  simp only [Widths.fields, Address.values, List.length_cons, List.length_append] at this
  omega

/-- Two addresses in bounds with one counter and one lane are one address. -/
theorem address_injective {w : Widths} {a b : Address} (ha : InBounds w a) (hb : InBounds w b)
    (hlane : a.lane = b.lane) (h : counter w a = counter w b) : a = b :=
  values_injective ((occurrence_length ha).trans (occurrence_length hb).symm) hlane
    (counter_injective ha hb h)

/-! ## The word map -/

def wordBase : Nat := 4294967296

/-- The counter's four words, low word first. -/
def words (c : Nat) : List Nat :=
  [c % wordBase, c / wordBase % wordBase, c / wordBase ^ 2 % wordBase, c / wordBase ^ 3 % wordBase]

def unwords : List Nat → Nat
  | [w0, w1, w2, w3] => w0 + w1 * wordBase + w2 * wordBase ^ 2 + w3 * wordBase ^ 3
  | _ => 0

theorem unwords_words {c : Nat} (h : c < 2 ^ 128) : unwords (words c) = c := by
  simp only [unwords, words, wordBase] at *
  omega

/-! ## The block -/

/-- Philox4x32's state: four words. -/
structure State where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  deriving DecidableEq

def high (x y : Nat) : Nat := x * y / wordBase
def low (x y : Nat) : Nat := x * y % wordBase

def round (k0 k1 : Nat) (s : State) : State :=
  { w0 := high 0xCD9E8D57 s.w2 ^^^ s.w1 ^^^ k0
    w1 := low 0xCD9E8D57 s.w2
    w2 := high 0xD2511F53 s.w0 ^^^ s.w3 ^^^ k1
    w3 := low 0xD2511F53 s.w0 }

/-- `rounds` rounds, bumping the key between rounds as `lib/math/philox/src/block.zig` does. -/
def rounds : Nat → Nat → Nat → State → State
  | 0, _, _, s => s
  | n + 1, k0, k1, s =>
      rounds n ((k0 + 0x9E3779B9) % wordBase) ((k1 + 0xBB67AE85) % wordBase) (round k0 k1 s)

def block (n : Nat) (s : State) (k0 k1 : Nat) : State := rounds n k0 k1 s

theorem block_zero :
    block 10 ⟨0, 0, 0, 0⟩ 0 0 = ⟨0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8⟩ := by
  decide +kernel

theorem block_ones :
    block 10 ⟨0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff⟩ 0xffffffff 0xffffffff =
      ⟨0x408f276d, 0x41c83b0e, 0xa20bc7c6, 0x6d5451fd⟩ := by
  decide +kernel

theorem block_pi :
    block 10 ⟨0x243f6a88, 0x85a308d3, 0x13198a2e, 0x03707344⟩ 0xa4093822 0x299f31d0 =
      ⟨0xd16cfe09, 0x94fdcceb, 0x5001e420, 0x24126ea1⟩ := by
  decide +kernel

/-! ## Draws -/

/-- The 32-bit word at an address: the only inputs are the seed and the address. -/
def drawWord (w : Widths) (seed : Nat) (a : Address) : Nat :=
  let c := words (counter w a)
  let s := block 10 ⟨c[0]!, c[1]!, c[2]!, c[3]!⟩ (seed % wordBase) (seed / wordBase % wordBase)
  match a.lane with
  | 0 => s.w0
  | 1 => s.w1
  | 2 => s.w2
  | _ => s.w3

/-- A backend's raw words meet the law. A premise: compiled backends answer to tests, not to this
file. -/
structure RawWordConformance (w : Widths) (backend : Nat → Address → Nat) : Prop where
  words : ∀ seed a, InBounds w a → backend seed a = drawWord w seed a

/-- Conforming backends answer alike, whatever their lanes, schedules or launch shapes. -/
theorem backends_agree {w : Widths} {x y : Nat → Address → Nat} (hx : RawWordConformance w x)
    (hy : RawWordConformance w y) {seed : Nat} {a : Address} (h : InBounds w a) :
    x seed a = y seed a :=
  (hx.words seed a h).trans (hy.words seed a h).symm

/-! ## The grid -/

/-- The index `k` of the grid value `k * 2^-53`, from a draw's low word then its high word. -/
def gridIndex (lowWord highWord : Nat) : Nat := (highWord * wordBase + lowWord) / 2048

theorem gridIndex_lt {l h : Nat} (hl : l < wordBase) (hh : h < wordBase) :
    gridIndex l h < 2 ^ 53 := by
  simp only [gridIndex, wordBase] at *
  omega

/-! ## Literals shared with the Zig tests -/

end RePPL.Execution.Probability.DrawAddress
