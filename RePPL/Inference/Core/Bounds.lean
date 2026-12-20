module

public import RePPL.Inference.Core.Guarantee
public import Probability.Measure.Divergence.KL
public import Probability.Measure.Divergence.Jeffreys
public import Probability.Measure.Kernel.Product
public import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Bounds

open RePPL.Inference.Core
open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Divergence
open Probability.Analysis.Logarithm

universe u v

section ERealAlgebra

/-- Antisymmetry of the extended real order. -/
@[trust_claim] theorem ereal_le_antisymm {x y : EReal}
    (hxy : EReal.le x y) (hyx : EReal.le y x) : x = y := by
  cases x with
  | bot =>
      cases y with
      | bot => rfl
      | finite _ => exact False.elim hyx
      | top => exact False.elim hyx
  | finite a =>
      cases y with
      | bot => exact False.elim hxy
      | finite b => exact congrArg EReal.finite (Dedekind.le_antisymm hxy hyx)
      | top => exact False.elim hyx
  | top =>
      cases y with
      | bot => exact False.elim hxy
      | finite _ => exact False.elim hxy
      | top => rfl

/-- Real order agrees with `EReal.le` on finite embeddings. -/
@[simp, trust_claim] theorem ereal_ofReal_le_iff (x y : Carrier) :
    EReal.le (EReal.ofReal x) (EReal.ofReal y) ↔ Dedekind.le x y :=
  Iff.rfl

/-- `ENNReal.le` agrees with `EReal.le` via `EReal.ofENNReal`. -/
@[trust_claim] theorem ereal_ofENNReal_le_iff (x y : ENNReal) :
    EReal.le (EReal.ofENNReal x) (EReal.ofENNReal y) ↔ ENNReal.le x y := by
  cases x with
  | top =>
      cases y with
      | top => exact ⟨fun _ => ENNReal.le_refl _, fun _ => True.intro⟩
      | finite b =>
          refine ⟨False.elim, fun h => ?_⟩
          exact ENNReal.finite_of_le h True.intro
  | finite a =>
      cases y with
      | top => exact ⟨fun _ => ENNReal.le_top _, fun _ => True.intro⟩
      | finite b =>
          exact ENNReal.toReal_le_toReal_iff (left := ENNReal.finite a)
            (right := ENNReal.finite b) True.intro True.intro

/-- `EReal.ofENNReal` maps `ENNReal.ofReal x` to `EReal.ofReal x` for nonnegative `x`. -/
@[trust_claim] theorem ereal_ofENNReal_ofReal {x : Carrier} (nonneg : Dedekind.le zero x) :
    EReal.ofENNReal (ENNReal.ofReal x) = EReal.ofReal x := by
  have fin : ENNReal.Finite (ENNReal.ofReal x) := ENNReal.ofReal_finite x
  rcases ENNReal.exists_finite_of_finite fin with ⟨v, hv⟩
  rw [hv]
  change EReal.finite v.toReal = EReal.finite x
  apply congrArg EReal.finite
  have toR := congrArg ENNReal.toReal hv
  rw [ENNReal.toReal_ofReal nonneg, ENNReal.toReal_finite] at toR
  exact toR.symm

/-- Extended logarithm of an `ENNReal` mass: `0 ↦ -∞`, finite positive `w ↦ log w`,
`⊤ ↦ +∞`. -/
noncomputable def erealLogENNReal : ENNReal → EReal
  | .finite x => by
      classical
      exact if x = NNReal.zero then .bot else .finite (logIntegral x.toReal)
  | .top => .top

/-- `erealLogENNReal` at zero is `-∞`. -/
@[simp, trust_claim] theorem erealLogENNReal_zero :
    erealLogENNReal ENNReal.zero = EReal.bot := by
  classical
  change (if NNReal.zero = NNReal.zero then EReal.bot
    else EReal.finite (logIntegral NNReal.zero.toReal)) = EReal.bot
  rw [ite_eq_left rfl]

/-- `erealLogENNReal` at a positive finite value `w` is `log w`. -/
@[trust_claim] theorem erealLogENNReal_finite_pos {w : NNReal} (nonzero : w ≠ NNReal.zero) :
    erealLogENNReal (ENNReal.finite w) = EReal.ofReal (logIntegral w.toReal) := by
  classical
  change (if w = NNReal.zero then EReal.bot else EReal.finite (logIntegral w.toReal)) =
    EReal.finite (logIntegral w.toReal)
  rw [ite_eq_right nonzero]

/-- `erealLogENNReal` at `⊤` is `+∞`. -/
@[simp, trust_claim] theorem erealLogENNReal_top :
    erealLogENNReal ENNReal.top = EReal.top :=
  rfl

/-- `erealLogENNReal` is monotone in `ENNReal.le`. -/
@[trust_claim] theorem erealLogENNReal_mono {x y : ENNReal} (hxy : ENNReal.le x y) :
    EReal.le (erealLogENNReal x) (erealLogENNReal y) := by
  cases x with
  | top =>
      cases y with
      | top => exact True.intro
      | finite _ => exact False.elim (ENNReal.finite_of_le hxy True.intro)
  | finite a =>
      cases y with
      | top =>
          rw [erealLogENNReal_top]
          cases erealLogENNReal (ENNReal.finite a) <;> exact True.intro
      | finite b =>
          by_cases ha : a = NNReal.zero
          · subst ha
            change EReal.le (erealLogENNReal ENNReal.zero) _
            rw [erealLogENNReal_zero]
            exact True.intro
          · have aPos : Dedekind.lt zero a.toReal :=
              ⟨a.property, fun h => ha (NNReal.ext (Dedekind.le_antisymm h a.property))⟩
            have abLe : Dedekind.le a.toReal b.toReal :=
              (ENNReal.toReal_le_toReal_iff (left := ENNReal.finite a)
                (right := ENNReal.finite b) True.intro True.intro).mpr hxy
            have bPos : Dedekind.lt zero b.toReal := Dedekind.lt_of_lt_of_le aPos abLe
            have hb : b ≠ NNReal.zero := fun eq => bPos.2 (eq ▸ Dedekind.le_refl zero)
            rw [erealLogENNReal_finite_pos ha, erealLogENNReal_finite_pos hb]
            exact log_monotone a.toReal b.toReal aPos abLe

/-- Upper-safe extended-real addition (`+∞` absorbs `-∞`, preserving monotonicity
for upper bounds). -/
def erealAddUpper : EReal → EReal → EReal
  | .top, _ => .top
  | _, .top => .top
  | .bot, .bot => .bot
  | .bot, .finite _ => .bot
  | .finite _, .bot => .bot
  | .finite a, .finite b => .finite (Dedekind.add a b)

/-- Lower-safe extended-real addition (`-∞` absorbs `+∞`, dual to
`erealAddUpper`). -/
def erealAddLower : EReal → EReal → EReal
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, .top => .top
  | .top, .finite _ => .top
  | .finite _, .top => .top
  | .finite a, .finite b => .finite (Dedekind.add a b)

/-- Nonnegative scalar multiplication on `EReal` (`0 · x = 0`, positive scaling
preserves `±∞`). -/
noncomputable def erealSmul (c : NNReal) (x : EReal) : EReal := by
  classical
  exact if c = NNReal.zero then .finite zero
    else match x with
      | .bot => .bot
      | .finite v => .finite (Dedekind.mul c.toReal v)
      | .top => .top

/-- `erealAddUpper` is commutative. -/
@[trust_claim] theorem erealAddUpper_comm (x y : EReal) :
    erealAddUpper x y = erealAddUpper y x := by
  cases x <;> cases y <;> try rfl
  exact congrArg EReal.finite (Dedekind.add_comm _ _)

/-- `erealAddLower` is commutative. -/
@[trust_claim] theorem erealAddLower_comm (x y : EReal) :
    erealAddLower x y = erealAddLower y x := by
  cases x <;> cases y <;> try rfl
  exact congrArg EReal.finite (Dedekind.add_comm _ _)

/-- Negation swaps `erealAddUpper` and `erealAddLower`. -/
@[trust_claim] theorem erealNeg_addUpper (x y : EReal) :
    EReal.neg (erealAddUpper x y) = erealAddLower (EReal.neg x) (EReal.neg y) := by
  cases x <;> cases y <;> try rfl
  exact congrArg EReal.finite (by real_grind)

/-- Negation swaps `erealAddLower` and `erealAddUpper`. -/
@[trust_claim] theorem erealNeg_addLower (x y : EReal) :
    EReal.neg (erealAddLower x y) = erealAddUpper (EReal.neg x) (EReal.neg y) := by
  cases x <;> cases y <;> try rfl
  exact congrArg EReal.finite (by real_grind)

/-- `erealAddUpper` is monotone in both arguments. -/
@[trust_claim] theorem erealAddUpper_le_addUpper {x₁ x₂ y₁ y₂ : EReal}
    (hx : EReal.le x₁ x₂) (hy : EReal.le y₁ y₂) :
    EReal.le (erealAddUpper x₁ y₁) (erealAddUpper x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    first
    | exact True.intro
    | exact False.elim hx
    | exact False.elim hy
    | (change Dedekind.le _ _ at hx hy; change Dedekind.le (Dedekind.add _ _) (Dedekind.add _ _); real_grind)

/-- `erealAddLower` is monotone in both arguments. -/
@[trust_claim] theorem erealAddLower_le_addLower {x₁ x₂ y₁ y₂ : EReal}
    (hx : EReal.le x₁ x₂) (hy : EReal.le y₁ y₂) :
    EReal.le (erealAddLower x₁ y₁) (erealAddLower x₂ y₂) := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    first
    | exact True.intro
    | exact False.elim hx
    | exact False.elim hy
    | (change Dedekind.le _ _ at hx hy; change Dedekind.le (Dedekind.add _ _) (Dedekind.add _ _); real_grind)

/-- `erealAddUpper` agrees with `ENNReal.add` under `EReal.ofENNReal`. -/
@[trust_claim] theorem ereal_ofENNReal_add (x y : ENNReal) :
    EReal.ofENNReal (ENNReal.add x y) = erealAddUpper (EReal.ofENNReal x) (EReal.ofENNReal y) := by
  cases x <;> cases y <;> rfl

/-- `erealSmul` is monotone in its `EReal` argument. -/
@[trust_claim] theorem erealSmul_mono (c : NNReal) {x y : EReal} (hxy : EReal.le x y) :
    EReal.le (erealSmul c x) (erealSmul c y) := by
  classical
  unfold erealSmul
  by_cases hc : c = NNReal.zero
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact EReal.le_refl _
  · rw [ite_eq_right hc, ite_eq_right hc]
    cases x <;> cases y <;> try exact True.intro
    all_goals try exact False.elim hxy
    exact Dedekind.mul_le_mul_nonnegative_left hxy c.property

/-- `erealSmul` commutes with `EReal.neg`. -/
@[trust_claim] theorem erealSmul_neg (c : NNReal) (x : EReal) :
    erealSmul c (EReal.neg x) = EReal.neg (erealSmul c x) := by
  classical
  unfold erealSmul
  by_cases hc : c = NNReal.zero
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact congrArg EReal.finite Dedekind.neg_zero.symm
  · rw [ite_eq_right hc, ite_eq_right hc]
    cases x with
    | bot => rfl
    | top => rfl
    | finite v => exact congrArg EReal.finite (by real_grind)

/-- `erealSmul` on a finite real equals real multiplication. -/
@[trust_claim] theorem erealSmul_ofReal (c : NNReal) (v : Carrier) :
    erealSmul c (EReal.ofReal v) = EReal.ofReal (Dedekind.mul c.toReal v) := by
  classical
  unfold erealSmul EReal.ofReal
  by_cases hc : c = NNReal.zero
  · rw [ite_eq_left hc, hc, NNReal.toReal_zero, Dedekind.zero_mul]
  · rw [ite_eq_right hc]

/-- `EReal.neg` is an involution. -/
@[simp, trust_claim] theorem erealNeg_neg (x : EReal) : EReal.neg (EReal.neg x) = x := by
  cases x with
  | bot => rfl
  | top => rfl
  | finite v => exact congrArg EReal.finite (Dedekind.neg_neg v)

/-- Upper-safe encoding of `Unit ⊕ Carrier` into `EReal`: `inl ()` represents
`+∞` (a witnessed support violation / refusal) and `inr v` represents finite `v`. -/
def erealOfUpperSum : Unit ⊕ Carrier → EReal
  | .inl () => .top
  | .inr v => .finite v

/-- Lower-safe encoding of `Unit ⊕ Carrier` into `EReal`: `inl ()` represents
`-∞` (e.g. `log 0`) and `inr v` represents finite `v`. -/
def erealOfLowerSum : Unit ⊕ Carrier → EReal
  | .inl () => .bot
  | .inr v => .finite v

/-- Payload projection of `Unit ⊕ Carrier`, used only where `inl ()` is a null set. -/
def sumPayload : Unit ⊕ Carrier → Carrier
  | .inl () => zero
  | .inr v => v

/-- Negate the finite payload of `Unit ⊕ Carrier`, preserving the `inl ()` sentinel
(turning a witnessed `+∞` upper sentinel into a witnessed `-∞` lower sentinel and
vice versa). -/
def negSum : Unit ⊕ Carrier → Unit ⊕ Carrier
  | .inl () => .inl ()
  | .inr v => .inr (Dedekind.neg v)

/-- Add two `Unit ⊕ Carrier` values, propagating `inl ()` if either operand is
`inl ()`. -/
def addSum : Unit ⊕ Carrier → Unit ⊕ Carrier → Unit ⊕ Carrier
  | .inl (), _ => .inl ()
  | _, .inl () => .inl ()
  | .inr a, .inr b => .inr (Dedekind.add a b)

/-- Scale a `Unit ⊕ Carrier` value by a nonnegative real: multiplying by `0`
yields finite `inr 0`, and positive scaling preserves `inl ()`. -/
noncomputable def smulSum (c : NNReal) (x : Unit ⊕ Carrier) : Unit ⊕ Carrier := by
  classical
  exact if c = NNReal.zero then .inr zero
    else match x with
      | .inl () => .inl ()
      | .inr v => .inr (Dedekind.mul c.toReal v)

@[simp, trust_claim] theorem negSum_negSum (x : Unit ⊕ Carrier) : negSum (negSum x) = x := by
  cases x with
  | inl u => cases u; rfl
  | inr v => exact congrArg Sum.inr (Dedekind.neg_neg v)

/-- Extended upper expectation of a `Unit ⊕ Carrier`-valued integrand under a
measure `ρ`: equals `+∞` whenever `inl ()` occurs with positive probability
(never clipping missing support to `0`), and equals the finite certified
`HasRealIntegral` of the `inr` payload when `inl ()` is null. -/
@[trust_claim] def UpperExtendedIntegral {β : Type u} {space : Space β}
    (ρ : Measure space) (f : β → Unit ⊕ Carrier) (e : EReal) : Prop :=
  (ρ (fun x => f x = .inl ()) ≠ ENNReal.zero ∧ e = EReal.top) ∨
    (ρ.AE (fun x => f x ≠ .inl ()) ∧
      ∃ v : Carrier, HasRealIntegral ρ (fun x => sumPayload (f x)) v ∧ e = EReal.ofReal v)

/-- Extended lower expectation of a `Unit ⊕ Carrier`-valued integrand under a
measure `ρ`: equals `-∞` whenever `inl ()` occurs with positive probability,
and equals the finite certified `HasRealIntegral` of the `inr` payload when
`inl ()` is null. -/
@[trust_claim] def LowerExtendedIntegral {β : Type u} {space : Space β}
    (ρ : Measure space) (f : β → Unit ⊕ Carrier) (e : EReal) : Prop :=
  (ρ (fun x => f x = .inl ()) ≠ ENNReal.zero ∧ e = EReal.bot) ∨
    (ρ.AE (fun x => f x ≠ .inl ()) ∧
      ∃ v : Carrier, HasRealIntegral ρ (fun x => sumPayload (f x)) v ∧ e = EReal.ofReal v)

/-- A certified finite real integral embeds directly into `UpperExtendedIntegral`
via `Sum.inr`. -/
@[trust_claim] theorem upperExtendedIntegral_of_hasRealIntegral {β : Type u} {space : Space β}
    {ρ : Measure space} {f : β → Carrier} {v : Carrier}
    (h : HasRealIntegral ρ f v) :
    UpperExtendedIntegral ρ (fun x => .inr (f x)) (EReal.ofReal v) :=
  Or.inr ⟨Measure.ae_of_forall fun _ hInl => (by cases hInl), v, h, rfl⟩

/-- A certified finite real integral embeds directly into `LowerExtendedIntegral`
via `Sum.inr`. -/
@[trust_claim] theorem lowerExtendedIntegral_of_hasRealIntegral {β : Type u} {space : Space β}
    {ρ : Measure space} {f : β → Carrier} {v : Carrier}
    (h : HasRealIntegral ρ f v) :
    LowerExtendedIntegral ρ (fun x => .inr (f x)) (EReal.ofReal v) :=
  Or.inr ⟨Measure.ae_of_forall fun _ hInl => (by cases hInl), v, h, rfl⟩

/-- Positive probability of `inl ()` witnesses `UpperExtendedIntegral = +∞`. -/
@[trust_claim] theorem upperExtendedIntegral_top_of_pos_inl {β : Type u} {space : Space β}
    {ρ : Measure space} {f : β → Unit ⊕ Carrier}
    (pos : ρ (fun x => f x = .inl ()) ≠ ENNReal.zero) :
    UpperExtendedIntegral ρ f EReal.top :=
  Or.inl ⟨pos, rfl⟩

/-- Positive probability of `inl ()` witnesses `LowerExtendedIntegral = -∞`. -/
@[trust_claim] theorem lowerExtendedIntegral_bot_of_pos_inl {β : Type u} {space : Space β}
    {ρ : Measure space} {f : β → Unit ⊕ Carrier}
    (pos : ρ (fun x => f x = .inl ()) ≠ ENNReal.zero) :
    LowerExtendedIntegral ρ f EReal.bot :=
  Or.inl ⟨pos, rfl⟩

/-- Negating a `Unit ⊕ Carrier` integrand swaps `UpperExtendedIntegral` and
`LowerExtendedIntegral`. -/
@[trust_claim] theorem lowerExtendedIntegral_neg_iff_upper {β : Type u} {space : Space β}
    {ρ : Measure space} {f : β → Unit ⊕ Carrier} {e : EReal} :
    LowerExtendedIntegral ρ (fun x => negSum (f x)) (EReal.neg e) ↔
      UpperExtendedIntegral ρ f e := by
  have sameInl : (fun x => negSum (f x) = .inl ()) = (fun x => f x = .inl ()) := by
    funext x
    apply propext
    cases f x with
    | inl u => cases u; exact ⟨fun _ => rfl, fun _ => rfl⟩
    | inr _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  have sameNotInl : (fun x => negSum (f x) ≠ .inl ()) = (fun x => f x ≠ .inl ()) := by
    funext x
    apply propext
    cases f x with
    | inl u => cases u; exact ⟨fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
    | inr _ => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  have payloadNeg : ∀ x, sumPayload (negSum (f x)) = Dedekind.neg (sumPayload (f x)) := by
    intro x
    cases f x with
    | inl u => cases u; exact Dedekind.neg_zero.symm
    | inr _ => rfl
  constructor
  · intro h
    rcases h with ⟨hPos, hBot⟩ | ⟨hAE, v, hInt, hEq⟩
    · refine Or.inl ⟨by rwa [sameInl] at hPos, ?_⟩
      have eqNeg := congrArg EReal.neg hBot
      rwa [erealNeg_neg] at eqNeg
    · refine Or.inr ⟨by rwa [sameNotInl] at hAE, Dedekind.neg v, ?_, ?_⟩
      · refine hInt.neg.congr fun x => ?_
        rw [payloadNeg, Dedekind.neg_neg]
      · have eqNeg := congrArg EReal.neg hEq
        rwa [erealNeg_neg] at eqNeg
  · intro h
    rcases h with ⟨hPos, hTop⟩ | ⟨hAE, v, hInt, hEq⟩
    · refine Or.inl ⟨by rwa [sameInl], by rw [hTop]; rfl⟩
    · refine Or.inr ⟨by rwa [sameNotInl], Dedekind.neg v, ?_, ?_⟩
      · exact hInt.neg.congr fun x => (payloadNeg x).symm
      · rw [hEq]
        rfl

/-- Negating a `Unit ⊕ Carrier` integrand swaps `LowerExtendedIntegral` and
`UpperExtendedIntegral`. -/
@[trust_claim] theorem upperExtendedIntegral_neg_iff_lower {β : Type u} {space : Space β}
    {ρ : Measure space} {f : β → Unit ⊕ Carrier} {e : EReal} :
    UpperExtendedIntegral ρ (fun x => negSum (f x)) (EReal.neg e) ↔
      LowerExtendedIntegral ρ f e := by
  have h := lowerExtendedIntegral_neg_iff_upper (ρ := ρ) (f := fun x => negSum (f x)) (e := EReal.neg e)
  have eqF : (fun x => negSum (negSum (f x))) = f := funext fun x => negSum_negSum (f x)
  rw [eqF, erealNeg_neg] at h
  exact h.symm

end ERealAlgebra

section FunctionalGuarantees

variable {α : Type u}

/-- Pointwise upper-bound guarantee on real-valued functionals:
`exact a ≤ candidate a` at every parameter `a`. -/
@[trust_claim] def realUpperBound : Guarantee (α → Carrier) (α → Carrier) :=
  fun exact candidate => ∀ a, Dedekind.le (exact a) (candidate a)

/-- Pointwise lower-bound guarantee on real-valued functionals:
`candidate a ≤ exact a` at every parameter `a`. -/
@[trust_claim] def realLowerBound : Guarantee (α → Carrier) (α → Carrier) :=
  fun exact candidate => ∀ a, Dedekind.le (candidate a) (exact a)

/-- Pointwise two-sided sandwich guarantee on real-valued functionals, defined as
`Guarantee.conj` of lower and upper bounds. -/
@[trust_claim] def realSandwich :
    Guarantee (α → Carrier) ((α → Carrier) × (α → Carrier)) :=
  Guarantee.conj (fun exact bounds => realLowerBound exact bounds.1)
    (fun exact bounds => realUpperBound exact bounds.2)

/-- Exact equality is equivalent to simultaneously being both a lower bound and
an upper bound. -/
@[trust_claim] theorem realExact_iff_conj_bounds (exact candidate : α → Carrier) :
    Guarantee.identity exact candidate ↔
      Guarantee.conj realLowerBound realUpperBound exact candidate := by
  constructor
  · intro eq
    subst eq
    exact ⟨fun _ => Dedekind.le_refl _, fun _ => Dedekind.le_refl _⟩
  · intro ⟨hLo, hHi⟩
    exact funext fun a => Dedekind.le_antisymm (hHi a) (hLo a)

/-- Transitivity of `realUpperBound`. -/
@[trust_claim] theorem realUpperBound_trans {f g h : α → Carrier}
    (hfg : realUpperBound f g) (hgh : realUpperBound g h) : realUpperBound f h :=
  fun a => Dedekind.le_trans (hfg a) (hgh a)

/-- Transitivity of `realLowerBound`. -/
@[trust_claim] theorem realLowerBound_trans {f g h : α → Carrier}
    (hfg : realLowerBound f g) (hgh : realLowerBound g h) : realLowerBound f h :=
  fun a => Dedekind.le_trans (hgh a) (hfg a)

/-- Pointwise upper-bound guarantee on extended-real functionals:
`EReal.le (exact a) (candidate a)` at every parameter `a`. -/
@[trust_claim] def erealUpperBound : Guarantee (α → EReal) (α → EReal) :=
  fun exact candidate => ∀ a, EReal.le (exact a) (candidate a)

/-- Pointwise lower-bound guarantee on extended-real functionals:
`EReal.le (candidate a) (exact a)` at every parameter `a`. -/
@[trust_claim] def erealLowerBound : Guarantee (α → EReal) (α → EReal) :=
  fun exact candidate => ∀ a, EReal.le (candidate a) (exact a)

/-- Pointwise two-sided sandwich guarantee on extended-real functionals via
`Guarantee.conj`. -/
@[trust_claim] def erealSandwich :
    Guarantee (α → EReal) ((α → EReal) × (α → EReal)) :=
  Guarantee.conj (fun exact bounds => erealLowerBound exact bounds.1)
    (fun exact bounds => erealUpperBound exact bounds.2)

/-- Extended-real exact equality is equivalent to the conjunction of lower and
upper bounds. -/
@[trust_claim] theorem erealExact_iff_conj_bounds (exact candidate : α → EReal) :
    Guarantee.identity exact candidate ↔
      Guarantee.conj erealLowerBound erealUpperBound exact candidate := by
  constructor
  · intro eq
    subst eq
    exact ⟨fun _ => EReal.le_refl _, fun _ => EReal.le_refl _⟩
  · intro ⟨hLo, hHi⟩
    exact funext fun a => ereal_le_antisymm (hHi a) (hLo a)

/-- Transitivity of `erealUpperBound`. -/
@[trust_claim] theorem erealUpperBound_trans {f g h : α → EReal}
    (hfg : erealUpperBound f g) (hgh : erealUpperBound g h) : erealUpperBound f h :=
  fun a => EReal.le_trans (hfg a) (hgh a)

/-- Transitivity of `erealLowerBound`. -/
@[trust_claim] theorem erealLowerBound_trans {f g h : α → EReal}
    (hfg : erealLowerBound f g) (hgh : erealLowerBound g h) : erealLowerBound f h :=
  fun a => EReal.le_trans (hgh a) (hfg a)

/-- Negation swaps `erealUpperBound` and `erealLowerBound`. -/
@[trust_claim] theorem erealUpperBound_neg_iff (exact candidate : α → EReal) :
    erealUpperBound (fun a => EReal.neg (exact a)) (fun a => EReal.neg (candidate a)) ↔
      erealLowerBound exact candidate :=
  ⟨fun h a => EReal.neg_le_neg_iff.mp (h a), fun h a => EReal.neg_le_neg_iff.mpr (h a)⟩

/-- Negation swaps `erealLowerBound` and `erealUpperBound`. -/
@[trust_claim] theorem erealLowerBound_neg_iff (exact candidate : α → EReal) :
    erealLowerBound (fun a => EReal.neg (exact a)) (fun a => EReal.neg (candidate a)) ↔
      erealUpperBound exact candidate :=
  ⟨fun h a => EReal.neg_le_neg_iff.mp (h a), fun h a => EReal.neg_le_neg_iff.mpr (h a)⟩

end FunctionalGuarantees

section EstimatorGuarantees

/-- A stochastic estimator of a real quantity at each parameter: a drawing kernel
on sample space `tables` together with a real-valued reading. -/
@[trust_claim] structure RealBoundEstimator {α τ : Type} (source : Space α) (tables : Space τ) : Type where
  draws : Kernel source tables
  estimate : α → τ → Carrier

/-- Negate the reading of a real bound estimator. -/
def RealBoundEstimator.neg {α τ : Type} {source : Space α} {tables : Space τ}
    (est : RealBoundEstimator source tables) : RealBoundEstimator source tables where
  draws := est.draws
  estimate a t := Dedekind.neg (est.estimate a t)

/-- Scale the reading of a real bound estimator by a parameter-dependent
nonnegative real. -/
noncomputable def RealBoundEstimator.smul {α τ : Type} {source : Space α} {tables : Space τ}
    (scale : α → NNReal) (est : RealBoundEstimator source tables) :
    RealBoundEstimator source tables where
  draws := est.draws
  estimate a t := Dedekind.mul (scale a).toReal (est.estimate a t)

/-- Add two real bound estimators sharing the same drawing kernel. -/
def RealBoundEstimator.addSame {α τ : Type} {source : Space α} {tables : Space τ}
    (left right : RealBoundEstimator source tables) : RealBoundEstimator source tables where
  draws := left.draws
  estimate a t := Dedekind.add (left.estimate a t) (right.estimate a t)

/-- Subtract a second real bound estimator from the first on a shared drawing
kernel. -/
def RealBoundEstimator.subSame {α τ : Type} {source : Space α} {tables : Space τ}
    (left right : RealBoundEstimator source tables) : RealBoundEstimator source tables where
  draws := left.draws
  estimate a t := Dedekind.sub (left.estimate a t) (right.estimate a t)

/-- Product of two Markov kernels fiberwise: at each parameter `a`, draws
independently from `left a` and `right a`. -/
@[trust_claim] noncomputable def kernelProd {α τ₁ τ₂ : Type}
    {source : Space α} {tables₁ : Space τ₁} {tables₂ : Space τ₂}
    (left : Kernel source tables₁) (right : Kernel source tables₂)
    (leftProb : ∀ a, Measure.IsProbability (left a))
    (rightProb : ∀ a, Measure.IsProbability (right a)) :
    Kernel source (Space.product tables₁ tables₂) where
  toFun a := Measure.prod (left a) (right a) (Measure.SFinite.ofFinite (rightProb a).to_finite)
  measurable := fun {E} hE => by
    have eqSemi : (fun a => Measure.prod (left a) (right a)
          (Measure.SFinite.ofFinite (rightProb a).to_finite) E) =
        fun a => lintegral (left a) (fun t₁ =>
          right a (Set.preimage (fun t₂ => (t₁, t₂)) E)) :=
      funext fun a => Measure.prod_apply (left a) (right a)
        (Measure.SFinite.ofFinite (rightProb a).to_finite) hE
    rw [eqSemi]
    let K : Kernel (Space.product source tables₁) tables₂ :=
      right.precomp Prod.fst (Space.first_measurable source tables₁)
    have hK : Kernel.IsSFinite K := Kernel.IsSFinite.ofMarkov fun p => rightProb p.1
    have pairMap : MeasurableMap (Space.product (Space.product source tables₁) tables₂)
        (Space.product tables₁ tables₂) (fun q => (q.1.2, q.2)) :=
      Space.pair_measurable
        (MeasurableMap.comp (Space.second_measurable source tables₁)
          (Space.first_measurable (Space.product source tables₁) tables₂))
        (Space.second_measurable (Space.product source tables₁) tables₂)
    have sectionMeas : ENNRealMeasurable (Space.product source tables₁)
        (fun p => K p (Set.preimage (fun t₂ => (p.2, t₂)) E)) := by
      have attachEq : (fun p : α × τ₁ => K p (Set.preimage (fun t₂ => (p.2, t₂)) E)) =
          fun p => (Kernel.attach K hK) p (Set.preimage (fun q => (q.1.2, q.2)) E) := by
        funext p
        rw [Kernel.attach_apply,
          Measure.map_apply _ _ (Kernel.pair_left_measurable p) (pairMap hE)]
        rfl
      rw [attachEq]
      exact (Kernel.attach K hK).measurable (pairMap hE)
    exact Kernel.lintegral_measurable_joint left (Kernel.IsSFinite.ofMarkov leftProb) sectionMeas

/-- The first marginal of a product of probability measures is the first factor. -/
@[trust_claim] theorem prod_map_fst {τ₁ τ₂ : Type} {tables₁ : Space τ₁} {tables₂ : Space τ₂}
    {μ : Measure tables₁} {ν : Measure tables₂} (hν : Measure.IsProbability ν) :
    (Measure.prod μ ν (Measure.SFinite.ofFinite hν.to_finite)).map Prod.fst
        (Space.first_measurable tables₁ tables₂) = μ := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply _ _ _ hA,
    Measure.prod_apply _ _ _ (Space.first_measurable tables₁ tables₂ hA)]
  have sliceEq : (fun t₁ => ν (Set.preimage (fun t₂ : τ₂ => (t₁, t₂)) (Set.preimage Prod.fst A))) =
      ennrealIndicator A (fun _ => ENNReal.one) := by
    funext t₁
    classical
    by_cases ht : A t₁
    · rw [ennrealIndicator_of_mem ht]
      have preU : Set.preimage (fun t₂ : τ₂ => (t₁, t₂)) (Set.preimage Prod.fst A) = Set.univ :=
        Set.ext fun _ => ⟨fun _ => True.intro, fun _ => ht⟩
      rw [preU, hν.univ_eq_one]
    · rw [ennrealIndicator_of_not_mem ht]
      have preE : Set.preimage (fun t₂ : τ₂ => (t₁, t₂)) (Set.preimage Prod.fst A) = Set.empty :=
        Set.ext fun _ => ⟨fun h => ht h, False.elim⟩
      rw [preE, Measure.empty_apply]
  rw [sliceEq, lintegral_indicator μ A hA, lintegral_const, Measure.restrict_apply_univ,
    ENNReal.one_mul]

/-- The second marginal of a product of probability measures is the second factor. -/
@[trust_claim] theorem prod_map_snd {τ₁ τ₂ : Type} {tables₁ : Space τ₁} {tables₂ : Space τ₂}
    {μ : Measure tables₁} {ν : Measure tables₂}
    (hμ : Measure.IsProbability μ) (hν : Measure.IsProbability ν) :
    (Measure.prod μ ν (Measure.SFinite.ofFinite hν.to_finite)).map Prod.snd
        (Space.second_measurable tables₁ tables₂) = ν := by
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply _ _ _ hB,
    Measure.prod_apply _ _ _ (Space.second_measurable tables₁ tables₂ hB)]
  have sliceEq : (fun t₁ : τ₁ => ν (Set.preimage (fun t₂ : τ₂ => (t₁, t₂)) (Set.preimage Prod.snd B))) =
      fun _ => ν B := funext fun _ => rfl
  rw [sliceEq, lintegral_const, hμ.univ_eq_one, ENNReal.mul_one]

/-- Independent product of two probability-kernel real bound estimators, summing
their readings. -/
noncomputable def RealBoundEstimator.addProd {α τ₁ τ₂ : Type}
    {source : Space α} {tables₁ : Space τ₁} {tables₂ : Space τ₂}
    (left : RealBoundEstimator source tables₁) (right : RealBoundEstimator source tables₂)
    (leftProb : ∀ a, Measure.IsProbability (left.draws a))
    (rightProb : ∀ a, Measure.IsProbability (right.draws a)) :
    RealBoundEstimator source (Space.product tables₁ tables₂) where
  draws := kernelProd left.draws right.draws leftProb rightProb
  estimate a pair := Dedekind.add (left.estimate a pair.1) (right.estimate a pair.2)

/-- Independent product of two probability-kernel real bound estimators,
subtracting the right reading from the left. -/
noncomputable def RealBoundEstimator.subProd {α τ₁ τ₂ : Type}
    {source : Space α} {tables₁ : Space τ₁} {tables₂ : Space τ₂}
    (left : RealBoundEstimator source tables₁) (right : RealBoundEstimator source tables₂)
    (leftProb : ∀ a, Measure.IsProbability (left.draws a))
    (rightProb : ∀ a, Measure.IsProbability (right.draws a)) :
    RealBoundEstimator source (Space.product tables₁ tables₂) where
  draws := kernelProd left.draws right.draws leftProb rightProb
  estimate a pair := Dedekind.sub (left.estimate a pair.1) (right.estimate a pair.2)

/-- A stochastic estimator returning extended `Unit ⊕ ℝ` values (`inl ()` denoting
`+∞` for upper bounds or `-∞` for lower bounds, never clipping support
violations to `0`). -/
@[trust_claim] structure ExtBoundEstimator {α τ : Type} (source : Space α) (tables : Space τ) : Type where
  draws : Kernel source tables
  estimate : α → τ → Unit ⊕ Carrier

/-- Embed a finite real bound estimator into an extended `Unit ⊕ ℝ` bound
estimator via `Sum.inr`. -/
def RealBoundEstimator.toExt {α τ : Type} {source : Space α} {tables : Space τ}
    (est : RealBoundEstimator source tables) : ExtBoundEstimator source tables where
  draws := est.draws
  estimate a t := .inr (est.estimate a t)

/-- Negate an extended `Unit ⊕ ℝ` bound estimator (preserving `inl ()` while
negating finite `inr` payloads). -/
def ExtBoundEstimator.neg {α τ : Type} {source : Space α} {tables : Space τ}
    (est : ExtBoundEstimator source tables) : ExtBoundEstimator source tables where
  draws := est.draws
  estimate a t := negSum (est.estimate a t)

/-- Scale an extended `Unit ⊕ ℝ` bound estimator by a parameter-dependent
nonnegative real. -/
noncomputable def ExtBoundEstimator.smul {α τ : Type} {source : Space α} {tables : Space τ}
    (scale : α → NNReal) (est : ExtBoundEstimator source tables) :
    ExtBoundEstimator source tables where
  draws := est.draws
  estimate a t := smulSum (scale a) (est.estimate a t)

/-- Add two extended `Unit ⊕ ℝ` bound estimators sharing the same drawing kernel,
propagating `inl ()` if either term is `inl ()`. -/
def ExtBoundEstimator.addSame {α τ : Type} {source : Space α} {tables : Space τ}
    (left right : ExtBoundEstimator source tables) : ExtBoundEstimator source tables where
  draws := left.draws
  estimate a t := addSum (left.estimate a t) (right.estimate a t)

/-- Unbiased expectation guarantee for a real bound estimator against a real
target functional. -/
@[trust_claim] def unbiasedReal {α τ : Type} {source : Space α} {tables : Space τ} :
    Guarantee (α → Carrier) (RealBoundEstimator source tables) :=
  fun exact est => ∀ a, HasRealIntegral (est.draws a) (est.estimate a) (exact a)

/-- Directional upper-bound guarantee for a real bound estimator against a real
target functional: at every parameter `a`, the estimator has a finite signed
expectation `m` with `exact a ≤ m`. -/
@[trust_claim] def upperBoundReal {α τ : Type} {source : Space α} {tables : Space τ} :
    Guarantee (α → Carrier) (RealBoundEstimator source tables) :=
  fun exact est =>
    ∀ a, ∃ mean : Carrier, HasRealIntegral (est.draws a) (est.estimate a) mean ∧
      Dedekind.le (exact a) mean

/-- Directional lower-bound guarantee for a real bound estimator against a real
target functional: at every parameter `a`, the estimator has a finite signed
expectation `m` with `m ≤ exact a`. -/
@[trust_claim] def lowerBoundReal {α τ : Type} {source : Space α} {tables : Space τ} :
    Guarantee (α → Carrier) (RealBoundEstimator source tables) :=
  fun exact est =>
    ∀ a, ∃ mean : Carrier, HasRealIntegral (est.draws a) (est.estimate a) mean ∧
      Dedekind.le mean (exact a)

/-- Two-sided stochastic sandwich guarantee for a real target functional,
defined as `Guarantee.conj` of lower and upper bound estimators. -/
@[trust_claim] def sandwichReal {α τ₁ τ₂ : Type} {source : Space α}
    {tables₁ : Space τ₁} {tables₂ : Space τ₂} :
    Guarantee (α → Carrier)
      (RealBoundEstimator source tables₁ × RealBoundEstimator source tables₂) :=
  Guarantee.conj (fun exact pair => lowerBoundReal exact pair.1)
    (fun exact pair => upperBoundReal exact pair.2)

/-- Directional upper-bound guarantee for a finite real bound estimator against
an extended-real (`EReal`) target functional (such as `KL`, `Jeffreys`, or
`LogMass`). -/
@[trust_claim] def upperBoundEReal {α τ : Type} {source : Space α} {tables : Space τ} :
    Guarantee (α → EReal) (RealBoundEstimator source tables) :=
  fun exact est =>
    ∀ a, ∃ mean : Carrier, HasRealIntegral (est.draws a) (est.estimate a) mean ∧
      EReal.le (exact a) (EReal.ofReal mean)

/-- Directional lower-bound guarantee for a finite real bound estimator against
an extended-real (`EReal`) target functional. -/
@[trust_claim] def lowerBoundEReal {α τ : Type} {source : Space α} {tables : Space τ} :
    Guarantee (α → EReal) (RealBoundEstimator source tables) :=
  fun exact est =>
    ∀ a, ∃ mean : Carrier, HasRealIntegral (est.draws a) (est.estimate a) mean ∧
      EReal.le (EReal.ofReal mean) (exact a)

/-- Two-sided stochastic sandwich guarantee for an extended-real target
functional via `Guarantee.conj`. -/
@[trust_claim] def sandwichEReal {α τ₁ τ₂ : Type} {source : Space α}
    {tables₁ : Space τ₁} {tables₂ : Space τ₂} :
    Guarantee (α → EReal)
      (RealBoundEstimator source tables₁ × RealBoundEstimator source tables₂) :=
  Guarantee.conj (fun exact pair => lowerBoundEReal exact pair.1)
    (fun exact pair => upperBoundEReal exact pair.2)

/-- Directional upper-bound guarantee for a `Unit ⊕ ℝ` extended estimator against
an `EReal` target functional (`inl ()` witnesses `+∞`). -/
@[trust_claim] def upperBoundExt {α τ : Type} {source : Space α} {tables : Space τ} :
    Guarantee (α → EReal) (ExtBoundEstimator source tables) :=
  fun exact est =>
    ∀ a, ∃ mean : EReal, UpperExtendedIntegral (est.draws a) (est.estimate a) mean ∧
      EReal.le (exact a) mean

/-- Directional lower-bound guarantee for a `Unit ⊕ ℝ` extended estimator against
an `EReal` target functional (`inl ()` witnesses `-∞`). -/
@[trust_claim] def lowerBoundExt {α τ : Type} {source : Space α} {tables : Space τ} :
    Guarantee (α → EReal) (ExtBoundEstimator source tables) :=
  fun exact est =>
    ∀ a, ∃ mean : EReal, LowerExtendedIntegral (est.draws a) (est.estimate a) mean ∧
      EReal.le mean (exact a)

/-- Two-sided extended sandwich guarantee via `Guarantee.conj`. -/
@[trust_claim] def sandwichExt {α τ₁ τ₂ : Type} {source : Space α}
    {tables₁ : Space τ₁} {tables₂ : Space τ₂} :
    Guarantee (α → EReal)
      (ExtBoundEstimator source tables₁ × ExtBoundEstimator source tables₂) :=
  Guarantee.conj (fun exact pair => lowerBoundExt exact pair.1)
    (fun exact pair => upperBoundExt exact pair.2)

end EstimatorGuarantees

section DirectionalAlgebra

variable {α τ τ₁ τ₂ : Type} {source : Space α} {tables : Space τ}
  {tables₁ : Space τ₁} {tables₂ : Space τ₂}

/-- Every unbiased real estimator is an upper bound. -/
@[trust_claim] theorem unbiasedReal_to_upperBoundReal {exact : α → Carrier}
    {est : RealBoundEstimator source tables} (h : unbiasedReal exact est) :
    upperBoundReal exact est :=
  fun a => ⟨exact a, h a, Dedekind.le_refl _⟩

/-- Every unbiased real estimator is a lower bound. -/
@[trust_claim] theorem unbiasedReal_to_lowerBoundReal {exact : α → Carrier}
    {est : RealBoundEstimator source tables} (h : unbiasedReal exact est) :
    lowerBoundReal exact est :=
  fun a => ⟨exact a, h a, Dedekind.le_refl _⟩

/-- `Unbiased ↪ UpperBound ∩ LowerBound` is an exact characterization: a real
estimator is unbiased if and only if it is simultaneously a lower bound and an
upper bound. -/
@[trust_claim] theorem unbiasedReal_iff_conj_bounds (exact : α → Carrier)
    (est : RealBoundEstimator source tables) :
    unbiasedReal exact est ↔ Guarantee.conj lowerBoundReal upperBoundReal exact est := by
  constructor
  · intro h
    exact ⟨unbiasedReal_to_lowerBoundReal h, unbiasedReal_to_upperBoundReal h⟩
  · intro ⟨hLo, hHi⟩ a
    obtain ⟨mLo, intLo, leLo⟩ := hLo a
    obtain ⟨mHi, intHi, leHi⟩ := hHi a
    have same : mLo = mHi := intLo.unique intHi
    rw [← same] at leHi
    have eqExact : mLo = exact a := Dedekind.le_antisymm leLo leHi
    rwa [eqExact] at intLo

/-- Every unbiased real estimator embeds into `upperBoundEReal`. -/
@[trust_claim] theorem unbiasedReal_to_upperBoundEReal {exact : α → Carrier}
    {est : RealBoundEstimator source tables} (h : unbiasedReal exact est) :
    upperBoundEReal (fun a => EReal.ofReal (exact a)) est :=
  fun a => ⟨exact a, h a, Dedekind.le_refl _⟩

/-- Every unbiased real estimator embeds into `lowerBoundEReal`. -/
@[trust_claim] theorem unbiasedReal_to_lowerBoundEReal {exact : α → Carrier}
    {est : RealBoundEstimator source tables} (h : unbiasedReal exact est) :
    lowerBoundEReal (fun a => EReal.ofReal (exact a)) est :=
  fun a => ⟨exact a, h a, Dedekind.le_refl _⟩

/-- Every finite real upper bound embeds into `upperBoundExt` via `Sum.inr`. -/
@[trust_claim] theorem upperBoundEReal_to_ext {exact : α → EReal}
    {est : RealBoundEstimator source tables} (h : upperBoundEReal exact est) :
    upperBoundExt exact est.toExt := by
  intro a
  obtain ⟨m, hInt, hLe⟩ := h a
  exact ⟨EReal.ofReal m, upperExtendedIntegral_of_hasRealIntegral hInt, hLe⟩

/-- Every finite real lower bound embeds into `lowerBoundExt` via `Sum.inr`. -/
@[trust_claim] theorem lowerBoundEReal_to_ext {exact : α → EReal}
    {est : RealBoundEstimator source tables} (h : lowerBoundEReal exact est) :
    lowerBoundExt exact est.toExt := by
  intro a
  obtain ⟨m, hInt, hLe⟩ := h a
  exact ⟨EReal.ofReal m, lowerExtendedIntegral_of_hasRealIntegral hInt, hLe⟩

/-- Target monotonicity for `upperBoundReal`: an upper bound on `upper` is also
an upper bound on any smaller target `lower ≤ upper`. -/
@[trust_claim] theorem upperBoundReal_mono {lower upper : α → Carrier}
    {est : RealBoundEstimator source tables}
    (hle : realUpperBound lower upper) (h : upperBoundReal upper est) :
    upperBoundReal lower est := by
  intro a
  obtain ⟨m, hInt, hBound⟩ := h a
  exact ⟨m, hInt, Dedekind.le_trans (hle a) hBound⟩

/-- Target monotonicity for `lowerBoundReal`: a lower bound on `lower` is also a
lower bound on any larger target `lower ≤ upper`. -/
@[trust_claim] theorem lowerBoundReal_mono {lower upper : α → Carrier}
    {est : RealBoundEstimator source tables}
    (hle : realUpperBound lower upper) (h : lowerBoundReal lower est) :
    lowerBoundReal upper est := by
  intro a
  obtain ⟨m, hInt, hBound⟩ := h a
  exact ⟨m, hInt, Dedekind.le_trans hBound (hle a)⟩

/-- Target monotonicity for `upperBoundEReal`. -/
@[trust_claim] theorem upperBoundEReal_mono {lower upper : α → EReal}
    {est : RealBoundEstimator source tables}
    (hle : erealUpperBound lower upper) (h : upperBoundEReal upper est) :
    upperBoundEReal lower est := by
  intro a
  obtain ⟨m, hInt, hBound⟩ := h a
  exact ⟨m, hInt, EReal.le_trans (hle a) hBound⟩

/-- Target monotonicity for `lowerBoundEReal`. -/
@[trust_claim] theorem lowerBoundEReal_mono {lower upper : α → EReal}
    {est : RealBoundEstimator source tables}
    (hle : erealUpperBound lower upper) (h : lowerBoundEReal lower est) :
    lowerBoundEReal upper est := by
  intro a
  obtain ⟨m, hInt, hBound⟩ := h a
  exact ⟨m, hInt, EReal.le_trans hBound (hle a)⟩

/-- Target monotonicity for `upperBoundExt`. -/
@[trust_claim] theorem upperBoundExt_mono {lower upper : α → EReal}
    {est : ExtBoundEstimator source tables}
    (hle : erealUpperBound lower upper) (h : upperBoundExt upper est) :
    upperBoundExt lower est := by
  intro a
  obtain ⟨m, hInt, hBound⟩ := h a
  exact ⟨m, hInt, EReal.le_trans (hle a) hBound⟩

/-- Target monotonicity for `lowerBoundExt`. -/
@[trust_claim] theorem lowerBoundExt_mono {lower upper : α → EReal}
    {est : ExtBoundEstimator source tables}
    (hle : erealUpperBound lower upper) (h : lowerBoundExt lower est) :
    lowerBoundExt upper est := by
  intro a
  obtain ⟨m, hInt, hBound⟩ := h a
  exact ⟨m, hInt, EReal.le_trans hBound (hle a)⟩

/-- Helper: monotonicity of `HasRealIntegral` under almost-everywhere
inequality. -/
@[trust_claim] theorem hasRealIntegral_mono_ae {β : Type} {space : Space β}
    {μ : Measure space} {f g : β → Carrier} {vf vg : Carrier}
    (hf : HasRealIntegral μ f vf) (hg : HasRealIntegral μ g vg)
    (aeLe : μ.AE (fun x => Dedekind.le (f x) (g x))) :
    Dedekind.le vf vg := by
  have diffInt : HasRealIntegral μ (fun x => Dedekind.sub (g x) (f x)) (Dedekind.sub vg vf) :=
    hg.sub hf
  let clamped : β → Carrier := fun x => (NNReal.ofReal (Dedekind.sub (g x) (f x))).toReal
  have clampedMeas : MeasurableMap space borel clamped :=
    MeasurableMap.comp toReal_measurable
      (ofReal_measurable.comp (measurable_sub hg.measurable hf.measurable)).measurableMap
  have clampedAE : μ.AEEq (fun x => Dedekind.sub (g x) (f x)) clamped :=
    aeLe.mono fun x hx => (NNReal.toReal_ofReal (by real_grind)).symm
  have nonneg : Dedekind.le zero (Dedekind.sub vg vf) :=
    HasRealIntegral.value_nonnegative (fun x => (NNReal.ofReal _).property)
      (diffInt.congr_ae clampedMeas clampedAE)
  real_grind

/-- Estimator dominance for `upperBoundEReal`: if `est₁ ≤ est₂` almost
everywhere on a shared drawing kernel and `est₂` is integrable, `est₂` inherits
the upper bound. -/
@[trust_claim] theorem upperBoundEReal_of_ae_le {exact : α → EReal}
    {est₁ est₂ : RealBoundEstimator source tables}
    (sameDraws : est₁.draws = est₂.draws)
    (h₁ : upperBoundEReal exact est₁)
    (aeLe : ∀ a, (est₂.draws a).AE (fun t => Dedekind.le (est₁.estimate a t) (est₂.estimate a t)))
    (integrable₂ : ∀ a, ∃ m₂, HasRealIntegral (est₂.draws a) (est₂.estimate a) m₂) :
    upperBoundEReal exact est₂ := by
  intro a
  obtain ⟨m₁, int₁, bound₁⟩ := h₁ a
  obtain ⟨m₂, int₂⟩ := integrable₂ a
  rw [sameDraws] at int₁
  have mLe : Dedekind.le m₁ m₂ := hasRealIntegral_mono_ae int₁ int₂ (aeLe a)
  exact ⟨m₂, int₂, EReal.le_trans bound₁ mLe⟩

/-- Estimator dominance for `lowerBoundEReal`: if `est₂ ≤ est₁` almost
everywhere on a shared drawing kernel and `est₂` is integrable, `est₂` inherits
the lower bound. -/
@[trust_claim] theorem lowerBoundEReal_of_ae_le {exact : α → EReal}
    {est₁ est₂ : RealBoundEstimator source tables}
    (sameDraws : est₁.draws = est₂.draws)
    (h₁ : lowerBoundEReal exact est₁)
    (aeLe : ∀ a, (est₂.draws a).AE (fun t => Dedekind.le (est₂.estimate a t) (est₁.estimate a t)))
    (integrable₂ : ∀ a, ∃ m₂, HasRealIntegral (est₂.draws a) (est₂.estimate a) m₂) :
    lowerBoundEReal exact est₂ := by
  intro a
  obtain ⟨m₁, int₁, bound₁⟩ := h₁ a
  obtain ⟨m₂, int₂⟩ := integrable₂ a
  rw [sameDraws] at int₁
  have mLe : Dedekind.le m₂ m₁ := hasRealIntegral_mono_ae int₂ int₁ (aeLe a)
  exact ⟨m₂, int₂, EReal.le_trans (x := EReal.ofReal m₂) (y := EReal.ofReal m₁) mLe bound₁⟩

/-- Addition of `upperBoundReal` estimators sharing the same draws. -/
@[trust_claim] theorem upperBoundReal_add_same {f g : α → Carrier}
    {est₁ est₂ : RealBoundEstimator source tables}
    (sameDraws : est₁.draws = est₂.draws)
    (h₁ : upperBoundReal f est₁) (h₂ : upperBoundReal g est₂) :
    upperBoundReal (fun a => Dedekind.add (f a) (g a)) (est₁.addSame est₂) := by
  intro a
  obtain ⟨m₁, int₁, le₁⟩ := h₁ a
  obtain ⟨m₂, int₂, le₂⟩ := h₂ a
  rw [← sameDraws] at int₂
  exact ⟨Dedekind.add m₁ m₂, int₁.add int₂, by real_grind⟩

/-- Addition of `lowerBoundReal` estimators sharing the same draws. -/
@[trust_claim] theorem lowerBoundReal_add_same {f g : α → Carrier}
    {est₁ est₂ : RealBoundEstimator source tables}
    (sameDraws : est₁.draws = est₂.draws)
    (h₁ : lowerBoundReal f est₁) (h₂ : lowerBoundReal g est₂) :
    lowerBoundReal (fun a => Dedekind.add (f a) (g a)) (est₁.addSame est₂) := by
  intro a
  obtain ⟨m₁, int₁, le₁⟩ := h₁ a
  obtain ⟨m₂, int₂, le₂⟩ := h₂ a
  rw [← sameDraws] at int₂
  exact ⟨Dedekind.add m₁ m₂, int₁.add int₂, by real_grind⟩

/-- Addition of `upperBoundEReal` estimators sharing the same draws. -/
@[trust_claim] theorem upperBoundEReal_add_same {f g : α → EReal}
    {est₁ est₂ : RealBoundEstimator source tables}
    (sameDraws : est₁.draws = est₂.draws)
    (h₁ : upperBoundEReal f est₁) (h₂ : upperBoundEReal g est₂) :
    upperBoundEReal (fun a => erealAddUpper (f a) (g a)) (est₁.addSame est₂) := by
  intro a
  obtain ⟨m₁, int₁, le₁⟩ := h₁ a
  obtain ⟨m₂, int₂, le₂⟩ := h₂ a
  rw [← sameDraws] at int₂
  exact ⟨Dedekind.add m₁ m₂, int₁.add int₂, erealAddUpper_le_addUpper le₁ le₂⟩

/-- Addition of `lowerBoundEReal` estimators sharing the same draws. -/
@[trust_claim] theorem lowerBoundEReal_add_same {f g : α → EReal}
    {est₁ est₂ : RealBoundEstimator source tables}
    (sameDraws : est₁.draws = est₂.draws)
    (h₁ : lowerBoundEReal f est₁) (h₂ : lowerBoundEReal g est₂) :
    lowerBoundEReal (fun a => erealAddLower (f a) (g a)) (est₁.addSame est₂) := by
  intro a
  obtain ⟨m₁, int₁, le₁⟩ := h₁ a
  obtain ⟨m₂, int₂, le₂⟩ := h₂ a
  rw [← sameDraws] at int₂
  exact ⟨Dedekind.add m₁ m₂, int₁.add int₂, erealAddLower_le_addLower le₁ le₂⟩

/-- Pull back a certified `HasRealIntegral` along a pushforward equality. -/
@[trust_claim] theorem hasRealIntegral_comap_of_map_eq {β₁ β₂ : Type}
    {sp₁ : Space β₁} {sp₂ : Space β₂}
    {μ : Measure sp₁} {ν : Measure sp₂} {f : β₁ → β₂}
    (hf : MeasurableMap sp₁ sp₂ f) (mapEq : μ.map f hf = ν)
    {g : β₂ → Carrier} {v : Carrier}
    (hInt : HasRealIntegral ν g v) :
    HasRealIntegral μ (fun x => g (f x)) v := by
  subst mapEq
  obtain ⟨parts, hval⟩ := hInt
  exact ⟨parts.comap hf, hval⟩

/-- Addition of independent probability-kernel `upperBoundReal` estimators. -/
@[trust_claim] theorem upperBoundReal_add_prod {f g : α → Carrier}
    {est₁ : RealBoundEstimator source tables₁} {est₂ : RealBoundEstimator source tables₂}
    (prob₁ : ∀ a, Measure.IsProbability (est₁.draws a))
    (prob₂ : ∀ a, Measure.IsProbability (est₂.draws a))
    (h₁ : upperBoundReal f est₁) (h₂ : upperBoundReal g est₂) :
    upperBoundReal (fun a => Dedekind.add (f a) (g a))
      (est₁.addProd est₂ prob₁ prob₂) := by
  intro a
  obtain ⟨m₁, hInt₁, le₁⟩ := h₁ a
  obtain ⟨m₂, hInt₂, le₂⟩ := h₂ a
  have int₁ : HasRealIntegral (kernelProd est₁.draws est₂.draws prob₁ prob₂ a)
      (fun p => est₁.estimate a p.1) m₁ :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable tables₁ tables₂)
      (prod_map_fst (μ := est₁.draws a) (hν := prob₂ a)) hInt₁
  have int₂ : HasRealIntegral (kernelProd est₁.draws est₂.draws prob₁ prob₂ a)
      (fun p => est₂.estimate a p.2) m₂ :=
    hasRealIntegral_comap_of_map_eq (Space.second_measurable tables₁ tables₂)
      (prod_map_snd (hμ := prob₁ a) (hν := prob₂ a)) hInt₂
  exact ⟨Dedekind.add m₁ m₂, int₁.add int₂, by real_grind⟩

/-- Addition of independent probability-kernel `lowerBoundReal` estimators. -/
@[trust_claim] theorem lowerBoundReal_add_prod {f g : α → Carrier}
    {est₁ : RealBoundEstimator source tables₁} {est₂ : RealBoundEstimator source tables₂}
    (prob₁ : ∀ a, Measure.IsProbability (est₁.draws a))
    (prob₂ : ∀ a, Measure.IsProbability (est₂.draws a))
    (h₁ : lowerBoundReal f est₁) (h₂ : lowerBoundReal g est₂) :
    lowerBoundReal (fun a => Dedekind.add (f a) (g a))
      (est₁.addProd est₂ prob₁ prob₂) := by
  intro a
  obtain ⟨m₁, hInt₁, le₁⟩ := h₁ a
  obtain ⟨m₂, hInt₂, le₂⟩ := h₂ a
  have int₁ : HasRealIntegral (kernelProd est₁.draws est₂.draws prob₁ prob₂ a)
      (fun p => est₁.estimate a p.1) m₁ :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable tables₁ tables₂)
      (prod_map_fst (μ := est₁.draws a) (hν := prob₂ a)) hInt₁
  have int₂ : HasRealIntegral (kernelProd est₁.draws est₂.draws prob₁ prob₂ a)
      (fun p => est₂.estimate a p.2) m₂ :=
    hasRealIntegral_comap_of_map_eq (Space.second_measurable tables₁ tables₂)
      (prod_map_snd (hμ := prob₁ a) (hν := prob₂ a)) hInt₂
  exact ⟨Dedekind.add m₁ m₂, int₁.add int₂, by real_grind⟩

/-- Addition of independent probability-kernel `upperBoundEReal` estimators. -/
@[trust_claim] theorem upperBoundEReal_add_prod {f g : α → EReal}
    {est₁ : RealBoundEstimator source tables₁} {est₂ : RealBoundEstimator source tables₂}
    (prob₁ : ∀ a, Measure.IsProbability (est₁.draws a))
    (prob₂ : ∀ a, Measure.IsProbability (est₂.draws a))
    (h₁ : upperBoundEReal f est₁) (h₂ : upperBoundEReal g est₂) :
    upperBoundEReal (fun a => erealAddUpper (f a) (g a))
      (est₁.addProd est₂ prob₁ prob₂) := by
  intro a
  obtain ⟨m₁, hInt₁, le₁⟩ := h₁ a
  obtain ⟨m₂, hInt₂, le₂⟩ := h₂ a
  have int₁ : HasRealIntegral (kernelProd est₁.draws est₂.draws prob₁ prob₂ a)
      (fun p => est₁.estimate a p.1) m₁ :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable tables₁ tables₂)
      (prod_map_fst (μ := est₁.draws a) (hν := prob₂ a)) hInt₁
  have int₂ : HasRealIntegral (kernelProd est₁.draws est₂.draws prob₁ prob₂ a)
      (fun p => est₂.estimate a p.2) m₂ :=
    hasRealIntegral_comap_of_map_eq (Space.second_measurable tables₁ tables₂)
      (prod_map_snd (hμ := prob₁ a) (hν := prob₂ a)) hInt₂
  exact ⟨Dedekind.add m₁ m₂, int₁.add int₂, erealAddUpper_le_addUpper le₁ le₂⟩

/-- Addition of independent probability-kernel `lowerBoundEReal` estimators. -/
@[trust_claim] theorem lowerBoundEReal_add_prod {f g : α → EReal}
    {est₁ : RealBoundEstimator source tables₁} {est₂ : RealBoundEstimator source tables₂}
    (prob₁ : ∀ a, Measure.IsProbability (est₁.draws a))
    (prob₂ : ∀ a, Measure.IsProbability (est₂.draws a))
    (h₁ : lowerBoundEReal f est₁) (h₂ : lowerBoundEReal g est₂) :
    lowerBoundEReal (fun a => erealAddLower (f a) (g a))
      (est₁.addProd est₂ prob₁ prob₂) := by
  intro a
  obtain ⟨m₁, hInt₁, le₁⟩ := h₁ a
  obtain ⟨m₂, hInt₂, le₂⟩ := h₂ a
  have int₁ : HasRealIntegral (kernelProd est₁.draws est₂.draws prob₁ prob₂ a)
      (fun p => est₁.estimate a p.1) m₁ :=
    hasRealIntegral_comap_of_map_eq (Space.first_measurable tables₁ tables₂)
      (prod_map_fst (μ := est₁.draws a) (hν := prob₂ a)) hInt₁
  have int₂ : HasRealIntegral (kernelProd est₁.draws est₂.draws prob₁ prob₂ a)
      (fun p => est₂.estimate a p.2) m₂ :=
    hasRealIntegral_comap_of_map_eq (Space.second_measurable tables₁ tables₂)
      (prod_map_snd (hμ := prob₁ a) (hν := prob₂ a)) hInt₂
  exact ⟨Dedekind.add m₁ m₂, int₁.add int₂, erealAddLower_le_addLower le₁ le₂⟩

/-- Nonnegative `ℝ≥0` scaling preserves `upperBoundReal`. -/
@[trust_claim] theorem upperBoundReal_smul (scale : α → NNReal) {exact : α → Carrier}
    {est : RealBoundEstimator source tables} (h : upperBoundReal exact est) :
    upperBoundReal (fun a => Dedekind.mul (scale a).toReal (exact a)) (est.smul scale) := by
  intro a
  obtain ⟨m, hInt, hLe⟩ := h a
  exact ⟨Dedekind.mul (scale a).toReal m, hInt.smul (scale a).toReal,
    Dedekind.mul_le_mul_nonnegative_left hLe (scale a).property⟩

/-- Nonnegative `ℝ≥0` scaling preserves `lowerBoundReal`. -/
@[trust_claim] theorem lowerBoundReal_smul (scale : α → NNReal) {exact : α → Carrier}
    {est : RealBoundEstimator source tables} (h : lowerBoundReal exact est) :
    lowerBoundReal (fun a => Dedekind.mul (scale a).toReal (exact a)) (est.smul scale) := by
  intro a
  obtain ⟨m, hInt, hLe⟩ := h a
  exact ⟨Dedekind.mul (scale a).toReal m, hInt.smul (scale a).toReal,
    Dedekind.mul_le_mul_nonnegative_left hLe (scale a).property⟩

/-- Nonnegative `ℝ≥0` scaling preserves `upperBoundEReal`. -/
@[trust_claim] theorem upperBoundEReal_smul (scale : α → NNReal) {exact : α → EReal}
    {est : RealBoundEstimator source tables} (h : upperBoundEReal exact est) :
    upperBoundEReal (fun a => erealSmul (scale a) (exact a)) (est.smul scale) := by
  intro a
  obtain ⟨m, hInt, hLe⟩ := h a
  refine ⟨Dedekind.mul (scale a).toReal m, hInt.smul (scale a).toReal, ?_⟩
  rw [← erealSmul_ofReal (scale a) m]
  exact erealSmul_mono (scale a) hLe

/-- Nonnegative `ℝ≥0` scaling preserves `lowerBoundEReal`. -/
@[trust_claim] theorem lowerBoundEReal_smul (scale : α → NNReal) {exact : α → EReal}
    {est : RealBoundEstimator source tables} (h : lowerBoundEReal exact est) :
    lowerBoundEReal (fun a => erealSmul (scale a) (exact a)) (est.smul scale) := by
  intro a
  obtain ⟨m, hInt, hLe⟩ := h a
  refine ⟨Dedekind.mul (scale a).toReal m, hInt.smul (scale a).toReal, ?_⟩
  rw [← erealSmul_ofReal (scale a) m]
  exact erealSmul_mono (scale a) hLe

/-- Negation swaps `upperBoundReal` and `lowerBoundReal`. -/
@[trust_claim] theorem upperBoundReal_neg_iff (exact : α → Carrier)
    (est : RealBoundEstimator source tables) :
    upperBoundReal (fun a => Dedekind.neg (exact a)) est.neg ↔ lowerBoundReal exact est := by
  constructor
  · intro h a
    obtain ⟨m, hInt, hLe⟩ := h a
    refine ⟨Dedekind.neg m, hInt.neg.congr fun t => Dedekind.neg_neg _, ?_⟩
    have flipped := Dedekind.neg_le_neg_iff.mpr hLe
    rwa [Dedekind.neg_neg] at flipped
  · intro h a
    obtain ⟨m, hInt, hLe⟩ := h a
    exact ⟨Dedekind.neg m, hInt.neg, Dedekind.neg_le_neg_iff.mpr hLe⟩

/-- Negation swaps `lowerBoundReal` and `upperBoundReal`. -/
@[trust_claim] theorem lowerBoundReal_neg_iff (exact : α → Carrier)
    (est : RealBoundEstimator source tables) :
    lowerBoundReal (fun a => Dedekind.neg (exact a)) est.neg ↔ upperBoundReal exact est := by
  constructor
  · intro h a
    obtain ⟨m, hInt, hLe⟩ := h a
    refine ⟨Dedekind.neg m, hInt.neg.congr fun t => Dedekind.neg_neg _, ?_⟩
    have flipped := Dedekind.neg_le_neg_iff.mpr hLe
    rwa [Dedekind.neg_neg] at flipped
  · intro h a
    obtain ⟨m, hInt, hLe⟩ := h a
    exact ⟨Dedekind.neg m, hInt.neg, Dedekind.neg_le_neg_iff.mpr hLe⟩

/-- Negation swaps `upperBoundEReal` and `lowerBoundEReal`. -/
@[trust_claim] theorem upperBoundEReal_neg_iff (exact : α → EReal)
    (est : RealBoundEstimator source tables) :
    upperBoundEReal (fun a => EReal.neg (exact a)) est.neg ↔ lowerBoundEReal exact est := by
  constructor
  · intro h a
    obtain ⟨m, hInt, hLe⟩ := h a
    refine ⟨Dedekind.neg m, hInt.neg.congr fun t => Dedekind.neg_neg _, ?_⟩
    have flipped := EReal.neg_le_neg_iff.mpr hLe
    rwa [erealNeg_neg] at flipped
  · intro h a
    obtain ⟨m, hInt, hLe⟩ := h a
    exact ⟨Dedekind.neg m, hInt.neg, EReal.neg_le_neg_iff.mpr hLe⟩

/-- Negation swaps `lowerBoundEReal` and `upperBoundEReal`. -/
@[trust_claim] theorem lowerBoundEReal_neg_iff (exact : α → EReal)
    (est : RealBoundEstimator source tables) :
    lowerBoundEReal (fun a => EReal.neg (exact a)) est.neg ↔ upperBoundEReal exact est := by
  constructor
  · intro h a
    obtain ⟨m, hInt, hLe⟩ := h a
    refine ⟨Dedekind.neg m, hInt.neg.congr fun t => Dedekind.neg_neg _, ?_⟩
    have flipped := EReal.neg_le_neg_iff.mpr hLe
    rwa [erealNeg_neg] at flipped
  · intro h a
    obtain ⟨m, hInt, hLe⟩ := h a
    exact ⟨Dedekind.neg m, hInt.neg, EReal.neg_le_neg_iff.mpr hLe⟩

/-- Negation swaps `upperBoundExt` and `lowerBoundExt` (including `inl ()`
swapping `+∞ ↔ -∞`). -/
@[trust_claim] theorem upperBoundExt_neg_iff (exact : α → EReal)
    (est : ExtBoundEstimator source tables) :
    upperBoundExt (fun a => EReal.neg (exact a)) est.neg ↔ lowerBoundExt exact est := by
  constructor
  · intro h a
    obtain ⟨e, hInt, hLe⟩ := h a
    refine ⟨EReal.neg e, ?_, ?_⟩
    · have swapped := upperExtendedIntegral_neg_iff_lower (ρ := est.draws a) (f := est.estimate a)
        (e := EReal.neg e)
      rw [erealNeg_neg] at swapped
      exact swapped.mp hInt
    · have flipped := EReal.neg_le_neg_iff.mpr hLe
      rwa [erealNeg_neg] at flipped
  · intro h a
    obtain ⟨e, hInt, hLe⟩ := h a
    refine ⟨EReal.neg e, (upperExtendedIntegral_neg_iff_lower).mpr hInt,
      EReal.neg_le_neg_iff.mpr hLe⟩

/-- Negation swaps `lowerBoundExt` and `upperBoundExt`. -/
@[trust_claim] theorem lowerBoundExt_neg_iff (exact : α → EReal)
    (est : ExtBoundEstimator source tables) :
    lowerBoundExt (fun a => EReal.neg (exact a)) est.neg ↔ upperBoundExt exact est := by
  constructor
  · intro h a
    obtain ⟨e, hInt, hLe⟩ := h a
    refine ⟨EReal.neg e, ?_, ?_⟩
    · have swapped := lowerExtendedIntegral_neg_iff_upper (ρ := est.draws a) (f := est.estimate a)
        (e := EReal.neg e)
      rw [erealNeg_neg] at swapped
      exact swapped.mp hInt
    · have flipped := EReal.neg_le_neg_iff.mpr hLe
      rwa [erealNeg_neg] at flipped
  · intro h a
    obtain ⟨e, hInt, hLe⟩ := h a
    refine ⟨EReal.neg e, (lowerExtendedIntegral_neg_iff_upper).mpr hInt,
      EReal.neg_le_neg_iff.mpr hLe⟩

/-- Subtracting a `lowerBoundReal` from an independent `upperBoundReal` yields an
`upperBoundReal` on the difference (for example `EUBO - ELBO`). -/
@[trust_claim] theorem upperBoundReal_sub_prod {u l : α → Carrier}
    {estU : RealBoundEstimator source tables₁} {estL : RealBoundEstimator source tables₂}
    (probU : ∀ a, Measure.IsProbability (estU.draws a))
    (probL : ∀ a, Measure.IsProbability (estL.draws a))
    (hU : upperBoundReal u estU) (hL : lowerBoundReal l estL) :
    upperBoundReal (fun a => Dedekind.sub (u a) (l a))
      (estU.subProd estL probU probL) := by
  have hNegL : upperBoundReal (fun a => Dedekind.neg (l a)) estL.neg :=
    (upperBoundReal_neg_iff l estL).mpr hL
  have hSum := upperBoundReal_add_prod (est₂ := estL.neg) probU probL hU hNegL
  intro a
  obtain ⟨m, hInt, hLe⟩ := hSum a
  refine ⟨m, hInt.congr fun p => (Dedekind.sub_eq_add_neg _ _).symm, ?_⟩
  dsimp only at hLe
  rwa [← Dedekind.sub_eq_add_neg] at hLe

/-- Subtracting a lower bound from an upper bound of a `sandwichReal` on the same
target gives a nonnegative upper-bound gap on `0`, certifying `E[lower] ≤ E[upper]`. -/
@[trust_claim] theorem sandwichReal_gap_nonneg {exact : α → Carrier}
    {estL : RealBoundEstimator source tables₁} {estU : RealBoundEstimator source tables₂}
    (h : sandwichReal exact (estL, estU)) :
    ∀ a, ∃ mL mU : Carrier,
      HasRealIntegral (estL.draws a) (estL.estimate a) mL ∧
      HasRealIntegral (estU.draws a) (estU.estimate a) mU ∧
      Dedekind.le mL (exact a) ∧ Dedekind.le (exact a) mU ∧
      Dedekind.le zero (Dedekind.sub mU mL) := by
  intro a
  obtain ⟨mL, intL, leL⟩ := h.1 a
  obtain ⟨mU, intU, leU⟩ := h.2 a
  exact ⟨mL, mU, intL, intU, leL, leU, by real_grind⟩

/-- Negating a `sandwichReal` swaps its lower and upper estimators. -/
@[trust_claim] theorem sandwichReal_neg {exact : α → Carrier}
    {estL : RealBoundEstimator source tables₁} {estU : RealBoundEstimator source tables₂}
    (h : sandwichReal exact (estL, estU)) :
    sandwichReal (fun a => Dedekind.neg (exact a)) (estU.neg, estL.neg) :=
  ⟨(lowerBoundReal_neg_iff exact estU).mpr h.2, (upperBoundReal_neg_iff exact estL).mpr h.1⟩

/-- Negating a `sandwichEReal` swaps its lower and upper estimators. -/
@[trust_claim] theorem sandwichEReal_neg {exact : α → EReal}
    {estL : RealBoundEstimator source tables₁} {estU : RealBoundEstimator source tables₂}
    (h : sandwichEReal exact (estL, estU)) :
    sandwichEReal (fun a => EReal.neg (exact a)) (estU.neg, estL.neg) :=
  ⟨(lowerBoundEReal_neg_iff exact estU).mpr h.2, (upperBoundEReal_neg_iff exact estL).mpr h.1⟩

end DirectionalAlgebra

section NormalizerCancellation

variable {α τ τ₁ τ₂ : Type} {source : Space α} {tables : Space τ}
  {tables₁ : Space τ₁} {tables₂ : Space τ₂}

/-- Pointwise algebraic cancellation of a shared finite additive normalizer `c`:
`(a + c) - (b + c) = a - b`. -/
@[trust_claim] theorem cancel_normalizer_pointwise (a b c : Carrier) :
    Dedekind.sub (Dedekind.add a c) (Dedekind.add b c) = Dedekind.sub a b := by
  real_grind

/-- Almost-everywhere normalizer cancellation BEFORE integration: if `left` and
`right` agree almost everywhere with `a + c` and `b + c` for any shared finite
normalizer `c` (such as `log Z(x)`), then `left - right` integrates to the same
value as `a - b` without requiring integrability of `c`. -/
@[trust_claim] theorem hasRealIntegral_cancel_normalizer_ae {β : Type} {space : Space β}
    {μ : Measure space} {left right a b c : β → Carrier} {v : Carrier}
    (aeLeft : μ.AEEq left (fun ω => Dedekind.add (a ω) (c ω)))
    (aeRight : μ.AEEq right (fun ω => Dedekind.add (b ω) (c ω)))
    (measLR : MeasurableMap space borel (fun ω => Dedekind.sub (left ω) (right ω)))
    (hInt : HasRealIntegral μ (fun ω => Dedekind.sub (a ω) (b ω)) v) :
    HasRealIntegral μ (fun ω => Dedekind.sub (left ω) (right ω)) v := by
  have eqAE : μ.AEEq (fun ω => Dedekind.sub (a ω) (b ω))
      (fun ω => Dedekind.sub (left ω) (right ω)) :=
    (aeLeft.and aeRight).mono fun ω ⟨hL, hR⟩ => by
      dsimp only
      rw [hL, hR, cancel_normalizer_pointwise]
  exact hInt.congr_ae measLR eqAE

/-- Normalizer cancellation on paired draws: adding any shared finite
sample-dependent normalizer `c a t` (such as `log Z(x)` for a shared observation
`x`) to both terms of a difference estimator preserves `upperBoundEReal`
identically without requiring integrability of `c`. -/
@[trust_claim] theorem upperBoundEReal_cancel_normalizer {exact : α → EReal}
    (draws : Kernel source tables) (left right normalizer : α → τ → Carrier)
    (h : upperBoundEReal exact ⟨draws, fun a t => Dedekind.sub (left a t) (right a t)⟩) :
    upperBoundEReal exact
      ⟨draws, fun a t => Dedekind.sub (Dedekind.add (left a t) (normalizer a t))
        (Dedekind.add (right a t) (normalizer a t))⟩ := by
  intro a
  obtain ⟨m, hInt, hLe⟩ := h a
  refine ⟨m, hInt.congr fun t => (cancel_normalizer_pointwise _ _ _).symm, hLe⟩

/-- Normalizer cancellation on paired draws preserves `lowerBoundEReal`
identically. -/
@[trust_claim] theorem lowerBoundEReal_cancel_normalizer {exact : α → EReal}
    (draws : Kernel source tables) (left right normalizer : α → τ → Carrier)
    (h : lowerBoundEReal exact ⟨draws, fun a t => Dedekind.sub (left a t) (right a t)⟩) :
    lowerBoundEReal exact
      ⟨draws, fun a t => Dedekind.sub (Dedekind.add (left a t) (normalizer a t))
        (Dedekind.add (right a t) (normalizer a t))⟩ := by
  intro a
  obtain ⟨m, hInt, hLe⟩ := h a
  refine ⟨m, hInt.congr fun t => (cancel_normalizer_pointwise _ _ _).symm, hLe⟩

/-- Normalizer cancellation across independent expectations (such as single-dataset
`EUBO - ELBO`): given an upper bound on `u + c` and a lower bound on `l + c` for
any finite parameter-dependent constant `c a` (such as `log Z`), their
independent difference cancels `c a` and upper-bounds `u - l`. -/
@[trust_claim] theorem upperBoundReal_sub_cancel_const {u l c : α → Carrier}
    {estU : RealBoundEstimator source tables₁} {estL : RealBoundEstimator source tables₂}
    (probU : ∀ a, Measure.IsProbability (estU.draws a))
    (probL : ∀ a, Measure.IsProbability (estL.draws a))
    (hU : upperBoundReal (fun a => Dedekind.add (u a) (c a)) estU)
    (hL : lowerBoundReal (fun a => Dedekind.add (l a) (c a)) estL) :
    upperBoundReal (fun a => Dedekind.sub (u a) (l a)) (estU.subProd estL probU probL) := by
  have subBound := upperBoundReal_sub_prod probU probL hU hL
  refine upperBoundReal_mono (fun a => ?_) subBound
  rw [cancel_normalizer_pointwise]
  exact Dedekind.le_refl _

end NormalizerCancellation

section AnswerCombinators

variable {X : Type} {α τ τ₁ τ₂ : Type} {source : Space α}
  {tables : Space τ} {tables₁ : Space τ₁} {tables₂ : Space τ₂}
  {S : Answer.Subject X} {program : Answer.Src S}

/-- Weaken an unbiased real-estimator answer into an `upperBoundReal` answer
with the exact same exhibit. -/
@[macro_inline, trust_claim] def answerUnbiasedToUpperBound
    {anchor : Request X} {delivery : Request.Interface (RealBoundEstimator source tables)}
    {targetToReal : Request.Wit anchor → (α → Carrier)}
    (answer : Answer S
      (Guarantee.qualify anchor delivery fun w est => unbiasedReal (targetToReal w) est) program) :
    Answer S
      (Guarantee.qualify anchor delivery fun w est => upperBoundReal (targetToReal w) est)
      program :=
  answer.weakenQualification fun _ _ proof => unbiasedReal_to_upperBoundReal proof

/-- Weaken an unbiased real-estimator answer into a `lowerBoundReal` answer
with the exact same exhibit. -/
@[macro_inline, trust_claim] def answerUnbiasedToLowerBound
    {anchor : Request X} {delivery : Request.Interface (RealBoundEstimator source tables)}
    {targetToReal : Request.Wit anchor → (α → Carrier)}
    (answer : Answer S
      (Guarantee.qualify anchor delivery fun w est => unbiasedReal (targetToReal w) est) program) :
    Answer S
      (Guarantee.qualify anchor delivery fun w est => lowerBoundReal (targetToReal w) est)
      program :=
  answer.weakenQualification fun _ _ proof => unbiasedReal_to_lowerBoundReal proof

/-- Pair two delivery interfaces into a product interface for `Sandwich`
answers. -/
@[implicit_reducible, trust_claim] def pairInterface {W₁ W₂ : Type}
    (left : Request.Interface W₁) (right : Request.Interface W₂) :
    Request.Interface (W₁ × W₂) where
  Exhibit := Request.Exh left × Request.Exh right
  realizes exh wit := Request.Realizes left exh.1 wit.1 ∧ Request.Realizes right exh.2 wit.2

/-- Combine a lower-bound `Answer` and an upper-bound `Answer` for the same
source and extended-real anchor into a certified `sandwichEReal` `Answer`. -/
@[macro_inline, trust_claim] def answerSandwichEReal
    {anchor : Request X}
    {deliveryL : Request.Interface (RealBoundEstimator source tables₁)}
    {deliveryU : Request.Interface (RealBoundEstimator source tables₂)}
    {targetToEReal : Request.Wit anchor → (α → EReal)}
    (uniqueWitness : ∀ target w₁ w₂,
      Request.Sat anchor target w₁ → Request.Sat anchor target w₂ →
      targetToEReal w₁ = targetToEReal w₂)
    (lower : Answer S
      (Guarantee.qualify anchor deliveryL fun w est => lowerBoundEReal (targetToEReal w) est)
      program)
    (upper : Answer S
      (Guarantee.qualify anchor deliveryU fun w est => upperBoundEReal (targetToEReal w) est)
      program) :
    Answer S
      (Guarantee.qualify anchor (pairInterface deliveryL deliveryU)
        fun w pair => sandwichEReal (targetToEReal w) pair)
      program where
  exhibit := (lower.exhibit, upper.exhibit)
  holds := by
    obtain ⟨tL, estL, denL, ⟨wL, satL, loL⟩, realL⟩ := lower.holds
    obtain ⟨tU, estU, denU, ⟨wU, satU, hiU⟩, realU⟩ := upper.holds
    have sameT : tL = tU := S.functional denL denU
    subst sameT
    have sameVal : targetToEReal wL = targetToEReal wU := uniqueWitness tL wL wU satL satU
    refine ⟨tL, (estL, estU), denL, ⟨wL, satL, loL, ?_⟩, realL, realU⟩
    rw [sameVal]
    exact hiU

/-- Combine a lower-bound `Answer` and an upper-bound `Answer` for the same
source and extended-real anchor (with `Unit ⊕ ℝ` exhibits) into a certified
`sandwichExt` `Answer`. -/
@[macro_inline, trust_claim] def answerSandwichExt
    {anchor : Request X}
    {deliveryL : Request.Interface (ExtBoundEstimator source tables₁)}
    {deliveryU : Request.Interface (ExtBoundEstimator source tables₂)}
    {targetToEReal : Request.Wit anchor → (α → EReal)}
    (uniqueWitness : ∀ target w₁ w₂,
      Request.Sat anchor target w₁ → Request.Sat anchor target w₂ →
      targetToEReal w₁ = targetToEReal w₂)
    (lower : Answer S
      (Guarantee.qualify anchor deliveryL fun w est => lowerBoundExt (targetToEReal w) est)
      program)
    (upper : Answer S
      (Guarantee.qualify anchor deliveryU fun w est => upperBoundExt (targetToEReal w) est)
      program) :
    Answer S
      (Guarantee.qualify anchor (pairInterface deliveryL deliveryU)
        fun w pair => sandwichExt (targetToEReal w) pair)
      program where
  exhibit := (lower.exhibit, upper.exhibit)
  holds := by
    obtain ⟨tL, estL, denL, ⟨wL, satL, loL⟩, realL⟩ := lower.holds
    obtain ⟨tU, estU, denU, ⟨wU, satU, hiU⟩, realU⟩ := upper.holds
    have sameT : tL = tU := S.functional denL denU
    subst sameT
    have sameVal : targetToEReal wL = targetToEReal wU := uniqueWitness tL wL wU satL satU
    refine ⟨tL, (estL, estU), denL, ⟨wL, satL, loL, ?_⟩, realL, realU⟩
    rw [sameVal]
    exact hiU

end AnswerCombinators

end RePPL.Inference.Core.Bounds
