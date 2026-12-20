module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Density.Calibration.Pivotal
public import RePPL.Inference.Density.Log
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

namespace RePPL.Inference.Density.Calibration

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.FirstOrder
open RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Kernel
open Probability Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure Probability.Measure.Real
open Probability.Inference
open Probability.Statistics.SimultaneousECDF

/-- Scalar identity score `z ↦ z` on `ℝ` (marginal SBC on a 1D parameter). -/
def realScore {context : Ctx} {X : Ty} : CalibrationScore context X (.real .all) where
  value := ch% latent ⊢ latent
  pure := by simp [Syntax.Core.Pure, Phrase.admitted, total_reads]

/-- Domain-widened real scalar score `z : ℝ_d ↦ (z : ℝ)` for any real domain `d`. -/
def domainRealScore {context : Ctx} {X : Ty} (d : Domain) :
    CalibrationScore context X (.real d) where
  value := ch% latent ⊢ toReal latent
  pure := by simp [Syntax.Core.Pure, Phrase.admitted, total_reads]

/-- Boolean indicator score `z : Bool ↦ if z then 1 else 0` (discrete binary SBC). -/
def boolScore {context : Ctx} {X : Ty} : CalibrationScore context X .bool where
  value := ch% latent ⊢ if latent then 1 else 0
  pure := by simp [Syntax.Core.Pure, Phrase.admitted, total_reads]

/-- Natural-number numeric score `z : Nat ↦ (z : ℝ)`. -/
def natScore {context : Ctx} {X : Ty} : CalibrationScore context X .nat where
  value := ch% latent ⊢ toReal latent
  pure := by simp [Syntax.Core.Pure, Phrase.admitted, total_reads]

/-- Coordinate projection score `z : ℝ^[n] ↦ z[i]` (Talts et al. 2018 marginal SBC). -/
def projScore {context : Ctx} {X : Ty} (n : Nat) (i : Fin n) :
    CalibrationScore context X (.tensor [n] (.real .all)) where
  value := ch% latent ⊢ latent[(i : Fin [n])]
  pure := by simp [Syntax.Core.Pure, Phrase.admitted, total_reads]

/-- General tensor coordinate projection score `z : ℝ_d^[shape] ↦ (z[idx] : ℝ)`
for any static shape `shape` and real domain `d`. -/
def tensorProjScore {context : Ctx} {X : Ty} {shape : Shape} {d : Domain}
    (idx : Shape.Index shape) :
    CalibrationScore context X (.tensor shape (.real d)) where
  value := ch% latent ⊢ toReal latent[(idx : Fin shape)]
  pure := by simp [Syntax.Core.Pure, Phrase.admitted, total_reads]

/-- Substitution replacing the head latent variable `Z` with a pure projection
`proj : Val (Z' :: X :: context) Z`. -/
def substHead {context : Ctx} {X Z Z' : Ty}
    (proj : Val (Z' :: X :: context) Z) :
    Substitution (Z :: X :: context) (Z' :: X :: context)
  | _, .head => proj
  | _, .tail v => .var (.tail v)

/-- Pull back a `CalibrationScore` along any pure projection `f(z', x, γ) : Z`. -/
def compScore {context : Ctx} {X Z Z' : Ty}
    (proj : Val (Z' :: X :: context) Z) (hproj : Syntax.Core.Pure proj)
    (score : CalibrationScore context X Z) :
    CalibrationScore context X Z' where
  value := score.value.subst (substHead proj)
  pure := Phrase.admitted_subst score.value (fun {ty} v hv => by
    cases v with
    | head => exact hproj
    | tail w => exact hv) score.pure

/-- First-component projection combinator on a product latent type `Z₁ × Z₂`. -/
def fstScore {context : Ctx} {X Z₁ Z₂ : Ty}
    (z1FO : Syntax.FirstOrder Z₁) (z2FO : Syntax.FirstOrder Z₂)
    (score : CalibrationScore context X Z₁) :
    CalibrationScore context X (.product Z₁ Z₂) :=
  compScore (ch% pair ⊢ pair.1)
    (by simp [Syntax.Core.Pure, Phrase.admitted, z1FO.total, z2FO.total,
      (Syntax.FirstOrder.product z1FO z2FO).total])
    score

/-- Second-component projection combinator on a product latent type `Z₁ × Z₂`. -/
def sndScore {context : Ctx} {X Z₁ Z₂ : Ty}
    (z1FO : Syntax.FirstOrder Z₁) (z2FO : Syntax.FirstOrder Z₂)
    (score : CalibrationScore context X Z₂) :
    CalibrationScore context X (.product Z₁ Z₂) :=
  compScore (ch% pair ⊢ pair.2)
    (by simp [Syntax.Core.Pure, Phrase.admitted, z1FO.total, z2FO.total,
      (Syntax.FirstOrder.product z1FO z2FO).total])
    score

/-- Wrap any pure real-valued log-density expression `Val (Z :: X :: context) (.real .all)`
(such as a `PositiveLogDensity` exhibit) directly as a `CalibrationScore`. -/
def realLogScore {context : Ctx} {X Z : Ty}
    (logVal : Val (Z :: X :: context) (.real .all)) (hpure : Syntax.Core.Pure logVal) :
    CalibrationScore context X Z where
  value := logVal
  pure := hpure

/-- Pure algebraic order-preserving embedding of extended log-densities
`Unit ⊕ ℝ` (`-∞` represented by `.inl ()`, finite `r ∈ ℝ` by `.inr r`) into `ℝ`:
maps `.inl () ↦ -2` and `.inr r ↦ r / (1 + |r|) ∈ (-1, 1)`. Avoids clipping,
transcendental overflow/underflow, and awaiting native Choir ops while preserving
the exact extended-real order. -/
def embedExtendedLog {context : Ctx} (v : Val context (.sum .unit (.real .all))) :
    Val context (.real .all) :=
  ch% match v with
    | none => -2
    | some value => value / ((1 : ℝ>0) + toNNReal |value|)

@[trust_claim] theorem embedExtendedLog_pure {context : Ctx}
    {v : Val context (.sum .unit (.real .all))} (hv : Syntax.Core.Pure v) :
    Syntax.Core.Pure (embedExtendedLog v) := by
  simp [embedExtendedLog, Syntax.Core.Pure, Phrase.admitted, hv, total_reads]

/-- Semantic extended-real order on `Unit ⊕ Carrier`, with `.inl ()` representing `-∞`. -/
def extendedLogLt : Unit ⊕ Carrier → Unit ⊕ Carrier → Prop
  | .inl (), .inr _ => True
  | .inr a, .inr b => lt a b
  | _, .inl () => False

/-- Semantic value of `embedExtendedLog` on `Unit ⊕ Carrier`. -/
noncomputable def embedExtendedLogVal : Unit ⊕ Carrier → Carrier
  | .inl () => selection.ofRat (-2)
  | .inr r =>
      let absR := if Carrier.Base.base.lt r zero then neg r else r
      let denom := add (NNReal.ofReal absR).val one
      div r denom

private theorem absR_eq_nonneg (r : Carrier) (hr : le zero r) :
    (NNReal.ofReal (if Carrier.Base.base.lt r zero then neg r else r)).val = r := by
  have hnotlt : Carrier.Base.base.lt r zero = false := by
    simp only [Carrier.Base.base, Measure.boolIndicator, decide_eq_false_iff_not]
    intro hlt
    exact hlt.2 hr
  rw [hnotlt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact NNReal.toReal_ofReal hr

private theorem absR_eq_neg (r : Carrier) (hr : lt r zero) :
    (NNReal.ofReal (if Carrier.Base.base.lt r zero then neg r else r)).val = neg r := by
  have hlt : Carrier.Base.base.lt r zero = true := by
    simp only [Carrier.Base.base, Measure.boolIndicator, decide_eq_true_eq]
    exact hr
  rw [hlt]
  simp only [↓reduceIte]
  have hpos : le zero (neg r) := by
    have h := (neg_lt_neg_iff (left := r) (right := zero)).mpr hr
    rw [neg_zero] at h
    exact h.1
  exact NNReal.toReal_ofReal hpos

private theorem zero_lt_one_real : lt zero one := by
  rw [← ofRat_zero, ← ofRat_one]
  exact (ofRat_lt_iff 0 1).mpr (by decide)

private theorem denom_pos (r : Carrier) :
    lt zero (add (NNReal.ofReal (if Carrier.Base.base.lt r zero then neg r else r)).val one) := by
  have hnn : le zero (NNReal.ofReal (if Carrier.Base.base.lt r zero then neg r else r)).val :=
    (NNReal.ofReal _).property
  have h1 : lt zero one := zero_lt_one_real
  have h2 : le one (add (NNReal.ofReal (if Carrier.Base.base.lt r zero then neg r else r)).val one) := by
    simpa [zero_add] using add_le_add_right_iff (shift := one).mpr hnn
  exact ⟨le_trans h1.1 h2, fun rev => h1.2 (le_trans h2 rev)⟩

private theorem ofRat_neg_two_lt_neg_one :
    lt (selection.ofRat (-2)) (neg one) := by
  have hneg1 : neg one = selection.ofRat (-1) := by
    rw [ofRat_neg, ofRat_one]
  rw [hneg1]
  exact (ofRat_lt_iff (-2) (-1)).mpr (by decide)

private theorem neg_one_lt_embed_inr (r : Carrier) :
    lt (neg one) (embedExtendedLogVal (.inr r)) := by
  unfold embedExtendedLogVal
  let d := add (NNReal.ofReal (if Carrier.Base.base.lt r zero then neg r else r)).val one
  have hd : lt zero d := denom_pos r
  have hdnz : d ≠ zero := (positive_iff_nonnegative_and_nonzero.mp hd).2
  suffices hmul : lt (mul (neg one) d) r by
    have h := mul_lt_mul_positive_right hmul (inverse_of_positive_positive hd)
    rw [mul_assoc, mul_inverse_cancel hdnz, mul_one] at h
    exact h
  have hleft : mul (neg one) d = neg d := by
    rw [neg_mul, one_mul]
  rw [hleft]
  rcases le_total zero r with hr | hr
  · have hneg : lt (neg d) zero := by
      have h := (neg_lt_neg_iff (left := zero) (right := d)).mpr hd
      rwa [neg_zero] at h
    exact ⟨le_trans hneg.1 hr, fun rev => hneg.2 (le_trans hr rev)⟩
  · by_cases heq : r = zero
    · subst heq
      have h := (neg_lt_neg_iff (left := zero) (right := d)).mpr hd
      rwa [neg_zero] at h
    · have hlt0 : lt r zero := ⟨hr, fun rev => heq (le_antisymm hr rev)⟩
      have hd_eq : d = add (neg r) one := by
        show add (NNReal.ofReal (if Carrier.Base.base.lt r zero then neg r else r)).val one = _
        rw [absR_eq_neg r hlt0]
      rw [hd_eq]
      have hlt : lt (neg (add (neg r) one)) (neg (neg r)) := by
        refine (neg_lt_neg_iff).mpr ?_
        have h := add_lt_add_left (neg r) zero_lt_one_real
        rwa [add_zero] at h
      rwa [neg_neg] at hlt

private theorem embed_inr_lt_inr_iff (a b : Carrier) :
    lt (embedExtendedLogVal (.inr a)) (embedExtendedLogVal (.inr b)) ↔ lt a b := by
  unfold embedExtendedLogVal
  let da := add (NNReal.ofReal (if Carrier.Base.base.lt a zero then neg a else a)).val one
  let db := add (NNReal.ofReal (if Carrier.Base.base.lt b zero then neg b else b)).val one
  have hda : lt zero da := denom_pos a
  have hdb : lt zero db := denom_pos b
  have hdanz : da ≠ zero := (positive_iff_nonnegative_and_nonzero.mp hda).2
  have hdbnz : db ≠ zero := (positive_iff_nonnegative_and_nonzero.mp hdb).2
  have hcross : lt (div a da) (div b db) ↔ lt (mul a db) (mul b da) := by
    have hpos : lt zero (mul da db) := mul_positive hda hdb
    constructor
    · intro h
      have h1 := mul_lt_mul_positive_right h hpos
      have hL : mul (div a da) (mul da db) = mul a db := by
        rw [← mul_assoc, div_mul_cancel a hdanz]
      have hR : mul (div b db) (mul da db) = mul b da := by
        rw [mul_comm da db, ← mul_assoc, div_mul_cancel b hdbnz]
      rwa [hL, hR] at h1
    · intro h
      have h1 := mul_lt_mul_positive_right h (inverse_of_positive_positive hpos)
      have hinv : inverse (mul da db) = mul (inverse da) (inverse db) :=
        inverse_mul hdanz hdbnz
      have hL : mul (mul a db) (inverse (mul da db)) = div a da := by
        rw [hinv, mul_comm (inverse da) (inverse db), ← mul_assoc, mul_assoc a db (inverse db),
          mul_inverse_cancel hdbnz, mul_one]
        rfl
      have hR : mul (mul b da) (inverse (mul da db)) = div b db := by
        rw [hinv, ← mul_assoc, mul_assoc b da (inverse da),
          mul_inverse_cancel hdanz, mul_one]
        rfl
      rwa [hL, hR] at h1
  change lt (div a da) (div b db) ↔ lt a b
  rw [hcross]
  rcases le_total zero a with ha | ha
  · have hda_eq : da = add a one := by
      show add (NNReal.ofReal (if Carrier.Base.base.lt a zero then neg a else a)).val one = _
      rw [absR_eq_nonneg a ha]
    rcases le_total zero b with hb | hb
    · have hdb_eq : db = add b one := by
        show add (NNReal.ofReal (if Carrier.Base.base.lt b zero then neg b else b)).val one = _
        rw [absR_eq_nonneg b hb]
      rw [hda_eq, hdb_eq, mul_add, mul_add, mul_one, mul_one, mul_comm b a]
      exact add_lt_add_left_iff
    · by_cases hbe : b = zero
      · subst hbe
        have hdb_eq : db = add zero one := by
          show add (NNReal.ofReal (if Carrier.Base.base.lt zero zero then neg zero else zero)).val one = _
          rw [absR_eq_nonneg zero (le_refl zero)]
        rw [hda_eq, hdb_eq, zero_add, mul_one, zero_mul]
      · have hblt : lt b zero := ⟨hb, fun rev => hbe (le_antisymm hb rev)⟩
        have hba : lt b a := ⟨le_trans hb ha, fun rev => hblt.2 (le_trans ha rev)⟩
        have hmulL : le zero (mul a db) := mul_nonnegative ha hdb.1
        have hmulR : lt (mul b da) zero := by
          have h := mul_lt_mul_positive_right hblt hda
          rwa [zero_mul] at h
        constructor
        · intro h; exact False.elim (hmulR.2 (le_trans hmulL h.1))
        · intro h; exact False.elim (hba.2 h.1)
  · by_cases hae : a = zero
    · subst hae
      have hda_eq : da = one := by
        show add (NNReal.ofReal (if Carrier.Base.base.lt zero zero then neg zero else zero)).val one = _
        rw [absR_eq_nonneg zero (le_refl zero), zero_add]
      rw [hda_eq, zero_mul, mul_one]
    · have halt : lt a zero := ⟨ha, fun rev => hae (le_antisymm ha rev)⟩
      have hda_eq : da = add (neg a) one := by
        show add (NNReal.ofReal (if Carrier.Base.base.lt a zero then neg a else a)).val one = _
        rw [absR_eq_neg a halt]
      rcases le_total zero b with hb | hb
      · have hab : lt a b := ⟨le_trans ha hb, fun rev => halt.2 (le_trans hb rev)⟩
        have hmulL : lt (mul a db) zero := by
          have h := mul_lt_mul_positive_right halt hdb
          rwa [zero_mul] at h
        have hmulR : le zero (mul b da) := mul_nonnegative hb hda.1
        have hmulLt : lt (mul a db) (mul b da) :=
          ⟨le_trans hmulL.1 hmulR, fun rev => hmulL.2 (le_trans hmulR rev)⟩
        exact ⟨fun _ => hab, fun _ => hmulLt⟩
      · by_cases hbe : b = zero
        · subst hbe
          have hdb_eq : db = one := by
            show add (NNReal.ofReal (if Carrier.Base.base.lt zero zero then neg zero else zero)).val one = _
            rw [absR_eq_nonneg zero (le_refl zero), zero_add]
          rw [hdb_eq, mul_one, zero_mul]
        · have hblt : lt b zero := ⟨hb, fun rev => hbe (le_antisymm hb rev)⟩
          have hdb_eq : db = add (neg b) one := by
            show add (NNReal.ofReal (if Carrier.Base.base.lt b zero then neg b else b)).val one = _
            rw [absR_eq_neg b hblt]
          rw [hda_eq, hdb_eq, mul_add, mul_add, mul_one, mul_one,
            mul_neg, mul_neg, mul_comm b a]
          exact add_lt_add_left_iff

/-- Exact order-isomorphism theorem for `embedExtendedLog`: `embedExtendedLogVal`
strictly preserves the extended-real order on `Unit ⊕ ℝ` (`-∞ < r` for every
`r ∈ ℝ`, `-∞` ties with `-∞`, and `a < b ↔ f(a) < f(b)` on finite reals), with
zero clipping bugs. -/
@[trust_claim] theorem embedExtendedLogVal_lt_iff (a b : Unit ⊕ Carrier) :
    lt (embedExtendedLogVal a) (embedExtendedLogVal b) ↔ extendedLogLt a b := by
  cases a with
  | inl u =>
      cases u
      cases b with
      | inl v =>
          cases v
          simp only [extendedLogLt]
          exact ⟨fun h => h.2 (le_refl _), False.elim⟩
      | inr r =>
          simp only [extendedLogLt]
          exact ⟨fun _ => trivial, fun _ => lt_trans ofRat_neg_two_lt_neg_one (neg_one_lt_embed_inr r)⟩
  | inr r =>
      cases b with
      | inl v =>
          cases v
          simp only [extendedLogLt]
          have hgt := lt_trans ofRat_neg_two_lt_neg_one (neg_one_lt_embed_inr r)
          exact ⟨fun h => hgt.2 h.1, False.elim⟩
      | inr s =>
          exact embed_inr_lt_inr_iff r s

/-- Semantic evaluation of `embedExtendedLog` equals `embedExtendedLogVal`. -/
@[trust_claim] theorem embedExtendedLog_eval {context : Ctx}
    {v : Val context (.sum .unit (.real .all))} (hv : Syntax.Core.Pure v)
    (ρ : Env Carrier.Base.base context) :
    ((embedExtendedLog v).eval Carrier.Base.base (embedExtendedLog_pure hv) ρ).val =
      embedExtendedLogVal (Sum.map id Subtype.val (v.eval Carrier.Base.base hv ρ)) := by
  simp only [embedExtendedLog, phrase_eval]
  cases v.eval Carrier.Base.base hv ρ with
  | inl u => cases u; rfl
  | inr r =>
      simp only [Sum.map, Sum.elim, Function.comp, embedExtendedLogVal, LiteralForm.denote,
        BinaryOp.eval, UnaryOp.eval, Var.get]
      have hDiv : ∀ (x : Carrier) (v : Carrier.Base.base.real)
          (h : Carrier.Base.base.In .nonzero v),
          Carrier.Base.base.div x ⟨v, h⟩ = div x v := fun _ _ _ => rfl
      have hAdd : ∀ x y, Carrier.Base.base.add x y = add x y := fun _ _ => rfl
      have hClamp : ∀ x, Carrier.Base.base.clamp x = (NNReal.ofReal x).val := fun _ => rfl
      have hRat1 : Carrier.Base.base.rat 1 = one := ofRat_one
      rw [hDiv, hAdd, hClamp, hRat1, add_comm one]
      refine congrArg (fun t => div r.val (add (NNReal.ofReal t).val one)) ?_
      have hCond : Carrier.Base.base.lt r.val (Carrier.Base.base.rat 0) =
          Carrier.Base.base.lt r.val zero :=
        congrArg (Carrier.Base.base.lt r.val) ofRat_zero
      generalize hEq : Carrier.Base.base.lt r.val (Carrier.Base.base.rat 0) = b
      rw [hEq] at hCond
      rw [← hCond]
      cases b <;> rfl

/-- Wrap any pure extended log-density expression `Val (Z :: X :: context) (.sum .unit (.real .all))`
(such as a general `LogDensity` exhibit supporting discrete or bounded-support
models) into a `CalibrationScore` via `embedExtendedLog`. -/
def extendedLogScore {context : Ctx} {X Z : Ty}
    (logVal : Val (Z :: X :: context) (.sum .unit (.real .all))) (hpure : Syntax.Core.Pure logVal) :
    CalibrationScore context X Z where
  value := embedExtendedLog logVal
  pure := embedExtendedLog_pure hpure

/-- Substitution running a reference-point sampler `R : (X :: context) ⊢ Prob Z`
inside context `(Z × X) :: context` at `x = snd zx`. -/
def tarpRefSub {context : Ctx} {Z X : Ty} :
    Substitution (X :: context) (.product Z X :: context) :=
  Assignment.substitution (.cons (.snd (.var .head))
    (.base (Substitution.ofRenaming (Renaming.weaken _))))

@[trust_claim] theorem tarpRefSub_pure {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    ∀ {ty : Ty} (v : Var (X :: context) ty),
      Syntax.Core.Pure (tarpRefSub (context := context) (Z := Z) (X := X) v)
  | _, .head => by
      simp [tarpRefSub, Assignment.substitution, Syntax.Core.Pure,
        Phrase.admitted, zFO.total, xFO.total,
        (Syntax.FirstOrder.product zFO xFO).total]
  | _, .tail v => by
      simp [tarpRefSub, Assignment.substitution, Assignment.get,
        Syntax.Core.Pure, Phrase.admitted, Substitution.ofRenaming, (FirstOrderContext.lookup e v).total]

@[trust_claim] theorem tarpRefSub_safe {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    ∀ {ty : Ty} (v : Var (X :: context) ty),
      Safe (tarpRefSub (context := context) (Z := Z) (X := X) v) Measure.Set.univ :=
  fun v => Safe.of_pure (tarpRefSub_pure e zFO xFO v) _

/-- Substitution running a candidate sampler `Q : (X :: context) ⊢ Prob Z`
inside extended TARP context `(X × Z) :: context` at `x = fst (x, z_ref)`. -/
def tarpCandSub {context : Ctx} {Z X : Ty} :
    Substitution (X :: context) (.product X Z :: context) :=
  Assignment.substitution (.cons (.fst (.var .head))
    (.base (Substitution.ofRenaming (Renaming.weaken _))))

@[trust_claim] theorem tarpCandSub_pure {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    ∀ {ty : Ty} (v : Var (X :: context) ty),
      Syntax.Core.Pure (tarpCandSub (context := context) (Z := Z) (X := X) v)
  | _, .head => by
      simp [tarpCandSub, Assignment.substitution, Syntax.Core.Pure,
        Phrase.admitted, zFO.total, xFO.total,
        (Syntax.FirstOrder.product xFO zFO).total]
  | _, .tail v => by
      simp [tarpCandSub, Assignment.substitution, Assignment.get,
        Syntax.Core.Pure, Phrase.admitted, Substitution.ofRenaming, (FirstOrderContext.lookup e v).total]

@[trust_claim] theorem tarpCandSub_safe {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    ∀ {ty : Ty} (v : Var (X :: context) ty),
      Safe (tarpCandSub (context := context) (Z := Z) (X := X) v) Measure.Set.univ :=
  fun v => Safe.of_pure (tarpCandSub_pure e zFO xFO v) _

/-- TARP auxiliary context extension (Lemos et al. 2023): draws `(z₀, x) ← P`,
then draws a random reference point `z_ref ← R(x)` conditionally independent of
`z₀` given `x`, and returns `(z₀, (x, z_ref))`. -/
def tarpJoint {context : Ctx} {Z X : Ty}
    (joint : Code context .prob (.product Z X))
    (refSampler : Code (X :: context) .prob Z) :
    Code context .prob (.product Z (.product X Z)) :=
  ch% do
    let sample ← joint
    let reference ← refSampler sample.2
    return (sample.1, (sample.2, reference))

/-- TARP candidate lift: given extended context `(x, z_ref)`, ignores `z_ref`
and samples `z ← Q(x)`. -/
def tarpCandidate {context : Ctx} {Z X : Ty}
    (candidate : Code (X :: context) .prob Z) :
    Code (.product X Z :: context) .prob Z := ch% pair ⊢ candidate pair.1

private theorem tarpRetVal_pure {context : Ctx} {Z X : Ty}
    (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    Syntax.Core.Pure (Val.pair (Val.fst (Val.var (context := Z :: .product Z X :: context) (.tail .head)))
      (Val.pair (Val.snd (Val.var (.tail .head))) (Val.var .head))) := by
  simp [Syntax.Core.Pure, Phrase.admitted, zFO.total, xFO.total,
    (Syntax.FirstOrder.product zFO xFO).total]

/-- Safety of `tarpJoint`. -/
@[trust_claim] theorem tarpJoint_safe {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {joint : Code context .prob (.product Z X)}
    {refSampler : Code (X :: context) .prob Z}
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (refSafe : FirstOrderInterpretation (.cons xFO e) zFO refSampler) :
    FirstOrderInterpretation e (.product zFO (.product xFO zFO))
      (tarpJoint joint refSampler) :=
  jointSafe.bind
    ((refSafe.subst (.cons (.product zFO xFO) e) tarpRefSub (tarpRefSub_safe e zFO xFO)).bind
      (FirstOrderInterpretation.ret (tarpRetVal_pure zFO xFO)))

/-- Safety of `tarpCandidate`. -/
@[trust_claim] theorem tarpCandidate_safe {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {candidate : Code (X :: context) .prob Z}
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate) :
    FirstOrderInterpretation (.cons (.product xFO zFO) e) zFO (tarpCandidate candidate) :=
  candSafe.subst (.cons (.product xFO zFO) e) tarpCandSub (tarpCandSub_safe e zFO xFO)

/-- Conditional exchangeability preservation under TARP auxiliary reference-point
extension: drawing `z_ref ← R(x)` conditionally independent of `(z₀, z₁..z_L)`
given `x` preserves `PosteriorAgreementAt`. -/
@[trust_claim] theorem tarp_posteriorAgreement {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {joint : Code context .prob (.product Z X)}
    {candidate refSampler : Code (X :: context) .prob Z}
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (refSafe : FirstOrderInterpretation (.cons xFO e) zFO refSampler)
    (ρ : Env Carrier.Base.base context)
    (agree : PosteriorAgreementAt (jointSafe.kernel ρ)
      (candSafe.kernel.precomp (fun x => (x, ρ))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space ρ)))) :
    PosteriorAgreementAt ((tarpJoint_safe e zFO xFO jointSafe refSafe).kernel ρ)
      ((tarpCandidate_safe e zFO xFO candSafe).kernel.precomp (fun xz => (xz, ρ))
        (Space.pair_measurable (MeasurableMap.identity (Space.product xFO.space zFO.space))
          (MeasurableMap.constant (Space.product xFO.space zFO.space) e.space ρ))) := by
  obtain ⟨conditional, hCond, disint, agreeAE⟩ := agree
  let refKern : Kernel xFO.space zFO.space :=
    refSafe.kernel.precomp (fun x => (x, ρ))
      (Space.pair_measurable (MeasurableMap.identity xFO.space)
        (MeasurableMap.constant xFO.space e.space ρ))
  have hRefProb : ∀ x, Measure.IsProbability (refKern x) :=
    fun x => refSafe.kernel_isProbability (x, ρ)
  have hRefSFin : Kernel.IsSFinite refKern := Kernel.IsSFinite.ofMarkov hRefProb
  let extCond : Kernel (Space.product xFO.space zFO.space) zFO.space :=
    conditional.precomp Prod.fst (Space.first_measurable xFO.space zFO.space)
  have hExtCond : ∀ xz, Measure.IsProbability (extCond xz) := fun xz => hCond xz.1
  let eZX := FirstOrderContext.cons (.product zFO xFO) e
  have hRefSub : FirstOrderInterpretation eZX zFO (refSampler.subst tarpRefSub) :=
    refSafe.subst eZX tarpRefSub (tarpRefSub_safe e zFO xFO)
  have hRefSubKern : ∀ zx, hRefSub.kernel (zx, ρ) = refKern zx.2 := by
    intro zx
    rw [FirstOrderInterpretation.kernel_subst_apply hRefSub refSafe
      (tarpRefSub_pure e zFO xFO) (tarpRefSub_safe e zFO xFO)]
    have henv : tarpRefSub.eval Carrier.Base.base (tarpRefSub_pure e zFO xFO) (zx, ρ) = (zx.2, ρ) := by
      let envZX : Env Carrier.Base.base (.product Z X :: context) := (zx, ρ)
      change (Phrase.eval Carrier.Base.base (Val.snd (Val.var .head)) _ envZX,
        Env.tabulate Carrier.Base.base fun v =>
          Phrase.eval Carrier.Base.base (Val.var (.tail v)) _ envZX) = (zx.2, ρ)
      simp only [phrase_eval, Var.get, envZX]
      exact congrArg (Prod.mk zx.2) (Env.tabulate_get Carrier.Base.base ρ)
    rw [henv]
    rfl
  have hTarpApply : ∀ E, (Space.product zFO.space (Space.product xFO.space zFO.space)).Measurable E →
      (tarpJoint_safe e zFO xFO jointSafe refSafe).kernel ρ E =
        lintegral (jointSafe.kernel ρ) (fun zx =>
          lintegral (refKern zx.2) (fun zref =>
            ennrealIndicator E (fun _ => ENNReal.one) (zx.1, (zx.2, zref)))) := by
    intro E hE
    let retSafe : FirstOrderInterpretation (.cons zFO eZX) (.product zFO (.product xFO zFO))
        (.ret (.pair (.fst (.var (.tail .head))) (.pair (.snd (.var (.tail .head))) (.var .head)))) :=
      FirstOrderInterpretation.ret (tarpRetVal_pure zFO xFO)
    have hTB := FirstOrderInterpretation.kernel_bind jointSafe (hRefSub.bind retSafe) ρ
    erw [hTB]
    rw [Measure.bind_apply _ _ hE]
    apply lintegral_congr
    intro zx
    rw [Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_bind hRefSub retSafe,
      Measure.bind_apply _ _ hE, hRefSubKern zx]
    apply lintegral_congr
    intro zref
    rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_ret_eval (tarpRetVal_pure zFO xFO)]
    simp only [phrase_eval, Var.get]
    by_cases hmem : E (zx.1, (zx.2, zref))
    · erw [Measure.dirac_apply_of_mem _ _ hE hmem, ennrealIndicator_of_mem hmem]
    · erw [Measure.dirac_apply_of_not_mem _ _ hE hmem, ennrealIndicator_of_not_mem hmem]
  have hExtMarg : Measure.secondMarginal ((tarpJoint_safe e zFO xFO jointSafe refSafe).kernel ρ) =
      (Measure.secondMarginal (jointSafe.kernel ρ)).semiproduct refKern hRefSFin := by
    apply Measure.ext
    intro F hF
    rw [Measure.secondMarginal, Measure.map_apply _ _ (Space.second_measurable _ _) hF]
    erw [hTarpApply (Set.preimage Prod.snd F)
      (Space.second_measurable zFO.space (Space.product xFO.space zFO.space) hF)]
    rw [Measure.semiproduct_apply _ _ _ hF]
    have hOuter : ENNRealMeasurable (Space.product zFO.space xFO.space)
        (fun zx => lintegral (refKern zx.2) (fun zref =>
          ennrealIndicator (Set.preimage Prod.snd F) (fun _ => ENNReal.one) (zx.1, (zx.2, zref)))) := by
      have hEq : (fun zx : Z.denote Carrier.Base.base × X.denote Carrier.Base.base =>
          lintegral (refKern zx.2) (fun zref =>
            ennrealIndicator (Set.preimage Prod.snd F) (fun _ => ENNReal.one) (zx.1, (zx.2, zref)))) =
          fun zx => refKern zx.2 (Set.preimage (fun zref => (zx.2, zref)) F) := by
        funext zx
        rw [Measure.apply_eq_lintegral_indicator _ (Kernel.pair_left_measurable zx.2 hF)]
        apply lintegral_congr
        intro zref
        rfl
      rw [hEq]
      have hInt : ENNRealMeasurable xFO.space
          (fun x => lintegral (refKern x) (fun zref =>
            ennrealIndicator F (fun _ => ENNReal.one) (x, zref))) :=
        Kernel.lintegral_measurable_joint refKern hRefSFin
          (ENNRealMeasurable.indicator hF (ENNRealMeasurable.constant _ ENNReal.one))
      have hIntEq : (fun x => lintegral (refKern x) (fun zref =>
            ennrealIndicator F (fun _ => ENNReal.one) (x, zref))) =
          fun x => refKern x (Set.preimage (fun zref => (x, zref)) F) := by
        funext x
        rw [Measure.apply_eq_lintegral_indicator _ (Kernel.pair_left_measurable x hF)]
        rfl
      rw [hIntEq] at hInt
      exact ENNRealMeasurable.comp hInt (Space.second_measurable zFO.space xFO.space)
    have hdis := congrArg (fun m => lintegral m (fun zx =>
      lintegral (refKern zx.2) (fun zref =>
        ennrealIndicator (Set.preimage Prod.snd F) (fun _ => ENNReal.one) (zx.1, (zx.2, zref)))))
      disint.symm
    refine hdis.trans ((lintegral_reverseSemiproduct (Measure.secondMarginal (jointSafe.kernel ρ))
      conditional (Kernel.IsSFinite.ofMarkov hCond) hOuter).trans ?_)
    apply lintegral_congr
    intro x
    have h2 : (fun z : Z.denote Carrier.Base.base => lintegral (refKern x) (fun zref =>
        ennrealIndicator (Set.preimage Prod.snd F) (fun _ => ENNReal.one) (z, (x, zref)))) =
        fun _ => refKern x (Set.preimage (fun zref => (x, zref)) F) := by
      funext z
      rw [Measure.apply_eq_lintegral_indicator _ (Kernel.pair_left_measurable x hF)]
      rfl
    rw [h2, lintegral_const, (hCond x).univ_eq_one, ENNReal.mul_one]
  refine ⟨extCond, hExtCond, ?_, ?_⟩
  · apply Measure.ext
    intro E hE
    rw [Measure.reverseSemiproduct_apply _ _ _ hE, hExtMarg]
    have hFmeas : ENNRealMeasurable (Space.product xFO.space zFO.space)
        (fun xz => extCond xz (Set.preimage (fun z => (z, xz)) E)) := by
      have hEq : (fun xz => extCond xz (Set.preimage (fun z => (z, xz)) E)) =
          fun xz => lintegral (extCond xz) (fun z =>
            ennrealIndicator E (fun _ => ENNReal.one) (z, xz)) := by
        funext xz
        rw [Measure.apply_eq_lintegral_indicator _
          (Space.pair_measurable (MeasurableMap.identity zFO.space)
            (MeasurableMap.constant zFO.space (Space.product xFO.space zFO.space) xz) hE)]
        rfl
      rw [hEq]
      exact Kernel.lintegral_measurable_joint extCond (Kernel.IsSFinite.ofMarkov hExtCond)
        (ENNRealMeasurable.comp (ENNRealMeasurable.indicator hE (ENNRealMeasurable.constant _ ENNReal.one))
          (Space.swap_measurable _ _))
    erw [lintegral_semiproduct (Measure.secondMarginal (jointSafe.kernel ρ)) refKern hRefSFin hFmeas,
      hTarpApply E hE]
    have hIndMeas : ENNRealMeasurable (Space.product (Space.product zFO.space xFO.space) zFO.space)
        (fun p => ennrealIndicator E (fun _ => ENNReal.one) (p.1.1, (p.1.2, p.2))) :=
      ENNRealMeasurable.comp (ENNRealMeasurable.indicator hE (ENNRealMeasurable.constant _ ENNReal.one))
        (Space.pair_measurable
          (MeasurableMap.comp (Space.first_measurable zFO.space xFO.space) (Space.first_measurable _ _))
          (Space.pair_measurable
            (MeasurableMap.comp (Space.second_measurable zFO.space xFO.space) (Space.first_measurable _ _))
            (Space.second_measurable _ _)))
    have hOuterMeas : ENNRealMeasurable (Space.product zFO.space xFO.space)
        (fun zx => lintegral (refKern zx.2) (fun zref =>
          ennrealIndicator E (fun _ => ENNReal.one) (zx.1, (zx.2, zref)))) :=
      Kernel.lintegral_measurable_joint
        (refKern.precomp Prod.snd (Space.second_measurable zFO.space xFO.space))
        (hRefSFin.precomp Prod.snd (Space.second_measurable zFO.space xFO.space))
        hIndMeas
    have hdis := congrArg (fun m => lintegral m (fun zx =>
      lintegral (refKern zx.2) (fun zref =>
        ennrealIndicator E (fun _ => ENNReal.one) (zx.1, (zx.2, zref))))) disint.symm
    refine Eq.trans ?_ hdis.symm
    refine Eq.trans ?_ (lintegral_reverseSemiproduct (Measure.secondMarginal (jointSafe.kernel ρ))
      conditional (Kernel.IsSFinite.ofMarkov hCond) hOuterMeas).symm
    apply lintegral_congr
    intro x
    have hSliceMeas : ENNRealMeasurable (Space.product zFO.space zFO.space)
        (fun zz => ennrealIndicator E (fun _ => ENNReal.one) (zz.1, (x, zz.2))) :=
      ENNRealMeasurable.comp (ENNRealMeasurable.indicator hE (ENNRealMeasurable.constant _ ENNReal.one))
        (Space.pair_measurable (Space.first_measurable zFO.space zFO.space)
          (Space.pair_measurable (MeasurableMap.constant _ xFO.space x)
            (Space.second_measurable zFO.space zFO.space)))
    have hTonelli := lintegral_prod_symm (conditional x) (refKern x)
      (Measure.SFinite.ofFinite (hCond x).to_finite)
      (Measure.SFinite.ofFinite (hRefProb x).to_finite)
      hSliceMeas
    have hProdFwd := lintegral_prod (conditional x) (refKern x)
      (Measure.SFinite.ofFinite (hRefProb x).to_finite) hSliceMeas
    have hLhsEq :
        lintegral (refKern x) (fun zref =>
          extCond (x, zref) (Set.preimage (fun z => (z, (x, zref))) E)) =
        lintegral (refKern x) (fun zref =>
          lintegral (conditional x) (fun z =>
            ennrealIndicator E (fun _ => ENNReal.one) (z, (x, zref)))) := by
      apply lintegral_congr
      intro zref
      exact Measure.apply_eq_lintegral_indicator (conditional x)
        (Space.pair_measurable (MeasurableMap.identity zFO.space)
          (MeasurableMap.constant zFO.space (Space.product xFO.space zFO.space) (x, zref)) hE)
    exact hLhsEq.trans (hTonelli.symm.trans hProdFwd)
  · have hFirstMarg :
        (Measure.secondMarginal ((tarpJoint_safe e zFO xFO jointSafe refSafe).kernel ρ)).map
          Prod.fst (Space.first_measurable xFO.space zFO.space) =
          Measure.secondMarginal (jointSafe.kernel ρ) := by
      rw [hExtMarg]
      apply Measure.ext
      intro A hA
      rw [Measure.map_apply _ _ (Space.first_measurable xFO.space zFO.space) hA,
        Measure.semiproduct_apply _ _ _ (Space.first_measurable xFO.space zFO.space hA)]
      have hInd : (fun x => refKern x (Set.preimage (fun zref => (x, zref)) (Set.preimage Prod.fst A))) =
          ennrealIndicator A (fun _ => ENNReal.one) := by
        funext x
        by_cases hx : A x
        · have huniv : Set.preimage (fun zref : Z.denote Carrier.Base.base => (x, zref))
              (Set.preimage Prod.fst A) = Set.univ := by
            funext zref; exact propext ⟨fun _ => trivial, fun _ => hx⟩
          rw [huniv, (hRefProb x).univ_eq_one, ennrealIndicator_of_mem hx]
        · have hempty : Set.preimage (fun zref : Z.denote Carrier.Base.base => (x, zref))
              (Set.preimage Prod.fst A) = Set.empty := by
            funext zref; exact propext ⟨fun h => hx h, False.elim⟩
          rw [hempty, Measure.empty_apply, ennrealIndicator_of_not_mem hx]
      rw [hInd, ← Measure.apply_eq_lintegral_indicator _ hA]
    have hPull := Measure.AE.of_map Prod.fst (Space.first_measurable xFO.space zFO.space)
      (hFirstMarg.symm ▸ agreeAE)
    refine hPull.mono fun xz heq => ?_
    have hCandSub := FirstOrderInterpretation.kernel_subst_apply (substitution := tarpCandSub)
      (tarpCandidate_safe e zFO xFO candSafe)
      candSafe (tarpCandSub_pure e zFO xFO) (tarpCandSub_safe e zFO xFO) (xz, ρ)
    rw [Kernel.precomp_apply]
    erw [hCandSub]
    have henv : tarpCandSub.eval Carrier.Base.base (tarpCandSub_pure e zFO xFO) (xz, ρ) = (xz.1, ρ) := by
      let envXZ : Env Carrier.Base.base (.product X Z :: context) := (xz, ρ)
      change (Phrase.eval Carrier.Base.base (Val.fst (Val.var .head)) _ envXZ,
        Env.tabulate Carrier.Base.base fun v =>
          Phrase.eval Carrier.Base.base (Val.var (.tail v)) _ envXZ) = (xz.1, ρ)
      simp only [phrase_eval, Var.get, envXZ]
      exact congrArg (Prod.mk xz.1) (Env.tabulate_get Carrier.Base.base ρ)
    rw [henv]
    exact heq

/-- 1D TARP squared distance score `(z - z_ref)²` on latent `Z = ℝ` with extended
context `(x, z_ref) : X × ℝ`. -/
def tarpSquaredDist1D {context : Ctx} {X : Ty} (xFO : Syntax.FirstOrder X) :
    CalibrationScore context (.product X (.real .all)) (.real .all) where
  value := ch% observation, latent ⊢ (latent - observation.2)²
  pure := by
    have hx := xFO.total
    have hprod := (Syntax.FirstOrder.product xFO (.real .all)).total
    simp [Syntax.Core.Pure, Phrase.admitted, hx, hprod, total_reads]

/-- `d`-dimensional vector TARP squared Euclidean distance score
`∑_{i : Fin d} (z[i] - z_ref[i])²` on `Z = ℝ^[d]` with extended context
`(x, z_ref) : X × ℝ^[d]`. -/
def tarpSquaredDistVec {context : Ctx} {X : Ty} (xFO : Syntax.FirstOrder X) (d : Nat) :
    CalibrationScore context (.product X (.tensor [d] (.real .all))) (.tensor [d] (.real .all)) where
  value := ch% observation, latent ⊢
    sum ⟨(i : Fin [d]) ↦ (latent[i] - observation.2[i])²⟩
  pure := by
    have hx := xFO.total
    have hprod := (Syntax.FirstOrder.product xFO (.tensor [d] (.real .all))).total
    simp [Syntax.Core.Pure, Phrase.admitted, hx, hprod, total_reads]

/-- General TARP calibration rule (Lemos et al. 2023): lifts `(P, Q)` with
reference-point sampler `R` and any distance score `score` on `(z, (x, z_ref))`
into a certified `PivotalUniformAnswer`. -/
@[trust_claim] def tarpExchangeability {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (L replicates : Nat)
    {joint : Code context .prob (.product Z X)}
    {candidate refSampler : Code (X :: context) .prob Z}
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (refSafe : FirstOrderInterpretation (.cons xFO e) zFO refSampler)
    (score : CalibrationScore context (.product X Z) Z) :
    PivotalUniformAnswer e zFO (.product xFO zFO) L replicates
      ⟨tarpJoint joint refSampler, tarpCandidate candidate, score⟩ :=
  rankExchangeability e zFO (.product xFO zFO) L replicates
    ⟨tarpJoint joint refSampler, tarpCandidate candidate, score⟩
    (tarpJoint_safe e zFO xFO jointSafe refSafe) (tarpCandidate_safe e zFO xFO candSafe)

/-- 1D TARP rule using squared distance `(z - z_ref)²`. -/
@[trust_claim] def tarp1DExchangeability {context : Ctx} {X : Ty}
    (e : FirstOrderContext context) (xFO : Syntax.FirstOrder X)
    (L replicates : Nat)
    {joint : Code context .prob (.product (.real .all) X)}
    {candidate refSampler : Code (X :: context) .prob (.real .all)}
    (jointSafe : FirstOrderInterpretation e (.product (.real .all) xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) (.real .all) candidate)
    (refSafe : FirstOrderInterpretation (.cons xFO e) (.real .all) refSampler) :
    PivotalUniformAnswer e (.real .all) (.product xFO (.real .all)) L replicates
      ⟨tarpJoint joint refSampler, tarpCandidate candidate, tarpSquaredDist1D xFO⟩ :=
  tarpExchangeability e (.real .all) xFO L replicates jointSafe candSafe refSafe (tarpSquaredDist1D xFO)

/-- `d`-dimensional vector TARP rule using squared Euclidean distance
`∑_i (z[i] - z_ref[i])²`. -/
@[trust_claim] def tarpVecExchangeability {context : Ctx} {X : Ty}
    (e : FirstOrderContext context) (xFO : Syntax.FirstOrder X)
    (d L replicates : Nat)
    {joint : Code context .prob (.product (.tensor [d] (.real .all)) X)}
    {candidate refSampler : Code (X :: context) .prob (.tensor [d] (.real .all))}
    (jointSafe : FirstOrderInterpretation e (.product (.tensor [d] (.real .all)) xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) (.tensor [d] (.real .all)) candidate)
    (refSafe : FirstOrderInterpretation (.cons xFO e) (.tensor [d] (.real .all)) refSampler) :
    PivotalUniformAnswer e (.tensor [d] (.real .all)) (.product xFO (.tensor [d] (.real .all))) L replicates
      ⟨tarpJoint joint refSampler, tarpCandidate candidate, tarpSquaredDistVec xFO d⟩ :=
  tarpExchangeability e (.tensor [d] (.real .all)) xFO L replicates
    jointSafe candSafe refSafe (tarpSquaredDistVec xFO d)

/-- Stage-2 certified TARP refutation theorem: if the original `(P, Q)` satisfies
`PosteriorAgreementAt` at `ρ`, the probability that the TARP rank vector falls
outside `(lo, hi)` certified at coverage `≥ 1 - α` is at most `α`. -/
@[trust_claim] theorem tarp_ecdf_refutation_typeI_error_le {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {L replicates : Nat}
    {joint : Code context .prob (.product Z X)}
    {candidate refSampler : Code (X :: context) .prob Z}
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (refSafe : FirstOrderInterpretation (.cons xFO e) zFO refSampler)
    (score : CalibrationScore context (.product X Z) Z)
    (ρ : Env Carrier.Base.base context)
    (agree : PosteriorAgreementAt (jointSafe.kernel ρ)
      (candSafe.kernel.precomp (fun x => (x, ρ))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space ρ))))
    (lo hi : Nat → Nat) {α : Rat} (hα : 0 ≤ α)
    (hcal : 1 - α ≤ coverage lo hi replicates (L + 1)) :
    ENNReal.le
      (((tarpExchangeability e zFO xFO L replicates jointSafe candSafe refSafe score).exhibitSafe.kernel ρ)
        (fun tensor => inBand lo hi (rankTensorToList tensor) = false))
      (ENNReal.ofRat α hα) :=
  pivotal_ecdf_refutation_typeI_error_le
    (tarpExchangeability e zFO xFO L replicates jointSafe candSafe refSafe score)
    (tarpJoint_safe e zFO xFO jointSafe refSafe)
    (tarpCandidate_safe e zFO xFO candSafe)
    ρ
    (tarp_posteriorAgreement e zFO xFO jointSafe candSafe refSafe ρ agree)
    lo hi hα hcal

/-- Substitution converting a joint value in `.product Z X :: context` into a
curried score value in `Z :: X :: context` by pairing `(z, x)`. -/
def pairToCurriedSub {context : Ctx} {X Z : Ty} :
    Substitution (.product Z X :: context) (Z :: X :: context)
  | _, .head => .pair (.var .head) (.var (.tail .head))
  | _, .tail v => .var (.tail (.tail v))

@[trust_claim] theorem pairToCurriedSub_pure {context : Ctx} {X Z : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    ∀ {t : Ty} (v : Var (.product Z X :: context) t),
      Syntax.Core.Pure (pairToCurriedSub (context := context) (X := X) (Z := Z) v)
  | _, .head => by
      simp [pairToCurriedSub, Syntax.Core.Pure, Phrase.admitted, zFO.total, xFO.total]
  | _, .tail v => by
      simp [pairToCurriedSub, Syntax.Core.Pure, Phrase.admitted, (e.lookup v).total]

/-- Strictly-positive conditional/slice log-density score consuming a pure
`Log.RealScalar (Z :: X :: context)` directly in `ℝ`. -/
@[macro_inline] def positiveLogDensityScore {context : Ctx} {X Z : Ty}
    (scalar : Log.RealScalar (Z :: X :: context)) :
    CalibrationScore context X Z :=
  realLogScore scalar.value scalar.executable

/-- Strictly-positive conditional/slice log-density score extracted directly
from any `Log.positiveLogDensityAt` answer for a program `(X :: context) ⊢ Z`. -/
@[macro_inline] def positiveLogDensityAnswerScore {Param : Core.Law.QSpace} {context : Ctx} {X Z : Ty}
    {grade : Grade} {encode : QuasiBorel.Hom Param (Ch.Meaning.Space.Types.environment (X :: context))}
    {ref : Param.Carrier → QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space Z)}
    {program : Code (X :: context) grade Z}
    (answer : Core.Law.LawAnswer (Log.positiveLogDensityAt encode Z ref) program) :
    CalibrationScore context X Z :=
  positiveLogDensityScore answer.exhibit

/-- General extended conditional/slice log-density score consuming a pure
`Log.LogScalar (Z :: X :: context)` (`Unit ⊕ ℝ`) via the order-preserving
algebraic embedding `embedExtendedLog`, mapping `-∞` (`.inl ()`) strictly below
every finite log-density `.inr r` without clipping. -/
@[macro_inline] def logDensityScore {context : Ctx} {X Z : Ty}
    (scalar : Log.LogScalar (Z :: X :: context)) :
    CalibrationScore context X Z :=
  extendedLogScore scalar.value scalar.executable

/-- General extended conditional/slice log-density score extracted directly from
any `Log.logDensityAt` answer for a program `(X :: context) ⊢ Z` (recovering
Modrák et al. 2023 conditional/likelihood SBC and Saad et al. 2019
discrete/bounded-support SRS). -/
@[macro_inline] def logDensityAnswerScore {Param : Core.Law.QSpace} {context : Ctx} {X Z : Ty}
    {grade : Grade} {encode : QuasiBorel.Hom Param (Ch.Meaning.Space.Types.environment (X :: context))}
    {ref : Param.Carrier → QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space Z)}
    {program : Code (X :: context) grade Z}
    (answer : Core.Law.LawAnswer (Log.logDensityAt encode Z ref) program) :
    CalibrationScore context X Z :=
  logDensityScore answer.exhibit

/-- Strictly-positive joint log-density score consuming a
`Log.RealScalar (.product Z X :: context)` (Modrák et al. 2023 joint
log-density SBC). -/
@[macro_inline] def jointPositiveLogDensityScore {context : Ctx} {X Z : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (scalar : Log.RealScalar (.product Z X :: context)) :
    CalibrationScore context X Z where
  value := scalar.value.subst pairToCurriedSub
  pure := Phrase.admitted_subst scalar.value (fun v _ => pairToCurriedSub_pure e zFO xFO v)
    scalar.executable

/-- Strictly-positive joint log-density score extracted directly from any
`Log.positiveLogDensityAt` answer for a joint program `context ⊢ Z × X`. -/
@[macro_inline] def jointPositiveLogDensityAnswerScore {Param : Core.Law.QSpace} {context : Ctx}
    {X Z : Ty} {grade : Grade}
    {encode : QuasiBorel.Hom Param (Ch.Meaning.Space.Types.environment context)}
    {ref : Param.Carrier → QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space (.product Z X))}
    {joint : Code context grade (.product Z X)}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (answer : Core.Law.LawAnswer (Log.positiveLogDensityAt encode (.product Z X) ref) joint) :
    CalibrationScore context X Z :=
  jointPositiveLogDensityScore e zFO xFO answer.exhibit

/-- General extended joint log-density score consuming a
`Log.LogScalar (.product Z X :: context)` (`Unit ⊕ ℝ`) via `embedExtendedLog`
(Modrák et al. 2023 joint SBC + Saad et al. 2019 discrete / bounded-support SRS). -/
@[macro_inline] def jointLogDensityScore {context : Ctx} {X Z : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (scalar : Log.LogScalar (.product Z X :: context)) :
    CalibrationScore context X Z :=
  extendedLogScore (scalar.value.subst pairToCurriedSub)
    (Phrase.admitted_subst scalar.value (fun v _ => pairToCurriedSub_pure e zFO xFO v)
      scalar.executable)

/-- General extended joint log-density score extracted directly from any
`Log.logDensityAt` answer for a joint program `context ⊢ Z × X`. -/
@[macro_inline] def jointLogDensityAnswerScore {Param : Core.Law.QSpace} {context : Ctx} {X Z : Ty}
    {grade : Grade} {encode : QuasiBorel.Hom Param (Ch.Meaning.Space.Types.environment context)}
    {ref : Param.Carrier → QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space (.product Z X))}
    {joint : Code context grade (.product Z X)}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (answer : Core.Law.LawAnswer (Log.logDensityAt encode (.product Z X) ref) joint) :
    CalibrationScore context X Z :=
  jointLogDensityScore e zFO xFO answer.exhibit

/-- Strict ordering of `embedExtendedLogVal` agrees exactly with strict ordering
of the decoded real density `(expLogRaw ·).toReal` (zero density strictly below
every positive density `exp r > 0`, and `exp a < exp b ↔ a < b`). -/
@[trust_claim] theorem embedExtendedLogVal_lt_iff_expLogRaw_toReal_lt
    (u v : (Ty.sum .unit (.real .all)).denote Carrier.Base.base) :
    lt (embedExtendedLogVal (Sum.map id Subtype.val u))
        (embedExtendedLogVal (Sum.map id Subtype.val v)) ↔
      lt (Log.Distributions.expLogRaw u).toReal
        (Log.Distributions.expLogRaw v).toReal := by
  rw [embedExtendedLogVal_lt_iff]
  cases u with
  | inl u0 =>
      cases u0
      cases v with
      | inl v0 =>
          cases v0
          simp only [Sum.map, Log.Distributions.expLogRaw_inl, ENNReal.toReal_zero]
          exact ⟨False.elim, fun h => lt_irrefl zero h⟩
      | inr b =>
          simp only [Sum.map, Log.Distributions.expLogRaw_inl,
            Log.Distributions.expLogRaw_inr, ENNReal.toReal_zero, Log.expPos_toReal]
          exact ⟨fun _ => Analysis.exp_positive b.val, fun _ => trivial⟩
  | inr a =>
      cases v with
      | inl v0 =>
          cases v0
          simp only [Sum.map, Log.Distributions.expLogRaw_inl,
            Log.Distributions.expLogRaw_inr, ENNReal.toReal_zero, Log.expPos_toReal]
          exact ⟨False.elim, fun h => (Analysis.exp_positive a.val).2 h.1⟩
      | inr b =>
          simp only [Sum.map, Log.Distributions.expLogRaw_inr, Log.expPos_toReal]
          constructor
          · exact Analysis.exp_strict
          · intro hexp
            rcases lt_trichotomy a.val b.val with hlt | heq | hgt
            · exact hlt
            · rw [heq] at hexp; exact False.elim (lt_irrefl _ hexp)
            · exact False.elim (hexp.2 (Analysis.exp_strict hgt).1)

/-- Exact density-order preservation for `logDensityScore`: comparing two latent
points via `(logDensityScore scalar).eval` orders them identically to their
decoded densities `expLogRaw`. -/
@[trust_claim] theorem logDensityScore_eval_lt_iff {context : Ctx} {X Z : Ty}
    (scalar : Log.LogScalar (Z :: X :: context))
    (ρ : Env Carrier.Base.base context) (x : X.denote Carrier.Base.base)
    (z₁ z₂ : Z.denote Carrier.Base.base) :
    lt ((logDensityScore scalar).eval ρ x z₁) ((logDensityScore scalar).eval ρ x z₂) ↔
      lt (Log.Distributions.expLogRaw
            (scalar.value.eval Carrier.Base.base scalar.executable (z₁, (x, ρ)))).toReal
        (Log.Distributions.expLogRaw
            (scalar.value.eval Carrier.Base.base scalar.executable (z₂, (x, ρ)))).toReal := by
  change lt ((embedExtendedLog scalar.value).eval Carrier.Base.base
      (embedExtendedLog_pure scalar.executable) (z₁, (x, ρ))).val
    ((embedExtendedLog scalar.value).eval Carrier.Base.base
      (embedExtendedLog_pure scalar.executable) (z₂, (x, ρ))).val ↔ _
  rw [embedExtendedLog_eval scalar.executable (z₁, (x, ρ)),
    embedExtendedLog_eval scalar.executable (z₂, (x, ρ))]
  exact embedExtendedLogVal_lt_iff_expLogRaw_toReal_lt _ _

/-- Semantic witness-density order preservation for `logDensityAnswerScore`:
strict score comparisons on `(logDensityAnswerScore answer).eval` agree
pointwise with strict inequality on the Radon-Nikodym density witness
`answer.witness`. -/
@[trust_claim] theorem logDensityAnswerScore_eval_lt_iff_witness_lt {α : Type}
    {source : Space α} {context : Ctx} {X Z : Ty} {grade : Grade}
    {e : FirstOrderContext context}
    (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {encode : α → Env Carrier.Base.base (X :: context)}
    (encMeas : MeasurableMap source (FirstOrderContext.cons xFO e).space encode)
    {ref : α → QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space Z)}
    {program : Code (X :: context) grade Z}
    (answer : Core.Law.LawAnswer
      (Log.logDensityAt (RePPL.Inference.Exact.Encoded.lawEncoding encMeas) Z ref)
      program)
    (a : α) (z₁ z₂ : Z.denote Carrier.Base.base) :
    lt ((logDensityAnswerScore answer).eval (encode a).2 (encode a).1 z₁)
        ((logDensityAnswerScore answer).eval (encode a).2 (encode a).1 z₂) ↔
      lt (QuasiBorel.Hom.apply answer.witness
            (Ch.Meaning.Space.Comparison.ofAtomic zFO z₁, a)).toReal
        (QuasiBorel.Hom.apply answer.witness
            (Ch.Meaning.Space.Comparison.ofAtomic zFO z₂, a)).toReal := by
  have hAt : ∀ z : Z.denote Carrier.Base.base,
      Log.Distributions.expLogRaw
          (answer.exhibit.value.eval Carrier.Base.base answer.exhibit.executable
            (z, ((encode a).1, (encode a).2))) =
        QuasiBorel.Hom.apply answer.witness (Ch.Meaning.Space.Comparison.ofAtomic zFO z, a) := by
    intro z
    have hRaw := Log.Distributions.logScalar_eval_ofAtomic
      (FirstOrderContext.cons zFO (FirstOrderContext.cons xFO e)) answer.exhibit (z, encode a)
    have hReal := answer.realization a (Ch.Meaning.Space.Comparison.ofAtomic zFO z)
    rw [Log.Distributions.expLog_eq_raw] at hReal
    have hOf : Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom
        (FirstOrderContext.cons zFO (FirstOrderContext.cons xFO e)) (z, encode a) =
        (Ch.Meaning.Space.Comparison.ofAtomic zFO z,
          RePPL.Inference.Exact.Encoded.lawEncoding encMeas a) := rfl
    rw [hOf] at hRaw
    change Log.Distributions.expLogRaw
      (answer.exhibit.value.eval Carrier.Base.base answer.exhibit.executable (z, encode a)) = _
    rw [← hRaw]
    exact hReal
  change lt ((logDensityScore answer.exhibit).eval (encode a).2 (encode a).1 z₁)
      ((logDensityScore answer.exhibit).eval (encode a).2 (encode a).1 z₂) ↔ _
  exact (logDensityScore_eval_lt_iff answer.exhibit (encode a).2 (encode a).1 z₁ z₂).trans
    (by rw [hAt z₁, hAt z₂])

/-- Evaluation law for `jointLogDensityScore`: evaluates `embedExtendedLogVal`
at the paired `(z, x)` environment. -/
@[trust_claim] theorem jointLogDensityScore_eval_eq {context : Ctx} {X Z : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (scalar : Log.LogScalar (.product Z X :: context))
    (ρ : Env Carrier.Base.base context) (x : X.denote Carrier.Base.base)
    (z : Z.denote Carrier.Base.base) :
    (jointLogDensityScore e zFO xFO scalar).eval ρ x z =
      embedExtendedLogVal (Sum.map id Subtype.val
        (scalar.value.eval Carrier.Base.base scalar.executable ((z, x), ρ))) := by
  have hSubPure := Phrase.admitted_subst scalar.value (fun v _ => pairToCurriedSub_pure e zFO xFO v)
    scalar.executable
  change ((embedExtendedLog (scalar.value.subst pairToCurriedSub)).eval Carrier.Base.base
      (embedExtendedLog_pure hSubPure) (z, (x, ρ))).val = _
  rw [embedExtendedLog_eval hSubPure (z, (x, ρ))]
  have hAgrees : pairToCurriedSub.Agrees Carrier.Base.base ((z, x), ρ) (z, (x, ρ)) := by
    intro ty v _
    cases v with
    | head =>
        change Phrase.eval Carrier.Base.base (Val.pair (Val.var .head) (Val.var (.tail .head))) _ _ = (z, x)
        simp [phrase_eval, Var.get]
    | tail v =>
        change Phrase.eval Carrier.Base.base (Val.var (.tail (.tail v))) _ _ = Var.get Carrier.Base.base v ρ
        simp [phrase_eval, Var.get]
  have hEval := Phrase.eval_subst Carrier.Base.base scalar.value pairToCurriedSub
    ((z, x), ρ) (z, (x, ρ)) hAgrees scalar.executable hSubPure
  rw [hEval]

end RePPL.Inference.Density.Calibration

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
