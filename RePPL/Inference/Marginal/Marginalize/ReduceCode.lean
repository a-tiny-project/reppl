module

public import RePPL.Ch.Surface.Derived.Reduce
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Meaning.Rewrite.Value
public import RePPL.Ch.Meaning.Safe.Compare
public import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Syntax.Binding.PartialRenaming
public import RePPL.Choir.Lower.Fragment
public meta import RePPL.Ch.Meaning.Safe.Tactic
public meta import Lean.Meta.Tactic.Refl
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

/-!
# Certified reducer for delivered Ch code

`Certified source target` pairs `Ch.Meaning.Rewrite.LawRefines source target`
with preservation of `Choir.Lower.Fragment.Lowerable`.

It certifies:
1. `bind (ret v) k ↝ k.instantiate v` for non-duplicating `SimpleVal v`;
2. `bind (bind m f) g ↝ bind m (fun x => bind (f x) g)`;
3. strengthening away an unread `bind (ret ()) k ↝ k` and `bind m (ret .head) ↝ m`;
4. pure `Val` simplifications (`(a, b).1 ↝ a`, `(a, b).2 ↝ b`, `0 + x ↝ x`,
   `x + 0 ↝ x`, `1 * x ↝ x`, `x * 1 ↝ x`, `0 * x ↝ 0`, `x * 0 ↝ 0`,
   `unroll (roll v) ↝ v`, `valueSumCases (inl/inr v)`, and non-duplicating beta).
-/

namespace RePPL.Inference.Marginal.Marginalize.ReduceCode

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Rewrite
open RePPL.Choir.Lower.Fragment
open Probability Probability.QuasiBorel
open Probability.Real.Construction

section Kernel

structure Certified {context : Ctx} {judgment : Judgment}
    (source target : Phrase context judgment) : Prop where
  refines : LawRefines source target
  lowerable : Lowerable source = true → Lowerable target = true

theorem Certified.refl {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Certified phrase phrase where
  refines := LawRefines.refl phrase
  lowerable := id

theorem Certified.trans {context : Ctx} {judgment : Judgment}
    {first middle last : Phrase context judgment}
    (h₁ : Certified first middle) (h₂ : Certified middle last) : Certified first last where
  refines := h₁.refines.trans h₂.refines
  lowerable h := h₂.lowerable (h₁.lowerable h)

theorem Certified.of_eq {context : Ctx} {judgment : Judgment}
    {source target : Phrase context judgment} (h : source = target) :
    Certified source target where
  refines := LawRefines.of_eq h
  lowerable hLow := h ▸ hLow

def SimpleVal : {context : Ctx} → {ty : Ty} → Val context ty → Bool
  | _, _, .var _ => true
  | _, _, .unit => true
  | _, _, .projectFirst child => SimpleVal child
  | _, _, .projectSecond child => SimpleVal child
  | _, _, .pair first second => SimpleVal first && SimpleVal second
  | _, _, _ => false

theorem simpleVal_safe {context : Ctx} :
    {ty : Ty} → (value : Val context ty) →
    SimpleVal value = true → (region : Region context) → Safe value region
  | _, .var boundVar, _, _ => Safe.var boundVar
  | _, .unit, _, _ => Safe.unit
  | _, .projectFirst child, simple, region => by
      simp only [SimpleVal] at simple
      exact Safe.projectFirst (simpleVal_safe child simple region)
  | _, .projectSecond child, simple, region => by
      simp only [SimpleVal] at simple
      exact Safe.projectSecond (simpleVal_safe child simple region)
  | _, .pair first second, simple, region => by
      simp only [SimpleVal, Bool.and_eq_true] at simple
      exact Safe.pair (simpleVal_safe first simple.1 region)
        (simpleVal_safe second simple.2 region)
  | _, .atomEq _ _, simple, _ | _, .indexEq _ _, simple, _ | _, .indexArith _ _ _, simple, _
  | _, .literal _ _, simple, _ | _, .inl _, simple, _ | _, .inr _, simple, _
  | _, .valueSumCases _ _ _, simple, _ | _, .lam _, simple, _ | _, .app _ _, simple, _
  | _, .ite _ _ _, simple, _ | _, .nullary _, simple, _ | _, .unary _ _, simple, _
  | _, .binary _ _ _, simple, _ | _, .reduce _ _ _, simple, _ | _, .tabulate _, simple, _
  | _, .tensorIndex _ _, simple, _ | _, .dotGeneral _ _ _ _ _, simple, _
  | _, .scatterAdd _ _ _ _, simple, _ | _, .roll _, simple, _ | _, .unroll _ _, simple, _
  | _, .fold _ _ _, simple, _ | _, .thunk _, simple, _ => by
      simp [SimpleVal] at simple

private theorem isVarAt_weaken_zero {context : Ctx} {bound : Ty} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    IsVarAt 0 (phrase.weaken bound) = false := by
  cases phrase with
  | var _ => rfl
  | _ => rfl

private theorem isVarAt_weaken_succ {context : Ctx} {bound : Ty} {judgment : Judgment}
    (index : Nat) (phrase : Phrase context judgment) :
    IsVarAt (index + 1) (phrase.weaken bound) = IsVarAt index phrase := by
  cases phrase with
  | var _ => rfl
  | _ => rfl

private theorem isAppAt_weaken_zero_left {context : Ctx} {bound : Ty} {judgment : Judgment}
    (s : Nat) (phrase : Phrase context judgment) :
    IsAppAt 0 s (phrase.weaken bound) = false := by
  cases phrase with
  | app f a =>
      have h : (Phrase.app f a).weaken bound = Phrase.app (f.weaken bound) (a.weaken bound) := rfl
      rw [h]
      change (IsVarAt 0 (f.weaken bound) && IsVarAt s (a.weaken bound)) = false
      rw [isVarAt_weaken_zero f, Bool.false_and]
  | var _ => rfl
  | _ => rfl

private theorem isAppAt_weaken_zero_right {context : Ctx} {bound : Ty} {judgment : Judgment}
    (c : Nat) (phrase : Phrase context judgment) :
    IsAppAt c 0 (phrase.weaken bound) = false := by
  cases phrase with
  | app f a =>
      have h : (Phrase.app f a).weaken bound = Phrase.app (f.weaken bound) (a.weaken bound) := rfl
      rw [h]
      change (IsVarAt c (f.weaken bound) && IsVarAt 0 (a.weaken bound)) = false
      rw [isVarAt_weaken_zero a, Bool.and_false]
  | var _ => rfl
  | _ => rfl

private theorem isAppAt_weaken_succ {context : Ctx} {bound : Ty} {judgment : Judgment}
    (c s : Nat) (phrase : Phrase context judgment) :
    IsAppAt (c + 1) (s + 1) (phrase.weaken bound) = IsAppAt c s phrase := by
  cases phrase with
  | app f a =>
      have h : (Phrase.app f a).weaken bound = Phrase.app (f.weaken bound) (a.weaken bound) := rfl
      rw [h]
      change (IsVarAt (c + 1) (f.weaken bound) && IsVarAt (s + 1) (a.weaken bound)) =
        (IsVarAt c f && IsVarAt s a)
      rw [isVarAt_weaken_succ c f, isVarAt_weaken_succ s a]
  | var _ => rfl
  | _ => rfl

def SubstFixesBelow (limit : Nat) {source target : Ctx} (σ : Substitution source target) : Prop :=
  (∀ {ty} (v : Var source ty), ty.total = true → (σ v).lowered = true) ∧
  (∀ {ty} (v : Var source ty) (index : Nat), index < limit →
    IsVarAt index (σ v) = (varIndex v == index)) ∧
  (∀ {g r} (v : Var source (.thunk g r)) (c s : Nat), c < limit → s < limit →
    IsAppAt c s (σ v) = false)

theorem substFixesBelow_mono {lower limit : Nat} {source target : Ctx}
    {σ : Substitution source target} (le : lower ≤ limit) (h : SubstFixesBelow limit σ) :
    SubstFixesBelow lower σ :=
  ⟨h.1, fun v index below => h.2.1 v index (Nat.lt_of_lt_of_le below le),
    fun v c s bc bs => h.2.2 v c s (Nat.lt_of_lt_of_le bc le) (Nat.lt_of_lt_of_le bs le)⟩

theorem substFixesBelow_lift {limit : Nat} {source target : Ctx} {bound : Ty}
    {σ : Substitution source target} (h : SubstFixesBelow limit σ) :
    SubstFixesBelow (limit + 1) (Substitution.lift (bound := bound) σ) where
  left {ty} v total := by
    cases v with
    | head => exact total
    | tail w =>
        change ((σ w).weaken bound).lowered = true
        unfold Phrase.weaken
        rw [Phrase.lowered_rename]
        exact h.1 w total
  right := by
    refine ⟨?_, ?_⟩
    · intro ty v index below
      cases v with
      | head => cases index <;> rfl
      | tail w =>
          cases index with
          | zero => exact isVarAt_weaken_zero (σ w)
          | succ k =>
              change IsVarAt (k + 1) ((σ w).weaken bound) = (varIndex w + 1 == k + 1)
              rw [isVarAt_weaken_succ k (σ w)]
              simpa using h.2.1 w k (Nat.lt_of_succ_lt_succ below)
    · intro g r v c s bc bs
      cases v with
      | head => rfl
      | tail w =>
          cases c with
          | zero => exact isAppAt_weaken_zero_left s (σ w)
          | succ c' =>
              cases s with
              | zero => exact isAppAt_weaken_zero_right (c' + 1) (σ w)
              | succ s' =>
                  change IsAppAt (c' + 1) (s' + 1) ((σ w).weaken bound) = false
                  rw [isAppAt_weaken_succ c' s' (σ w)]
                  exact h.2.2 w c' s' (Nat.lt_of_succ_lt_succ bc) (Nat.lt_of_succ_lt_succ bs)

theorem substFixesBelow_single {context : Ctx} {bound : Ty} (value : Val context bound)
    (lowered : value.lowered = true) :
    SubstFixesBelow 0 (Substitution.single value) where
  left {ty} v total := by
    cases v with
    | head => exact lowered
    | tail w => exact total
  right := ⟨fun _ _ below => absurd below (Nat.not_lt_zero _),
    fun _ _ _ bc _ => absurd bc (Nat.not_lt_zero _)⟩

def SubstMonoBelow (limit : Nat) {source target : Ctx}
    (σ₁ σ₂ : Substitution source target) : Prop :=
  (∀ {ty} (v : Var source ty), (σ₁ v).lowered = true → (σ₂ v).lowered = true) ∧
  (∀ {ty} (v : Var source ty) (index : Nat), index < limit →
    IsVarAt index (σ₁ v) = IsVarAt index (σ₂ v)) ∧
  (∀ {g r} (v : Var source (.thunk g r)) (c s : Nat), c < limit → s < limit →
    IsAppAt c s (σ₁ v) = IsAppAt c s (σ₂ v))

theorem substMonoBelow_mono {lower limit : Nat} {source target : Ctx}
    {σ₁ σ₂ : Substitution source target} (le : lower ≤ limit) (h : SubstMonoBelow limit σ₁ σ₂) :
    SubstMonoBelow lower σ₁ σ₂ :=
  ⟨h.1, fun v index below => h.2.1 v index (Nat.lt_of_lt_of_le below le),
    fun v c s bc bs => h.2.2 v c s (Nat.lt_of_lt_of_le bc le) (Nat.lt_of_lt_of_le bs le)⟩

theorem substMonoBelow_lift {limit : Nat} {source target : Ctx} {bound : Ty}
    {σ₁ σ₂ : Substitution source target} (h : SubstMonoBelow limit σ₁ σ₂) :
    SubstMonoBelow (limit + 1) (Substitution.lift (bound := bound) σ₁)
      (Substitution.lift (bound := bound) σ₂) where
  left {ty} v low := by
    cases v with
    | head => exact low
    | tail w =>
        change ((σ₂ w).weaken bound).lowered = true
        change ((σ₁ w).weaken bound).lowered = true at low
        unfold Phrase.weaken at low ⊢
        rw [Phrase.lowered_rename] at low ⊢
        exact h.1 w low
  right := by
    refine ⟨?_, ?_⟩
    · intro ty v index below
      cases v with
      | head => rfl
      | tail w =>
          cases index with
          | zero =>
              change IsVarAt 0 ((σ₁ w).weaken bound) = IsVarAt 0 ((σ₂ w).weaken bound)
              rw [isVarAt_weaken_zero, isVarAt_weaken_zero]
          | succ k =>
              change IsVarAt (k + 1) ((σ₁ w).weaken bound) = IsVarAt (k + 1) ((σ₂ w).weaken bound)
              rw [isVarAt_weaken_succ k, isVarAt_weaken_succ k]
              exact h.2.1 w k (Nat.lt_of_succ_lt_succ below)
    · intro g r v c s bc bs
      cases v with
      | head => rfl
      | tail w =>
          cases c with
          | zero =>
              change IsAppAt 0 s ((σ₁ w).weaken bound) = IsAppAt 0 s ((σ₂ w).weaken bound)
              rw [isAppAt_weaken_zero_left, isAppAt_weaken_zero_left]
          | succ c' =>
              cases s with
              | zero =>
                  change IsAppAt (c' + 1) 0 ((σ₁ w).weaken bound) = IsAppAt (c' + 1) 0 ((σ₂ w).weaken bound)
                  rw [isAppAt_weaken_zero_right, isAppAt_weaken_zero_right]
              | succ s' =>
                  change IsAppAt (c' + 1) (s' + 1) ((σ₁ w).weaken bound) =
                    IsAppAt (c' + 1) (s' + 1) ((σ₂ w).weaken bound)
                  rw [isAppAt_weaken_succ c' s', isAppAt_weaken_succ c' s']
                  exact h.2.2 w c' s' (Nat.lt_of_succ_lt_succ bc) (Nat.lt_of_succ_lt_succ bs)

private theorem val_not_isRetAt {context : Ctx} {ty : Ty} (index : Nat) (v : Val context ty) :
    IsRetAt index v = false := by
  cases v <;> rfl

private theorem val_not_isUnitAt {context : Ctx} {ty : Ty} (index : Nat) (v : Val context ty) :
    IsUnitAt index v = false := by
  cases v <;> rfl

private theorem val_not_isResumeAt {context : Ctx} {ty : Ty} (c s : Nat) (v : Val context ty) :
    IsResumeAt c s v = false := by
  cases v <;> rfl

private theorem val_not_stateTail {context : Ctx} {ty : Ty} (v : Val context ty) :
    StateTail v = false := by
  cases v <;> rfl

private theorem val_ctorIdx_ne_28 {context : Ctx} {ty : Ty} (v : Val context ty) : v.ctorIdx ≠ 28 := by
  cases v <;> simp [Phrase.ctorIdx]

private theorem val_ctorIdx_ne_38 {context : Ctx} {ty : Ty} (v : Val context ty) : v.ctorIdx ≠ 38 := by
  cases v <;> simp [Phrase.ctorIdx]

private theorem ctorIdx_subst_ne_28 {source target : Ctx} {judgment : Judgment}
    (σ : Substitution source target) (phrase : Phrase source judgment) (h : phrase.ctorIdx ≠ 28) :
    (phrase.subst σ).ctorIdx ≠ 28 := by
  cases phrase with
  | var v => exact val_ctorIdx_ne_28 (σ v)
  | bind _ _ => exact absurd rfl h
  | _ => simpa only [phrase_walk, Phrase.ctorIdx] using h

private theorem ctorIdx_subst_ne_38 {source target : Ctx} {judgment : Judgment}
    (σ : Substitution source target) (phrase : Phrase source judgment) (h : phrase.ctorIdx ≠ 38) :
    (phrase.subst σ).ctorIdx ≠ 38 := by
  cases phrase with
  | var v => exact val_ctorIdx_ne_38 (σ v)
  | fix _ _ => exact absurd rfl h
  | _ => simpa only [phrase_walk, Phrase.ctorIdx] using h

private theorem isVarAt_subst {source target : Ctx} {judgment : Judgment}
    (index : Nat) {limit : Nat} {σ : Substitution source target}
    (below : index < limit) (fixes : SubstFixesBelow limit σ)
    (phrase : Phrase source judgment) :
    IsVarAt index (phrase.subst σ) = IsVarAt index phrase := by
  cases phrase with
  | var v => exact fixes.2.1 v index below
  | _ => rfl

private theorem isRetAt_subst {source target : Ctx} {judgment : Judgment}
    (index : Nat) {limit : Nat} {σ : Substitution source target}
    (below : index < limit) (fixes : SubstFixesBelow limit σ)
    (phrase : Phrase source judgment) :
    IsRetAt index (phrase.subst σ) = IsRetAt index phrase := by
  cases phrase with
  | ret v => exact isVarAt_subst index below fixes v
  | var v => exact val_not_isRetAt index (σ v)
  | _ => rfl

private theorem isUnitAt_subst {source target : Ctx} {judgment : Judgment}
    (index : Nat) {limit : Nat} {σ : Substitution source target}
    (below : index < limit) (fixes : SubstFixesBelow limit σ)
    (phrase : Phrase source judgment) :
    IsUnitAt index (phrase.subst σ) = IsUnitAt index phrase := by
  cases phrase with
  | ret v => exact isVarAt_subst index below fixes v
  | lift body => exact isRetAt_subst index below fixes body
  | var v => exact val_not_isUnitAt index (σ v)
  | _ => rfl

private theorem isResumeAt_subst {source target : Ctx} {judgment : Judgment}
    (continuation state : Nat) {limit : Nat} {σ : Substitution source target}
    (belowC : continuation < limit) (belowS : state < limit) (fixes : SubstFixesBelow limit σ)
    (phrase : Phrase source judgment) :
    IsResumeAt continuation state (phrase.subst σ) = IsResumeAt continuation state phrase := by
  cases phrase with
  | force v =>
      cases v with
      | app f a =>
          simp only [phrase_walk, IsResumeAt, IsAppAt,
            isVarAt_subst continuation belowC fixes f,
            isVarAt_subst state belowS fixes a]
      | var u =>
          exact fixes.2.2 u continuation state belowC belowS
      | _ => rfl
  | var v => exact val_not_isResumeAt continuation state (σ v)
  | _ => rfl

private theorem stateTail_subst {source target : Ctx} {first second third : Ty}
    {judgment : Judgment} {limit : Nat} {σ : Substitution source target}
    (fixes : SubstFixesBelow limit σ)
    (phrase : Phrase (first :: second :: third :: source) judgment) :
    StateTail (phrase.subst (Substitution.lift (Substitution.lift (Substitution.lift σ)))) =
      StateTail phrase := by
  have f3 : SubstFixesBelow 3 (Substitution.lift (bound := first)
      (Substitution.lift (bound := second) (Substitution.lift (bound := third) σ))) :=
    substFixesBelow_lift (substFixesBelow_lift (substFixesBelow_lift
      (substFixesBelow_mono (Nat.zero_le _) fixes)))
  cases phrase with
  | @sumCases _ left right _ _ scrutinee onLeft onRight =>
      have fL := substFixesBelow_lift (bound := left) f3
      have fR := substFixesBelow_lift (bound := right) f3
      simp only [phrase_walk, StateTail,
        isVarAt_subst 0 (by omega) f3 scrutinee,
        isResumeAt_subst 3 0 (by omega) (by omega) fL onLeft,
        isUnitAt_subst 0 (by omega) fR onRight]
  | var v => exact val_not_stateTail _
  | _ => rfl

private theorem isVarAt_mono {source target : Ctx} {judgment : Judgment}
    (index : Nat) {limit : Nat} {σ₁ σ₂ : Substitution source target}
    (below : index < limit) (mono : SubstMonoBelow limit σ₁ σ₂)
    (phrase : Phrase source judgment) :
    IsVarAt index (phrase.subst σ₁) = IsVarAt index (phrase.subst σ₂) := by
  cases phrase with
  | var v => exact mono.2.1 v index below
  | _ => rfl

private theorem isRetAt_mono {source target : Ctx} {judgment : Judgment}
    (index : Nat) {limit : Nat} {σ₁ σ₂ : Substitution source target}
    (below : index < limit) (mono : SubstMonoBelow limit σ₁ σ₂)
    (phrase : Phrase source judgment) :
    IsRetAt index (phrase.subst σ₁) = IsRetAt index (phrase.subst σ₂) := by
  cases phrase with
  | ret v => exact isVarAt_mono index below mono v
  | var v => rw [val_not_isRetAt, val_not_isRetAt]
  | _ => rfl

private theorem isUnitAt_mono {source target : Ctx} {judgment : Judgment}
    (index : Nat) {limit : Nat} {σ₁ σ₂ : Substitution source target}
    (below : index < limit) (mono : SubstMonoBelow limit σ₁ σ₂)
    (phrase : Phrase source judgment) :
    IsUnitAt index (phrase.subst σ₁) = IsUnitAt index (phrase.subst σ₂) := by
  cases phrase with
  | ret v => exact isVarAt_mono index below mono v
  | lift body => exact isRetAt_mono index below mono body
  | var v => rw [val_not_isUnitAt, val_not_isUnitAt]
  | _ => rfl

private theorem isResumeAt_mono {source target : Ctx} {judgment : Judgment}
    (continuation state : Nat) {limit : Nat} {σ₁ σ₂ : Substitution source target}
    (belowC : continuation < limit) (belowS : state < limit) (mono : SubstMonoBelow limit σ₁ σ₂)
    (phrase : Phrase source judgment) :
    IsResumeAt continuation state (phrase.subst σ₁) =
      IsResumeAt continuation state (phrase.subst σ₂) := by
  cases phrase with
  | force v =>
      cases v with
      | app f a =>
          simp only [phrase_walk, IsResumeAt, IsAppAt,
            isVarAt_mono continuation belowC mono f,
            isVarAt_mono state belowS mono a]
      | var u => exact mono.2.2 u continuation state belowC belowS
      | _ => rfl
  | var v => rw [val_not_isResumeAt, val_not_isResumeAt]
  | _ => rfl

private theorem stateTail_mono {source target : Ctx} {first second third : Ty}
    {judgment : Judgment} {limit : Nat} {σ₁ σ₂ : Substitution source target}
    (mono : SubstMonoBelow limit σ₁ σ₂)
    (phrase : Phrase (first :: second :: third :: source) judgment) :
    StateTail (phrase.subst (Substitution.lift (Substitution.lift (Substitution.lift σ₁)))) =
      StateTail (phrase.subst (Substitution.lift (Substitution.lift (Substitution.lift σ₂)))) := by
  have f3 : SubstMonoBelow 3 (Substitution.lift (bound := first)
      (Substitution.lift (bound := second) (Substitution.lift (bound := third) σ₁)))
      (Substitution.lift (bound := first)
        (Substitution.lift (bound := second) (Substitution.lift (bound := third) σ₂))) :=
    substMonoBelow_lift (substMonoBelow_lift (substMonoBelow_lift
      (substMonoBelow_mono (Nat.zero_le _) mono)))
  cases phrase with
  | @sumCases _ left right _ _ scrutinee onLeft onRight =>
      have fL := substMonoBelow_lift (bound := left) f3
      have fR := substMonoBelow_lift (bound := right) f3
      simp only [phrase_walk, StateTail,
        isVarAt_mono 0 (by omega) f3 scrutinee,
        isResumeAt_mono 3 0 (by omega) (by omega) fL onLeft,
        isUnitAt_mono 0 (by omega) fR onRight]
  | var v => rw [val_not_stateTail, val_not_stateTail]
  | _ => rfl

private theorem val_lowerable_iff {context : Ctx} {ty : Ty} (v : Val context ty) :
    Lowerable v = v.lowered := by
  cases v <;> rfl

private theorem args_lowerable_iff {context : Ctx} {types : List Ty}
    (a : Phrase context (.args types)) :
    Lowerable a = a.lowered := by
  cases a <;> rfl

private theorem prim_lowerable_eq {context : Ctx} (p : Prim)
    (a : Phrase context (.args p.parameters)) :
    Lowerable (Phrase.prim p a) = a.lowered :=
  rfl

private theorem eq_ctorIdx_of_isFix {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (h : IsFix phrase = true) : phrase.ctorIdx = 38 := by
  cases phrase <;> first | rfl | simp [IsFix] at h

private theorem isFix_false_of_ne {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (hne : phrase.ctorIdx ≠ 38) : IsFix phrase = false := by
  cases phrase <;> first | exact absurd rfl hne | rfl

theorem Certified.valLowered {context : Ctx} {ty : Ty} {v₁ v₂ : Val context ty}
    (hv : Certified v₁ v₂) (h : v₁.lowered = true) : v₂.lowered = true :=
  val_lowerable_iff v₂ ▸ hv.lowerable (val_lowerable_iff v₁ ▸ h)

theorem Certified.argsLowered {context : Ctx} {types : List Ty} {a₁ a₂ : Phrase context (.args types)}
    (ha : Certified a₁ a₂) (h : a₁.lowered = true) : a₂.lowered = true :=
  args_lowerable_iff a₂ ▸ ha.lowerable (args_lowerable_iff a₁ ▸ h)

theorem subst_lowered {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} {limit : Nat} {σ : Substitution source target},
      SubstFixesBelow limit σ →
      phrase.lowered = true → (phrase.subst σ).lowered = true := by
  induction phrase with
  | var v =>
      intro target limit σ fixes h
      exact fixes.1 v h
  | unit | literal _ _ | nullary _ | argsNil =>
      intro _ _ _ _ h; exact h
  | atomEq a b ihA ihB | indexEq a b ihA ihB | indexArith _ a b ihA ihB | pair a b ihA ihB
  | app a b ihA ihB | binary _ a b ihA ihB | tensorIndex a b ihA ihB
  | dotGeneral _ _ _ a b ihA ihB
  | argsCons a b ihA ihB =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihA fixes h.1, ihB fixes h.2⟩
  | projectFirst c ih | projectSecond c ih | inl c ih | inr c ih =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, h.2.1, ih fixes h.2.2⟩
  | roll c ih | unroll c _ ih =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih fixes h.2⟩
  | unary _ c ih | reduce _ _ c ih | ret c ih | prim _ c ih =>
      intro _ _ _ fixes h
      simp only [phrase_walk] at h ⊢
      exact ih fixes h
  | tabulate b ih =>
      intro _ _ _ fixes h
      simp only [phrase_walk] at h ⊢
      exact ih (substFixesBelow_lift fixes) h
  | lam b ih =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, h.2.1, ih (substFixesBelow_lift fixes) h.2.2⟩
  | valueSumCases s l r ihS ihL ihR =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihS fixes h.1, ihL (substFixesBelow_lift fixes) h.2.1, ihR (substFixesBelow_lift fixes) h.2.2⟩
  | ite c l r ihC ihL ihR | scatterAdd _ c l r ihC ihL ihR =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihC fixes h.1, ihL fixes h.2.1, ihR fixes h.2.2⟩
  | fold _ a t ihA ihT =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, h.2.1, ihA fixes h.2.2.1, ihT fixes h.2.2.2⟩
  | bind s b ihS ihB =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihS fixes h.1, ihB (substFixesBelow_lift fixes) h.2⟩
  | sumCases s l r ihS ihL ihR =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihS fixes h.1, ihL (substFixesBelow_lift fixes) h.2.1, ihR (substFixesBelow_lift fixes) h.2.2⟩
  | vmap v b ihV ihB =>
      intro _ _ _ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihV fixes h.1, ihB (substFixesBelow_lift fixes) h.2⟩
  | lift _ _ | score _ | superpose _ _ | mem _ _ | memRec _ _ _ _ | rankFix _ _ _ _ _
  | thunk _ | force _ | promote _ | fail | fix _ _ | foldM _ _ _ | normalizeTotal _ =>
      intro _ _ _ _ h
      simp [phrase_walk] at h

theorem subst_lowerable {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} {limit : Nat} {σ : Substitution source target},
      SubstFixesBelow limit σ →
      Lowerable phrase = true → Lowerable (phrase.subst σ) = true := by
  induction phrase using Phrase.loop_induction with
  | var v =>
      intro target limit σ fixes h
      rw [val_lowerable_iff] at h ⊢
      exact subst_lowered (.var v) fixes h
  | lift body ih =>
      intro target limit σ fixes h
      exact ih fixes h
  | bind source body ihS ihB _ =>
      intro target limit σ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihS fixes h.1, ihB (substFixesBelow_lift fixes) h.2⟩
  | sumCases scrutinee leftBody rightBody _ ihL ihR =>
      intro target limit σ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨subst_lowered scrutinee fixes h.1, ihL (substFixesBelow_lift fixes) h.2.1,
        ihR (substFixesBelow_lift fixes) h.2.2⟩
  | vmap values body _ ihB =>
      intro target limit σ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨subst_lowered values fixes h.1, ihB (substFixesBelow_lift fixes) h.2⟩
  | foldM initial step rows ihI ihS =>
      intro target limit σ fixes h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, h.2.1, ihI fixes h.2.2.1,
        ihS (substFixesBelow_lift (substFixesBelow_lift fixes)) h.2.2.2.1,
        subst_lowered rows fixes h.2.2.2.2⟩
  | promote body ih step =>
      intro target limit σ fixes h
      rcases lowerable_promote h with ⟨isFix, loop⟩ | ⟨notFix, low⟩
      · have head := eq_ctorIdx_of_isFix body isFix
        obtain ⟨state, result', init, fbody, eqJ, eqP⟩ := fix_of_ctorIdx head
        injection eqJ with _ eqR
        subst eqR
        obtain rfl := eq_of_heq eqP
        by_cases bindHead : fbody.ctorIdx = 28
        · obtain ⟨first, res, left, right, stepCode, rest, eqJ, eqB⟩ := bind_of_ctorIdx bindHead
          cases left <;> cases right
          · injection eqJ with eqG _; cases eqG
          all_goals
            injection eqJ with _ eqR
            subst eqR
            obtain rfl := eq_of_heq eqB
            simp only [phrase_walk] at step
            simp only [phrase_walk, Bool.and_eq_true, StateLayoutAt] at loop
            have hI := subst_lowered init fixes loop.1.1
            have hStep := step.2 (substFixesBelow_lift (substFixesBelow_lift fixes)) loop.2.1
            have hTail := stateTail_subst fixes rest
            rw [← hTail] at loop
            have loopSubst : StateLoop (Phrase.fix (init.subst σ)
                (Phrase.bind (stepCode.subst (Substitution.lift (Substitution.lift σ)))
                  (rest.subst (Substitution.lift (Substitution.lift (Substitution.lift σ)))))) = true := by
              simp only [phrase_walk, Bool.and_eq_true, StateLayoutAt]
              exact ⟨⟨hI, loop.1.2⟩, hStep, loop.2.2⟩
            change (StateLoop _ || Lowerable _) = true
            rw [show StateLoop ((Phrase.fix init (Phrase.bind stepCode rest)).subst σ) = true from loopSubst,
              Bool.true_or]
        · simp only [phrase_walk, StateLoop, stateBody_of_ctorIdx bindHead, Bool.and_false] at loop
          cases loop
      · change (StateLoop (body.subst σ) || Lowerable (body.subst σ)) = true
        rw [ih fixes low, Bool.or_true]
  | fail => intro _ _ _ _ h; exact h
  | unit => intro _ _ _ _ h; exact h
  | literal _ _ | nullary _ | argsNil =>
      intro _ _ _ _ h
      first | (rw [val_lowerable_iff] at h ⊢; exact h) | (rw [args_lowerable_iff] at h ⊢; exact h)
  | atomEq a b => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (a.atomEq b) fixes h
  | indexEq a b => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (a.indexEq b) fixes h
  | indexArith op a b => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (.indexArith op a b) fixes h
  | pair a b => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (a.pair b) fixes h
  | projectFirst c => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered c.projectFirst fixes h
  | projectSecond c => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered c.projectSecond fixes h
  | inl c => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered c.inl fixes h
  | inr c => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered c.inr fixes h
  | valueSumCases s l r => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (s.valueSumCases l r) fixes h
  | lam b => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered b.lam fixes h
  | app f a => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (f.app a) fixes h
  | ite c l r => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (c.ite l r) fixes h
  | unary op c => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (.unary op c) fixes h
  | binary op a b => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (.binary op a b) fixes h
  | reduce op num t => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (.reduce op num t) fixes h
  | tabulate b => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered b.tabulate fixes h
  | tensorIndex t i => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (t.tensorIndex i) fixes h
  | dotGeneral spec num valid a b => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (.dotGeneral spec num valid a b) fixes h
  | scatterAdd num b i u => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (.scatterAdd num b i u) fixes h
  | roll c => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered c.roll fixes h
  | unroll c same => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (.unroll c same) fixes h
  | fold alg t same => intro _ _ _ fixes h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered (.fold alg t same) fixes h
  | argsCons f r => intro _ _ _ fixes h; rw [args_lowerable_iff] at h ⊢; exact subst_lowered (f.argsCons r) fixes h
  | ret v =>
      intro _ _ _ fixes h
      have hs := subst_lowered v fixes h
      simp only [phrase_walk] at hs ⊢
      exact hs
  | prim p args =>
      intro _ _ _ fixes h
      have hs := subst_lowered args fixes h
      simp only [phrase_walk] at hs ⊢
      exact hs
  | memRec _ _ _ _ | rankFix _ _ _ _ _ | normalizeTotal _ | thunk _ | score _
  | superpose _ _ | mem _ _ | force _ | fix _ _ =>
      intro _ _ _ _ h; simp [phrase_walk] at h

theorem subst_lowered_mono {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} {limit : Nat} {σ₁ σ₂ : Substitution source target},
      SubstMonoBelow limit σ₁ σ₂ →
      (phrase.subst σ₁).lowered = true → (phrase.subst σ₂).lowered = true := by
  induction phrase with
  | var v =>
      intro target limit σ₁ σ₂ mono h
      exact mono.1 v h
  | unit | literal _ _ | nullary _ | argsNil =>
      intro _ _ _ _ _ h; exact h
  | atomEq a b ihA ihB | indexEq a b ihA ihB | indexArith _ a b ihA ihB | pair a b ihA ihB
  | app a b ihA ihB | binary _ a b ihA ihB | tensorIndex a b ihA ihB
  | dotGeneral _ _ _ a b ihA ihB
  | argsCons a b ihA ihB =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihA mono h.1, ihB mono h.2⟩
  | projectFirst c ih | projectSecond c ih | inl c ih | inr c ih =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, h.2.1, ih mono h.2.2⟩
  | roll c ih | unroll c _ ih =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih mono h.2⟩
  | unary _ c ih | reduce _ _ c ih | ret c ih | prim _ c ih =>
      intro _ _ _ _ mono h
      simp only [phrase_walk] at h ⊢
      exact ih mono h
  | tabulate b ih =>
      intro _ _ _ _ mono h
      simp only [phrase_walk] at h ⊢
      exact ih (substMonoBelow_lift mono) h
  | lam b ih =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, h.2.1, ih (substMonoBelow_lift mono) h.2.2⟩
  | valueSumCases s l r ihS ihL ihR =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihS mono h.1, ihL (substMonoBelow_lift mono) h.2.1, ihR (substMonoBelow_lift mono) h.2.2⟩
  | ite c l r ihC ihL ihR | scatterAdd _ c l r ihC ihL ihR =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihC mono h.1, ihL mono h.2.1, ihR mono h.2.2⟩
  | fold _ a t ihA ihT =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, h.2.1, ihA mono h.2.2.1, ihT mono h.2.2.2⟩
  | bind s b ihS ihB =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihS mono h.1, ihB (substMonoBelow_lift mono) h.2⟩
  | sumCases s l r ihS ihL ihR =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihS mono h.1, ihL (substMonoBelow_lift mono) h.2.1, ihR (substMonoBelow_lift mono) h.2.2⟩
  | vmap v b ihV ihB =>
      intro _ _ _ _ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihV mono h.1, ihB (substMonoBelow_lift mono) h.2⟩
  | lift _ _ | score _ | superpose _ _ | mem _ _ | memRec _ _ _ _ | rankFix _ _ _ _ _
  | thunk _ | force _ | promote _ | fail | fix _ _ | foldM _ _ _ | normalizeTotal _ =>
      intro _ _ _ _ _ h
      simp [phrase_walk] at h

theorem subst_lowerable_mono {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) :
    ∀ {target : Ctx} {limit : Nat} {σ₁ σ₂ : Substitution source target},
      SubstMonoBelow limit σ₁ σ₂ →
      Lowerable (phrase.subst σ₁) = true → Lowerable (phrase.subst σ₂) = true := by
  induction phrase using Phrase.loop_induction with
  | var v =>
      intro target limit σ₁ σ₂ mono h
      rw [val_lowerable_iff] at h ⊢
      exact subst_lowered_mono (.var v) mono h
  | lift body ih =>
      intro target limit σ₁ σ₂ mono h
      exact ih mono h
  | bind source body ihS ihB _ =>
      intro target limit σ₁ σ₂ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨ihS mono h.1, ihB (substMonoBelow_lift mono) h.2⟩
  | sumCases scrutinee leftBody rightBody _ ihL ihR =>
      intro target limit σ₁ σ₂ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨subst_lowered_mono scrutinee mono h.1, ihL (substMonoBelow_lift mono) h.2.1,
        ihR (substMonoBelow_lift mono) h.2.2⟩
  | vmap values body _ ihB =>
      intro target limit σ₁ σ₂ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨subst_lowered_mono values mono h.1, ihB (substMonoBelow_lift mono) h.2⟩
  | foldM initial step rows ihI ihS =>
      intro target limit σ₁ σ₂ mono h
      simp only [phrase_walk, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, h.2.1, ihI mono h.2.2.1,
        ihS (substMonoBelow_lift (substMonoBelow_lift mono)) h.2.2.2.1,
        subst_lowered_mono rows mono h.2.2.2.2⟩
  | promote body ih step =>
      intro target limit σ₁ σ₂ mono h
      by_cases head : body.ctorIdx = 38
      · obtain ⟨state, result', init, fbody, eqJ, eqP⟩ := fix_of_ctorIdx head
        injection eqJ with _ eqR
        subst eqR
        obtain rfl := eq_of_heq eqP
        rcases lowerable_promote h with ⟨_, loop⟩ | ⟨notFix, _⟩
        · by_cases bindHead : fbody.ctorIdx = 28
          · obtain ⟨first, res, left, right, stepCode, rest, eqJ, eqB⟩ := bind_of_ctorIdx bindHead
            cases left <;> cases right
            · injection eqJ with eqG _; cases eqG
            all_goals
              injection eqJ with _ eqR
              subst eqR
              obtain rfl := eq_of_heq eqB
              simp only [phrase_walk] at step
              change StateLoop (Phrase.fix (init.subst σ₁)
                (Phrase.bind (stepCode.subst (Substitution.lift (Substitution.lift σ₁)))
                  (rest.subst (Substitution.lift (Substitution.lift (Substitution.lift σ₁)))))) = true at loop
              simp only [phrase_walk, Bool.and_eq_true, StateLayoutAt] at loop
              have hI := subst_lowered_mono init mono loop.1.1
              have hStep := step.2 (substMonoBelow_lift (substMonoBelow_lift mono)) loop.2.1
              have hTail := stateTail_mono mono rest
              rw [hTail] at loop
              have loopSubst : StateLoop (Phrase.fix (init.subst σ₂)
                  (Phrase.bind (stepCode.subst (Substitution.lift (Substitution.lift σ₂)))
                    (rest.subst (Substitution.lift (Substitution.lift (Substitution.lift σ₂)))))) = true := by
                simp only [phrase_walk, Bool.and_eq_true, StateLayoutAt]
                exact ⟨⟨hI, loop.1.2⟩, hStep, loop.2.2⟩
              change (StateLoop _ || Lowerable _) = true
              rw [show StateLoop ((Phrase.fix init (Phrase.bind stepCode rest)).subst σ₂) = true from loopSubst,
                Bool.true_or]
          · have bne := ctorIdx_subst_ne_28 (Substitution.lift (Substitution.lift σ₁)) fbody bindHead
            change StateLoop (Phrase.fix (init.subst σ₁) (fbody.subst (Substitution.lift (Substitution.lift σ₁)))) = true at loop
            simp only [phrase_walk, Bool.and_eq_true] at loop
            have bad := loop.2
            rw [stateBody_of_ctorIdx bne] at bad
            cases bad
        · simp only [phrase_walk, IsFix] at notFix
          cases notFix
      · have s₁ne := ctorIdx_subst_ne_38 σ₁ body head
        rcases lowerable_promote h with ⟨isFix, _⟩ | ⟨_, low⟩
        · rw [isFix_false_of_ne (body.subst σ₁) s₁ne] at isFix
          cases isFix
        · change (StateLoop (body.subst σ₂) || Lowerable (body.subst σ₂)) = true
          rw [ih mono low, Bool.or_true]
  | fail => intro _ _ _ _ _ h; exact h
  | unit => intro _ _ _ _ _ h; exact h
  | literal _ _ | nullary _ | argsNil =>
      intro _ _ _ _ _ h
      first | (rw [val_lowerable_iff] at h ⊢; exact h) | (rw [args_lowerable_iff] at h ⊢; exact h)
  | atomEq a b => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (a.atomEq b) mono h
  | indexEq a b => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (a.indexEq b) mono h
  | indexArith op a b => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (.indexArith op a b) mono h
  | pair a b => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (a.pair b) mono h
  | projectFirst c => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono c.projectFirst mono h
  | projectSecond c => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono c.projectSecond mono h
  | inl c => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono c.inl mono h
  | inr c => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono c.inr mono h
  | valueSumCases s l r => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (s.valueSumCases l r) mono h
  | lam b => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono b.lam mono h
  | app f a => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (f.app a) mono h
  | ite c l r => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (c.ite l r) mono h
  | unary op c => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (.unary op c) mono h
  | binary op a b => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (.binary op a b) mono h
  | reduce op num t => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (.reduce op num t) mono h
  | tabulate b => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono b.tabulate mono h
  | tensorIndex t i => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (t.tensorIndex i) mono h
  | dotGeneral spec num valid a b => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (.dotGeneral spec num valid a b) mono h
  | scatterAdd num b i u => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (.scatterAdd num b i u) mono h
  | roll c => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono c.roll mono h
  | unroll c same => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (.unroll c same) mono h
  | fold alg t same => intro _ _ _ _ mono h; rw [val_lowerable_iff] at h ⊢; exact subst_lowered_mono (.fold alg t same) mono h
  | argsCons f r => intro _ _ _ _ mono h; rw [args_lowerable_iff] at h ⊢; exact subst_lowered_mono (f.argsCons r) mono h
  | ret v =>
      intro _ _ _ _ mono h
      simp only [phrase_walk] at h ⊢
      exact subst_lowered_mono v mono h
  | prim p args =>
      intro _ _ _ _ mono h
      simp only [phrase_walk] at h ⊢
      exact subst_lowered_mono args mono h
  | memRec _ _ _ _ | rankFix _ _ _ _ _ | normalizeTotal _ | thunk _ | score _
  | superpose _ _ | mem _ _ | force _ | fix _ _ =>
      intro _ _ _ _ _ h; simp [phrase_walk] at h

theorem Certified.bindRet {context : Ctx} {bound result : Ty} {grade : Grade}
    (value : Val context bound) (body : Code (bound :: context) grade result) :
    Certified (Code.bind (Code.ret value) body) (body.instantiate value) where
  refines := Rewrite.ret_bind_lawRefines (LawRefines.refl value) body
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact subst_lowerable body (substFixesBelow_single value h.1) h.2

theorem Certified.bindRet_eq {context : Ctx} {bound result : Ty} {grade : Grade}
    (value : Val context bound) (body : Code (bound :: context) grade result)
    {target : Code context grade result} (eq : body.instantiate value = target) :
    Certified (Code.bind (Code.ret value) body) target :=
  eq ▸ Certified.bindRet value body

theorem Certified.bindAssoc_prob {context : Ctx} {first middle ty : Ty}
    {inner outer : Grade}
    (program : Code context .prob first)
    (next : Code (first :: context) inner middle)
    (body : Code (middle :: context) outer ty) :
    Certified ((Phrase.bind program next).bind body)
      (@Phrase.bind context first ty .prob (inner.join outer) program
        (Phrase.bind next
          (body.rename (Renaming.lift (Renaming.weaken first))))) where
  refines := Rewrite.bind_assoc_lawRefines program next body
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true, lowerable_rename] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2⟩

theorem Certified.bindAssoc_prob_eq {context : Ctx} {first middle ty : Ty}
    {inner outer : Grade}
    (program : Code context .prob first)
    (next : Code (first :: context) inner middle)
    (body : Code (middle :: context) outer ty)
    {body' : Code (middle :: first :: context) outer ty}
    (eq : body.rename (Renaming.lift (Renaming.weaken first)) = body') :
    Certified ((Phrase.bind program next).bind body)
      (@Phrase.bind context first ty .prob (inner.join outer) program (Phrase.bind next body')) :=
  eq ▸ Certified.bindAssoc_prob program next body

theorem Certified.bindAssoc_sfin {context : Ctx} {first middle ty : Ty}
    {inner outer : Grade}
    (program : Code context .sfin first)
    (next : Code (first :: context) inner middle)
    (body : Code (middle :: context) outer ty) :
    Certified ((Phrase.bind program next).bind body)
      (@Phrase.bind context first ty .sfin (inner.join outer) program
        (Phrase.bind next
          (body.rename (Renaming.lift (Renaming.weaken first))))) where
  refines := Rewrite.bind_assoc_sfin_lawRefines program next body
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true, lowerable_rename] at h ⊢
    exact ⟨h.1.1, h.1.2, h.2⟩

theorem Certified.bindAssoc_sfin_eq {context : Ctx} {first middle ty : Ty}
    {inner outer : Grade}
    (program : Code context .sfin first)
    (next : Code (first :: context) inner middle)
    (body : Code (middle :: context) outer ty)
    {body' : Code (middle :: first :: context) outer ty}
    (eq : body.rename (Renaming.lift (Renaming.weaken first)) = body') :
    Certified ((Phrase.bind program next).bind body)
      (@Phrase.bind context first ty .sfin (inner.join outer) program (Phrase.bind next body')) :=
  eq ▸ Certified.bindAssoc_sfin program next body

theorem Certified.bindRetUnitDrop {context : Ctx} {grade : Grade} {result : Ty}
    (body : Code (.unit :: context) grade result)
    (dropped : Code context grade result)
    (eq : dropped.weaken .unit = body) :
    Certified (Code.bind (Code.ret .unit) body) dropped := by
  have h : body.instantiate .unit = dropped := by
    rw [← eq]
    exact Phrase.subst_single_rename dropped .unit
  exact Certified.bindRet_eq .unit body h

theorem Certified.bindReturn_prob {context : Ctx} {ty : Ty}
    (source : Code context .prob ty) :
    Certified (Phrase.bind source (Phrase.ret (Phrase.var .head))) source where
  refines := Rewrite.bind_return_lawRefines source
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact h.1

theorem Certified.bindReturn_sfin {context : Ctx} {ty : Ty}
    (source : Code context .sfin ty) :
    Certified (Phrase.bind source (Phrase.ret (Phrase.var .head))) source where
  refines := by
    intro region safe
    have sSafe := Safe.bind_source safe
    refine ⟨sSafe, Hom.ext fun point => ?_⟩
    rw [Safe.bindOn_apply]
    have spec := Classical.choose_spec (Safe.bind_safe_witness safe).2
    have kEq : ∀ (value : (space ty).Carrier)
        (member : region.bindRegion (Classical.choose (Safe.bind_safe_witness safe).2) (point, value)),
        (Safe.meaningOn (Phrase.ret (Phrase.var Var.head))
          (Classical.choose (Safe.bind_safe_witness safe).2) spec.2.1
          ((region.bindMap (Classical.choose (Safe.bind_safe_witness safe).2)).apply ⟨(point, value), member⟩)) =
          Space.Monad.Laws.unit .prob (space ty) value := by
      intro value member
      rw [Safe.ret_apply, Safe.varOn_apply]
      rfl
    have gSeq := Safe.Compare.glueSequence_sequence .sfin .prob
      (Safe.meaningOn source region safe.bind_source) spec.1
      ((Safe.meaningOn (Phrase.ret (Phrase.var .head))
        (Classical.choose (Safe.bind_safe_witness safe).2) spec.2.1).comp
          (region.bindMap (Classical.choose (Safe.bind_safe_witness safe).2)))
      spec.2.2
      (Safe.meaningOn source region sSafe)
      (Hom.comp (Space.Monad.Laws.unit .prob (space ty)) (Space.first _ _))
      point point rfl kEq
    have seqEq : Space.Monad.Laws.sequence .sfin .prob (Safe.meaningOn source region sSafe)
        (Hom.comp (Space.Monad.Laws.unit .prob (space ty)) (Space.first _ _)) point =
        (Safe.meaningOn source region sSafe).apply point := by
      apply Space.Monad.Laws.embed_injective .sfin _
      have embSeq :
          (Space.Monad.Laws.embed .sfin (space ty)).apply
              ((Space.Monad.Laws.sequence .sfin .prob (Safe.meaningOn source region sSafe)
                  (Hom.comp (Space.Monad.Laws.unit .prob (space ty)) (Space.first _ _))).apply
                point) =
            (SFinite.bindContext ((Space.Monad.Laws.embed .sfin (space ty)).comp (Safe.meaningOn source region sSafe))
                (Hom.comp (Hom.comp (Space.Monad.Laws.embed .prob (space ty))
                    (Hom.comp (Space.Monad.Laws.unit .prob (space ty)) (Space.first _ _)))
                  (region.space.swap (space ty)))).apply point :=
        Safe.Compare.sequence_embed .sfin .prob
          (Safe.meaningOn source region sSafe)
          (Hom.comp (Space.Monad.Laws.unit .prob (space ty)) (Space.first _ _))
          point
      rw [embSeq, SFinite.bindContext_apply]
      refine (congrArg (SFinite.bind _) (Hom.ext fun value => ?_)).trans
        (SFinite.bind_unit _)
      exact Space.Laws.embed_unit .prob value
    exact (gSeq.trans seqEq).symm
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact h.1

theorem Certified.bind_source {context : Ctx} {first ty : Ty} {left right : Grade}
    {source rewritten : Code context left first}
    (body : Code (first :: context) right ty)
    (hs : Certified source rewritten) :
    Certified (Phrase.bind source body) (Phrase.bind rewritten body) where
  refines := Rewrite.bind_source_lawRefines body hs.refines
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨hs.lowerable h.1, h.2⟩

theorem Certified.bind_body {context : Ctx} {first ty : Ty} {left right : Grade}
    (source : Code context left first)
    {body rewritten : Code (first :: context) right ty}
    (hb : Certified body rewritten) :
    Certified (Phrase.bind source body) (Phrase.bind source rewritten) where
  refines := Rewrite.bind_congr_lawRefines source hb.refines
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hb.lowerable h.2⟩

theorem Certified.bind {context : Ctx} {first ty : Ty} {left right : Grade}
    {source source' : Code context left first}
    {body body' : Code (first :: context) right ty}
    (hs : Certified source source') (hb : Certified body body') :
    Certified (Phrase.bind source body) (Phrase.bind source' body') :=
  (Certified.bind_source body hs).trans (Certified.bind_body source' hb)

theorem Certified.lift {context : Ctx} {result : Ty}
    {body rewritten : Code context .prob result}
    (hb : Certified body rewritten) :
    Certified (Phrase.lift body) (Phrase.lift rewritten) where
  refines := Rewrite.lift_congr_lawRefines hb.refines
  lowerable h := hb.lowerable h

theorem Certified.promote {context : Ctx} {result : Ty}
    {body rewritten : Code context .sfin result}
    (notFix : IsFix body = false)
    (hb : Certified body rewritten) :
    Certified (Phrase.promote body) (Phrase.promote rewritten) where
  refines := Rewrite.promote_congr_lawRefines hb.refines
  lowerable h := by
    rcases lowerable_promote h with ⟨isFix, _⟩ | ⟨_, low⟩
    · simp [isFix] at notFix
    · change (StateLoop rewritten || Lowerable rewritten) = true
      rw [hb.lowerable low, Bool.or_true]

theorem Certified.ret {context : Ctx} {ty : Ty}
    {value rewritten : Val context ty}
    (hv : Certified value rewritten) :
    Certified (Phrase.ret value) (Phrase.ret rewritten) where
  refines := Rewrite.ret_congr_lawRefines hv.refines
  lowerable h := hv.valLowered h

theorem Certified.score {context : Ctx}
    {weight rewritten : Val context (.real .nonneg)}
    (hw : Certified weight rewritten) :
    Certified (Phrase.score weight) (Phrase.score rewritten) where
  refines := Rewrite.score_congr_lawRefines hw.refines
  lowerable h := by simp [phrase_walk] at h

theorem Certified.sumCases_branches {context : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : Val context (.sum left right))
    {first first' : Code (left :: context) grade result}
    {second second' : Code (right :: context) grade result}
    (hf : Certified first first') (hs : Certified second second') :
    Certified (Phrase.sumCases scrutinee first second)
      (Phrase.sumCases scrutinee first' second') where
  refines := Rewrite.sumCases_congr_lawRefines scrutinee hf.refines hs.refines
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hf.lowerable h.2.1, hs.lowerable h.2.2⟩

private theorem cases_sumCases_tag {context : Ctx} {left right : Ty}
    {codomain : Space Space.Types.randomSource} {region : Region context}
    {t₁ t₂ : Hom region.space (Space.Types.space (.sum left right))} (ht : t₁ = t₂)
    {l₁ : Hom (region.leftCases t₁).space codomain} {l₂ : Hom (region.leftCases t₂).space codomain}
    {r₁ : Hom (region.rightCases t₁).space codomain} {r₂ : Hom (region.rightCases t₂).space codomain}
    (hl : ∀ (v : (Space.Types.space left).Carrier × (Space.Types.environment context).Carrier)
      (h₁ : region.leftCases t₁ v) (h₂ : region.leftCases t₂ v), l₁ ⟨v, h₁⟩ = l₂ ⟨v, h₂⟩)
    (hr : ∀ (v : (Space.Types.space right).Carrier × (Space.Types.environment context).Carrier)
      (h₁ : region.rightCases t₁ v) (h₂ : region.rightCases t₂ v), r₁ ⟨v, h₁⟩ = r₂ ⟨v, h₂⟩)
    (point : region.space.Carrier) :
    Hom.cases (Hom.leftRegion_measurable t₁) (Hom.comp l₁ (region.leftCasesMap t₁))
      (Hom.comp r₁ (region.rightCasesMap t₁)) point =
    Hom.cases (Hom.leftRegion_measurable t₂) (Hom.comp l₂ (region.leftCasesMap t₂))
      (Hom.comp r₂ (region.rightCasesMap t₂)) point := by
  subst ht
  by_cases member : Hom.leftRegion t₁ point
  · rw [Hom.cases_inside (Hom.leftRegion_measurable t₁) _ _ point member,
      Hom.cases_inside (Hom.leftRegion_measurable t₁) _ _ point member]
    exact hl _ _ _
  · rw [Hom.cases_outside (Hom.leftRegion_measurable t₁) _ _ point member,
      Hom.cases_outside (Hom.leftRegion_measurable t₁) _ _ point member]
    exact hr _ _ _

private theorem cases_ite_tag {context : Ctx} {result : Ty} {region : Region context}
    {t₁ t₂ : Hom region.space (Space.Types.space .bool)} (ht : t₁ = t₂)
    {f₁ : Hom (region.restrict (region.holds t₁)).space (Space.Types.space result)}
    {f₂ : Hom (region.restrict (region.holds t₂)).space (Space.Types.space result)}
    {s₁ : Hom (region.restrict (Measure.Set.complement (region.holds t₁))).space (Space.Types.space result)}
    {s₂ : Hom (region.restrict (Measure.Set.complement (region.holds t₂))).space (Space.Types.space result)}
    (hf : ∀ v h₁ h₂, f₁ ⟨v, h₁⟩ = f₂ ⟨v, h₂⟩)
    (hs : ∀ v h₁ h₂, s₁ ⟨v, h₁⟩ = s₂ ⟨v, h₂⟩)
    (point : region.space.Carrier) :
    Hom.cases (region.holds_measurable t₁) (Hom.comp f₁ (region.restrictMap _))
      (Hom.comp s₁ (region.restrictMap _)) point =
    Hom.cases (region.holds_measurable t₂) (Hom.comp f₂ (region.restrictMap _))
      (Hom.comp s₂ (region.restrictMap _)) point := by
  subst ht
  by_cases member : t₁ point = true
  · rw [Hom.cases_inside (region.holds_measurable t₁) _ _ point member,
      Hom.cases_inside (region.holds_measurable t₁) _ _ point member]
    exact hf _ _ _
  · rw [Hom.cases_outside (region.holds_measurable t₁) _ _ point member,
      Hom.cases_outside (region.holds_measurable t₁) _ _ point member]
    exact hs _ _ _

theorem Certified.sumCases_scrutinee {context : Ctx} {left right result : Ty} {grade : Grade}
    {scrutinee scrutinee' : Val context (.sum left right)}
    (hs : Certified scrutinee scrutinee')
    (first : Code (left :: context) grade result)
    (second : Code (right :: context) grade result) :
    Certified (Phrase.sumCases scrutinee first second)
      (Phrase.sumCases scrutinee' first second) where
  refines := by
    intro region safe
    obtain ⟨scrutSafe', scrutEq⟩ := hs.refines region (Safe.sumCases_scrutinee safe)
    have fstSafe : Safe first (region.leftCases (Safe.meaningOn scrutinee' region scrutSafe')) := by
      rw [scrutEq]
      exact Safe.sumCases_first safe
    have sndSafe : Safe second (region.rightCases (Safe.meaningOn scrutinee' region scrutSafe')) := by
      rw [scrutEq]
      exact Safe.sumCases_second safe
    refine ⟨Safe.sumCases scrutSafe' fstSafe sndSafe, Hom.ext fun point => ?_⟩
    rw [Safe.sumCasesOn_apply scrutinee' first second _ scrutSafe' fstSafe sndSafe point,
      Safe.sumCasesOn_apply scrutinee first second safe (Safe.sumCases_scrutinee safe)
        (Safe.sumCases_first safe) (Safe.sumCases_second safe) point]
    exact cases_sumCases_tag scrutEq
      (fun _ h₁ h₂ => Safe.meaningOn_coherent first _ _ h₁ h₂)
      (fun _ h₁ h₂ => Safe.meaningOn_coherent second _ _ h₁ h₂)
      point
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨hs.valLowered h.1, h.2.1, h.2.2⟩

theorem Certified.sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
    {scrutinee scrutinee' : Val context (.sum left right)}
    {first first' : Code (left :: context) grade result}
    {second second' : Code (right :: context) grade result}
    (hs : Certified scrutinee scrutinee') (hf : Certified first first')
    (hsec : Certified second second') :
    Certified (Phrase.sumCases scrutinee first second)
      (Phrase.sumCases scrutinee' first' second') :=
  (Certified.sumCases_scrutinee hs first second).trans (Certified.sumCases_branches scrutinee' hf hsec)

theorem Certified.foldM_body {context : Ctx} {element state : Ty} {grade : Grade}
    {initial initial' : Code context grade state}
    {step step' : Code (element :: state :: context) grade state}
    (rows : Val context (.list element))
    (hi : Certified initial initial') (hs : Certified step step') :
    Certified (Phrase.foldM initial step rows) (Phrase.foldM initial' step' rows) where
  refines := Rewrite.foldM_congr_lawRefines rows hi.refines hs.refines
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, hi.lowerable h.2.2.1, hs.lowerable h.2.2.2.1, h.2.2.2.2⟩

theorem Certified.foldM_rows {context : Ctx} {element state : Ty} {grade : Grade}
    (initial : Code context grade state)
    (step : Code (element :: state :: context) grade state)
    {rows rows' : Val context (.list element)}
    (hr : Certified rows rows') :
    Certified (Phrase.foldM initial step rows) (Phrase.foldM initial step rows') where
  refines := by
    intro region safe
    obtain ⟨rowsSafe', rowsEq⟩ := hr.refines region (Safe.foldM_rows safe)
    refine ⟨Safe.foldM (Safe.foldM_initial safe) (Safe.foldM_step safe) rowsSafe',
      Hom.ext fun point => ?_⟩
    rw [Safe.foldMOn_apply initial step rows' _ point, Safe.foldMOn_apply initial step rows safe point,
      rowsEq]
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hr.valLowered h.2.2.2.2⟩

theorem Certified.foldM {context : Ctx} {element state : Ty} {grade : Grade}
    {initial initial' : Code context grade state}
    {step step' : Code (element :: state :: context) grade state}
    {rows rows' : Val context (.list element)}
    (hi : Certified initial initial') (hs : Certified step step')
    (hr : Certified rows rows') :
    Certified (Phrase.foldM initial step rows) (Phrase.foldM initial' step' rows') :=
  (Certified.foldM_body rows hi hs).trans (Certified.foldM_rows initial' step' hr)

theorem Certified.vmap_body {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : Val context (.tensor shape argument))
    {body body' : Code (argument :: context) grade result}
    (hb : Certified body body') :
    Certified (Phrase.vmap values body) (Phrase.vmap values body') where
  refines := Rewrite.vmap_congr_lawRefines values hb.refines
  lowerable h := by
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hb.lowerable h.2⟩

theorem Certified.force {context : Ctx} {grade : Grade} {result : Ty}
    {suspended suspended' : Val context (.thunk grade result)}
    (hs : Certified suspended suspended') :
    Certified (Phrase.force suspended) (Phrase.force suspended') where
  refines := Rewrite.force_congr_lawRefines hs.refines
  lowerable h := by simp [phrase_walk] at h

theorem Certified.argsCons {context : Ctx} {ty : Ty} {types : List Ty}
    {first first' : Val context ty} {rest rest' : Phrase context (.args types)}
    (hf : Certified first first') (hr : Certified rest rest') :
    Certified (Phrase.argsCons first rest) (Phrase.argsCons first' rest') where
  refines := by
    intro region safe
    obtain ⟨fSafe, fEq⟩ := hf.refines region (Safe.argsCons_first safe)
    obtain ⟨rSafe, rEq⟩ := hr.refines region (Safe.argsCons_rest safe)
    refine ⟨Safe.argsCons fSafe rSafe, Hom.ext fun point => ?_⟩
    rw [Safe.argsConsOn_apply first' rest' _ fSafe rSafe point,
      Safe.argsConsOn_apply first rest safe (Safe.argsCons_first safe) (Safe.argsCons_rest safe) point,
      fEq, rEq]
  lowerable h := by
    rw [args_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨hf.valLowered h.1, hr.argsLowered h.2⟩

theorem Certified.prim {context : Ctx} (primitive : Prim)
    {args args' : Phrase context (.args primitive.parameters)}
    (ha : Certified args args') :
    Certified (Phrase.prim primitive args) (Phrase.prim primitive args') where
  refines := by
    intro region safe
    obtain ⟨aSafe, aEq⟩ := ha.refines region (Safe.prim_arguments safe)
    refine ⟨Safe.prim primitive aSafe, Hom.ext fun point => ?_⟩
    rw [Safe.primOn_apply primitive args' _ aSafe point,
      Safe.primOn_apply primitive args safe (Safe.prim_arguments safe) point, aEq]
  lowerable h := by
    rw [prim_lowerable_eq] at h ⊢
    exact ha.argsLowered h

theorem Certified.pair {context : Ctx} {left right : Ty}
    {first first' : Val context left} {second second' : Val context right}
    (hf : Certified first first') (hs : Certified second second') :
    Certified (Phrase.pair first second) (Phrase.pair first' second') where
  refines := by
    intro region safe
    obtain ⟨fSafe, fEq⟩ := hf.refines region (Safe.pair_first safe)
    obtain ⟨sSafe, sEq⟩ := hs.refines region (Safe.pair_second safe)
    refine ⟨Safe.pair fSafe sSafe, Hom.ext fun point => ?_⟩
    rw [Safe.pairOn_apply first' second' _ fSafe sSafe point,
      Safe.pairOn_apply first second safe (Safe.pair_first safe) (Safe.pair_second safe) point,
      fEq, sEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨hf.valLowered h.1, hs.valLowered h.2⟩

theorem Certified.projectFirst {context : Ctx} {left right : Ty}
    {child child' : Val context (.product left right)}
    (hc : Certified child child') :
    Certified (Phrase.projectFirst child) (Phrase.projectFirst child') where
  refines := by
    intro region safe
    obtain ⟨cSafe, cEq⟩ := hc.refines region (Safe.projectFirst_child safe)
    refine ⟨Safe.projectFirst cSafe, Hom.ext fun point => ?_⟩
    rw [Safe.projectFirstOn_apply child' _ cSafe point,
      Safe.projectFirstOn_apply child safe (Safe.projectFirst_child safe) point, cEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, hc.valLowered h.2.2⟩

theorem Certified.projectSecond {context : Ctx} {left right : Ty}
    {child child' : Val context (.product left right)}
    (hc : Certified child child') :
    Certified (Phrase.projectSecond child) (Phrase.projectSecond child') where
  refines := by
    intro region safe
    obtain ⟨cSafe, cEq⟩ := hc.refines region (Safe.projectSecond_child safe)
    refine ⟨Safe.projectSecond cSafe, Hom.ext fun point => ?_⟩
    rw [Safe.projectSecondOn_apply child' _ cSafe point,
      Safe.projectSecondOn_apply child safe (Safe.projectSecond_child safe) point, cEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, hc.valLowered h.2.2⟩

theorem Certified.inl {context : Ctx} {left right : Ty}
    {child child' : Val context left} (hc : Certified child child') :
    Certified (Phrase.inl (right := right) child) (Phrase.inl (right := right) child') where
  refines := by
    intro region safe
    obtain ⟨cSafe, cEq⟩ := hc.refines region (Safe.inl_child safe)
    refine ⟨Safe.inl cSafe, Hom.ext fun point => ?_⟩
    rw [Safe.inlOn_apply child' _ cSafe point,
      Safe.inlOn_apply child safe (Safe.inl_child safe) point, cEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, hc.valLowered h.2.2⟩

theorem Certified.inr {context : Ctx} {left right : Ty}
    {child child' : Val context right} (hc : Certified child child') :
    Certified (Phrase.inr (left := left) child) (Phrase.inr (left := left) child') where
  refines := by
    intro region safe
    obtain ⟨cSafe, cEq⟩ := hc.refines region (Safe.inr_child safe)
    refine ⟨Safe.inr cSafe, Hom.ext fun point => ?_⟩
    rw [Safe.inrOn_apply child' _ cSafe point,
      Safe.inrOn_apply child safe (Safe.inr_child safe) point, cEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, hc.valLowered h.2.2⟩

theorem Certified.unary {context : Ctx} {argument result : Ty} (op : UnaryOp argument result)
    {child child' : Val context argument} (hc : Certified child child') :
    Certified (Phrase.unary op child) (Phrase.unary op child') where
  refines := Rewrite.unary_congr_lawRefines op hc.refines
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    exact hc.valLowered h

theorem Certified.binary {context : Ctx} {left right result : Ty} (op : BinaryOp left right result)
    {first first' : Val context left} {second second' : Val context right}
    (hf : Certified first first') (hs : Certified second second') :
    Certified (Phrase.binary op first second) (Phrase.binary op first' second') where
  refines := by
    intro region safe
    obtain ⟨fSafe, fEq⟩ := hf.refines region (Safe.binary_left safe)
    obtain ⟨sSafe, sEq⟩ := hs.refines region (Safe.binary_right safe)
    refine ⟨Safe.binary op fSafe sSafe, Hom.ext fun point => ?_⟩
    rw [Safe.binaryOn_apply op first' second' _ fSafe sSafe point,
      Safe.binaryOn_apply op first second safe (Safe.binary_left safe) (Safe.binary_right safe) point,
      fEq, sEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨hf.valLowered h.1, hs.valLowered h.2⟩

theorem Certified.ite {context : Ctx} {result : Ty}
    {cond cond' : Val context .bool} {first first' : Val context result}
    {second second' : Val context result}
    (hc : Certified cond cond') (hf : Certified first first') (hs : Certified second second') :
    Certified (Phrase.ite cond first second) (Phrase.ite cond' first' second') where
  refines := by
    intro region safe
    obtain ⟨cSafe', cEq⟩ := hc.refines region (Safe.ite_condition safe)
    have fIn : Safe first (region.restrict (region.holds (Safe.meaningOn cond' region cSafe'))) := by
      rw [cEq]; exact Safe.ite_first safe
    have sIn : Safe second (region.restrict (region.holds (Safe.meaningOn cond' region cSafe')).complement) := by
      rw [cEq]; exact Safe.ite_second safe
    obtain ⟨fSafe', fEq⟩ := hf.refines _ fIn
    obtain ⟨sSafe', sEq⟩ := hs.refines _ sIn
    refine ⟨Safe.iteOn cSafe' fSafe' sSafe', Hom.ext fun point => ?_⟩
    rw [Safe.iteOn_apply cond' first' second' _ cSafe' fSafe' sSafe' point,
      Safe.iteOn_apply cond first second safe (Safe.ite_condition safe)
        (Safe.ite_first safe) (Safe.ite_second safe) point]
    exact cases_ite_tag cEq
      (fun _ h₁ h₂ => (congrFun (congrArg Hom.toFun fEq) ⟨_, h₁⟩).trans
        (Safe.meaningOn_coherent first _ _ h₁ h₂))
      (fun _ h₁ h₂ => (congrFun (congrArg Hom.toFun sEq) ⟨_, h₁⟩).trans
        (Safe.meaningOn_coherent second _ _ h₁ h₂))
      point
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨hc.valLowered h.1, hf.valLowered h.2.1, hs.valLowered h.2.2⟩

theorem Certified.valueSumCases {context : Ctx} {left right result : Ty}
    {scrutinee scrutinee' : Val context (.sum left right)}
    {first first' : Val (left :: context) result}
    {second second' : Val (right :: context) result}
    (hs : Certified scrutinee scrutinee') (hf : Certified first first')
    (hsec : Certified second second') :
    Certified (Phrase.valueSumCases scrutinee first second)
      (Phrase.valueSumCases scrutinee' first' second') where
  refines := by
    intro region safe
    obtain ⟨sSafe', sEq⟩ := hs.refines region (Safe.valueSumCases_scrutinee safe)
    have fIn : Safe first (region.leftCases (Safe.meaningOn scrutinee' region sSafe')) := by
      rw [sEq]; exact Safe.valueSumCases_first safe
    have gIn : Safe second (region.rightCases (Safe.meaningOn scrutinee' region sSafe')) := by
      rw [sEq]; exact Safe.valueSumCases_second safe
    obtain ⟨fSafe', fEq⟩ := hf.refines _ fIn
    obtain ⟨gSafe', gEq⟩ := hsec.refines _ gIn
    refine ⟨Safe.valueSumCasesOn sSafe' fSafe' gSafe', Hom.ext fun point => ?_⟩
    rw [Safe.valueSumCasesOn_apply scrutinee' first' second' _ sSafe' fSafe' gSafe' point,
      Safe.valueSumCasesOn_apply scrutinee first second safe (Safe.valueSumCases_scrutinee safe)
        (Safe.valueSumCases_first safe) (Safe.valueSumCases_second safe) point]
    exact cases_sumCases_tag sEq
      (fun _ h₁ h₂ => (congrFun (congrArg Hom.toFun fEq) ⟨_, h₁⟩).trans
        (Safe.meaningOn_coherent first _ _ h₁ h₂))
      (fun _ h₁ h₂ => (congrFun (congrArg Hom.toFun gEq) ⟨_, h₁⟩).trans
        (Safe.meaningOn_coherent second _ _ h₁ h₂))
      point
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨hs.valLowered h.1, hf.valLowered h.2.1, hsec.valLowered h.2.2⟩

theorem Certified.app {context : Ctx} {argument result : Ty}
    {fn fn' : Val context (.arrow argument result)}
    {arg arg' : Val context argument}
    (hf : Certified fn fn') (ha : Certified arg arg') :
    Certified (Phrase.app fn arg) (Phrase.app fn' arg') where
  refines := by
    intro region safe
    obtain ⟨fSafe, fEq⟩ := hf.refines region (Safe.app_function safe)
    obtain ⟨aSafe, aEq⟩ := ha.refines region (Safe.app_argument safe)
    refine ⟨Safe.app fSafe aSafe, Hom.ext fun point => ?_⟩
    rw [Safe.appOn_apply fn' arg' _ fSafe aSafe point,
      Safe.appOn_apply fn arg safe (Safe.app_function safe) (Safe.app_argument safe) point,
      fEq, aEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨hf.valLowered h.1, ha.valLowered h.2⟩

theorem Certified.lam {context : Ctx} {argument result : Ty}
    {body body' : Val (argument :: context) result}
    (hb : Certified body body') :
    Certified (Phrase.lam body) (Phrase.lam body') where
  refines := by
    intro region safe
    obtain ⟨bSafe', bEq⟩ := hb.refines (region.extend argument) (Safe.lam_body safe)
    refine ⟨Safe.lamOn bSafe', Hom.ext fun point => ?_⟩
    apply Hom.ext
    intro value
    rw [Safe.lamOn_apply body' _ bSafe' point value,
      Safe.lamOn_apply body safe (Safe.lam_body safe) point value, bEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, hb.valLowered h.2.2⟩

theorem Certified.roll {context : Ctx} {children : Children} {fields : Fields children}
    {sort : Nat} {child child' : Val context (Ty.layer children fields sort)}
    (hc : Certified child child') :
    Certified (Phrase.roll child) (Phrase.roll child') where
  refines := by
    intro region safe
    obtain ⟨cSafe, cEq⟩ := hc.refines region (Safe.roll_child safe)
    refine ⟨Safe.roll cSafe, Hom.ext fun point => ?_⟩
    rw [Safe.rollOn_apply child' _ cSafe point,
      Safe.rollOn_apply child safe (Safe.roll_child safe) point, cEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hc.valLowered h.2⟩

theorem Certified.mem {context : Ctx} {key result : Ty} (evidence : Key key)
    {body rewritten : Code (key :: context) .prob result}
    (hb : Certified body rewritten) :
    Certified (Phrase.mem evidence body) (Phrase.mem evidence rewritten) where
  refines := by
    intro region safe
    obtain ⟨bodySafe, same⟩ := hb.refines (region.extend key) safe.mem_body
    refine ⟨Safe.memOn evidence bodySafe safe.mem_evidence, Hom.ext fun point => ?_⟩
    rw [Safe.memOn_apply, Safe.memOn_apply, same]
  lowerable h := by simp [phrase_walk] at h

theorem Certified.fold {context : Ctx} {children : Children} {fields : Fields children}
    {results : List Ty} {sort : Nat} {result : Ty}
    (same : PLift (results.getD sort .unit = result))
    {algebra algebra' : Val context (.algebra fields results)}
    {tree tree' : Val context (.data children fields sort)}
    (ha : Certified algebra algebra') (ht : Certified tree tree') :
    Certified (Phrase.fold algebra tree same) (Phrase.fold algebra' tree' same) where
  refines := by
    intro region safe
    obtain ⟨aSafe, aEq⟩ := ha.refines region (Safe.fold_algebra safe)
    obtain ⟨tSafe, tEq⟩ := ht.refines region (Safe.fold_tree safe)
    cases same
    case up eq =>
      subst eq
      refine ⟨Safe.fold aSafe tSafe, Hom.ext fun point => ?_⟩
      rw [Safe.foldOn_apply algebra' tree' _ aSafe tSafe point,
        Safe.foldOn_apply algebra tree safe (Safe.fold_algebra safe) (Safe.fold_tree safe) point,
        aEq, tEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, h.2.1, ha.valLowered h.2.2.1, ht.valLowered h.2.2.2⟩

theorem Certified.unroll {context : Ctx} {children : Children} {fields : Fields children}
    {sort : Nat} {layer : Ty} (same : PLift (Ty.layer children fields sort = layer))
    {child child' : Val context (.data children fields sort)}
    (hc : Certified child child') :
    Certified (Phrase.unroll child same) (Phrase.unroll child' same) where
  refines := by
    intro region safe
    obtain ⟨cSafe, cEq⟩ := hc.refines region (Safe.unroll_child safe)
    cases same
    case up eq =>
      subst eq
      refine ⟨Safe.unroll cSafe, Hom.ext fun point => ?_⟩
      rw [Safe.unrollOn_apply child' _ cSafe point,
        Safe.unrollOn_apply child safe (Safe.unroll_child safe) point, cEq]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, hc.valLowered h.2⟩

theorem Certified.first {context : Ctx} {left right : Ty}
    (a : Val context left) (b : Val context right) :
    Certified (Phrase.projectFirst (Phrase.pair a b)) a where
  refines := by
    intro region safe
    have sA := Safe.pair_first (Safe.projectFirst_child safe)
    refine ⟨sA, Hom.ext fun point => ?_⟩
    rw [Safe.projectFirstOn_apply (Phrase.pair a b) safe (Safe.projectFirst_child safe) point,
      Safe.pairOn_apply a b (Safe.projectFirst_child safe) sA
        (Safe.pair_second (Safe.projectFirst_child safe)) point]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact h.2.2.1

theorem Certified.second {context : Ctx} {left right : Ty}
    (a : Val context left) (b : Val context right) :
    Certified (Phrase.projectSecond (Phrase.pair a b)) b where
  refines := by
    intro region safe
    have sB := Safe.pair_second (Safe.projectSecond_child safe)
    refine ⟨sB, Hom.ext fun point => ?_⟩
    rw [Safe.projectSecondOn_apply (Phrase.pair a b) safe (Safe.projectSecond_child safe) point,
      Safe.pairOn_apply a b (Safe.projectSecond_child safe)
        (Safe.pair_first (Safe.projectSecond_child safe)) sB point]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact h.2.2.2

theorem Certified.unrollRoll {context : Ctx} {children : Children} {fields : Fields children}
    {sort : Nat} (child : Val context (Ty.layer children fields sort)) :
    Certified (Phrase.unroll (Phrase.roll child) ⟨rfl⟩) child where
  refines := by
    intro region safe
    have sC := Safe.roll_child (Safe.unroll_child safe)
    refine ⟨sC, Hom.ext fun point => ?_⟩
    rw [Safe.unrollOn_apply (Phrase.roll child) safe (Safe.unroll_child safe) point,
      Safe.rollOn_apply child (Safe.unroll_child safe) sC point]
    exact (congrFun (congrArg Hom.toFun (Data.unroll_roll fields sort))
      ((Safe.meaningOn child region sC).apply point)).symm
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact h.2.2

theorem Certified.valueSumCasesLeft_eq {context : Ctx} {left right result : Ty}
    (a : Val context left) (first : Val (left :: context) result) (second : Val (right :: context) result)
    {target : Val context result} (eq : first.instantiate a = target) :
    Certified (Phrase.valueSumCases (Phrase.inl (right := right) a) first second) target where
  refines := by
    subst eq
    intro region safe
    have aSafe := Safe.inl_child (Safe.valueSumCases_scrutinee safe)
    have tagged : ∀ point,
        Safe.meaningOn (Phrase.inl (right := right) a) region (Safe.valueSumCases_scrutinee safe) point =
          .inl (Safe.meaningOn a region aSafe point) :=
      fun point => Safe.inlOn_apply a (Safe.valueSumCases_scrutinee safe) aSafe point
    obtain ⟨selected, equal⟩ :=
      Safe.Region.instantiate_safe_at first a aSafe (Safe.valueSumCases_first safe)
        fun point => ⟨point.property, tagged point⟩
    refine ⟨selected, Hom.ext fun point => ?_⟩
    exact (equal point).trans
      ((Safe.Region.cases_left _ _ (Safe.meaningOn second _ (Safe.valueSumCases_second safe))
        point (tagged point)).symm.trans
          (Safe.valueSumCasesOn_apply (Phrase.inl a) first second safe (Safe.valueSumCases_scrutinee safe)
            (Safe.valueSumCases_first safe) (Safe.valueSumCases_second safe) point).symm)
  lowerable h := by
    rw [← eq]
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact val_lowerable_iff _ ▸ subst_lowerable first (substFixesBelow_single a h.1.2.2)
      (val_lowerable_iff _ ▸ h.2.1)

theorem Certified.valueSumCasesRight_eq {context : Ctx} {left right result : Ty}
    (b : Val context right) (first : Val (left :: context) result) (second : Val (right :: context) result)
    {target : Val context result} (eq : second.instantiate b = target) :
    Certified (Phrase.valueSumCases (Phrase.inr (left := left) b) first second) target where
  refines := by
    subst eq
    intro region safe
    have bSafe := Safe.inr_child (Safe.valueSumCases_scrutinee safe)
    have tagged : ∀ point,
        Safe.meaningOn (Phrase.inr (left := left) b) region (Safe.valueSumCases_scrutinee safe) point =
          .inr (Safe.meaningOn b region bSafe point) :=
      fun point => Safe.inrOn_apply b (Safe.valueSumCases_scrutinee safe) bSafe point
    obtain ⟨selected, equal⟩ :=
      Safe.Region.instantiate_safe_at second b bSafe (Safe.valueSumCases_second safe)
        fun point => ⟨point.property, tagged point⟩
    refine ⟨selected, Hom.ext fun point => ?_⟩
    exact (equal point).trans
      ((Safe.Region.cases_right _ (Safe.meaningOn first _ (Safe.valueSumCases_first safe)) _
        point (tagged point)).symm.trans
          (Safe.valueSumCasesOn_apply (Phrase.inr b) first second safe (Safe.valueSumCases_scrutinee safe)
            (Safe.valueSumCases_first safe) (Safe.valueSumCases_second safe) point).symm)
  lowerable h := by
    rw [← eq]
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact val_lowerable_iff _ ▸ subst_lowerable second (substFixesBelow_single b h.1.2.2)
      (val_lowerable_iff _ ▸ h.2.2)

theorem Certified.sumCasesLeft_eq {context : Ctx} {left right result : Ty} {grade : Grade}
    (a : Val context left) (first : Code (left :: context) grade result)
    (second : Code (right :: context) grade result)
    {target : Code context grade result} (eq : first.instantiate a = target) :
    Certified (Phrase.sumCases (Phrase.inl (right := right) a) first second) target where
  refines := by
    subst eq
    intro region safe
    obtain ⟨selected, equal⟩ :=
      Safe.Region.sumCases_inl_safe a first second safe (Safe.inl_child (Safe.sumCases_scrutinee safe))
    exact ⟨selected, Hom.ext fun point => (equal point).symm⟩
  lowerable h := by
    rw [← eq]
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact subst_lowerable first (substFixesBelow_single a h.1.2.2) h.2.1

theorem Certified.sumCasesRight_eq {context : Ctx} {left right result : Ty} {grade : Grade}
    (b : Val context right) (first : Code (left :: context) grade result)
    (second : Code (right :: context) grade result)
    {target : Code context grade result} (eq : second.instantiate b = target) :
    Certified (Phrase.sumCases (Phrase.inr (left := left) b) first second) target where
  refines := by
    subst eq
    intro region safe
    obtain ⟨selected, equal⟩ :=
      Safe.Region.sumCases_inr_safe b first second safe (Safe.inr_child (Safe.sumCases_scrutinee safe))
    exact ⟨selected, Hom.ext fun point => (equal point).symm⟩
  lowerable h := by
    rw [← eq]
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact subst_lowerable second (substFixesBelow_single b h.1.2.2) h.2.2

theorem Certified.beta_eq {context : Ctx} {argument result : Ty}
    (body : Val (argument :: context) result) (arg : Val context argument)
    {target : Val context result} (eq : body.instantiate arg = target) :
    Certified (Phrase.app (Phrase.lam body) arg) target where
  refines := eq ▸ Rewrite.beta_lawRefines body arg
  lowerable h := by
    rw [← eq]
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact val_lowerable_iff _ ▸ subst_lowerable body (substFixesBelow_single arg h.2)
      (val_lowerable_iff _ ▸ h.1.2.2)

theorem Certified.zeroAdd {context : Ctx} {d e : Domain}
    (row : Domain.addRow d e = some e)
    (z : d.RatIn) (hz : z.val = 0) (second : Val context (.real e)) :
    Certified (Phrase.binary (.add row) (Phrase.literal (.real d) z) second) second where
  refines := by
    intro region safe
    have s₂ := Safe.binary_right safe
    refine ⟨s₂, Hom.ext fun point => ?_⟩
    have s₁ := Safe.binary_left safe
    rw [Safe.binaryOn_apply (.add row) (Phrase.literal (.real d) z) second safe s₁ s₂ point,
      Safe.literalOn_apply (.real d) z s₁ point]
    apply Subtype.ext
    show ((Safe.meaningOn second region s₂).apply point).val =
      Dedekind.add (Dedekind.selection.ofRat z.val) ((Safe.meaningOn second region s₂).apply point).val
    rw [hz, Dedekind.ofRat_zero, Dedekind.zero_add]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact h.2

theorem Certified.addZero {context : Ctx} {d e : Domain}
    (row : Domain.addRow d e = some d)
    (first : Val context (.real d)) (z : e.RatIn) (hz : z.val = 0) :
    Certified (Phrase.binary (.add row) first (Phrase.literal (.real e) z)) first where
  refines := by
    intro region safe
    have s₁ := Safe.binary_left safe
    refine ⟨s₁, Hom.ext fun point => ?_⟩
    have s₂ := Safe.binary_right safe
    rw [Safe.binaryOn_apply (.add row) first (Phrase.literal (.real e) z) safe s₁ s₂ point,
      Safe.literalOn_apply (.real e) z s₂ point]
    apply Subtype.ext
    show ((Safe.meaningOn first region s₁).apply point).val =
      Dedekind.add ((Safe.meaningOn first region s₁).apply point).val (Dedekind.selection.ofRat z.val)
    rw [hz, Dedekind.ofRat_zero, Dedekind.add_zero]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact h.1

theorem Certified.oneMul {context : Ctx} {d e : Domain}
    (row : Domain.mulRow d e = some e)
    (u : d.RatIn) (hu : u.val = 1) (second : Val context (.real e)) :
    Certified (Phrase.binary (.mul row) (Phrase.literal (.real d) u) second) second where
  refines := by
    intro region safe
    have s₂ := Safe.binary_right safe
    refine ⟨s₂, Hom.ext fun point => ?_⟩
    have s₁ := Safe.binary_left safe
    rw [Safe.binaryOn_apply (.mul row) (Phrase.literal (.real d) u) second safe s₁ s₂ point,
      Safe.literalOn_apply (.real d) u s₁ point]
    apply Subtype.ext
    show ((Safe.meaningOn second region s₂).apply point).val =
      Dedekind.mul (Dedekind.selection.ofRat u.val) ((Safe.meaningOn second region s₂).apply point).val
    rw [hu, Dedekind.ofRat_one, Dedekind.one_mul]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact h.2

theorem Certified.mulOne {context : Ctx} {d e : Domain}
    (row : Domain.mulRow d e = some d)
    (first : Val context (.real d)) (u : e.RatIn) (hu : u.val = 1) :
    Certified (Phrase.binary (.mul row) first (Phrase.literal (.real e) u)) first where
  refines := by
    intro region safe
    have s₁ := Safe.binary_left safe
    refine ⟨s₁, Hom.ext fun point => ?_⟩
    have s₂ := Safe.binary_right safe
    rw [Safe.binaryOn_apply (.mul row) first (Phrase.literal (.real e) u) safe s₁ s₂ point,
      Safe.literalOn_apply (.real e) u s₂ point]
    apply Subtype.ext
    show ((Safe.meaningOn first region s₁).apply point).val =
      Dedekind.mul ((Safe.meaningOn first region s₁).apply point).val (Dedekind.selection.ofRat u.val)
    rw [hu, Dedekind.ofRat_one, Dedekind.mul_one]
  lowerable h := by
    rw [val_lowerable_iff] at h ⊢
    simp only [phrase_walk, Bool.and_eq_true] at h
    exact h.1

theorem Certified.zeroMul {context : Ctx} {d e r : Domain}
    (row : Domain.mulRow d e = some r)
    (z : d.RatIn) (hz : z.val = 0) (hr : r.HoldsRat 0 = true) (second : Val context (.real e)) :
    Certified (Phrase.binary (.mul row) (Phrase.literal (.real d) z) second)
      (Phrase.literal (.real r) ⟨0, hr⟩) where
  refines := by
    intro region safe
    have s₁ := Safe.binary_left safe
    have s₂ := Safe.binary_right safe
    refine ⟨Safe.literal (.real r) ⟨0, hr⟩, Hom.ext fun point => ?_⟩
    rw [Safe.literalOn_apply (.real r) ⟨0, hr⟩ _ point,
      Safe.binaryOn_apply (.mul row) (Phrase.literal (.real d) z) second safe s₁ s₂ point,
      Safe.literalOn_apply (.real d) z s₁ point]
    apply Subtype.ext
    show Dedekind.selection.ofRat 0 =
      Dedekind.mul (Dedekind.selection.ofRat z.val) ((Safe.meaningOn second region s₂).apply point).val
    rw [hz, Dedekind.ofRat_zero, Dedekind.zero_mul]
  lowerable _ := rfl

theorem Certified.mulZero {context : Ctx} {d e r : Domain}
    (row : Domain.mulRow d e = some r)
    (first : Val context (.real d)) (z : e.RatIn) (hz : z.val = 0) (hr : r.HoldsRat 0 = true) :
    Certified (Phrase.binary (.mul row) first (Phrase.literal (.real e) z))
      (Phrase.literal (.real r) ⟨0, hr⟩) where
  refines := by
    intro region safe
    have s₁ := Safe.binary_left safe
    have s₂ := Safe.binary_right safe
    refine ⟨Safe.literal (.real r) ⟨0, hr⟩, Hom.ext fun point => ?_⟩
    rw [Safe.literalOn_apply (.real r) ⟨0, hr⟩ _ point,
      Safe.binaryOn_apply (.mul row) first (Phrase.literal (.real e) z) safe s₁ s₂ point,
      Safe.literalOn_apply (.real e) z s₂ point]
    apply Subtype.ext
    show Dedekind.selection.ofRat 0 =
      Dedekind.mul ((Safe.meaningOn first region s₁).apply point).val (Dedekind.selection.ofRat z.val)
    rw [hz, Dedekind.ofRat_zero, Dedekind.mul_zero]
  lowerable _ := rfl

theorem Certified.subst_call {source target : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment)
    (calleeSafe : Safe callee Measure.Set.univ)
    (σ₁ σ₂ : Substitution source target)
    (σ₁Safe : ∀ {ty} (v : Var source ty), Safe (σ₁ v) Measure.Set.univ)
    (hc : ∀ {ty} (v : Var source ty), Certified (σ₁ v) (σ₂ v)) :
    Certified (callee.subst σ₁) (callee.subst σ₂) where
  refines := by
    intro region safe
    have σ₂Univ : ∀ {ty} (v : Var source ty),
        ∃ s₂ : Safe (σ₂ v) Measure.Set.univ,
          Meaning.meaning (σ₂ v) s₂ = Meaning.meaning (σ₁ v) (σ₁Safe v) :=
      fun v => (hc v).refines.meaning (σ₁Safe v)
    let img₁ := Safe.Substitution.SafeKit.Images.ofSafe (fun v => Safe.of_univ (region := region) (σ₁Safe v))
    let img₂ := Safe.Substitution.SafeKit.Images.ofSafe (fun v => Safe.of_univ (region := region) (σ₂Univ v).choose)
    obtain ⟨safe₁, eq₁⟩ := Safe.Substitution.subst_safe callee σ₁ img₁ (fun _ => trivial) calleeSafe
    obtain ⟨safe₂, eq₂⟩ := Safe.Substitution.subst_safe callee σ₂ img₂ (fun _ => trivial) calleeSafe
    refine ⟨safe₂, Hom.ext fun point => ?_⟩
    have envEq : img₂.map point = img₁.map point := by
      apply Safe.Substitution.environment_ext
      intro ty v
      rw [Safe.Substitution.SafeKit.Images.lookup_map img₂ v point,
        Safe.Substitution.SafeKit.Images.lookup_map img₁ v point,
        Meaning.meaningOn_eq_meaning (σ₂ v) (σ₂Univ v).choose,
        Meaning.meaningOn_eq_meaning (σ₁ v) (σ₁Safe v)]
      have hSpec := (σ₂Univ v).choose_spec
      exact congrFun (congrArg Hom.toFun hSpec) point.val
    have p₁ := eq₁ point
    have p₂ := eq₂ point
    rw [envEq] at p₂
    exact (p₂.trans p₁.symm).trans
      (Safe.meaningOn_coherent (callee.subst σ₁) safe₁ safe point.property point.property)
  lowerable h :=
    subst_lowerable_mono callee ⟨fun v low => (hc v).valLowered low, fun _ _ below => absurd below (Nat.not_lt_zero _), fun _ _ _ bc _ => absurd bc (Nat.not_lt_zero _)⟩ h

theorem Substitution.comp_push {source middle target : Ctx} {bound : Ty}
    (rest : Substitution source middle) (arg : Val middle bound) (τ : Substitution middle target) :
    @Eq (Substitution (bound :: source) target)
      (Substitution.comp (Substitution.push rest arg) τ)
      (Substitution.push (Substitution.comp rest τ) (arg.subst τ)) := by
  funext ty v
  cases v <;> rfl

theorem Substitution.rename_push {source middle target : Ctx} {bound : Ty}
    (rest : Substitution source middle) (arg : Val middle bound) (ρ : Renaming middle target) :
    @Eq (Substitution (bound :: source) target)
      (Substitution.rename (Substitution.push rest arg) ρ)
      (Substitution.push (Substitution.rename rest ρ) (arg.rename ρ)) := by
  funext ty v
  cases v <;> rfl

theorem Substitution.rename_closed {target : Ctx} {other : Ctx} (ρ : Renaming target other) :
    @Eq (Substitution [] other)
      (Substitution.rename (Substitution.empty (target := target)) ρ)
      (Substitution.empty (target := other)) := by
  funext ty v
  nomatch v

theorem Substitution.comp_closed {target other : Ctx} (τ : Substitution target other) :
    @Eq (Substitution [] other)
      (Substitution.comp (Substitution.empty (target := target)) τ)
      (Substitution.empty (target := other)) := by
  funext ty v
  nomatch v

theorem Substitution.comp_callStep {source middle target : Ctx} {bound : Ty}
    (rest : Substitution source middle) (arg : Val middle bound) (τ : Substitution middle target) :
    @Eq (Substitution (bound :: source) target)
      (Substitution.comp (Substitution.comp (Substitution.lift rest) (Substitution.single arg)) τ)
      (Substitution.comp (Substitution.lift (Substitution.comp rest τ)) (Substitution.single (arg.subst τ))) := by
  rw [Substitution.comp_lift_single, Substitution.comp_push, Substitution.comp_lift_single]

theorem Substitution.rename_callStep {source middle target : Ctx} {bound : Ty}
    (rest : Substitution source middle) (arg : Val middle bound) (ρ : Renaming middle target) :
    @Eq (Substitution (bound :: source) target)
      (Substitution.rename (Substitution.comp (Substitution.lift rest) (Substitution.single arg)) ρ)
      (Substitution.comp (Substitution.lift (Substitution.rename rest ρ)) (Substitution.single (arg.rename ρ))) := by
  rw [Substitution.comp_lift_single, Substitution.rename_push, Substitution.comp_lift_single]

theorem Substitution.push_congr {source target : Ctx} {bound : Ty}
    {rest₁ rest₂ : Substitution source target}
    (hr : @Eq (Substitution source target) rest₁ rest₂) (arg : Val target bound) :
    @Eq (Substitution (bound :: source) target)
      (Substitution.push rest₁ arg) (Substitution.push rest₂ arg) := by
  rw [hr]

theorem subst_callStep_eq {source target : Ctx} {bound : Ty}
    {raw rest : Substitution source target}
    (hEq : @Eq (Substitution source target) raw rest) (arg : Val target bound) :
    @Eq (Substitution (bound :: source) target)
      (Substitution.comp (Substitution.lift raw) (Substitution.single arg))
      (Substitution.push rest arg) := by
  rw [hEq]
  exact Substitution.comp_lift_single rest arg

theorem subst_call_nil {target : Ctx} :
    ∀ {ty} (v : Var [] ty),
      Certified (Substitution.empty (target := target) v)
        (Substitution.empty (target := target) v)
  | _, v => nomatch v

theorem subst_call_push_eq {source target : Ctx} {bound : Ty}
    {σ₁ σ₂ : Substitution source target}
    (hRest : ∀ {ty} (v : Var source ty), Certified (σ₁ v) (σ₂ v))
    {arg₁ arg₂ : Val target bound} (hArg : Certified arg₁ arg₂) :
    ∀ {ty} (v : Var (bound :: source) ty),
      Certified (Substitution.push σ₁ arg₁ v) (Substitution.push σ₂ arg₂ v)
  | _, .head => hArg
  | _, .tail w => hRest w

theorem subst_safe_nil {target : Ctx} :
    ∀ {ty} (v : Var [] ty), Safe (Substitution.empty (target := target) v) Measure.Set.univ
  | _, v => nomatch v

theorem subst_safe_push {source target : Ctx} {bound : Ty}
    {σ : Substitution source target}
    (hRest : ∀ {ty} (v : Var source ty), Safe (σ v) Measure.Set.univ)
    {arg : Val target bound} (hArg : Safe arg Measure.Set.univ) :
    ∀ {ty} (v : Var (bound :: source) ty), Safe (Substitution.push σ arg v) Measure.Set.univ
  | _, .head => hArg
  | _, .tail w => hRest w

theorem subst_call_congr {source target : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment) {σ₁ σ₂ p₁ p₂ : Substitution source target}
    (eq₁ : @Eq (Substitution source target) σ₁ p₁)
    (eq₂ : @Eq (Substitution source target) σ₂ p₂)
    (hc : Certified (callee.subst p₁) (callee.subst p₂)) :
    Certified (callee.subst σ₁) (callee.subst σ₂) := by
  rw [eq₁, eq₂]
  exact hc

theorem subst_safe_congr {source target : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment) {σ p : Substitution source target}
    (eq : @Eq (Substitution source target) σ p)
    (calleeSafe : Safe callee Measure.Set.univ)
    (safeAll : ∀ {ty} (v : Var source ty), Safe (p v) Measure.Set.univ) :
    Safe (callee.subst σ) Measure.Set.univ :=
  eq ▸ Safe.subst callee p safeAll calleeSafe

theorem subst_subst_eq {source middle target : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment) {σ : Substitution source middle} {τ : Substitution middle target}
    {σ' : Substitution source target} (h : @Eq (Substitution source target) (Substitution.comp σ τ) σ') :
    (callee.subst σ).subst τ = callee.subst σ' :=
  (Phrase.subst_comp callee σ τ).trans (congrArg (Phrase.subst callee) h)

theorem rename_subst_eq {source middle target : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment) {σ : Substitution source middle} {ρ : Renaming middle target}
    {σ' : Substitution source target} (h : @Eq (Substitution source target) (Substitution.rename σ ρ) σ') :
    (callee.subst σ).rename ρ = callee.subst σ' :=
  (Phrase.rename_subst callee σ ρ).trans (congrArg (Phrase.subst callee) h)

theorem assign_subst_eq {source middle target : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment) {a : Assignment middle source} {τ : Substitution middle target}
    {a' : Assignment target source} (h : a.subst τ = a') :
    (callee.call a).subst τ = callee.call a' :=
  (Phrase.call_subst callee a τ).trans (congrArg (Phrase.call callee) h)

theorem assign_rename_eq {source middle target : Ctx} {judgment : Judgment}
    (callee : Phrase source judgment) {a : Assignment middle source} {ρ : Renaming middle target}
    {a' : Assignment target source} (h : a.rename ρ = a') :
    (callee.call a).rename ρ = callee.call a' :=
  (Phrase.call_rename callee a ρ).trans (congrArg (Phrase.call callee) h)

theorem assign_subst_cons_congr {source middle target : Ctx} {bound : Ty}
    {rest : Assignment middle source} {arg : Val middle bound} {τ : Substitution middle target}
    {rest' : Assignment target source} {arg' : Val target bound}
    (hr : rest.subst τ = rest') (ha : arg.subst τ = arg') :
    (Assignment.cons arg rest).subst τ = Assignment.cons arg' rest' := by
  rw [Assignment.subst_cons, ha, hr]

theorem assign_rename_cons_congr {source middle target : Ctx} {bound : Ty}
    {rest : Assignment middle source} {arg : Val middle bound} {ρ : Renaming middle target}
    {rest' : Assignment target source} {arg' : Val target bound}
    (hr : rest.rename ρ = rest') (ha : arg.rename ρ = arg') :
    (Assignment.cons arg rest).rename ρ = Assignment.cons arg' rest' := by
  rw [Assignment.rename_cons, ha, hr]

theorem assign_step_eq {source target : Ctx} {bound : Ty}
    {raw : Assignment target source} {rest : Substitution source target}
    (hEq : @Eq (Substitution source target) raw.substitution rest) (arg : Val target bound) :
    @Eq (Substitution (bound :: source) target)
      (Assignment.cons arg raw).substitution
      (Substitution.push rest arg) := by
  funext ty v
  cases v with
  | head => rfl
  | tail v => exact congrFun (congrFun hEq ty) v

theorem comp_push_congr {source middle target : Ctx} {bound : Ty}
    {rest : Substitution source middle} {arg : Val middle bound} {τ : Substitution middle target}
    {rest' : Substitution source target} {arg' : Val target bound}
    (hr : @Eq (Substitution source target) (Substitution.comp rest τ) rest') (ha : arg.subst τ = arg') :
    @Eq (Substitution (bound :: source) target)
      (Substitution.comp (Substitution.push rest arg) τ)
      (Substitution.push rest' arg') :=
  (Substitution.comp_push rest arg τ).trans
    ((Substitution.push_congr hr _).trans (congrArg (Substitution.push rest') ha))

theorem rename_push_congr {source middle target : Ctx} {bound : Ty}
    {rest : Substitution source middle} {arg : Val middle bound} {ρ : Renaming middle target}
    {rest' : Substitution source target} {arg' : Val target bound}
    (hr : @Eq (Substitution source target) (Substitution.rename rest ρ) rest') (ha : arg.rename ρ = arg') :
    @Eq (Substitution (bound :: source) target)
      (Substitution.rename (Substitution.push rest arg) ρ)
      (Substitution.push rest' arg') :=
  (Substitution.rename_push rest arg ρ).trans
    ((Substitution.push_congr hr _).trans (congrArg (Substitution.push rest') ha))

theorem comp_callStep_congr {source middle target : Ctx} {bound : Ty}
    {rest : Substitution source middle} {arg : Val middle bound} {τ : Substitution middle target}
    {rest' : Substitution source target} {arg' : Val target bound}
    (hr : @Eq (Substitution source target) (Substitution.comp rest τ) rest') (ha : arg.subst τ = arg') :
    @Eq (Substitution (bound :: source) target)
      (Substitution.comp (Substitution.comp (Substitution.lift rest) (Substitution.single arg)) τ)
      (Substitution.comp (Substitution.lift rest') (Substitution.single arg')) :=
  ((Substitution.comp_callStep rest arg τ).trans
    (Substitution.comp_lift_single (Substitution.comp rest τ) (arg.subst τ))).trans
    (((Substitution.push_congr hr _).trans (congrArg (Substitution.push rest') ha)).trans
      (Substitution.comp_lift_single rest' arg').symm)

theorem rename_callStep_congr {source middle target : Ctx} {bound : Ty}
    {rest : Substitution source middle} {arg : Val middle bound} {ρ : Renaming middle target}
    {rest' : Substitution source target} {arg' : Val target bound}
    (hr : @Eq (Substitution source target) (Substitution.rename rest ρ) rest') (ha : arg.rename ρ = arg') :
    @Eq (Substitution (bound :: source) target)
      (Substitution.rename (Substitution.comp (Substitution.lift rest) (Substitution.single arg)) ρ)
      (Substitution.comp (Substitution.lift rest') (Substitution.single arg')) :=
  ((Substitution.rename_callStep rest arg ρ).trans
    (Substitution.comp_lift_single (Substitution.rename rest ρ) (arg.rename ρ))).trans
    (((Substitution.push_congr hr _).trans (congrArg (Substitution.push rest') ha)).trans
      (Substitution.comp_lift_single rest' arg').symm)

theorem subst_pair_congr {source target : Ctx} {left right : Ty}
    {σ : Substitution source target}
    {a : Val source left} {a' : Val target left}
    {b : Val source right} {b' : Val target right}
    (ha : a.subst σ = a') (hb : b.subst σ = b') :
    (Phrase.pair a b).subst σ = Phrase.pair a' b' := by
  simp only [phrase_walk, ha, hb]

theorem rename_pair_congr {source target : Ctx} {left right : Ty}
    {ρ : Renaming source target}
    {a : Val source left} {a' : Val target left}
    {b : Val source right} {b' : Val target right}
    (ha : a.rename ρ = a') (hb : b.rename ρ = b') :
    (Phrase.pair a b).rename ρ = Phrase.pair a' b' := by
  simp only [phrase_walk, ha, hb]

theorem subst_projectFirst_congr {source target : Ctx} {left right : Ty}
    {σ : Substitution source target}
    {c : Val source (.product left right)} {c' : Val target (.product left right)}
    (hc : c.subst σ = c') :
    (Phrase.projectFirst c).subst σ = Phrase.projectFirst c' := by
  simp only [phrase_walk, hc]

theorem rename_projectFirst_congr {source target : Ctx} {left right : Ty}
    {ρ : Renaming source target}
    {c : Val source (.product left right)} {c' : Val target (.product left right)}
    (hc : c.rename ρ = c') :
    (Phrase.projectFirst c).rename ρ = Phrase.projectFirst c' := by
  simp only [phrase_walk, hc]

theorem subst_projectSecond_congr {source target : Ctx} {left right : Ty}
    {σ : Substitution source target}
    {c : Val source (.product left right)} {c' : Val target (.product left right)}
    (hc : c.subst σ = c') :
    (Phrase.projectSecond c).subst σ = Phrase.projectSecond c' := by
  simp only [phrase_walk, hc]

theorem rename_projectSecond_congr {source target : Ctx} {left right : Ty}
    {ρ : Renaming source target}
    {c : Val source (.product left right)} {c' : Val target (.product left right)}
    (hc : c.rename ρ = c') :
    (Phrase.projectSecond c).rename ρ = Phrase.projectSecond c' := by
  simp only [phrase_walk, hc]

theorem subst_inl_congr {source target : Ctx} {left right : Ty}
    {σ : Substitution source target} {c : Val source left} {c' : Val target left}
    (hc : c.subst σ = c') :
    (@Phrase.inl source left right c).subst σ = Phrase.inl c' := by
  simp only [phrase_walk, hc]

theorem rename_inl_congr {source target : Ctx} {left right : Ty}
    {ρ : Renaming source target} {c : Val source left} {c' : Val target left}
    (hc : c.rename ρ = c') :
    (@Phrase.inl source left right c).rename ρ = Phrase.inl c' := by
  simp only [phrase_walk, hc]

theorem subst_inr_congr {source target : Ctx} {left right : Ty}
    {σ : Substitution source target} {c : Val source right} {c' : Val target right}
    (hc : c.subst σ = c') :
    (@Phrase.inr source left right c).subst σ = Phrase.inr c' := by
  simp only [phrase_walk, hc]

theorem rename_inr_congr {source target : Ctx} {left right : Ty}
    {ρ : Renaming source target} {c : Val source right} {c' : Val target right}
    (hc : c.rename ρ = c') :
    (@Phrase.inr source left right c).rename ρ = Phrase.inr c' := by
  simp only [phrase_walk, hc]

theorem subst_unary_congr {source target : Ctx} {arg res : Ty}
    (op : UnaryOp arg res) {σ : Substitution source target}
    {c : Val source arg} {c' : Val target arg} (hc : c.subst σ = c') :
    (Phrase.unary op c).subst σ = Phrase.unary op c' := by
  simp only [phrase_walk, hc]

theorem rename_unary_congr {source target : Ctx} {arg res : Ty}
    (op : UnaryOp arg res) {ρ : Renaming source target}
    {c : Val source arg} {c' : Val target arg} (hc : c.rename ρ = c') :
    (Phrase.unary op c).rename ρ = Phrase.unary op c' := by
  simp only [phrase_walk, hc]

theorem subst_binary_congr {source target : Ctx} {left right res : Ty}
    (op : BinaryOp left right res) {σ : Substitution source target}
    {a : Val source left} {a' : Val target left}
    {b : Val source right} {b' : Val target right}
    (ha : a.subst σ = a') (hb : b.subst σ = b') :
    (Phrase.binary op a b).subst σ = Phrase.binary op a' b' := by
  simp only [phrase_walk, ha, hb]

theorem rename_binary_congr {source target : Ctx} {left right res : Ty}
    (op : BinaryOp left right res) {ρ : Renaming source target}
    {a : Val source left} {a' : Val target left}
    {b : Val source right} {b' : Val target right}
    (ha : a.rename ρ = a') (hb : b.rename ρ = b') :
    (Phrase.binary op a b).rename ρ = Phrase.binary op a' b' := by
  simp only [phrase_walk, ha, hb]

theorem subst_app_congr {source target : Ctx} {arg res : Ty}
    {σ : Substitution source target}
    {fn : Val source (.arrow arg res)} {fn' : Val target (.arrow arg res)}
    {a : Val source arg} {a' : Val target arg}
    (hfn : fn.subst σ = fn') (ha : a.subst σ = a') :
    (Phrase.app fn a).subst σ = Phrase.app fn' a' := by
  simp only [phrase_walk, hfn, ha]

theorem rename_app_congr {source target : Ctx} {arg res : Ty}
    {ρ : Renaming source target}
    {fn : Val source (.arrow arg res)} {fn' : Val target (.arrow arg res)}
    {a : Val source arg} {a' : Val target arg}
    (hfn : fn.rename ρ = fn') (ha : a.rename ρ = a') :
    (Phrase.app fn a).rename ρ = Phrase.app fn' a' := by
  simp only [phrase_walk, hfn, ha]

theorem subst_lam_congr {source target : Ctx} {arg res : Ty}
    {σ : Substitution source target}
    {b : Val (arg :: source) res} {b' : Val (arg :: target) res}
    (hb : b.subst (Substitution.lift σ) = b') :
    (Phrase.lam b).subst σ = Phrase.lam b' := by
  simp only [phrase_walk, hb]

theorem rename_lam_congr {source target : Ctx} {arg res : Ty}
    {ρ : Renaming source target}
    {b : Val (arg :: source) res} {b' : Val (arg :: target) res}
    (hb : b.rename (Renaming.lift ρ) = b') :
    (Phrase.lam b).rename ρ = Phrase.lam b' := by
  simp only [phrase_walk, hb]

theorem subst_ite_congr {source target : Ctx} {res : Ty}
    {σ : Substitution source target}
    {c : Val source .bool} {c' : Val target .bool}
    {t : Val source res} {t' : Val target res}
    {f : Val source res} {f' : Val target res}
    (hc : c.subst σ = c') (ht : t.subst σ = t') (hf : f.subst σ = f') :
    (Phrase.ite c t f).subst σ = Phrase.ite c' t' f' := by
  simp only [phrase_walk, hc, ht, hf]

theorem rename_ite_congr {source target : Ctx} {res : Ty}
    {ρ : Renaming source target}
    {c : Val source .bool} {c' : Val target .bool}
    {t : Val source res} {t' : Val target res}
    {f : Val source res} {f' : Val target res}
    (hc : c.rename ρ = c') (ht : t.rename ρ = t') (hf : f.rename ρ = f') :
    (Phrase.ite c t f).rename ρ = Phrase.ite c' t' f' := by
  simp only [phrase_walk, hc, ht, hf]

theorem subst_roll_congr {source target : Ctx} {children : Children} {fields : Fields children}
    {sort : Nat} {σ : Substitution source target}
    {c : Val source (Ty.layer children fields sort)} {c' : Val target (Ty.layer children fields sort)}
    (hc : c.subst σ = c') :
    (Phrase.roll c).subst σ = Phrase.roll c' := by
  simp only [phrase_walk, hc]

theorem rename_roll_congr {source target : Ctx} {children : Children} {fields : Fields children}
    {sort : Nat} {ρ : Renaming source target}
    {c : Val source (Ty.layer children fields sort)} {c' : Val target (Ty.layer children fields sort)}
    (hc : c.rename ρ = c') :
    (Phrase.roll c).rename ρ = Phrase.roll c' := by
  simp only [phrase_walk, hc]

theorem subst_unroll_congr {source target : Ctx} {children : Children} {fields : Fields children}
    {sort : Nat} {layer : Ty} (same : PLift (Ty.layer children fields sort = layer))
    {σ : Substitution source target}
    {c : Val source (.data children fields sort)} {c' : Val target (.data children fields sort)}
    (hc : c.subst σ = c') :
    (Phrase.unroll c same).subst σ = Phrase.unroll c' same := by
  simp only [phrase_walk, hc]

theorem rename_unroll_congr {source target : Ctx} {children : Children} {fields : Fields children}
    {sort : Nat} {layer : Ty} (same : PLift (Ty.layer children fields sort = layer))
    {ρ : Renaming source target}
    {c : Val source (.data children fields sort)} {c' : Val target (.data children fields sort)}
    (hc : c.rename ρ = c') :
    (Phrase.unroll c same).rename ρ = Phrase.unroll c' same := by
  simp only [phrase_walk, hc]

theorem subst_valueSumCases_congr {source target : Ctx} {left right res : Ty}
    {σ : Substitution source target}
    {s : Val source (.sum left right)} {s' : Val target (.sum left right)}
    {l : Val (left :: source) res} {l' : Val (left :: target) res}
    {r : Val (right :: source) res} {r' : Val (right :: target) res}
    (hs : s.subst σ = s') (hl : l.subst (Substitution.lift σ) = l')
    (hr : r.subst (Substitution.lift σ) = r') :
    (Phrase.valueSumCases s l r).subst σ = Phrase.valueSumCases s' l' r' := by
  simp only [phrase_walk, hs, hl, hr]

theorem rename_valueSumCases_congr {source target : Ctx} {left right res : Ty}
    {ρ : Renaming source target}
    {s : Val source (.sum left right)} {s' : Val target (.sum left right)}
    {l : Val (left :: source) res} {l' : Val (left :: target) res}
    {r : Val (right :: source) res} {r' : Val (right :: target) res}
    (hs : s.rename ρ = s') (hl : l.rename (Renaming.lift ρ) = l')
    (hr : r.rename (Renaming.lift ρ) = r') :
    (Phrase.valueSumCases s l r).rename ρ = Phrase.valueSumCases s' l' r' := by
  simp only [phrase_walk, hs, hl, hr]

theorem subst_argsCons_congr {source target : Ctx} {ty : Ty} {tys : List Ty}
    {σ : Substitution source target}
    {a : Val source ty} {a' : Val target ty}
    {r : Phrase source (.args tys)} {r' : Phrase target (.args tys)}
    (ha : a.subst σ = a') (hr : r.subst σ = r') :
    (Phrase.argsCons a r).subst σ = Phrase.argsCons a' r' := by
  simp only [phrase_walk, ha, hr]

theorem rename_argsCons_congr {source target : Ctx} {ty : Ty} {tys : List Ty}
    {ρ : Renaming source target}
    {a : Val source ty} {a' : Val target ty}
    {r : Phrase source (.args tys)} {r' : Phrase target (.args tys)}
    (ha : a.rename ρ = a') (hr : r.rename ρ = r') :
    (Phrase.argsCons a r).rename ρ = Phrase.argsCons a' r' := by
  simp only [phrase_walk, ha, hr]

theorem subst_ret_congr {source target : Ctx} {ty : Ty}
    {σ : Substitution source target}
    {v : Val source ty} {v' : Val target ty} (hv : v.subst σ = v') :
    (Phrase.ret v).subst σ = Phrase.ret v' := by
  simp only [phrase_walk, hv]

theorem rename_ret_congr {source target : Ctx} {ty : Ty}
    {ρ : Renaming source target}
    {v : Val source ty} {v' : Val target ty} (hv : v.rename ρ = v') :
    (Phrase.ret v).rename ρ = Phrase.ret v' := by
  simp only [phrase_walk, hv]

theorem subst_prim_congr {source target : Ctx} (p : Prim)
    {σ : Substitution source target}
    {a : Phrase source (.args p.parameters)} {a' : Phrase target (.args p.parameters)}
    (ha : a.subst σ = a') :
    (Phrase.prim p a).subst σ = Phrase.prim p a' := by
  simp only [phrase_walk, ha]

theorem rename_prim_congr {source target : Ctx} (p : Prim)
    {ρ : Renaming source target}
    {a : Phrase source (.args p.parameters)} {a' : Phrase target (.args p.parameters)}
    (ha : a.rename ρ = a') :
    (Phrase.prim p a).rename ρ = Phrase.prim p a' := by
  simp only [phrase_walk, ha]

theorem subst_lift_congr {source target : Ctx} {ty : Ty}
    {σ : Substitution source target}
    {b : Code source .prob ty} {b' : Code target .prob ty}
    (hb : b.subst σ = b') :
    (Phrase.lift b).subst σ = Phrase.lift b' := by
  simp only [phrase_walk, hb]

theorem rename_lift_congr {source target : Ctx} {ty : Ty}
    {ρ : Renaming source target}
    {b : Code source .prob ty} {b' : Code target .prob ty}
    (hb : b.rename ρ = b') :
    (Phrase.lift b).rename ρ = Phrase.lift b' := by
  simp only [phrase_walk, hb]

theorem subst_score_congr {source target : Ctx}
    {σ : Substitution source target}
    {w : Val source (.real .nonneg)} {w' : Val target (.real .nonneg)}
    (hw : w.subst σ = w') :
    (Phrase.score w).subst σ = Phrase.score w' := by
  simp only [phrase_walk, hw]

theorem rename_score_congr {source target : Ctx}
    {ρ : Renaming source target}
    {w : Val source (.real .nonneg)} {w' : Val target (.real .nonneg)}
    (hw : w.rename ρ = w') :
    (Phrase.score w).rename ρ = Phrase.score w' := by
  simp only [phrase_walk, hw]

theorem subst_promote_congr {source target : Ctx} {ty : Ty}
    {σ : Substitution source target}
    {b : Code source .sfin ty} {b' : Code target .sfin ty}
    (hb : b.subst σ = b') :
    (Phrase.promote b).subst σ = Phrase.promote b' := by
  simp only [phrase_walk, hb]

theorem rename_promote_congr {source target : Ctx} {ty : Ty}
    {ρ : Renaming source target}
    {b : Code source .sfin ty} {b' : Code target .sfin ty}
    (hb : b.rename ρ = b') :
    (Phrase.promote b).rename ρ = Phrase.promote b' := by
  simp only [phrase_walk, hb]

theorem subst_bind_congr {source target : Ctx} {first res : Ty} {left right : Grade}
    {σ : Substitution source target}
    {a : Code source left first} {a' : Code target left first}
    {b : Code (first :: source) right res} {b' : Code (first :: target) right res}
    (ha : a.subst σ = a') (hb : b.subst (Substitution.lift σ) = b') :
    (Phrase.bind a b).subst σ = Phrase.bind a' b' := by
  simp only [phrase_walk, ha, hb]

theorem rename_bind_congr {source target : Ctx} {first res : Ty} {left right : Grade}
    {ρ : Renaming source target}
    {a : Code source left first} {a' : Code target left first}
    {b : Code (first :: source) right res} {b' : Code (first :: target) right res}
    (ha : a.rename ρ = a') (hb : b.rename (Renaming.lift ρ) = b') :
    (Phrase.bind a b).rename ρ = Phrase.bind a' b' := by
  simp only [phrase_walk, ha, hb]

theorem subst_sumCases_congr {source target : Ctx} {left right res : Ty} {grade : Grade}
    {σ : Substitution source target}
    {s : Val source (.sum left right)} {s' : Val target (.sum left right)}
    {l : Code (left :: source) grade res} {l' : Code (left :: target) grade res}
    {r : Code (right :: source) grade res} {r' : Code (right :: target) grade res}
    (hs : s.subst σ = s') (hl : l.subst (Substitution.lift σ) = l')
    (hr : r.subst (Substitution.lift σ) = r') :
    (Phrase.sumCases s l r).subst σ = Phrase.sumCases s' l' r' := by
  simp only [phrase_walk, hs, hl, hr]

theorem rename_sumCases_congr {source target : Ctx} {left right res : Ty} {grade : Grade}
    {ρ : Renaming source target}
    {s : Val source (.sum left right)} {s' : Val target (.sum left right)}
    {l : Code (left :: source) grade res} {l' : Code (left :: target) grade res}
    {r : Code (right :: source) grade res} {r' : Code (right :: target) grade res}
    (hs : s.rename ρ = s') (hl : l.rename (Renaming.lift ρ) = l')
    (hr : r.rename (Renaming.lift ρ) = r') :
    (Phrase.sumCases s l r).rename ρ = Phrase.sumCases s' l' r' := by
  simp only [phrase_walk, hs, hl, hr]

theorem subst_foldM_congr {source target : Ctx} {elem state : Ty} {grade : Grade}
    {σ : Substitution source target}
    {i : Code source grade state} {i' : Code target grade state}
    {s : Code (elem :: state :: source) grade state}
    {s' : Code (elem :: state :: target) grade state}
    {r : Val source (.list elem)} {r' : Val target (.list elem)}
    (hi : i.subst σ = i') (hs : s.subst (Substitution.lift (Substitution.lift σ)) = s')
    (hr : r.subst σ = r') :
    (Phrase.foldM i s r).subst σ = Phrase.foldM i' s' r' := by
  simp only [phrase_walk, hi, hs, hr]

theorem rename_foldM_congr {source target : Ctx} {elem state : Ty} {grade : Grade}
    {ρ : Renaming source target}
    {i : Code source grade state} {i' : Code target grade state}
    {s : Code (elem :: state :: source) grade state}
    {s' : Code (elem :: state :: target) grade state}
    {r : Val source (.list elem)} {r' : Val target (.list elem)}
    (hi : i.rename ρ = i') (hs : s.rename (Renaming.lift (Renaming.lift ρ)) = s')
    (hr : r.rename ρ = r') :
    (Phrase.foldM i s r).rename ρ = Phrase.foldM i' s' r' := by
  simp only [phrase_walk, hi, hs, hr]

end Kernel

private def zeroRatVal : Rat := 0
private def oneRatVal : Rat := 1

section Meta

open Lean Meta

private structure Result where
  expr : Expr
  changed : Bool
  proof? : Option Expr := none

private meta def Result.unchanged (e : Expr) : Result :=
  { expr := e, changed := false, proof? := none }

private meta def Result.toProof (orig : Expr) (res : Result) : MetaM Expr :=
  match res.proof? with
  | some pf => pure pf
  | none => mkAppM ``Certified.refl #[orig]

private meta def Result.trans (orig : Expr) (r₁ r₂ : Result) : MetaM Result := do
  if !r₁.changed then
    if !r₂.changed then return Result.unchanged orig else return r₂
  if !r₂.changed then return r₁
  let p₁ ← r₁.toProof orig
  let p₂ ← r₂.toProof r₁.expr
  return { expr := r₂.expr, changed := true, proof? := some (← mkAppM ``Certified.trans #[p₁, p₂]) }

private meta def unwrapMData (e : Expr) : Array MData × Expr :=
  go #[] e
where
  go (acc : Array MData) : Expr → Array MData × Expr
    | .mdata md inner => go (acc.push md) inner
    | other => (acc, other)

private meta def rewrapMData (mds : Array MData) (e : Expr) : Expr :=
  mds.foldr mkMData e

private meta def nilCtxExpr : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Ty)

private meta def consCtxExpr (hd tl : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Ty) hd tl

private meta partial def isSimpleValExpr (e : Expr) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``Phrase.var, #[_, _, _]) => true
  | (``Phrase.unit, #[_]) => true
  | (``Phrase.projectFirst, #[_, _, _, c]) => isSimpleValExpr c
  | (``Phrase.projectSecond, #[_, _, _, c]) => isSimpleValExpr c
  | (``Phrase.pair, #[_, _, _, a, b]) => isSimpleValExpr a && isSimpleValExpr b
  | _ => false

private meta def isSmallPureExpr (e : Expr) : Bool :=
  isSimpleValExpr e ||
  match e.consumeMData.getAppFnArgs with
  | (``Phrase.literal, #[_, _, _, _]) => true
  | (``Phrase.nullary, #[_, _, _]) => true
  | _ => false

private meta partial def varIndexOf? (v : Expr) : Option Nat :=
  match v.consumeMData.getAppFnArgs with
  | (``Var.head, _) => some 0
  | (``Var.tail, #[_, _, _, inner]) => (· + 1) <$> varIndexOf? inner
  | _ => none

private meta def listFieldsExpr? (fields : Expr) : Bool :=
  let c := fields.consumeMData
  if c.isAppOf ``Ty.list.fields || c.isAppOf ``Ch.Syntax.List.Declaration.fields then true
  else
    match c.getAppFnArgs with
    | (``Fields.cons, #[_, _, sort, rest]) =>
        if !rest.consumeMData.isAppOf ``Fields.nil then false
        else
          match sort.consumeMData.getAppFnArgs with
          | (``FieldList.cons, #[_, _, empty, more]) =>
              if !empty.consumeMData.isConstOf ``Ty.unit then false
              else
                match more.consumeMData.getAppFnArgs with
                | (``FieldList.cons, #[_, _, _, last]) => last.consumeMData.isAppOf ``FieldList.nil
                | _ => false
          | _ => false
    | _ => false

private meta def isVarAtExpr (e : Expr) (index : Nat) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``Phrase.var, #[_, _, v]) => varIndexOf? v == some index
  | _ => false

private meta def letPartsExpr? (e : Expr) : Option (Expr × Expr) := do
  let (``Phrase.app, #[_, _, _, fn, arg]) := e.consumeMData.getAppFnArgs | none
  let (``Phrase.lam, #[_, _, _, body]) := fn.consumeMData.getAppFnArgs | none
  return (arg, body)

private meta def isListMatchBodyExpr (body : Expr) : Bool := Id.run do
  let (``Phrase.valueSumCases, #[_, _, _, _, layer, _, onEntry]) := body.consumeMData.getAppFnArgs
    | return false
  let (``Phrase.unroll, args) := layer.consumeMData.getAppFnArgs | return false
  unless args.size == 7 && args.any listFieldsExpr? && isVarAtExpr args[5]! 0 do return false
  let some (entry, afterEntry) := letPartsExpr? onEntry | return false
  let some (head, afterHead) := letPartsExpr? afterEntry | return false
  let some (tail, _) := letPartsExpr? afterHead | return false
  let (``Phrase.projectFirst, #[_, _, _, headOf]) := head.consumeMData.getAppFnArgs | return false
  let (``Phrase.projectSecond, #[_, _, _, tailOf]) := tail.consumeMData.getAppFnArgs | return false
  return isVarAtExpr entry 0 && isVarAtExpr headOf 0 && isVarAtExpr tailOf 1

private meta def phraseSubterms? (name : Name) (args : Array Expr) :
    Option (Array (Nat × Array Expr)) :=
  match name, args.size with
  | ``Phrase.unit, 1 => some #[]
  | ``Phrase.atomEq, 3 => some #[(1, #[]), (2, #[])]
  | ``Phrase.indexEq, 4 => some #[(2, #[]), (3, #[])]
  | ``Phrase.indexArith, 6 => some #[(4, #[]), (5, #[])]
  | ``Phrase.literal, 4 => some #[]
  | ``Phrase.pair, 5 => some #[(3, #[]), (4, #[])]
  | ``Phrase.projectFirst, 4 => some #[(3, #[])]
  | ``Phrase.projectSecond, 4 => some #[(3, #[])]
  | ``Phrase.inl, 4 => some #[(3, #[])]
  | ``Phrase.inr, 4 => some #[(3, #[])]
  | ``Phrase.valueSumCases, 7 => some #[(4, #[]), (5, #[args[1]!]), (6, #[args[2]!])]
  | ``Phrase.lam, 4 => some #[(3, #[args[1]!])]
  | ``Phrase.app, 5 => some #[(3, #[]), (4, #[])]
  | ``Phrase.ite, 5 => some #[(2, #[]), (3, #[]), (4, #[])]
  | ``Phrase.nullary, 3 => some #[]
  | ``Phrase.unary, 5 => some #[(4, #[])]
  | ``Phrase.binary, 7 => some #[(5, #[]), (6, #[])]
  | ``Phrase.reduce, 6 => some #[(5, #[])]
  | ``Phrase.tabulate, 4 => some #[(3, #[mkApp (mkConst ``Ty.index) args[1]!])]
  | ``Phrase.tensorIndex, 5 => some #[(3, #[]), (4, #[])]
  | ``Phrase.dotGeneral, 10 => some #[(8, #[]), (9, #[])]
  | ``Phrase.scatterAdd, 8 => some #[(5, #[]), (6, #[]), (7, #[])]
  | ``Phrase.argsNil, 1 => some #[]
  | ``Phrase.argsCons, 5 => some #[(3, #[]), (4, #[])]
  | ``Phrase.ret, 3 => some #[(2, #[])]
  | ``Phrase.prim, 3 => some #[(2, #[])]
  | ``Phrase.lift, 3 => some #[(2, #[])]
  | ``Phrase.bind, 7 => some #[(5, #[]), (6, #[args[1]!])]
  | ``Phrase.score, 2 => some #[(1, #[])]
  | ``Phrase.sumCases, 8 => some #[(5, #[]), (6, #[args[1]!]), (7, #[args[2]!])]
  | ``Phrase.superpose, 5 => some #[(4, #[args[1]!])]
  | ``Phrase.mem, 5 => some #[(4, #[args[1]!])]
  | ``Phrase.vmap, 7 => some #[(5, #[]), (6, #[args[2]!])]
  | ``Phrase.thunk, 3 => some #[(2, #[])]
  | ``Phrase.force, 3 => some #[(2, #[])]
  | ``Phrase.promote, 3 => some #[(2, #[])]
  | ``Phrase.fail, 2 => some #[]
  | ``Phrase.fix, 5 =>
      let state := args[1]!
      let res := args[2]!
      let handleTy := mkApp2 (mkConst ``Ty.arrow) state
        (mkApp2 (mkConst ``Ty.thunk) (mkConst ``Grade.sfin) res)
      some #[(3, #[]), (4, #[handleTy, state])]
  | ``Phrase.foldM, 7 => some #[(4, #[]), (5, #[args[2]!, args[1]!]), (6, #[])]
  | ``Phrase.normalizeTotal, 3 => some #[(2, #[])]
  | ``Phrase.roll, 5 => some #[(4, #[])]
  | ``Phrase.unroll, 7 => some #[(5, #[])]
  | ``Phrase.fold, 9 => some #[(6, #[]), (7, #[])]
  | _, _ => none

private meta inductive CtxOp where
  | inst (bound arg : Expr)
  | shift (inserted : Expr)
  | drop (dropped : Expr)

private meta structure CtxState where
  op : CtxOp
  prefixTys : Array Expr
  fromCtx : Expr
  toCtx : Expr
  mapExpr : Expr

private meta def CtxState.initInst (restCtx bound arg : Expr) : CtxState :=
  { op := .inst bound arg
    prefixTys := #[]
    fromCtx := consCtxExpr bound restCtx
    toCtx := restCtx
    mapExpr := mkApp3 (mkConst ``Substitution.single) restCtx bound arg }

private meta def CtxState.initShift (restCtx inserted : Expr) : CtxState :=
  { op := .shift inserted
    prefixTys := #[]
    fromCtx := restCtx
    toCtx := consCtxExpr inserted restCtx
    mapExpr := mkApp2 (mkConst ``Renaming.weaken) restCtx inserted }

private meta def CtxState.initDrop (restCtx dropped : Expr) : CtxState :=
  { op := .drop dropped
    prefixTys := #[]
    fromCtx := consCtxExpr dropped restCtx
    toCtx := restCtx
    mapExpr := mkApp2 (mkConst ``Renaming.weaken) restCtx dropped }

private meta def CtxState.stepBinder (st : CtxState) (ty : Expr) : CtxState :=
  let from' := consCtxExpr ty st.fromCtx
  let to' := consCtxExpr ty st.toCtx
  let map' := match st.op with
    | .inst _ _ => mkApp4 (mkConst ``Substitution.lift) st.fromCtx st.toCtx ty st.mapExpr
    | .shift _ => mkApp4 (mkConst ``Renaming.lift) st.fromCtx st.toCtx ty st.mapExpr
    | .drop _ => mkApp4 (mkConst ``Renaming.lift) st.toCtx st.fromCtx ty st.mapExpr
  { op := st.op, prefixTys := st.prefixTys.push ty, fromCtx := from', toCtx := to', mapExpr := map' }

private meta def CtxState.stepBinders (st : CtxState) (tys : Array Expr) : CtxState :=
  tys.foldl CtxState.stepBinder st

private meta def CtxState.applyToPhrase (st : CtxState) (phrase : Expr) (judgment : Expr) : Expr :=
  match st.op with
  | .inst _ _ => mkApp5 (mkConst ``Phrase.subst) st.fromCtx judgment phrase st.toCtx st.mapExpr
  | .shift _ => mkApp5 (mkConst ``Phrase.rename) st.fromCtx judgment phrase st.toCtx st.mapExpr
  | .drop _ => mkApp5 (mkConst ``Phrase.rename) st.toCtx judgment phrase st.fromCtx st.mapExpr

private meta def peelPrefixVar? (prefixSize : Nat) (v : Expr) :
    Option (Bool × Array (Expr × Expr × Expr) × Expr) :=
  go prefixSize #[] v
where
  go : Nat → Array (Expr × Expr × Expr) → Expr → Option (Bool × Array (Expr × Expr × Expr) × Expr)
    | 0, acc, cur => some (false, acc, cur)
    | n + 1, acc, cur =>
        match cur.consumeMData.getAppFnArgs with
        | (``Var.head, #[tl, hd]) => some (true, acc, mkApp2 (mkConst ``Var.head) tl hd)
        | (``Var.tail, #[_, ty, other, inner]) => go n (acc.push (other, ty, inner)) inner
        | _ => none

private meta def wrapVarTails (baseCtx : Expr) (steps : Array (Expr × Expr)) (v : Expr) : Expr × Expr :=
  steps.foldr (fun (other, ty) (curCtx, curV) =>
    (consCtxExpr other curCtx, mkApp4 (mkConst ``Var.tail) curCtx ty other curV)) (baseCtx, v)

private meta def fallbackPhrase (st : CtxState) (orig : Expr) (judgment : Expr) :
    MetaM (Option (Expr × Option Expr)) := do
  match st.op with
  | .drop _ => return none
  | _ =>
      let res := st.applyToPhrase orig judgment
      return some (res, some (← mkEqRefl res))

private meta def materializeSubEq (st : CtxState) (fnName : Name) (args : Array Expr)
    (subIdx : Nat) (binders : Array Expr) (subOut : Expr) (subPf? : Option Expr) :
    MetaM Expr := do
  if let some pf := subPf? then
    return pf
  let subSt := st.stepBinders binders
  let origSub := args[subIdx]!
  let subType ← whnfR (← inferType (match st.op with | .drop _ => subOut | _ => origSub))
  let subJ := subType.getAppArgs[1]!
  let _ := fnName
  match st.op with
  | .drop _ =>
      let lhs := subSt.applyToPhrase subOut subJ
      mkExpectedTypeHint (← mkEqRefl origSub) (← mkEq lhs origSub)
  | _ =>
      let lhs := subSt.applyToPhrase origSub subJ
      mkExpectedTypeHint (← mkEqRefl subOut) (← mkEq lhs subOut)

private meta def directCongrProof? (st : CtxState) (fnName : Name) (args : Array Expr)
    (subResults : Array (Nat × Array Expr × Expr × Option Expr)) :
    MetaM (Option Expr) := do
  let isSubst := match st.op with | .inst _ _ => true | _ => false
  let getPf (k : Nat) : MetaM Expr :=
    let (idx, binders, out, pf?) := subResults[k]!
    materializeSubEq st fnName args idx binders out pf?
  match fnName with
  | ``Phrase.pair =>
      let lemmaName := if isSubst then ``subst_pair_congr else ``rename_pair_congr
      some <$> mkAppM lemmaName #[← getPf 0, ← getPf 1]
  | ``Phrase.projectFirst =>
      let lemmaName := if isSubst then ``subst_projectFirst_congr else ``rename_projectFirst_congr
      some <$> mkAppM lemmaName #[← getPf 0]
  | ``Phrase.projectSecond =>
      let lemmaName := if isSubst then ``subst_projectSecond_congr else ``rename_projectSecond_congr
      some <$> mkAppM lemmaName #[← getPf 0]
  | ``Phrase.inl =>
      let lemmaName := if isSubst then ``subst_inl_congr else ``rename_inl_congr
      some <$> mkAppOptM lemmaName #[none, none, args[1]!, args[2]!, none, none, none, ← getPf 0]
  | ``Phrase.inr =>
      let lemmaName := if isSubst then ``subst_inr_congr else ``rename_inr_congr
      some <$> mkAppOptM lemmaName #[none, none, args[1]!, args[2]!, none, none, none, ← getPf 0]
  | ``Phrase.unary =>
      let lemmaName := if isSubst then ``subst_unary_congr else ``rename_unary_congr
      some <$> mkAppM lemmaName #[args[3]!, ← getPf 0]
  | ``Phrase.binary =>
      let lemmaName := if isSubst then ``subst_binary_congr else ``rename_binary_congr
      some <$> mkAppM lemmaName #[args[4]!, ← getPf 0, ← getPf 1]
  | ``Phrase.app =>
      let lemmaName := if isSubst then ``subst_app_congr else ``rename_app_congr
      some <$> mkAppM lemmaName #[← getPf 0, ← getPf 1]
  | ``Phrase.lam =>
      let lemmaName := if isSubst then ``subst_lam_congr else ``rename_lam_congr
      some <$> mkAppM lemmaName #[← getPf 0]
  | ``Phrase.ite =>
      let lemmaName := if isSubst then ``subst_ite_congr else ``rename_ite_congr
      some <$> mkAppM lemmaName #[← getPf 0, ← getPf 1, ← getPf 2]
  | ``Phrase.roll =>
      let lemmaName := if isSubst then ``subst_roll_congr else ``rename_roll_congr
      some <$> mkAppOptM lemmaName #[none, none, args[1]!, args[2]!, args[3]!, none, none, none, ← getPf 0]
  | ``Phrase.unroll =>
      let lemmaName := if isSubst then ``subst_unroll_congr else ``rename_unroll_congr
      some <$> mkAppM lemmaName #[args[6]!, ← getPf 0]
  | ``Phrase.valueSumCases =>
      let lemmaName := if isSubst then ``subst_valueSumCases_congr else ``rename_valueSumCases_congr
      some <$> mkAppM lemmaName #[← getPf 0, ← getPf 1, ← getPf 2]
  | ``Phrase.argsCons =>
      let lemmaName := if isSubst then ``subst_argsCons_congr else ``rename_argsCons_congr
      some <$> mkAppM lemmaName #[← getPf 0, ← getPf 1]
  | ``Phrase.ret =>
      let lemmaName := if isSubst then ``subst_ret_congr else ``rename_ret_congr
      some <$> mkAppM lemmaName #[← getPf 0]
  | ``Phrase.prim =>
      let lemmaName := if isSubst then ``subst_prim_congr else ``rename_prim_congr
      some <$> mkAppM lemmaName #[args[1]!, ← getPf 0]
  | ``Phrase.lift =>
      let lemmaName := if isSubst then ``subst_lift_congr else ``rename_lift_congr
      some <$> mkAppM lemmaName #[← getPf 0]
  | ``Phrase.score =>
      let lemmaName := if isSubst then ``subst_score_congr else ``rename_score_congr
      some <$> mkAppM lemmaName #[← getPf 0]
  | ``Phrase.promote =>
      let lemmaName := if isSubst then ``subst_promote_congr else ``rename_promote_congr
      some <$> mkAppM lemmaName #[← getPf 0]
  | ``Phrase.bind =>
      let lemmaName := if isSubst then ``subst_bind_congr else ``rename_bind_congr
      some <$> mkAppM lemmaName #[← getPf 0, ← getPf 1]
  | ``Phrase.sumCases =>
      let lemmaName := if isSubst then ``subst_sumCases_congr else ``rename_sumCases_congr
      some <$> mkAppM lemmaName #[← getPf 0, ← getPf 1, ← getPf 2]
  | ``Phrase.foldM =>
      let lemmaName := if isSubst then ``subst_foldM_congr else ``rename_foldM_congr
      some <$> mkAppM lemmaName #[← getPf 0, ← getPf 1, ← getPf 2]
  | _ => return none

private meta def mkVarAt (ctx : Expr) : Nat → MetaM (Option Expr)
  | 0 => do
      let c ← if ctx.consumeMData.isAppOfArity ``List.cons 3 then pure ctx.consumeMData else whnfR ctx
      match c.getAppFnArgs with
      | (``List.cons, #[_, hd, tl]) => return some (mkApp2 (mkConst ``Var.head) tl hd)
      | _ => return none
  | n + 1 => do
      let c ← if ctx.consumeMData.isAppOfArity ``List.cons 3 then pure ctx.consumeMData else whnfR ctx
      match c.getAppFnArgs with
      | (``List.cons, #[_, hd, tl]) =>
          let some inner ← mkVarAt tl n | return none
          let some varTy := (← whnfR (← inferType inner)).getAppArgs[1]? | return none
          return some (mkApp4 (mkConst ``Var.tail) tl varTy hd inner)
      | _ => return none

mutual

private meta partial def transformAssign (st : CtxState) (tree : Expr) : MetaM (Option (Expr × Expr)) := do
  let (mds, core) := unwrapMData tree
  match core.getAppFnArgs with
  | (``Assignment.nil, #[_]) =>
      let newTree := rewrapMData mds (mkApp (mkConst ``Assignment.nil) st.toCtx)
      let pf ← match st.op with
        | .inst _ _ => mkAppOptM ``Assignment.subst_nil #[some st.fromCtx, some st.toCtx, some st.mapExpr]
        | .shift _ => mkAppOptM ``Assignment.rename_nil #[some st.fromCtx, some st.toCtx, some st.mapExpr]
        | .drop _ => mkAppOptM ``Assignment.rename_nil #[some st.toCtx, some st.fromCtx, some st.mapExpr]
      return some (newTree, pf)
  | (``Assignment.base, #[_, src, images]) =>
      if images.eta.isAppOf ``Substitution.empty then
        let empty := mkApp (mkConst ``Substitution.empty) st.toCtx
        let newTree := rewrapMData mds (mkApp3 (mkConst ``Assignment.base) st.toCtx src empty)
        let pf ← match st.op with
          | .inst _ _ => mkAppOptM ``Assignment.subst_nil #[some st.fromCtx, some st.toCtx, some st.mapExpr]
          | .shift _ => mkAppOptM ``Assignment.rename_nil #[some st.fromCtx, some st.toCtx, some st.mapExpr]
          | .drop _ => mkAppOptM ``Assignment.rename_nil #[some st.toCtx, some st.fromCtx, some st.mapExpr]
        return some (newTree, pf)
      else return none
  | (``Assignment.cons, #[_, bound, source, arg, rest]) =>
      let some (rest', pfRest) ← transformAssign st rest | return none
      let some (arg', pfArg?) ← transformPhrase st (.app (mkConst ``Judgment.val) bound) arg | return none
      let newTree := rewrapMData mds (mkApp5 (mkConst ``Assignment.cons) st.toCtx bound source arg' rest')
      let argJ := mkApp (mkConst ``Judgment.val) bound
      let pfArg ← match pfArg? with
        | some p => pure p
        | none =>
            match st.op with
            | .drop _ => mkExpectedTypeHint (← mkEqRefl arg) (← mkEq (st.applyToPhrase arg' argJ) arg)
            | _ => mkExpectedTypeHint (← mkEqRefl arg') (← mkEq (st.applyToPhrase arg argJ) arg')
      let pf ← match st.op with
        | .inst _ _ =>
            mkAppOptM ``assign_subst_cons_congr
              #[some source, some st.fromCtx, some st.toCtx, some bound,
                some rest, some arg, some st.mapExpr, some rest', some arg', some pfRest, some pfArg]
        | .shift _ =>
            mkAppOptM ``assign_rename_cons_congr
              #[some source, some st.fromCtx, some st.toCtx, some bound,
                some rest, some arg, some st.mapExpr, some rest', some arg', some pfRest, some pfArg]
        | .drop _ =>
            mkAppOptM ``assign_rename_cons_congr
              #[some source, some st.toCtx, some st.fromCtx, some bound,
                some rest', some arg', some st.mapExpr, some rest, some arg, some pfRest, some pfArg]
      return some (newTree, pf)
  | _ => return none

private meta partial def transformSubst (st : CtxState) (tree : Expr) : MetaM (Option (Expr × Expr)) := do
  let (mds, core) := unwrapMData tree
  match core.getAppFnArgs with
  | (``Substitution.empty, #[_]) =>
      let newTree := rewrapMData mds (mkApp (mkConst ``Substitution.empty) st.toCtx)
      let pf ← match st.op with
        | .inst _ _ => mkAppOptM ``Substitution.comp_closed #[some st.fromCtx, some st.toCtx, some st.mapExpr]
        | .shift _ => mkAppOptM ``Substitution.rename_closed #[some st.fromCtx, some st.toCtx, some st.mapExpr]
        | .drop _ => mkAppOptM ``Substitution.rename_closed #[some st.toCtx, some st.fromCtx, some st.mapExpr]
      return some (newTree, pf)
  | (``Substitution.push, #[source, _, bound, rest, arg]) =>
      let some (rest', pfRest) ← transformSubst st rest | return none
      let some (arg', pfArg?) ← transformPhrase st (.app (mkConst ``Judgment.val) bound) arg | return none
      let newTree := rewrapMData mds (mkApp5 (mkConst ``Substitution.push) source st.toCtx bound rest' arg')
      let argJ := mkApp (mkConst ``Judgment.val) bound
      let pfArg ← match pfArg? with
        | some p => pure p
        | none =>
            match st.op with
            | .drop _ => mkExpectedTypeHint (← mkEqRefl arg) (← mkEq (st.applyToPhrase arg' argJ) arg)
            | _ => mkExpectedTypeHint (← mkEqRefl arg') (← mkEq (st.applyToPhrase arg argJ) arg')
      let pf ← match st.op with
        | .inst _ _ =>
            mkAppOptM ``comp_push_congr
              #[some source, some st.fromCtx, some st.toCtx, some bound,
                some rest, some arg, some st.mapExpr, some rest', some arg', some pfRest, some pfArg]
        | .shift _ =>
            mkAppOptM ``rename_push_congr
              #[some source, some st.fromCtx, some st.toCtx, some bound,
                some rest, some arg, some st.mapExpr, some rest', some arg', some pfRest, some pfArg]
        | .drop _ =>
            mkAppOptM ``rename_push_congr
              #[some source, some st.toCtx, some st.fromCtx, some bound,
                some rest', some arg', some st.mapExpr, some rest, some arg, some pfRest, some pfArg]
      return some (newTree, pf)
  | (``Substitution.comp, #[srcLift, _, _, lifted, singleApp]) =>
      let (``Substitution.lift, #[src, _, bound, rest]) := lifted.consumeMData.getAppFnArgs | return none
      let (``Substitution.single, #[_, _, arg]) := singleApp.consumeMData.getAppFnArgs | return none
      let some (rest', pfRest) ← transformSubst st rest | return none
      let some (arg', pfArg?) ← transformPhrase st (mkApp (mkConst ``Judgment.val) bound) arg | return none
      let mkStepTree (target : Expr) (r a : Expr) : Expr :=
        let l := mkApp4 (mkConst ``Substitution.lift) src target bound r
        let s := mkApp3 (mkConst ``Substitution.single) target bound a
        mkApp5 (mkConst ``Substitution.comp) srcLift (consCtxExpr bound target) target l s
      let newTree := rewrapMData mds (mkStepTree st.toCtx rest' arg')
      let argJ := mkApp (mkConst ``Judgment.val) bound
      let pfArg ← match pfArg? with
        | some p => pure p
        | none =>
            match st.op with
            | .drop _ => mkExpectedTypeHint (← mkEqRefl arg) (← mkEq (st.applyToPhrase arg' argJ) arg)
            | _ => mkExpectedTypeHint (← mkEqRefl arg') (← mkEq (st.applyToPhrase arg argJ) arg')
      let pf ← match st.op with
        | .inst _ _ =>
            mkAppOptM ``comp_callStep_congr
              #[some src, some st.fromCtx, some st.toCtx, some bound,
                some rest, some arg, some st.mapExpr, some rest', some arg', some pfRest, some pfArg]
        | .shift _ =>
            mkAppOptM ``rename_callStep_congr
              #[some src, some st.fromCtx, some st.toCtx, some bound,
                some rest, some arg, some st.mapExpr, some rest', some arg', some pfRest, some pfArg]
        | .drop _ =>
            mkAppOptM ``rename_callStep_congr
              #[some src, some st.toCtx, some st.fromCtx, some bound,
                some rest', some arg', some st.mapExpr, some rest, some arg, some pfRest, some pfArg]
      return some (newTree, pf)
  | _ => return none

private meta partial def transformPhrase (st : CtxState) (judgment : Expr) (e : Expr) :
    MetaM (Option (Expr × Option Expr)) := do
  let (mds, core) := unwrapMData e
  let fn := core.getAppFn
  let args := core.getAppArgs
  let some fnName := fn.constName? | return ← fallbackPhrase st e judgment
  if fnName == ``Phrase.call && args.size == 5 then
    let srcCtx := args[0]!
    let srcJ := args[2]!
    let callee := args[3]!
    let assignTree := args[4]!
    if let some (newTree, pfTree) ← transformAssign st assignTree then
      let resCore := mkApp5 (mkConst ``Phrase.call) srcCtx st.toCtx srcJ callee newTree
      let res := rewrapMData mds resCore
      let pf ← match st.op with
        | .inst _ _ =>
            mkAppOptM ``assign_subst_eq
              #[some srcCtx, some st.fromCtx, some st.toCtx, some srcJ,
                some callee, some assignTree, some st.mapExpr, some newTree, some pfTree]
        | .shift _ =>
            mkAppOptM ``assign_rename_eq
              #[some srcCtx, some st.fromCtx, some st.toCtx, some srcJ,
                some callee, some assignTree, some st.mapExpr, some newTree, some pfTree]
        | .drop _ =>
            mkAppOptM ``assign_rename_eq
              #[some srcCtx, some st.toCtx, some st.fromCtx, some srcJ,
                some callee, some newTree, some st.mapExpr, some assignTree, some pfTree]
      return some (res, some pf)
    return ← fallbackPhrase st e judgment
  if fnName == ``Phrase.subst && args.size == 5 then
    let srcCtx := args[0]!
    let srcJ := args[1]!
    let callee := args[2]!
    let substTree := args[4]!
    if let some (newTree, pfTree) ← transformSubst st substTree then
      let resCore := mkApp5 (mkConst ``Phrase.subst) srcCtx srcJ callee st.toCtx newTree
      let res := rewrapMData mds resCore
      let pf ← match st.op with
        | .inst _ _ =>
            mkAppOptM ``subst_subst_eq
              #[some srcCtx, some st.fromCtx, some st.toCtx, some srcJ,
                some callee, some substTree, some st.mapExpr, some newTree, some pfTree]
        | .shift _ =>
            mkAppOptM ``rename_subst_eq
              #[some srcCtx, some st.fromCtx, some st.toCtx, some srcJ,
                some callee, some substTree, some st.mapExpr, some newTree, some pfTree]
        | .drop _ =>
            mkAppOptM ``rename_subst_eq
              #[some srcCtx, some st.toCtx, some st.fromCtx, some srcJ,
                some callee, some newTree, some st.mapExpr, some substTree, some pfTree]
      return some (res, some pf)
    return ← fallbackPhrase st e judgment
  if fnName == ``Phrase.var && args.size == 3 then
    let ty := args[1]!
    let v := args[2]!
    let some (inPrefix, prefSteps, restV) := peelPrefixVar? st.prefixTys.size v
      | return ← fallbackPhrase st e judgment
    let stepTys := prefSteps.map fun (hd, t, _) => (hd, t)
    if inPrefix then
      let some newV ← mkVarAt st.toCtx prefSteps.size | return ← fallbackPhrase st e judgment
      let res := rewrapMData mds (mkApp3 (mkConst ``Phrase.var) st.toCtx ty newV)
      return some (res, none)
    else
      match restV.consumeMData.getAppFnArgs with
      | (``Var.head, #[tailCtx, headTy]) =>
          match st.op with
          | .drop _ => return none
          | .shift inserted =>
              let fromBaseCtx := consCtxExpr headTy tailCtx
              let shiftedV := mkApp4 (mkConst ``Var.tail) fromBaseCtx headTy inserted restV
              let base := consCtxExpr inserted fromBaseCtx
              let (_, newV) := wrapVarTails base stepTys shiftedV
              let res := rewrapMData mds (mkApp3 (mkConst ``Phrase.var) st.toCtx ty newV)
              return some (res, none)
          | .inst _ arg =>
              let mut weakArg := arg
              let mut curCtx := tailCtx
              let mut needCheck := false
              for b in st.prefixTys do
                let shiftSt := CtxState.initShift curCtx b
                let some (nextArg, pf?) ← transformPhrase shiftSt (mkApp (mkConst ``Judgment.val) headTy) weakArg
                  | return ← fallbackPhrase st e judgment
                if pf?.isSome then needCheck := true
                weakArg := nextArg
                curCtx := consCtxExpr b curCtx
              let res := rewrapMData mds weakArg
              if !needCheck then
                return some (res, none)
              let pf ← try
                  mkExpectedTypeHint (← mkEqRefl (st.applyToPhrase e judgment))
                    (← mkEq (st.applyToPhrase e judgment) res)
                catch _ =>
                  return ← fallbackPhrase st e judgment
              return some (res, some pf)
      | (``Var.tail, #[tailCtx, varTy, other, innerV]) =>
          let (baseTail, baseVar) :=
            match st.op with
            | .inst _ _ | .drop _ => (tailCtx, innerV)
            | .shift inserted =>
                let fromBaseCtx := consCtxExpr other tailCtx
                (consCtxExpr inserted fromBaseCtx, mkApp4 (mkConst ``Var.tail) fromBaseCtx varTy inserted restV)
          let (_, newV) := wrapVarTails baseTail stepTys baseVar
          let res := rewrapMData mds (mkApp3 (mkConst ``Phrase.var) st.toCtx ty newV)
          return some (res, none)
      | _ => return ← fallbackPhrase st e judgment
  let some subSpecs := phraseSubterms? fnName args | return ← fallbackPhrase st e judgment
  let mut newArgs := args.set! 0 st.toCtx
  let mut subResults : Array (Nat × Array Expr × Expr × Option Expr) := #[]
  let mut allRefl := true
  for (subIdx, binders) in subSpecs do
    let subSt := st.stepBinders binders
    let subType ← whnfR (← inferType args[subIdx]!)
    let some subJ := subType.getAppArgs[1]? | return ← fallbackPhrase st e judgment
    let some (subOut, subPf?) ← transformPhrase subSt subJ args[subIdx]!
      | return ← fallbackPhrase st e judgment
    if subPf?.isSome then allRefl := false
    newArgs := newArgs.set! subIdx subOut
    subResults := subResults.push (subIdx, binders, subOut, subPf?)
  let resCore := mkAppN fn newArgs
  let res := rewrapMData mds resCore
  if allRefl then
    return some (res, none)
  if let some pf ← directCongrProof? st fnName args subResults then
    return some (res, some pf)
  match st.op with
  | .drop _ =>
      let lhs := st.applyToPhrase res judgment
      let mut midArgs := args
      for (subIdx, binders, subOut, _) in subResults do
        let subSt := st.stepBinders binders
        let subType ← whnfR (← inferType subOut)
        let subJ := subType.getAppArgs[1]!
        midArgs := midArgs.set! subIdx (subSt.applyToPhrase subOut subJ)
      let mid := mkAppN fn midArgs
      let mut pf ← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs mid)
      let mut curArgs := midArgs
      for (subIdx, binders, subOut, subPf?) in subResults do
        let subPf ← materializeSubEq st fnName args subIdx binders subOut subPf?
        let motive ← withLocalDeclD `sub (← inferType args[subIdx]!) fun sub =>
          mkLambdaFVars #[sub] (mkAppN fn (curArgs.set! subIdx sub))
        pf ← mkEqTrans pf (← mkCongrArg motive subPf)
        curArgs := curArgs.set! subIdx args[subIdx]!
      return some (res, some pf)
  | _ =>
      let lhs := st.applyToPhrase e judgment
      let mut midArgs := args.set! 0 st.toCtx
      for (subIdx, binders, _, _) in subResults do
        let subSt := st.stepBinders binders
        let subType ← whnfR (← inferType args[subIdx]!)
        let subJ := subType.getAppArgs[1]!
        midArgs := midArgs.set! subIdx (subSt.applyToPhrase args[subIdx]! subJ)
      let mid := mkAppN fn midArgs
      let mut pf ← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs mid)
      let mut curArgs := midArgs
      for (subIdx, binders, subOut, subPf?) in subResults do
        let subPf ← materializeSubEq st fnName args subIdx binders subOut subPf?
        let motive ← withLocalDeclD `sub (← inferType subOut) fun sub =>
          mkLambdaFVars #[sub] (mkAppN fn (curArgs.set! subIdx sub))
        pf ← mkEqTrans pf (← mkCongrArg motive subPf)
        curArgs := curArgs.set! subIdx subOut
      return some (res, some pf)

end

private meta def instantiateExpr (restCtx bound arg judgment body : Expr) :
    MetaM (Expr × Expr) := do
  let st := CtxState.initInst restCtx bound arg
  match ← transformPhrase st judgment body with
  | some (res, some pf) => return (res, pf)
  | some (res, none) =>
      let eq ← mkEq (st.applyToPhrase body judgment) res
      return (res, ← mkExpectedTypeHint (← mkEqRefl res) eq)
  | none =>
      let res := mkApp4 (mkConst ``Phrase.instantiate) restCtx bound judgment body |>.app arg
      return (res, ← mkEqRefl res)

private meta def renameWeakenExpr (firstCtx restCtx inserted judgment body : Expr) :
    MetaM (Expr × Expr) := do
  let st := (CtxState.initShift restCtx inserted).stepBinder firstCtx
  match ← transformPhrase st judgment body with
  | some (res, some pf) => return (res, pf)
  | some (res, none) =>
      let eq ← mkEq (st.applyToPhrase body judgment) res
      return (res, ← mkExpectedTypeHint (← mkEqRefl res) eq)
  | none =>
      let res := st.applyToPhrase body judgment
      return (res, ← mkEqRefl res)

private meta def dropHeadExpr? (restCtx dropped judgment body : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let st := CtxState.initDrop restCtx dropped
  match ← transformPhrase st judgment body with
  | some (res, some pf) => return some (res, pf)
  | some (res, none) =>
      let eq ← mkEq (st.applyToPhrase res judgment) body
      return some (res, ← mkExpectedTypeHint (← mkEqRefl body) eq)
  | none => return none

private inductive CallStep where
  | push (mds : Array MData) (source bound : Expr) (arg : Expr)
  | compStep (mds : Array MData) (srcLift src bound : Expr) (arg : Expr)

private inductive AssignStep where
  | cons (mds : Array MData) (source bound : Expr) (arg : Expr)

private meta partial def unpackAssignTree (tree : Expr) :
    Option (Array MData × Expr × Array AssignStep) :=
  go #[] tree
where
  go (acc : Array AssignStep) (t : Expr) : Option (Array MData × Expr × Array AssignStep) :=
    let (mds, core) := unwrapMData t
    match core.getAppFnArgs with
    | (``Assignment.nil, #[_]) => some (mds, t, acc.reverse)
    | (``Assignment.base, #[_, _, images]) =>
        if images.eta.isAppOf ``Substitution.empty then some (mds, t, acc.reverse) else none
    | (``Assignment.cons, #[_, bound, source, arg, rest]) =>
        go (acc.push (.cons mds source bound arg)) rest
    | _ => none

private meta partial def unpackCallTree (tree : Expr) :
    Option (Array MData × Expr × Array CallStep) :=
  go #[] tree
where
  go (acc : Array CallStep) (t : Expr) : Option (Array MData × Expr × Array CallStep) :=
    let (mds, core) := unwrapMData t
    match core.getAppFnArgs with
    | (``Substitution.empty, #[_]) => some (mds, t, acc.reverse)
    | (``Substitution.push, #[source, _, bound, rest, arg]) =>
        go (acc.push (.push mds source bound arg)) rest
    | (``Substitution.comp, #[srcLift, _, _, lifted, singleApp]) =>
        match lifted.consumeMData.getAppFnArgs, singleApp.consumeMData.getAppFnArgs with
        | (``Substitution.lift, #[src, _, bound, rest]), (``Substitution.single, #[_, _, arg]) =>
            go (acc.push (.compStep mds srcLift src bound arg)) rest
        | _, _ => none
    | _ => none

private meta partial def proveUnivSafe (phrase : Expr) : MetaM (Option Expr) := do
  let phraseType ← whnfR (← inferType phrase)
  unless phraseType.isAppOfArity ``Phrase 2 do return none
  let some region ← unfoldDefinition? (mkApp (mkConst ``RePPL.Ch.Meaning.Safe.Region) (phraseType.getArg! 0))
    | return none
  let univ ← mkAppOptM ``Probability.Measure.Set.univ #[some region.appArg!]
  let goalType ← mkAppM ``Safe #[phrase, univ]
  if let .const (.str pre base) us := phrase.consumeMData then
    let candSafe := Name.str pre (base ++ "_safe")
    if (← getEnv).contains candSafe then
      try
        let pf := mkConst candSafe us
        if ← withDefault <| isDefEq (← inferType pf) goalType then
          return some pf
      catch _ => pure ()
    let candPure := Name.str pre (base ++ "_pure")
    if (← getEnv).contains candPure then
      try
        let pf ← mkAppM ``Safe.of_pure #[mkConst candPure us, univ]
        if ← withDefault <| isDefEq (← inferType pf) goalType then
          return some pf
      catch _ => pure ()
  if let (``Phrase.call, #[calleeSrc, tgtCtx, calleeJ, callee, assignTree]) := phrase.consumeMData.getAppFnArgs then
    if let some (_, baseAssign, steps) := unpackAssignTree assignTree then
      if let some calleeSafe ← proveUnivSafe callee then
        let mut pushOld := mkApp (mkConst ``Substitution.empty) tgtCtx
        let mut curAssign := baseAssign
        let mut eqOld ← mkExpectedTypeHint (← mkEqRefl pushOld)
          (← mkEq (mkApp3 (mkConst ``Assignment.substitution) nilCtxExpr tgtCtx curAssign) pushOld)
        let mut safeAll := mkApp (mkConst ``subst_safe_nil) tgtCtx
        let mut curSrc := nilCtxExpr
        let mut ok := true
        for step in steps do
          let .cons mds _ bound oldArg := step
          let some argSafe ← proveUnivSafe oldArg | do
            ok := false
            break
          safeAll ← mkAppM ``subst_safe_push #[safeAll, argSafe]
          let nextPushOld := mkApp5 (mkConst ``Substitution.push) curSrc tgtCtx bound pushOld oldArg
          eqOld ← mkAppOptM ``assign_step_eq
            #[some curSrc, some tgtCtx, some bound, some curAssign, some pushOld, some eqOld, some oldArg]
          curAssign := rewrapMData mds (mkApp5 (mkConst ``Assignment.cons) tgtCtx bound curSrc oldArg curAssign)
          pushOld := nextPushOld
          curSrc := consCtxExpr bound curSrc
        if ok then
          try
            let substExpr := mkApp3 (mkConst ``Assignment.substitution) calleeSrc tgtCtx assignTree
            let pf ← mkAppOptM ``subst_safe_congr
              #[some calleeSrc, some tgtCtx, some calleeJ, some callee,
                some substExpr, some pushOld, some eqOld, some calleeSafe, some safeAll]
            if ← withDefault <| isDefEq (← inferType pf) goalType then
              return some pf
          catch _ => pure ()
  if let (``Phrase.subst, #[calleeSrc, calleeJ, callee, tgtCtx, substTree]) := phrase.consumeMData.getAppFnArgs then
    if let some (baseMds, _, steps) := unpackCallTree substTree then
      if let some calleeSafe ← proveUnivSafe callee then
        let mut pushOld := rewrapMData baseMds (mkApp (mkConst ``Substitution.empty) tgtCtx)
        let mut eqOld ← mkEqRefl pushOld
        let mut safeAll := mkApp (mkConst ``subst_safe_nil) tgtCtx
        let mut curSrc := nilCtxExpr
        let mut ok := true
        for step in steps do
          let (bound, oldArg) := match step with
            | .push _ _ b a => (b, a)
            | .compStep _ _ _ b a => (b, a)
          let some argSafe ← proveUnivSafe oldArg | do
            ok := false
            break
          safeAll ← mkAppM ``subst_safe_push #[safeAll, argSafe]
          let nextPushOld := mkApp5 (mkConst ``Substitution.push) curSrc tgtCtx bound pushOld oldArg
          match step with
          | .push _ _ _ _ =>
              eqOld ← mkAppM ``Substitution.push_congr #[eqOld, oldArg]
          | .compStep _ _ _ _ _ =>
              eqOld ← mkAppM ``subst_callStep_eq #[eqOld, oldArg]
          pushOld := nextPushOld
          curSrc := consCtxExpr bound curSrc
        if ok then
          try
            let pf ← mkAppOptM ``subst_safe_congr
              #[some calleeSrc, some tgtCtx, some calleeJ, some callee,
                some substTree, some pushOld, some eqOld, some calleeSafe, some safeAll]
            if ← withDefault <| isDefEq (← inferType pf) goalType then
              return some pf
          catch _ => pure ()
  let hasSubst := (phrase.find? fun sub =>
    sub.isConstOf ``Phrase.subst || sub.isConstOf ``Phrase.call ||
    sub.isConstOf ``Substitution.push || sub.isConstOf ``Var.rec).isSome
  if !hasSubst then
    try
      let pureTy ← whnf (← mkAppM ``RePPL.Ch.Syntax.Core.Pure #[phrase])
      if pureTy.isAppOfArity ``Eq 3 then
        if ← withDefault <| isDefEq (pureTy.getArg! 1) (pureTy.getArg! 2) then
          let pf ← mkAppM ``Safe.of_pure #[← mkEqRefl (pureTy.getArg! 1), univ]
          if ← withDefault <| isDefEq (← inferType pf) goalType then
            return some pf
    catch _ => pure ()
  let goal ← mkFreshExprMVar goalType
  try
    let leftover ← Safe.Tactic.safeGoal goal.mvarId!
    unless leftover.isEmpty do return none
    let pf ← instantiateMVars goal
    if pf.hasMVar then return none
    return some pf
  catch _ => return none

private meta def ratLitInfo? (e : Expr) : MetaM (Option (Rat × Expr × Expr × Expr)) := do
  let (``Phrase.literal, #[ctx, _, form, zExpr]) := e.consumeMData.getAppFnArgs | return none
  let (``LiteralForm.real, #[dom]) := form.consumeMData.getAppFnArgs | return none
  let qVal ← match zExpr.consumeMData.getAppFnArgs with
    | (``Subtype.mk, #[_, _, q, _]) => pure q
    | _ => mkAppOptM ``Subtype.val #[some (mkConst ``Rat), none, some zExpr]
  if ← withDefault <| isDefEq qVal (mkConst ``zeroRatVal) then
    let hz ← mkExpectedTypeHint (← mkEqRefl qVal) (← mkEq qVal (mkConst ``zeroRatVal))
    return some (0, dom, zExpr, hz)
  if ← withDefault <| isDefEq qVal (mkConst ``oneRatVal) then
    let ho ← mkExpectedTypeHint (← mkEqRefl qVal) (← mkEq qVal (mkConst ``oneRatVal))
    return some (1, dom, zExpr, ho)
  let _ := ctx
  return none

private meta def reduceBinaryHead (ctx op leftExpr rightExpr : Expr) : MetaM (Option (Expr × Expr)) := do
  try
    match op.consumeMData.getAppFnArgs with
    | (``BinaryOp.add, #[d, e, r, row]) =>
        if let some (0, _, zExpr, hz) ← ratLitInfo? leftExpr then
          if ← withDefault <| isDefEq e r then
            let rowEq ← mkEq (mkApp2 (mkConst ``Domain.addRow) d e)
              (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Domain) e)
            let rowHint ← mkExpectedTypeHint row rowEq
            let pf ← mkAppOptM ``Certified.zeroAdd
              #[some ctx, some d, some e, some rowHint, some zExpr, some hz, some rightExpr]
            return some (rightExpr, pf)
        if let some (0, _, zExpr, hz) ← ratLitInfo? rightExpr then
          if ← withDefault <| isDefEq d r then
            let rowEq ← mkEq (mkApp2 (mkConst ``Domain.addRow) d e)
              (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Domain) d)
            let rowHint ← mkExpectedTypeHint row rowEq
            let pf ← mkAppOptM ``Certified.addZero
              #[some ctx, some d, some e, some rowHint, some leftExpr, some zExpr, some hz]
            return some (leftExpr, pf)
        return none
    | (``BinaryOp.mul, #[d, e, r, row]) =>
        if let some (0, _, zExpr, hz) ← ratLitInfo? leftExpr then
          let holdsType := mkApp2 (mkConst ``Domain.HoldsRat) r (mkConst ``zeroRatVal)
          if ← withDefault <| isDefEq holdsType (mkConst ``Bool.true) then
            let hr ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
              (← mkEq holdsType (mkConst ``Bool.true))
            let res := mkApp4 (mkConst ``Phrase.literal) ctx (mkApp (mkConst ``Ty.real) r)
              (mkApp (mkConst ``LiteralForm.real) r)
              (mkApp4 (mkConst ``Subtype.mk [Level.zero]) (mkConst ``Rat)
                (mkApp (mkConst ``Domain.HoldsRat) r) (mkConst ``zeroRatVal) hr)
            let pf ← mkAppOptM ``Certified.zeroMul
              #[some ctx, some d, some e, some r, some row, some zExpr, some hz, some hr, some rightExpr]
            return some (res, pf)
        if let some (0, _, zExpr, hz) ← ratLitInfo? rightExpr then
          let holdsType := mkApp2 (mkConst ``Domain.HoldsRat) r (mkConst ``zeroRatVal)
          if ← withDefault <| isDefEq holdsType (mkConst ``Bool.true) then
            let hr ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
              (← mkEq holdsType (mkConst ``Bool.true))
            let res := mkApp4 (mkConst ``Phrase.literal) ctx (mkApp (mkConst ``Ty.real) r)
              (mkApp (mkConst ``LiteralForm.real) r)
              (mkApp4 (mkConst ``Subtype.mk [Level.zero]) (mkConst ``Rat)
                (mkApp (mkConst ``Domain.HoldsRat) r) (mkConst ``zeroRatVal) hr)
            let pf ← mkAppOptM ``Certified.mulZero
              #[some ctx, some d, some e, some r, some row, some leftExpr, some zExpr, some hz, some hr]
            return some (res, pf)
        if let some (1, _, uExpr, hu) ← ratLitInfo? leftExpr then
          if ← withDefault <| isDefEq e r then
            let rowEq ← mkEq (mkApp2 (mkConst ``Domain.mulRow) d e)
              (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Domain) e)
            let rowHint ← mkExpectedTypeHint row rowEq
            let pf ← mkAppOptM ``Certified.oneMul
              #[some ctx, some d, some e, some rowHint, some uExpr, some hu, some rightExpr]
            return some (rightExpr, pf)
        if let some (1, _, uExpr, hu) ← ratLitInfo? rightExpr then
          if ← withDefault <| isDefEq d r then
            let rowEq ← mkEq (mkApp2 (mkConst ``Domain.mulRow) d e)
              (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Domain) d)
            let rowHint ← mkExpectedTypeHint row rowEq
            let pf ← mkAppOptM ``Certified.mulOne
              #[some ctx, some d, some e, some rowHint, some leftExpr, some uExpr, some hu]
            return some (leftExpr, pf)
        return none
    | _ => return none
  catch _ => return none

mutual

private meta partial def reduceCallAssign (orig calleeSrc tgtCtx calleeJ callee assignTree : Expr) :
    MetaM Result := do
  let some (_, baseAssign, steps) := unpackAssignTree assignTree | return Result.unchanged orig
  let mut argResults : Array Result := #[]
  let mut anyChanged := false
  for step in steps do
    let .cons _ _ _ arg := step
    let r ← reduceVal arg
    if r.changed then anyChanged := true
    argResults := argResults.push r
  unless anyChanged do return Result.unchanged orig
  try
    let some calleeSafe ← proveUnivSafe callee | return Result.unchanged orig
    let mut oldAssign := baseAssign
    let mut newAssign := baseAssign
    let mut pushOld := mkApp (mkConst ``Substitution.empty) tgtCtx
    let mut pushNew := pushOld
    let mut eqOld ← mkExpectedTypeHint (← mkEqRefl pushOld)
      (← mkEq (mkApp3 (mkConst ``Assignment.substitution) nilCtxExpr tgtCtx oldAssign) pushOld)
    let mut eqNew := eqOld
    let mut safeAll := mkApp (mkConst ``subst_safe_nil) tgtCtx
    let mut certAll := mkApp (mkConst ``subst_call_nil) tgtCtx
    let mut curSrc := nilCtxExpr
    for (step, rArg) in steps.zip argResults do
      let .cons mds _ bound oldArg := step
      let newArg := rArg.expr
      let some argSafe ← proveUnivSafe oldArg | return Result.unchanged orig
      let argCert ← rArg.toProof oldArg
      safeAll ← mkAppM ``subst_safe_push #[safeAll, argSafe]
      certAll ← mkAppM ``subst_call_push_eq #[certAll, argCert]
      let nextPushOld := mkApp5 (mkConst ``Substitution.push) curSrc tgtCtx bound pushOld oldArg
      let nextPushNew := mkApp5 (mkConst ``Substitution.push) curSrc tgtCtx bound pushNew newArg
      eqOld ← mkAppOptM ``assign_step_eq
        #[some curSrc, some tgtCtx, some bound, some oldAssign, some pushOld, some eqOld, some oldArg]
      eqNew ← mkAppOptM ``assign_step_eq
        #[some curSrc, some tgtCtx, some bound, some newAssign, some pushNew, some eqNew, some newArg]
      oldAssign := rewrapMData mds (mkApp5 (mkConst ``Assignment.cons) tgtCtx bound curSrc oldArg oldAssign)
      newAssign := rewrapMData mds (mkApp5 (mkConst ``Assignment.cons) tgtCtx bound curSrc newArg newAssign)
      pushOld := nextPushOld
      pushNew := nextPushNew
      curSrc := consCtxExpr bound curSrc
    let coreNew := mkApp5 (mkConst ``Phrase.call) calleeSrc tgtCtx calleeJ callee newAssign
    let substOld := mkApp3 (mkConst ``Assignment.substitution) calleeSrc tgtCtx assignTree
    let substNew := mkApp3 (mkConst ``Assignment.substitution) calleeSrc tgtCtx newAssign
    let innerPf ← mkAppOptM ``Certified.subst_call
      #[some calleeSrc, some tgtCtx, some calleeJ, some callee, some calleeSafe,
        some pushOld, some pushNew, some safeAll, some certAll]
    let fullPf ← mkAppOptM ``subst_call_congr
      #[some calleeSrc, some tgtCtx, some calleeJ, some callee,
        some substOld, some substNew, some pushOld, some pushNew,
        some eqOld, some eqNew, some innerPf]
    return Result.mk coreNew true (some fullPf)
  catch _ =>
    return Result.unchanged orig

private meta partial def reduceCall (orig calleeSrc calleeJ callee tgtCtx substTree : Expr) :
    MetaM Result := do
  let some (baseMds, baseClosed, steps) := unpackCallTree substTree | return Result.unchanged orig
  let mut argResults : Array Result := #[]
  let mut anyChanged := false
  for step in steps do
    let arg := match step with | .push _ _ _ a => a | .compStep _ _ _ _ a => a
    let r ← reduceVal arg
    if r.changed then anyChanged := true
    argResults := argResults.push r
  unless anyChanged do return Result.unchanged orig
  try
    let some calleeSafe ← proveUnivSafe callee | return Result.unchanged orig
    let mut newTree := baseClosed
    let mut pushOld := rewrapMData baseMds (mkApp (mkConst ``Substitution.empty) tgtCtx)
    let mut pushNew := pushOld
    let mut eqOld ← mkEqRefl pushOld
    let mut eqNew ← mkEqRefl pushNew
    let mut safeAll := mkApp (mkConst ``subst_safe_nil) tgtCtx
    let mut certAll := mkApp (mkConst ``subst_call_nil) tgtCtx
    let mut curSrc := nilCtxExpr
    for (step, rArg) in steps.zip argResults do
      let (mds, src, bound, oldArg) := match step with
        | .push m s b a => (m, s, b, a)
        | .compStep m _ s b a => (m, s, b, a)
      let newArg := rArg.expr
      let some argSafe ← proveUnivSafe oldArg | return Result.unchanged orig
      let argCert ← rArg.toProof oldArg
      safeAll ← mkAppM ``subst_safe_push #[safeAll, argSafe]
      certAll ← mkAppM ``subst_call_push_eq #[certAll, argCert]
      let nextPushOld := mkApp5 (mkConst ``Substitution.push) curSrc tgtCtx bound pushOld oldArg
      let nextPushNew := mkApp5 (mkConst ``Substitution.push) curSrc tgtCtx bound pushNew newArg
      match step with
      | .push _ _ _ _ =>
          eqOld ← mkAppM ``Substitution.push_congr #[eqOld, oldArg]
          eqNew ← mkAppM ``Substitution.push_congr #[eqNew, newArg]
          newTree := rewrapMData mds (mkApp5 (mkConst ``Substitution.push) src tgtCtx bound newTree newArg)
      | .compStep _ srcLift _ _ _ =>
          let nextOldTree :=
            let l := mkApp4 (mkConst ``Substitution.lift) src tgtCtx bound newTree
            let s := mkApp3 (mkConst ``Substitution.single) tgtCtx bound newArg
            rewrapMData mds (mkApp5 (mkConst ``Substitution.comp) srcLift (consCtxExpr bound tgtCtx) tgtCtx l s)
          eqOld ← mkAppM ``subst_callStep_eq #[eqOld, oldArg]
          eqNew ← mkAppM ``subst_callStep_eq #[eqNew, newArg]
          newTree := nextOldTree
      pushOld := nextPushOld
      pushNew := nextPushNew
      curSrc := consCtxExpr bound curSrc
    let coreNew := mkApp5 (mkConst ``Phrase.subst) calleeSrc calleeJ callee tgtCtx newTree
    let innerPf ← mkAppOptM ``Certified.subst_call
      #[some calleeSrc, some tgtCtx, some calleeJ, some callee, some calleeSafe,
        some pushOld, some pushNew, some safeAll, some certAll]
    let fullPf ← mkAppOptM ``subst_call_congr
      #[some calleeSrc, some tgtCtx, some calleeJ, some callee,
        some substTree, some newTree, some pushOld, some pushNew,
        some eqOld, some eqNew, some innerPf]
    return Result.mk coreNew true (some fullPf)
  catch _ =>
    return Result.unchanged orig

private meta partial def reduceListMatchOnEntry : Nat → Expr → MetaM Result
  | 0, e => reduceVal e
  | depth + 1, e => do
      let (mds, core) := unwrapMData e
      if let (``Phrase.app, #[c₁, arg₁, res₁, fn₁, a₁]) := core.getAppFnArgs then
        if let (``Phrase.lam, #[c₂, arg₂, res₂, body₁]) := fn₁.consumeMData.getAppFnArgs then
          let rBody ← reduceListMatchOnEntry depth body₁
          if !rBody.changed then return Result.unchanged e
          let pf ← mkAppM ``Certified.app #[← mkAppM ``Certified.lam #[← rBody.toProof body₁], ← mkAppM ``Certified.refl #[a₁]]
          let newFn := rewrapMData (unwrapMData fn₁).1 (mkApp4 (mkConst ``Phrase.lam) c₂ arg₂ res₂ rBody.expr)
          let res := rewrapMData mds (mkApp5 (mkConst ``Phrase.app) c₁ arg₁ res₁ newFn a₁)
          return Result.mk res true (some pf)
      reduceVal e

private meta partial def reduceListMatchBody (e : Expr) : MetaM Result := do
  let (mds, core) := unwrapMData e
  if let (``Phrase.valueSumCases, #[ctx, left, right, resTy, scrutinee, onLeft, onRight]) := core.getAppFnArgs then
    let rLeft ← reduceVal onLeft
    let rRight ← reduceListMatchOnEntry 3 onRight
    if !rLeft.changed && !rRight.changed then return Result.unchanged e
    let pf ← mkAppM ``Certified.valueSumCases
      #[← mkAppM ``Certified.refl #[scrutinee], ← rLeft.toProof onLeft, ← rRight.toProof onRight]
    let res := rewrapMData mds (mkAppN (mkConst ``Phrase.valueSumCases)
      #[ctx, left, right, resTy, scrutinee, rLeft.expr, rRight.expr])
    return Result.mk res true (some pf)
  reduceVal e

private meta partial def reduceAppGeneral (core fn : Expr) (args : Array Expr) (fuel : Nat) :
    MetaM Result := do
  let rf ← reduceVal args[3]! fuel
  let ra ← reduceVal args[4]! fuel
  let base ← if !rf.changed && !ra.changed then pure (Result.unchanged core)
    else
      let pf ← mkAppM ``Certified.app #[← rf.toProof args[3]!, ← ra.toProof args[4]!]
      pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, rf.expr, ra.expr]) true (some pf))
  if let (``Phrase.lam, #[_, _, _, body']) := rf.expr.consumeMData.getAppFnArgs then
    if isSmallPureExpr ra.expr && !isListMatchBodyExpr body' then
      let (inst, instEq) ← instantiateExpr args[0]! args[1]! ra.expr
        (mkApp (mkConst ``Judgment.val) args[2]!) body'
      let headPf ← mkAppOptM ``Certified.beta_eq
        #[some args[0]!, some args[1]!, some args[2]!, some body', some ra.expr, some inst, some instEq]
      let r1 ← base.trans core (Result.mk inst true (some headPf))
      let r2 ← reduceVal r1.expr fuel
      r1.trans core r2
    else pure base
  else pure base

private meta partial def reduceVal (e : Expr) (fuel : Nat := 16) : MetaM Result := do
  match fuel with
  | 0 => return Result.unchanged e
  | fuel + 1 =>
      let (mds, core) := unwrapMData e
      let fn := core.getAppFn
      let args := core.getAppArgs
      let res ← match fn.constName?, args.size with
        | some ``Phrase.subst, 5 =>
            reduceCall core args[0]! args[1]! args[2]! args[3]! args[4]!
        | some ``Phrase.call, 5 =>
            reduceCallAssign core args[0]! args[1]! args[2]! args[3]! args[4]!
        | some ``Phrase.pair, 5 => do
            let r₁ ← reduceVal args[3]! fuel
            let r₂ ← reduceVal args[4]! fuel
            if !r₁.changed && !r₂.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.pair #[← r₁.toProof args[3]!, ← r₂.toProof args[4]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, r₁.expr, r₂.expr]) true (some pf))
        | some ``Phrase.projectFirst, 4 => do
            let rc ← reduceVal args[3]! fuel
            let base ← if rc.changed then do
                let pf ← mkAppM ``Certified.projectFirst #[← rc.toProof args[3]!]
                pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, rc.expr]) true (some pf))
              else pure (Result.unchanged core)
            if let (``Phrase.pair, #[_, _, _, a, b]) := rc.expr.consumeMData.getAppFnArgs then
              let headPf ← mkAppM ``Certified.first #[a, b]
              base.trans core (Result.mk a true (some headPf))
            else pure base
        | some ``Phrase.projectSecond, 4 => do
            let rc ← reduceVal args[3]! fuel
            let base ← if rc.changed then do
                let pf ← mkAppM ``Certified.projectSecond #[← rc.toProof args[3]!]
                pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, rc.expr]) true (some pf))
              else pure (Result.unchanged core)
            if let (``Phrase.pair, #[_, _, _, a, b]) := rc.expr.consumeMData.getAppFnArgs then
              let headPf ← mkAppM ``Certified.second #[a, b]
              base.trans core (Result.mk b true (some headPf))
            else pure base
        | some ``Phrase.inl, 4 => do
            let rc ← reduceVal args[3]! fuel
            if !rc.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppOptM ``Certified.inl
                #[some args[0]!, some args[1]!, some args[2]!, some args[3]!,
                  some rc.expr, some (← rc.toProof args[3]!)]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, rc.expr]) true (some pf))
        | some ``Phrase.inr, 4 => do
            let rc ← reduceVal args[3]! fuel
            if !rc.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppOptM ``Certified.inr
                #[some args[0]!, some args[1]!, some args[2]!, some args[3]!,
                  some rc.expr, some (← rc.toProof args[3]!)]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, rc.expr]) true (some pf))
        | some ``Phrase.unary, 5 => do
            let rc ← reduceVal args[4]! fuel
            if !rc.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.unary #[args[3]!, ← rc.toProof args[4]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, rc.expr]) true (some pf))
        | some ``Phrase.binary, 7 => do
            let r₁ ← reduceVal args[5]! fuel
            let r₂ ← reduceVal args[6]! fuel
            let base ← if !r₁.changed && !r₂.changed then pure (Result.unchanged core)
              else
                let pf ← mkAppM ``Certified.binary #[args[4]!, ← r₁.toProof args[5]!, ← r₂.toProof args[6]!]
                pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, r₁.expr, r₂.expr])
                  true (some pf))
            if let some (next, headPf) ← reduceBinaryHead args[0]! args[4]! r₁.expr r₂.expr then
              base.trans core (Result.mk next true (some headPf))
            else pure base
        | some ``Phrase.ite, 5 => do
            let r₁ ← reduceVal args[2]! fuel
            let r₂ ← reduceVal args[3]! fuel
            let r₃ ← reduceVal args[4]! fuel
            if !r₁.changed && !r₂.changed && !r₃.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.ite #[← r₁.toProof args[2]!, ← r₂.toProof args[3]!, ← r₃.toProof args[4]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, r₁.expr, r₂.expr, r₃.expr]) true (some pf))
        | some ``Phrase.lam, 4 => do
            let rb ← reduceVal args[3]! fuel
            if !rb.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.lam #[← rb.toProof args[3]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, rb.expr]) true (some pf))
        | some ``Phrase.roll, 5 => do
            let rc ← reduceVal args[4]! fuel
            if !rc.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppOptM ``Certified.roll
                #[some args[0]!, some args[1]!, some args[2]!, some args[3]!,
                  some args[4]!, some rc.expr, some (← rc.toProof args[4]!)]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, rc.expr]) true (some pf))
        | some ``Phrase.fold, 9 => do
            let ra ← reduceVal args[6]! fuel
            let rt ← reduceVal args[7]! fuel
            if !ra.changed && !rt.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppOptM ``Certified.fold
                #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some args[5]!,
                  some args[8]!, some args[6]!, some ra.expr, some args[7]!, some rt.expr,
                  some (← ra.toProof args[6]!), some (← rt.toProof args[7]!)]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!,
                ra.expr, rt.expr, args[8]!]) true (some pf))
        | some ``Phrase.unroll, 7 => do
            let rc ← reduceVal args[5]! fuel
            let base ← if rc.changed then do
                let pf ← mkAppM ``Certified.unroll #[args[6]!, ← rc.toProof args[5]!]
                pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, rc.expr, args[6]!])
                  true (some pf))
              else pure (Result.unchanged core)
            if let (``Phrase.roll, #[_, _, _, _, inner]) := rc.expr.consumeMData.getAppFnArgs then
              try
                let headPf ← mkAppM ``Certified.unrollRoll #[inner]
                let _ ← check headPf
                base.trans core (Result.mk inner true (some headPf))
              catch _ => pure base
            else pure base
        | some ``Phrase.valueSumCases, 7 => do
            let rs ← reduceVal args[4]! fuel
            let rl ← reduceVal args[5]! fuel
            let rr ← reduceVal args[6]! fuel
            let base ← if !rs.changed && !rl.changed && !rr.changed then pure (Result.unchanged core)
              else
                let pf ← mkAppM ``Certified.valueSumCases
                  #[← rs.toProof args[4]!, ← rl.toProof args[5]!, ← rr.toProof args[6]!]
                pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, rs.expr, rl.expr, rr.expr])
                  true (some pf))
            match rs.expr.consumeMData.getAppFnArgs with
            | (``Phrase.inl, #[_, _, _, a]) =>
                let (inst, instEq) ← instantiateExpr args[0]! args[1]! a
                  (mkApp (mkConst ``Judgment.val) args[3]!) rl.expr
                let headPf ← mkAppOptM ``Certified.valueSumCasesLeft_eq
                  #[some args[0]!, some args[1]!, some args[2]!, some args[3]!,
                    some a, some rl.expr, some rr.expr, some inst, some instEq]
                let r1 ← base.trans core (Result.mk inst true (some headPf))
                let r2 ← reduceVal r1.expr fuel
                r1.trans core r2
            | (``Phrase.inr, #[_, _, _, b]) =>
                let (inst, instEq) ← instantiateExpr args[0]! args[2]! b
                  (mkApp (mkConst ``Judgment.val) args[3]!) rr.expr
                let headPf ← mkAppOptM ``Certified.valueSumCasesRight_eq
                  #[some args[0]!, some args[1]!, some args[2]!, some args[3]!,
                    some b, some rl.expr, some rr.expr, some inst, some instEq]
                let r1 ← base.trans core (Result.mk inst true (some headPf))
                let r2 ← reduceVal r1.expr fuel
                r1.trans core r2
            | _ => pure base
        | some ``Phrase.app, 5 => do
            let lamMds := (unwrapMData args[3]!).1
            if let (``Phrase.lam, #[c₂, d₂, r₂, body]) := args[3]!.consumeMData.getAppFnArgs then
              if isListMatchBodyExpr body then
                let ra ← reduceVal args[4]! fuel
                let rb ← reduceListMatchBody body
                if !ra.changed && !rb.changed then pure (Result.unchanged core)
                else
                  let fn' := rewrapMData lamMds (mkApp4 (mkConst ``Phrase.lam) c₂ d₂ r₂ rb.expr)
                  let pfFn ← if rb.changed then mkAppM ``Certified.lam #[← rb.toProof body]
                    else mkAppM ``Certified.refl #[args[3]!]
                  let pf ← mkAppM ``Certified.app #[pfFn, ← ra.toProof args[4]!]
                  pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, fn', ra.expr]) true (some pf))
              else reduceAppGeneral core fn args fuel
            else reduceAppGeneral core fn args fuel
        | _, _ => pure (Result.unchanged core)
      if !res.changed then return Result.unchanged e
      return Result.mk (rewrapMData mds res.expr) true res.proof?

private meta partial def reduceArgs (e : Expr) : MetaM Result := do
  let (mds, core) := unwrapMData e
  match core.getAppFnArgs with
  | (``Phrase.argsCons, #[ctx, ty, tys, first, rest]) =>
      let rf ← reduceVal first
      let rr ← reduceArgs rest
      if !rf.changed && !rr.changed then return Result.unchanged e
      let pf ← mkAppM ``Certified.argsCons #[← rf.toProof first, ← rr.toProof rest]
      let out := rewrapMData mds (mkApp5 (mkConst ``Phrase.argsCons) ctx ty tys rf.expr rr.expr)
      return Result.mk out true (some pf)
  | _ => return Result.unchanged e

private meta partial def reduceCode (e : Expr) (fuel : Nat := 32) : MetaM Result := do
  match fuel with
  | 0 => return Result.unchanged e
  | fuel + 1 =>
      let (mds, core) := unwrapMData e
      let fn := core.getAppFn
      let args := core.getAppArgs
      let res ← match fn.constName?, args.size with
        | some ``Phrase.subst, 5 =>
            reduceCall core args[0]! args[1]! args[2]! args[3]! args[4]!
        | some ``Phrase.call, 5 =>
            reduceCallAssign core args[0]! args[1]! args[2]! args[3]! args[4]!
        | some ``Phrase.ret, 3 => do
            let rv ← reduceVal args[2]!
            if !rv.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.ret #[← rv.toProof args[2]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, rv.expr]) true (some pf))
        | some ``Phrase.prim, 3 => do
            let ra ← reduceArgs args[2]!
            if !ra.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.prim #[args[1]!, ← ra.toProof args[2]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, ra.expr]) true (some pf))
        | some ``Phrase.score, 2 => do
            let rw ← reduceVal args[1]!
            if !rw.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.score #[← rw.toProof args[1]!]
              pure (Result.mk (mkAppN fn #[args[0]!, rw.expr]) true (some pf))
        | some ``Phrase.lift, 3 => do
            let rb ← reduceCode args[2]! fuel
            if !rb.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.lift #[← rb.toProof args[2]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, rb.expr]) true (some pf))
        | some ``Phrase.force, 3 => do
            let rs ← reduceVal args[2]!
            if !rs.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.force #[← rs.toProof args[2]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, rs.expr]) true (some pf))
        | some ``Phrase.promote, 3 => do
            if args[2]!.consumeMData.isAppOf ``Phrase.fix then
              pure (Result.unchanged core)
            else
              let rb ← reduceCode args[2]! fuel
              if !rb.changed then pure (Result.unchanged core)
              else
                try
                  let isFixTy ← mkAppM ``IsFix #[args[2]!]
                  if ← withDefault <| isDefEq isFixTy (mkConst ``Bool.false) then
                    let notFix ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.false))
                      (← mkEq isFixTy (mkConst ``Bool.false))
                    let pf ← mkAppM ``Certified.promote #[notFix, ← rb.toProof args[2]!]
                    pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, rb.expr]) true (some pf))
                  else pure (Result.unchanged core)
                catch _ => pure (Result.unchanged core)
        | some ``Phrase.mem, 5 => do
            let rb ← reduceCode args[4]! fuel
            if !rb.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.mem #[args[3]!, ← rb.toProof args[4]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, rb.expr]) true (some pf))
        | some ``Phrase.vmap, 7 => do
            let rb ← reduceCode args[6]! fuel
            if !rb.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.vmap_body #[args[5]!, ← rb.toProof args[6]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, rb.expr])
                true (some pf))
        | some ``Phrase.foldM, 7 => do
            let ri ← reduceCode args[4]! fuel
            let rs ← reduceCode args[5]! fuel
            let rr ← reduceVal args[6]!
            if !ri.changed && !rs.changed && !rr.changed then pure (Result.unchanged core)
            else
              let pf ← mkAppM ``Certified.foldM #[← ri.toProof args[4]!, ← rs.toProof args[5]!, ← rr.toProof args[6]!]
              pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, ri.expr, rs.expr, rr.expr])
                true (some pf))
        | some ``Phrase.sumCases, 8 => do
            let rs ← reduceVal args[5]!
            let rl ← reduceCode args[6]! fuel
            let rr ← reduceCode args[7]! fuel
            let base ← if !rs.changed && !rl.changed && !rr.changed then pure (Result.unchanged core)
              else
                let pf ← mkAppM ``Certified.sumCases #[← rs.toProof args[5]!, ← rl.toProof args[6]!, ← rr.toProof args[7]!]
                pure (Result.mk (mkAppN fn #[args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, rs.expr, rl.expr, rr.expr])
                  true (some pf))
            let codeJ := mkApp2 (mkConst ``Judgment.code) args[4]! args[3]!
            match rs.expr.consumeMData.getAppFnArgs with
            | (``Phrase.inl, #[_, _, _, a]) =>
                let (inst, instEq) ← instantiateExpr args[0]! args[1]! a codeJ rl.expr
                let headPf ← mkAppOptM ``Certified.sumCasesLeft_eq
                  #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!,
                    some a, some rl.expr, some rr.expr, some inst, some instEq]
                let r1 ← base.trans core (Result.mk inst true (some headPf))
                let r2 ← reduceCode r1.expr fuel
                r1.trans core r2
            | (``Phrase.inr, #[_, _, _, b]) =>
                let (inst, instEq) ← instantiateExpr args[0]! args[2]! b codeJ rr.expr
                let headPf ← mkAppOptM ``Certified.sumCasesRight_eq
                  #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!,
                    some b, some rl.expr, some rr.expr, some inst, some instEq]
                let r1 ← base.trans core (Result.mk inst true (some headPf))
                let r2 ← reduceCode r1.expr fuel
                r1.trans core r2
            | _ => pure base
        | some ``Phrase.bind, 7 => do
            let ctx := args[0]!
            let first := args[1]!
            let resTy := args[2]!
            let left := args[3]!
            let right := args[4]!
            let rs ← reduceCode args[5]! fuel
            let rb ← reduceCode args[6]! fuel
            let base ← if !rs.changed && !rb.changed then pure (Result.unchanged core)
              else
                let pf ← mkAppM ``Certified.bind #[← rs.toProof args[5]!, ← rb.toProof args[6]!]
                pure (Result.mk (mkAppN fn #[ctx, first, resTy, left, right, rs.expr, rb.expr])
                  true (some pf))
            let s' := rs.expr
            let b' := rb.expr
            let codeJ := mkApp2 (mkConst ``Judgment.code) right resTy
            let tryDrop? : MetaM (Option (Expr × Expr)) := do
              if let (``Phrase.ret, #[_, _, u]) := s'.consumeMData.getAppFnArgs then
                if u.consumeMData.isAppOf ``Phrase.unit && first.consumeMData.isConstOf ``Ty.unit then
                  if let some (dropped, eqDrop) ← dropHeadExpr? ctx first codeJ b' then
                    let pf ← mkAppOptM ``Certified.bindRetUnitDrop
                      #[some ctx, some right, some resTy, some b', some dropped, some eqDrop]
                    return some (dropped, pf)
              return none
            if let some (dropped, dropPf) ← tryDrop? then
              let r1 ← base.trans core (Result.mk dropped true (some dropPf))
              let r2 ← reduceCode r1.expr fuel
              r1.trans core r2
            else
              let retSimple? : Option Expr :=
                match s'.consumeMData.getAppFnArgs with
                | (``Phrase.ret, #[_, _, v]) => if isSimpleValExpr v then some v else none
                | _ => none
              if let some v := retSimple? then
                let (inst, instEq) ← instantiateExpr ctx first v codeJ b'
                let headPf ← mkAppOptM ``Certified.bindRet_eq
                  #[some ctx, some first, some resTy, some right, some v, some b', some inst, some instEq]
                let r1 ← base.trans core (Result.mk inst true (some headPf))
                let r2 ← reduceCode r1.expr fuel
                r1.trans core r2
              else
                let retHeadVar? : Bool :=
                  match b'.consumeMData.getAppFnArgs with
                  | (``Phrase.ret, #[_, _, rv]) =>
                      match rv.consumeMData.getAppFnArgs with
                      | (``Phrase.var, #[_, _, var]) => varIndexOf? var == some 0
                      | _ => false
                  | _ => false
                if retHeadVar? && !s'.consumeMData.isAppOf ``Phrase.foldM &&
                    (left.consumeMData.isConstOf ``Grade.prob || left.consumeMData.isConstOf ``Grade.sfin) then
                  let pfName := if left.consumeMData.isConstOf ``Grade.prob then ``Certified.bindReturn_prob
                    else ``Certified.bindReturn_sfin
                  let headPf ← mkAppOptM pfName #[some ctx, some resTy, some s']
                  base.trans core (Result.mk s' true (some headPf))
                else if let (``Phrase.bind, #[_, pFirst, _, pLeft, pRight, program, next]) :=
                    s'.consumeMData.getAppFnArgs then
                  if pLeft.consumeMData.isConstOf ``Grade.prob || pLeft.consumeMData.isConstOf ``Grade.sfin then
                    let (shiftedB, shiftEq) ← renameWeakenExpr first ctx pFirst codeJ b'
                    let innerRight := mkApp2 (mkConst ``Grade.join) pRight right
                    let innerBind := mkAppN (mkConst ``Phrase.bind)
                      #[consCtxExpr pFirst ctx, first, resTy, pRight, right, next, shiftedB]
                    let outerBind := mkAppN (mkConst ``Phrase.bind)
                      #[ctx, pFirst, resTy, pLeft, innerRight, program, innerBind]
                    let assocName := if pLeft.consumeMData.isConstOf ``Grade.prob then ``Certified.bindAssoc_prob_eq
                      else ``Certified.bindAssoc_sfin_eq
                    let headPf ← mkAppOptM assocName
                      #[some ctx, some pFirst, some first, some resTy, some pRight, some right,
                        some program, some next, some b', some shiftedB, some shiftEq]
                    let rInner ← reduceCode innerBind fuel
                    let finalOuter ← if rInner.changed then do
                        let built := mkAppN (mkConst ``Phrase.bind)
                          #[ctx, pFirst, resTy, pLeft, innerRight, program, rInner.expr]
                        let pfBody ← mkAppM ``Certified.bind_body #[program, ← rInner.toProof innerBind]
                        pure (built, ← mkAppM ``Certified.trans #[headPf, pfBody])
                      else pure (outerBind, headPf)
                    base.trans core (Result.mk finalOuter.1 true (some finalOuter.2))
                  else pure base
                else pure base
        | _, _ => pure (Result.unchanged core)
      if !res.changed then return Result.unchanged e
      return Result.mk (rewrapMData mds res.expr) true res.proof?

end

meta def reduceExpr? (e : Expr) : MetaM (Expr × Option Expr) := do
  let res ← reduceCode e
  return (res.expr, res.proof?)

end Meta

end RePPL.Inference.Marginal.Marginalize.ReduceCode


-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
