module

import RePPL.Ch.Surface
public import RePPL.Inference.Observables.Conditional
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Carrier.Uniform
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Observables.Lowering

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open Probability Probability.Real.Construction
open Probability.Linear.Rational RePPL.Inference.Core

variable {Γ : Ctx} {ι : Type}

abbrev Scalar (Γ : Ctx) := Val Γ (.real .all)
abbrev Output (Γ : Ctx) := Val Γ (.sum .unit (.real .all))

def literal (value : Rat) : Scalar Γ := .rat .all ⟨value, rfl⟩

def linear (read : ι → Scalar Γ) : List (ι × Rat) → Scalar Γ
  | [] => literal 0
  | (i, k) :: rest => .add rfl (.mul rfl (literal k) (read i)) (linear read rest)

def affine (read : ι → Scalar Γ) (a : Affine ι) : Scalar Γ :=
  linear (fun i => i.elim (literal 1) read) a.terms

def divide (num den : Scalar Γ) : Output Γ :=
  ch%
    match toPositive? den with
    | inl _ => inl ()
    | inr positive => inr (num / positive)

def ratio (read : ι → Scalar Γ) : Ratio ι → Output Γ
  | .divide num den => divide (affine read num) (affine read den)
  | .constant x => .inr (literal x)
  | .noEvidence => .inl .unit

noncomputable def realValue (q : Rat) : (space (.real .all)).Carrier :=
  ⟨Dedekind.selection.ofRat q, trivial⟩

noncomputable def result : Option Rat → (space (.sum .unit (.real .all))).Carrier
  | none => .inl ()
  | some q => .inr (realValue q)

structure Reads (v : Scalar Γ) (input : (environment Γ).Carrier) (q : Rat) : Prop where
  safe : Safe v Measure.Set.univ
  value : meaning v safe input = realValue q

structure Returns (v : Output Γ) (input : (environment Γ).Carrier) (q : Option Rat) : Prop where
  safe : Safe v Measure.Set.univ
  value : meaning v safe input = result q

variable {input : (environment Γ).Carrier} {u v : Scalar Γ} {x y : Rat}

theorem reads_literal (x : Rat) : Reads (literal x) input x :=
  ⟨Safe.literal _ _, by unfold literal; rw [Safe.Rules.literal_apply]; rfl⟩

theorem Reads.add (left : Reads u input x) (right : Reads v input y) :
    Reads (.add rfl u v) input (x+y) := by
  refine ⟨Safe.binary _ left.safe right.safe, ?_⟩
  rw [Safe.Values.binary_apply _ _ _ _ left.safe right.safe, left.value, right.value]
  exact Subtype.ext (Dedekind.ofRat_add x y).symm

theorem Reads.mul (left : Reads u input x) (right : Reads v input y) :
    Reads (.mul rfl u v) input (x*y) := by
  refine ⟨Safe.binary _ left.safe right.safe, ?_⟩
  rw [Safe.Values.binary_apply _ _ _ _ left.safe right.safe, left.value, right.value]
  exact Subtype.ext (Dedekind.ofRat_mul x y).symm

theorem reads_linear {read : ι → Scalar Γ} {data : ι → Rat}
    (h : ∀ i, Reads (read i) input (data i)) (ts : List (ι × Rat)) :
    Reads (linear read ts) input ((Formula.mk ts).eval data) := by
  induction ts with
  | nil => exact reads_literal 0
  | cons t ts ih => exact ((reads_literal t.2).mul (h t.1)).add ih

@[trust_claim] theorem reads_affine {read : ι → Scalar Γ} {data : ι → Rat}
    (h : ∀ i, Reads (read i) input (data i)) (a : Affine ι) :
    Reads (affine read a) input (predict a data) := by
  apply reads_linear (data := withOne data) _ a.terms
  rintro (_ | i)
  · exact reads_literal 1
  · exact h i

theorem returns_some (h : Reads v input x) : Returns (.inr v) input (some x) := by
  refine ⟨Safe.inr h.safe, ?_⟩
  rw [Safe.Rules.inr_apply _ _ h.safe, h.value]
  rfl

theorem returns_none : Returns (.inl .unit) input none :=
  ⟨Safe.inl Safe.unit, by rw [Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply]; rfl⟩

@[trust_claim] theorem returns_divide (num : Reads u input x) (den : Reads v input y) :
    Returns (divide u v) input (if 0 < y then some (x/y) else none) := by
  let check := Safe.unary (.classify .positive) den.safe
  let no := Safe.inl (right := .real .all) (Safe.unit (context := .unit :: Γ)
    (region := Measure.Set.univ))
  let shifted := Safe.rename u (Renaming.weaken (.real .positive)) num.safe
  let div := Safe.binary (.div (d := .all) (e := .positive) rfl) shifted (Safe.var .head)
  let yes := Safe.inr (left := .unit) div
  refine ⟨Safe.valueSumCases check no yes, ?_⟩
  have step := Safe.Values.valueSumCases_apply _ _ _ (Safe.valueSumCases check no yes)
    check no yes input
  rw [Ch.Meaning.Space.Operations.sumCases_apply, Safe.Values.unary_apply _ _ check den.safe,
    den.value] at step
  refine step.trans ?_
  by_cases hy : 0 < y
  · have pos : Dedekind.lt Dedekind.zero (Dedekind.selection.ofRat y) := by
      rw [← Dedekind.ofRat_zero]
      exact (Dedekind.ofRat_lt_iff _ _).mpr hy
    have selected : Ch.Meaning.Space.Operations.unaryValue (.classify .positive) (realValue y) =
        Sum.inr ⟨Dedekind.selection.ofRat y, pos⟩ := Carrier.Uniform.toPositive_of_positive pos
    rw [selected, ite_eq_left hy]
    dsimp only
    rw [Safe.Rules.inr_apply _ yes div, Safe.Values.binary_apply _ _ _ div shifted
        (Safe.var .head), Safe.Values.var_apply,
      rename_at u num.safe (Renaming.weaken _) shifted _ input (fun _ => rfl), num.value]
    exact congrArg Sum.inr (Subtype.ext (Dedekind.ofRat_div x y).symm)
  · have neg : ¬ Dedekind.lt Dedekind.zero (Dedekind.selection.ofRat y) := by
      rw [← Dedekind.ofRat_zero, Dedekind.ofRat_lt_iff]
      exact hy
    have selected : Ch.Meaning.Space.Operations.unaryValue (.classify .positive) (realValue y) =
        Sum.inl () := Carrier.Uniform.toPositive_of_not_positive neg
    rw [selected, ite_eq_right hy]
    exact (returns_none (Γ := .unit :: Γ) (input := ((), input))).value

@[trust_claim] theorem returns_ratio {read : ι → Scalar Γ} {data : ι → Rat}
    (h : ∀ i, Reads (read i) input (data i)) (a : Ratio ι) :
    Returns (ratio read a) input (a.eval data) := by
  cases a with
  | constant x => exact returns_some (reads_literal x)
  | noEvidence => exact returns_none
  | divide num den =>
    have eq : (Ratio.divide num den).eval data =
        if 0 < predict den data then some (predict num data / predict den data) else none := by
      by_cases pos : 0 < predict den data <;> simp [Ratio.eval, guard, pos]
    rw [eq]
    exact returns_divide (reads_affine h num) (reads_affine h den)

end RePPL.Inference.Observables.Lowering
