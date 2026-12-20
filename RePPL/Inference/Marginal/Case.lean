module

public import RePPL.Inference.Marginal.Marg

@[expose] public section

set_option autoImplicit false

/-! # Case: the judgment at a case split

`Marg.cases`. Source and residual split on values that agree under the entry
(`Shares`). Each arm is judged at the residual environments where the
residual's scrutinee takes that arm, entered by the split's entry with the
arm's value beside it, keeping what the split keeps with the arm's binder
dropped, and read back by an exit that drops the residual arm's binder.

The rule asks `firstDrops` and `secondDrops` at every result, arm value and
source environment, reached or not: it is a pointwise sufficient form. The
form under the binds is not stated; no derivation needs it yet.

The proof is `Safe.Meaning.sumCases_everywhere` at each arm.
-/

namespace RePPL.Inference.Marginal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square

variable {Γ Δ : Ctx} {A B L L' : Ty} {g h : Grade}

/-- A case split's law reads its scrutinee and runs the arm it names. -/
theorem law_sumCases {v : Val Γ (.sum L L')} {M₁ : Code (L :: Γ) g A} {M₂ : Code (L' :: Γ) g A}
    (safe : Safe (Phrase.sumCases v M₁ M₂) Measure.Set.univ) (vSafe : Safe v Measure.Set.univ)
    (firstSafe : Safe M₁ Measure.Set.univ) (secondSafe : Safe M₂ Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    law (Phrase.sumCases v M₁ M₂) safe input =
      match Safe.Meaning.meaning v vSafe input with
      | .inl value => law M₁ firstSafe (value, input)
      | .inr value => law M₂ secondSafe (value, input) := by
  show Space.Monad.Laws.embed g (space A)
    (Safe.Meaning.meaning (Phrase.sumCases v M₁ M₂) safe input) = _
  rw [Safe.Meaning.sumCases_everywhere v M₁ M₂ safe vSafe firstSafe secondSafe input,
    Space.Operations.sumCases_apply]
  cases Safe.Meaning.meaning v vSafe input <;> rfl

variable {K : Space.{0, 0} SFinite.realSource}

theorem kept_sumCases_inl {v : Val Γ (.sum L L')} {M₁ : Code (L :: Γ) g A}
    {M₂ : Code (L' :: Γ) g A} (safe : Safe (Phrase.sumCases v M₁ M₂) Measure.Set.univ)
    (vSafe : Safe v Measure.Set.univ) (firstSafe : Safe M₁ Measure.Set.univ)
    (secondSafe : Safe M₂ Measure.Set.univ) (keep : Hom (environment (A :: Γ)) K)
    (keep₁ : Hom (environment (A :: L :: Γ)) K)
    (drops : ∀ result value input, keep₁ (result, value, input) = keep (result, input))
    (input : (environment Γ).Carrier) (value : (space L).Carrier)
    (reads : Safe.Meaning.meaning v vSafe input = Sum.inl value) :
    kept (Phrase.sumCases v M₁ M₂) safe keep input = kept M₁ firstSafe keep₁ (value, input) := by
  rw [kept_apply, kept_apply, law_sumCases safe vSafe firstSafe secondSafe, reads]
  exact SFinite.bind_congr rfl fun result => congrArg (SFinite.pure K) (drops result value input).symm

theorem kept_sumCases_inr {v : Val Γ (.sum L L')} {M₁ : Code (L :: Γ) g A}
    {M₂ : Code (L' :: Γ) g A} (safe : Safe (Phrase.sumCases v M₁ M₂) Measure.Set.univ)
    (vSafe : Safe v Measure.Set.univ) (firstSafe : Safe M₁ Measure.Set.univ)
    (secondSafe : Safe M₂ Measure.Set.univ) (keep : Hom (environment (A :: Γ)) K)
    (keep₂ : Hom (environment (A :: L' :: Γ)) K)
    (drops : ∀ result value input, keep₂ (result, value, input) = keep (result, input))
    (input : (environment Γ).Carrier) (value : (space L').Carrier)
    (reads : Safe.Meaning.meaning v vSafe input = Sum.inr value) :
    kept (Phrase.sumCases v M₁ M₂) safe keep input = kept M₂ secondSafe keep₂ (value, input) := by
  rw [kept_apply, kept_apply, law_sumCases safe vSafe firstSafe secondSafe, reads]
  exact SFinite.bind_congr rfl fun result => congrArg (SFinite.pure K) (drops result value input).symm

/-- The value an arm binds, put beside every environment a law draws. -/
noncomputable def beside {C : Ty} (value : (space C).Carrier) :
    Hom (environment Γ) (SFinite.object (environment (C :: Γ))) :=
  Hom.comp (SFinite.unit _) (Space.pair (Hom.constant (environment Γ) (space C) value)
    (Hom.identity (environment Γ)))

/-- One arm's square, read at the construct. The arm's entry is the construct's
entry with the arm's value beside it; the source runs the arm at that value;
the residual runs the residual arm and drops through `drop`, and the arm's exit
is the construct's after `drop` where the arm keeps. -/
theorem commutes_arm {C : Ty} {Y : Space.{0, 0} SFinite.realSource}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {source : Hom (environment Γ) (SFinite.object K)}
    {arm : Hom (environment (C :: Γ)) (SFinite.object K)}
    {armEntry : Hom (environment (C :: Δ)) (SFinite.object (environment (C :: Γ)))}
    {residual : Hom (environment Δ) (SFinite.object Y)}
    {armResidual : Hom (environment (C :: Δ)) (SFinite.object (environment (B :: C :: Δ)))}
    {drop : Hom (environment (B :: C :: Δ)) Y}
    {exit : Hom Y (SFinite.object K)}
    {armExit : Hom (environment (B :: C :: Δ)) (SFinite.object K)}
    {armKeeps : (environment (B :: C :: Δ)).Carrier → Prop}
    (point : (environment Δ).Carrier) (value : (space C).Carrier)
    (sourceAt : SFinite.bind (entry point) source =
      SFinite.bind (entry point) (Hom.comp arm (Space.pair
        (Hom.constant (environment Γ) (space C) value) (Hom.identity (environment Γ)))))
    (entryAt : armEntry (value, point) = SFinite.bind (entry point) (beside value))
    (square : Commutes armEntry arm armResidual armExit (value, point))
    (concentrated : SFinite.Concentrated (armResidual (value, point)) armKeeps)
    (exitAt : ∀ inner, armKeeps inner → armExit inner = exit (drop inner))
    (residualAt : residual point =
      SFinite.bind (armResidual (value, point)) (Hom.comp (SFinite.unit _) drop)) :
    Commutes entry source residual exit point := by
  unfold Commutes at square ⊢
  rw [sourceAt, residualAt, SFinite.bind_assoc]
  refine Eq.trans ?_ (Eq.trans square ?_)
  · rw [entryAt, SFinite.bind_assoc]
    exact SFinite.bind_congr rfl fun input => (SFinite.pure_bind _ arm).symm
  · refine Eq.trans (concentrated armExit (Hom.comp exit drop) exitAt) ?_
    exact SFinite.bind_congr rfl fun inner => (SFinite.pure_bind _ exit).symm

/-- **Branch.** Source and residual split on values that agree under the entry
frame. Each arm is judged where the residual's scrutinee takes it, entered by
the split's entry with the arm's value beside it. The arms keep what the split
keeps, and their exits drop the residual arm's binder where they keep. -/
theorem Marg.cases {P : (environment Δ).Carrier → Prop}
    {entry : Hom (environment Δ) (SFinite.object (environment Γ))}
    {v : Val Γ (.sum L L')} {w : Val Δ (.sum L L')}
    {M₁ : Code (L :: Γ) g A} {M₂ : Code (L' :: Γ) g A}
    {R₁ : Code (L :: Δ) h B} {R₂ : Code (L' :: Δ) h B}
    {keep : Hom (environment (A :: Γ)) K} {keep₁ : Hom (environment (A :: L :: Γ)) K}
    {keep₂ : Hom (environment (A :: L' :: Γ)) K}
    {entry₁ : Hom (environment (L :: Δ)) (SFinite.object (environment (L :: Γ)))}
    {entry₂ : Hom (environment (L' :: Δ)) (SFinite.object (environment (L' :: Γ)))}
    {exit : Hom (environment (B :: Δ)) (SFinite.object K)}
    {exit₁ : Hom (environment (B :: L :: Δ)) (SFinite.object K)}
    {exit₂ : Hom (environment (B :: L' :: Δ)) (SFinite.object K)}
    {Q : (environment (B :: Δ)).Carrier → Prop}
    {Q₁ : (environment (B :: L :: Δ)).Carrier → Prop}
    {Q₂ : (environment (B :: L' :: Δ)).Carrier → Prop}
    (vSafe : Safe v Measure.Set.univ) (wSafe : Safe w Measure.Set.univ)
    (first : Marg (fun (point : (environment (L :: Δ)).Carrier) => P point.2 ∧ Safe.Meaning.meaning w wSafe point.2 = Sum.inl point.1)
      entry₁ M₁ keep₁ R₁ exit₁ Q₁)
    (second : Marg (fun (point : (environment (L' :: Δ)).Carrier) => P point.2 ∧ Safe.Meaning.meaning w wSafe point.2 = Sum.inr point.1)
      entry₂ M₂ keep₂ R₂ exit₂ Q₂)
    (reads : Shares P entry (Safe.Meaning.meaning v vSafe) (Safe.Meaning.meaning w wSafe))
    (firstEntry : ∀ value residual, P residual →
      Safe.Meaning.meaning w wSafe residual = Sum.inl value →
        entry₁ (value, residual) = SFinite.bind (entry residual) (beside value))
    (secondEntry : ∀ value residual, P residual →
      Safe.Meaning.meaning w wSafe residual = Sum.inr value →
        entry₂ (value, residual) = SFinite.bind (entry residual) (beside value))
    (firstDrops : ∀ result value input, keep₁ (result, value, input) = keep (result, input))
    (secondDrops : ∀ result value input, keep₂ (result, value, input) = keep (result, input))
    (firstExit : ∀ point, Q₁ point → exit₁ point = exit (dropMiddle point))
    (secondExit : ∀ point, Q₂ point → exit₂ point = exit (dropMiddle point))
    (firstKeeps : ∀ point, Q₁ point → Q (dropMiddle point))
    (secondKeeps : ∀ point, Q₂ point → Q (dropMiddle point)) :
    Marg P entry (Phrase.sumCases v M₁ M₂) keep (Phrase.sumCases w R₁ R₂) exit Q := by
  have sourceSafe : Safe (Phrase.sumCases v M₁ M₂) Measure.Set.univ :=
    Safe.sumCases vSafe (Safe.safe_restrict M₁ (fun _ _ => trivial) first.sourceSafe)
      (Safe.safe_restrict M₂ (fun _ _ => trivial) second.sourceSafe)
  have residualSafe : Safe (Phrase.sumCases w R₁ R₂) Measure.Set.univ :=
    Safe.sumCases wSafe (Safe.safe_restrict R₁ (fun _ _ => trivial) first.residualSafe)
      (Safe.safe_restrict R₂ (fun _ _ => trivial) second.residualSafe)
  have residualFirst : ∀ residual value, Safe.Meaning.meaning w wSafe residual = Sum.inl value →
      keepAll (Phrase.sumCases w R₁ R₂) residualSafe residual =
        SFinite.bind (keepAll R₁ first.residualSafe (value, residual))
          (Hom.comp (SFinite.unit _) dropMiddle) := fun residual value takes =>
    (kept_sumCases_inl residualSafe wSafe first.residualSafe second.residualSafe
      (Hom.identity _) dropMiddle (fun _ _ _ => rfl) residual value takes).trans
      (kept_comp R₁ first.residualSafe (Hom.identity _) dropMiddle (value, residual))
  have residualSecond : ∀ residual value, Safe.Meaning.meaning w wSafe residual = Sum.inr value →
      keepAll (Phrase.sumCases w R₁ R₂) residualSafe residual =
        SFinite.bind (keepAll R₂ second.residualSafe (value, residual))
          (Hom.comp (SFinite.unit _) dropMiddle) := fun residual value takes =>
    (kept_sumCases_inr residualSafe wSafe first.residualSafe second.residualSafe
      (Hom.identity _) dropMiddle (fun _ _ _ => rfl) residual value takes).trans
      (kept_comp R₂ second.residualSafe (Hom.identity _) dropMiddle (value, residual))
  refine ⟨sourceSafe, residualSafe, fun residual holds => ?_, fun residual holds => ?_⟩
  · cases takes : Safe.Meaning.meaning w wSafe residual with
    | inl value =>
        exact commutes_arm (arm := kept M₁ first.sourceSafe keep₁) residual value
          (reads residual holds _ _ fun input same =>
            kept_sumCases_inl sourceSafe vSafe first.sourceSafe second.sourceSafe keep keep₁
              firstDrops input value (same.trans takes))
          (firstEntry value residual holds takes)
          (first.commutes (value, residual) ⟨holds, takes⟩)
          (first.keepsAll (value, residual) ⟨holds, takes⟩) firstExit
          (residualFirst residual value takes)
    | inr value =>
        exact commutes_arm (arm := kept M₂ second.sourceSafe keep₂) residual value
          (reads residual holds _ _ fun input same =>
            kept_sumCases_inr sourceSafe vSafe first.sourceSafe second.sourceSafe keep keep₂
              secondDrops input value (same.trans takes))
          (secondEntry value residual holds takes)
          (second.commutes (value, residual) ⟨holds, takes⟩)
          (second.keepsAll (value, residual) ⟨holds, takes⟩) secondExit
          (residualSecond residual value takes)
  · rw [law_sumCases residualSafe wSafe first.residualSafe second.residualSafe]
    cases takes : Safe.Meaning.meaning w wSafe residual with
    | inl value =>
        exact RePPL.Ch.Meaning.Square.concentrated_mono (first.keeps (value, residual) ⟨holds, takes⟩)
          fun result here => firstKeeps (result, value, residual) here
    | inr value =>
        exact RePPL.Ch.Meaning.Square.concentrated_mono (second.keeps (value, residual) ⟨holds, takes⟩)
          fun result here => secondKeeps (result, value, residual) here


end RePPL.Inference.Marginal
