module

public import RePPL.Inference.Marginal.Frame.Call

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Reading

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Call (call₁ call₂ call₃ call₂_second call₃_second call₃_third)
open RePPL.Ch.Syntax.Binding.Append (inFront)
open RePPL.Ch.Meaning.Space.Append (lookup_inFront frontOf_joinOf)

variable {Γ Δ : Ctx} {A₁ A₂ A₃ : Ty}

theorem meaning_congr {judgment : Judgment} {left right : Phrase Γ judgment} (same : left = right)
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    Safe.Meaning.meaning left leftSafe input = Safe.Meaning.meaning right rightSafe input := by
  subst same
  rfl

theorem safe_congr {judgment : Judgment} {left right : Phrase Γ judgment} (same : left = right)
    (rightSafe : Safe right Measure.Set.univ) : Safe left Measure.Set.univ :=
  (congrArg (fun phrase => Safe phrase Measure.Set.univ) same).mpr rightSafe

theorem images₁ {a₁ : Val Γ A₁} (safe₁ : Safe a₁ Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [A₁] ty), Safe (call₁ a₁ boundVar) Measure.Set.univ
  | _, .head => safe₁

theorem images₂ {a₁ : Val Γ A₁} {a₂ : Val Γ A₂} (safe₁ : Safe a₁ Measure.Set.univ)
    (safe₂ : Safe a₂ Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [A₂, A₁] ty), Safe (call₂ a₁ a₂ boundVar) Measure.Set.univ
  | _, .head => safe₂
  | _, .tail .head => safe_congr (call₂_second a₁ a₂) safe₁

theorem images₃ {a₁ : Val Γ A₁} {a₂ : Val Γ A₂} {a₃ : Val Γ A₃} (safe₁ : Safe a₁ Measure.Set.univ)
    (safe₂ : Safe a₂ Measure.Set.univ) (safe₃ : Safe a₃ Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [A₃, A₂, A₁] ty), Safe (call₃ a₁ a₂ a₃ boundVar) Measure.Set.univ
  | _, .head => safe₃
  | _, .tail .head => safe_congr (call₃_second a₁ a₂ a₃) safe₂
  | _, .tail (.tail .head) => safe_congr (call₃_third a₁ a₂ a₃) safe₁

theorem meaning_call₁ {judgment : Judgment} (phrase : Phrase [A₁] judgment)
    (phraseSafe : Safe phrase Measure.Set.univ) {a₁ : Val Γ A₁} (safe₁ : Safe a₁ Measure.Set.univ)
    (safe : Safe (phrase.subst (call₁ a₁)) Measure.Set.univ) (input : (environment Γ).Carrier) :
    Safe.Meaning.meaning (phrase.subst (call₁ a₁)) safe input =
      Safe.Meaning.meaning phrase phraseSafe (Safe.Meaning.meaning a₁ safe₁ input, ()) :=
  Safe.Meaning.subst_at phrase phraseSafe (call₁ a₁) (images₁ safe₁) safe input _ fun
    | .head => rfl

theorem meaning_call₂ {judgment : Judgment} (phrase : Phrase [A₂, A₁] judgment)
    (phraseSafe : Safe phrase Measure.Set.univ) {a₁ : Val Γ A₁} {a₂ : Val Γ A₂}
    (safe₁ : Safe a₁ Measure.Set.univ) (safe₂ : Safe a₂ Measure.Set.univ)
    (safe : Safe (phrase.subst (call₂ a₁ a₂)) Measure.Set.univ) (input : (environment Γ).Carrier) :
    Safe.Meaning.meaning (phrase.subst (call₂ a₁ a₂)) safe input =
      Safe.Meaning.meaning phrase phraseSafe
        (Safe.Meaning.meaning a₂ safe₂ input, Safe.Meaning.meaning a₁ safe₁ input, ()) :=
  Safe.Meaning.subst_at phrase phraseSafe (call₂ a₁ a₂) (images₂ safe₁ safe₂) safe input _ fun
    | .head => rfl
    | .tail .head => meaning_congr (call₂_second a₁ a₂) _ safe₁ input

theorem meaning_call₃ {judgment : Judgment} (phrase : Phrase [A₃, A₂, A₁] judgment)
    (phraseSafe : Safe phrase Measure.Set.univ) {a₁ : Val Γ A₁} {a₂ : Val Γ A₂} {a₃ : Val Γ A₃}
    (safe₁ : Safe a₁ Measure.Set.univ) (safe₂ : Safe a₂ Measure.Set.univ)
    (safe₃ : Safe a₃ Measure.Set.univ)
    (safe : Safe (phrase.subst (call₃ a₁ a₂ a₃)) Measure.Set.univ) (input : (environment Γ).Carrier) :
    Safe.Meaning.meaning (phrase.subst (call₃ a₁ a₂ a₃)) safe input =
      Safe.Meaning.meaning phrase phraseSafe
        (Safe.Meaning.meaning a₃ safe₃ input, Safe.Meaning.meaning a₂ safe₂ input,
          Safe.Meaning.meaning a₁ safe₁ input, ()) :=
  Safe.Meaning.subst_at phrase phraseSafe (call₃ a₁ a₂ a₃) (images₃ safe₁ safe₂ safe₃) safe input _ fun
    | .head => rfl
    | .tail .head => meaning_congr (call₃_second a₁ a₂ a₃) _ safe₂ input
    | .tail (.tail .head) => meaning_congr (call₃_third a₁ a₂ a₃) _ safe₁ input

theorem val_pair_meaning {A B : Ty} (first : Val Γ A) (second : Val Γ B)
    (safe : Safe (Val.pair first second) Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) (input : (environment Γ).Carrier) :
    Safe.Meaning.meaning (Val.pair first second) safe input =
      (Safe.Meaning.meaning first firstSafe input, Safe.Meaning.meaning second secondSafe input) :=
  Safe.Rules.pair_apply first second safe firstSafe secondSafe input

theorem val_mul_meaning {d e r : Domain} (row : Domain.mulRow d e = some r) (left : Val Γ (.real d))
    (right : Val Γ (.real e)) (safe : Safe (Val.mul row left right) Measure.Set.univ)
    (leftSafe : Safe left Measure.Set.univ) (rightSafe : Safe right Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    Safe.Meaning.meaning (Val.mul row left right) safe input =
      Space.Operations.binaryValue (BinaryOp.mul row)
        (Safe.Meaning.meaning left leftSafe input, Safe.Meaning.meaning right rightSafe input) :=
  Safe.Values.binary_apply (.mul row) left right safe leftSafe rightSafe input

theorem val_var_meaning {ty : Ty} (boundVar : Var Γ ty) (safe : Safe (Val.var boundVar) Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    Safe.Meaning.meaning (Val.var boundVar) safe input = Space.Types.lookup boundVar input :=
  Safe.Values.var_apply boundVar safe input

theorem law_of_meaning {Γ' : Ctx} {g : Grade} {A : Ty} {M : Code Γ g A} {N : Code Γ' g A}
    {safe : Safe M Measure.Set.univ} {safe' : Safe N Measure.Set.univ}
    {input : (environment Γ).Carrier} {input' : (environment Γ').Carrier}
    (same : Safe.Meaning.meaning M safe input = Safe.Meaning.meaning N safe' input') :
    law M safe input = law N safe' input' :=
  congrArg (Space.Monad.Laws.embed g (space A)) same

theorem val_widen_meaning {d e : Domain} (le : d ≤ e) (value : Val Γ (.real d))
    (safe : Safe (Val.widen le value) Measure.Set.univ) (valueSafe : Safe value Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    Safe.Meaning.meaning (Val.widen le value) safe input =
      Space.Operations.unaryValue (UnaryOp.widen le) (Safe.Meaning.meaning value valueSafe input) :=
  Safe.Values.unary_apply (.widen le) value safe valueSafe input

end RePPL.Inference.Marginal.Frame.Reading
