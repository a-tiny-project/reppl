module
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Inference.Marginal.Frame
public import RePPL.Ch.Surface.Core

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Call

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Δ Θ : Ctx} {A A₁ A₂ A₃ : Ty} {g : Grade} {j : Judgment}

noncomputable def tabulate : (Θ : Ctx) → (∀ {ty : Ty}, Var Θ ty → (space ty).Carrier) →
    (environment Θ).Carrier
  | [], _ => ()
  | _ :: Θ, values => (values .head, tabulate Θ fun boundVar => values (.tail boundVar))

theorem lookup_tabulate : {Θ : Ctx} → (values : ∀ {ty : Ty}, Var Θ ty → (space ty).Carrier) →
    ∀ {ty : Ty} (boundVar : Var Θ ty), Space.Types.lookup boundVar (tabulate Θ values) = values boundVar
  | _ :: _, _, _, .head => rfl
  | _ :: _, values, _, .tail boundVar => lookup_tabulate (fun boundVar => values (.tail boundVar)) boundVar

inductive ArgsRead (read : (ty : Ty) → Val Γ ty → Option (Val Δ ty)) :
    {Θ : Ctx} → Substitution Θ Γ → Substitution Θ Δ → Prop
  | nil : ArgsRead read Assignment.nil.substitution Assignment.nil.substitution
  | cons {Θ : Ctx} {T : Ty} {a : Val Γ T} {a' : Val Δ T}
      {rest : Assignment Γ Θ} {rest' : Assignment Δ Θ}
      (reads : read T a = some a') (more : ArgsRead read rest.substitution rest'.substitution) :
      ArgsRead read (Assignment.cons a rest).substitution (Assignment.cons a' rest').substitution

theorem ArgsRead.at {read : (ty : Ty) → Val Γ ty → Option (Val Δ ty)} {σ : Substitution Θ Γ}
    {σ' : Substitution Θ Δ} (reads : ArgsRead read σ σ') {ty : Ty} (boundVar : Var Θ ty) :
    read ty (σ boundVar) = some (σ' boundVar) := by
  refine ArgsRead.rec
    (motive := fun {Θ} σ σ' _ => ∀ {ty : Ty} (boundVar : Var Θ ty), read ty (σ boundVar) = some (σ' boundVar))
    (fun boundVar => nomatch boundVar) (fun reads _ more _ boundVar => ?_) reads boundVar
  cases boundVar with
  | head => exact reads
  | tail boundVar => exact more boundVar

theorem ignores_call (callee : Phrase Θ j) {σ : Substitution Θ Γ} {σ' : Substitution Θ Δ}
    {reading : PartialRenaming Γ Δ}
    (reads : ∀ {ty : Ty} (boundVar : Var Θ ty),
      PartialRenaming.renameOption (σ boundVar) reading = some (σ' boundVar)) :
    PartialRenaming.renameOption (callee.subst σ) reading = some (callee.subst σ') := by
  rw [PartialRenaming.renameOption_subst callee (fun {_} boundVar => some boundVar) reading σ σ'
    (fun boundVar => reads boundVar), PartialRenaming.renameOption_identity]
  rfl

theorem ignores_args (callee : Phrase Θ j) {σ : Substitution Θ Γ} {σ' : Substitution Θ Δ}
    {reading : PartialRenaming Γ Δ}
    (reads : ArgsRead (fun _ value => PartialRenaming.renameOption value reading) σ σ') :
    PartialRenaming.renameOption (callee.subst σ) reading = some (callee.subst σ') :=
  ignores_call callee fun boundVar => reads.at boundVar

theorem ignores_lam {T U : Ty} {body : Val (T :: Γ) U} {body' : Val (T :: Δ) U}
    {reading : PartialRenaming Γ Δ}
    (reads : PartialRenaming.renameOption body reading.lift = some body') :
    PartialRenaming.renameOption (.lam body) reading = some (.lam body') := by
  simp only [PartialRenaming.renameOption, reads]
  rfl

theorem ignores_two (callee : Phrase [A₁, A₂] j) {a₁ : Val Γ A₁} {a₂ : Val Γ A₂}
    {a₁' : Val Δ A₁} {a₂' : Val Δ A₂} {reading : PartialRenaming Γ Δ}
    (reads₁ : PartialRenaming.renameOption a₁ reading = some a₁')
    (reads₂ : PartialRenaming.renameOption a₂ reading = some a₂') :
    PartialRenaming.renameOption (callee.subst (Frame.two a₁ a₂)) reading =
      some (callee.subst (Frame.two a₁' a₂')) :=
  ignores_call callee fun
    | .head => reads₁
    | .tail .head => reads₂

theorem ignores_rename_two {Γ' : Ctx} (callee : Phrase [A₁, A₂] j) {ρ : Renaming Γ' Γ}
    {a₁ : Val Γ' A₁} {a₂ : Val Γ' A₂} {a₁' : Val Δ A₁} {a₂' : Val Δ A₂}
    {reading : PartialRenaming Γ Δ}
    (reads₁ : PartialRenaming.renameOption (a₁.rename ρ) reading = some a₁')
    (reads₂ : PartialRenaming.renameOption (a₂.rename ρ) reading = some a₂') :
    PartialRenaming.renameOption ((callee.subst (Frame.two a₁ a₂)).rename ρ) reading =
      some (callee.subst (Frame.two a₁' a₂')) := by
  have renamed : (callee.subst (Frame.two a₁ a₂)).rename ρ =
      callee.subst (Frame.two (a₁.rename ρ) (a₂.rename ρ)) := by
    rw [Phrase.rename_subst]
    congr 1
    funext ty boundVar
    cases boundVar with
    | head => rfl
    | tail inner =>
        cases inner with
        | head => rfl
        | tail empty => cases empty
  rw [renamed]
  exact ignores_two callee reads₁ reads₂

theorem ignores_subst_two {Γ' : Ctx} (callee : Phrase [A₁, A₂] j) {σ : Substitution Γ' Γ}
    {a₁ : Val Γ' A₁} {a₂ : Val Γ' A₂} {a₁' : Val Δ A₁} {a₂' : Val Δ A₂}
    {reading : PartialRenaming Γ Δ}
    (reads₁ : PartialRenaming.renameOption (a₁.subst σ) reading = some a₁')
    (reads₂ : PartialRenaming.renameOption (a₂.subst σ) reading = some a₂') :
    PartialRenaming.renameOption ((callee.subst (Frame.two a₁ a₂)).subst σ) reading =
      some (callee.subst (Frame.two a₁' a₂')) := by
  have composed : (callee.subst (Frame.two a₁ a₂)).subst σ =
      callee.subst (Frame.two (a₁.subst σ) (a₂.subst σ)) := by
    rw [Phrase.subst_comp]
    congr 1
    funext ty boundVar
    cases boundVar with
    | head => rfl
    | tail inner =>
        cases inner with
        | head => rfl
        | tail empty => cases empty
  rw [composed]
  exact ignores_two callee reads₁ reads₂

theorem translate_args (b : Frame Δ Γ) (callee : Phrase Θ j) {σ : Substitution Θ Γ}
    {σ' : Substitution Θ Δ} (reads : ArgsRead (fun _ value => b.translate value) σ σ') :
    b.translate (callee.subst σ) = some (callee.subst σ') := by
  show PartialRenaming.renameOption ((callee.subst σ).subst b.reads.subst) _ = _
  rw [Phrase.subst_comp]
  exact ignores_call callee fun boundVar => reads.at boundVar

theorem translate_under {j' : Judgment} {b : Frame Δ Γ} {K : Phrase Γ j → Phrase Γ j'}
    {K' : Phrase Δ j → Phrase Δ j'} {inner : Phrase Γ j} {inner' : Phrase Δ j}
    (under : ∀ phrase, b.translate (K phrase) = (b.translate phrase).map K')
    (reads : b.translate inner = some inner') : b.translate (K inner) = some (K' inner') := by
  rw [under, reads]
  rfl

abbrev call₁ (a : Val Γ A₁) : Substitution [A₁] Γ :=
  (Assignment.cons a Assignment.nil).substitution

abbrev call₂ (a₁ : Val Γ A₁) (a₂ : Val Γ A₂) : Substitution [A₂, A₁] Γ :=
  (Assignment.cons a₂ (Assignment.cons a₁ Assignment.nil)).substitution

abbrev call₃ (a₁ : Val Γ A₁) (a₂ : Val Γ A₂) (a₃ : Val Γ A₃) : Substitution [A₃, A₂, A₁] Γ :=
  (Assignment.cons a₃ (Assignment.cons a₂ (Assignment.cons a₁ Assignment.nil))).substitution

theorem call₂_second (a₁ : Val Γ A₁) (a₂ : Val Γ A₂) : call₂ a₁ a₂ (.tail .head) = a₁ := rfl

theorem call₃_second (a₁ : Val Γ A₁) (a₂ : Val Γ A₂) (a₃ : Val Γ A₃) :
    call₃ a₁ a₂ a₃ (.tail .head) = a₂ := rfl

theorem call₃_third (a₁ : Val Γ A₁) (a₂ : Val Γ A₂) (a₃ : Val Γ A₃) :
    call₃ a₁ a₂ a₃ (.tail (.tail .head)) = a₁ := rfl

end RePPL.Inference.Marginal.Frame.Call
