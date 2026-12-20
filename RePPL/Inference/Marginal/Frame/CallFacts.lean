module
public meta import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Inference.Marginal.Frame.Reading
public import RePPL.Inference.Marginal.Frame.Pack
import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.CallFacts

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame (two)
open RePPL.Inference.Marginal.Frame.Call (call₁ call₂ call₂_second tabulate lookup_tabulate)
open RePPL.Inference.Marginal.Frame.Reading
open RePPL.Inference.Marginal.Frame.Pack
open RePPL.Ch.Meaning.Space.Append (joinOf)

variable {Γ Δ Θ : Ctx} {A A₁ A₂ V stat obs : Ty}

theorem draws_call {b : Frame Δ Γ} {callee : Code Θ .prob A} {D : DrawFamily stat A}
    {σ : Substitution Θ Γ} {σ' : Substitution Θ Δ} {place : Val Δ stat}
    (calleeSafe : Safe callee Measure.Set.univ) (placeSafe : Safe place Measure.Set.univ)
    (images : ∀ {ty : Ty} (boundVar : Var Θ ty), Safe (σ boundVar) Measure.Set.univ)
    (images' : ∀ {ty : Ty} (boundVar : Var Θ ty), Safe (σ' boundVar) Measure.Set.univ)
    (reads : ∀ {ty : Ty} (boundVar : Var Θ ty), b.translate (σ boundVar) = some (σ' boundVar))
    (agrees : ∀ residual : (environment Δ).Carrier,
      Safe.Meaning.meaning callee calleeSafe
          (tabulate Θ fun boundVar => Safe.Meaning.meaning (σ' boundVar) (images' boundVar) residual) =
        Safe.Meaning.meaning D.draw D.drawSafe (Safe.Meaning.meaning place placeSafe residual, ())) :
    DrawsAs b (callee.subst σ) D place (.var .head) :=
  DrawsAs.root (Safe.subst _ _ images calleeSafe) placeSafe fun safe residual latent =>
    law_of_meaning ((Safe.Meaning.subst_at callee calleeSafe σ images _ _ _ fun boundVar =>
      (b.meaning_translate (reads boundVar) safe (images boundVar) (images' boundVar) latent
        residual).trans (lookup_tabulate (fun boundVar =>
          Safe.Meaning.meaning (σ' boundVar) (images' boundVar) residual) boundVar).symm).trans
      (agrees residual))

theorem draws_subst {callee : Code Θ .prob A} {D : DrawFamily stat A} {τ : Substitution Θ [stat]}
    {σ' : Substitution Θ Δ} {place : Val Δ stat}
    (calleeSafe : Safe callee Measure.Set.univ) (placeSafe : Safe place Measure.Set.univ)
    (drawn : D.draw = callee.subst τ)
    (imagesτ : ∀ {ty : Ty} (boundVar : Var Θ ty), Safe (τ boundVar) Measure.Set.univ)
    (images' : ∀ {ty : Ty} (boundVar : Var Θ ty), Safe (σ' boundVar) Measure.Set.univ)
    (components : ∀ (residual : (environment Δ).Carrier) {ty : Ty} (boundVar : Var Θ ty),
      Safe.Meaning.meaning (τ boundVar) (imagesτ boundVar) (Safe.Meaning.meaning place placeSafe residual, ()) =
        Safe.Meaning.meaning (σ' boundVar) (images' boundVar) residual)
    (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning callee calleeSafe
        (tabulate Θ fun boundVar => Safe.Meaning.meaning (σ' boundVar) (images' boundVar) residual) =
      Safe.Meaning.meaning D.draw D.drawSafe (Safe.Meaning.meaning place placeSafe residual, ()) :=
  ((Safe.Meaning.subst_at callee calleeSafe τ imagesτ (Safe.subst _ _ imagesτ calleeSafe) _ _ fun boundVar =>
      (components residual boundVar).trans (lookup_tabulate (fun boundVar =>
        Safe.Meaning.meaning (σ' boundVar) (images' boundVar) residual) boundVar).symm).symm).trans
    (meaning_congr drawn.symm _ _ _)

theorem draws_at {b : Frame Δ Γ} {callee : Code Θ .prob A} {D : DrawFamily stat A}
    {statistic : Val Θ stat} {σ : Substitution Θ Γ} {σ' : Substitution Θ Δ}
    (drawn : callee = D.draw.subst (call₁ statistic))
    (statisticSafe : Safe statistic Measure.Set.univ)
    (images : ∀ {ty : Ty} (boundVar : Var Θ ty), Safe (σ boundVar) Measure.Set.univ)
    (images' : ∀ {ty : Ty} (boundVar : Var Θ ty), Safe (σ' boundVar) Measure.Set.univ)
    (reads : ∀ {ty : Ty} (boundVar : Var Θ ty), b.translate (σ boundVar) = some (σ' boundVar)) :
    DrawsAs b (callee.subst σ) D (statistic.subst σ') (.var .head) :=
  have calleeSafe : Safe callee Measure.Set.univ := drawn ▸ Safe.subst _ _ (images₁ statisticSafe) D.drawSafe
  draws_call calleeSafe (Safe.subst _ _ images' statisticSafe) images images' reads fun residual =>
    (meaning_congr drawn _ (Safe.subst _ _ (images₁ statisticSafe) D.drawSafe) _).trans
      ((meaning_call₁ D.draw D.drawSafe statisticSafe _ _).trans
        (congrArg (fun point => Safe.Meaning.meaning D.draw D.drawSafe (point, ()))
          (Safe.Meaning.subst_at statistic statisticSafe σ' images' _ residual _ fun boundVar =>
            (lookup_tabulate (fun boundVar =>
              Safe.Meaning.meaning (σ' boundVar) (images' boundVar) residual) boundVar).symm).symm))

theorem draws_call₁ {b : Frame Δ Γ} {D : DrawFamily stat A} {a : Val Γ stat} {a' : Val Δ stat}
    (reads : b.translate a = some a')
    (safe : Safe a Measure.Set.univ := by safe) (safe' : Safe a' Measure.Set.univ := by safe) :
    DrawsAs b (D.draw.subst (call₁ a)) D a' (.var .head) :=
  draws_call (σ := call₁ a) (σ' := call₁ a') D.drawSafe safe' (fun | .head => safe)
    (fun | .head => safe') (fun | .head => reads) fun _ => rfl

theorem draws_call₂ {b : Frame Δ Γ} {callee : Code [A₂, A₁] .prob A}
    {D : DrawFamily (.product A₁ A₂) A}
    {a₁ : Val Γ A₁} {a₂ : Val Γ A₂} {a₁' : Val Δ A₁} {a₂' : Val Δ A₂}
    (drawn : D.draw = callee.subst (call₂ (Phrase.projectFirst (.var .head)) (Phrase.projectSecond (.var .head))))
    (calleeSafe : Safe callee Measure.Set.univ)
    (reads₁ : b.translate a₁ = some a₁') (reads₂ : b.translate a₂ = some a₂')
    (safe₁ : Safe a₁ Measure.Set.univ := by safe) (safe₂ : Safe a₂ Measure.Set.univ := by safe)
    (safe₁' : Safe a₁' Measure.Set.univ := by safe) (safe₂' : Safe a₂' Measure.Set.univ := by safe) :
    DrawsAs b (callee.subst (call₂ a₁ a₂)) D (.pair a₁' a₂') (.var .head) :=
  draws_call calleeSafe (Safe.pair safe₁' safe₂') (images₂ safe₁ safe₂) (images₂ safe₁' safe₂')
    (fun | .head => reads₂ | .tail .head => by rw [call₂_second, call₂_second]; exact reads₁)
    (draws_subst calleeSafe (Safe.pair safe₁' safe₂') drawn
      (images₂ (Safe.projectFirst (Safe.var _)) (Safe.projectSecond (Safe.var _)))
      (images₂ safe₁' safe₂') fun residual => fun
        | .head => by
            rw [meaning_congr (show call₂ (Phrase.projectFirst (.var .head))
                (Phrase.projectSecond (.var .head)) .head = Phrase.projectSecond (.var .head) from rfl)
                _ (Safe.projectSecond (Safe.var _)),
              meaning_congr (show call₂ a₁' a₂' .head = a₂' from rfl) _ safe₂',
              Safe.Rules.projectSecond_apply _ _ (Safe.var _), val_var_meaning,
              val_pair_meaning _ _ _ safe₁' safe₂']
            rfl
        | .tail .head => by
            rw [meaning_congr (call₂_second _ _) _ (Safe.projectFirst (Safe.var _)),
              meaning_congr (call₂_second a₁' a₂') _ safe₁', Safe.Rules.projectFirst_apply _ _ (Safe.var _),
              val_var_meaning, val_pair_meaning _ _ _ safe₁' safe₂']
            rfl)

theorem draws_at₂ {b : Frame Δ Γ} {callee : Code [A₂, A₁] .prob A} {D : DrawFamily stat A}
    {statistic : Val [A₂, A₁] stat} {a₁ : Val Γ A₁} {a₂ : Val Γ A₂} {a₁' : Val Δ A₁} {a₂' : Val Δ A₂}
    (drawn : callee = D.draw.subst (call₁ statistic))
    (statisticSafe : Safe statistic Measure.Set.univ)
    (reads₁ : b.translate a₁ = some a₁') (reads₂ : b.translate a₂ = some a₂')
    (safe₁ : Safe a₁ Measure.Set.univ := by safe) (safe₂ : Safe a₂ Measure.Set.univ := by safe)
    (safe₁' : Safe a₁' Measure.Set.univ := by safe) (safe₂' : Safe a₂' Measure.Set.univ := by safe) :
    DrawsAs b (callee.subst (call₂ a₁ a₂)) D (statistic.subst (call₂ a₁' a₂')) (.var .head) :=
  draws_at drawn statisticSafe (images₂ safe₁ safe₂) (images₂ safe₁' safe₂')
    (fun | .head => reads₂ | .tail .head => by rw [call₂_second, call₂_second]; exact reads₁)

theorem draws_reads {b : Frame Δ Γ} {D : DrawFamily stat A} {a : Val Γ stat}
    (safe : Safe a Measure.Set.univ := by safe) :
    DrawsAs b (D.draw.subst (call₁ a)) D (residualOf Δ)
      ((a.subst b.reads.subst).subst (splitImages b.latents)) where
  sourceSafe := Safe.subst _ _ (images₁ safe) D.drawSafe
  placeSafe := residualOf_safe Δ
  statisticSafe defined :=
    Safe.subst _ _ (splitImages_safe b.latents) (Safe.subst _ _ (b.reads.allSafe defined.reads) safe)
  draws defined residual latent := by
    have readingSafe := Safe.subst a b.reads.subst (b.reads.allSafe defined.reads) safe
    apply law_of_meaning
    rw [meaning_call₁ D.draw D.drawSafe safe,
      b.meaning_reads a safe readingSafe defined latent residual]
    exact congrArg (fun point => Safe.Meaning.meaning D.draw D.drawSafe (point, ()))
      (Safe.Meaning.subst_at (a.subst b.reads.subst) readingSafe (splitImages b.latents)
        (splitImages_safe b.latents) _ _ (joinOf (Γ₀ := Δ) b.latents (latent, residual))
        (meaning_splitImages residual b.latents latent)).symm

theorem chains_call₂ {θ : Ty} {b : Frame Δ Γ} {kernel : Code [V, θ] .prob A}
    {parameter : Val Γ θ} {parameter' : Val Δ θ} {latent : Val Γ V}
    {index : Var b.latents V}
    (kernelSafe : Safe kernel Measure.Set.univ)
    (readsParameter : b.translate parameter = some parameter')
    (readsLatent : PartialRenaming.renameOption (latent.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (parameterSafe : Safe parameter Measure.Set.univ := by safe)
    (latentSafe : Safe latent Measure.Set.univ := by safe)
    (parameterSafe' : Safe parameter' Measure.Set.univ := by safe) :
    ChainsAs b (kernel.subst (call₂ parameter latent)) index kernel parameter' where
  sourceSafe := Safe.subst _ _ (images₂ parameterSafe latentSafe) kernelSafe
  kernelSafe := kernelSafe
  parameterSafe := parameterSafe'
  chains defined residual point := by
    have readingSafe := Safe.subst latent b.reads.subst (b.reads.allSafe defined.reads) latentSafe
    apply law_of_meaning
    rw [meaning_call₂ kernel kernelSafe parameterSafe latentSafe,
      b.meaning_reads latent latentSafe readingSafe defined point residual,
      reading_lookup readsLatent readingSafe point residual,
      b.meaning_translate readsParameter defined parameterSafe parameterSafe' point residual]

theorem scores_subst {b : Frame Δ Γ} (F : CellFamily stat V obs) {latent : Val Γ V}
    {observation : Val Γ obs} {observation' : Val Δ obs}
    (readsObservation : b.translate observation = some observation')
    (latentSafe : Safe latent Measure.Set.univ := by safe)
    (observationSafe : Safe observation Measure.Set.univ := by safe)
    (observationSafe' : Safe observation' Measure.Set.univ := by safe) :
    ScoresAt b (F.likelihood.subst (two latent observation)) (latent.subst b.reads.subst) F.likelihood
      (observation'.rename (inBack b.latents)) :=
  have images : ∀ {ty : Ty} (boundVar : Var [V, obs] ty),
      Safe (two latent observation boundVar) Measure.Set.univ := fun
    | .head => latentSafe
    | .tail .head => observationSafe
  { weightSafe := Safe.subst _ _ images F.likelihoodSafe
    readingSafe := fun safe => Safe.subst _ _ (b.reads.allSafe safe.reads) latentSafe
    likelihoodSafe := F.likelihoodSafe
    observationSafe := fun _ => Safe.rename _ _ observationSafe'
    scores := fun safe residual point =>
      Safe.Meaning.subst_at F.likelihood F.likelihoodSafe _ images _ _ _ fun
        | .head => b.meaning_reads latent latentSafe _ safe point residual
        | .tail .head => (b.meaning_translate readsObservation safe observationSafe observationSafe'
            point residual).trans (meaning_inBack observation' observationSafe' _ point residual).symm }

theorem call₂_two (observation : Val Γ obs) (latent : Val Γ V) :
    (call₂ observation latent : Substitution [V, obs] Γ) =
      (two latent observation : Substitution [V, obs] Γ) := by
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => cases boundVar with
    | head => exact call₂_second observation latent
    | tail boundVar => cases boundVar

theorem scores_call₂ {b : Frame Δ Γ} (F : CellFamily stat V obs) {latent : Val Γ V}
    {observation : Val Γ obs} {observation' : Val Δ obs}
    (readsObservation : b.translate observation = some observation')
    (latentSafe : Safe latent Measure.Set.univ := by safe)
    (observationSafe : Safe observation Measure.Set.univ := by safe)
    (observationSafe' : Safe observation' Measure.Set.univ := by safe) :
    ScoresAt b (F.likelihood.subst (call₂ observation latent)) (latent.subst b.reads.subst)
      F.likelihood (observation'.rename (inBack b.latents)) := by
  rw [call₂_two]
  exact scores_subst F readsObservation latentSafe observationSafe observationSafe'

theorem scores_call₂_reads {b : Frame Δ Γ} (F : CellFamily stat V obs) {latent : Val Γ V}
    {observation : Val Γ obs}
    (latentSafe : Safe latent Measure.Set.univ := by safe)
    (observationSafe : Safe observation Measure.Set.univ := by safe) :
    ScoresAt b (F.likelihood.subst (call₂ observation latent)) (latent.subst b.reads.subst)
      F.likelihood (observation.subst b.reads.subst) := by
  rw [call₂_two]
  have images : ∀ {ty : Ty} (boundVar : Var [V, obs] ty),
      Safe (two latent observation boundVar) Measure.Set.univ := fun
    | .head => latentSafe
    | .tail .head => observationSafe
  exact
    { weightSafe := Safe.subst _ _ images F.likelihoodSafe
      readingSafe := fun safe => Safe.subst _ _ (b.reads.allSafe safe.reads) latentSafe
      likelihoodSafe := F.likelihoodSafe
      observationSafe := fun safe => Safe.subst _ _ (b.reads.allSafe safe.reads) observationSafe
      scores := fun safe residual point =>
        Safe.Meaning.subst_at F.likelihood F.likelihoodSafe _ images _ _ _ fun
          | .head => b.meaning_reads latent latentSafe _ safe point residual
          | .tail .head => b.meaning_reads observation observationSafe _ safe point residual }

end RePPL.Inference.Marginal.Frame.CallFacts
