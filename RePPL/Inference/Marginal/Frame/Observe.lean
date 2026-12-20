module

public import RePPL.Inference.Marginal.Frame.CallFacts
public import RePPL.Ch.Meaning.Rewrite.Spine

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Probability

variable {Γ Δ : Ctx} {stat : Ty}

theorem ScoresAt.rewrite {b : Frame Δ Γ} {V obs : Ty} {weight : Val Γ (.real .nonneg)}
    {reading target : Val (b.latents ++ Δ) V} {likelihood : Val [V, obs] (.real .nonneg)}
    {observation : Val (b.latents ++ Δ) obs}
    (fact : ScoresAt b weight reading likelihood observation)
    (same : Rewrite.LawRefines reading target) :
    ScoresAt b weight target likelihood observation where
  weightSafe := fact.weightSafe
  readingSafe safe := (same.meaning (fact.readingSafe safe)).choose
  likelihoodSafe := fact.likelihoodSafe
  observationSafe := fact.observationSafe
  scores safe residual latent := by
    rw [(same.meaning (fact.readingSafe safe)).choose_spec]
    exact fact.scores safe residual latent

open Call CallFacts in
theorem ScoresAt.renamedCall {V obs : Ty} {Θ : Ctx} {b : Frame Δ Γ}
    (family : CellFamily stat V obs) {value : Val Θ V} {observation : Val Θ obs}
    {map : Renaming Θ Γ}
    (valueSafe : Safe value Measure.Set.univ := by safe)
    (observationSafe : Safe observation Measure.Set.univ := by safe) :
    ScoresAt b ((family.likelihood.subst (call₂ observation value)).rename map)
      ((value.rename map).subst b.reads.subst).project
      family.likelihood ((observation.rename map).subst b.reads.subst) := by
  unfold call₂
  rw [Phrase.rename_subst, ← Assignment.substitution_rename,
    Assignment.rename_cons, Assignment.rename_cons, Assignment.rename_nil]
  exact (scores_call₂_reads family (Safe.rename _ _ valueSafe)
    (Safe.rename _ _ observationSafe)).rewrite (Rewrite.Spine.project_lawRefines _)

end RePPL.Inference.Marginal.Frame
