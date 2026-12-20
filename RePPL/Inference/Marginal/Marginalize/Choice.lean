module
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Inference.Marginal.Distributions.Categorical.Frame
import RePPL.Inference.Marginal.Marginalize.Facts
public meta import RePPL.Inference.Marginal.Marginalize.Facts

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize.Choice

open RePPL.Inference.Marginal.Marginalize

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Binding.Append (inFront inBack)
open RePPL.Inference.Marginal.Distributions.Categorical (choice choiceLikelihood choiceLikelihood_safe Table choice_absorbs)
open RePPL.Inference.Marginal.Frame.CallFacts (draws_call₁ scores_call₂)
open RePPL.Distributions.Categorical.Runtime.Code (pick Weights)

open RePPL.Inference.Marginal.Frame.Call (call₁ call₂)
open RePPL.Inference.Marginal.Distributions.Categorical.Frame

variable {Γ Δ : Ctx} {V : Ty}

/-- Defers a discrete categorical draw `pick weights` into a symbolic belief
state over category weights, so downstream observations can be enumerated
analytically instead of sampled.

Requires `weights` to translate through the active frame `b` without reading
any unforced latent cell, and registers the draw under `choice.toDrawFamily`. -/
theorem pick_draws {b : Frame Δ Γ} {weights : Val Γ Weights} {weights' : Val Δ Weights}
    (reads : b.translate weights = some weights')
    (weightsSafe : Safe weights Measure.Set.univ := by safe)
    (weightsSafe' : Safe weights' Measure.Set.univ := by safe) :
    DrawsAs b (pick.subst (call₁ weights)) choice.toDrawFamily weights' (.var .head) :=
  draws_call₁ (D := choice.toDrawFamily) reads weightsSafe weightsSafe'

/-- When the frame can translate the likelihood table, scoring a categorical
choice reads the translated table at the position given by the frame. -/
theorem choiceLikelihood_scores {b : Frame Δ Γ} {table : Val Γ Table}
    {position : Val Γ .nat} {table' : Val Δ Table}
    (reads : b.translate table = some table')
    (positionSafe : Safe position Measure.Set.univ := by safe)
    (tableSafe : Safe table Measure.Set.univ := by safe)
    (tableSafe' : Safe table' Measure.Set.univ := by safe) :
    ScoresAt b (choiceLikelihood.subst (call₂ table position)) (position.subst b.reads.subst)
      choice.likelihood (table'.rename (inBack b.latents)) :=
  scores_call₂ choice reads positionSafe tableSafe tableSafe'

attribute [frame_fact named] pick_draws
attribute [frame_fact] choiceLikelihood_scores scores_choice choice_absorbs

end RePPL.Inference.Marginal.Marginalize.Choice
