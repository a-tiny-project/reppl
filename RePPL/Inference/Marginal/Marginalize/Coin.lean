module
import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Inference.Marginal.Frame.CallFacts
public import RePPL.Inference.Marginal.Distributions.BetaBernoulli
import RePPL.Inference.Marginal.Marginalize.Facts
public meta import RePPL.Inference.Marginal.Marginalize.Facts

@[expose] public section

set_option autoImplicit false

/-! # The coin family at a frame

The coin family registers its cell and nothing else. A draw `beta a b` is
`CallFacts.draws_call₂` at `coinCell`, whose draw is `beta` at the two shapes.
The flip weight `if flip then toNNReal x else toNNReal (1 - toReal x)` is the
coin cell's likelihood code at the cell and the flip, so `CallFacts.scores_subst`
reads it with the source's own phrase unified against the substitution. The
cell absorbs its likelihood by `Inference.Marginal.Distributions.BetaBernoulli.coinCell_absorbs`. The family's own
wrappers, `coinDraw shapes` and `coinLikelihood flip x`, are its draw and
likelihood called by name: `CallFacts.draws_call₁` and `CallFacts.scores_call₂`.
-/

namespace RePPL.Inference.Marginal.Marginalize.Coin

open RePPL.Inference.Marginal.Marginalize

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Meaning
open Probability
open RePPL.Inference.Marginal.Distributions.BetaBernoulli (coinCell coinCell_absorbs coinDraw coinLikelihood Shapes)
open RePPL.Inference.Marginal.Frame.Call (call₁ call₂)
open RePPL.Inference.Marginal.Frame.CallFacts (draws_call₁ draws_call₂ scores_subst scores_call₂)
open RePPL.Distributions.Beta.Code (beta)
open RePPL.Distributions.Beta.Law (beta_safe)
open RePPL.Ch.Syntax.Binding.Append (inBack)

attribute [safe_rule] beta_safe

variable {Γ Δ : Ctx}

/-- Defers a `beta a b` coin-bias draw into a symbolic Beta-Bernoulli belief
state `(a, b)`, so subsequent coin-flip observations update the Beta shape
parameters analytically instead of sampling the bias.

Requires both positive shape parameters `first` and `second` to translate
through the active frame `b`. -/
theorem beta_draws {b : Frame Δ Γ} {first second : Val Γ (.real .positive)}
    {first' second' : Val Δ (.real .positive)}
    (readsFirst : b.translate first = some first')
    (readsSecond : b.translate second = some second')
    (firstSafe : Safe first Measure.Set.univ := by safe)
    (secondSafe : Safe second Measure.Set.univ := by safe)
    (firstSafe' : Safe first' Measure.Set.univ := by safe)
    (secondSafe' : Safe second' Measure.Set.univ := by safe) :
    DrawsAs b (beta.subst (call₂ first second)) coinCell.toDrawFamily (.pair first' second') (.var .head) :=
  draws_call₂ (D := coinCell.toDrawFamily) rfl beta_safe readsFirst readsSecond
    firstSafe secondSafe firstSafe' secondSafe'

/-- Defers a `coinDraw shapes` Beta prior draw into a symbolic Beta-Bernoulli
belief state so downstream flip likelihoods can be collapsed analytically.

Requires the shape pair `shapes` to translate through the active frame `b`. -/
theorem coinDraw_draws {b : Frame Δ Γ} {shapes : Val Γ Shapes} {shapes' : Val Δ Shapes}
    (reads : b.translate shapes = some shapes')
    (shapesSafe : Safe shapes Measure.Set.univ := by safe)
    (shapesSafe' : Safe shapes' Measure.Set.univ := by safe) :
    DrawsAs b (coinDraw.subst (call₁ shapes)) coinCell.toDrawFamily shapes' (.var .head) :=
  draws_call₁ (D := coinCell.toDrawFamily) reads shapesSafe shapesSafe'

/-- Recognizes a Bernoulli coin-flip likelihood `coinLikelihood heads bias`
against a deferred Beta bias so the marginalizer can absorb the observation in
closed form.

Requires the observed Boolean outcome `heads` to translate through the active
frame `b` while `bias` reads the deferred Beta-Bernoulli cell. -/
theorem coinLikelihood_scores {b : Frame Δ Γ} {heads : Val Γ .bool} {bias : Val Γ (.real .unitInterval)}
    {heads' : Val Δ .bool} (readsHeads : b.translate heads = some heads')
    (biasSafe : Safe bias Measure.Set.univ := by safe)
    (headsSafe : Safe heads Measure.Set.univ := by safe)
    (headsSafe' : Safe heads' Measure.Set.univ := by safe) :
    ScoresAt b (coinLikelihood.subst (call₂ heads bias)) (bias.subst b.reads.subst)
      coinCell.likelihood (heads'.rename (inBack b.latents)) :=
  scores_call₂ coinCell readsHeads biasSafe headsSafe headsSafe'

/-- Recognizes an inline Bernoulli likelihood written as
`if heads then bias else 1 - bias` against a deferred Beta bias, enabling exact
Beta-Bernoulli conjugate absorption without wrapping it in `coinLikelihood`.

Requires the observed Boolean `heads` to translate through the active frame `b`. -/
theorem coinIte_scores {b : Frame Δ Γ} {heads : Val Γ .bool} {bias : Val Γ (.real .unitInterval)}
    {heads' : Val Δ .bool} (readsHeads : b.translate heads = some heads')
    (biasSafe : Safe bias Measure.Set.univ := by safe)
    (headsSafe : Safe heads Measure.Set.univ := by safe)
    (headsSafe' : Safe heads' Measure.Set.univ := by safe) :
    ScoresAt b (ch% if heads then toNNReal (toReal bias) else toNNReal (1 - toReal bias))
      (bias.subst b.reads.subst) coinCell.likelihood (heads'.rename (inBack b.latents)) :=
  scores_subst coinCell readsHeads biasSafe headsSafe headsSafe'

attribute [frame_fact] beta_draws coinDraw_draws coinLikelihood_scores coinIte_scores coinCell_absorbs

end RePPL.Inference.Marginal.Marginalize.Coin
