module
public meta import RePPL.Inference.Marginal.Marginalize.Facts
import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Inference.Marginal.Frame.CallFacts
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Vector
import RePPL.Inference.Marginal.Marginalize.Facts

@[expose] public section

set_option autoImplicit false

/-! # Linear-Gaussian `List ℝ` and vector `ℝ^[d]` frame facts

Registers `@[safe_rule]` and `@[frame_fact]` theorems for:

* `List ℝ` Gaussian networks (`nodesDraw`, `growDraw`, `newestDraw`,
  `rowLikelihood`, `networkCell_absorbs`, `growChain_flips`,
  `newestChain_flips`);
* first-class `ℝ^[d]` linear-Gaussian priors, transitions, and observations
  (`vecGaussian`, `vecNormal`, `vecGaussianStep`, `vecGaussianObs`,
  `vecCell_absorbs`, `vecStepChain_flips`).
-/

namespace RePPL.Inference.Marginal.Marginalize.GaussianVector

open RePPL.Inference.Marginal.Frame
open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Distributions.GaussianVector
open RePPL.Distributions.GaussianVector.Update (ObservationTy)
open RePPL.Inference.Marginal.Frame.Call (call₁ call₂)
open RePPL.Inference.Marginal.Frame.CallFacts (draws_call₁ draws_at₂ chains_call₂ scores_call₂)
open RePPL.Ch.Syntax.Binding.Append (inBack dropBack)

attribute [safe_rule]
  nodesDraw_safe growDraw_safe newestDraw_safe rowLikelihood_safe
  vecPriorRows_safe vecTransRows_safe vecToList_safe listToVec_safe
  vecGaussian_safe vecNormal_safe vecGaussianObs_safe
  vecRowsWeight_safe vecRowsMove_safe vecGaussianStep_safe
  vecStepExtend_safe vecCondDraw_safe

variable {Γ Δ : Ctx}

/-- Defers a coupled Gaussian belief-network draw `nodesDraw rows` into a
symbolic belief cell, so downstream linear-Gaussian transitions and noisy
observations update the network analytically instead of sampling.

Requires the row table `rows` to translate through the active frame `b`. -/
theorem nodesDraw_draws {b : Frame Δ Γ} {rows : Val Γ Rows} {rows' : Val Δ Rows}
    (reads : b.translate rows = some rows')
    (rowsSafe : Safe rows Measure.Set.univ := by safe)
    (rowsSafe' : Safe rows' Measure.Set.univ := by safe) :
    DrawsAs b (nodesDraw.subst (call₁ rows)) networkCell.toDrawFamily rows' (.var .head) :=
  draws_call₁ (D := networkCell.toDrawFamily) reads rowsSafe rowsSafe'

/-- Recognizes a noisy linear-Gaussian observation score `rowLikelihood seen nodes`
against a deferred Gaussian belief network so the marginalizer can fuse the
measurement into the belief state and score by the exact predictive likelihood.

Requires the observation row `seen` to translate through the active frame `b`. -/
theorem rowLikelihood_scores {b : Frame Δ Γ} {seen : Val Γ ObservationTy}
    {seen' : Val Δ ObservationTy} {nodes : Val Γ Nodes}
    (readsSeen : b.translate seen = some seen')
    (nodesSafe : Safe nodes Measure.Set.univ := by safe)
    (seenSafe : Safe seen Measure.Set.univ := by safe)
    (seenSafe' : Safe seen' Measure.Set.univ := by safe) :
    ScoresAt b (rowLikelihood.subst (call₂ seen nodes)) (nodes.subst b.reads.subst)
      networkCell.likelihood (seen'.rename (inBack b.latents)) :=
  scores_call₂ networkCell readsSeen nodesSafe seenSafe seenSafe'

/-- Extends a deferred Gaussian belief network by appending new linear-Gaussian
transition rows `growDraw block nodes` (a Kalman prediction step), keeping the
joint Gaussian belief symbolic without drawing intermediate states.

Requires the transition block `block` to translate through `b` and `nodes` to
read the deferred network cell `index`. -/
theorem growDraw_chains {b : Frame Δ Γ} {block : Val Γ Rows} {block' : Val Δ Rows}
    {nodes : Val Γ Nodes} {index : Var b.latents Nodes}
    (readsBlock : b.translate block = some block')
    (readsNodes : PartialRenaming.renameOption (nodes.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (blockSafe : Safe block Measure.Set.univ := by safe)
    (nodesSafe : Safe nodes Measure.Set.univ := by safe)
    (blockSafe' : Safe block' Measure.Set.univ := by safe) :
    ChainsAs b (growDraw.subst (call₂ block nodes)) index growChain.kernel block' :=
  chains_call₂ (kernel := growChain.kernel) growDraw_safe readsBlock readsNodes
    blockSafe nodesSafe blockSafe'

/-- Advances a deferred Gaussian belief network by one time step (`newestDraw`),
appending new transition rows and analytically marginalizing out the previous
time step so the active belief state stays fixed in size across arbitrary loops.

Requires `block` to translate through `b` and `nodes` to read the deferred
network cell `index`. -/
theorem newestDraw_chains {b : Frame Δ Γ} {block : Val Γ Rows} {block' : Val Δ Rows}
    {nodes : Val Γ Nodes} {index : Var b.latents Nodes}
    (readsBlock : b.translate block = some block')
    (readsNodes : PartialRenaming.renameOption (nodes.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (blockSafe : Safe block Measure.Set.univ := by safe)
    (nodesSafe : Safe nodes Measure.Set.univ := by safe)
    (blockSafe' : Safe block' Measure.Set.univ := by safe) :
    ChainsAs b (newestDraw.subst (call₂ block nodes)) index newestChain.kernel block' :=
  chains_call₂ (kernel := newestChain.kernel) newestDraw_safe readsBlock readsNodes
    blockSafe nodesSafe blockSafe'

/-- Defers a fixed-dimension multivariate Gaussian vector draw `vecGaussian rows`
into a symbolic `ℝ^[d]` Gaussian belief cell for analytical marginalization.

Requires the row representation `rows` to translate through `b`. -/
theorem vecGaussian_draws {d : Nat} {b : Frame Δ Γ} {rows : Val Γ Rows} {rows' : Val Δ Rows}
    (reads : b.translate rows = some rows')
    (rowsSafe : Safe rows Measure.Set.univ := by safe)
    (rowsSafe' : Safe rows' Measure.Set.univ := by safe) :
    DrawsAs b ((vecGaussian (d := d)).subst (call₁ rows)) (vecCell d).toDrawFamily rows' (.var .head) :=
  draws_call₁ (D := (vecCell d).toDrawFamily) reads rowsSafe rowsSafe'

/-- Defers a diagonal multivariate normal prior `vecNormal mean variance` into a
symbolic `ℝ^[d]` Gaussian belief cell.

Requires both the mean vector `mean` and positive variance vector `variance` to
translate through `b`. -/
theorem vecNormal_draws {d : Nat} {b : Frame Δ Γ}
    {mean : Val Γ (Vec d)} {variance : Val Γ (VecPos d)}
    {mean' : Val Δ (Vec d)} {variance' : Val Δ (VecPos d)}
    (readsMean : b.translate mean = some mean')
    (readsVariance : b.translate variance = some variance')
    (meanSafe : Safe mean Measure.Set.univ := by safe)
    (varianceSafe : Safe variance Measure.Set.univ := by safe)
    (meanSafe' : Safe mean' Measure.Set.univ := by safe)
    (varianceSafe' : Safe variance' Measure.Set.univ := by safe) :
    DrawsAs b ((vecNormal (d := d)).subst (call₂ mean variance)) (vecCell d).toDrawFamily
      ((vecPriorRows (d := d)).subst (call₂ mean' variance')) (.var .head) :=
  draws_at₂ (D := (vecCell d).toDrawFamily) rfl (vecPriorRows_safe d)
    readsMean readsVariance meanSafe varianceSafe meanSafe' varianceSafe'

/-- Extends a deferred `ℝ^[d]` Gaussian vector latent through a linear-Gaussian
transition step `vecGaussianStep block x`, collapsing the previous state
analytically to keep the vector dimension fixed at `d`.

Requires `block` to translate through `b` and `x` to read the deferred vector
cell `index`. -/
theorem vecGaussianStep_chains {d : Nat} {b : Frame Δ Γ} {block : Val Γ Rows} {block' : Val Δ Rows}
    {x : Val Γ (Vec d)} {index : Var b.latents (Vec d)}
    (readsBlock : b.translate block = some block')
    (readsX : PartialRenaming.renameOption (x.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (blockSafe : Safe block Measure.Set.univ := by safe)
    (xSafe : Safe x Measure.Set.univ := by safe)
    (blockSafe' : Safe block' Measure.Set.univ := by safe) :
    ChainsAs b ((vecGaussianStep (d := d)).subst (call₂ block x)) index
      (vecStepChain d).kernel block' :=
  chains_call₂ (kernel := (vecStepChain d).kernel) (vecGaussianStep_safe d)
    readsBlock readsX blockSafe xSafe blockSafe'

/-- Recognizes a noisy linear observation likelihood `vecGaussianObs seen x`
against a deferred `ℝ^[d]` Gaussian vector latent so the marginalizer can
condition the vector belief and score by exact predictive evidence.

Requires the observation specification `seen` to translate through `b`. -/
theorem vecGaussianObs_scores {d : Nat} {b : Frame Δ Γ}
    {seen : Val Γ (VecObs d)} {seen' : Val Δ (VecObs d)} {x : Val Γ (Vec d)}
    (readsSeen : b.translate seen = some seen')
    (xSafe : Safe x Measure.Set.univ := by safe)
    (seenSafe : Safe seen Measure.Set.univ := by safe)
    (seenSafe' : Safe seen' Measure.Set.univ := by safe) :
    ScoresAt b ((vecGaussianObs (d := d)).subst (call₂ seen x)) (x.subst b.reads.subst)
      (vecCell d).likelihood (seen'.rename (inBack b.latents)) :=
  scores_call₂ (vecCell d) readsSeen xSafe seenSafe seenSafe'

attribute [frame_fact]
  nodesDraw_draws rowLikelihood_scores growDraw_chains newestDraw_chains
  networkCell_absorbs growChain_flips newestChain_flips
  vecGaussian_draws vecNormal_draws vecGaussianStep_chains vecGaussianObs_scores
  vecCell_absorbs vecStepChain_flips

end RePPL.Inference.Marginal.Marginalize.GaussianVector
