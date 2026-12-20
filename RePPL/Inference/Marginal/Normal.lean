module
import RePPL.Ch.Meaning.Safe.Reading
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Marginal.Distributions.Normal.Weight
public import RePPL.Inference.Marginal.Distributions.Normal.Chain
public import RePPL.Inference.Marginal.Frame.Reading
public import RePPL.Inference.Marginal.Linear
public import RePPL.Inference.Marginal.Frame.CallFacts
public import RePPL.Distributions.Normal.Likelihood
public import RePPL.Distributions.Prelude.Normal

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Normal

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Distributions.Normal.Family (Stat)
open RePPL.Inference.Marginal.Distributions.Normal (varianceCell varianceLikelihood VObs)
open _root_.RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian gaussian_safe)
open RePPL.Inference.Marginal.Distributions.Normal.Weight (itemWeight)
open _root_.RePPL.Distributions.Prelude.Normal (normal)
open _root_.RePPL.Distributions.Normal.Likelihood (normalDensity)
open RePPL.Inference.Marginal.Distributions.Normal.Chain (normalStep normalStep_safe normalChain normalChain_flips)
open RePPL.Inference.Marginal.Frame.Call (call₁ call₂ call₃)
open RePPL.Inference.Marginal.Frame.Reading
open RePPL.Inference.Marginal.Linear (LinearAt)
open RePPL.Inference.Marginal.Frame.CallFacts (draws_call₁ draws_at₂)

variable {Γ Δ : Ctx} {A₁ A₂ A₃ : Ty}

@[reducible] ch def normalPrior (mean : ℝ) (scale : ℝ>0) ⊢ ℝ × ℝ>0 := (mean, scale * scale)

@[reducible] ch def normalRow (observation : ℝ) (noise : ℝ>0) (emission : ℝ) ⊢ ℝ × (ℝ>0 × ℝ) :=
  (observation, (noise * noise, emission))

open RePPL.Inference.Marginal.Distributions.Normal.Arithmetic (times)
open RePPL.Inference.Marginal.Distributions.Normal.Family (likelihood_weight_subst_at)

theorem varianceLikelihood_reads (latent : (space (.real .all)).Carrier) (row : (space VObs).Carrier) :
    Safe.Meaning.meaning varianceLikelihood Inference.Marginal.Distributions.Normal.varianceLikelihood_safe (latent, row, ()) =
      Analysis.Gaussian.density (times row.2.2 latent).val row.2.1.val row.1.val := by
  refine (likelihood_weight_subst_at _ ?images _ _).trans ?_
  all_goals first | images_safe | safe | read_meaning

theorem normalPrior_safe : Safe normalPrior Measure.Set.univ := by safe

theorem normalPrior_at (scale : (space (.real .positive)).Carrier) (mean : (space (.real .all)).Carrier) :
    Safe.Meaning.meaning normalPrior normalPrior_safe (scale, mean, ()) =
      (mean, Space.Operations.binaryValue (BinaryOp.mul (d := .positive) (e := .positive) rfl) (scale, scale)) := by
  read_meaning

/-- The Normal law at its arguments is the Gaussian sampler at the mean and
the scale squared. -/
theorem normal_at (scale : (space (.real .positive)).Carrier) (mean : (space (.real .all)).Carrier) :
    Safe.Meaning.meaning normal Distributions.Prelude.Normal.normal_safe (scale, mean, ()) =
      Safe.Meaning.meaning gaussian gaussian_safe
        ((mean, Space.Operations.binaryValue (BinaryOp.mul (d := .positive) (e := .positive) rfl)
          (scale, scale)), ()) := by
  refine (meaning_congr (right := @Phrase.subst [.product (.real .all) (.real .positive)] _ gaussian _
      (call₁ (A₁ := .product (.real .all) (.real .positive)) normalPrior))
    ?same _ (Safe.subst _ _ (images₁ normalPrior_safe) gaussian_safe) _).trans ?_
  case same => rfl
  rw [meaning_call₁ (A₁ := .product (.real .all) (.real .positive)) gaussian gaussian_safe
    normalPrior_safe, normalPrior_at]

theorem normalRow_safe : Safe normalRow Measure.Set.univ := by safe

theorem normalRow_at (emission : (space (.real .all)).Carrier) (noise : (space (.real .positive)).Carrier)
    (observation : (space (.real .all)).Carrier) :
    Safe.Meaning.meaning normalRow normalRow_safe (emission, noise, observation, ()) =
      (observation, (Space.Operations.binaryValue (BinaryOp.mul (d := .positive) (e := .positive) rfl)
        (noise, noise), emission)) := by
  read_meaning

theorem itemWeight_safe : Safe itemWeight Measure.Set.univ := Safe.of_pure (phrase := itemWeight) rfl _

theorem varianceLikelihood_at (proof : Domain.mulRow .all .all = some .all) (latent : (space (.real .all)).Carrier) (observation : (space (.real .all)).Carrier)
    (variance : (space (.real .positive)).Carrier) (emission : (space (.real .all)).Carrier) :
    Safe.Meaning.meaning varianceLikelihood Inference.Marginal.Distributions.Normal.varianceLikelihood_safe
        (latent, (observation, (variance, emission)), ()) =
      Analysis.Gaussian.density (Space.Operations.binaryValue (BinaryOp.mul proof) (emission, latent)).val
        variance.val observation.val :=
  varianceLikelihood_reads latent (observation, (variance, emission))

theorem itemWeight_at (variance : (space (.real .positive)).Carrier) (mean observation : (space (.real .all)).Carrier) :
    Safe.Meaning.meaning itemWeight itemWeight_safe (variance, mean, observation, ()) =
      Analysis.Gaussian.density mean.val variance.val observation.val := by
  rw [meaning_congr (Phrase.subst_id itemWeight).symm itemWeight_safe
      (safe_congr (Phrase.subst_id itemWeight) itemWeight_safe) _,
    RePPL.Inference.Marginal.Distributions.Normal.Weight.itemWeight_subst_at Substitution.id (fun boundVar => Safe.var boundVar)]
  simp only [Substitution.id, Safe.Values.var_apply]
  rfl

theorem normalDensity_safe : Safe normalDensity Measure.Set.univ := Safe.of_pure (phrase := normalDensity) rfl _

theorem normalDensity_at (le : Domain.positive ≤ Domain.nonneg) (observation : (space (.real .all)).Carrier)
    (noise : (space (.real .positive)).Carrier) (mean : (space (.real .all)).Carrier) :
    Space.Operations.unaryValue (UnaryOp.widen le)
        (Safe.Meaning.meaning normalDensity normalDensity_safe (observation, noise, mean, ())) =
      Analysis.Gaussian.density mean.val
        (Space.Operations.binaryValue (BinaryOp.mul (d := .positive) (e := .positive) rfl) (noise, noise)).val
        observation.val := by
  have weightSafe : Safe (Phrase.unary (UnaryOp.widen le) normalDensity) Measure.Set.univ :=
    Safe.of_pure rfl _
  have evaluated := Safe.FirstOrder.toAtomic_meaning_ofAtomic
    (Carrier.Space.FirstOrderContext.cons (.real .all)
      (Carrier.Space.FirstOrderContext.cons (.real .positive)
        (Carrier.Space.FirstOrderContext.cons (context := []) (.real .all) True.intro)))
    (.real .nonneg) (Phrase.unary (UnaryOp.widen le) normalDensity) rfl weightSafe
    (observation, noise, mean, ())
  refine (Safe.Values.unary_apply _ _ weightSafe normalDensity_safe _).symm.trans ?_
  refine evaluated.trans ?_
  simp only [phrase_eval]
  exact Distributions.Normal.Likelihood.normalDensity_eval _ observation noise mean

abbrev stepArgument (proof : Domain.mulRow .all .all = some .all) :
    Val [.real .all, .product (.real .all) (.real .positive)] (.product (.real .all) (.real .positive)) :=
  ch% params, x ⊢ (Val.mul proof params.1 x, params.2)

theorem stepArgument_safe (proof : Domain.mulRow .all .all = some .all) :
    Safe (stepArgument proof) Measure.Set.univ := by safe

theorem stepArgument_meaning (proof : Domain.mulRow .all .all = some .all)
    (x : (space (.real .all)).Carrier) (s : (space (.real .all)).Carrier) (n : (space (.real .positive)).Carrier) :
    Safe.Meaning.meaning (stepArgument proof) (stepArgument_safe proof) (x, (s, n), ()) =
      (Space.Operations.binaryValue (BinaryOp.mul proof) (s, x), n) := by
  read_meaning

theorem normalStep_at (proof : Domain.mulRow .all .all = some .all) (kernelSafe : Safe normalStep Measure.Set.univ)
    (x : (space (.real .all)).Carrier) (s : (space (.real .all)).Carrier) (n : (space (.real .positive)).Carrier) :
    Safe.Meaning.meaning normalStep kernelSafe (x, (s, n), ()) =
      Safe.Meaning.meaning (context := [.product (.real .all) (.real .positive)]) gaussian gaussian_safe
        ((Space.Operations.binaryValue (BinaryOp.mul proof) (s, x), n), ()) := by
  refine (meaning_congr (right := @Phrase.subst [.product (.real .all) (.real .positive)] _ gaussian _ (call₁ (A₁ := .product (.real .all) (.real .positive)) (stepArgument proof)))
    ?same kernelSafe (Safe.subst _ _ (images₁ (stepArgument_safe proof)) gaussian_safe) _).trans ?_
  case same => rfl
  refine (meaning_call₁ (A₁ := .product (.real .all) (.real .positive)) gaussian gaussian_safe (stepArgument_safe proof) _ _).trans ?_
  exact congrArg (fun point => Safe.Meaning.meaning (context := [.product (.real .all) (.real .positive)]) gaussian gaussian_safe (point, ()))
    (stepArgument_meaning proof x s n)

theorem chains_gaussian {b : Frame Δ Γ} {mean : Val Γ (.real .all)} {noise : Val Γ (.real .positive)}
    {reading : Val (b.latents ++ Δ) (.real .all)} {index : Var b.latents (.real .all)}
    {slope' : Val Δ (.real .all)} {noise' : Val Δ (.real .positive)}
    (readsNoise : b.translate noise = some noise') (linear : LinearAt b mean reading slope')
    (cell : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
    (noiseSafe : Safe noise Measure.Set.univ := by safe)
    (noiseSafe' : Safe noise' Measure.Set.univ := by safe) :
    ChainsAs b (gaussian.subst (call₁ (.pair mean noise))) index
      normalStep (.pair slope' noise') where
  sourceSafe := Safe.subst _ _ (images₁ (Safe.pair linear.meanSafe noiseSafe)) gaussian_safe
  kernelSafe := normalStep_safe
  parameterSafe := Safe.pair linear.slopeSafe noiseSafe'
  chains safe residual latent := by
    have meanSafe := linear.meanSafe
    have slopeSafe' := linear.slopeSafe
    have argumentSafe : Safe (Val.pair mean noise) Measure.Set.univ := Safe.pair meanSafe noiseSafe
    refine law_of_meaning ?_
    refine (meaning_congr (right := @Phrase.subst [.product (.real .all) (.real .positive)] _ gaussian _
      (call₁ (A₁ := .product (.real .all) (.real .positive)) (.pair mean noise))) ?same _
      (Safe.subst _ _ (images₁ argumentSafe) gaussian_safe) _).trans ?_
    case same => rfl
    rw [meaning_call₁ (A₁ := .product (.real .all) (.real .positive)) gaussian gaussian_safe argumentSafe,
      val_pair_meaning _ _ argumentSafe meanSafe noiseSafe,
      linear.reads safe latent residual,
      reading_lookup cell (linear.readingSafe safe) latent residual,
      b.meaning_translate readsNoise safe noiseSafe noiseSafe' latent residual,
      val_pair_meaning _ _ _ slopeSafe' noiseSafe', normalStep_at]

theorem chains_normal {b : Frame Δ Γ} {mean : Val Γ (.real .all)} {scale : Val Γ (.real .positive)}
    {reading : Val (b.latents ++ Δ) (.real .all)} {index : Var b.latents (.real .all)}
    {slope' : Val Δ (.real .all)} {scale' : Val Δ (.real .positive)}
    (readsScale : b.translate scale = some scale') (linear : LinearAt b mean reading slope')
    (cell : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
    (scaleSafe : Safe scale Measure.Set.univ := by safe)
    (scaleSafe' : Safe scale' Measure.Set.univ := by safe) :
    ChainsAs b (normal.subst (call₂ mean scale)) index
      normalStep (normalPrior.subst (call₂ slope' scale')) where
  sourceSafe := Safe.subst _ _ (images₂ linear.meanSafe scaleSafe) Distributions.Prelude.Normal.normal_safe
  kernelSafe := normalStep_safe
  parameterSafe := Safe.subst _ _ (images₂ linear.slopeSafe scaleSafe') normalPrior_safe
  chains safe residual latent := by
    have meanSafe := linear.meanSafe
    have slopeSafe' := linear.slopeSafe
    refine law_of_meaning ?_
    rw [meaning_call₂ normal Distributions.Prelude.Normal.normal_safe meanSafe scaleSafe,
      linear.reads safe latent residual,
      reading_lookup cell (linear.readingSafe safe) latent residual,
      b.meaning_translate readsScale safe scaleSafe scaleSafe' latent residual,
      meaning_call₂ normalPrior normalPrior_safe slopeSafe' scaleSafe', normalPrior_at, normalStep_at]
    refine (meaning_congr (right := @Phrase.subst [.product (.real .all) (.real .positive)] _ gaussian _ (call₁ (A₁ := .product (.real .all) (.real .positive)) normalPrior))
      ?same _ (Safe.subst _ _ (images₁ normalPrior_safe) gaussian_safe) _).trans ?_
    case same => rfl
    rw [meaning_call₁ (A₁ := .product (.real .all) (.real .positive)) gaussian gaussian_safe normalPrior_safe, normalPrior_at]

/-- The variance form of a Gaussian score may read the observation or
variance from another delayed cell. -/
theorem scores_item_read {b : Frame Δ Γ} {observation mean : Val Γ (.real .all)}
    {variance : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) (.real .all)}
    {observation' : Val (b.latents ++ Δ) (.real .all)} {variance' : Val (b.latents ++ Δ) (.real .positive)}
    {emission' : Val Δ (.real .all)}
    (readsObservation : observation.subst b.reads.subst = observation')
    (readsVariance : variance.subst b.reads.subst = variance')
    (linear : LinearAt b mean reading emission')
    (observationSafe : Safe observation Measure.Set.univ := by safe)
    (varianceSafe : Safe variance Measure.Set.univ := by safe) :
    ScoresAt b (itemWeight.subst (call₃ observation mean variance))
      reading varianceCell.likelihood (Val.pair observation' (.pair variance' (emission'.rename (inBack b.latents)))) := by
  rw [show varianceCell.likelihood = varianceLikelihood from rfl]
  subst observation' variance'
  have observed (safe : b.Defined) :=
    Safe.subst _ _ (b.reads.allSafe safe.reads) observationSafe
  have noise (safe : b.Defined) :=
    Safe.subst _ _ (b.reads.allSafe safe.reads) varianceSafe
  have slope := Safe.rename _ (inBack b.latents) linear.slopeSafe
  have row (safe : b.Defined) := Safe.pair (noise safe) slope
  have pair (safe : b.Defined) := Safe.pair (observed safe) (row safe)
  refine ⟨Safe.subst _ _ (images₃ observationSafe linear.meanSafe varianceSafe) itemWeight_safe,
    linear.readingSafe, Inference.Marginal.Distributions.Normal.varianceLikelihood_safe,
    pair, fun safe residual point => ?_⟩
  rw [meaning_call₃ itemWeight itemWeight_safe observationSafe linear.meanSafe varianceSafe,
    linear.reads safe point residual,
    b.meaning_reads observation observationSafe (observed safe) safe point residual,
    b.meaning_reads variance varianceSafe (noise safe) safe point residual,
    val_pair_meaning _ _ (pair safe) (observed safe) (row safe),
    val_pair_meaning _ _ (row safe) (noise safe) slope, meaning_inBack _ linear.slopeSafe,
    itemWeight_at, varianceLikelihood_at rfl]

theorem scores_item {b : Frame Δ Γ} {observation mean : Val Γ (.real .all)}
    {variance : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) (.real .all)}
    {observation' emission' : Val Δ (.real .all)} {variance' : Val Δ (.real .positive)}
    (readsObservation : b.translate observation = some observation')
    (readsVariance : b.translate variance = some variance')
    (linear : LinearAt b mean reading emission')
    (observationSafe : Safe observation Measure.Set.univ := by safe)
    (varianceSafe : Safe variance Measure.Set.univ := by safe)
    (observationSafe' : Safe observation' Measure.Set.univ := by safe)
    (varianceSafe' : Safe variance' Measure.Set.univ := by safe) :
    ScoresAt b (itemWeight.subst (call₃ observation mean variance))
      reading varianceLikelihood ((Val.pair observation' (.pair variance' emission')).rename (inBack b.latents)) := by
  have viaReads :
      ScoresAt b (itemWeight.subst (call₃ observation mean variance))
        reading varianceLikelihood ((Val.pair observation' (.pair variance' emission')).rename (inBack b.latents)) :=
    scores_item_read (b.rename_translate readsObservation).symm (b.rename_translate readsVariance).symm
      linear observationSafe varianceSafe
  exact { viaReads with
    observationSafe := fun _ =>
      Safe.rename _ _ (Safe.pair observationSafe' (Safe.pair varianceSafe' linear.slopeSafe)) }

/-- When the observation or scale reads another delayed value, carry
that reading into the predictive weight of the Normal cell. The
absorption rule checks which cells the observation can depend on. -/
theorem scores_read {b : Frame Δ Γ} {observation mean : Val Γ (.real .all)}
    {noise : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) (.real .all)}
    {observation' : Val (b.latents ++ Δ) (.real .all)} {noise' : Val (b.latents ++ Δ) (.real .positive)}
    {emission' : Val Δ (.real .all)} {widens : _}
    (readsObservation : observation.subst b.reads.subst = observation')
    (readsNoise : noise.subst b.reads.subst = noise')
    (linear : LinearAt b mean reading emission')
    (observationSafe : Safe observation Measure.Set.univ := by safe)
    (noiseSafe : Safe noise Measure.Set.univ := by safe) :
    ScoresAt b
      (Val.widen widens (normalDensity.subst (call₃ mean noise observation)))
      reading varianceCell.likelihood
      (normalRow.subst (call₃ observation' noise' (emission'.rename (inBack b.latents)))) := by
  rw [show varianceCell.likelihood = varianceLikelihood from rfl]
  subst observation' noise'
  have src := Safe.subst _ _ (images₃ linear.meanSafe noiseSafe observationSafe) normalDensity_safe
  have observed (safe : b.Defined) :=
    Safe.subst _ _ (b.reads.allSafe safe.reads) observationSafe
  have noiseRead (safe : b.Defined) :=
    Safe.subst _ _ (b.reads.allSafe safe.reads) noiseSafe
  have slope := Safe.rename _ (inBack b.latents) linear.slopeSafe
  refine ⟨Safe.unary _ src, linear.readingSafe,
    Inference.Marginal.Distributions.Normal.varianceLikelihood_safe,
    fun safe => Safe.subst _ _ (images₃ (observed safe) (noiseRead safe) slope) normalRow_safe,
    fun safe residual point => ?_⟩
  rw [val_widen_meaning _ _ _ src,
    meaning_call₃ normalDensity normalDensity_safe linear.meanSafe noiseSafe observationSafe,
    linear.reads safe point residual,
    b.meaning_reads observation observationSafe (observed safe) safe point residual,
    b.meaning_reads noise noiseSafe (noiseRead safe) safe point residual,
    normalDensity_at, meaning_call₃ normalRow normalRow_safe (observed safe) (noiseRead safe) slope,
    meaning_inBack _ linear.slopeSafe, normalRow_at, varianceLikelihood_at rfl]

theorem scores_density {b : Frame Δ Γ} {observation mean : Val Γ (.real .all)}
    {noise : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) (.real .all)}
    {observation' emission' : Val Δ (.real .all)} {noise' : Val Δ (.real .positive)}
    {widens : _}
    (readsObservation : b.translate observation = some observation')
    (readsNoise : b.translate noise = some noise')
    (linear : LinearAt b mean reading emission')
    (observationSafe : Safe observation Measure.Set.univ := by safe)
    (noiseSafe : Safe noise Measure.Set.univ := by safe)
    (observationSafe' : Safe observation' Measure.Set.univ := by safe)
    (noiseSafe' : Safe noise' Measure.Set.univ := by safe) :
    ScoresAt b
      (Val.widen widens (normalDensity.subst (call₃ mean noise observation)))
      reading varianceLikelihood ((normalRow.subst (call₃ observation' noise' emission')).rename (inBack b.latents)) := by
  have viaReads :
      ScoresAt b (Val.widen widens (normalDensity.subst (call₃ mean noise observation)))
        reading varianceLikelihood
        ((normalRow.subst (call₃ observation' noise' emission')).rename (inBack b.latents)) := by
    rw [Phrase.rename_subst]
    exact scores_read (b.rename_translate readsObservation).symm (b.rename_translate readsNoise).symm
      linear observationSafe noiseSafe
  exact { viaReads with
    observationSafe := fun _ => Safe.rename _ _ (Safe.subst _ _
      (images₃ observationSafe' noiseSafe' linear.slopeSafe) normalRow_safe) }


/-- Defers a variance-parameterized scalar Gaussian draw `gaussian (μ, v)` into
a symbolic Normal belief state so downstream linear-Gaussian transitions and
observations can be collapsed analytically.

Requires the `(mean, variance)` pair `parameter` to translate through the
active frame `b`. -/
theorem gaussian_draws {b : Frame Δ Γ} {parameter : Val Γ Stat} {parameter' : Val Δ Stat}
    (reads : b.translate parameter = some parameter')
    (safe : Safe parameter Measure.Set.univ := by safe)
    (safe' : Safe parameter' Measure.Set.univ := by safe) :
    DrawsAs b (gaussian.subst (call₁ parameter)) varianceCell.toDrawFamily parameter' (.var .head) :=
  draws_call₁ (D := varianceCell.toDrawFamily) reads safe safe'

/-- Defers a standard-deviation scalar Gaussian draw `normal μ σ` into a
symbolic Normal belief state `(μ, σ²)` for exact conjugate updates.

Requires both the mean `mean` and positive standard deviation `scale` to
translate through the active frame `b`. -/
theorem normal_draws {b : Frame Δ Γ} {mean : Val Γ (.real .all)}
    {scale : Val Γ (.real .positive)} {mean' : Val Δ (.real .all)} {scale' : Val Δ (.real .positive)}
    (readsMean : b.translate mean = some mean') (readsScale : b.translate scale = some scale')
    (meanSafe : Safe mean Measure.Set.univ := by safe)
    (scaleSafe : Safe scale Measure.Set.univ := by safe)
    (meanSafe' : Safe mean' Measure.Set.univ := by safe)
    (scaleSafe' : Safe scale' Measure.Set.univ := by safe) :
    DrawsAs b (normal.subst (call₂ mean scale)) varianceCell.toDrawFamily
      (normalPrior.subst (call₂ mean' scale')) (.var .head) :=
  draws_at₂ (D := varianceCell.toDrawFamily) (statistic := normalPrior) rfl normalPrior_safe
    readsMean readsScale meanSafe scaleSafe meanSafe' scaleSafe'

/-- Extends a deferred scalar Normal latent through a linear-Gaussian
transition `gaussian (a * x + c, v)` by conjugacy, updating the symbolic belief
state analytically into a new child latent while preserving exact conditional
readback for the parent.

Requires `mean` to be linear in the deferred cell `index` (`LinearAt`) and the
transition variance `noise` to translate through `b`. -/
theorem gaussian_chains {b : Frame Δ Γ} {mean : Val Γ (.real .all)}
    {noise : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) (.real .all)}
    {index : Var b.latents (.real .all)} {slope' : Val Δ (.real .all)} {noise' : Val Δ (.real .positive)}
    (readsNoise : b.translate noise = some noise') (linear : LinearAt b mean reading slope')
    (cell : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
    (noiseSafe : Safe noise Measure.Set.univ := by safe)
    (noiseSafe' : Safe noise' Measure.Set.univ := by safe) :
    ChainsAs b (gaussian.subst (call₁ (.pair mean noise))) index normalChain.kernel
      (.pair slope' noise') :=
  chains_gaussian readsNoise linear cell noiseSafe noiseSafe'

/-- Extends a deferred scalar Normal latent through a standard-deviation
linear-Gaussian transition `normal (a * x + c) σ` by exact Normal-Normal
conjugacy.

Requires `mean` to be linear in the deferred cell `index` (`LinearAt`) and the
positive scale `scale` to translate through `b`. -/
theorem normal_chains {b : Frame Δ Γ} {mean : Val Γ (.real .all)}
    {scale : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) (.real .all)}
    {index : Var b.latents (.real .all)} {slope' : Val Δ (.real .all)} {scale' : Val Δ (.real .positive)}
    (readsScale : b.translate scale = some scale') (linear : LinearAt b mean reading slope')
    (cell : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index))
    (scaleSafe : Safe scale Measure.Set.univ := by safe)
    (scaleSafe' : Safe scale' Measure.Set.univ := by safe) :
    ChainsAs b (normal.subst (call₂ mean scale)) index normalChain.kernel
      (normalPrior.subst (call₂ slope' scale')) :=
  chains_normal readsScale linear cell scaleSafe scaleSafe'

/-- Recognizes a variance-parameterized Gaussian observation likelihood
`itemWeight observation mean variance` linear in a deferred scalar Normal
latent so the marginalizer can absorb the observation analytically.

Requires `observation` and `variance` to translate through `b` and `mean` to be
linear in the deferred cell (`LinearAt`). -/
theorem itemWeight_scores {b : Frame Δ Γ} {observation mean : Val Γ (.real .all)}
    {variance : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) (.real .all)}
    {observation' emission' : Val Δ (.real .all)} {variance' : Val Δ (.real .positive)}
    (readsObservation : b.translate observation = some observation')
    (readsVariance : b.translate variance = some variance')
    (linear : LinearAt b mean reading emission')
    (observationSafe : Safe observation Measure.Set.univ := by safe)
    (varianceSafe : Safe variance Measure.Set.univ := by safe)
    (observationSafe' : Safe observation' Measure.Set.univ := by safe)
    (varianceSafe' : Safe variance' Measure.Set.univ := by safe) :
    ScoresAt b (itemWeight.subst (call₃ observation mean variance))
      reading varianceCell.likelihood
      ((Val.pair observation' (.pair variance' emission')).rename (inBack b.latents)) :=
  scores_item readsObservation readsVariance linear observationSafe varianceSafe observationSafe'
    varianceSafe'

/-- Recognizes a `normalDensity mean noise observation` score linear in a
deferred scalar Normal latent so the marginalizer can condition the Gaussian
belief analytically and score by the exact predictive marginal likelihood.

Requires `observation` and positive standard deviation `noise` to translate
through `b` and `mean` to be linear in the deferred cell (`LinearAt`). -/
theorem normalDensity_scores {b : Frame Δ Γ} {observation mean : Val Γ (.real .all)}
    {noise : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) (.real .all)}
    {observation' emission' : Val Δ (.real .all)} {noise' : Val Δ (.real .positive)}
    {widens : _}
    (readsObservation : b.translate observation = some observation')
    (readsNoise : b.translate noise = some noise')
    (linear : LinearAt b mean reading emission')
    (observationSafe : Safe observation Measure.Set.univ := by safe)
    (noiseSafe : Safe noise Measure.Set.univ := by safe)
    (observationSafe' : Safe observation' Measure.Set.univ := by safe)
    (noiseSafe' : Safe noise' Measure.Set.univ := by safe) :
    ScoresAt b
      (Val.widen widens (normalDensity.subst (call₃ mean noise observation)))
      reading varianceCell.likelihood
      ((normalRow.subst (call₃ observation' noise' emission')).rename (inBack b.latents)) :=
  scores_density readsObservation readsNoise linear observationSafe noiseSafe observationSafe'
    noiseSafe'

end RePPL.Inference.Marginal.Normal
