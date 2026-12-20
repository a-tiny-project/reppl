module
import RePPL.Ch.Meaning.Safe.Reading
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Marginal.Linear
public import RePPL.Inference.Marginal.Normal
public import RePPL.Inference.Marginal.Distributions.GaussianVector
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Grow
public import RePPL.Inference.Marginal.Frame.Exchange

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Network

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Reading
open RePPL.Ch.Meaning.Space.Append (joinOf)
open RePPL.Distributions.Functions.List (dotFn dotFn_reals reals entryAlongFn entryAlongFn_reals snocFn_reals
  reals_length entry_eq_headD)
open RePPL.Inference.Marginal.Linear (RowAt ReadRow nodesCarrier)
open RePPL.Distributions.GaussianVector.Network (RowTy drawStep stepParameters appendDrawn
  parameterPlace)
open RePPL.Distributions.GaussianVector.NetworkLaw (listCarrier rowCarrier drawStep_safe
  stepParameters_safe appendDrawn_safe drawn_safe stepParameters_carried)
open RePPL.Inference.Marginal.Distributions.GaussianVector (rowLikelihood rowLikelihood_pure rowLikelihood_safe
  seenCarrier networkCell Nodes Rows rowsCarrier growDraw growDraw_safe)
open _root_.RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian gaussian_safe)
open _root_.RePPL.Distributions.Normal.Polar.Proposal (parameterType parameterOrder)
open _root_.RePPL.Distributions.Prelude.Normal (normal normal_safe)
open Probability.Analysis.Gaussian (entry)
open Probability.Measure.Real (Carrier)
open RePPL.Distributions.GaussianVector.Update (ObservationTy)
open RePPL.Inference.Density.Distributions.GaussianVector (gaussianAt gaussianAt_eval)
open Probability.Real.Construction.Dedekind (add)
open Probability.Analysis.Gaussian (dot)
open RePPL.Inference.Marginal.Frame.Call (call₂ call₃)
open _root_.RePPL.Distributions.Normal.Likelihood (normalDensity)
open RePPL.Inference.Marginal.Normal (normalDensity_safe normalDensity_at normal_at)

variable {Γ Δ : Ctx}

/-- The network's likelihood of one row, at the nodes: the Gaussian density of
the observation about the row's intercept plus its coefficients against the
nodes. -/
theorem rowLikelihood_at (nodes : (space Nodes).Carrier) (seen : (space ObservationTy).Carrier) :
    Safe.Meaning.meaning rowLikelihood rowLikelihood_safe (nodes, seen, ()) =
      Analysis.Gaussian.density
        (add seen.1.1.val (dot (reals (Space.Comparison.toAtomic listCarrier seen.1.2.1))
          (reals (Space.Comparison.toAtomic listCarrier nodes))))
        seen.1.2.2.val seen.2.val := by
  have carried := RePPL.Ch.Meaning.Safe.FirstOrder.toAtomic_meaning
    (Ch.Carrier.Space.FirstOrderContext.cons listCarrier
      (Ch.Carrier.Space.FirstOrderContext.cons (context := []) seenCarrier True.intro))
    (.real .nonneg) rowLikelihood rowLikelihood_pure rowLikelihood_safe (nodes, seen, ())
  have evaluated := gaussianAt_eval (c := [Nodes, ObservationTy]) (ch% seen, nodes ⊢ seen.2)
    (ch% seen, nodes ⊢ seen.1.1 + dotFn seen.1.2.1 nodes) (ch% seen, nodes ⊢ seen.1.2.2)
    rowLikelihood_pure
    (Space.Comparison.toAtomic listCarrier nodes, Space.Comparison.toAtomic seenCarrier seen, ())
  refine carried.trans (evaluated.trans ?_)
  simp only [phrase_eval, Var.get, BinaryOp.eval, dotFn_reals]
  rfl

/-- The row a Normal draw adds to the network: the offset and the coefficients
read from its mean, and the scale squared as its variance. -/
@[reducible] ch def grownRow (offset : ℝ) (coefficients : List ℝ) (scale : ℝ>0) ⊢
    ℝ × (List ℝ × ℝ>0) :=
  (offset, (coefficients, scale * scale))

theorem grownRow_safe : Safe grownRow Measure.Set.univ := by safe

theorem grownRow_at (scale : (space (.real .positive)).Carrier)
    (coefficients : (space (.list (.real .all))).Carrier) (offset : (space (.real .all)).Carrier) :
    Safe.Meaning.meaning grownRow grownRow_safe (scale, coefficients, offset, ()) =
      (offset, (coefficients, Space.Operations.binaryValue
        (BinaryOp.mul (d := .positive) (e := .positive) rfl) (scale, scale))) := by
  read_meaning

/-- The observation the network cell absorbs for a Normal score: the row read
from the mean with the noise squared as its variance, and the value scored. -/
@[reducible] ch def seenRow (observation : ℝ) (row : ℝ × (List ℝ × ℝ>0)) ⊢
    (ℝ × (List ℝ × ℝ>0)) × ℝ :=
  (row, observation)

theorem seenRow_safe : Safe seenRow Measure.Set.univ := by safe

theorem seenRow_at (row : (space RowTy).Carrier) (observation : (space (.real .all)).Carrier) :
    Safe.Meaning.meaning seenRow seenRow_safe (row, observation, ()) = (row, observation) := by
  read_meaning

structure ResidualOf (b : Frame Δ Γ) {ty : Ty} (src : Val Γ ty) (res : Val Δ ty) : Prop where
  srcSafe : Safe src Measure.Set.univ
  resSafe : Safe res Measure.Set.univ
  same : ∀ (safe : b.Defined) (latent : (environment b.latents).Carrier)
      (residual : (environment Δ).Carrier),
    Safe.Meaning.meaning src srcSafe ((b.drawn safe).read (latent, residual)) =
      Safe.Meaning.meaning res resSafe residual

theorem scores_residual {b : Frame Δ Γ} {observation mean : Val Γ (.real .all)}
    {noise : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) Nodes}
    {observation' : Val Δ (.real .all)} {offset' : Val Δ (.real .all)}
    {coefficients' : Val Δ (.list (.real .all))} {noise' : Val Δ (.real .positive)}
    {widens : _}
    (observationRead : ResidualOf b observation observation')
    (noiseRead : ResidualOf b noise noise')
    (row : RowAt b mean reading offset' coefficients') :
    ScoresAt b
      (Val.widen widens (normalDensity.subst (call₃ mean noise observation)))
      reading rowLikelihood
      ((seenRow.subst (call₂ observation'
        (grownRow.subst (call₃ offset' coefficients' noise')))).rename (inBack b.latents)) where
  weightSafe := Safe.unary _ (Safe.subst _ _ (images₃ row.meanSafe noiseRead.srcSafe observationRead.srcSafe)
    normalDensity_safe)
  readingSafe := row.readingSafe
  likelihoodSafe := rowLikelihood_safe
  observationSafe _ := Safe.rename _ _
    (Safe.subst _ _ (images₂ observationRead.resSafe
      (Safe.subst _ _ (images₃ row.offsetSafe row.coefficientsSafe noiseRead.resSafe) grownRow_safe)) seenRow_safe)
  scores safe residual point := by
    have meanSafe := row.meanSafe
    have offsetSafe' := row.offsetSafe
    have coefficientsSafe' := row.coefficientsSafe
    have rowSafe' : Safe (grownRow.subst (call₃ offset' coefficients' noise')) Measure.Set.univ :=
      Safe.subst _ _ (images₃ offsetSafe' coefficientsSafe' noiseRead.resSafe) grownRow_safe
    have densitySafe : Safe (normalDensity.subst (call₃ mean noise observation))
        Measure.Set.univ := Safe.subst _ _ (images₃ meanSafe noiseRead.srcSafe observationRead.srcSafe) normalDensity_safe
    rw [meaning_inBack _ (Safe.subst _ _ (images₂ observationRead.resSafe rowSafe') seenRow_safe),
      val_widen_meaning _ _ _ densitySafe,
      meaning_call₃ normalDensity normalDensity_safe meanSafe noiseRead.srcSafe observationRead.srcSafe,
      observationRead.same safe point residual,
      noiseRead.same safe point residual,
      normalDensity_at,
      meaning_call₂ seenRow seenRow_safe observationRead.resSafe rowSafe', seenRow_at,
      meaning_call₃ grownRow grownRow_safe offsetSafe' coefficientsSafe' noiseRead.resSafe, grownRow_at,
      rowLikelihood_at, row.reads safe point residual]

/-- **A Normal score at a row is the network's likelihood.** A score
`normalDensity mean noise observation` whose mean is read as a row of the
nodes (`RowAt`) is the network cell's likelihood at `seenRow`, so the cell
absorbs it. -/
theorem scores_row {b : Frame Δ Γ} {observation mean : Val Γ (.real .all)}
    {noise : Val Γ (.real .positive)} {reading : Val (b.latents ++ Δ) Nodes}
    {observation' : Val Δ (.real .all)} {offset' : Val Δ (.real .all)}
    {coefficients' : Val Δ (.list (.real .all))} {noise' : Val Δ (.real .positive)}
    {widens : _}
    (readsObservation : b.translate observation = some observation')
    (readsNoise : b.translate noise = some noise')
    (row : RowAt b mean reading offset' coefficients')
    (observationSafe : Safe observation Measure.Set.univ := by safe)
    (noiseSafe : Safe noise Measure.Set.univ := by safe)
    (observationSafe' : Safe observation' Measure.Set.univ := by safe)
    (noiseSafe' : Safe noise' Measure.Set.univ := by safe) :
    ScoresAt b
      (Val.widen widens (normalDensity.subst (call₃ mean noise observation)))
      reading rowLikelihood
      ((seenRow.subst (call₂ observation'
        (grownRow.subst (call₃ offset' coefficients' noise')))).rename (inBack b.latents)) :=
  scores_residual
    ⟨observationSafe, observationSafe', fun safe => b.meaning_translate readsObservation safe
      observationSafe observationSafe'⟩
    ⟨noiseSafe, noiseSafe', fun safe => b.meaning_translate readsNoise safe noiseSafe noiseSafe'⟩ row

/-- The block of one row a Normal draw grows the network by. -/
@[reducible] def rowBlock : Val [.real .positive, .list (.real .all), .real .all] Rows :=
  ch% [grownRow]

theorem rowBlock_safe : Safe rowBlock Measure.Set.univ := Safe.of_pure rfl _

theorem rowBlock_at (scale : (space (.real .positive)).Carrier)
    (coefficients : (space (.list (.real .all))).Carrier) (offset : (space (.real .all)).Carrier) :
    Meaning.FirstOrder.List.decode
        (Safe.Meaning.meaning rowBlock rowBlock_safe (scale, coefficients, offset, ())) =
      [Safe.Meaning.meaning grownRow grownRow_safe (scale, coefficients, offset, ())] := by
  rw [show Safe.Meaning.meaning rowBlock rowBlock_safe (scale, coefficients, offset, ()) = _ from
      Safe.Rules.listCons_apply grownRow .listNil rowBlock_safe grownRow_safe Safe.listNil _,
    Safe.Rules.listNil_apply, Meaning.FirstOrder.List.decode_encode,
    Meaning.FirstOrder.List.decode_encode]

/-- The entry of the grown nodes past the nodes they grew from. -/
@[reducible] ch def entryOf (nodes : List ℝ) (grown : List ℝ) ⊢ ℝ := entryAlongFn nodes grown

theorem entryOf_safe : Safe entryOf Measure.Set.univ := Safe.of_pure rfl _

/-- The nodes grown by the block, then the entry the block added. Context: the
nodes, then the block. -/
@[reducible] def grownEntry {c : Ctx} : Code (Nodes :: Rows :: c) .prob (.real .all) :=
  ch% block, nodes ⊢ do
    let grown ← growDraw block nodes
    return entryOf nodes grown

/-- Reading the entry past the nodes, of the nodes with one drawn node
appended, is that node. -/
theorem entry_appended (node : (space (.real .all)).Carrier)
    (parameters : (space parameterType).Carrier) (row : (space RowTy).Carrier)
    (nodes : (space Nodes).Carrier) (block : (space Rows).Carrier) :
    Safe.Meaning.meaning entryOf entryOf_safe
        (Safe.Meaning.meaning (appendDrawn (c := [Nodes, Rows])) appendDrawn_safe
          (node, parameters, row, nodes, nodes, block, ()), nodes, ()) = node := by
  have carried : Ch.Carrier.Space.FirstOrderContext
      (.real .all :: parameterType :: RowTy :: Nodes :: [Nodes, Rows]) :=
    ⟨.real .all, parameterOrder, rowCarrier, listCarrier, listCarrier, rowsCarrier, True.intro⟩
  have pair : Ch.Carrier.Space.FirstOrderContext [Nodes, Nodes] :=
    ⟨listCarrier, listCarrier, True.intro⟩
  have appended := RePPL.Ch.Meaning.Safe.FirstOrder.toAtomic_meaning carried listCarrier
    (appendDrawn (c := [Nodes, Rows])) rfl appendDrawn_safe
    (node, parameters, row, nodes, nodes, block, ())
  have read := RePPL.Ch.Meaning.Safe.FirstOrder.toAtomic_meaning pair (.real .all) entryOf rfl
    entryOf_safe (Safe.Meaning.meaning (appendDrawn (c := [Nodes, Rows])) appendDrawn_safe
      (node, parameters, row, nodes, nodes, block, ()), nodes, ())
  have grownReals : reals (Space.Comparison.toAtomic listCarrier
        (Safe.Meaning.meaning (appendDrawn (c := [Nodes, Rows])) appendDrawn_safe
          (node, parameters, row, nodes, nodes, block, ()))) =
      reals (Space.Comparison.toAtomic listCarrier nodes) ++ ([node.val] : List Carrier) := by
    rw [appended]
    show reals ((appendDrawn (c := [Nodes, Rows])).eval Ch.Carrier.Base.base rfl
      (node, Space.Comparison.toAtomic parameterOrder parameters,
        Space.Comparison.toAtomic rowCarrier row, Space.Comparison.toAtomic listCarrier nodes,
        Space.Comparison.toAtomic listCarrier nodes, Space.Comparison.toAtomic rowsCarrier block, ())) = _
    simp only [appendDrawn, phrase_eval, Var.get]
    rw [snocFn_reals]
  refine Subtype.ext ((congrArg Subtype.val read).trans ?_)
  show (entryOf.eval Ch.Carrier.Base.base rfl
    (Space.Comparison.toAtomic listCarrier
      (Safe.Meaning.meaning (appendDrawn (c := [Nodes, Rows])) appendDrawn_safe
        (node, parameters, row, nodes, nodes, block, ())),
      Space.Comparison.toAtomic listCarrier nodes, ())).val = node.val
  simp only [entryOf, phrase_eval, Var.get]
  rw [entryAlongFn_reals, grownReals, ← reals_length]
  exact Probability.Analysis.Gaussian.entry_concat_length _ _

/-- Growing the nodes by a block of one row is one draw step at that row. -/
theorem growDraw_one (nodes : (space Nodes).Carrier) (block : (space Rows).Carrier)
    (row : (space RowTy).Carrier) (one : Meaning.FirstOrder.List.decode block = [row]) :
    law growDraw growDraw_safe (nodes, block, ()) =
      law (drawStep (c := [Nodes, Rows])) drawStep_safe (row, nodes, nodes, block, ()) := by
  refine (Meaning.Fold.Rule.foldM_embed (context := [Nodes, Rows]) (Phrase.ret (.var .head)) drawStep
    (.var (.tail .head)) growDraw_safe (Safe.ret (Safe.var _)) drawStep_safe (Safe.var _) (nodes, block, ())).trans ?_
  show SFinite.bind (law (Phrase.ret (.var .head) : Code [Nodes, Rows] .prob Nodes)
    (Safe.ret (Safe.var _)) (nodes, block, ())) _ = _
  rw [law_ret _ _ (Safe.var _), SFinite.pure_bind, Safe.Values.var_apply, Safe.Values.var_apply]
  show Meaning.Fold.Rule.Fold.rest (drawStep (c := [Nodes, Rows])) drawStep_safe (nodes, block, ())
    (Meaning.FirstOrder.List.decode block) nodes = _
  rw [one]
  exact (Meaning.Fold.Rule.Fold.rest_cons (drawStep (c := [Nodes, Rows])) drawStep_safe
    (nodes, block, ()) row [] nodes).trans (SFinite.bind_unit _)

/-- One draw step, continued: the Gaussian sampler at the step's parameters,
continued at the nodes with the drawn node appended. -/
theorem drawStep_bind {c : Ctx} {Y : Space.{0, 0} SFinite.realSource} (row : (space RowTy).Carrier)
    (nodes : (space Nodes).Carrier) (input : (environment c).Carrier)
    (after : Hom (space Nodes) (SFinite.object Y)) (drawn : Hom (space (.real .all)) (SFinite.object Y))
    (each : ∀ node, after (Safe.Meaning.meaning (appendDrawn (c := c)) appendDrawn_safe
      (node, Safe.Meaning.meaning (stepParameters (c := c)) stepParameters_safe (row, nodes, input),
        row, nodes, input)) = drawn node) :
    SFinite.bind (law (drawStep (c := c)) drawStep_safe (row, nodes, input)) after =
      SFinite.bind (law gaussian gaussian_safe
        (Safe.Meaning.meaning (stepParameters (c := c)) stepParameters_safe (row, nodes, input), ()))
        drawn := by
  have renamed : Safe (gaussian.rename (parameterPlace (c := RowTy :: Nodes :: c)))
      Measure.Set.univ := Safe.rename _ _ gaussian_safe
  have steps : drawStep (c := c) =
      Phrase.bind (Phrase.ret (stepParameters (c := c)))
        (Phrase.bind (gaussian.rename (parameterPlace (c := RowTy :: Nodes :: c)))
          (Phrase.ret (appendDrawn (c := c)))) := by rfl
  have stepLaw : law (drawStep (c := c)) drawStep_safe (row, nodes, input) =
      law _ (Safe.bind (Safe.ret stepParameters_safe) drawn_safe) (row, nodes, input) :=
    law_of_meaning (meaning_congr steps _ _ _)
  rw [stepLaw, law_bind _ _ _ (Safe.ret stepParameters_safe) drawn_safe,
    law_ret _ _ stepParameters_safe, SFinite.pure_bind]
  show SFinite.bind (law (Phrase.bind (gaussian.rename (parameterPlace (c := RowTy :: Nodes :: c)))
    (Phrase.ret (appendDrawn (c := c)))) drawn_safe (_, row, nodes, input)) after = _
  rw [law_bind _ _ drawn_safe renamed (Safe.ret appendDrawn_safe), SFinite.bind_assoc]
  refine SFinite.bind_congr (law_of_meaning (Safe.Meaning.rename_at gaussian gaussian_safe
    parameterPlace renamed _ (_, ()) fun | .head => rfl)) fun node => ?_
  show SFinite.bind (law (Phrase.ret (appendDrawn (c := c))) _ (node, _, row, nodes, input)) after = _
  rw [law_ret _ _ appendDrawn_safe, SFinite.pure_bind]
  exact each node

/-- **The entry a one-row block adds is a Gaussian draw.** Growing the nodes
by one row and reading the new entry is the Gaussian sampler at the row's
conditional mean and variance given the nodes. -/
theorem grownEntry_law {c : Ctx} (safe : Safe (grownEntry (c := c)) Measure.Set.univ)
    (nodes : (space Nodes).Carrier) (block : (space Rows).Carrier) (row : (space RowTy).Carrier)
    (one : Meaning.FirstOrder.List.decode block = [row]) (input : (environment c).Carrier) :
    law grownEntry safe (nodes, block, input) =
      law gaussian gaussian_safe
        (Safe.Meaning.meaning (stepParameters (c := [Nodes, Rows])) stepParameters_safe
          (row, nodes, nodes, block, ()), ()) := by
  have callSafe : Safe ((growDraw.subst (call₂ (.var (.tail .head)) (.var .head)) :
      Code (Nodes :: Rows :: c) .prob Nodes)) Measure.Set.univ :=
    Safe.subst _ _ (images₂ (Safe.var _) (Safe.var _)) growDraw_safe
  have entrySafe : Safe ((entryOf.subst (call₂ (.var (.tail .head)) (.var .head)) :
      Val (Nodes :: Nodes :: Rows :: c) (.real .all))) Measure.Set.univ :=
    Safe.subst _ _ (images₂ (Safe.var _) (Safe.var _)) entryOf_safe
  have called : law (growDraw.subst (call₂ (.var (.tail .head)) (.var .head))) callSafe
        (nodes, block, input) =
      law (drawStep (c := [Nodes, Rows])) drawStep_safe (row, nodes, nodes, block, ()) := by
    refine (law_of_meaning ?_).trans (growDraw_one nodes block row one)
    rw [meaning_call₂ growDraw growDraw_safe (Safe.var _) (Safe.var _), Safe.Values.var_apply,
      Safe.Values.var_apply]
    rfl
  rw [law_bind _ _ safe callSafe (Safe.ret entrySafe)]
  erw [called]
  refine (drawStep_bind (c := [Nodes, Rows]) row nodes (nodes, block, ()) _ (SFinite.unit _) fun node => ?_).trans
    (SFinite.bind_unit _)
  show law (Code.ret (entryOf.subst (call₂ (.var (.tail .head)) (.var .head)))) (Safe.ret entrySafe)
    (_, nodes, block, input) = SFinite.pure _ node
  rw [law_ret _ _ entrySafe]
  refine congrArg (SFinite.pure _) ?_
  rw [meaning_call₂ entryOf entryOf_safe (Safe.var _) (Safe.var _), Safe.Values.var_apply,
    Safe.Values.var_apply]
  exact entry_appended node _ row nodes block

/-- The step's parameters at a row whose mean against the nodes is known. -/
theorem stepParameters_at (row : (space RowTy).Carrier) (nodes : (space Nodes).Carrier)
    (block : (space Rows).Carrier) (mean : (space (.real .all)).Carrier)
    (reads : mean.val = add row.1.val (dot (reals (Space.Comparison.toAtomic listCarrier row.2.1))
      (reals (Space.Comparison.toAtomic listCarrier nodes)))) :
    Safe.Meaning.meaning (stepParameters (c := [Nodes, Rows])) stepParameters_safe
        (row, nodes, nodes, block, ()) = (mean, row.2.2) := by
  have carried := stepParameters_carried (c := [Nodes, Rows]) ⟨listCarrier, rowsCarrier, True.intro⟩
    stepParameters_safe row nodes (nodes, block, ())
  refine carried.trans ?_
  exact Prod.ext (Subtype.ext reads.symm) rfl

/-- **A Normal draw at a row grows the network.** A draw `normal mean scale`
whose mean is read as a row of the nodes (`RowAt`) is restated as growing the
nodes by that row and reading the entry it adds: the frame reads the nodes and
the block of one row as two more source variables. -/
theorem restates_row {b : Frame Δ Γ} {mean : Val Γ (.real .all)} {scale : Val Γ (.real .positive)}
    {reading : Val (b.latents ++ Δ) Nodes} {offset' : Val Δ (.real .all)}
    {coefficients' : Val Δ (.list (.real .all))} {scale' : Val Δ (.real .positive)}
    (readsScale : b.translate scale = some scale')
    (row : RowAt b mean reading offset' coefficients')
    (scaleSafe : Safe scale Measure.Set.univ := by safe)
    (scaleSafe' : Safe scale' Measure.Set.univ := by safe) :
    b.Restates .refl (.cons (.cons .refl)) (normal.subst (call₂ mean scale))
      (⟨b.latents, b.cells, .cons reading
        (.cons ((rowBlock.subst (call₃ offset' coefficients' scale')).rename (inBack b.latents)) b.reads)⟩ :
          Frame Δ (Nodes :: Rows :: Γ))
      grownEntry := fun safe => by
  have meanSafe := row.meanSafe
  have offsetSafe := row.offsetSafe
  have coefficientsSafe := row.coefficientsSafe
  have blockSafe : Safe (rowBlock.subst (call₃ offset' coefficients' scale')) Measure.Set.univ :=
    Safe.subst _ _ (images₃ offsetSafe coefficientsSafe scaleSafe') rowBlock_safe
  have grown : Frame.Defined (⟨b.latents, b.cells, .cons reading
      (.cons ((rowBlock.subst (call₃ offset' coefficients' scale')).rename (inBack b.latents)) b.reads)⟩ :
        Frame Δ (Nodes :: Rows :: Γ)) :=
    ⟨safe.cells, row.readingSafe safe, Safe.rename _ _ blockSafe, safe.reads⟩
  have sourceSafe : Safe (normal.subst (call₂ mean scale)) Measure.Set.univ :=
    Safe.subst _ _ (images₂ meanSafe scaleSafe) normal_safe
  refine ⟨grown, fun statementSafe => ⟨sourceSafe, fun residual => ?_⟩⟩
  rw [Drawn.bind_entry, Drawn.bind_entry]
  refine SFinite.bind_congr rfl fun latent => ?_
  show kept _ sourceSafe _ ((b.drawn safe).read (latent, residual)) =
    kept _ statementSafe _
      (Safe.Meaning.meaning reading (row.readingSafe safe) (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
        Safe.Meaning.meaning ((rowBlock.subst (call₃ offset' coefficients' scale')).rename (inBack b.latents))
          (Safe.rename _ _ blockSafe) (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
        (b.drawn safe).read (latent, residual))
  have one : Meaning.FirstOrder.List.decode
      (Safe.Meaning.meaning ((rowBlock.subst (call₃ offset' coefficients' scale')).rename (inBack b.latents))
        (Safe.rename _ _ blockSafe) (joinOf (Γ₀ := Δ) b.latents (latent, residual))) =
      [(Safe.Meaning.meaning offset' offsetSafe residual,
        (Safe.Meaning.meaning coefficients' coefficientsSafe residual,
          Space.Operations.binaryValue (BinaryOp.mul (d := .positive) (e := .positive) rfl)
            (Safe.Meaning.meaning scale' scaleSafe' residual,
              Safe.Meaning.meaning scale' scaleSafe' residual)))] := by
    rw [meaning_inBack _ blockSafe, meaning_call₃ rowBlock rowBlock_safe offsetSafe coefficientsSafe scaleSafe',
      rowBlock_at, grownRow_at]
  have same : law (normal.subst (call₂ mean scale)) sourceSafe
        ((b.drawn safe).read (latent, residual)) =
      law grownEntry statementSafe
        (Safe.Meaning.meaning reading (row.readingSafe safe) (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
          Safe.Meaning.meaning ((rowBlock.subst (call₃ offset' coefficients' scale')).rename (inBack b.latents))
            (Safe.rename _ _ blockSafe) (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
          (b.drawn safe).read (latent, residual)) := by
    rw [grownEntry_law statementSafe _ _ _ one,
      stepParameters_at _ _ _ _ (row.reads safe latent residual)]
    refine law_of_meaning ?_
    rw [meaning_call₂ normal normal_safe meanSafe scaleSafe,
      b.meaning_translate readsScale safe scaleSafe scaleSafe' latent residual, normal_at]
  rw [kept_apply, kept_apply]
  exact SFinite.bind_congr same fun _ => rfl

end RePPL.Inference.Marginal.Network
