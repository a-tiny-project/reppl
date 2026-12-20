module

public import RePPL.Inference.Marginal.Family
import RePPL.Ch.Meaning.Safe.Reading
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Moves
public import RePPL.Inference.Density.Distributions.GaussianVector
public import Probability.Measure.Integral.Density.Change

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.GaussianVector

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding RePPL.Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Distributions.GaussianVector.Update (ObservationTy evidenceFn collapseFn)
open RePPL.Distributions.GaussianVector.Network (RowTy networkDraw)
open RePPL.Distributions.GaussianVector.NetworkLaw (listCarrier rowCarrier toRow toRows
  networkDraw_safe networkDraw_law realList_measurable reals_measurable)
open RePPL.Inference.Density.Distributions.GaussianVector (gaussianAt gaussianAt_eval)
open RePPL.Distributions.Functions.List (reals realList dotFn dotFn_reals realList_reals reals_realList)
open RePPL.Ch.Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure lawMeasure_embed)

abbrev Rows : Ty := .list RowTy

abbrev Nodes : Ty := .list (.real .all)

abbrev rowsCarrier : Syntax.FirstOrder Rows := .list rowCarrier

abbrev seenCarrier : Syntax.FirstOrder ObservationTy := .product rowCarrier (.real .all)

/-- Samples a full vector of latent real variables once from the conditional
Gaussian belief network encoded by `rows`.

Each row stores an intercept, linear parent weights over earlier nodes, and a
positive variance. In a collapsed filter, `nodesDraw` runs once after
deterministic belief propagation finishes so posterior trajectories are drawn
conditionally from the exact filtered distribution. -/
@[reducible] ch def nodesDraw (rows : List (ℝ × (List ℝ × ℝ>0))) ⊢ Prob (List ℝ) :=
  networkDraw rows

/-- Evaluates the exact Gaussian observation density of a scalar measurement
`seen.2` given linear-Gaussian emission row `seen.1` and latent state vector
`nodes`. -/
@[reducible] ch def rowLikelihood (seen : (ℝ × (List ℝ × ℝ>0)) × ℝ) (nodes : List ℝ) ⊢ ℝ≥0 :=
  gaussianAt seen.2 (seen.1.1 + dotFn seen.1.2.1 nodes) seen.1.2.2

/-- Computes the exact predictive marginal likelihood (evidence factor) of a
noisy linear-Gaussian observation `seen` integrated over the current Gaussian
belief network `rows`.

Scoring the residual program by `rowsWeight` preserves the source model's exact
marginal likelihood without drawing latent states. -/
@[reducible] ch def rowsWeight (seen : (ℝ × (List ℝ × ℝ>0)) × ℝ)
    (rows : List (ℝ × (List ℝ × ℝ>0))) ⊢ ℝ≥0 :=
  toNNReal (evidenceFn rows seen)

/-- Conditions the Gaussian belief network `rows` on a noisy linear observation
`seen`, returning the exact updated posterior belief rows (a Kalman measurement
update). -/
@[reducible] ch def rowsMove (seen : (ℝ × (List ℝ × ℝ>0)) × ℝ)
    (rows : List (ℝ × (List ℝ × ℝ>0))) ⊢ List (ℝ × (List ℝ × ℝ>0)) :=
  collapseFn rows seen

/-- Fuses a noisy linear-Gaussian observation `seen` into the current Gaussian
belief network `rows` in one pass, returning both the exact predictive marginal
likelihood (`ℝ≥0`) and the conditioned posterior belief rows.

In `#program` output for a collapsed Kalman filter, `rowsUpdate` performs the
exact Bayesian measurement update together with the evidence score needed to
preserve total mass. -/
@[reducible] ch def rowsUpdate (seen : (ℝ × (List ℝ × ℝ>0)) × ℝ)
    (rows : List (ℝ × (List ℝ × ℝ>0))) ⊢ ℝ≥0 × List (ℝ × (List ℝ × ℝ>0)) :=
  RePPL.Distributions.GaussianVector.Update.updateFn rows seen

theorem nodesDraw_safe : Safe nodesDraw Measure.Set.univ := networkDraw_safe (Safe.var _)

theorem rowLikelihood_pure : Pure rowLikelihood := rfl

theorem rowsWeight_pure : Pure rowsWeight := Moves.weightRows_pure rfl rfl

theorem rowsMove_pure : Pure rowsMove := Moves.updateRows_pure rfl rfl

theorem rowsUpdate_pure : Pure rowsUpdate := Moves.stepRows_pure rfl rfl

theorem rowLikelihood_safe : Safe rowLikelihood Measure.Set.univ := Safe.of_pure rowLikelihood_pure _

theorem rowsWeight_safe : Safe rowsWeight Measure.Set.univ := Safe.of_pure rowsWeight_pure _

theorem rowsMove_safe : Safe rowsMove Measure.Set.univ := Safe.of_pure rowsMove_pure _

theorem rowsUpdate_safe : Safe rowsUpdate Measure.Set.univ := Safe.of_pure rowsUpdate_pure _

noncomputable def networkCell : CellFamily Rows Nodes ObservationTy where
  draw := nodesDraw
  drawSafe := nodesDraw_safe
  likelihood := rowLikelihood
  weight := rowsWeight
  move := rowsMove
  likelihoodSafe := rowLikelihood_safe
  weightSafe := rowsWeight_safe
  moveSafe := rowsMove_safe

noncomputable def rowsOf (statistic : (space Rows).Carrier) : Law.Rows :=
  denoteDecode base RowTy (Space.Comparison.toAtomic rowsCarrier statistic)

noncomputable def seenOf (observation : (space ObservationTy).Carrier) : Law.Seen :=
  Space.Comparison.toAtomic seenCarrier observation

noncomputable def nodesLaw (statistic : (space Rows).Carrier) :
    Probability.Measure.Measure listCarrier.space :=
  (Law.relate (rowsOf statistic)).map realList realList_measurable

theorem nodesDraw_reading (statistic : (space Rows).Carrier) :
    lawMeasure .sfin listCarrier (networkCell.drawLaw statistic) = nodesLaw statistic := by
  show lawMeasure .sfin listCarrier
    (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning nodesDraw nodesDraw_safe (statistic, ()))) = _
  rw [lawMeasure_embed]
  refine (networkDraw_law (c := [Rows])
    (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro) (.var .head)
    (Safe.var _) nodesDraw_safe (statistic, ())).trans ?_
  unfold nodesLaw
  rw [Law.relate_eq, Safe.Values.var_apply]
  unfold toRows rowsOf
  rw [Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode, List.map_map]
  rfl

theorem rowLikelihood_eval (nodes : (Ty.list (.real .all)).denote base) (seen : Law.Seen) :
    Real.ENNReal.finite (rowLikelihood.eval base rowLikelihood_pure (nodes, seen, ())) =
      Law.likelihood seen (reals nodes) := by
  have evaluated := gaussianAt_eval (c := [Nodes, ObservationTy]) (ch% seen, nodes ⊢ seen.2)
    (ch% seen, nodes ⊢ seen.1.1 + dotFn seen.1.2.1 nodes) (ch% seen, nodes ⊢ seen.1.2.2)
    rowLikelihood_pure (nodes, seen, ())
  refine (congrArg Real.ENNReal.finite evaluated).trans ?_
  unfold Law.likelihood
  simp only [phrase_eval, Var.get, BinaryOp.eval, dotFn_reals]
  rfl

theorem likelihoodAt_reading (observation : (space ObservationTy).Carrier)
    (entry : (Ty.list (.real .all)).denote base) :
    networkCell.likelihoodAt observation (Space.Comparison.ofAtomic listCarrier entry) =
      Law.likelihood (seenOf observation) (reals entry) := by
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons listCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) seenCarrier True.intro))
    (.real .nonneg) rowLikelihood rowLikelihood_pure rowLikelihood_safe
    (Space.Comparison.ofAtomic listCarrier entry, observation, ())
  refine (congrArg Real.ENNReal.finite carried).trans ?_
  refine Eq.trans ?_ (rowLikelihood_eval entry (seenOf observation))
  show Real.ENNReal.finite (rowLikelihood.eval base rowLikelihood_pure
    (Space.Comparison.toAtomic listCarrier (Space.Comparison.ofAtomic listCarrier entry),
      seenOf observation, ())) = _
  rw [Space.Comparison.toAtomic_ofAtomic]

theorem weightAt_reading (observation : (space ObservationTy).Carrier)
    (statistic : (space Rows).Carrier) :
    networkCell.weightAt observation statistic =
      Real.ENNReal.finite (Law.evidence (rowsOf statistic) (seenOf observation)) := by
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) seenCarrier True.intro))
    (.real .nonneg) rowsWeight rowsWeight_pure rowsWeight_safe (statistic, observation, ())
  refine (congrArg Real.ENNReal.finite carried).trans ?_
  have evaluated := Moves.weightRows_eval (context := [Rows, ObservationTy]) (rows := .var .head)
    (seen := .var (.tail .head)) rfl rfl
    (Space.Comparison.toAtomic rowsCarrier statistic, seenOf observation, ())
  simp only [phrase_eval, Var.get] at evaluated
  exact congrArg Real.ENNReal.finite evaluated

theorem moveAt_reading (observation : (space ObservationTy).Carrier)
    (statistic : (space Rows).Carrier) :
    rowsOf (networkCell.moveAt observation statistic) =
      Law.collapse (rowsOf statistic) (seenOf observation) := by
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) seenCarrier True.intro))
    rowsCarrier rowsMove rowsMove_pure rowsMove_safe (statistic, observation, ())
  show denoteDecode base RowTy (Space.Comparison.toAtomic rowsCarrier
    (Safe.Meaning.meaning rowsMove rowsMove_safe (statistic, observation, ()))) = _
  rw [carried]
  have evaluated := Moves.updateRows_eval (context := [Rows, ObservationTy]) (rows := .var .head)
    (seen := .var (.tail .head)) rfl rfl
    (Space.Comparison.toAtomic rowsCarrier statistic, seenOf observation, ())
  simp only [phrase_eval, Var.get] at evaluated
  refine (congrArg (denoteDecode base RowTy) evaluated).trans ?_
  exact denoteDecode_encode base RowTy (Law.collapse (rowsOf statistic) (seenOf observation))

theorem rowsUpdate_fst_eq (statistic : (space Rows).Carrier)
    (observation : (space ObservationTy).Carrier) :
    (Safe.Meaning.meaning rowsUpdate rowsUpdate_safe (statistic, observation, ())).1 =
      Safe.Meaning.meaning networkCell.weight networkCell.weightSafe (statistic, observation, ()) := by
  have carriedU := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) seenCarrier True.intro))
    (Syntax.FirstOrder.product (.real .nonneg) rowsCarrier) rowsUpdate rowsUpdate_pure rowsUpdate_safe
    (statistic, observation, ())
  have carriedW := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) seenCarrier True.intro))
    (.real .nonneg) rowsWeight rowsWeight_pure rowsWeight_safe (statistic, observation, ())
  have evalU := Moves.stepRows_eval (context := [Rows, ObservationTy]) (rows := .var .head)
    (seen := .var (.tail .head)) rfl rfl
    (Space.Comparison.toAtomic rowsCarrier statistic, seenOf observation, ())
  have evalW := Moves.weightRows_eval (context := [Rows, ObservationTy]) (rows := .var .head)
    (seen := .var (.tail .head)) rfl rfl
    (Space.Comparison.toAtomic rowsCarrier statistic, seenOf observation, ())
  simp only [phrase_eval, Var.get] at evalU evalW
  have eqAtom : Space.Comparison.toAtomic (.real .nonneg)
        (Safe.Meaning.meaning rowsUpdate rowsUpdate_safe (statistic, observation, ())).1 =
      Space.Comparison.toAtomic (.real .nonneg)
        (Safe.Meaning.meaning rowsWeight rowsWeight_safe (statistic, observation, ())) := by
    change (Space.Comparison.toAtomic (Syntax.FirstOrder.product (.real .nonneg) rowsCarrier)
      (Safe.Meaning.meaning rowsUpdate rowsUpdate_safe (statistic, observation, ()))).1 = _
    rw [carriedU, carriedW]
    exact (congrArg Prod.fst evalU).trans evalW.symm
  have back := congrArg (Space.Comparison.ofAtomic (.real .nonneg)) eqAtom
  rwa [Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic] at back

theorem rowsUpdate_snd_eq (statistic : (space Rows).Carrier)
    (observation : (space ObservationTy).Carrier) :
    (Safe.Meaning.meaning rowsUpdate rowsUpdate_safe (statistic, observation, ())).2 =
      Safe.Meaning.meaning networkCell.move networkCell.moveSafe (statistic, observation, ()) := by
  have carriedU := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) seenCarrier True.intro))
    (Syntax.FirstOrder.product (.real .nonneg) rowsCarrier) rowsUpdate rowsUpdate_pure rowsUpdate_safe
    (statistic, observation, ())
  have carriedM := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) seenCarrier True.intro))
    rowsCarrier rowsMove rowsMove_pure rowsMove_safe (statistic, observation, ())
  have evalU := Moves.stepRows_eval (context := [Rows, ObservationTy]) (rows := .var .head)
    (seen := .var (.tail .head)) rfl rfl
    (Space.Comparison.toAtomic rowsCarrier statistic, seenOf observation, ())
  have evalM := Moves.updateRows_eval (context := [Rows, ObservationTy]) (rows := .var .head)
    (seen := .var (.tail .head)) rfl rfl
    (Space.Comparison.toAtomic rowsCarrier statistic, seenOf observation, ())
  simp only [phrase_eval, Var.get] at evalU evalM
  have eqAtom : Space.Comparison.toAtomic rowsCarrier
        (Safe.Meaning.meaning rowsUpdate rowsUpdate_safe (statistic, observation, ())).2 =
      Space.Comparison.toAtomic rowsCarrier
        (Safe.Meaning.meaning rowsMove rowsMove_safe (statistic, observation, ())) := by
    change (Space.Comparison.toAtomic (Syntax.FirstOrder.product (.real .nonneg) rowsCarrier)
      (Safe.Meaning.meaning rowsUpdate rowsUpdate_safe (statistic, observation, ()))).2 = _
    rw [carriedU, carriedM]
    exact (congrArg Prod.snd evalU).trans evalM.symm
  have back := congrArg (Space.Comparison.ofAtomic rowsCarrier) eqAtom
  rwa [Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic] at back

theorem relate_weighted (rows : Law.Rows) (seen : Law.Seen) :
    (Law.relate rows).withDensity (Law.likelihood seen) =
      Probability.Measure.Measure.smul (Real.ENNReal.finite (Law.evidence rows seen))
        (Law.relate (Law.collapse rows seen)) := by
  have updated := Law.relate_update rows seen
  rwa [Probability.Measure.Measure.bind_scaled (Law.relate rows) (Law.likelihood_measurable seen)
      (laws := Probability.Measure.Kernel.deterministic (fun latent => latent)
        (Probability.Measure.MeasurableMap.identity Law.Nodes))
      (Law.observeKernel_apply seen),
    Probability.Measure.Measure.bind_deterministic, Probability.Measure.Measure.map_id] at updated

/-- Certifies exact multivariate Gaussian Bayes conditioning for the belief
network family `networkCell`: reweighting `nodesDraw rows` by a linear-Gaussian
observation density `rowLikelihood seen` equals scoring by the exact predictive
marginal likelihood `rowsWeight` and drawing from the conditioned rows
`rowsMove`.

Discharges `CellFamily.Absorbs` for `networkCell`. -/
theorem networkCell_absorbs : networkCell.Absorbs :=
  networkCell.absorbs_of_reading listCarrier nodesDraw_reading fun statistic observation => by
    have reads : (fun entry => networkCell.likelihoodAt observation
          (Space.Comparison.ofAtomic listCarrier entry)) =
        fun entry => Law.likelihood (seenOf observation) (reals entry) :=
      funext fun entry => likelihoodAt_reading observation entry
    have pulled : (fun latent =>
          Law.likelihood (seenOf observation) (reals (realList latent))) =
        Law.likelihood (seenOf observation) :=
      funext fun latent => congrArg _ (reals_realList latent)
    refine (congrArg (Probability.Measure.Measure.withDensity _) reads).trans ?_
    rw [weightAt_reading]
    unfold nodesLaw
    rw [moveAt_reading,
      ← Probability.Measure.Measure.map_withDensity (Law.relate (rowsOf statistic)) realList
        realList_measurable
        (density := fun entry => Law.likelihood (seenOf observation) (reals entry))
        (Probability.Measure.ENNRealMeasurable.comp (Law.likelihood_measurable (seenOf observation))
          reals_measurable),
      pulled, relate_weighted, Probability.Measure.Measure.map_smul]

end RePPL.Inference.Marginal.Distributions.GaussianVector
