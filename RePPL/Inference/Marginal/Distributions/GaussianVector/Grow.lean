module

public import RePPL.Inference.Marginal.Distributions.GaussianVector
public import RePPL.Inference.Marginal.Frame.Extend.Reading
public import RePPL.Ch.Meaning.Retry.WithinKernel
import RePPL.Ch.Meaning.Safe.Reading
import RePPL.Ch.Syntax.EvalSimp
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.GaussianVector

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding RePPL.Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Inference.Marginal.Frame.Extend.Reading (parentFirst childFirst parentFirst_apply
  childFirst_apply flips_of_reading)
open RePPL.Distributions.GaussianVector.Update (ObservationTy)
open RePPL.Distributions.GaussianVector.Network (RowTy networkDraw drawStep)
open RePPL.Distributions.GaussianVector.NetworkLaw (listCarrier rowCarrier toRow toRows
  realList_measurable reals_measurable readReals readReals_measurable drawStep_safe rest_law)
open RePPL.Distributions.Functions.List (reals realList realList_reals reals_realList appendFn takeAlongFn
  takeAlongFn_eval)
open RePPL.Ch.Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure lawMeasure_embed toAtomic_measurable)
open RePPL.Ch.Meaning.Retry.WithinKernel (lawMeasure_unit)

section Block

variable {c : Ctx}

def blockDraw (nodes : Val c Nodes) (block : Val c Rows) : Code c .prob Nodes :=
  Syntax.Core.Code.foldM (Phrase.ret nodes) drawStep block

theorem blockDraw_safe {nodes : Val c Nodes} {block : Val c Rows}
    (nodesSafe : Safe nodes Measure.Set.univ) (blockSafe : Safe block Measure.Set.univ) :
    Safe (blockDraw nodes block) Measure.Set.univ :=
  Meaning.Fold.Rule.Fold.foldM_safe (Safe.ret nodesSafe) drawStep_safe blockSafe

theorem blockDraw_pushed (evidence : Carrier.Space.FirstOrderContext c) (nodes : Val c Nodes)
    (block : Val c Rows) (nodesSafe : Safe nodes Measure.Set.univ)
    (blockSafe : Safe block Measure.Set.univ) (safe : Safe (blockDraw nodes block) Measure.Set.univ)
    (input : (environment c).Carrier) :
    (lawMeasure .prob listCarrier (Safe.Meaning.meaning (blockDraw nodes block) safe input)).map
        reals reals_measurable =
      Probability.Analysis.Gaussian.restKernel
        (toRows (Meaning.FirstOrder.List.decode (Safe.Meaning.meaning block blockSafe input)))
        (readReals (Safe.Meaning.meaning nodes nodesSafe input)) := by
  rw [Meaning.FirstOrder.Values.lawMeasure_eq]
  refine (Measure.Measure.map_comp _ (Space.Comparison.toAtomic listCarrier) reals
    (toAtomic_measurable listCarrier) reals_measurable).trans ?_
  have folded := Meaning.Fold.Rule.foldM_embed (Phrase.ret nodes) drawStep block safe
    (Safe.ret nodesSafe) drawStep_safe blockSafe input
  unfold blockDraw at safe ⊢
  rw [folded]
  refine (rest_law evidence drawStep_safe input _ _).trans ?_
  rw [Meaning.Fold.Laws.ret_everywhere]
  change (toRows (Meaning.FirstOrder.List.decode (Safe.Meaning.meaning block blockSafe input))).foldl
      Probability.Analysis.Gaussian.appendLaw
      ((Space.Monad.Laws.embed .prob (space Nodes)
        (Space.Monad.Laws.unit .prob _ (Safe.Meaning.meaning nodes nodesSafe input))).val.map
          readReals readReals_measurable) = _
  rw [Meaning.Space.Laws.embed_unit, QuasiBorel.SFinite.pure_val, Measure.Measure.map_dirac,
    Probability.Analysis.Gaussian.foldl_appendLaw, Measure.Measure.dirac_bind]

theorem blockDraw_law (evidence : Carrier.Space.FirstOrderContext c) (nodes : Val c Nodes)
    (block : Val c Rows) (nodesSafe : Safe nodes Measure.Set.univ)
    (blockSafe : Safe block Measure.Set.univ) (safe : Safe (blockDraw nodes block) Measure.Set.univ)
    (input : (environment c).Carrier) :
    lawMeasure .prob listCarrier (Safe.Meaning.meaning (blockDraw nodes block) safe input) =
      (Probability.Analysis.Gaussian.restKernel
        (toRows (Meaning.FirstOrder.List.decode (Safe.Meaning.meaning block blockSafe input)))
        (readReals (Safe.Meaning.meaning nodes nodesSafe input))).map
          realList realList_measurable := by
  rw [← blockDraw_pushed evidence nodes block nodesSafe blockSafe safe input,
    Measure.Measure.map_comp,
    Measure.Measure.map_congr_function _ _ (Measure.MeasurableMap.identity _)
      (funext realList_reals),
    Measure.Measure.map_id]

end Block

@[reducible] ch def growDraw (block : List (ℝ × (List ℝ × ℝ>0))) (nodes : List ℝ) ⊢
    Prob (List ℝ) :=
  blockDraw nodes block

@[reducible] ch def frontOf (given : List (ℝ × (List ℝ × ℝ>0)) × List ℝ) ⊢ List ℝ :=
  takeAlongFn given.1 given.2

def frontDraw : Code [.product Rows Nodes] .prob Nodes := ch% pure frontOf

/-- Advances a Gaussian belief network by appending linear-Gaussian transition
rows `block` onto the current belief state `rows` (a Kalman prediction step).

Returns the extended joint belief rows together with the previous rows needed
if earlier states are conditionally read back. -/
@[reducible] ch def growRows (block : List (ℝ × (List ℝ × ℝ>0)))
    (rows : List (ℝ × (List ℝ × ℝ>0))) ⊢
    List (ℝ × (List ℝ × ℝ>0)) × List (ℝ × (List ℝ × ℝ>0)) :=
  let current := rows
  (appendFn current block, current)

theorem growDraw_safe : Safe growDraw Measure.Set.univ :=
  blockDraw_safe (Safe.var _) (Safe.var _)

theorem frontOf_pure : Pure frontOf := rfl

theorem growRows_pure : Pure growRows := rfl

theorem frontOf_safe : Safe frontOf Measure.Set.univ := Safe.of_pure frontOf_pure _

theorem frontDraw_safe : Safe frontDraw Measure.Set.univ := Safe.ret frontOf_safe

theorem growRows_safe : Safe growRows Measure.Set.univ := Safe.of_pure growRows_pure _

noncomputable def growChain : Chain networkCell.toDrawFamily Rows Nodes where
  rootStat := Rows
  condStat := Rows
  root := networkCell.toDrawFamily
  cond := ⟨frontDraw, frontDraw_safe⟩
  kernel := growDraw
  extend := growRows
  kernelSafe := growDraw_safe
  extendSafe := growRows_safe

theorem growRows_reading (statistic parameter : (space Rows).Carrier) :
    Space.Comparison.toAtomic (Syntax.FirstOrder.product rowsCarrier rowsCarrier)
        (growChain.extendAt statistic parameter) =
      (Moves.entryFn (Space.Comparison.toAtomic rowsCarrier statistic)
          (Space.Comparison.toAtomic rowsCarrier parameter),
        Space.Comparison.toAtomic rowsCarrier statistic) := by
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
    (Syntax.FirstOrder.product rowsCarrier rowsCarrier) growRows growRows_pure growRows_safe
    (statistic, parameter, ())
  refine carried.trans ?_
  have evaluated := Moves.entryRows_eval (context := [Rows, Rows, Rows]) (rows := .var .head)
    (block := .var (.tail (.tail .head))) rfl rfl
    (Space.Comparison.toAtomic rowsCarrier statistic,
      Space.Comparison.toAtomic rowsCarrier statistic,
      Space.Comparison.toAtomic rowsCarrier parameter, ())
  show growRows.eval base growRows_pure
    (Space.Comparison.toAtomic rowsCarrier statistic,
      Space.Comparison.toAtomic rowsCarrier parameter, ()) = _
  simp only [phrase_eval, Var.get, Ty.share]
  simp only [Moves.entryRows, phrase_eval, Var.get] at evaluated
  rw [evaluated]

theorem root_rows (statistic parameter : (space Rows).Carrier) :
    rowsOf (growChain.extendAt statistic parameter).1 = rowsOf statistic ++ rowsOf parameter := by
  have read := congrArg Prod.fst (growRows_reading statistic parameter)
  unfold rowsOf
  refine (congrArg (denoteDecode base RowTy) read).trans ?_
  exact denoteDecode_encode base RowTy _

theorem cond_rows (statistic parameter : (space Rows).Carrier) :
    rowsOf (growChain.extendAt statistic parameter).2 = rowsOf statistic :=
  congrArg (denoteDecode base RowTy) (congrArg Prod.snd (growRows_reading statistic parameter))

theorem growDraw_reading (parameter : (space Rows).Carrier) (entry : Nodes.denote base) :
    lawMeasure .sfin listCarrier
        (growChain.kernelAt parameter (Space.Comparison.ofAtomic listCarrier entry)) =
      (Law.blockKernel (rowsOf parameter) (reals entry)).map realList realList_measurable := by
  rw [Chain.kernelAt_apply]
  show lawMeasure .sfin listCarrier
    (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning growDraw growDraw_safe
      (Space.Comparison.ofAtomic listCarrier entry, parameter, ()))) = _
  rw [lawMeasure_embed]
  refine (blockDraw_law (c := [Nodes, Rows])
    (Carrier.Space.FirstOrderContext.cons listCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
    (.var .head) (.var (.tail .head)) (Safe.var _) (Safe.var _) growDraw_safe
    (Space.Comparison.ofAtomic listCarrier entry, parameter, ())).trans ?_
  rw [Safe.Values.var_apply, Safe.Values.var_apply]
  unfold toRows rowsOf Law.blockKernel readReals
  rw [Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode, List.map_map]
  show (Probability.Analysis.Gaussian.restKernel _
    (reals (Space.Comparison.toAtomic listCarrier
      (Space.Comparison.ofAtomic listCarrier entry)))).map realList realList_measurable = _
  rw [Space.Comparison.toAtomic_ofAtomic]
  rfl

theorem frontOf_eval (rows : Rows.denote base) (nodes : Nodes.denote base) :
    reals (frontOf.eval base frontOf_pure ((rows, nodes), ())) =
      (reals nodes).take (denoteDecode base RowTy rows).length := by
  have taken := takeAlongFn_eval (c := [.product Rows Nodes]) (α := .real .all) (β := RowTy)
    ((rows, nodes), ()) rfl rows nodes
  simp only [phrase_eval, Var.get]
  unfold reals
  rw [taken, List.map_take]

theorem frontDraw_reading (statistic : (space Rows).Carrier) (entry : Nodes.denote base) :
    lawMeasure .sfin listCarrier
        (growChain.condAt statistic (Space.Comparison.ofAtomic listCarrier entry)) =
      Measure.Measure.dirac listCarrier.space
        (realList ((reals entry).take (rowsOf statistic).length)) := by
  show lawMeasure .sfin listCarrier
    (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Phrase.ret frontOf) (Safe.ret frontOf_safe)
      ((statistic, Space.Comparison.ofAtomic listCarrier entry), ()))) = _
  rw [Meaning.Fold.Laws.ret_everywhere, Meaning.Space.Laws.embed_unit]
  refine (lawMeasure_unit listCarrier _).trans (congrArg (Measure.Measure.dirac _) ?_)
  have carried := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons (context := [])
      (Syntax.FirstOrder.product rowsCarrier listCarrier) True.intro)
    listCarrier frontOf frontOf_pure frontOf_safe
    ((statistic, Space.Comparison.ofAtomic listCarrier entry), ())
  refine carried.trans ?_
  refine (realList_reals _).symm.trans (congrArg realList ?_)
  show reals (frontOf.eval base frontOf_pure
    ((Space.Comparison.toAtomic rowsCarrier statistic,
      Space.Comparison.toAtomic listCarrier (Space.Comparison.ofAtomic listCarrier entry)), ())) = _
  rw [Space.Comparison.toAtomic_ofAtomic]
  exact frontOf_eval _ entry

theorem root_reading (statistic parameter : (space Rows).Carrier) :
    lawMeasure .sfin listCarrier
        (growChain.root.drawLaw (growChain.extendAt statistic parameter).1) =
      (Law.relate (rowsOf statistic ++ rowsOf parameter)).map realList realList_measurable :=
  (nodesDraw_reading _).trans
    (congrArg (fun rows => (Law.relate rows).map realList realList_measurable)
      (root_rows statistic parameter))

theorem cond_reading (statistic parameter : (space Rows).Carrier) (entry : Nodes.denote base) :
    lawMeasure .sfin listCarrier
        (growChain.condAt (growChain.extendAt statistic parameter).2
          (Space.Comparison.ofAtomic listCarrier entry)) =
      Measure.Measure.dirac listCarrier.space
        (realList ((reals entry).take (rowsOf statistic).length)) :=
  (frontDraw_reading _ entry).trans
    (congrArg (fun rows : Law.Rows => Measure.Measure.dirac listCarrier.space
      (realList ((reals entry).take rows.length))) (cond_rows statistic parameter))

/-- Certifies exact forward-backward equivalence for extending a Gaussian belief
network by appending transition rows: drawing parent states then child states
has the same joint distribution as drawing from the extended belief rows and
projecting back the prefix.

Discharges `Chain.Flips` for `growChain`. -/
theorem growChain_flips : growChain.Flips := fun statistic parameter => by
  refine flips_of_reading listCarrier listCarrier ?_
  refine (congrArg (fun measure : Measure.Measure listCarrier.space =>
    measure.bind (parentFirst listCarrier listCarrier (growChain.kernelAt parameter)))
    (nodesDraw_reading statistic)).trans ?_
  refine Eq.trans ?_ (congrArg (fun measure : Measure.Measure listCarrier.space =>
    measure.bind (childFirst listCarrier listCarrier
      (growChain.condAt (growChain.extendAt statistic parameter).2)))
    (root_reading statistic parameter)).symm
  show ((Law.relate (rowsOf statistic)).map realList realList_measurable).bind _ = _
  rw [← Law.relate_entry, Measure.Measure.bind_map, Measure.Measure.bind_map,
    Measure.Measure.bind_assoc]
  refine Measure.Measure.bind_congr_ae _
    ((Law.relate_length (rowsOf statistic)).mono fun front sized => ?_)
  show parentFirst listCarrier listCarrier (growChain.kernelAt parameter) (realList front) =
    (Law.blockKernel (rowsOf parameter) front).bind
      ((childFirst listCarrier listCarrier
        (growChain.condAt (growChain.extendAt statistic parameter).2)).precomp
          realList realList_measurable)
  rw [parentFirst_apply, growDraw_reading, reals_realList, Measure.Measure.map_comp]
  refine (Measure.Measure.bind_deterministic _ _ _).symm.trans ?_
  refine Measure.Measure.bind_congr_ae _
    ((Law.blockKernel_starts (rowsOf parameter) front).mono fun grown starts => ?_)
  show Measure.Measure.dirac _ (realList grown, realList front) =
    childFirst listCarrier listCarrier
      (growChain.condAt (growChain.extendAt statistic parameter).2) (realList grown)
  rw [childFirst_apply, cond_reading, Measure.Measure.map_dirac, reals_realList]
  obtain ⟨rest, rfl⟩ := starts
  rw [List.take_left' sized]

end RePPL.Inference.Marginal.Distributions.GaussianVector

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
