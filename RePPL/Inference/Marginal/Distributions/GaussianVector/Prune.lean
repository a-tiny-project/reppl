module

public import RePPL.Inference.Marginal.Distributions.GaussianVector.Fit
public import RePPL.Inference.Marginal.Distributions.GaussianVector.Newest
import RePPL.Ch.Meaning.Safe.Reading
import RePPL.Inference.Marginal.Frame.Extend.Reading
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

/-!
# The newest nodes of a network of a fixed number of nodes

`dropFront turn` is a node list without its first `turn` nodes. The network of
`keep + turn` nodes, carried along it, is the network of `keep` nodes at the
statistic `newestFit keep (keep + turn)` (`fitDraws_newest`): the rows of the
newest `keep` nodes with the older ones integrated out, as `newestChain`
reads them. The node counts are numerals, so the function drops a fixed
front and a node read at a fixed place stays a node read at a fixed place.
-/

namespace RePPL.Inference.Marginal.Distributions.GaussianVector

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding RePPL.Ch.Carrier.Base
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Ch.Meaning.Square (Flips.forward)
open RePPL.Distributions.GaussianVector.Network (RowTy)
open RePPL.Distributions.GaussianVector.NetworkLaw (listCarrier realList_measurable)
open RePPL.Distributions.Functions.List (reals realList realList_reals reals_realList dropAlongFn dropAlongFn_eval)
open RePPL.Ch.Surface.Derived.ListLaw (denoteEncode denoteDecode)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure lawMeasure_injective)
open RePPL.Ch.Meaning.Retry.Kernel (lawMeasure_bind_reading)
open RePPL.Ch.Meaning.Reading.LawOn (readKernel readKernel_apply)

def dropFront (turn : Nat) : Val [Nodes] Nodes :=
  let lengths : Val [Nodes] (.list (.real .all)) := ruler turn
  let nodes : Val [Nodes] Nodes := .var .head
  ch% dropAlongFn lengths nodes

theorem dropFront_pure (turn : Nat) : Syntax.Core.Pure (dropFront turn) :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl, ruler_pure turn⟩, rfl⟩

theorem dropFront_safe (turn : Nat) : Safe (dropFront turn) Measure.Set.univ :=
  Safe.of_pure (dropFront_pure turn) _

theorem dropFront_decode (turn : Nat) (nodes : Nodes.denote base)
    (pure : Syntax.Core.Pure (dropFront turn)) :
    denoteDecode base (.real .all) ((dropFront turn).eval base pure (nodes, ())) =
      (denoteDecode base (.real .all) nodes).drop turn := by
  have dropped := dropAlongFn_eval (c := [Nodes]) (α := .real .all) (β := .real .all) (nodes, ()) rfl
    ((ruler (c := [Nodes]) turn).eval base (ruler_pure turn) (nodes, ())) nodes
  rw [ruler_length (c := [Nodes]) (nodes, ()) turn] at dropped
  revert pure
  unfold dropFront
  intro pure
  simp only [phrase_eval, Var.get]
  exact dropped

theorem dropFront_reals (turn : Nat) (nodes : Nodes.denote base) :
    reals ((dropFront turn).eval base (dropFront_pure turn) (nodes, ())) = (reals nodes).drop turn := by
  unfold reals
  rw [dropFront_decode, List.map_drop]

noncomputable def dropAt (turn : Nat) : Hom (space Nodes) (space Nodes) :=
  Hom.comp (Safe.Meaning.meaning (dropFront turn) (dropFront_safe turn))
    (Space.pair (Hom.identity _) (Hom.constant _ (environment []) ()))

theorem dropAt_atomic (turn : Nat) (nodes : (space Nodes).Carrier) :
    Space.Comparison.toAtomic listCarrier (dropAt turn nodes) =
      (dropFront turn).eval base (dropFront_pure turn)
        (Space.Comparison.toAtomic listCarrier nodes, ()) :=
  Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons (context := []) listCarrier True.intro)
    listCarrier (dropFront turn) (dropFront_pure turn) (dropFront_safe turn) (nodes, ())

/-- Two kernels that agree at node lists of one entry per row bind the
network's law to one law. -/
theorem bind_congr_counted (statistic : (space Rows).Carrier)
    (first second : Hom (space Nodes) (SFinite.object (space Nodes)))
    (agree : ∀ nodes : (space Nodes).Carrier,
      (reals (Space.Comparison.toAtomic listCarrier nodes)).length = (rowsOf statistic).length →
        first nodes = second nodes) :
    SFinite.bind (networkCell.drawLaw statistic) first =
      SFinite.bind (networkCell.drawLaw statistic) second := by
  apply lawMeasure_injective .sfin listCarrier
  refine (lawMeasure_bind_reading listCarrier listCarrier _ first
    (readKernel listCarrier listCarrier first) (readKernel_apply _ _ _)).trans ?_
  refine Eq.trans ?_ (lawMeasure_bind_reading listCarrier listCarrier _ second
    (readKernel listCarrier listCarrier second) (readKernel_apply _ _ _)).symm
  rw [nodesDraw_reading]
  unfold nodesLaw
  rw [Measure.Measure.bind_map, Measure.Measure.bind_map]
  refine Measure.Measure.bind_congr_ae _
    ((Law.relate_length (rowsOf statistic)).mono fun front counted => ?_)
  show readKernel listCarrier listCarrier first (realList front) =
    readKernel listCarrier listCarrier second (realList front)
  rw [readKernel_apply, readKernel_apply]
  refine congrArg (lawMeasure .sfin listCarrier) (agree _ ?_)
  rw [Space.Comparison.toAtomic_ofAtomic, reals_realList]
  exact counted

/-- The newest nodes of a list of `keep + turn` nodes are the list without its
first `turn`. -/
theorem newest_kernel (keep turn : Nat) (parameter : (space Rows).Carrier)
    (block : (rowsOf parameter).length = keep) (nodes : (space Nodes).Carrier)
    (counted : (reals (Space.Comparison.toAtomic listCarrier nodes)).length = keep + turn) :
    newestChain.kernelAt parameter nodes = SFinite.pure (space Nodes) (dropAt turn nodes) := by
  refine (newestChain.kernelAt_apply parameter nodes).trans ?_
  refine (law_ret newestOf newestChain.kernelSafe newestOf_safe (nodes, parameter, ())).trans
    (congrArg (SFinite.pure _) ?_)
  have left := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons listCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro))
    listCarrier newestOf newestOf_pure newestOf_safe (nodes, parameter, ())
  have atomic : Space.Comparison.toAtomic listCarrier
        (Safe.Meaning.meaning newestOf newestOf_safe (nodes, parameter, ())) =
      Space.Comparison.toAtomic listCarrier (dropAt turn nodes) := by
    rw [dropAt_atomic]
    refine left.trans ?_
    refine (realList_reals _).symm.trans ((congrArg realList ?_).trans (realList_reals _))
    show reals (newestOf.eval base newestOf_pure
      (Space.Comparison.toAtomic listCarrier nodes,
        Space.Comparison.toAtomic rowsCarrier parameter, ())) = _
    refine (newestOf_eval _ _).trans ?_
    rw [dropFront_reals, counted]
    have sized : (denoteDecode base RowTy (Space.Comparison.toAtomic rowsCarrier parameter)).length =
        keep := block
    rw [sized]
    congr 1
    omega
  have back := congrArg (Space.Comparison.ofAtomic listCarrier) atomic
  rwa [Space.Comparison.ofAtomic_toAtomic, Space.Comparison.ofAtomic_toAtomic] at back

/-- Analytically marginalizes out the oldest latent rows of a Gaussian belief
network (as many rows as `budget` has entries), propagating their covariances
into the remaining active rows so a state-space filter keeps a fixed state size
across arbitrary horizons.

In `#program` output for a collapsed Kalman filter, `dropRows` eliminates the
previous time step once the next time step has been predicted. -/
@[reducible] ch def dropRows (budget : List ℝ) (rows : List (ℝ × (List ℝ × ℝ>0))) ⊢
    List (ℝ × (List ℝ × ℝ>0)) :=
  dropFrontRowsFn budget rows

theorem dropRows_pure : Syntax.Core.Pure dropRows :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨dropFrontRowsFn_pure, rfl⟩, rfl⟩

theorem dropRows_safe : Safe dropRows Measure.Set.univ := Safe.of_pure dropRows_pure _

def dropGiven (keep count : Nat) : Substitution [Rows, .list (.real .all)] [Rows] := fun
  | .head => fitOf count (.var .head)
  | .tail .head => ruler (count - keep)

theorem dropGiven_safe (keep count : Nat) :
    ∀ {ty : Ty} (boundVar : Var [Rows, .list (.real .all)] ty),
      Safe (dropGiven keep count boundVar) Measure.Set.univ := fun
  | .head => fitOf_safe count (Safe.var _)
  | .tail .head => Safe.of_pure (ruler_pure (count - keep)) _

/-- The rows of the newest `keep` nodes of the network of `count` nodes. -/
def newestFit (keep count : Nat) : Val [Rows] Rows :=
  dropRows.subst (dropGiven keep count)

theorem newestFit_safe (keep count : Nat) : Safe (newestFit keep count) Measure.Set.univ :=
  Safe.subst _ _ (dropGiven_safe keep count) dropRows_safe

theorem meaning_newestFit_relate (keep turn : Nat) (statistic : (space Rows).Carrier) :
    (Law.relate (rowsOf (fitAt (keep + turn) statistic))).map (List.drop turn)
        (Probability.Analysis.Gaussian.drop_measurable turn) =
      Law.relate (rowsOf (Safe.Meaning.meaning (newestFit keep (keep + turn))
        (newestFit_safe keep (keep + turn)) (statistic, ()))) ∧
    (rowsOf (Safe.Meaning.meaning (newestFit keep (keep + turn))
        (newestFit_safe keep (keep + turn)) (statistic, ()))).length = keep := by
  let budgetVal : (space (.list (.real .all))).Carrier :=
    Safe.Meaning.meaning (ruler (c := [Rows]) (keep + turn - keep))
      (Safe.of_pure (ruler_pure (keep + turn - keep)) _) (statistic, ())
  have hSub := Safe.Meaning.subst_at dropRows dropRows_safe (dropGiven keep (keep + turn))
    (dropGiven_safe keep (keep + turn)) (newestFit_safe keep (keep + turn)) (statistic, ())
    (fitAt (keep + turn) statistic, budgetVal, ())
    (fun
      | .head => meaning_fitOf_var (keep + turn) .head _ _
      | .tail .head => rfl)
  have hAtom := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons rowsCarrier
      (Carrier.Space.FirstOrderContext.cons (context := []) listCarrier True.intro))
    rowsCarrier dropRows dropRows_pure dropRows_safe
    (fitAt (keep + turn) statistic, budgetVal, ())
  have hRulerAtom := Safe.FirstOrder.toAtomic_meaning
    (Carrier.Space.FirstOrderContext.cons (context := []) rowsCarrier True.intro)
    listCarrier (ruler (c := [Rows]) (keep + turn - keep)) (ruler_pure (keep + turn - keep))
    (Safe.of_pure (ruler_pure (keep + turn - keep)) _) (statistic, ())
  have hRulerLen : (denoteDecode base (.real .all)
      (Space.Comparison.toAtomic listCarrier budgetVal)).length = turn := by
    rw [hRulerAtom, ruler_length]
    omega
  have hFitLen : (denoteDecode base RowTy
      (Space.Comparison.toAtomic rowsCarrier (fitAt (keep + turn) statistic))).length = keep + turn :=
    length_fitAt (keep + turn) statistic
  have hRel := dropFrontRowsFn_relate (c := [Rows, .list (.real .all)])
    (Space.Comparison.toAtomic rowsCarrier (fitAt (keep + turn) statistic),
      Space.Comparison.toAtomic listCarrier budgetVal, ())
    dropFrontRowsFn_pure
    (Space.Comparison.toAtomic listCarrier budgetVal)
    (Space.Comparison.toAtomic rowsCarrier (fitAt (keep + turn) statistic))
    (by rw [hRulerLen, hFitLen]; omega)
  rw [hRulerLen] at hRel
  have hOut : rowsOf (Safe.Meaning.meaning (newestFit keep (keep + turn))
        (newestFit_safe keep (keep + turn)) (statistic, ())) =
      denoteDecode base RowTy ((dropFrontRowsFn (c := [Rows, .list (.real .all)])).eval base
        dropFrontRowsFn_pure
        (Space.Comparison.toAtomic rowsCarrier (fitAt (keep + turn) statistic),
          Space.Comparison.toAtomic listCarrier budgetVal, ())
        (Space.Comparison.toAtomic listCarrier budgetVal)
        (Space.Comparison.toAtomic rowsCarrier (fitAt (keep + turn) statistic))) := by
    unfold rowsOf newestFit
    rw [hSub, hAtom]
    simp only [dropRows, phrase_eval, Var.get]
    rfl
  rw [hOut]
  refine ⟨hRel.1, ?_⟩
  rw [hRel.2, hFitLen]
  omega

/-- **The network of `keep + turn` nodes without its first `turn` is the
network of `keep` nodes** at the rows of the newest. -/
theorem fitDraws_newest (keep turn : Nat) (statistic : (space Rows).Carrier) :
    SFinite.bind ((fitDraws (keep + turn)).drawLaw statistic)
        (Hom.comp (SFinite.unit _) (dropAt turn)) =
      (fitDraws keep).drawLaw
        (Safe.Meaning.meaning (newestFit keep (keep + turn)) (newestFit_safe keep (keep + turn))
          (statistic, ())) := by
  obtain ⟨hRel, hLen⟩ := meaning_newestFit_relate keep turn statistic
  rw [fitDraws_law, fitDraws_law, fitAt_fixed _ _ hLen]
  apply lawMeasure_injective .sfin listCarrier
  refine (lawMeasure_bind_reading listCarrier listCarrier _ _
    (Measure.Kernel.deterministic
      (fun nodes : Nodes.denote base => realList ((reals nodes).drop turn))
      (Measure.MeasurableMap.comp realList_measurable
        (Measure.MeasurableMap.comp (Probability.Analysis.Gaussian.drop_measurable turn)
          RePPL.Distributions.GaussianVector.NetworkLaw.reals_measurable)))
    fun nodes => ?_).trans ?_
  · refine Eq.trans (congrArg (Measure.Measure.dirac _) ?_)
      (RePPL.Ch.Meaning.Retry.WithinKernel.lawMeasure_unit listCarrier
        (dropAt turn (Space.Comparison.ofAtomic listCarrier nodes))).symm
    refine (realList_reals _).symm.trans ((congrArg realList ?_).trans (realList_reals _))
    rw [reals_realList, dropAt_atomic, Space.Comparison.toAtomic_ofAtomic, dropFront_reals]
  · rw [nodesDraw_reading, nodesDraw_reading]
    unfold nodesLaw
    rw [Measure.Measure.bind_deterministic, Measure.Measure.map_comp, ← hRel,
      Measure.Measure.map_comp]
    exact Measure.Measure.map_congr_function _ _ _ (funext fun xs => by rw [reals_realList])

end RePPL.Inference.Marginal.Distributions.GaussianVector

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
