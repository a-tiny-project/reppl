module

public import Examples.Papers.IRM2006.Model
public import Examples.Domains.Cognition.Relational.Safe
public import RePPL.Inference.Marginal.TableVMap
public import RePPL.Inference.Marginal.Distributions.BetaBernoulli
public import RePPL.Inference.MCMC.CRP
public import RePPL.Inference.MCMC.Sequence
public import RePPL.Inference.SMC.CollapsedIBIS
public import Probability.Measure.Stick.Allocation
public import RePPL.Ch.Meaning.FirstOrder.MemoProduct
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.Reading
import RePPL.Ch.Meaning.Safe.Substituted
import Probability.Real.Grind
meta import RePPL.Inference.Core.Tactic.Options
meta import Trust.Claim

/-! # Checked inference for the Infinite Relational Model (Kemp et al., 2006)

This file derives checked collapsed exact, MCMC (CRP Gibbs), and sequential IBIS
inference for `Examples.Papers.IRM2006.Model` using RePPL's general
`TableVMap`, `MCMC.CRP`, `MCMC.Sequence`, and `SMC.CollapsedIBIS` libraries:

* `relation_mass` and `relation_unit_law` analytically collapse the memoized
  `Beta(shape, shape)` block-rate table in `Examples.Domains.Cognition.Relational.Source.relation` via
  `TableVMap.mem_table_mass`, `TableVMap.vmap_masked_mass`, and
  `BetaBernoulli.coinCell_absorbs`.
* `labels_singleSort_canon` proves that canonicalizing the stick-breaking
  assignments of `Examples.Domains.Cognition.Relational.Source.labels (sorts := 1)` yields the exact CRP partition
  measure (`Stick.pitmanYorPartition` / `CRP.pyPriorMeasure`).
* `singleSortExactMass` derives a checked `Mass` (`IntegralAnswer`) directly on
  unmodified `IRM2006.Model.model (sorts := 1)` via Bell-partition enumeration.
* `canonSingleSort_eq_model_map` connects unmodified `IRM2006.Model.model (sorts := 1)`
  to its canonicalized collapsed form `canonSingleSortModel`, on which
  `singleSortGibbs` derives a checked `InvariantSampler` (`MCMC.CRP.crpSweep`)
  and `singleSortIbis` derives a checked sequential collapsed IBIS
  `WeightedSampler` (`SMC.CollapsedIBIS.batchIbisRefreshedAt`).
* `bipartiteGibbs` derives a checked two-sort bipartite IRM `InvariantSampler`
  by composing per-sort CRP Gibbs sweeps via `MCMC.CRP.invariantFst`,
  `MCMC.CRP.invariantSnd`, and `MCMC.Sequence.invariantThen`. -/

@[expose] public section

set_option autoImplicit false
set_option reppl.derive.production true

namespace Examples.Papers.IRM2006.Inference

open RePPL RePPL.Ch Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types
open Ch.Meaning.Space.Monad Ch.Meaning.Space.Comparison Ch.Meaning.FirstOrder Ch.Meaning.FirstOrder.Values
open Probability Probability.QuasiBorel Probability.Measure
open Probability.Real Probability.Real.Construction
open Probability.Measure.Exchangeable
open Probability.Measure.Exchangeable.PitmanYor (InfinitePY)
open RePPL.Inference.Marginal RePPL.Inference.Marginal.CellCode RePPL.Inference.Marginal.CellFamily RePPL.Inference.Marginal.TableVMap
open RePPL.Inference.Marginal.Distributions.BetaBernoulli
open RePPL.Inference.MCMC.CRP RePPL.Inference.MCMC.Sequence
open RePPL.Inference.MCMC.Invariant.Law
open RePPL.Inference.SMC.CollapsedIBIS
open RePPL.Inference.SMC.Population.Law
open Examples.Domains.Cognition.Relational.Source
open Examples.Domains.Cognition.Relational.Safe
open Examples.Papers.IRM2006.Model

attribute [local instance] Classical.propDecidable

section Helpers

theorem realPos_total : (Ty.real .positive).total = true := rfl

theorem complement_head_pure :
    Core.Pure (RePPL.Ch.complement (context := [.real .unitInterval]) (.var .head)) := rfl

theorem meaning_lift {context : Ctx} {ty : Ty}
    (body : Code context .prob ty) (hBody : Safe body Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (.lift body) (Safe.lift hBody) input =
      Laws.embed .prob (space ty) (meaning body hBody input) :=
  (meaningOn_eq_meaning (.lift body) (Safe.lift hBody) (Safe.lift hBody) ⟨input, trivial⟩).symm.trans
    ((Safe.lift_apply body (Safe.lift hBody) ⟨input, trivial⟩).trans
      (congrArg (Laws.embed .prob (space ty))
        (meaningOn_eq_meaning body hBody (Safe.lift hBody).lift_body ⟨input, trivial⟩)))

theorem map_scale_pure' {Y Z : QuasiBorel.Space.{0, 0} SFinite.realSource}
    (f : Hom Y Z) (w : ENNReal) (y : Y.Carrier) :
    SFinite.map f (SFinite.scale Y (w, SFinite.pure Y y)) =
      SFinite.scale Z (w, SFinite.pure Z (f y)) := by
  change SFinite.bind (SFinite.scale Y (w, SFinite.pure Y y)) (Hom.comp (SFinite.unit Z) f) = _
  rw [← SFinite.scale_bind, SFinite.pure_bind]
  rfl

theorem decodeListMeasure_injective {μ₁ μ₂ : SFinite.Law (space (.list .nat))}
    (h : decodeListMeasure μ₁ = decodeListMeasure μ₂) : μ₁ = μ₂ := by
  apply Subtype.ext
  apply Measure.ext
  intro s _
  have hAt := congrArg (fun m : Measure (Space.discrete (List Nat)) =>
    m (Set.preimage (FirstOrder.List.encode (element := .nat)) s)) h
  unfold decodeListMeasure at hAt
  rw [Measure.map_apply _ _ _ trivial, Measure.map_apply _ _ _ trivial] at hAt
  have hPreEq : Set.preimage (FirstOrder.List.decode (element := .nat))
      (Set.preimage (FirstOrder.List.encode (element := .nat)) s) = s := by
    funext x
    change s (FirstOrder.List.encode (element := .nat) (FirstOrder.List.decode (element := .nat) x)) = s x
    rw [FirstOrder.List.encode_decode]
  rw [hPreEq] at hAt
  exact hAt

theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hNil : P []) (hSnoc : ∀ xs x, P xs → P (xs ++ [x])) : ∀ xs, P xs := by
  have hRev : ∀ rs : List α, P rs.reverse := by
    intro rs
    induction rs with
    | nil => exact hNil
    | cons x rest ih =>
        rw [List.reverse_cons]
        exact hSnoc rest.reverse x ih
  intro xs
  simpa only [List.reverse_reverse] using hRev xs.reverse

theorem shapeIndex_total (shape : Shape) : (Ty.index shape).total = true := rfl

theorem tensor_total {shape : Shape} {ty : Ty} (h : ty.total = true) :
    (Ty.tensor shape ty).total = true := by
  simp [Ty.total, h]

theorem prod_total {a b : Ty} (ha : a.total = true) (hb : b.total = true) :
    (Ty.product a b).total = true := by
  simp [Ty.total, ha, hb]

theorem arrow_tot {a b : Ty} (ha : a.total = true) (hb : b.total = true) :
    (Ty.arrow a b).total = true := by
  simp [Ty.total, ha, hb]

theorem list_tot {a : Ty} (ha : a.total = true) : (Ty.list a).total = true :=
  show (true && ((a.total && true) && true)) = true by rw [ha]; rfl

theorem var_pure' {context : Ctx} {ty : Ty} (v : Var context ty) (ht : ty.total = true) :
    Ch.Syntax.Core.Pure (Phrase.var v) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, ht]

theorem lam_pure' {context : Ctx} {arg res : Ty} {body : Val (arg :: context) res}
    (ha : arg.total = true) (hr : res.total = true) (hb : Ch.Syntax.Core.Pure body) :
    Ch.Syntax.Core.Pure (Phrase.lam body) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, ha, hr, hb]

theorem app_pure' {context : Ctx} {arg res : Ty} {fn : Val context (.arrow arg res)}
    {x : Val context arg} (hf : Ch.Syntax.Core.Pure fn) (hx : Ch.Syntax.Core.Pure x) :
    Ch.Syntax.Core.Pure (Phrase.app fn x) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, hf, hx]

theorem pair_pure' {context : Ctx} {a b : Ty} {x : Val context a} {y : Val context b}
    (hx : Ch.Syntax.Core.Pure x) (hy : Ch.Syntax.Core.Pure y) : Ch.Syntax.Core.Pure (Phrase.pair x y) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, hx, hy]

theorem fst_pure' {context : Ctx} {a b : Ty} {p : Val context (.product a b)}
    (ha : a.total = true) (hb : b.total = true) (hp : Ch.Syntax.Core.Pure p) :
    Ch.Syntax.Core.Pure (Phrase.projectFirst p) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, ha, hb, hp]

theorem snd_pure' {context : Ctx} {a b : Ty} {p : Val context (.product a b)}
    (ha : a.total = true) (hb : b.total = true) (hp : Ch.Syntax.Core.Pure p) :
    Ch.Syntax.Core.Pure (Phrase.projectSecond p) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, ha, hb, hp]

theorem ite_pure' {context : Ctx} {ty : Ty} {c : Val context .bool}
    {t e : Val context ty} (hc : Ch.Syntax.Core.Pure c) (ht : Ch.Syntax.Core.Pure t) (he : Ch.Syntax.Core.Pure e) :
    Ch.Syntax.Core.Pure (Phrase.ite c t e) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, hc, ht, he]

theorem binary_pure' {context : Ctx} {a b c : Ty} (op : BinaryOp a b c)
    {x : Val context a} {y : Val context b} (hx : Ch.Syntax.Core.Pure x) (hy : Ch.Syntax.Core.Pure y) :
    Ch.Syntax.Core.Pure (Phrase.binary op x y) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, hx, hy]

theorem unary_pure' {context : Ctx} {a b : Ty} (op : UnaryOp a b)
    {x : Val context a} (hx : Ch.Syntax.Core.Pure x) : Ch.Syntax.Core.Pure (Phrase.unary op x) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, hx]

theorem tabulate_pure' {context : Ctx} {shape : Shape} {ty : Ty}
    {body : Val (.index shape :: context) ty} (hb : Ch.Syntax.Core.Pure body) :
    Ch.Syntax.Core.Pure (Phrase.tabulate body) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, hb]

theorem tensorIndex_pure' {context : Ctx} {shape : Shape} {ty : Ty}
    {t : Val context (.tensor shape ty)} {i : Val context (.index shape)}
    (ht : Ch.Syntax.Core.Pure t) (hi : Ch.Syntax.Core.Pure i) : Ch.Syntax.Core.Pure (Phrase.tensorIndex t i) := by
  simp [Ch.Syntax.Core.Pure, Phrase.admitted, ht, hi]

theorem listNil_pure' {context : Ctx} {ty : Ty} (ht : ty.total = true) :
    Core.Pure (Val.listNil (context := context) (element := ty)) := by
  have hlt := list_tot ht
  show (Ty.list ty).total && (true && (Ty.product ty (Ty.list ty)).total && true) = true
  rw [hlt, prod_total ht hlt]
  rfl

theorem listCons_pure' {context : Ctx} {ty : Ty} {h : Val context ty}
    {t : Val context (.list ty)} (ht : ty.total = true) (hh : Core.Pure h) (htl : Core.Pure t) :
    Core.Pure (Val.listCons h t) := by
  have hlt := list_tot ht
  show (Ty.list ty).total && (true && (Ty.product ty (Ty.list ty)).total && (h.admitted && t.admitted)) = true
  rw [hlt, prod_total ht hlt, hh, htl]
  rfl

theorem listFold_pure' {context : Ctx} {elem acc : Ty}
    {step : Val context (.arrow elem (.arrow acc acc))}
    {init : Val context acc} {xs : Val context (.list elem)}
    (hs : Core.Pure step) (hi : Core.Pure init) (hx : Core.Pure xs) :
    Core.Pure (Phrase.listFold step init xs) :=
  (Ch.Surface.Derived.List.foldValue_pure_iff step init xs).mpr ⟨hs, hi, hx⟩

theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {k : Nat} (hk : k < xs.length) :
    xs.getD k d = xs[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

theorem crp_infinitePY {θ : Dedekind.selection.Carrier}
    (hPos : Dedekind.lt Dedekind.zero θ) : InfinitePY θ Dedekind.zero := by
  refine ⟨?_, ?_, ?_⟩
  · real_grind
  · have hOne := Dedekind.one_positive; real_grind
  · real_grind

theorem rangePositionsCode_apply {context : Ctx} (n : Nat) (input : (environment context).Carrier) :
    FirstOrder.List.decode (element := .nat)
        (meaning (rangePositionsCode (context := context) n)
          (Safe.of_pure (rangePositionsCode_pure n) _) input) = List.range n := by
  have hOfList : ∀ (ks : List Nat)
      (hS : Safe (FirstOrder.Fold.ofList (context := context) (element := .nat) (ks.map .nat)) Measure.Set.univ),
      FirstOrder.List.decode (element := .nat) (meaning (FirstOrder.Fold.ofList (ks.map .nat)) hS input) = ks := by
    intro ks
    induction ks with
    | nil =>
        intro hS
        change FirstOrder.List.decode (element := .nat)
          (meaning (context := context) Phrase.listNil Safe.listNil input) = []
        rw [Safe.Rules.listNil_apply, FirstOrder.List.decode_encode]
    | cons k rest ih =>
        intro hS
        have hRestSafe : Safe (FirstOrder.Fold.ofList (context := context) (element := .nat) (rest.map .nat)) Measure.Set.univ :=
          Ch.Meaning.Fold.Laws.Fold.ofList_safe (fun x hx => by
            rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; exact Safe.nat m)
        change FirstOrder.List.decode (element := .nat)
          (meaning (context := context) (Phrase.listCons (.nat k) (FirstOrder.Fold.ofList (rest.map .nat)))
            (Safe.listCons (Safe.nat k) hRestSafe) input) = k :: rest
        rw [Safe.Rules.listCons_apply _ _ (Safe.listCons (Safe.nat k) hRestSafe) (Safe.nat k) hRestSafe,
          FirstOrder.List.decode_encode, Safe.Rules.nat_apply, ih hRestSafe]
  exact hOfList (List.range n) (Safe.of_pure (rangePositionsCode_pure n) _)

theorem rename2_at {context : Ctx} {a b ty : Ty} {v : Val context ty}
    (hv : Safe v Measure.Set.univ)
    (input : (environment context).Carrier) (x : (space a).Carrier) (y : (space b).Carrier) :
    meaning (v.rename (Renaming.shift [b, a]))
        (Safe.rename _ _ hv) (y, x, input) = meaning v hv input :=
  rename_at v hv (Renaming.shift [b, a]) (Safe.rename _ _ hv)
    (y, x, input) input (fun _ => rfl)

theorem widen_var_val {context : Ctx}
    (v : Var context (.real .positive)) (inp : (environment context).Carrier) :
    (meaning (.unary (.widen (d := .positive) (e := .all) rfl) (.var v))
      (Safe.of_pure (unary_pure' _ (var_pure' v rfl)) _) inp).val = (lookup v inp).val := by
  rw [Safe.Values.unary_apply _ _ _ (Safe.var v), Safe.Values.var_apply]
  rfl

theorem lit_zero_all_val {context : Ctx} (inp : (environment context).Carrier) :
    (meaning (Val.literal (context := context) (.real .all) ⟨0, rfl⟩)
      (Safe.of_pure (rfl : Core.Pure (Val.literal (context := context) (.real .all) ⟨0, rfl⟩)) _) inp).val =
      Dedekind.zero := by
  change (meaning (Phrase.literal (context := context) (.real .all) ⟨0, rfl⟩) (Safe.literal _ _) inp).val = _
  rw [Safe.Rules.literal_apply]
  exact Dedekind.ofRat_zero

theorem crp_widen_infinitePY {context : Ctx}
    (v : Var context (.real .positive)) (inp : (environment context).Carrier) :
    InfinitePY
      (meaning (.unary (.widen (d := .positive) (e := .all) rfl) (.var v))
        (Safe.of_pure (unary_pure' _ (var_pure' v rfl)) _) inp).val
      (meaning (Val.literal (context := context) (.real .all) ⟨0, rfl⟩)
        (Safe.of_pure (rfl : Core.Pure (Val.literal (context := context) (.real .all) ⟨0, rfl⟩)) _) inp).val := by
  rw [widen_var_val, lit_zero_all_val]
  exact crp_infinitePY (lookup v inp).property

theorem coinCell_move_comm (o₁ o₂ : Bool) (st : (space Shapes).Carrier) :
    coinCell.moveAt o₁ (coinCell.moveAt o₂ st) = coinCell.moveAt o₂ (coinCell.moveAt o₁ st) := by
  have hMove : ∀ (o : Bool) (s : (space Shapes).Carrier),
      coinCell.moveAt o s =
        if o then
          (Space.Operations.binaryValue (.add (d := .positive) (e := .positive) (r := .positive) rfl)
            (s.1, Space.Values.literalPoint (place := .top) (.real .positive) ⟨1, by decide⟩), s.2)
        else
          (s.1, Space.Operations.binaryValue (.add (d := .positive) (e := .positive) (r := .positive) rfl)
            (s.2, Space.Values.literalPoint (place := .top) (.real .positive) ⟨1, by decide⟩)) := by
    intro o s
    show meaning coinUpdate coinUpdate_safe (s, (o, ())) = _
    unfold coinUpdate
    cases o <;> simp (disch := safe) only [meaning_simps] <;> rfl
  rw [hMove o₂ st, hMove o₁, hMove o₁ st, hMove o₂]
  cases o₁ <;> cases o₂ <;> rfl

theorem coinTable_movesAt_reverse {key : Ty} (keyType : Key key)
    [DecidableEq (space key).Carrier]
    (xs : List (space (.product key .bool)).Carrier)
    (s : (space (TableStat key Shapes (.real .unitInterval))).Carrier) :
    ∀ k, tableCell keyType ((coinCell.table keyType (.real .unitInterval)).movesAt xs.reverse s) k =
      tableCell keyType ((coinCell.table keyType (.real .unitInterval)).movesAt xs s) k :=
  coinCell.table_movesAt_perm keyType (.real .unitInterval) coinCell_move_comm (List.reverse_perm xs) s

end Helpers

section RelationCollapse

abbrev RelationCtx (items arity count : Nat) : Ctx :=
  [.tensor [count] .bool, .tensor [count] .bool,
   .tensor [count] (.tensor [arity] (.index [items])),
   .tensor [items] .nat, .real .positive]

abbrev RelationEntryTy (arity : Nat) : Ty :=
  .product .bool (.product (.tensor [arity] .nat) .bool)

@[reducible] def blockKeyAt {context : Ctx} {items arity : Nat}
    (partition : Val context (.tensor [items] .nat))
    (tuple : Val context (.tensor [arity] (.index [items]))) :
    Val context (.tensor [arity] .nat) := ch% ⟨(slot : Fin [arity]) ↦ partition[tuple[slot]]⟩

theorem blockKeyAt_pure {context : Ctx} {items arity : Nat}
    {partition : Val context (.tensor [items] .nat)}
    {tuple : Val context (.tensor [arity] (.index [items]))}
    (hp : Core.Pure partition) (ht : Core.Pure tuple) :
    Core.Pure (blockKeyAt partition tuple) :=
  tabulate_pure' (tensorIndex_pure'
    ((Phrase.admitted_rename _ _).trans hp)
    (tensorIndex_pure' ((Phrase.admitted_rename _ _).trans ht) (var_pure' .head rfl)))

theorem blockKeyAt_safe {context : Ctx} {items arity : Nat}
    {partition : Val context (.tensor [items] .nat)}
    {tuple : Val context (.tensor [arity] (.index [items]))}
    (hp : Safe partition Measure.Set.univ) (ht : Safe tuple Measure.Set.univ) :
    Safe (blockKeyAt partition tuple) Measure.Set.univ :=
  Safe.tabulate (Safe.tensorIndex (Safe.rename _ _ hp)
    (Safe.tensorIndex (Safe.rename _ _ ht) (Safe.var _)))

noncomputable def blockKeyVal {items arity : Nat}
    (partition : (space (.tensor [items] .nat)).Carrier)
    (tuple : (space (.tensor [arity] (.index [items]))).Carrier) :
    (space (.tensor [arity] .nat)).Carrier :=
  { toFun := fun axis => partition (tuple axis)
    map_random := fun hAxis =>
      partition.map_random (tuple.map_random hAxis) }

theorem blockKeyAt_apply {context : Ctx} {items arity : Nat}
    {partition : Val context (.tensor [items] .nat)}
    {tuple : Val context (.tensor [arity] (.index [items]))}
    (hp : Safe partition Measure.Set.univ) (ht : Safe tuple Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (blockKeyAt partition tuple) (blockKeyAt_safe hp ht) input =
      blockKeyVal (meaning partition hp input) (meaning tuple ht input) := by
  refine Hom.ext fun axis => ?_
  have hTab := Safe.Values.tabulate_apply
    (.tensorIndex (partition.weaken (.index [arity])) (.tensorIndex (tuple.weaken (.index [arity])) (.var .head)))
    (blockKeyAt_safe hp ht)
    (Safe.tensorIndex (Safe.rename _ _ hp) (Safe.tensorIndex (Safe.rename _ _ ht) (Safe.var _)))
    input axis
  refine hTab.trans ?_
  dsimp only [Phrase.weaken]
  rw [Safe.Rules.tensorIndex_apply _ _ _ (Safe.rename _ _ hp)
      (Safe.tensorIndex (Safe.rename _ _ ht) (Safe.var _)),
    Safe.Rules.tensorIndex_apply _ _ _ (Safe.rename _ _ ht) (Safe.var _),
    Safe.Values.var_apply,
    rename_at partition hp (Renaming.weaken (.index [arity])) (Safe.rename _ _ hp)
      (axis, input) input (fun _ => rfl),
    rename_at tuple ht (Renaming.weaken (.index [arity])) (Safe.rename _ _ ht)
      (axis, input) input (fun _ => rfl)]
  rfl

/-- Collect masked `(blockKey, value)` entries across all `count` relation rows. -/
@[reducible] def relationEntries {context : Ctx} {items arity count : Nat}
    (partition : Val context (.tensor [items] .nat))
    (tuples : Val context (.tensor [count] (.tensor [arity] (.index [items]))))
    (values : Val context (.tensor [count] .bool))
    (mask : Val context (.tensor [count] .bool)) :
    Val context (.list (RelationEntryTy arity)) :=
  ch% (range count).map fun row =>
    (mask[row], blockKeyAt partition tuples[row], values[row])

theorem relationEntries_pure {context : Ctx} {items arity count : Nat}
    {partition : Val context (.tensor [items] .nat)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hp : Core.Pure partition) (ht : Core.Pure tuples)
    (hv : Core.Pure values) (hm : Core.Pure mask) :
    Core.Pure (relationEntries partition tuples values mask) := by
  have hEntryTot : (RelationEntryTy arity).total = true :=
    prod_total rfl (prod_total (tensor_total rfl) rfl)
  have hAccTot : (Ty.list (RelationEntryTy arity)).total = true := list_tot hEntryTot
  let underRow : Renaming context (.list (RelationEntryTy arity) :: .index [count] :: context) :=
    Renaming.shift [.list (RelationEntryTy arity), .index [count]]
  have hpW := (Phrase.admitted_rename partition underRow).trans hp
  have htW := (Phrase.admitted_rename tuples underRow).trans ht
  have hvW := (Phrase.admitted_rename values underRow).trans hv
  have hmW := (Phrase.admitted_rename mask underRow).trans hm
  exact listFold_pure'
    (lam_pure' rfl (arrow_tot hAccTot hAccTot)
      (lam_pure' hAccTot hAccTot
        (listCons_pure' hEntryTot
          (pair_pure'
            (tensorIndex_pure' hmW (var_pure' (.tail .head) rfl))
            (pair_pure'
              (blockKeyAt_pure hpW (tensorIndex_pure' htW (var_pure' (.tail .head) rfl)))
              (tensorIndex_pure' hvW (var_pure' (.tail .head) rfl))))
          (var_pure' .head hAccTot))))
    (listNil_pure' hEntryTot)
    rfl

theorem relationEntries_safe {context : Ctx} {items arity count : Nat}
    {partition : Val context (.tensor [items] .nat)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hp : Safe partition Measure.Set.univ) (ht : Safe tuples Measure.Set.univ)
    (hv : Safe values Measure.Set.univ) (hm : Safe mask Measure.Set.univ) :
    Safe (relationEntries partition tuples values mask) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.listCons
      (Safe.pair (Safe.tensorIndex (Safe.rename _ _ hm) (Safe.var _))
        (Safe.pair
          (blockKeyAt_safe (Safe.rename _ _ hp)
            (Safe.tensorIndex (Safe.rename _ _ ht) (Safe.var _)))
          (Safe.tensorIndex (Safe.rename _ _ hv) (Safe.var _))))
      (Safe.var _))))
    Safe.listNil (Safe.nullary _)

noncomputable def relationEntryList {items arity count : Nat}
    (partition : (space (.tensor [items] .nat)).Carrier)
    (tuples : (space (.tensor [count] (.tensor [arity] (.index [items])))).Carrier)
    (values : (space (.tensor [count] .bool)).Carrier)
    (mask : (space (.tensor [count] .bool)).Carrier) :
    List (Bool × ((space (.tensor [arity] .nat)).Carrier × Bool)) :=
  (Shape.enumerate [count]).map fun row =>
    (mask row, (blockKeyVal partition (tuples row), values row))

theorem relationEntries_apply {context : Ctx} {items arity count : Nat}
    {partition : Val context (.tensor [items] .nat)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hp : Safe partition Measure.Set.univ) (ht : Safe tuples Measure.Set.univ)
    (hv : Safe values Measure.Set.univ) (hm : Safe mask Measure.Set.univ)
    (input : (environment context).Carrier) :
    FirstOrder.List.decode (element := RelationEntryTy arity)
        (meaning (relationEntries partition tuples values mask)
          (relationEntries_safe hp ht hv hm) input) =
      relationEntryList (meaning partition hp input) (meaning tuples ht input)
        (meaning values hv input) (meaning mask hm input) := by
  let underRow : Renaming context (.list (RelationEntryTy arity) :: .index [count] :: context) :=
    Renaming.shift [.list (RelationEntryTy arity), .index [count]]
  let hpW := Safe.rename _ underRow hp
  let htW := Safe.rename _ underRow ht
  let hvW := Safe.rename _ underRow hv
  let hmW := Safe.rename _ underRow hm
  let entrySafe := Safe.pair (Safe.tensorIndex hmW (Safe.var (.tail .head)))
    (Safe.pair (blockKeyAt_safe hpW (Safe.tensorIndex htW (Safe.var (.tail .head))))
      (Safe.tensorIndex hvW (Safe.var (.tail .head))))
  let bodySafe := Safe.listCons entrySafe (Safe.var .head)
  have hFold := Safe.Values.listFold_apply _ _ (.nullary (.positions [count]))
    (relationEntries_safe hp ht hv hm) (Safe.lam (Safe.lam bodySafe)) Safe.listNil
    (Safe.nullary _) input
  rw [hFold, Safe.Rules.nullary_apply]
  change FirstOrder.List.decode ((FirstOrder.List.decode
    (FirstOrder.List.encode (element := .index [count]) (Shape.enumerate [count]))).foldr _ _) = _
  rw [FirstOrder.List.decode_encode]
  have hStep : ∀ (row : Shape.Index [count])
      (acc : (space (.list (RelationEntryTy arity))).Carrier),
      FirstOrder.List.decode (element := RelationEntryTy arity)
          (meaning _ (Safe.lam (Safe.lam bodySafe)) input row acc) =
        (meaning mask hm input row,
          (blockKeyVal (meaning partition hp input) (meaning tuples ht input row),
            meaning values hv input row)) ::
          FirstOrder.List.decode (element := RelationEntryTy arity) acc := by
    intro row acc
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam bodySafe)) (Safe.lam bodySafe) input row,
      Safe.Values.lam_apply _ (Safe.lam bodySafe) bodySafe (row, input) acc,
      Safe.Rules.listCons_apply _ _ bodySafe entrySafe (Safe.var _) (acc, row, input),
      FirstOrder.List.decode_encode, Safe.Values.var_apply]
    congr 1
    dsimp only [Phrase.weaken]
    rw [Safe.Rules.pair_apply _ _ entrySafe (Safe.tensorIndex hmW (Safe.var _))
        (Safe.pair (blockKeyAt_safe hpW (Safe.tensorIndex htW (Safe.var _)))
          (Safe.tensorIndex hvW (Safe.var _))),
      Safe.Rules.pair_apply _ _ _ (blockKeyAt_safe hpW (Safe.tensorIndex htW (Safe.var _)))
        (Safe.tensorIndex hvW (Safe.var _)),
      Safe.Rules.tensorIndex_apply _ _ _ hmW (Safe.var _),
      Safe.Rules.tensorIndex_apply _ _ _ hvW (Safe.var _),
      blockKeyAt_apply hpW (Safe.tensorIndex htW (Safe.var _)),
      Safe.Rules.tensorIndex_apply _ _ _ htW (Safe.var _),
      Safe.Values.var_apply,
      rename2_at (a := .index [count]) (b := .list (RelationEntryTy arity)) hm input row acc,
      rename2_at (a := .index [count]) (b := .list (RelationEntryTy arity)) hp input row acc,
      rename2_at (a := .index [count]) (b := .list (RelationEntryTy arity)) ht input row acc,
      rename2_at (a := .index [count]) (b := .list (RelationEntryTy arity)) hv input row acc]
    rfl
  have hLoop : ∀ (rows : List (Shape.Index [count])),
      FirstOrder.List.decode (element := RelationEntryTy arity)
          (rows.foldr (fun r acc => meaning _ (Safe.lam (Safe.lam bodySafe)) input r acc)
            (meaning (context := context) Phrase.listNil Safe.listNil input)) =
        rows.map fun row =>
          (meaning mask hm input row,
            (blockKeyVal (meaning partition hp input) (meaning tuples ht input row),
              meaning values hv input row)) := by
    intro rows
    induction rows with
    | nil =>
        rw [List.foldr_nil, List.map_nil, Safe.Rules.listNil_apply, FirstOrder.List.decode_encode]
    | cons r rs ih =>
        rw [List.foldr_cons, List.map_cons, hStep r, ih]
  exact hLoop (Shape.enumerate [count])

abbrev blockStats {context : Ctx} {key : Ty} (keys : Key key)
    (shape : Val context (.real .positive))
    (entries : Val context (.list (.product .bool (.product key .bool)))) :
    Val context (.product (.real .nonneg) (StatTable key Shapes)) :=
  let prior := statEmpty (ch% (shape, shape) : context ⊢ ℝ>0 × ℝ>0)
  maskedStatFoldOps keys coinEvidence coinUpdate prior entries

abbrev blockLogLik {context : Ctx} {key : Ty} (keys : Key key)
    (shape : Val context (.real .positive))
    (entries : Val context (.list (.product .bool (.product key .bool)))) :
    Val context LogWeight :=
  let prior := statEmpty (ch% (shape, shape) : context ⊢ ℝ>0 × ℝ>0)
  ch% (maskedStatLogFoldOps keys coinEvidence coinUpdate prior entries).1

/-- Exact collapsed Beta-Bernoulli marginal likelihood of `Examples.Domains.Cognition.Relational.Source.relation` as a pure scalar. -/
@[reducible] def relationEvidence {context : Ctx} {items arity count : Nat}
    (shape : Val context (.real .positive))
    (partition : Val context (.tensor [items] .nat))
    (tuples : Val context (.tensor [count] (.tensor [arity] (.index [items]))))
    (values : Val context (.tensor [count] .bool))
    (mask : Val context (.tensor [count] .bool)) :
    Val context (.real .nonneg) :=
  let entries := relationEntries partition tuples values mask
  ch% (blockStats (.tensor [arity] .nat) shape entries).1

/-- Log-space collapsed Beta-Bernoulli marginal likelihood of `Examples.Domains.Cognition.Relational.Source.relation` (`LogWeight`). -/
@[reducible] def relationLogLik {context : Ctx} {items arity count : Nat}
    (shape : Val context (.real .positive))
    (partition : Val context (.tensor [items] .nat))
    (tuples : Val context (.tensor [count] (.tensor [arity] (.index [items]))))
    (values : Val context (.tensor [count] .bool))
    (mask : Val context (.tensor [count] .bool)) :
    Val context LogWeight :=
  let entries := relationEntries partition tuples values mask
  ch% blockLogLik (.tensor [arity] .nat) shape entries

theorem relationEvidence_pure {context : Ctx} {items arity count : Nat}
    {shape : Val context (.real .positive)}
    {partition : Val context (.tensor [items] .nat)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hs : Core.Pure shape) (hp : Core.Pure partition) (ht : Core.Pure tuples)
    (hv : Core.Pure values) (hm : Core.Pure mask) :
    Core.Pure (relationEvidence shape partition tuples values mask) := by
  have hStatTot : Shapes.total = true := rfl
  have hPairTot : (Ty.product (.tensor [arity] .nat) Shapes).total = true :=
    prod_total (tensor_total rfl) hStatTot
  have hTblTot : (StatTable (.tensor [arity] .nat) Shapes).total = true :=
    prod_total (list_tot hPairTot) hStatTot
  exact fst_pure' rfl hTblTot
    (maskedStatFoldCode_pure (.tensor [arity] .nat) coinCell hStatTot rfl rfl rfl
      (pair_pure' (listNil_pure' hPairTot) (pair_pure' hs hs))
      (relationEntries_pure hp ht hv hm))

theorem relationEvidence_safe {context : Ctx} {items arity count : Nat}
    {shape : Val context (.real .positive)}
    {partition : Val context (.tensor [items] .nat)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hs : Safe shape Measure.Set.univ) (hp : Safe partition Measure.Set.univ)
    (ht : Safe tuples Measure.Set.univ) (hv : Safe values Measure.Set.univ)
    (hm : Safe mask Measure.Set.univ) :
    Safe (relationEvidence shape partition tuples values mask) Measure.Set.univ :=
  Safe.projectFirst (maskedStatFoldCode_safe (.tensor [arity] .nat) coinCell
    (Safe.pair Safe.listNil (Safe.pair hs hs)) (relationEntries_safe hp ht hv hm))

theorem relationLogLik_safe {context : Ctx} {items arity count : Nat}
    {shape : Val context (.real .positive)}
    {partition : Val context (.tensor [items] .nat)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hs : Safe shape Measure.Set.univ) (hp : Safe partition Measure.Set.univ)
    (ht : Safe tuples Measure.Set.univ) (hv : Safe values Measure.Set.univ)
    (hm : Safe mask Measure.Set.univ) :
    Safe (relationLogLik shape partition tuples values mask) Measure.Set.univ :=
  Safe.projectFirst (maskedStatLogFoldCode_safe (.tensor [arity] .nat) coinCell
    (Safe.pair Safe.listNil (Safe.pair hs hs)) (relationEntries_safe hp ht hv hm))

noncomputable def relationEvidenceVal {items arity count : Nat}
    (shape : (space (.real .positive)).Carrier)
    (partition : (space (.tensor [items] .nat)).Carrier)
    (tuples : (space (.tensor [count] (.tensor [arity] (.index [items])))).Carrier)
    (values : (space (.tensor [count] .bool)).Carrier)
    (mask : (space (.tensor [count] .bool)).Carrier) : ENNReal :=
  (coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).evidenceOver
    (activePairs (relationEntryList partition tuples values mask))
    (emptyTableStat (shape, shape))

theorem relationEvidence_apply {context : Ctx} {items arity count : Nat}
    {shape : Val context (.real .positive)}
    {partition : Val context (.tensor [items] .nat)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hs : Safe shape Measure.Set.univ) (hp : Safe partition Measure.Set.univ)
    (ht : Safe tuples Measure.Set.univ) (hv : Safe values Measure.Set.univ)
    (hm : Safe mask Measure.Set.univ) (input : (environment context).Carrier) :
    ENNReal.finite (meaning (relationEvidence shape partition tuples values mask)
        (relationEvidence_safe hs hp ht hv hm) input) =
      relationEvidenceVal (meaning shape hs input) (meaning partition hp input)
        (meaning tuples ht input) (meaning values hv input) (meaning mask hm input) := by
  have hFold := (maskedStatFoldCode_apply (.tensor [arity] .nat) (.real .unitInterval)
    coinCell coinCell_absorbs (statEmpty (.pair shape shape))
    (relationEntries partition tuples values mask)
    (Safe.pair Safe.listNil (Safe.pair hs hs)) (relationEntries_safe hp ht hv hm) input).1
  rw [Safe.Rules.projectFirst_apply _ (relationEvidence_safe hs hp ht hv hm)
    (maskedStatFoldCode_safe (.tensor [arity] .nat) coinCell
      (Safe.pair Safe.listNil (Safe.pair hs hs)) (relationEntries_safe hp ht hv hm))]
  refine hFold.trans ?_
  rw [relationEntries_apply hp ht hv hm input]
  have hInit : liftStat (key := .tensor [arity] .nat) (value := .real .unitInterval)
      (meaning (statEmpty (.pair shape shape)) (Safe.pair Safe.listNil (Safe.pair hs hs)) input) =
      emptyTableStat (key := .tensor [arity] .nat) (stat := Shapes) (value := .real .unitInterval)
        (meaning shape hs input, meaning shape hs input) := by
    rw [Safe.Rules.pair_apply _ _ _ Safe.listNil (Safe.pair hs hs),
      Safe.Rules.listNil_apply, Safe.Rules.pair_apply _ _ _ hs hs]
    exact liftStat_empty (key := .tensor [arity] .nat) (stat := Shapes) (value := .real .unitInterval)
      (meaning shape hs input, meaning shape hs input)
  rw [hInit]
  rfl

theorem relationLogLik_apply {context : Ctx} {items arity count : Nat}
    {shape : Val context (.real .positive)}
    {partition : Val context (.tensor [items] .nat)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hs : Safe shape Measure.Set.univ) (hp : Safe partition Measure.Set.univ)
    (ht : Safe tuples Measure.Set.univ) (hv : Safe values Measure.Set.univ)
    (hm : Safe mask Measure.Set.univ) (input : (environment context).Carrier) :
    ENNReal.finite (decodeLog (meaning (relationLogLik shape partition tuples values mask)
        (relationLogLik_safe hs hp ht hv hm) input)) =
      relationEvidenceVal (meaning shape hs input) (meaning partition hp input)
        (meaning tuples ht input) (meaning values hv input) (meaning mask hm input) := by
  have hFold := (maskedStatLogFoldCode_apply (.tensor [arity] .nat) (.real .unitInterval)
    coinCell coinCell_absorbs (statEmpty (.pair shape shape))
    (relationEntries partition tuples values mask)
    (Safe.pair Safe.listNil (Safe.pair hs hs)) (relationEntries_safe hp ht hv hm) input).1
  rw [Safe.Rules.projectFirst_apply _ (relationLogLik_safe hs hp ht hv hm)
    (maskedStatLogFoldCode_safe (.tensor [arity] .nat) coinCell
      (Safe.pair Safe.listNil (Safe.pair hs hs)) (relationEntries_safe hp ht hv hm))]
  refine hFold.trans ?_
  rw [relationEntries_apply hp ht hv hm input]
  have hInit : liftStat (key := .tensor [arity] .nat) (value := .real .unitInterval)
      (meaning (statEmpty (.pair shape shape)) (Safe.pair Safe.listNil (Safe.pair hs hs)) input) =
      emptyTableStat (key := .tensor [arity] .nat) (stat := Shapes) (value := .real .unitInterval)
        (meaning shape hs input, meaning shape hs input) := by
    rw [Safe.Rules.pair_apply _ _ _ Safe.listNil (Safe.pair hs hs),
      Safe.Rules.listNil_apply, Safe.Rules.pair_apply _ _ _ hs hs]
    exact liftStat_empty (key := .tensor [arity] .nat) (stat := Shapes) (value := .real .unitInterval)
      (meaning shape hs input, meaning shape hs input)
  rw [hInit]
  rfl

@[trust_claim] theorem observe_safe : Safe Examples.Domains.Cognition.Relational.Source.observe Measure.Set.univ := by
  unfold Examples.Domains.Cognition.Relational.Source.observe
  safe

@[trust_claim] theorem observe_mass (rate : (space (.real .unitInterval)).Carrier)
    (observed : Bool) :
    SFinite.mass (space .unit) (meaning Examples.Domains.Cognition.Relational.Source.observe observe_safe (observed, rate, ())) =
      coinCell.likelihoodAt observed rate := by
  let scoreArg : Val [.bool, .real .unitInterval] (.real .nonneg) :=
    ch% rate, observed ⊢ if observed then (rate : ℝ≥0) else (complement rate : ℝ≥0)
  have hArgSafe : Safe scoreArg Measure.Set.univ :=
    Safe.ite (Safe.var _) (Safe.unary _ (Safe.var _)) (Safe.unary _ (by safe))
  have hScore : Safe (Code.score scoreArg) Measure.Set.univ := Safe.score hArgSafe
  have hRet : Safe (Code.ret (context := .unit :: [.bool, .real .unitInterval]) .unit)
      Measure.Set.univ := Safe.ret Safe.unit
  change SFinite.mass (space .unit)
    (Laws.embed (Grade.join .sfin .prob) (space .unit)
      (meaning (Code.bind _ _) (Safe.bind hScore hRet) (observed, rate, ()))) = _
  rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ (Safe.bind hScore hRet) hScore hRet (observed, rate, ()),
    SFinite.mass_bind]
  have hRetMass : (fun u => SFinite.mass (space .unit)
      (((Laws.embed .prob (space .unit)).comp
        ((meaning (Code.ret .unit) hRet).comp
          (Space.pair (Hom.identity (space .unit))
            (Hom.constant (space .unit) _ (observed, rate, ()))))) u)) = fun _ => ENNReal.one := by
    funext u
    change SFinite.mass (space .unit)
      (Laws.embed .prob (space .unit) (meaning (Code.ret .unit) hRet (u, observed, rate, ()))) = ENNReal.one
    rw [Safe.Rules.ret_everywhere_of _ hRet Safe.unit, Space.Laws.embed_unit .prob]
    exact SFinite.mass_pure (space := space .unit) ()
  change lintegral _ _ = _
  rw [hRetMass,
    lintegral_const, ENNReal.one_mul, ← SFinite.mass_apply,
    Safe.Rules.score_apply _ hScore hArgSafe (observed, rate, ()),
    Space.Primitive.scoreValue_apply]
  change SFinite.mass (space .unit)
    (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (SFinite.score _)) = _
  rw [SFinite.mass_map, SFinite.mass_score]
  have hEval : meaning scoreArg hArgSafe (observed, rate, ()) =
      if observed then
        Space.Operations.unaryValue (.widen (d := .unitInterval) (e := .nonneg) rfl) rate
      else
        Space.Operations.unaryValue (.widen (d := .unitInterval) (e := .nonneg) rfl)
          (meaning (RePPL.Ch.complement (.var .head))
            (Safe.of_pure (rfl : Core.Pure (RePPL.Ch.complement (context := [.real .unitInterval]) (.var .head))) _)
            ((rate, ()) : (environment [.real .unitInterval]).Carrier)) := by
    cases observed with
    | true =>
        rw [Safe.Values.ite_apply _ _ _ hArgSafe (Safe.var _) (Safe.unary _ (Safe.var _)) (Safe.unary _ (by safe)),
          Safe.Values.var_apply]
        change (bif true then meaning (Phrase.unary (context := [.bool, .real .unitInterval]) (.widen (d := .unitInterval) (e := .nonneg) rfl) (.var (.tail .head))) (Safe.unary _ (Safe.var _)) (true, rate, ()) else _) = _
        rw [Bool.cond_true, Safe.Values.unary_apply _ _ _ (Safe.var _), Safe.Values.var_apply]
        rfl
    | false =>
        rw [Safe.Values.ite_apply _ _ _ hArgSafe (Safe.var _) (Safe.unary _ (Safe.var _)) (Safe.unary _ (by safe)),
          Safe.Values.var_apply]
        change (bif false then _ else meaning (Phrase.unary (context := [.bool, .real .unitInterval]) (.widen (d := .unitInterval) (e := .nonneg) rfl) (RePPL.Ch.complement (.var (.tail .head)))) (Safe.unary _ (by safe)) (false, rate, ())) = _
        rw [Bool.cond_false, Safe.Values.unary_apply _ _ _ (by safe)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1
        refine subst_at (RePPL.Ch.complement (.var .head))
          (Safe.of_pure complement_head_pure _)
          (fun {_} v => match v with | .head => .var (.tail .head))
          (fun {_} v => match v with | .head => Safe.var _) _
          ((false, rate, ()) : (environment [.bool, .real .unitInterval]).Carrier)
          ((rate, ()) : (environment [.real .unitInterval]).Carrier) fun {_} v => by
          cases v with
          | head => exact Safe.Values.var_apply _ _ _
          | tail v => nomatch v
  rw [hEval]
  exact coinLikelihood_eq_complement rate observed

@[trust_claim] theorem blockKey_safe {items arity : Nat} :
    Safe (@Examples.Domains.Cognition.Relational.Source.blockKey items arity) Measure.Set.univ := by
  unfold Examples.Domains.Cognition.Relational.Source.blockKey
  safe

private abbrev relationDrawArgs {items arity count : Nat} :
    Assignment (.tensor [arity] .nat :: RelationCtx items arity count)
      [.real .positive, .real .positive] :=
  let shape : Val (.tensor [arity] .nat :: RelationCtx items arity count) (.real .positive) :=
    ch% shape, _, _, _, _, _ ⊢ shape
  .cons shape (.cons shape .nil)

private abbrev relationBlockArgs {items arity count : Nat} :
    Assignment
      (.unit :: .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count)
      [.tensor [arity] (.index [items]), .tensor [items] .nat] :=
  .cons (ch% tuples, _, _, _, row, _ ⊢ tuples[row])
    (.cons (ch% partition, _, _, _, _, _, _ ⊢ partition) .nil)

private abbrev relationObsArgs {items arity count : Nat} :
    Assignment
      (.unit :: .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count)
      [.bool, .real .unitInterval] :=
  .cons (ch% values, _, _, row, _ ⊢ values[row])
    (.cons (ch% partition, tuples, _, _, rates, row, _ ⊢
      rates (blockKey partition tuples[row])) .nil)

private theorem relationDrawArgs_safe {items arity count : Nat} :
    AssignmentSafe (relationDrawArgs (items := items) (arity := arity) (count := count)) Measure.Set.univ :=
  AssignmentSafe.cons (Safe.var _) (AssignmentSafe.cons (Safe.var _) AssignmentSafe.nil)

private theorem relationBlockArgs_safe {items arity count : Nat} :
    AssignmentSafe (relationBlockArgs (items := items) (arity := arity) (count := count)) Measure.Set.univ :=
  AssignmentSafe.cons (Safe.tensorIndex (Safe.var _) (Safe.var _))
    (AssignmentSafe.cons (Safe.var _) AssignmentSafe.nil)

private theorem relationObsArgs_safe {items arity count : Nat} :
    AssignmentSafe (relationObsArgs (items := items) (arity := arity) (count := count)) Measure.Set.univ :=
  AssignmentSafe.cons (Safe.tensorIndex (Safe.var _) (Safe.var _))
    (AssignmentSafe.cons
      (Safe.app (Safe.var _)
        (Safe.Substituted.phraseCall_safe blockKey_safe (fun v => relationBlockArgs_safe v)))
      AssignmentSafe.nil)

@[trust_claim] theorem relation_safe {items arity count : Nat} :
    Safe (@Examples.Domains.Cognition.Relational.Source.relation items arity count) Measure.Set.univ := by
  unfold Examples.Domains.Cognition.Relational.Source.relation
  refine Safe.bind
    (Safe.mem_firstOrder (.tensor [arity] .nat)
      (Safe.Substituted.phraseCall_safe RePPL.Distributions.Beta.Law.beta_safe
        (fun v => relationDrawArgs_safe v))
      (.real .unitInterval))
    (Safe.bind
      (Safe.vmap (Safe.tabulate (Safe.var _))
        (safe_restrict _ (fun _ _ => trivial)
          (Safe.sumCases (by safe)
            (safe_restrict _ (fun _ _ => trivial)
              (Safe.Substituted.phraseCall_safe observe_safe (fun v => relationObsArgs_safe v)))
            (safe_restrict _ (fun _ _ => trivial) (Safe.lift (Safe.ret Safe.unit))))))
      (Safe.ret Safe.unit))

/-- Total mass of `Examples.Domains.Cognition.Relational.Source.relation` equals its collapsed Beta-Bernoulli table evidence. -/
@[trust_claim] theorem relation_mass {items arity count : Nat}
    (input : (environment (RelationCtx items arity count)).Carrier) :
    SFinite.mass (space .unit) (meaning (@Examples.Domains.Cognition.Relational.Source.relation items arity count) relation_safe input) =
      relationEvidenceVal input.2.2.2.2.1 input.2.2.2.1 input.2.2.1 input.2.1 input.1 := by
  let shape := input.2.2.2.2.1
  let part := input.2.2.2.1
  let tuples := input.2.2.1
  let values := input.2.1
  let mask := input.1
  have drawSafe : Safe (RePPL.Distributions.Beta.Code.beta.call
      (relationDrawArgs (items := items) (arity := arity) (count := count))) Measure.Set.univ :=
    Safe.Substituted.phraseCall_safe RePPL.Distributions.Beta.Law.beta_safe
      (fun v => relationDrawArgs_safe v)
  have scrutSafe : Safe (Phrase.ite (.tensorIndex (.var (.tail (.tail .head))) (.var .head))
      (.inl .unit) (.inr .unit) :
      Val (.index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count)
        (.sum .unit .unit)) Measure.Set.univ := by safe
  have obsCallSafe : Safe (Examples.Domains.Cognition.Relational.Source.observe.call
      (relationObsArgs (items := items) (arity := arity) (count := count))) Measure.Set.univ :=
    Safe.Substituted.phraseCall_safe observe_safe (fun v => relationObsArgs_safe v)
  have elseSafe : Safe (Code.lift (context := .unit :: .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count) (Code.ret .unit)) Measure.Set.univ :=
    Safe.lift (Safe.ret Safe.unit)
  have laneSafe : Safe (Code.sumCases
      (.ite (.tensorIndex (.var (.tail (.tail .head))) (.var .head)) (.inl .unit) (.inr .unit))
      (Examples.Domains.Cognition.Relational.Source.observe.call
        (relationObsArgs (items := items) (arity := arity) (count := count)))
      (Code.lift (Code.ret .unit))) Measure.Set.univ :=
    Safe.sumCases scrutSafe (safe_restrict _ (fun _ _ => trivial) obsCallSafe)
      (safe_restrict _ (fun _ _ => trivial) elseSafe)
  have vmapSafe : Safe (Code.vmap (.tabulate (.var .head)) _) Measure.Set.univ :=
    Safe.vmap (Safe.tabulate (Safe.var _)) (safe_restrict _ (fun _ _ => trivial) laneSafe)
  have bodySafe : Safe (Code.bind (Code.vmap (.tabulate (.var .head)) _) (Code.ret .unit))
      Measure.Set.univ := Safe.bind vmapSafe (Safe.ret Safe.unit)
  have hDrawAgrees : ∀ k, meaning _ drawSafe (k, input) = coinCell.drawProb (shape, shape) := by
    intro k
    refine (subst_at RePPL.Distributions.Beta.Code.beta RePPL.Distributions.Beta.Law.beta_safe
      (relationDrawArgs (items := items) (arity := arity) (count := count)).substitution
      (fun v => relationDrawArgs_safe v) drawSafe (k, input) (shape, shape, ()) fun {_} v => ?_).trans ?_
    · cases v with
      | head => exact Safe.Values.var_apply _ _ _
      | tail v =>
          cases v with
          | head => exact Safe.Values.var_apply _ _ _
          | tail v => nomatch v
    · exact (subst_at RePPL.Distributions.Beta.Code.beta RePPL.Distributions.Beta.Law.beta_safe _
        (fun {_} v => by
          cases v with
          | head => exact Safe.projectSecond (Safe.var _)
          | tail v =>
              cases v with
              | head => exact Safe.projectFirst (Safe.var _)
              | tail v => nomatch v)
        coinDraw_safe ((shape, shape), ()) (shape, shape, ()) fun {_} v => by
          cases v with
          | head =>
              change meaning (Phrase.projectSecond (context := [.product (.real .positive) (.real .positive)]) (.var .head))
                (Safe.projectSecond (Safe.var .head)) ((shape, shape), ()) = shape
              rw [Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]; rfl
          | tail v =>
              cases v with
              | head =>
                  change meaning (Phrase.projectFirst (context := [.product (.real .positive) (.real .positive)]) (.var .head))
                    (Safe.projectFirst (Safe.var .head)) ((shape, shape), ()) = shape
                  rw [Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply]; rfl
              | tail v => nomatch v).symm
  have hBodyMass : ∀ table,
      SFinite.mass (space .unit) (meaning _ bodySafe (table, input)) =
        (coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).likelihoodsAt
          (activePairs (relationEntryList part tuples values mask)) table := by
    intro table
    change SFinite.mass (space .unit)
      (Laws.embed (Grade.join .sfin .prob) (space .unit) (meaning _ bodySafe (table, input))) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ bodySafe vmapSafe (Safe.ret Safe.unit) (table, input),
      SFinite.mass_bind]
    have hRetOne : (fun x : (space (.tensor [count] .unit)).Carrier => SFinite.mass (space .unit)
        (((Laws.embed .prob (space .unit)).comp
          ((meaning (Code.ret (context := .tensor [count] .unit :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count) .unit) (Safe.ret Safe.unit)).comp
            (Space.pair (Hom.identity _) (Hom.constant _ _ (table, input))))) x)) =
        fun _ => ENNReal.one := by
      funext x
      change SFinite.mass (space .unit)
        (Laws.embed .prob (space .unit)
          (meaning (Code.ret (context := .tensor [count] .unit :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count) .unit) (Safe.ret Safe.unit) (x, table, input))) = ENNReal.one
      rw [Safe.Rules.ret_everywhere_of _ (Safe.ret Safe.unit) Safe.unit, Space.Laws.embed_unit .prob]
      exact SFinite.mass_pure (space := space .unit) ()
    change lintegral _ _ = _
    rw [hRetOne, lintegral_const, ENNReal.one_mul, ← SFinite.mass_apply]
    refine vmap_masked_mass (.tensor [arity] .nat) (.real .unitInterval) coinCell
      (.tabulate (.var .head)) _ vmapSafe (Safe.tabulate (Safe.var _)) laneSafe table input
      (fun l => mask l) (fun l => blockKeyVal part (tuples l)) (fun l => values l) fun l => ?_
    have hIdx : meaning (Phrase.tabulate (context := .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count) (.var .head))
        (Safe.tabulate (Safe.var _)) (table, input) l = l := by
      rw [Safe.Values.tabulate_apply (context := .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count)
          (.var .head) (Safe.tabulate (Safe.var _)) (Safe.var _) (table, input) l,
        Safe.Values.var_apply]
      rfl
    rw [hIdx, Safe.Meaning.sumCases_everywhere _ _ _ laneSafe scrutSafe obsCallSafe
        elseSafe (l, table, input), Space.Operations.sumCases_apply]
    have hScrutTrue : mask l = true →
        meaning (.ite (.tensorIndex (.var (.tail (.tail .head))) (.var .head)) (.inl .unit) (.inr .unit))
          scrutSafe (l, table, input) = (Sum.inl () : (space (.sum .unit .unit)).Carrier) := by
      intro hm
      rw [Safe.Values.ite_apply _ _ _ scrutSafe (Safe.tensorIndex (Safe.var _) (Safe.var _))
          (Safe.inl Safe.unit) (Safe.inr Safe.unit),
        Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply]
      change (bif mask l then meaning (Phrase.inl (context := .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count) .unit) (Safe.inl Safe.unit) (l, table, input)
        else _) = _
      rw [hm, Bool.cond_true, Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply]
    have hScrutFalse : mask l = false →
        meaning (.ite (.tensorIndex (.var (.tail (.tail .head))) (.var .head)) (.inl .unit) (.inr .unit))
          scrutSafe (l, table, input) = (Sum.inr () : (space (.sum .unit .unit)).Carrier) := by
      intro hm
      rw [Safe.Values.ite_apply _ _ _ scrutSafe (Safe.tensorIndex (Safe.var _) (Safe.var _))
          (Safe.inl Safe.unit) (Safe.inr Safe.unit),
        Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply]
      change (bif mask l then _
        else meaning (Phrase.inr (context := .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count) .unit) (Safe.inr Safe.unit) (l, table, input)) = _
      rw [hm, Bool.cond_false, Safe.Rules.inr_apply _ _ Safe.unit, Safe.Rules.unit_apply]
    cases hm : mask l with
    | false =>
        rw [hScrutFalse hm]
        change SFinite.mass (space .unit)
          (meaning (Code.lift (context := .unit :: .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count) (Code.ret .unit))
            elseSafe ((), l, table, input)) = ENNReal.one
        rw [meaning_lift (Code.ret (context := .unit :: .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count) .unit) (Safe.ret Safe.unit),
          Safe.Rules.ret_everywhere_of _ (Safe.ret Safe.unit) Safe.unit, Space.Laws.embed_unit .prob]
        exact SFinite.mass_pure (space := space .unit) ()
    | true =>
        rw [hScrutTrue hm]
        change SFinite.mass (space .unit) (meaning _ obsCallSafe ((), l, table, input)) =
          coinCell.likelihoodAt (values l) (table (blockKeyVal part (tuples l)))
        have hSub : meaning _ obsCallSafe ((), l, table, input) =
            meaning Examples.Domains.Cognition.Relational.Source.observe observe_safe
              (values l, table (blockKeyVal part (tuples l)), ()) := by
          refine subst_at Examples.Domains.Cognition.Relational.Source.observe observe_safe
            (relationObsArgs (items := items) (arity := arity) (count := count)).substitution
            (fun v => relationObsArgs_safe v) obsCallSafe
            ((), l, table, input) (values l, table (blockKeyVal part (tuples l)), ()) fun {_} v => ?_
          cases v with
          | head =>
              change meaning (Phrase.tensorIndex (context := .unit :: .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count)
                  (.var (.tail (.tail (.tail (.tail .head))))) (.var (.tail .head)))
                (Safe.tensorIndex (Safe.var _) (Safe.var _)) ((), l, table, input) = values l
              rw [Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
                Safe.Values.var_apply, Safe.Values.var_apply]
              rfl
          | tail v =>
              cases v with
              | head =>
                  change meaning (Phrase.app (context := .unit :: .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count)
                      (.var (.tail (.tail .head))) _)
                    (Safe.app (Safe.var _) (Safe.Substituted.phraseCall_safe blockKey_safe (fun v => relationBlockArgs_safe v)))
                    ((), l, table, input) = table (blockKeyVal part (tuples l))
                  rw [Safe.Values.app_apply _ _ _ (Safe.var _)
                      (Safe.Substituted.phraseCall_safe blockKey_safe (fun v => relationBlockArgs_safe v)),
                    Safe.Values.var_apply]
                  congr 1
                  refine (subst_at Examples.Domains.Cognition.Relational.Source.blockKey blockKey_safe
                    (relationBlockArgs (items := items) (arity := arity) (count := count)).substitution
                    (fun w => relationBlockArgs_safe w) _
                    ((), l, table, input) (tuples l, part, ()) fun {_} w => ?_).trans ?_
                  · cases w with
                    | head =>
                        change meaning (Phrase.tensorIndex (context := .unit :: .index [count] :: .arrow (.tensor [arity] .nat) (.real .unitInterval) :: RelationCtx items arity count)
                            (.var (.tail (.tail (.tail (.tail (.tail .head)))))) (.var (.tail .head)))
                          (Safe.tensorIndex (Safe.var _) (Safe.var _)) ((), l, table, input) = tuples l
                        rw [Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
                          Safe.Values.var_apply, Safe.Values.var_apply]
                        rfl
                    | tail w =>
                        cases w with
                        | head => exact Safe.Values.var_apply _ _ _
                        | tail w => nomatch w
                  · refine Hom.ext fun axis => ?_
                    change meaning (Phrase.tabulate (context := [.tensor [arity] (.index [items]), .tensor [items] .nat])
                        (.tensorIndex (.var (.tail (.tail .head))) (.tensorIndex (.var (.tail .head)) (.var .head))))
                      (Safe.tabulate (Safe.tensorIndex (Safe.var _) (Safe.tensorIndex (Safe.var _) (Safe.var _))))
                      ((tuples l, part, ()) : (environment [.tensor [arity] (.index [items]), .tensor [items] .nat]).Carrier) axis = _
                    rw [Safe.Values.tabulate_apply (context := [.tensor [arity] (.index [items]), .tensor [items] .nat]) _
                        (Safe.tabulate (Safe.tensorIndex (Safe.var _) (Safe.tensorIndex (Safe.var _) (Safe.var _))))
                        (Safe.tensorIndex (Safe.var _) (Safe.tensorIndex (Safe.var _) (Safe.var _)))
                        ((tuples l, part, ()) : (environment [.tensor [arity] (.index [items]), .tensor [items] .nat]).Carrier) axis,
                      Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.tensorIndex (Safe.var _) (Safe.var _)),
                      Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
                      Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply]
                    rfl
              | tail v => nomatch v
        rw [hSub]
        exact observe_mass (table (blockKeyVal part (tuples l))) (values l)
  exact mem_table_mass (.tensor [arity] .nat) (.real .unitInterval) coinCell coinCell_absorbs
    _ _ relation_safe drawSafe bodySafe input (shape, shape)
    (activePairs (relationEntryList part tuples values mask)) hDrawAgrees hBodyMass

/-- As a `Unit`-valued `Measure`, `Examples.Domains.Cognition.Relational.Source.relation` is `scale (relationEvidenceVal, pure ())`. -/
@[trust_claim] theorem relation_unit_law {items arity count : Nat}
    (input : (environment (RelationCtx items arity count)).Carrier) :
    meaning (@Examples.Domains.Cognition.Relational.Source.relation items arity count) relation_safe input =
      SFinite.scale (space .unit)
        (relationEvidenceVal input.2.2.2.2.1 input.2.2.2.1 input.2.2.1 input.2.1 input.1,
          SFinite.pure (space .unit) ()) := by
  have hMass := relation_mass input
  have hUnit : ∀ law : SFinite.Law (space .unit),
      law = SFinite.scale (space .unit) (SFinite.mass (space .unit) law, SFinite.pure (space .unit) ()) := by
    intro law
    have hId : Hom.comp (Hom.constant (Space.terminal randomSource) (space .unit) ())
        (Space.terminate (space .unit)) = Hom.identity (space .unit) := Hom.ext fun () => rfl
    have hMapId : (SFinite.map (Hom.identity (space .unit))).apply law = law :=
      congrArg (fun f => Hom.apply f law) (SFinite.map_id (space .unit))
    calc law
      _ = (SFinite.map (Hom.identity (space .unit))).apply law := hMapId.symm
      _ = (SFinite.map (Hom.constant (Space.terminal randomSource) (space .unit) ())).apply
            ((SFinite.map (Space.terminate (space .unit))).apply law) := by
            rw [← hId]
            exact congrArg (fun f => Hom.apply f law) (SFinite.map_comp _ _)
      _ = (SFinite.map (Hom.constant (Space.terminal randomSource) (space .unit) ())).apply
            (SFinite.score (SFinite.mass (space .unit) law)) := by rw [SFinite.discard]
      _ = SFinite.scale (space .unit) (SFinite.mass (space .unit) law, SFinite.pure (space .unit) ()) :=
            (SFinite.scale_pure _ _).symm
  rw [hUnit (meaning (@Examples.Domains.Cognition.Relational.Source.relation items arity count) relation_safe input), hMass]

end RelationCollapse

section ListTensorBridge

private def posFromRightFn {α : Type} [DecidableEq α] (target : α) (ps : List α) : Nat × Nat :=
  ps.foldr (fun p acc => (acc.1 + 1, if p = target then acc.1 else acc.2)) (0, 0)

private theorem posFromRightFn_fst {α : Type} [DecidableEq α] (target : α) (ps : List α) :
    (posFromRightFn target ps).1 = ps.length := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      show (posFromRightFn target rest).1 + 1 = rest.length + 1
      exact congrArg (· + 1) ih

private theorem posFromRightFn_getElem {α : Type} [DecidableEq α] :
    ∀ (ps : List α) (_ : ps.Nodup) (k : Nat) (hk : k < ps.length),
      (posFromRightFn ps[k] ps).2 = ps.length - 1 - k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | p :: rest, _, 0, _ => by
      simp only [posFromRightFn, List.foldr_cons, List.getElem_cons_zero, ↓reduceIte,
        List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
      exact posFromRightFn_fst p rest
  | p :: rest, hNodup, k + 1, hk => by
      obtain ⟨hNotMem, hRest⟩ := List.nodup_cons.mp hNodup
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      have hNe : p ≠ rest[k] := fun h => hNotMem (h ▸ List.getElem_mem hk')
      simp only [posFromRightFn, List.foldr_cons, List.getElem_cons_succ, hNe, ↓reduceIte,
        List.length_cons]
      have ih := posFromRightFn_getElem rest hRest k hk'
      simp only [posFromRightFn] at ih
      omega

def getFromRightFn (idxFromRight : Nat) (xs : List Nat) : Nat × Nat :=
  xs.foldr (fun x acc => (acc.1 + 1, if acc.1 = idxFromRight then x else acc.2)) (0, 0)

private theorem getFromRightFn_fst (idxFromRight : Nat) (xs : List Nat) :
    (getFromRightFn idxFromRight xs).1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      show (getFromRightFn idxFromRight rest).1 + 1 = rest.length + 1
      exact congrArg (· + 1) ih

private theorem getFromRightFn_getElem :
    ∀ (xs : List Nat) (k : Nat) (hk : k < xs.length),
      (getFromRightFn (xs.length - 1 - k) xs).2 = xs[k]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | x :: rest, 0, _ => by
      change (if (getFromRightFn rest.length rest).1 = rest.length then x
        else (getFromRightFn rest.length rest).2) = x
      rw [getFromRightFn_fst, ite_eq_left rfl]
  | x :: rest, k + 1, hk => by
      have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
      have hNe : rest.length ≠ rest.length - 1 - k := by omega
      have hIdxEq : (x :: rest).length - 1 - (k + 1) = rest.length - 1 - k := by
        simp only [List.length_cons]; omega
      rw [hIdxEq]
      change (if (getFromRightFn (rest.length - 1 - k) rest).1 = rest.length - 1 - k then x
        else (getFromRightFn (rest.length - 1 - k) rest).2) = rest[k]
      rw [getFromRightFn_fst, ite_eq_right hNe]
      exact getFromRightFn_getElem rest k hk'

/-- Index from the right of `target : Fin [items]` in `Shape.enumerate [items]`,
computed with zero subtraction and zero tensor literals. -/
@[reducible] def posFromRightCode {context : Ctx} (items : Nat)
    (target : Val context (.index [items])) : Val context .nat :=
  ch% (foldr (fun (slot : Fin [items]) (state : ℕ × ℕ) =>
    (state.1 + 1, if slot == target then state.1 else state.2))
    (0, 0) (range items)).2

/-- Read the element at offset `idxFromRight` from the end of `xs : List ℕ`. -/
@[reducible] def getFromRightCode {context : Ctx}
    (idxFromRight : Val context .nat) (xs : Val context (.list .nat)) : Val context .nat :=
  ch% (foldr (fun (item : ℕ) (state : ℕ × ℕ) =>
    (state.1 + 1, if state.1 == idxFromRight then item else state.2))
    (0, 0) xs).2

/-- Convert a runtime partition list `xs : List ℕ` (length `items`) to a tensor `ℕ^[items]`. -/
@[reducible] def listToTensorCode {context : Ctx} (items : Nat)
    (xs : Val context (.list .nat)) : Val context (.tensor [items] .nat) :=
  ch% ⟨(slot : Fin [items]) ↦ getFromRightCode (posFromRightCode items slot) xs⟩

theorem posFromRightCode_pure {context : Ctx} (items : Nat)
    {target : Val context (.index [items])} (ht : Core.Pure target) :
    Core.Pure (posFromRightCode items target) := by
  have htW := (Phrase.admitted_rename target
    (Renaming.shift [.product .nat .nat, .index [items]])).trans ht
  exact snd_pure' rfl rfl (listFold_pure'
    (lam_pure' rfl rfl (lam_pure' rfl rfl
      (pair_pure'
        (binary_pure' .natAdd (fst_pure' rfl rfl (var_pure' .head rfl)) rfl)
        (ite_pure'
          (Bool.and_eq_true_iff.mpr ⟨rfl, htW⟩)
          (fst_pure' rfl rfl (var_pure' .head rfl))
          (snd_pure' rfl rfl (var_pure' .head rfl))))))
    (pair_pure' rfl rfl) rfl)

theorem getFromRightCode_pure {context : Ctx}
    {idx : Val context .nat} {xs : Val context (.list .nat)}
    (hi : Core.Pure idx) (hx : Core.Pure xs) :
    Core.Pure (getFromRightCode idx xs) := by
  have hiW := (Phrase.admitted_rename idx
    (Renaming.shift [.product .nat .nat, .nat])).trans hi
  exact snd_pure' rfl rfl (listFold_pure'
    (lam_pure' rfl rfl (lam_pure' rfl rfl
      (pair_pure'
        (binary_pure' .natAdd (fst_pure' rfl rfl (var_pure' .head rfl)) rfl)
        (ite_pure'
          (binary_pure' .natEq (fst_pure' rfl rfl (var_pure' .head rfl)) hiW)
          (var_pure' (.tail .head) rfl)
          (snd_pure' rfl rfl (var_pure' .head rfl))))))
    (pair_pure' rfl rfl) hx)

theorem listToTensorCode_pure {context : Ctx} (items : Nat)
    {xs : Val context (.list .nat)} (hx : Core.Pure xs) :
    Core.Pure (listToTensorCode items xs) :=
  tabulate_pure' (getFromRightCode_pure (posFromRightCode_pure items (var_pure' .head rfl))
    ((Phrase.admitted_rename _ _).trans hx))

theorem posFromRightCode_safe {context : Ctx} (items : Nat)
    {target : Val context (.index [items])} (ht : Safe target Measure.Set.univ) :
    Safe (posFromRightCode items target) Measure.Set.univ :=
  Safe.projectSecond (Safe.listFold
    (Safe.lam (Safe.lam (Safe.pair (Safe.binary .natAdd (Safe.projectFirst (Safe.var _)) (Safe.nat 1))
      (Safe.ite (Safe.indexEq (Safe.var _) (Safe.rename _ _ ht))
        (Safe.projectFirst (Safe.var _)) (Safe.projectSecond (Safe.var _))))))
    (Safe.pair (Safe.nat 0) (Safe.nat 0)) (Safe.nullary _))

theorem getFromRightCode_safe {context : Ctx}
    {idx : Val context .nat} {xs : Val context (.list .nat)}
    (hi : Safe idx Measure.Set.univ) (hx : Safe xs Measure.Set.univ) :
    Safe (getFromRightCode idx xs) Measure.Set.univ :=
  Safe.projectSecond (Safe.listFold
    (Safe.lam (Safe.lam (Safe.pair (Safe.binary .natAdd (Safe.projectFirst (Safe.var _)) (Safe.nat 1))
      (Safe.ite (Safe.binary .natEq (Safe.projectFirst (Safe.var _)) (Safe.rename _ _ hi))
        (Safe.var _) (Safe.projectSecond (Safe.var _))))))
    (Safe.pair (Safe.nat 0) (Safe.nat 0)) hx)

theorem listToTensorCode_safe {context : Ctx} (items : Nat)
    {xs : Val context (.list .nat)} (hx : Safe xs Measure.Set.univ) :
    Safe (listToTensorCode items xs) Measure.Set.univ :=
  Safe.tabulate (getFromRightCode_safe (posFromRightCode_safe items (Safe.var _))
    (Safe.rename _ _ hx))

/-- Semantic conversion from `List Nat` to a 1-D `ℕ^[items]` tensor. -/
noncomputable def listToTensor (items : Nat) (z : List Nat) :
    (space (.tensor [items] .nat)).Carrier where
  toFun := fun e => z.getD e.1.val 0
  map_random := fun {random} hE => by
    intro s _
    have hPre : Measure.Set.preimage (fun seed => z.getD (random seed).1.val 0) s =
        Measure.Set.preimage random (fun e => s (z.getD e.1.val 0)) := rfl
    rw [hPre]
    exact hE (Space.discrete_measurable _)

/-- Semantic conversion from a 1-D `ℕ^[items]` tensor to a `List Nat` of length `items`. -/
noncomputable def toListTensor {items : Nat} (p : (space (.tensor [items] .nat)).Carrier) : List Nat :=
  (Shape.enumerate [items]).map p.toFun

theorem enumerate_oneDim (items : Nat) :
    Shape.enumerate [items] = (List.finRange items).map fun i => (i, ()) := by
  have flatten : ∀ cs : List (Fin items),
      cs.flatMap (fun item => [(item, ())]) = cs.map (fun item => (item, ())) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c rest ih => exact congrArg (List.cons (c, ())) ih
  exact flatten (List.finRange items)

theorem enumerate_oneDim_length (items : Nat) : (Shape.enumerate [items]).length = items := by
  rw [enumerate_oneDim, List.length_map, List.length_finRange]

theorem enumerate_oneDim_nodup (items : Nat) : (Shape.enumerate [items]).Nodup := by
  rw [enumerate_oneDim]
  exact List.Pairwise.map (fun i : Fin items => (i, ()))
    (fun _ _ hNe hEq => hNe (Prod.mk.inj hEq).1) (List.nodup_finRange items)

theorem enumerate_oneDim_getElem (items : Nat) (k : Nat) (hk : k < (Shape.enumerate [items]).length) :
    (Shape.enumerate [items])[k] = (⟨k, enumerate_oneDim_length items ▸ hk⟩, ()) := by
  simp only [enumerate_oneDim, List.getElem_map, List.getElem_finRange]
  exact Prod.ext (Fin.ext rfl) rfl

theorem toListTensor_length {items : Nat} (p : (space (.tensor [items] .nat)).Carrier) :
    (toListTensor p).length = items := by
  unfold toListTensor
  rw [List.length_map, enumerate_oneDim_length]

theorem toListTensor_getElem {items : Nat} (p : (space (.tensor [items] .nat)).Carrier)
    (k : Nat) (hk : k < items) :
    (toListTensor p)[k]'((toListTensor_length p).symm ▸ hk) = p (⟨k, hk⟩, ()) := by
  unfold toListTensor
  rw [List.getElem_map, enumerate_oneDim_getElem items k ((enumerate_oneDim_length items).symm ▸ hk)]

theorem listToTensor_toListTensor {items : Nat} (p : (space (.tensor [items] .nat)).Carrier) :
    listToTensor items (toListTensor p) = p := by
  refine Hom.ext fun ⟨⟨k, hk⟩, u⟩ => ?_
  cases u
  show (toListTensor p).getD k 0 = p (⟨k, hk⟩, ())
  rw [list_getD_eq_getElem _ _ ((toListTensor_length p).symm ▸ hk), toListTensor_getElem p k hk]

theorem toListTensor_listToTensor {items : Nat} {z : List Nat} (hlen : z.length = items) :
    toListTensor (listToTensor items z) = z := by
  refine List.ext_getElem ((toListTensor_length _).trans hlen.symm) fun k hk₁ hk₂ => ?_
  rw [toListTensor_getElem _ k (hlen ▸ hk₂)]
  show z.getD k 0 = z[k]
  exact list_getD_eq_getElem z 0 hk₂

theorem posFromRightCode_apply {context : Ctx} (items : Nat)
    {target : Val context (.index [items])} (ht : Safe target Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (posFromRightCode items target) (posFromRightCode_safe items ht) input =
      items - 1 - (meaning target ht input).1.val := by
  let htW := Safe.rename _ (Renaming.shift [.product .nat .nat, .index [items]]) ht
  let bodySafe := Safe.pair (Safe.binary .natAdd (Safe.projectFirst (Safe.var .head)) (Safe.nat 1))
    (Safe.ite (Safe.indexEq (Safe.var (.tail .head)) htW) (Safe.projectFirst (Safe.var .head))
      (Safe.projectSecond (Safe.var .head)))
  change (meaning (Phrase.projectSecond (Phrase.listFold (.lam (.lam _)) (.pair (.nat 0) (.nat 0)) (.nullary (.positions [items]))))
    (Safe.projectSecond (Safe.listFold (Safe.lam (Safe.lam bodySafe)) (Safe.pair (Safe.nat 0) (Safe.nat 0)) (Safe.nullary _))) input) = _
  rw [Safe.Rules.projectSecond_apply _ _ (Safe.listFold (Safe.lam (Safe.lam bodySafe))
      (Safe.pair (Safe.nat 0) (Safe.nat 0)) (Safe.nullary _)),
    Safe.Values.listFold_apply _ _ (.nullary (.positions [items])) _
      (Safe.lam (Safe.lam bodySafe)) (Safe.pair (Safe.nat 0) (Safe.nat 0)) (Safe.nullary _) input,
    Safe.Rules.nullary_apply]
  change (List.foldr (α := Shape.Index [items]) (β := Nat × Nat) _ _
    (FirstOrder.List.decode (element := .index [items])
      (FirstOrder.List.encode (element := .index [items]) (Shape.enumerate [items])))).2 = _
  rw [FirstOrder.List.decode_encode]
  have hStep : ∀ (p : Shape.Index [items]) (acc : Nat × Nat),
      meaning _ (Safe.lam (Safe.lam bodySafe)) input p acc =
        (acc.1 + 1, if p = meaning target ht input then acc.1 else acc.2) := by
    intro p acc
    have hFstSafe : Safe (Phrase.binary .natAdd (Phrase.projectFirst (Phrase.var (.head : Var (.product .nat .nat :: .index [items] :: context) _))) (Phrase.nat 1)) Measure.Set.univ :=
      Safe.binary .natAdd (Safe.projectFirst (Safe.var _)) (Safe.nat 1)
    have hSndSafe : Safe (Phrase.ite (Phrase.indexEq (Phrase.var (.tail .head : Var (.product .nat .nat :: .index [items] :: context) _)) _)
        (Phrase.projectFirst (Phrase.var .head)) (Phrase.projectSecond (Phrase.var .head))) Measure.Set.univ :=
      Safe.ite (Safe.indexEq (Safe.var _) htW)
        (Safe.projectFirst (Safe.var _)) (Safe.projectSecond (Safe.var _))
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam bodySafe)) (Safe.lam bodySafe) input p,
      Safe.Values.lam_apply _ (Safe.lam bodySafe) bodySafe (p, input) acc,
      Safe.Rules.pair_apply _ _ bodySafe hFstSafe hSndSafe,
      Safe.Values.binary_apply _ _ _ hFstSafe (Safe.projectFirst (Safe.var .head)) (Safe.nat 1),
      Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply,
      Safe.Rules.nat_apply,
      Safe.Values.ite_apply _ _ _ hSndSafe (Safe.indexEq (Safe.var (.tail .head)) htW)
        (Safe.projectFirst (Safe.var .head)) (Safe.projectSecond (Safe.var .head)),
      Safe.Rules.indexEq_apply _ _ _ (Safe.var (.tail .head)) htW,
      Safe.Values.var_apply,
      rename2_at (a := .index [items]) (b := .product .nat .nat) ht input p acc,
      Safe.Rules.projectFirst_apply _ _ (Safe.var .head),
      Safe.Rules.projectSecond_apply _ _ (Safe.var .head),
      Safe.Values.var_apply]
    change (acc.1 + 1, bif decide (p = meaning target ht input) then acc.1 else acc.2) = _
    by_cases heq : p = meaning target ht input
    · simp only [heq, decide_true, Bool.cond_true, ↓reduceIte]
    · simp only [heq, decide_false, Bool.cond_false, ↓reduceIte]
  have hInit : meaning (context := context) (.pair (.nat 0) (.nat 0)) (Safe.pair (Safe.nat 0) (Safe.nat 0)) input = ((0 : Nat), (0 : Nat)) := by
    rw [Safe.Rules.pair_apply _ _ _ (Safe.nat 0) (Safe.nat 0), Safe.Rules.nat_apply]
  have hFoldEq : ∀ (ps : List (Shape.Index [items])),
      ps.foldr (fun p acc => meaning _ (Safe.lam (Safe.lam bodySafe)) input p acc)
        (meaning (context := context) (.pair (.nat 0) (.nat 0)) (Safe.pair (Safe.nat 0) (Safe.nat 0)) input) =
        posFromRightFn (meaning target ht input) ps := by
    intro ps
    induction ps with
    | nil => exact hInit
    | cons p rest ih =>
        rw [List.foldr_cons, ih, hStep]
        by_cases heq : p = meaning target ht input <;>
          simp only [posFromRightFn, List.foldr_cons, heq, ↓reduceIte]
  rw [hFoldEq]
  obtain ⟨⟨k, hk⟩, u⟩ := meaning target ht input
  cases u
  have hAt : (Shape.enumerate [items])[k]'((enumerate_oneDim_length items).symm ▸ hk) = (⟨k, hk⟩, ()) :=
    enumerate_oneDim_getElem items k ((enumerate_oneDim_length items).symm ▸ hk)
  have hRes := posFromRightFn_getElem (Shape.enumerate [items]) (enumerate_oneDim_nodup items) k
    ((enumerate_oneDim_length items).symm ▸ hk)
  rw [hAt, enumerate_oneDim_length] at hRes
  have hDec : (fun a b : Shape.Index [items] => Classical.propDecidable (a = b)) =
      Shape.instDecidableEqIndex [items] := Subsingleton.elim _ _
  change (@posFromRightFn (Shape.Index [items]) (fun a b => Classical.propDecidable (a = b))
      (⟨k, hk⟩, ()) (Shape.enumerate [items])).2 = items - 1 - k
  rw [hDec]
  exact hRes

theorem getFromRightCode_apply {context : Ctx}
    {idx : Val context .nat} {xs : Val context (.list .nat)}
    (hi : Safe idx Measure.Set.univ) (hx : Safe xs Measure.Set.univ)
    (input : (environment context).Carrier)
    (k : Nat) (hk : k < (FirstOrder.List.decode (element := .nat) (meaning xs hx input)).length)
    (hIdx : meaning idx hi input =
      (FirstOrder.List.decode (element := .nat) (meaning xs hx input)).length - 1 - k) :
    meaning (getFromRightCode idx xs) (getFromRightCode_safe hi hx) input =
      (FirstOrder.List.decode (element := .nat) (meaning xs hx input))[k] := by
  let hiW := Safe.rename _ (Renaming.shift [.product .nat .nat, .nat]) hi
  let bodySafe := Safe.pair (Safe.binary .natAdd (Safe.projectFirst (Safe.var .head)) (Safe.nat 1))
    (Safe.ite (Safe.binary .natEq (Safe.projectFirst (Safe.var .head)) hiW) (Safe.var (.tail .head))
      (Safe.projectSecond (Safe.var .head)))
  change (meaning (Phrase.projectSecond (Phrase.listFold (.lam (.lam _)) (.pair (.nat 0) (.nat 0)) xs))
    (Safe.projectSecond (Safe.listFold (Safe.lam (Safe.lam bodySafe)) (Safe.pair (Safe.nat 0) (Safe.nat 0)) hx)) input) = _
  rw [Safe.Rules.projectSecond_apply _ _ (Safe.listFold (Safe.lam (Safe.lam bodySafe))
      (Safe.pair (Safe.nat 0) (Safe.nat 0)) hx),
    Safe.Values.listFold_apply _ _ xs _ (Safe.lam (Safe.lam bodySafe))
      (Safe.pair (Safe.nat 0) (Safe.nat 0)) hx input]
  have hStep : ∀ (x : Nat) (acc : Nat × Nat),
      meaning _ (Safe.lam (Safe.lam bodySafe)) input x acc =
        (acc.1 + 1, if acc.1 = meaning idx hi input then x else acc.2) := by
    intro x acc
    have hFstSafe : Safe (Phrase.binary .natAdd (Phrase.projectFirst (Phrase.var (.head : Var (.product .nat .nat :: .nat :: context) _))) (Phrase.nat 1)) Measure.Set.univ :=
      Safe.binary .natAdd (Safe.projectFirst (Safe.var _)) (Safe.nat 1)
    have hSndSafe : Safe (Phrase.ite (Phrase.binary .natEq (Phrase.projectFirst (Phrase.var (.head : Var (.product .nat .nat :: .nat :: context) _))) _)
        (Phrase.var (.tail .head)) (Phrase.projectSecond (Phrase.var .head))) Measure.Set.univ :=
      Safe.ite (Safe.binary .natEq (Safe.projectFirst (Safe.var _)) hiW)
        (Safe.var _) (Safe.projectSecond (Safe.var _))
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam bodySafe)) (Safe.lam bodySafe) input x,
      Safe.Values.lam_apply _ (Safe.lam bodySafe) bodySafe (x, input) acc,
      Safe.Rules.pair_apply _ _ bodySafe hFstSafe hSndSafe,
      Safe.Values.binary_apply _ _ _ hFstSafe (Safe.projectFirst (Safe.var .head)) (Safe.nat 1),
      Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply,
      Safe.Rules.nat_apply,
      Safe.Values.ite_apply _ _ _ hSndSafe (Safe.binary .natEq (Safe.projectFirst (Safe.var .head)) hiW)
        (Safe.var (.tail .head)) (Safe.projectSecond (Safe.var .head)),
      Safe.Values.binary_apply _ _ _ _ (Safe.projectFirst (Safe.var .head)) hiW,
      Safe.Rules.projectFirst_apply _ _ (Safe.var .head),
      Safe.Rules.projectSecond_apply _ _ (Safe.var .head),
      Safe.Values.var_apply, Safe.Values.var_apply,
      rename2_at (a := .nat) (b := .product .nat .nat) hi input x acc]
    change (acc.1 + 1, bif decide (acc.1 = meaning idx hi input) then x else acc.2) = _
    by_cases heq : acc.1 = meaning idx hi input
    · simp only [heq, decide_true, Bool.cond_true, ↓reduceIte]
    · simp only [heq, decide_false, Bool.cond_false, ↓reduceIte]
  have hFoldEq : ∀ (ys : List Nat),
      ys.foldr (fun x acc => meaning _ (Safe.lam (Safe.lam bodySafe)) input x acc)
        (meaning (context := context) (.pair (.nat 0) (.nat 0)) (Safe.pair (Safe.nat 0) (Safe.nat 0)) input) =
        getFromRightFn (meaning idx hi input) ys := by
    intro ys
    induction ys with
    | nil =>
        rw [List.foldr_nil, Safe.Rules.pair_apply _ _ _ (Safe.nat 0) (Safe.nat 0), Safe.Rules.nat_apply]
        rfl
    | cons y rest ih =>
        rw [List.foldr_cons, ih, hStep]
        rfl
  rw [hFoldEq, hIdx]
  exact getFromRightFn_getElem _ k hk

theorem getFromRightCode_eval {context : Ctx}
    {idx : Val context .nat} {xs : Val context (.list .nat)}
    (hi : Safe idx Measure.Set.univ) (hx : Safe xs Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (getFromRightCode idx xs) (getFromRightCode_safe hi hx) input =
      (getFromRightFn (meaning idx hi input) (FirstOrder.List.decode (element := .nat) (meaning xs hx input))).2 := by
  let hiW := Safe.rename _ (Renaming.shift [.product .nat .nat, .nat]) hi
  let bodySafe := Safe.pair (Safe.binary .natAdd (Safe.projectFirst (Safe.var .head)) (Safe.nat 1))
    (Safe.ite (Safe.binary .natEq (Safe.projectFirst (Safe.var .head)) hiW) (Safe.var (.tail .head))
      (Safe.projectSecond (Safe.var .head)))
  change (meaning (Phrase.projectSecond (Phrase.listFold (.lam (.lam _)) (.pair (.nat 0) (.nat 0)) xs))
    (Safe.projectSecond (Safe.listFold (Safe.lam (Safe.lam bodySafe)) (Safe.pair (Safe.nat 0) (Safe.nat 0)) hx)) input) = _
  rw [Safe.Rules.projectSecond_apply _ _ (Safe.listFold (Safe.lam (Safe.lam bodySafe))
      (Safe.pair (Safe.nat 0) (Safe.nat 0)) hx),
    Safe.Values.listFold_apply _ _ xs _ (Safe.lam (Safe.lam bodySafe))
      (Safe.pair (Safe.nat 0) (Safe.nat 0)) hx input]
  have hStep : ∀ (x : Nat) (acc : Nat × Nat),
      meaning _ (Safe.lam (Safe.lam bodySafe)) input x acc =
        (acc.1 + 1, if acc.1 = meaning idx hi input then x else acc.2) := by
    intro x acc
    have hFstSafe : Safe (Phrase.binary .natAdd (Phrase.projectFirst (Phrase.var (.head : Var (.product .nat .nat :: .nat :: context) _))) (Phrase.nat 1)) Measure.Set.univ :=
      Safe.binary .natAdd (Safe.projectFirst (Safe.var _)) (Safe.nat 1)
    have hSndSafe : Safe (Phrase.ite (Phrase.binary .natEq (Phrase.projectFirst (Phrase.var (.head : Var (.product .nat .nat :: .nat :: context) _))) _)
        (Phrase.var (.tail .head)) (Phrase.projectSecond (Phrase.var .head))) Measure.Set.univ :=
      Safe.ite (Safe.binary .natEq (Safe.projectFirst (Safe.var _)) hiW)
        (Safe.var _) (Safe.projectSecond (Safe.var _))
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam bodySafe)) (Safe.lam bodySafe) input x,
      Safe.Values.lam_apply _ (Safe.lam bodySafe) bodySafe (x, input) acc,
      Safe.Rules.pair_apply _ _ bodySafe hFstSafe hSndSafe,
      Safe.Values.binary_apply _ _ _ hFstSafe (Safe.projectFirst (Safe.var .head)) (Safe.nat 1),
      Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply,
      Safe.Rules.nat_apply,
      Safe.Values.ite_apply _ _ _ hSndSafe (Safe.binary .natEq (Safe.projectFirst (Safe.var .head)) hiW)
        (Safe.var (.tail .head)) (Safe.projectSecond (Safe.var .head)),
      Safe.Values.binary_apply _ _ _ _ (Safe.projectFirst (Safe.var .head)) hiW,
      Safe.Rules.projectFirst_apply _ _ (Safe.var .head),
      Safe.Rules.projectSecond_apply _ _ (Safe.var .head),
      Safe.Values.var_apply, Safe.Values.var_apply,
      rename2_at (a := .nat) (b := .product .nat .nat) hi input x acc]
    change (acc.1 + 1, bif decide (acc.1 = meaning idx hi input) then x else acc.2) = _
    by_cases heq : acc.1 = meaning idx hi input
    · simp only [heq, decide_true, Bool.cond_true, ↓reduceIte]
    · simp only [heq, decide_false, Bool.cond_false, ↓reduceIte]
  have hFoldEq : ∀ (ys : List Nat),
      ys.foldr (fun x acc => meaning _ (Safe.lam (Safe.lam bodySafe)) input x acc)
        (meaning (context := context) (.pair (.nat 0) (.nat 0)) (Safe.pair (Safe.nat 0) (Safe.nat 0)) input) =
        getFromRightFn (meaning idx hi input) ys := by
    intro ys
    induction ys with
    | nil =>
        rw [List.foldr_nil, Safe.Rules.pair_apply _ _ _ (Safe.nat 0) (Safe.nat 0), Safe.Rules.nat_apply]
        rfl
    | cons y rest ih =>
        rw [List.foldr_cons, ih, hStep]
        rfl
  rw [hFoldEq]

theorem listToTensorCode_eval {context : Ctx} (items : Nat)
    {xs : Val context (.list .nat)} (hx : Safe xs Measure.Set.univ)
    (input : (environment context).Carrier) (i : Shape.Index [items]) :
    meaning (listToTensorCode items xs) (listToTensorCode_safe items hx) input i =
      (getFromRightFn (items - 1 - i.1.val)
        (FirstOrder.List.decode (element := .nat) (meaning xs hx input))).2 := by
  let envPt : (environment (.index [items] :: context)).Carrier := (i, input)
  have hPosSafe := posFromRightCode_safe items
    (Safe.var (.head : Var (.index [items] :: context) _))
  have hBodySafe := getFromRightCode_safe hPosSafe (Safe.rename _ (Renaming.weaken (.index [items])) hx)
  change (meaning (Phrase.tabulate (getFromRightCode (posFromRightCode items (Val.var .head))
      (xs.rename (Renaming.weaken (.index [items]))))) (Safe.tabulate hBodySafe) input) i = _
  rw [Safe.Values.tabulate_apply _ (Safe.tabulate hBodySafe) hBodySafe input i]
  have hRen : meaning (xs.rename (Renaming.weaken (.index [items])))
      (Safe.rename _ (Renaming.weaken (.index [items])) hx) envPt =
      meaning xs hx input :=
    rename_at xs hx (Renaming.weaken (.index [items])) (Safe.rename _ (Renaming.weaken (.index [items])) hx)
      envPt input (fun _ => rfl)
  have hPos := posFromRightCode_apply items (Safe.var (.head : Var (.index [items] :: context) _)) envPt
  rw [Safe.Values.var_apply] at hPos
  have hGet := getFromRightCode_eval (context := .index [items] :: context)
    (hi := hPosSafe) (hx := Safe.rename _ (Renaming.weaken (.index [items])) hx) envPt
  rw [hPos, hRen] at hGet
  exact hGet

theorem listToTensorCode_apply {context : Ctx} (items : Nat)
    {xs : Val context (.list .nat)} (hx : Safe xs Measure.Set.univ)
    (input : (environment context).Carrier)
    (hlen : (FirstOrder.List.decode (element := .nat) (meaning xs hx input)).length = items) :
    meaning (listToTensorCode items xs) (listToTensorCode_safe items hx) input =
      listToTensor items (FirstOrder.List.decode (element := .nat) (meaning xs hx input)) := by
  refine Hom.ext fun ⟨⟨k, hk⟩, u⟩ => ?_
  cases u
  let envPt : (environment (.index [items] :: context)).Carrier := ((⟨k, hk⟩, ()), input)
  have hPosSafe := posFromRightCode_safe items
    (Safe.var (.head : Var (.index [items] :: context) _))
  have hBodySafe := getFromRightCode_safe hPosSafe (Safe.rename _ (Renaming.weaken (.index [items])) hx)
  change (meaning (Phrase.tabulate (getFromRightCode (posFromRightCode items (Val.var .head))
      (xs.rename (Renaming.weaken (.index [items]))))) (Safe.tabulate hBodySafe) input) (⟨k, hk⟩, ()) = _
  rw [Safe.Values.tabulate_apply _ (Safe.tabulate hBodySafe) hBodySafe input (⟨k, hk⟩, ())]
  have hRen : meaning (xs.rename (Renaming.weaken (.index [items])))
      (Safe.rename _ (Renaming.weaken (.index [items])) hx) envPt =
      meaning xs hx input :=
    rename_at xs hx (Renaming.weaken (.index [items])) (Safe.rename _ (Renaming.weaken (.index [items])) hx)
      envPt input (fun _ => rfl)
  have hPos := posFromRightCode_apply items (Safe.var (.head : Var (.index [items] :: context) _)) envPt
  rw [Safe.Values.var_apply] at hPos
  have hGet := getFromRightCode_apply
    (context := .index [items] :: context)
    (hi := hPosSafe) (hx := Safe.rename _ (Renaming.weaken (.index [items])) hx) envPt k
    (by rw [hRen, hlen]; exact hk) (by rw [hRen, hlen]; exact hPos)
  refine hGet.trans ?_
  simp only [hRen]
  show (FirstOrder.List.decode (element := .nat) (meaning xs hx input))[k]'(by omega) =
    (FirstOrder.List.decode (element := .nat) (meaning xs hx input)).getD k (0 : Nat)
  exact (list_getD_eq_getElem _ (0 : Nat) (by omega)).symm

/-- `relationEvidenceVal` is invariant under canonical relabeling of the partition. -/
@[trust_claim] theorem relationEvidence_canon {items arity count : Nat}
    (shape : (space (.real .positive)).Carrier)
    (z : List Nat) (hlen : z.length = items)
    (tuples : (space (.tensor [count] (.tensor [arity] (.index [items])))).Carrier)
    (values : (space (.tensor [count] .bool)).Carrier)
    (mask : (space (.tensor [count] .bool)).Carrier) :
    relationEvidenceVal shape (listToTensor items (PitmanYor.canon z)) tuples values mask =
      relationEvidenceVal shape (listToTensor items z) tuples values mask := by
  let f : (space (.tensor [arity] .nat)).Carrier → (space (.tensor [arity] .nat)).Carrier :=
    fun k =>
      { toFun := fun axis => (PitmanYor.firstUse z).idxOf (k axis)
        map_random := fun {random} hAxis => by
          intro s _
          have hPre : Measure.Set.preimage (fun seed => (PitmanYor.firstUse z).idxOf (k (random seed))) s =
              Measure.Set.preimage (fun seed => k (random seed))
                (fun n => s ((PitmanYor.firstUse z).idxOf n)) := rfl
          rw [hPre]
          exact (k.map_random hAxis) (Space.discrete_measurable _) }
  have hKeyEq : ∀ (t : (space (.tensor [arity] (.index [items]))).Carrier),
      blockKeyVal (listToTensor items (PitmanYor.canon z)) t =
        f (blockKeyVal (listToTensor items z) t) := by
    intro t
    refine Hom.ext fun axis => ?_
    have hk : (t axis).1.val < z.length := hlen.symm ▸ (t axis).1.isLt
    have hkC : (t axis).1.val < (PitmanYor.canon z).length := (PitmanYor.canon_length z).symm ▸ hk
    show (PitmanYor.canon z).getD (t axis).1.val 0 =
      (PitmanYor.firstUse z).idxOf (z.getD (t axis).1.val 0)
    rw [list_getD_eq_getElem _ _ hkC, list_getD_eq_getElem _ _ hk]
    simp only [PitmanYor.canon, List.getElem_map]
  have hPairsMap :
      activePairs (relationEntryList (listToTensor items (PitmanYor.canon z)) tuples values mask) =
        (activePairs (relationEntryList (listToTensor items z) tuples values mask)).map
          fun p => (f p.1, p.2) := by
    have hGen : ∀ (rows : List (Shape.Index [count])),
        activePairs (rows.map fun r => (mask r, (blockKeyVal (listToTensor items (PitmanYor.canon z)) (tuples r), values r))) =
          (activePairs (rows.map fun r => (mask r, (blockKeyVal (listToTensor items z) (tuples r), values r)))).map
            fun p => (f p.1, p.2) := by
      intro rows
      induction rows with
      | nil => rfl
      | cons r rs ih =>
          simp only [List.map_cons, activePairs, List.filter_cons]
          cases mask r with
          | false => exact ih
          | true =>
              unfold activePairs at ih
              show (blockKeyVal (listToTensor items (PitmanYor.canon z)) (tuples r), values r) :: _ =
                (f (blockKeyVal (listToTensor items z) (tuples r)), values r) :: _
              rw [hKeyEq (tuples r), ih]
    exact hGen (Shape.enumerate [count])
  have hMemIn : ∀ p ∈ activePairs (relationEntryList (listToTensor items z) tuples values mask),
      ∀ axis : Shape.Index [arity], p.1 axis ∈ PitmanYor.firstUse z := by
    intro p hp axis
    have hEx : ∃ r, blockKeyVal (listToTensor items z) (tuples r) = p.1 := by
      unfold activePairs relationEntryList at hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      have he' := (List.mem_filter.mp he).1
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp he'
      exact ⟨r, rfl⟩
    obtain ⟨r, hr⟩ := hEx
    rw [← hr]
    have hk : (tuples r axis).1.val < z.length := hlen.symm ▸ (tuples r axis).1.isLt
    change z.getD (tuples r axis).1.val 0 ∈ PitmanYor.firstUse z
    rw [list_getD_eq_getElem z 0 hk]
    exact (PitmanYor.mem_firstUse z _).mpr (List.getElem_mem hk)
  have hIdxInj : ∀ {x y : Nat}, x ∈ PitmanYor.firstUse z → y ∈ PitmanYor.firstUse z →
      (PitmanYor.firstUse z).idxOf x = (PitmanYor.firstUse z).idxOf y → x = y := by
    intro x y hx hy hEq
    have hxLt := List.idxOf_lt_length_iff.mpr hx
    have hyLt := List.idxOf_lt_length_iff.mpr hy
    have h1 := List.getElem_idxOf hxLt
    have h2 := List.getElem_idxOf hyLt
    rw [← h1, ← h2]
    simp only [hEq]
  unfold relationEvidenceVal
  rw [hPairsMap]
  refine table_evidenceOver_relabel (.tensor [arity] .nat) (.real .unitInterval) coinCell f _ _ ?_
  intro a ha b hb hfa
  refine Hom.ext fun axis => ?_
  have hAx : (PitmanYor.firstUse z).idxOf (a.1 axis) = (PitmanYor.firstUse z).idxOf (b.1 axis) :=
    congrArg (fun t => t axis) hfa
  exact hIdxInj (hMemIn a ha axis) (hMemIn b hb axis) hAx

end ListTensorBridge

section LabelsStickToCRP

theorem enumerateMap_measurable {items : Nat} (es : List (Shape.Index [items])) :
    MeasurableMap (Measure.Space.pi fun _ : Shape.Index [items] => Measure.Space.discrete Nat)
      (Measure.Space.discrete (List Nat)) (fun f => es.map f) := by
  have hCoord : ∀ (e : Shape.Index [items]),
      MeasurableMap (Measure.Space.pi fun _ : Shape.Index [items] => Measure.Space.discrete Nat)
        (Measure.Space.discrete Nat) (fun f => f e) :=
    fun e => Measure.Space.coordinate_measurable (fun _ : Shape.Index [items] => Measure.Space.discrete Nat) e
  induction es with
  | nil =>
      intro t _
      by_cases hNil : t []
      · have hEq : Set.preimage (fun _ : Shape.Index [items] → Nat => ([] : List Nat)) t = Set.univ := by
          funext _; exact propext ⟨fun _ => trivial, fun _ => hNil⟩
        change (Measure.Space.pi _).Measurable (Set.preimage (fun _ => []) t)
        rw [hEq]
        exact (Measure.Space.pi _).univ
      · have hEq : Set.preimage (fun _ : Shape.Index [items] → Nat => ([] : List Nat)) t = Set.empty := by
          funext _; exact propext ⟨fun ht => hNil ht, False.elim⟩
        change (Measure.Space.pi _).Measurable (Set.preimage (fun _ => []) t)
        rw [hEq]
        exact (Measure.Space.pi _).empty
  | cons e rest ih =>
      intro t _
      change (Measure.Space.pi _).Measurable (Set.preimage (fun f : Shape.Index [items] → Nat => f e :: rest.map f) t)
      have hPre : Set.preimage (fun f => f e :: rest.map f) t =
          Set.preimage (fun f => (f e, rest.map f)) (fun p : Nat × List Nat => t (p.1 :: p.2)) := rfl
      rw [hPre]
      have hProdDisc : (Measure.Space.product (Measure.Space.discrete Nat)
          (Measure.Space.discrete (List Nat))).Measurable
          (fun p : Nat × List Nat => t (p.1 :: p.2)) := by
        have hUnion : (fun p : Nat × List Nat => t (p.1 :: p.2)) =
            Set.iUnion (fun code : Nat =>
              if h : ∃ p : Nat × List Nat,
                  Countable.Pair.encode (p.1, Countable.Pair.encodeList p.2) = code ∧ t (p.1 :: p.2) then
                Set.inter (Set.preimage Prod.fst (Set.singleton (Classical.choose h).1))
                  (Set.preimage Prod.snd (Set.singleton (Classical.choose h).2))
              else Set.empty) := by
          funext ⟨n, xs⟩
          apply propext
          constructor
          · intro ht
            have hEx : ∃ p : Nat × List Nat,
                Countable.Pair.encode (p.1, Countable.Pair.encodeList p.2) =
                  Countable.Pair.encode (n, Countable.Pair.encodeList xs) ∧ t (p.1 :: p.2) :=
              ⟨(n, xs), rfl, ht⟩
            refine ⟨Countable.Pair.encode (n, Countable.Pair.encodeList xs), ?_⟩
            dsimp only
            rw [dite_eq_left hEx]
            have hSpec := (Classical.choose_spec hEx).1
            have hPairEq := Countable.Pair.encode_injective hSpec
            have hFst : (Classical.choose hEx).1 = n := (Prod.mk.inj hPairEq).1
            have hSnd : (Classical.choose hEx).2 = xs :=
              Countable.Pair.encodeList_injective (Prod.mk.inj hPairEq).2
            exact ⟨hFst.symm, hSnd.symm⟩
          · rintro ⟨code, hMem⟩
            by_cases hEx : ∃ p : Nat × List Nat,
                Countable.Pair.encode (p.1, Countable.Pair.encodeList p.2) = code ∧ t (p.1 :: p.2)
            · rw [dite_eq_left hEx] at hMem
              obtain ⟨hFst, hSnd⟩ := hMem
              have hEqP : (n, xs) = Classical.choose hEx := Prod.ext hFst hSnd
              rw [hEqP]
              exact (Classical.choose_spec hEx).2
            · rw [dite_eq_right hEx] at hMem
              exact False.elim hMem
        rw [hUnion]
        apply Measure.Space.iUnion
        intro code
        by_cases hEx : ∃ p : Nat × List Nat,
            Countable.Pair.encode (p.1, Countable.Pair.encodeList p.2) = code ∧ t (p.1 :: p.2)
        · rw [dite_eq_left hEx]
          exact (Measure.Space.product _ _).inter
            (Measure.Space.first_measurable _ _ (Measure.Space.discrete_measurable _))
            (Measure.Space.second_measurable _ _ (Measure.Space.discrete_measurable _))
        · rw [dite_eq_right hEx]
          exact (Measure.Space.product _ _).empty
      exact Measure.Space.pair_measurable (hCoord e) ih hProdDisc

theorem toListTensor_measurable {items : Nat} :
    MeasurableMap (space (.tensor [items] .nat)).toMeasurable (Space.discrete (List Nat))
      (toListTensor (items := items)) := by
  intro s _ random hRand
  have hEq : Set.preimage (toListTensor (items := items)) s =
      Set.preimage (toAtomic (.tensor [items] .nat))
        (fun f : Shape.Index [items] → Nat => s ((Shape.enumerate [items]).map f)) := rfl
  rw [hEq]
  exact FirstOrder.Values.toAtomic_measurable (.tensor [items] .nat)
    (enumerateMap_measurable (Shape.enumerate [items]) (Measure.Space.discrete_measurable _)) hRand

private theorem labels_singleSort_innerKernel {items : Nat}
    (input : (environment (Params 1 items)).Carrier)
    (table : (space (TableTy 1)).Carrier)
    (hGood : RowsGood (sorts := 1) (items := items) (table, input)) :
    let sort0 : Shape.Index [1] := (⟨0, Nat.zero_lt_one⟩, ())
    let innerMem : Code (TableTy 1 :: Params 1 items) .prob (.arrow (.index [items]) .nat) :=
      Code.mem (.index [items])
        (RePPL.Distributions.Stick.Support.searchCertificate.code.subst
          (searchArguments (sorts := 1) (items := items)))
    let innerBind : Code (TableTy 1 :: Params 1 items) .prob (.tensor [items] .nat) :=
      ch% do
        let assignment ← innerMem
        return ⟨(entity : Fin [items]) ↦ assignment entity⟩
    let hInnerMemSafe : Safe innerMem (RowsGood (sorts := 1) (items := items)) :=
      memOn (.index [items])
        (safe_restrict _ (fun point good => good point.1)
          (RegionCertificate.subst_pullback _ RePPL.Distributions.Stick.Support.searchCertificate.safe
            searchArguments searchArguments_admitted))
        (Space.Memo.MemoResult.firstOrder (.index [items]) .nat)
    let hInnerBindSafe : Safe innerBind (RowsGood (sorts := 1) (items := items)) :=
      Safe.Meaning.bind_safe _ _ hInnerMemSafe (safe_restrict _ (fun _ _ => trivial) (by safe))
    (SFinite.ofProbability (meaningOn innerBind (RowsGood (sorts := 1) (items := items))
        hInnerBindSafe ⟨(table, input), hGood⟩)).val.map
      (toListTensor (items := items)) toListTensor_measurable =
    Probability.Measure.Stick.allocationKernel
      Probability.Measure.Stick.unitBreak items
      (fun idx => RePPL.Distributions.Stick.Rows.tableRaw (.index [1]) table (sort0, idx)) := by
  intro sort0 innerMem innerBind hInnerMemSafe hInnerBindSafe
  have hRead := congrArg (fun l : SFinite.Law (space (.tensor [items] .nat)) => l.val)
    (Safe.Meaning.bind_embed innerMem _ hInnerBindSafe hInnerMemSafe
      (safe_restrict _ (fun _ _ => trivial) (by safe)) ⟨(table, input), hGood⟩)
  rw [SFinite.bind_val] at hRead
  let tabHom : Hom (space (.arrow (.index [items]) .nat)) (space (.tensor [items] .nat)) :=
    Hom.comp (meaning (context := .arrow (.index [items]) .nat :: TableTy 1 :: Params 1 items)
        ((Val.var (.tail .head)).app (Val.var .head)).tabulate (by safe))
      (Space.pair (Hom.identity _)
        (Hom.constant _ (environment (TableTy 1 :: Params 1 items)) (table, input)))
  have hTabMap : (SFinite.ofProbability (meaningOn innerBind _ hInnerBindSafe
        ⟨(table, input), hGood⟩)).val =
      (SFinite.ofProbability (meaningOn innerMem _ hInnerMemSafe
        ⟨(table, input), hGood⟩)).val.map tabHom tabHom.toMeasurable := by
    have hDet : SFinite.toKernel (Hom.comp (Laws.embed .prob (space (.tensor [items] .nat)))
          (Hom.comp (meaningOn (Code.ret ((Val.var (.tail .head)).app (Val.var .head)).tabulate) _
            (safe_restrict _ (fun _ _ => trivial) (by safe)))
            (Hom.comp ((RowsGood (sorts := 1) (items := items)).extendMap _)
              (Space.pair (Hom.identity _) (Hom.constant _ _ ⟨(table, input), hGood⟩))))) =
        Measure.Kernel.deterministic tabHom tabHom.toMeasurable := by
      apply Measure.Kernel.ext
      intro fn
      change (SFinite.ofProbability (meaningOn (Code.ret _) _ _ _)).val = _
      rw [meaningOn_eq_meaning (Code.ret _) (Safe.ret (by safe)),
        Safe.Rules.ret_everywhere_of _ (Safe.ret (by safe)) (by safe)]
      rfl
    rw [hDet, Measure.bind_deterministic] at hRead
    exact hRead
  have hTabAtom : (fun fn : (space (.arrow (.index [items]) .nat)).Carrier =>
        toListTensor (items := items) (tabHom fn)) =
      fun fn => (Shape.enumerate [items]).map (toAtomic (.memo (.index [items]) .nat) fn) := by
    funext fn
    unfold toListTensor
    apply List.map_congr_left
    intro e _
    let envPt : (environment (.arrow (.index [items]) .nat :: TableTy 1 :: Params 1 items)).Carrier :=
      (fn, (table, input))
    have hTabSafe : Safe (Phrase.tabulate (context := .arrow (.index [items]) .nat :: TableTy 1 :: Params 1 items)
        ((Val.var (.tail .head)).app (Val.var .head))) Measure.Set.univ :=
      Safe.tabulate (Safe.app (Safe.var _) (Safe.var _))
    change meaning (Phrase.tabulate ((Val.var (.tail .head)).app (Val.var .head))) hTabSafe envPt e = fn e
    rw [Safe.Values.tabulate_apply _ hTabSafe (Safe.app (Safe.var _) (Safe.var _)) envPt e,
      Safe.Values.app_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  let ptGood : (Region.space (RowsGood (sorts := 1) (items := items))).Carrier := ⟨(table, input), hGood⟩
  have hProd := FirstOrder.MemoProduct.selectedMemValue_isProduct
    (.index [items]) (Space.Memo.MemoResult.firstOrder (.index [items]) .nat)
    (Hom.comp (meaningOn _ _ hInnerMemSafe.mem_body)
      ((RowsGood (sorts := 1) (items := items)).extendMap (.index [items])))
    (.memo (.index [items]) .nat) ptGood
  apply Measure.ext_of_atoms Countable.Pair.encodeList Countable.Pair.encodeList_injective
    (fun _ => trivial)
  intro hist
  rw [Probability.Measure.Stick.allocationKernel_apply]
  have hRhs : Probability.Measure.Stick.overHistories items (fun raw =>
        if Set.singleton hist raw then
          Probability.Measure.Stick.drawMass
            (Probability.Measure.Stick.weight Probability.Measure.Stick.unitBreak
              (fun idx => RePPL.Distributions.Stick.Rows.tableRaw (.index [1]) table (sort0, idx)))
            raw
        else ENNReal.zero) =
      if hist.length = items then
        Probability.Measure.Stick.drawMass
          (Probability.Measure.Stick.weight Probability.Measure.Stick.unitBreak
            (fun idx => RePPL.Distributions.Stick.Rows.tableRaw (.index [1]) table (sort0, idx)))
          hist
      else ENNReal.zero := by
    calc _ = Probability.Measure.Stick.overHistories items (fun raw =>
            if raw = hist then
              Probability.Measure.Stick.drawMass
                (Probability.Measure.Stick.weight Probability.Measure.Stick.unitBreak
                  (fun idx => RePPL.Distributions.Stick.Rows.tableRaw (.index [1]) table (sort0, idx)))
                raw
            else ENNReal.zero) := by
          apply Probability.Measure.Stick.overHistories_congr
          intro raw _
          by_cases hSame : raw = hist <;>
            simp only [Set.singleton, hSame, ite_eq_left, ite_eq_right, not_false_eq_true]
      _ = _ := Probability.Measure.Stick.overHistories_singleton items hist _
  rw [hRhs, hTabMap]
  erw [Measure.map_comp]
  have hLawEq : (SFinite.ofProbability (meaningOn innerMem _ hInnerMemSafe
        ⟨(table, input), hGood⟩)).val.map
      (fun fn => toListTensor (items := items) (tabHom fn))
      (Measure.MeasurableMap.comp toListTensor_measurable tabHom.toMeasurable) =
      (FirstOrder.Values.lawMeasure .prob (.memo (.index [items]) .nat)
        (meaningOn innerMem _ hInnerMemSafe ⟨(table, input), hGood⟩)).map
        (fun f : Shape.Index [items] → Nat => (Shape.enumerate [items]).map f)
        (enumerateMap_measurable (Shape.enumerate [items])) := by
    rw [FirstOrder.Values.lawMeasure_eq .prob (.memo (.index [items]) .nat)]
    erw [Measure.map_comp _ _ _ (FirstOrder.Values.toAtomic_measurable (.memo (.index [items]) .nat))
      (enumerateMap_measurable (Shape.enumerate [items]))]
    exact FirstOrder.ProductRead.map_congr_fun _ _ _ hTabAtom
  change ((SFinite.ofProbability (meaningOn innerMem _ hInnerMemSafe
      ⟨(table, input), hGood⟩)).val.map _ _) (Set.singleton hist) = _
  rw [hLawEq, Measure.map_apply _ _ _ trivial]
  by_cases hLen : hist.length = items
  · rw [ite_eq_left hLen]
    have hPreCyl : Set.preimage (fun f : Shape.Index [items] → Nat => (Shape.enumerate [items]).map f)
          (Set.singleton hist) =
        Measure.Pi.cylinder (Shape.enumerate [items]) (fun e => Set.singleton (hist.getD e.1.val 0)) := by
      funext f
      apply propext
      constructor
      · intro hEq e _
        have hk : e.1.val < hist.length := hLen.symm ▸ e.1.isLt
        have hGet := congrArg (fun l : List Nat => l[e.1.val]?) hEq
        rw [List.getElem?_eq_getElem (by rw [List.length_map, enumerate_oneDim_length]; exact e.1.isLt),
          List.getElem?_eq_getElem hk, List.getElem_map,
          enumerate_oneDim_getElem items e.1.val ((enumerate_oneDim_length items).symm ▸ e.1.isLt)] at hGet
        have hFe : f (⟨e.1.val, e.1.isLt⟩, ()) = hist[e.1.val] := Option.some.inj hGet
        change f e = hist.getD e.1.val 0
        rw [list_getD_eq_getElem hist 0 hk]
        exact hFe
      · intro hCyl
        refine List.ext_getElem ((List.length_map ..).trans ((enumerate_oneDim_length items).trans hLen.symm)) ?_
        intro k hk₁ hk₂
        rw [List.getElem_map, enumerate_oneDim_getElem items k (List.length_map .. ▸ hk₁)]
        have hMem : (⟨k, hLen ▸ hk₂⟩, ()) ∈ Shape.enumerate [items] := by
          rw [enumerate_oneDim]
          exact List.mem_map.mpr ⟨⟨k, hLen ▸ hk₂⟩, List.mem_finRange _, rfl⟩
        have hAt := hCyl _ hMem
        change f (⟨k, hLen ▸ hk₂⟩, ()) = hist.getD k 0 at hAt
        rw [list_getD_eq_getElem hist 0 hk₂] at hAt
        exact hAt
    rw [hPreCyl]
    have hMemAt : meaningOn innerMem (RowsGood (sorts := 1) (items := items)) hInnerMemSafe ptGood =
        Space.Memo.selectedMemValue (.index [items]) hInnerMemSafe.mem_evidence
          (Hom.comp (meaningOn _ _ hInnerMemSafe.mem_body)
            ((RowsGood (sorts := 1) (items := items)).extendMap (.index [items]))) ptGood :=
      Safe.memOn_apply (.index [items]) _ hInnerMemSafe ptGood
    have hProdCyl := hProd (Shape.enumerate [items]) (enumerate_oneDim_nodup items)
      (fun e => Set.singleton (hist.getD e.1.val 0))
      (fun _ _ => Space.discrete_measurable _)
    change (FirstOrder.Values.lawMeasure .prob (.memo (.index [items]) .nat)
      (meaningOn innerMem (RowsGood (sorts := 1) (items := items)) hInnerMemSafe ptGood)) _ = _
    rw [hMemAt]
    refine hProdCyl.trans ?_
    have hCoordLaw : ∀ (e : Shape.Index [items]) (j : Nat),
        FirstOrder.Values.lawMeasure .prob .nat
            ((Hom.comp (meaningOn _ _ hInnerMemSafe.mem_body)
              ((RowsGood (sorts := 1) (items := items)).extendMap (.index [items])))
              (ofAtomic (Key.index [items]).firstOrder e, ⟨(table, input), hGood⟩))
            (Set.singleton j) =
          Probability.Measure.Stick.weight Probability.Measure.Stick.unitBreak
            (fun idx => RePPL.Distributions.Stick.Rows.tableRaw (.index [1]) table (sort0, idx)) j := by
      intro e j
      have rowSafe : Safe (row : Val (EntityContext 1 items) _) Measure.Set.univ := by
        unfold row; safe
      have hRowGood : RePPL.Distributions.Stick.Support.GoodSticks
          (meaning row rowSafe (e, (table, input)), ()) :=
        (RegionCertificate.pullback_at searchArguments searchArguments_admitted _
          (meaning row rowSafe (e, (table, input)), ()) fun bv _ => by
            cases bv with
            | head => rfl
            | tail bv => nomatch bv).mp (hGood e)
      have hSubLaw : meaningOn (RePPL.Distributions.Stick.Support.searchCertificate.code.subst
            (searchArguments (sorts := 1) (items := items))) _ hInnerMemSafe.mem_body
            ⟨(e, (table, input)), hGood⟩ =
          meaningOn RePPL.Distributions.Stick.Support.searchCertificate.code _
            RePPL.Distributions.Stick.Support.searchCertificate.safe
            ⟨(meaning row rowSafe (e, (table, input)), ()), hRowGood⟩ := by
        let baseImg := RegionCertificate.images (searchArguments (sorts := 1) (items := items))
          searchArguments_admitted
        let restImg := baseImg.restrict
          (smaller := (RowsGood (sorts := 1) (items := items)).extend (.index [items]))
          (fun _ _ => trivial)
        have hSubEq := (Ch.Meaning.Safe.Substitution.subst_safe
          RePPL.Distributions.Stick.Support.searchCertificate.code
          (searchArguments (sorts := 1) (items := items))
          restImg
          (fun point => by
            have hR : restImg.map point = baseImg.map ⟨point.val, trivial⟩ :=
              Ch.Meaning.Safe.Substitution.SafeKit.Images.map_restrict baseImg
                (smaller := (RowsGood (sorts := 1) (items := items)).extend (.index [items]))
                (fun _ _ => trivial) point
            exact hR.symm ▸ point.property point.val.1)
          RePPL.Distributions.Stick.Support.searchCertificate.safe).2
          ⟨(e, (table, input)), hGood⟩
        have hMapEq : restImg.map ⟨(e, (table, input)), hGood⟩ =
            (meaning row rowSafe (e, (table, input)), ()) :=
          Ch.Meaning.Safe.Substitution.environment_ext _ _ fun bv => by
            cases bv with
            | head =>
                have hR : restImg.map ⟨(e, (table, input)), hGood⟩ =
                    baseImg.map ⟨(e, (table, input)), trivial⟩ :=
                  Ch.Meaning.Safe.Substitution.SafeKit.Images.map_restrict baseImg
                    (smaller := (RowsGood (sorts := 1) (items := items)).extend (.index [items]))
                    (fun _ _ => trivial) ⟨(e, (table, input)), hGood⟩
                exact (congrArg (fun env => (Space.Types.lookup .head).apply env) hR).trans
                  ((Ch.Meaning.Safe.Substitution.SafeKit.Images.lookup_map baseImg .head _).trans
                    (meaningOn_eq_meaning _ _ _ _))
            | tail bv => nomatch bv
        refine hSubEq.trans ?_
        congr 1
        exact Subtype.ext hMapEq
      have hRowSort : (toAtomic (Key.index [1]).firstOrder).apply (input.1.toFun e) = sort0 := by
        obtain ⟨⟨s, hs⟩, u⟩ := (toAtomic (Key.index [1]).firstOrder).apply (input.1.toFun e)
        cases u
        have h0 : s = 0 := by omega
        subst h0; rfl
      have hRowEq : (fun idx => ((meaning row rowSafe (e, (table, input)), ()).1 idx).val) =
          fun idx => RePPL.Distributions.Stick.Rows.tableRaw (.index [1]) table (sort0, idx) := by
        funext idx
        rw [← hRowSort]
        unfold RePPL.Distributions.Stick.Rows.tableRaw
        unfold row at rowSafe ⊢
        simp (disch := safe) only [meaning_simps]
        rfl
      have hLawAt : ∀ law : Probability.Law (space .nat),
          FirstOrder.Values.lawMeasure .prob .nat law (Set.singleton j) =
            (SFinite.ofProbability law).val (Set.singleton j) := fun law => by
        rw [FirstOrder.Values.lawMeasure_eq .prob .nat]
        exact (Measure.map_apply _ _ _ trivial).trans rfl
      rw [hLawAt]
      change (SFinite.ofProbability (meaningOn (RePPL.Distributions.Stick.Support.searchCertificate.code.subst
            (searchArguments (sorts := 1) (items := items))) _ hInnerMemSafe.mem_body
        ⟨(e, (table, input)), hGood⟩)).val (Set.singleton j) = _
      rw [hSubLaw]
      have hProm := RePPL.Distributions.Stick.Support.search_promote_law
        ⟨(meaning row rowSafe (e, (table, input)), ()), hRowGood⟩
      exact (congrArg (fun law : SFinite.Law (space .nat) => law.val (Set.singleton j)) hProm).trans
        ((RePPL.Distributions.Stick.Law.search_singleton _ hRowGood.1 j).trans
          (congrArg (fun f => Probability.Measure.Stick.weight Probability.Measure.Stick.unitBreak f j) hRowEq))
    have hMassProd : ∀ (n : Nat) (hLe : n ≤ items),
        Measure.Pi.massProduct ((List.finRange n).map fun i => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hLe⟩, ()))
            (fun e => FirstOrder.Values.lawMeasure .prob .nat
              ((Hom.comp (meaningOn _ _ hInnerMemSafe.mem_body)
                ((RowsGood (sorts := 1) (items := items)).extendMap (.index [items])))
                (ofAtomic (Key.index [items]).firstOrder e, ⟨(table, input), hGood⟩))
              (Set.singleton (hist.getD e.1.val 0))) =
          Probability.Measure.Stick.drawMass
            (Probability.Measure.Stick.weight Probability.Measure.Stick.unitBreak
              (fun idx => RePPL.Distributions.Stick.Rows.tableRaw (.index [1]) table (sort0, idx)))
            (hist.take n) := by
      intro n
      have hSing : ∀ (x : Shape.Index [items]) (g : Shape.Index [items] → ENNReal),
          Measure.Pi.massProduct [x] g = g x := fun x g => ENNReal.mul_one (g x)
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
          intro hLe
          have hTake : hist.take (n + 1) = hist.take n ++ [hist.getD n 0] := by
            have hn : n < hist.length := by omega
            rw [List.take_succ_eq_append_getElem hn, list_getD_eq_getElem hist 0 hn]
          rw [List.finRange_succ_last, List.map_append, List.map_singleton,
            Measure.Pi.massProduct_append, hSing, hTake, Probability.Measure.Stick.drawMass_snoc,
            hCoordLaw]
          congr 1
          rw [List.map_map]
          exact ih (Nat.le_of_succ_le hLe)
    have hFull := hMassProd items (Nat.le_refl items)
    rw [List.take_of_length_le (Nat.le_of_eq hLen)] at hFull
    rw [enumerate_oneDim]
    exact hFull
  · rw [ite_eq_right hLen]
    have hEmpty : Set.preimage (fun f : Shape.Index [items] → Nat => (Shape.enumerate [items]).map f)
          (Set.singleton hist) = Set.empty := by
      funext f
      apply propext
      constructor
      · intro hEq
        have hL := congrArg List.length hEq
        rw [List.length_map, enumerate_oneDim_length] at hL
        exact hLen hL.symm
      · exact False.elim
    rw [hEmpty, Measure.empty_apply]

/-- For `sorts = 1`, reading `Examples.Domains.Cognition.Relational.Source.labels` as a `List Nat` gives `Stick.allocation`. -/
@[trust_claim] theorem labels_singleSort_law {items : Nat}
    (input : (environment (Params 1 items)).Carrier) :
    let sort0 : Shape.Index [1] := (⟨0, Nat.zero_lt_one⟩, ())
    let row0Table : Measure (Measure.Space.pi fun _ : Nat => Measure.Real.borel) :=
      ((SFinite.ofProbability (meaning (Code.mem (.product (.index [1]) .nat)
          (RePPL.Distributions.Beta.Code.gammaRatio.subst (sticksImages (sorts := 1) (items := items))))
          (Safe.mem_firstOrder _ sticksBody_safe (.real .positive)) input)).val.map
        (RePPL.Distributions.Stick.Rows.tableRaw (.index [1]))
        (RePPL.Distributions.Stick.Rows.tableRaw_measurable (.index [1]))).map
        (fun full idx => full (sort0, idx))
        (Measure.Space.pi_reindex (fun _ : (atomic (Key.product (.index [1]) .nat).firstOrder).Carrier =>
          Measure.Real.borel) fun idx => (sort0, idx))
    (SFinite.ofProbability (meaning (@Examples.Domains.Cognition.Relational.Source.labels 1 items) labels_safe input)).val.map
        (toListTensor (items := items)) toListTensor_measurable =
      Probability.Measure.Stick.allocation Probability.Measure.Stick.unitBreak
        row0Table items := by
  intro sort0 row0Table
  have hEq := labels_eq (sorts := 1) (items := items)
  have hSticksSafe : Safe (Code.mem (.product (.index [1]) .nat)
      (RePPL.Distributions.Beta.Code.gammaRatio.subst (sticksImages (sorts := 1) (items := items))))
      Measure.Set.univ := Safe.mem_firstOrder _ sticksBody_safe (.real .positive)
  let innerMem : Code (TableTy 1 :: Params 1 items) .prob (.arrow (.index [items]) .nat) :=
    Code.mem (.index [items])
      (RePPL.Distributions.Stick.Support.searchCertificate.code.subst
        (searchArguments (sorts := 1) (items := items)))
  let innerBind : Code (TableTy 1 :: Params 1 items) .prob (.tensor [items] .nat) :=
    ch% do
      let assignment ← innerMem
      return ⟨(entity : Fin [items]) ↦ assignment entity⟩
  have hInnerMemSafe : Safe innerMem (RowsGood (sorts := 1) (items := items)) :=
    memOn (.index [items])
      (safe_restrict _ (fun point good => good point.1)
        (RegionCertificate.subst_pullback _ RePPL.Distributions.Stick.Support.searchCertificate.safe
          searchArguments searchArguments_admitted))
      (Space.Memo.MemoResult.firstOrder (.index [items]) .nat)
  have hInnerBindSafe : Safe innerBind (RowsGood (sorts := 1) (items := items)) :=
    Safe.Meaning.bind_safe _ _ hInnerMemSafe (safe_restrict _ (fun _ _ => trivial) (by safe))
  have hSupport : ∀ pt : (Region.space (Measure.Set.univ : Region (Params 1 items))).Carrier,
      SFinite.safe
        (Hom.comp (Laws.embed .prob (space (TableTy 1)))
          (meaningOn _ Measure.Set.univ hSticksSafe))
        (Region.bindRegion Measure.Set.univ (RowsGood (sorts := 1) (items := items)))
        pt := by
    intro pt
    refine enters_of_ae _ _ pt ?_
    rw [meaningOn_eq_meaning _ hSticksSafe]
    refine (RePPL.Distributions.Stick.Rows.table_rows_exhausting (.index [1]) _ sticksBody_safe
      concentrationAt (fun _ _ => Dedekind.zero) (fun _ _ => Dedekind.le_refl _)
      (fun _ _ => Dedekind.one_positive)
      (fun sort inp => by
        rw [Dedekind.neg_zero]
        exact (inp.2.1.toFun ((ofAtomic (Key.index [1]).firstOrder).apply sort)).property)
      (fun sort idx inp => sticksBody_law inp sort idx) pt.val).mono
      fun table good entity => ?_
    have rowSafe : Safe (row : Val (EntityContext 1 items) _) Measure.Set.univ := by
      unfold row; safe
    refine (RegionCertificate.pullback_at searchArguments searchArguments_admitted _
      (meaning row rowSafe (entity, (table, pt.val)), ()) fun bv _ => ?_).mpr ?_
    · cases bv with
      | head => rfl
      | tail bv => nomatch bv
    · have sorted := good ((toAtomic (Key.index [1]).firstOrder).apply (pt.val.1.toFun entity))
      have rowEq : RePPL.Distributions.Stick.Support.rawTable
            (meaning row rowSafe (entity, (table, pt.val)), ()) =
          fun idx => RePPL.Distributions.Stick.Rows.tableRaw (.index [1]) table
            ((toAtomic (Key.index [1]).firstOrder).apply (pt.val.1.toFun entity), idx) := by
        funext idx
        unfold RePPL.Distributions.Stick.Support.rawTable RePPL.Distributions.Stick.Rows.tableRaw
        unfold row at rowSafe ⊢
        simp (disch := safe) only [meaning_simps]
        rfl
      exact RePPL.Distributions.Stick.Rows.goodSticks_of_exhausting _ (rowEq ▸ sorted)
  have hBindSafe : Safe (Code.bind
      (Code.mem (.product (.index [1]) .nat)
        (RePPL.Distributions.Beta.Code.gammaRatio.subst (sticksImages (sorts := 1) (items := items))))
      innerBind) Measure.Set.univ :=
    bind_safe_on _ _ hSticksSafe (RowsGood (sorts := 1) (items := items))
      (Region.bindRegion_measurable Measure.Set.univ rowsGood_measurable)
      hInnerBindSafe hSupport
  have hGlue := congrArg (fun l : SFinite.Law (space (.tensor [items] .nat)) => l.val)
    (Safe.Meaning.bind_glue
      (Code.mem (.product (.index [1]) .nat)
        (RePPL.Distributions.Beta.Code.gammaRatio.subst (sticksImages (sorts := 1) (items := items))))
      innerBind
      hBindSafe
      hSticksSafe
      (Region.bindRegion_measurable Measure.Set.univ rowsGood_measurable)
      hInnerBindSafe hSupport (Region.everywhere (Params 1 items) input))
  rw [SFinite.glue_val] at hGlue
  have hMeaningEq : meaning (@Examples.Domains.Cognition.Relational.Source.labels 1 items) labels_safe input =
      meaningOn (Code.bind
        (Code.mem (.product (.index [1]) .nat)
          (RePPL.Distributions.Beta.Code.gammaRatio.subst (sticksImages (sorts := 1) (items := items))))
        innerBind) Measure.Set.univ hBindSafe
        (Region.everywhere (Params 1 items) input) := by
    have hCongr : ∀ (p q : Code (Params 1 items) .prob (.tensor [items] .nat))
        (hp : Safe p Measure.Set.univ) (hq : Safe q Measure.Set.univ),
        p = q → meaning p hp input = meaningOn q Measure.Set.univ hq (Region.everywhere (Params 1 items) input) := by
      intro p q hp hq hPQ
      subst hPQ
      exact (meaningOn_eq_meaning p hp hp (Region.everywhere (Params 1 items) input)).symm
    exact hCongr _ _ labels_safe hBindSafe hEq
  rw [hMeaningEq]
  change ((Laws.embed (Grade.prob.join Grade.prob) (space (.tensor [items] .nat))).apply
    (meaningOn _ Measure.Set.univ hBindSafe
      (Region.everywhere (Params 1 items) input))).val.map (toListTensor (items := items)) toListTensor_measurable = _
  rw [hGlue]
  change ((Laws.embed .prob (space (TableTy 1))
    (meaningOn _ Measure.Set.univ hSticksSafe (Region.everywhere (Params 1 items) input))).val.bind _).map _ _ = _
  rw [meaningOn_eq_meaning _ hSticksSafe hSticksSafe (Region.everywhere (Params 1 items) input)]
  erw [Measure.map_bind]
  rw [Probability.Measure.Stick.allocation, Measure.bind_map, Measure.bind_map]
  apply Measure.bind_congr_ae
  have hAeGood : (SFinite.ofProbability (meaning _ hSticksSafe input)).val.AE
      (fun table => RowsGood (sorts := 1) (items := items) (table, input)) := by
    have hS := hSupport (Region.everywhere (Params 1 items) input)
    change (SFinite.ofProbability (meaning _ hSticksSafe
      (Region.everywhere (Params 1 items) input).val)).val.AE _
    rw [← meaningOn_eq_meaning _ hSticksSafe hSticksSafe (Region.everywhere (Params 1 items) input)]
    exact hS
  exact hAeGood.mono fun table hGood => by
    change ((SFinite.extendZero (Region.bindRegion_measurable Measure.Set.univ rowsGood_measurable)
        (Hom.comp (Laws.embed .prob (space (.tensor [items] .nat)))
          (Hom.comp (meaningOn innerBind (RowsGood (sorts := 1) (items := items)) hInnerBindSafe)
            (Region.bindMap Measure.Set.univ (RowsGood (sorts := 1) (items := items)))))
        (Region.everywhere (Params 1 items) input, table)).val.map
      (toListTensor (items := items)) toListTensor_measurable) = _
    rw [SFinite.extendZero_inside (Region.bindRegion_measurable Measure.Set.univ rowsGood_measurable) _
      (Region.everywhere (Params 1 items) input, table) hGood]
    exact labels_singleSort_innerKernel input table hGood

/-- Canonicalized `Examples.Domains.Cognition.Relational.Source.labels (sorts := 1)` has the exact CRP / Pitman-Yor partition law. -/
@[trust_claim] theorem labels_singleSort_canon {items : Nat}
    (input : (environment (Params 1 items)).Carrier) :
    let sort0 : Shape.Index [1] := (⟨0, Nat.zero_lt_one⟩, ())
    let θ := (input.2.1.toFun sort0).val
    ((SFinite.ofProbability (meaning (@Examples.Domains.Cognition.Relational.Source.labels 1 items) labels_safe input)).val.map
        (toListTensor (items := items)) toListTensor_measurable).map
      PitmanYor.canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) =
      Probability.Measure.Stick.pitmanYorPartition θ Dedekind.zero items := by
  intro sort0 θ
  rw [labels_singleSort_law input]
  have hFullProd := (RePPL.Distributions.Stick.Rows.table_product (.index [1]) _ sticksBody_safe input).congr_laws
    (other := fun key : (atomic (Key.index [1]).firstOrder).Carrier × Nat =>
      Probability.Measure.Stick.pitmanYorLaws (concentrationAt key.1 input) Dedekind.zero key.2)
    (fun key => sticksBody_law input key.1 key.2)
  have hRowProd : Measure.Pi.IsProduct _ (Probability.Measure.Stick.pitmanYorLaws θ Dedekind.zero) :=
    hFullProd.reindex (fun idx : Nat => (sort0, idx)) (fun _ _ h => (Prod.mk.inj h).2)
  have hReg := crp_infinitePY (input.2.1.toFun sort0).property
  exact Probability.Measure.Stick.allocation_canon_pitmanYor hRowProd
    hReg.1 hReg.2.1 hReg.2.2 items

/-- `Stick.pitmanYorPartition θ 0 n` equals `CRP.pyPriorMeasure θ 0 reg n`. -/
@[trust_claim] theorem pitmanYorPartition_eq_pyPrior {θ : Dedekind.selection.Carrier}
    (hPos : Dedekind.lt Dedekind.zero θ) (n : Nat) :
    let reg : InfinitePY θ Dedekind.zero := crp_infinitePY hPos
    Probability.Measure.Stick.pitmanYorPartition θ Dedekind.zero n =
      pyPriorMeasure θ Dedekind.zero reg n := by
  intro reg
  apply Measure.ext_of_atoms Countable.Pair.encodeList Countable.Pair.encodeList_injective
    (fun _ => trivial)
  intro z
  rw [Probability.Measure.Stick.pitmanYorPartition_singleton_eppf reg.1 reg.2.1 reg.2.2]
  have hSing := pyPriorMeasure_singleton reg n z
  have hSetEq : (Set.singleton z : Set (List Nat)) = (· = z) := rfl
  rw [hSetEq, hSing]

end LabelsStickToCRP

section ExactSingleSort

/-- Enumerate all canonical partitions `(z, tables z)` of length `n` with no duplicates. -/
def bellAux : Nat → List (List Nat × Nat)
  | 0 => [([], 0)]
  | n + 1 =>
      (bellAux n).flatMap fun p =>
        (List.range (p.2 + 1)).map fun c => (p.1 ++ [c], max p.2 (c + 1))

/-- All canonical partitions (`Valid z ∧ z.length = n`) of `n` items. -/
def bellPartitions (n : Nat) : List (List Nat) :=
  (bellAux n).map Prod.fst

private theorem bellAux_spec :
    ∀ (n : Nat) (p : List Nat × Nat),
      p ∈ bellAux n ↔ PitmanYor.Valid p.1 ∧ p.1.length = n ∧ p.2 = PitmanYor.tables p.1
  | 0, (z, k) => by
      simp only [bellAux, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨.nil, rfl, rfl⟩
      · rintro ⟨_, hLen, hTab⟩
        cases z with
        | nil => exact ⟨rfl, hTab⟩
        | cons _ _ => simp at hLen
  | n + 1, (z, k) => by
      simp only [bellAux, List.mem_flatMap, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨⟨z₀, k₀⟩, hMem, c, hc, hEq⟩
        obtain ⟨hVal₀, hLen₀, hk₀⟩ := (bellAux_spec n (z₀, k₀)).mp hMem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        have hcLe : c ≤ PitmanYor.tables z₀ := by rw [← hk₀]; omega
        exact ⟨.snoc hVal₀ hcLe, by simp [hLen₀], by rw [PitmanYor.tables_snoc, hk₀]⟩
      · rintro ⟨hVal, hLen, hTab⟩
        cases hVal with
        | nil => simp at hLen
        | @snoc z₀ c hVal₀ hcLe =>
            have hLen₀ : z₀.length = n := by simp at hLen; exact hLen
            refine ⟨(z₀, PitmanYor.tables z₀), (bellAux_spec n _).mpr ⟨hVal₀, hLen₀, rfl⟩,
              c, by omega, ?_⟩
            exact Prod.ext rfl (by rw [hTab, PitmanYor.tables_snoc])

theorem mem_bellPartitions {n : Nat} {z : List Nat} :
    z ∈ bellPartitions n ↔ PitmanYor.Valid z ∧ z.length = n := by
  unfold bellPartitions
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hv, hl, _⟩ := (bellAux_spec n p).mp hp
    exact ⟨hv, hl⟩
  · rintro ⟨hv, hl⟩
    exact ⟨(z, PitmanYor.tables z), (bellAux_spec n _).mpr ⟨hv, hl, rfl⟩, rfl⟩

private theorem bellAux_nodup_fst : ∀ n : Nat, ((bellAux n).map Prod.fst).Nodup
  | 0 => by simp [bellAux]
  | n + 1 => by
      have ih := bellAux_nodup_fst n
      change (((bellAux n).flatMap fun p =>
        (List.range (p.2 + 1)).map fun c => (p.1 ++ [c], max p.2 (c + 1))).map Prod.fst).Nodup
      rw [List.map_flatMap]
      have hDisj : ∀ (xs : List (List Nat × Nat)),
          (xs.map Prod.fst).Nodup →
          (xs.flatMap fun p => (List.range (p.2 + 1)).map fun c => p.1 ++ [c]).Nodup := by
        intro xs hNo
        induction xs with
        | nil => exact List.nodup_nil
        | cons p rest ihR =>
            obtain ⟨hNotIn, hRestNo⟩ := List.nodup_cons.mp hNo
            rw [List.flatMap_cons, List.nodup_append]
            refine ⟨List.Pairwise.map (fun c => p.1 ++ [c])
                (fun _ _ hNe hEq => hNe (List.singleton_inj.mp (List.append_cancel_left hEq))) List.nodup_range,
              ihR hRestNo, ?_⟩
            intro a ha b hb hEq
            subst hEq
            obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp ha
            obtain ⟨q, hqMem, hqIn⟩ := List.mem_flatMap.mp hb
            obtain ⟨c₂, _, hEq2⟩ := List.mem_map.mp hqIn
            have hPre : q.1 = p.1 := (List.append_inj' hEq2 (by simp)).1
            exact hNotIn (hPre ▸ List.mem_map.mpr ⟨q, hqMem, rfl⟩)
      have hMapEq : (bellAux n).flatMap
            (fun p => ((List.range (p.2 + 1)).map fun c => (p.1 ++ [c], max p.2 (c + 1))).map Prod.fst) =
          (bellAux n).flatMap (fun p => (List.range (p.2 + 1)).map fun c => p.1 ++ [c]) := by
        congr 1; funext p; rw [List.map_map]; rfl
      rw [hMapEq]
      exact hDisj (bellAux n) ih

theorem bellPartitions_nodup (n : Nat) : (bellPartitions n).Nodup :=
  bellAux_nodup_fst n

/-- Factorial of `n` as a positive `Nat`. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem factNat_pos : ∀ n, 0 < factNat n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factNat_pos n)

/-- Product of `(count k - 1)!` over all occupied blocks of `z`, as a positive `Nat`. -/
def blockProductNat (z : List Nat) : Nat :=
  (PitmanYor.firstUse z).foldr (fun k acc => factNat (z.count k - 1) * acc) 1

theorem blockProductNat_pos (z : List Nat) : 0 < blockProductNat z := by
  unfold blockProductNat
  induction PitmanYor.firstUse z with
  | nil => exact Nat.zero_lt_one
  | cons k rest ih => exact Nat.mul_pos (factNat_pos _) ih

def posRatOfNatPos {n : Nat} (hn : 0 < n) :
    { q : Rat // (0 : Rat) < q } :=
  ⟨(n : Rat), by exact_mod_cast hn⟩

/-- `θ ^ m` in `ℝ>0`. -/
def powPosCode {context : Ctx} (θ : Val context (.real .positive)) :
    Nat → Val context (.real .positive)
  | 0 => ch% 1
  | m + 1 => ch% powPosCode θ m * θ

/-- `∏_{r=1}^m (θ + r)` in `ℝ>0`. -/
def risingOnePosCode {context : Ctx} (θ : Val context (.real .positive)) :
    Nat → Val context (.real .positive)
  | 0 => ch% 1
  | m + 1 =>
      let offset : Domain.RatIn .positive := posRatOfNatPos (Nat.succ_pos m)
      ch% risingOnePosCode θ m * (θ + offset)

/-- Pure positive-rational λCh term for `eppf θ 0 z` at a static canonical partition `z`. -/
def crpEppfCode {context : Ctx} (θ : Val context (.real .positive)) (z : List Nat) :
    Val context (.real .nonneg) :=
  if z = [] then ch% 1
  else
    let blocks : Domain.RatIn .positive := posRatOfNatPos (blockProductNat_pos z)
    ch% toNNReal (powPosCode θ ((PitmanYor.firstUse z).length - 1) /
      risingOnePosCode θ (z.length - 1) * blocks)

theorem powPosCode_pure {context : Ctx} {θ : Val context (.real .positive)}
    (hθ : Core.Pure θ) : ∀ m, Core.Pure (powPosCode θ m)
  | 0 => rfl
  | m + 1 => binary_pure' (.mul (d := .positive) (e := .positive) (r := .positive) rfl) (powPosCode_pure hθ m) hθ

theorem risingOnePosCode_pure {context : Ctx} {θ : Val context (.real .positive)}
    (hθ : Core.Pure θ) : ∀ m, Core.Pure (risingOnePosCode θ m)
  | 0 => rfl
  | m + 1 => binary_pure' (.mul (d := .positive) (e := .positive) (r := .positive) rfl) (risingOnePosCode_pure hθ m)
      (binary_pure' (.add (d := .positive) (e := .positive) (r := .positive) rfl) hθ rfl)

theorem crpEppfCode_pure {context : Ctx} {θ : Val context (.real .positive)}
    (hθ : Core.Pure θ) (z : List Nat) : Core.Pure (crpEppfCode θ z) := by
  unfold crpEppfCode
  split
  · rfl
  · exact unary_pure' _ (binary_pure' (.mul (d := .positive) (e := .positive) (r := .positive) rfl)
      (binary_pure' (.div (d := .positive) (e := .positive) (r := .positive) rfl) (powPosCode_pure hθ _) (risingOnePosCode_pure hθ _)) rfl)

private theorem powPosCode_val {context : Ctx} {θ : Val context (.real .positive)}
    (hθ : Core.Pure θ) (input : (environment context).Carrier) :
    ∀ m, (meaning (powPosCode θ m) (Safe.of_pure (powPosCode_pure hθ m) _) input).val =
      PitmanYor.rising (meaning θ (Safe.of_pure hθ _) input).val Dedekind.zero m
  | 0 => by
      change (meaning (Phrase.literal (context := context) (.real .positive) ⟨1, by decide⟩)
        (Safe.literal _ _) input).val = Dedekind.selection.ofRat 1
      rw [Safe.Rules.literal_apply]
      rfl
  | m + 1 => by
      have ih := powPosCode_val hθ input m
      change (meaning (Phrase.binary (.mul (d := .positive) (e := .positive) (r := .positive) rfl)
        (powPosCode θ m) θ)
        (Safe.binary _ (Safe.of_pure (powPosCode_pure hθ m) _) (Safe.of_pure hθ _)) input).val = _
      rw [Safe.Values.binary_apply _ _ _ _
        (Safe.of_pure (powPosCode_pure hθ m) _) (Safe.of_pure hθ _)]
      open scoped Probability.Real.Grind in
      change Dedekind.mul _ _ = PitmanYor.rising _ _ m * _
      rw [ih]
      real_grind

private theorem risingOnePosCode_val {context : Ctx} {θ : Val context (.real .positive)}
    (hθ : Core.Pure θ) (input : (environment context).Carrier) :
    ∀ m, (meaning (risingOnePosCode θ m) (Safe.of_pure (risingOnePosCode_pure hθ m) _) input).val =
      PitmanYor.rising (meaning θ (Safe.of_pure hθ _) input).val Dedekind.one m
  | 0 => by
      change (meaning (Phrase.literal (context := context) (.real .positive) ⟨1, by decide⟩)
        (Safe.literal _ _) input).val = Dedekind.selection.ofRat 1
      rw [Safe.Rules.literal_apply]
      rfl
  | m + 1 => by
      have ih := risingOnePosCode_val hθ input m
      have hAddSafe : Safe (Phrase.binary (.add (d := .positive) (e := .positive) (r := .positive) rfl)
          θ (Phrase.literal (.real .positive) (posRatOfNatPos (Nat.succ_pos m)))) Measure.Set.univ :=
        Safe.binary _ (Safe.of_pure hθ _) (Safe.literal _ _)
      change (meaning (Phrase.binary (.mul (d := .positive) (e := .positive) (r := .positive) rfl)
        (risingOnePosCode θ m)
        (Phrase.binary (.add (d := .positive) (e := .positive) (r := .positive) rfl)
          θ (Phrase.literal (.real .positive) (posRatOfNatPos (Nat.succ_pos m)))))
        (Safe.binary _ (Safe.of_pure (risingOnePosCode_pure hθ m) _) hAddSafe) input).val = _
      rw [Safe.Values.binary_apply _ _ _ _ (Safe.of_pure (risingOnePosCode_pure hθ m) _) hAddSafe,
        Safe.Values.binary_apply _ _ _ _ (Safe.of_pure hθ _) (Safe.literal _ _),
        Safe.Rules.literal_apply]
      open scoped Probability.Real.Grind in
      change Dedekind.mul _ (Dedekind.add _ ((m + 1 : Nat) : Dedekind.selection.Carrier)) =
        PitmanYor.rising _ _ m * _
      rw [ih]
      real_grind

private theorem factNat_val :
    ∀ n : Nat,
      Dedekind.selection.ofRat (factNat n : Rat) =
        PitmanYor.rising (Dedekind.neg Dedekind.zero) Dedekind.one n
  | 0 => by
      dsimp only [factNat, PitmanYor.rising]
      rw [← Probability.Real.Grind.one_eq]
      exact Dedekind.ofRat_one
  | n + 1 => by
      have ih := factNat_val n
      have hMul : ((factNat (n + 1) : Nat) : Rat) = ((n + 1 : Nat) : Rat) * ((factNat n : Nat) : Rat) := by
        simp only [factNat]; exact_mod_cast rfl
      dsimp only [PitmanYor.rising]
      rw [hMul, Dedekind.ofRat_mul, ih]
      open scoped Probability.Real.Grind in
      change Dedekind.mul ((n + 1 : Nat) : Dedekind.selection.Carrier) _ = _
      real_grind

private theorem blockProductNat_val (z : List Nat) :
    Dedekind.selection.ofRat (blockProductNat z : Rat) = PitmanYor.blockProduct Dedekind.zero z := by
  unfold blockProductNat PitmanYor.blockProduct PitmanYor.product
  induction PitmanYor.firstUse z with
  | nil =>
      simp only [List.foldr_nil]
      rw [← Probability.Real.Grind.one_eq]
      exact Dedekind.ofRat_one
  | cons k rest ih =>
      simp only [List.foldr_cons]
      have hMul : ((factNat (z.count k - 1) * rest.foldr (fun k acc => factNat (z.count k - 1) * acc) 1 : Nat) : Rat) =
          ((factNat (z.count k - 1) : Nat) : Rat) *
            ((rest.foldr (fun k acc => factNat (z.count k - 1) * acc) 1 : Nat) : Rat) := by
        exact_mod_cast rfl
      rw [hMul, Dedekind.ofRat_mul, ih, factNat_val]
      unfold PitmanYor.blockFactor
      real_grind

theorem crpEppfCode_apply {context : Ctx} {θ : Val context (.real .positive)}
    (hθ : Core.Pure θ) (z : List Nat) (input : (environment context).Carrier) :
    ENNReal.finite (meaning (crpEppfCode θ z) (Safe.of_pure (crpEppfCode_pure hθ z) _) input) =
      ENNReal.ofReal (PitmanYor.eppf (meaning θ (Safe.of_pure hθ _) input).val Dedekind.zero z) := by
  have hCongr : ∀ (a b : Val context (.real .nonneg))
      (ha : Safe a Measure.Set.univ) (hb : Safe b Measure.Set.univ),
      a = b → meaning a ha input = meaning b hb input := by
    intro a b ha hb hAB; subst hAB; rfl
  unfold PitmanYor.eppf
  by_cases hNil : z = []
  · rw [ite_eq_left hNil]
    have hCode : crpEppfCode θ z = Phrase.literal (.real .nonneg) ⟨1, by decide⟩ := by
      unfold crpEppfCode; rw [ite_eq_left hNil]
    rw [hCongr _ _ _ (Safe.literal _ _) hCode, Safe.Rules.literal_apply]
    rw [← Probability.Real.Grind.one_eq]
    refine congrArg ENNReal.finite (NNReal.ext ?_)
    change Dedekind.selection.ofRat 1 = (NNReal.ofReal Dedekind.one).toReal
    rw [Dedekind.ofRat_one, NNReal.toReal_ofReal (Dedekind.le_of_lt Dedekind.one_positive)]
  · rw [ite_eq_right hNil]
    let divTerm : Val context (.real .positive) :=
      ch% powPosCode θ ((PitmanYor.firstUse z).length - 1) / risingOnePosCode θ (z.length - 1)
    let blocks : Domain.RatIn .positive := posRatOfNatPos (blockProductNat_pos z)
    let mulTerm : Val context (.real .positive) := ch% divTerm * blocks
    let fullTerm : Val context (.real .nonneg) := ch% toNNReal mulTerm
    have hDivSafe : Safe divTerm Measure.Set.univ :=
      Safe.binary _ (Safe.of_pure (powPosCode_pure hθ _) _) (Safe.of_pure (risingOnePosCode_pure hθ _) _)
    have hMulSafe : Safe mulTerm Measure.Set.univ :=
      Safe.binary _ hDivSafe (Safe.literal _ _)
    have hFullSafe : Safe fullTerm Measure.Set.univ :=
      Safe.unary _ hMulSafe
    have hCode : crpEppfCode θ z = fullTerm := by
      unfold crpEppfCode; rw [ite_eq_right hNil]
    rw [hCongr _ _ _ hFullSafe hCode,
      Safe.Values.unary_apply _ _ hFullSafe hMulSafe,
      Safe.Values.binary_apply _ _ _ hMulSafe hDivSafe (Safe.literal _ _),
      Safe.Values.binary_apply _ _ _ hDivSafe
        (Safe.of_pure (powPosCode_pure hθ _) _) (Safe.of_pure (risingOnePosCode_pure hθ _) _),
      Safe.Rules.literal_apply]
    have hVal : (Space.Operations.unaryValue (.widen (d := .positive) (e := .nonneg) rfl)
        (Space.Operations.binaryValue (.mul (d := .positive) (e := .positive) (r := .positive) rfl)
          (Space.Operations.binaryValue (.div (d := .positive) (e := .positive) (r := .positive) rfl)
            (meaning (powPosCode θ ((PitmanYor.firstUse z).length - 1)) (Safe.of_pure (powPosCode_pure hθ _) _) input,
             meaning (risingOnePosCode θ (z.length - 1)) (Safe.of_pure (risingOnePosCode_pure hθ _) _) input),
           Space.Values.literalPoint (place := .top) (.real .positive)
             (posRatOfNatPos (blockProductNat_pos z))))).val =
        Dedekind.mul
          (Dedekind.div
            (PitmanYor.rising (meaning θ (Safe.of_pure hθ _) input).val Dedekind.zero
              ((PitmanYor.firstUse z).length - 1))
            (PitmanYor.rising (meaning θ (Safe.of_pure hθ _) input).val Dedekind.one (z.length - 1)))
          (PitmanYor.blockProduct Dedekind.zero z) := by
      change Dedekind.mul (Dedekind.div _ _) _ = _
      rw [powPosCode_val hθ input, risingOnePosCode_val hθ input]
      exact congrArg (Dedekind.mul _) (blockProductNat_val z)
    have hFinEq : ENNReal.finite (Space.Operations.unaryValue (.widen (d := .positive) (e := .nonneg) rfl)
        (Space.Operations.binaryValue (.mul (d := .positive) (e := .positive) (r := .positive) rfl)
          (Space.Operations.binaryValue (.div (d := .positive) (e := .positive) (r := .positive) rfl)
            (meaning (powPosCode θ ((PitmanYor.firstUse z).length - 1)) (Safe.of_pure (powPosCode_pure hθ _) _) input,
             meaning (risingOnePosCode θ (z.length - 1)) (Safe.of_pure (risingOnePosCode_pure hθ _) _) input),
           Space.Values.literalPoint (place := .top) (.real .positive)
             (posRatOfNatPos (blockProductNat_pos z))))) =
        ENNReal.ofReal (Space.Operations.unaryValue (.widen (d := .positive) (e := .nonneg) rfl)
          (Space.Operations.binaryValue (.mul (d := .positive) (e := .positive) (r := .positive) rfl)
            (Space.Operations.binaryValue (.div (d := .positive) (e := .positive) (r := .positive) rfl)
              (meaning (powPosCode θ ((PitmanYor.firstUse z).length - 1)) (Safe.of_pure (powPosCode_pure hθ _) _) input,
               meaning (risingOnePosCode θ (z.length - 1)) (Safe.of_pure (risingOnePosCode_pure hθ _) _) input),
             Space.Values.literalPoint (place := .top) (.real .positive)
               (posRatOfNatPos (blockProductNat_pos z))))).val :=
      (ENNReal.ofReal_of_nonnegative _).symm
    rw [hFinEq]
    refine congrArg ENNReal.ofReal (hVal.trans ?_)
    real_grind

/-- Compile-time constant `List Nat` literal in λCh. -/
def constNatListVal {context : Ctx} : List Nat → Val context (.list .nat)
  | [] => ch% []
  | c :: cs => ch% c :: constNatListVal cs

theorem constNatListVal_pure {context : Ctx} : ∀ zs : List Nat,
    Core.Pure (constNatListVal (context := context) zs)
  | [] => listNil_pure' rfl
  | _ :: cs => listCons_pure' rfl rfl (constNatListVal_pure cs)

theorem constNatListVal_apply {context : Ctx} (input : (environment context).Carrier) :
    ∀ zs : List Nat,
      FirstOrder.List.decode (element := .nat)
        (meaning (constNatListVal zs) (Safe.of_pure (constNatListVal_pure (context := context) zs) _) input) = zs
  | [] => by
      change FirstOrder.List.decode (element := .nat)
        (meaning (context := context) Phrase.listNil Safe.listNil input) = []
      rw [Safe.Rules.listNil_apply, FirstOrder.List.decode_encode]
  | c :: cs => by
      change FirstOrder.List.decode (element := .nat)
        (meaning (context := context) (Phrase.listCons (.nat c) (constNatListVal cs))
          (Safe.listCons (Safe.nat c) (Safe.of_pure (constNatListVal_pure (context := context) cs) _)) input) = c :: cs
      rw [Safe.Rules.listCons_apply _ _ _ (Safe.nat c)
        (Safe.of_pure (constNatListVal_pure (context := context) cs) _), FirstOrder.List.decode_encode,
        Safe.Rules.nat_apply, constNatListVal_apply input cs]

/-- Exact Bell-partition marginal likelihood for any single-sort IRM relation. -/
def singleSortExactMassVal {context : Ctx} {items arity count : Nat}
    (concentration : Val context (.real .positive))
    (shape : Val context (.real .positive))
    (tuples : Val context (.tensor [count] (.tensor [arity] (.index [items]))))
    (values : Val context (.tensor [count] .bool))
    (mask : Val context (.tensor [count] .bool)) :
    Val context (.real .nonneg) :=
  (bellPartitions items).foldr (fun labels mass =>
    ch% crpEppfCode concentration labels *
      relationEvidence shape (listToTensorCode items (constNatListVal labels)) tuples values mask +
      mass) (ch% 0)

theorem singleSortExactMassVal_pure {context : Ctx} {items arity count : Nat}
    {concentration : Val context (.real .positive)}
    {shape : Val context (.real .positive)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hc : Core.Pure concentration) (hs : Core.Pure shape) (ht : Core.Pure tuples)
    (hv : Core.Pure values) (hm : Core.Pure mask) :
    Core.Pure (singleSortExactMassVal concentration shape tuples values mask) := by
  unfold singleSortExactMassVal
  induction bellPartitions items with
  | nil => rfl
  | cons z rest ih =>
      exact binary_pure' (.add (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
        (binary_pure' (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) (crpEppfCode_pure hc z)
          (relationEvidence_pure hs (listToTensorCode_pure items (constNatListVal_pure z)) ht hv hm))
        ih

private theorem lintegral_pitmanYorPartition (θ : Dedekind.selection.Carrier)
    (hPos : Dedekind.lt Dedekind.zero θ) (items : Nat) (f : List Nat → ENNReal) :
    lintegral (Probability.Measure.Stick.pitmanYorPartition θ Dedekind.zero items) f =
      (bellPartitions items).foldr
        (fun z acc => ENNReal.add (ENNReal.mul (ENNReal.ofReal (PitmanYor.eppf θ Dedekind.zero z)) (f z)) acc)
        ENNReal.zero := by
  let μ := Probability.Measure.Stick.pitmanYorPartition θ Dedekind.zero items
  have hListSum : ∀ (zs : List (List Nat)), zs.Nodup →
      lintegral μ (fun z => if z ∈ zs then f z else ENNReal.zero) =
        zs.foldr (fun z acc => ENNReal.add (ENNReal.mul (μ (Set.singleton z)) (f z)) acc) ENNReal.zero := by
    intro zs
    induction zs with
    | nil =>
        intro _
        simp only [List.not_mem_nil, ↓reduceIte, List.foldr_nil]
        exact lintegral_zero μ
    | cons z rest ih =>
        intro hNo
        obtain ⟨hNotIn, hRestNo⟩ := List.nodup_cons.mp hNo
        have hSplit : (fun w => if w ∈ z :: rest then f w else ENNReal.zero) =
            fun w => ENNReal.add (if w = z then f w else ENNReal.zero)
              (if w ∈ rest then f w else ENNReal.zero) := by
          funext w
          by_cases hw : w = z
          · subst hw
            simp [hNotIn, ENNReal.add_zero]
          · simp [hw, ENNReal.zero_add]
        rw [hSplit, lintegral_add _ (fun _ => Space.discrete_measurable _)
          (fun _ => Space.discrete_measurable _), ih hRestNo]
        simp only [List.foldr_cons]
        congr 1
        have hInd : (fun w => if w = z then f w else ENNReal.zero) =
            fun w => ENNReal.mul (f z) (ennrealIndicator (Set.singleton z) (fun _ => ENNReal.one) w) := by
          funext w
          unfold ennrealIndicator ennrealPiecewise
          by_cases hw : w = z
          · subst hw; simp [Set.singleton, ENNReal.mul_one]
          · simp [Set.singleton, hw, ENNReal.mul_zero]
        rw [hInd, lintegral_smul _ _ (fun _ => Space.discrete_measurable _),
          lintegral_indicator _ _ trivial, lintegral_const, ENNReal.one_mul,
          Measure.restrict_apply_univ, ENNReal.mul_comm]
  have hAe : μ.AEEq f (fun z => if z ∈ bellPartitions items then f z else ENNReal.zero) := by
    have hNull : μ (fun z => ¬ (z ∈ bellPartitions items)) = ENNReal.zero := by
      have hSet : (fun z => ¬ (z ∈ bellPartitions items)) =
          fun z => ¬ (PitmanYor.Valid z ∧ z.length = items) := by
        funext z; exact propext (not_congr mem_bellPartitions)
      rw [hSet]
      unfold μ Probability.Measure.Stick.pitmanYorPartition
      rw [Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
      have hZero : ennrealIndicator (fun z => ¬ (PitmanYor.Valid z ∧ z.length = items))
          (fun seating => if PitmanYor.Valid seating ∧ seating.length = items then
            ENNReal.ofReal (PitmanYor.seatingMass θ Dedekind.zero seating)
          else ENNReal.zero) = fun _ => ENNReal.zero := by
        funext z
        unfold ennrealIndicator ennrealPiecewise
        by_cases h : PitmanYor.Valid z ∧ z.length = items <;> simp [h]
      rw [hZero, lintegral_zero]
    have hAeIn : μ.AE fun z => z ∈ bellPartitions items := hNull
    exact hAeIn.mono fun z hz => by
      simp [hz]
  rw [lintegral_congr_ae hAe, hListSum (bellPartitions items) (bellPartitions_nodup items)]
  have hReg := crp_infinitePY hPos
  have hFoldCongr : ∀ (zs : List (List Nat)), (∀ z ∈ zs, PitmanYor.Valid z ∧ z.length = items) →
      zs.foldr (fun z acc => ENNReal.add (ENNReal.mul (μ (Set.singleton z)) (f z)) acc) ENNReal.zero =
      zs.foldr (fun z acc => ENNReal.add (ENNReal.mul (ENNReal.ofReal (PitmanYor.eppf θ Dedekind.zero z)) (f z)) acc) ENNReal.zero := by
    intro zs
    induction zs with
    | nil => intro _; rfl
    | cons z rest ih =>
        intro hAll
        simp only [List.foldr_cons]
        have hHz := hAll z (List.mem_cons_self ..)
        rw [Probability.Measure.Stick.pitmanYorPartition_singleton_eppf hReg.1 hReg.2.1 hReg.2.2,
          ite_eq_left hHz]
        exact congrArg (ENNReal.add _) (ih fun w hw => hAll w (List.mem_cons_of_mem _ hw))
  exact hFoldCongr (bellPartitions items) fun z hz => mem_bellPartitions.mp hz

theorem singleSortExactMassVal_apply {context : Ctx} {items arity count : Nat}
    {concentration : Val context (.real .positive)}
    {shape : Val context (.real .positive)}
    {tuples : Val context (.tensor [count] (.tensor [arity] (.index [items])))}
    {values : Val context (.tensor [count] .bool)}
    {mask : Val context (.tensor [count] .bool)}
    (hc : Core.Pure concentration) (hs : Core.Pure shape) (ht : Core.Pure tuples)
    (hv : Core.Pure values) (hm : Core.Pure mask)
    (input : (environment context).Carrier) :
    ENNReal.finite (meaning (singleSortExactMassVal concentration shape tuples values mask)
        (Safe.of_pure (singleSortExactMassVal_pure hc hs ht hv hm) _) input) =
      (bellPartitions items).foldr
        (fun z acc => ENNReal.add
          (ENNReal.mul
            (ENNReal.ofReal (PitmanYor.eppf (meaning concentration (Safe.of_pure hc _) input).val Dedekind.zero z))
            (relationEvidenceVal (meaning shape (Safe.of_pure hs _) input)
              (listToTensor items z)
              (meaning tuples (Safe.of_pure ht _) input)
              (meaning values (Safe.of_pure hv _) input)
              (meaning mask (Safe.of_pure hm _) input)))
          acc)
        ENNReal.zero := by
  have hAux : ∀ (zs : List (List Nat)), (∀ z ∈ zs, z.length = items) →
      ENNReal.finite (meaning
        (zs.foldr (fun z acc => .binary (.add (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
          (.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) (crpEppfCode concentration z)
            (relationEvidence shape (listToTensorCode items (constNatListVal z)) tuples values mask))
          acc) (.literal (.real .nonneg) ⟨0, by decide⟩))
        (Safe.of_pure (by
          induction zs with
          | nil => rfl
          | cons z rs ih =>
              exact binary_pure' (.add (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
                (binary_pure' (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) (crpEppfCode_pure hc z)
                  (relationEvidence_pure hs (listToTensorCode_pure items (constNatListVal_pure z)) ht hv hm))
                ih) _)
        input) =
      zs.foldr (fun z acc => ENNReal.add
        (ENNReal.mul
          (ENNReal.ofReal (PitmanYor.eppf (meaning concentration (Safe.of_pure hc _) input).val Dedekind.zero z))
          (relationEvidenceVal (meaning shape (Safe.of_pure hs _) input)
            (listToTensor items z)
            (meaning tuples (Safe.of_pure ht _) input)
            (meaning values (Safe.of_pure hv _) input)
            (meaning mask (Safe.of_pure hm _) input)))
        acc) ENNReal.zero := by
    intro zs
    induction zs with
    | nil =>
        intro _
        change ENNReal.finite (meaning (Phrase.literal (context := context) (.real .nonneg) ⟨0, by decide⟩)
          (Safe.literal _ _) input) = ENNReal.zero
        rw [Safe.Rules.literal_apply]
        refine congrArg ENNReal.finite (NNReal.ext ?_)
        exact Dedekind.ofRat_zero
    | cons z rest ih =>
        intro hAll
        have hLenZ := hAll z (List.mem_cons_self ..)
        have hRestPure : Core.Pure (rest.foldr
            (fun z acc => .binary (.add (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
              (.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) (crpEppfCode concentration z)
                (relationEvidence shape (listToTensorCode items (constNatListVal z)) tuples values mask))
              acc) (.literal (.real .nonneg) ⟨0, by decide⟩)) := by
          clear hAll ih hLenZ
          induction rest with
          | nil => rfl
          | cons z' rs ihR =>
              exact binary_pure' (.add (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
                (binary_pure' (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) (crpEppfCode_pure hc z')
                  (relationEvidence_pure hs (listToTensorCode_pure items (constNatListVal_pure z')) ht hv hm))
                ihR
        have hEvZSafe := relationEvidence_safe (Safe.of_pure hs _)
          (listToTensorCode_safe items (Safe.of_pure (constNatListVal_pure z) _))
          (Safe.of_pure ht _) (Safe.of_pure hv _) (Safe.of_pure hm _)
        have hMulSafe := Safe.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
          (Safe.of_pure (crpEppfCode_pure hc z) _) hEvZSafe
        have hAddSafe := Safe.binary (.add (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
          hMulSafe (Safe.of_pure hRestPure _)
        change ENNReal.finite (meaning (Phrase.binary (.add (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
          (Phrase.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) (crpEppfCode concentration z)
            (relationEvidence shape (listToTensorCode items (constNatListVal z)) tuples values mask))
          _) hAddSafe input) = _
        rw [Safe.Values.binary_apply _ _ _ hAddSafe hMulSafe (Safe.of_pure hRestPure _),
          Safe.Values.binary_apply _ _ _ hMulSafe (Safe.of_pure (crpEppfCode_pure hc z) _) hEvZSafe]
        change ENNReal.add (ENNReal.mul (ENNReal.finite _) (ENNReal.finite _)) (ENNReal.finite _) = _
        rw [crpEppfCode_apply hc z input,
          relationEvidence_apply (Safe.of_pure hs _)
            (listToTensorCode_safe items (Safe.of_pure (constNatListVal_pure z) _))
            (Safe.of_pure ht _) (Safe.of_pure hv _) (Safe.of_pure hm _) input,
          listToTensorCode_apply items (Safe.of_pure (constNatListVal_pure z) _) input
            (by rw [constNatListVal_apply]; exact hLenZ),
          constNatListVal_apply input z,
          ih fun w hw => hAll w (List.mem_cons_of_mem _ hw)]
        rfl
  exact hAux (bellPartitions items) fun z hz => (mem_bellPartitions.mp hz).2

/-- Context of `IRM2006.Model.model`. -/
abbrev ModelCtx (sorts items arity count : Nat) : Ctx :=
  [.tensor [count] .bool, .tensor [count] .bool,
   .tensor [count] (.tensor [arity] (.index [items])),
   .real .positive, .tensor [items] (.index [sorts]),
   .tensor [sorts] (.real .positive)]

private abbrev modelLabelsArgs {sorts items arity count : Nat} :
    Assignment (ModelCtx sorts items arity count) (Params sorts items) :=
  .cons (ch% sortOf, _, _, _, _ ⊢ sortOf)
    (.cons (ch% concentration, _, _, _, _, _ ⊢ concentration) .nil)

private abbrev modelRelationArgs {sorts items arity count : Nat} :
    Assignment (.tensor [items] .nat :: ModelCtx sorts items arity count)
      (RelationCtx items arity count) :=
  .cons (ch% mask, _ ⊢ mask)
    (.cons (ch% values, _, _ ⊢ values)
      (.cons (ch% tuples, _, _, _ ⊢ tuples)
        (.cons (ch% partition ⊢ partition)
          (.cons (ch% shape, _, _, _, _ ⊢ shape) .nil))))

private theorem modelLabelsArgs_safe {sorts items arity count : Nat} :
    AssignmentSafe (modelLabelsArgs (sorts := sorts) (items := items) (arity := arity) (count := count))
      Measure.Set.univ :=
  AssignmentSafe.cons (Safe.var _) (AssignmentSafe.cons (Safe.var _) AssignmentSafe.nil)

private theorem modelRelationArgs_safe {sorts items arity count : Nat} :
    AssignmentSafe (modelRelationArgs (sorts := sorts) (items := items) (arity := arity) (count := count))
      Measure.Set.univ :=
  AssignmentSafe.cons (Safe.var _)
    (AssignmentSafe.cons (Safe.var _)
      (AssignmentSafe.cons (Safe.var _)
        (AssignmentSafe.cons (Safe.var _)
          (AssignmentSafe.cons (Safe.var _) AssignmentSafe.nil))))

@[trust_claim] theorem model_safe {sorts items arity count : Nat} :
    Safe (@IRM2006.Model.model sorts items arity count) Measure.Set.univ := by
  unfold IRM2006.Model.model
  refine Safe.bind
    (Safe.Substituted.phraseCall_safe labels_safe (fun v => modelLabelsArgs_safe v))
    (Safe.bind
      (Safe.Substituted.phraseCall_safe relation_safe (fun v => modelRelationArgs_safe v))
      (Safe.ret (Safe.var _)))

/-- Pushforward of `IRM2006.Model.model (sorts := 1)` under `canon ∘ toListTensor` is
`pitmanYorPartition θ 0 items` weighted by `relationEvidenceVal`. -/
@[trust_claim] theorem model_singleSort_canon_law {items arity count : Nat}
    (input : (environment (ModelCtx 1 items arity count)).Carrier) :
    let sort0 : Shape.Index [1] := (⟨0, Nat.zero_lt_one⟩, ())
    let θ := (input.2.2.2.2.2.1.toFun sort0).val
    let shape := input.2.2.2.1
    let tuples := input.2.2.1
    let values := input.2.1
    let mask := input.1
    ((meaning (@IRM2006.Model.model 1 items arity count) model_safe input).val.map
        (toListTensor (items := items)) toListTensor_measurable).map
      PitmanYor.canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) =
      (Probability.Measure.Stick.pitmanYorPartition θ Dedekind.zero items).withDensity
        fun z => relationEvidenceVal shape (listToTensor items z) tuples values mask := by
  intro sort0 θ shape tuples values mask
  have hLabSafe : Safe ((@Examples.Domains.Cognition.Relational.Source.labels 1 items).call
      (modelLabelsArgs (sorts := 1) (items := items) (arity := arity) (count := count))) Measure.Set.univ :=
    Safe.Substituted.phraseCall_safe labels_safe (fun v => modelLabelsArgs_safe v)
  have hRelSafe : Safe ((@Examples.Domains.Cognition.Relational.Source.relation items arity count).call
      (modelRelationArgs (sorts := 1) (items := items) (arity := arity) (count := count))) Measure.Set.univ :=
    Safe.Substituted.phraseCall_safe relation_safe (fun v => modelRelationArgs_safe v)
  have hTailSafe : Safe (Code.bind ((@Examples.Domains.Cognition.Relational.Source.relation items arity count).call
      (modelRelationArgs (sorts := 1) (items := items) (arity := arity) (count := count)))
      (Code.ret (.var (.tail .head)))) Measure.Set.univ :=
    Safe.bind hRelSafe (Safe.ret (Safe.var _))
  have hLabInput : meaning ((@Examples.Domains.Cognition.Relational.Source.labels 1 items).call
      (modelLabelsArgs (sorts := 1) (items := items) (arity := arity) (count := count))) hLabSafe input =
      meaning (@Examples.Domains.Cognition.Relational.Source.labels 1 items) labels_safe (input.2.2.2.2.1, input.2.2.2.2.2.1, ()) := by
    refine subst_at (@Examples.Domains.Cognition.Relational.Source.labels 1 items) labels_safe
      (modelLabelsArgs (sorts := 1) (items := items) (arity := arity) (count := count)).substitution
      (fun v => modelLabelsArgs_safe v) hLabSafe input _ fun {_} v => ?_
    cases v with
    | head => exact Safe.Values.var_apply _ _ _
    | tail v =>
        cases v with
        | head => exact Safe.Values.var_apply _ _ _
        | tail v => nomatch v
  have hTailLaw : ∀ p : (space (.tensor [items] .nat)).Carrier,
      meaning (Code.bind ((@Examples.Domains.Cognition.Relational.Source.relation items arity count).call
          (modelRelationArgs (sorts := 1) (items := items) (arity := arity) (count := count)))
          (Code.ret (.var (.tail .head))))
        hTailSafe (p, input) =
      SFinite.scale (space (.tensor [items] .nat))
        (relationEvidenceVal shape p tuples values mask, SFinite.pure (space (.tensor [items] .nat)) p) := by
    intro p
    change Laws.embed (Grade.join .sfin .prob) (space (.tensor [items] .nat))
      (meaning _ hTailSafe (p, input)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ hTailSafe hRelSafe (Safe.ret (Safe.var _)) (p, input)]
    have hRelSub : meaning ((@Examples.Domains.Cognition.Relational.Source.relation items arity count).call
        (modelRelationArgs (sorts := 1) (items := items) (arity := arity) (count := count))) hRelSafe (p, input) =
        meaning (@Examples.Domains.Cognition.Relational.Source.relation items arity count) relation_safe
          (mask, values, tuples, p, shape, ()) := by
      refine subst_at (@Examples.Domains.Cognition.Relational.Source.relation items arity count) relation_safe
        (modelRelationArgs (sorts := 1) (items := items) (arity := arity) (count := count)).substitution
        (fun v => modelRelationArgs_safe v) hRelSafe (p, input) _ fun {_} v => ?_
      cases v with
      | head => exact Safe.Values.var_apply _ _ _
      | tail v =>
          cases v with
          | head => exact Safe.Values.var_apply _ _ _
          | tail v =>
              cases v with
              | head => exact Safe.Values.var_apply _ _ _
              | tail v =>
                  cases v with
                  | head => exact Safe.Values.var_apply _ _ _
                  | tail v =>
                      cases v with
                      | head => exact Safe.Values.var_apply _ _ _
                      | tail v => nomatch v
    rw [hRelSub, relation_unit_law]
    change SFinite.bind (SFinite.scale (space .unit)
      (relationEvidenceVal shape p tuples values mask, SFinite.pure (space .unit) ())) _ = _
    rw [← SFinite.scale_bind, SFinite.pure_bind]
    apply congrArg (SFinite.scale (space (.tensor [items] .nat)))
    refine Prod.ext rfl ?_
    change Laws.embed .prob (space (.tensor [items] .nat))
      (meaning (Code.ret (context := .unit :: .tensor [items] .nat :: ModelCtx 1 items arity count) (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), p, input)) = _
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Space.Laws.embed_unit .prob,
      Safe.Values.var_apply]
    rfl
  have hBind := Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin)
    ((@Examples.Domains.Cognition.Relational.Source.labels 1 items).call
      (modelLabelsArgs (sorts := 1) (items := items) (arity := arity) (count := count)))
    (Code.bind ((@Examples.Domains.Cognition.Relational.Source.relation items arity count).call
      (modelRelationArgs (sorts := 1) (items := items) (arity := arity) (count := count)))
      (Code.ret (.var (.tail .head))))
    model_safe hLabSafe hTailSafe input
  change meaning (@IRM2006.Model.model 1 items arity count) model_safe input = _ at hBind
  apply Measure.ext
  intro set _
  have hPreCanon : (Space.discrete (List Nat)).Measurable (Set.preimage PitmanYor.canon set) :=
    Space.discrete_measurable _
  have hPreTen : (space (.tensor [items] .nat)).toMeasurable.Measurable
      (Set.preimage (toListTensor (items := items)) (Set.preimage PitmanYor.canon set)) :=
    toListTensor_measurable hPreCanon
  rw [Measure.map_apply _ _ _ trivial, Measure.map_apply _ _ _ hPreCanon,
    hBind, hLabInput, SFinite.bind_val, Measure.bind_apply _ _ @hPreTen]
  have hIntegrand : ∀ p : (space (.tensor [items] .nat)).Carrier,
      (SFinite.toKernel (Hom.comp (Laws.embed .sfin _)
        (Hom.comp (meaning _ hTailSafe) (Space.pair (Hom.identity _) (Hom.constant _ _ input)))) p)
        (Set.preimage (toListTensor (items := items)) (Set.preimage PitmanYor.canon set)) =
      ENNReal.mul (relationEvidenceVal shape (listToTensor items (PitmanYor.canon (toListTensor p))) tuples values mask)
        (if set (PitmanYor.canon (toListTensor p)) then ENNReal.one else ENNReal.zero) := by
    intro p
    change (meaning _ hTailSafe (p, input)).val _ = _
    rw [hTailLaw p, SFinite.scale_val, SFinite.pure_val,
      Measure.smul_apply_measurable _ _ @hPreTen,
      Measure.dirac_apply _ _ @hPreTen,
      relationEvidence_canon shape (toListTensor p) (toListTensor_length p) tuples values mask,
      listToTensor_toListTensor p]
    rfl
  rw [lintegral_congr _ hIntegrand]
  have hPush := labels_singleSort_canon (items := items) (input.2.2.2.2.1, input.2.2.2.2.2.1, ())
  have hLhsMap :
      lintegral (SFinite.ofProbability (meaning (@Examples.Domains.Cognition.Relational.Source.labels 1 items) labels_safe
          (input.2.2.2.2.1, input.2.2.2.2.2.1, ()))).val
        (fun p => ENNReal.mul
          (relationEvidenceVal shape (listToTensor items (PitmanYor.canon (toListTensor p))) tuples values mask)
          (if set (PitmanYor.canon (toListTensor p)) then ENNReal.one else ENNReal.zero)) =
      lintegral
        (((SFinite.ofProbability (meaning (@Examples.Domains.Cognition.Relational.Source.labels 1 items) labels_safe
            (input.2.2.2.2.1, input.2.2.2.2.2.1, ()))).val.map
          (toListTensor (items := items)) toListTensor_measurable).map
          PitmanYor.canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _))
        (fun z => ENNReal.mul (relationEvidenceVal shape (listToTensor items z) tuples values mask)
          (if set z then ENNReal.one else ENNReal.zero)) := by
    rw [lintegral_map _ PitmanYor.canon (MeasurableMap.from_discrete _ _)
        (fun _ => Space.discrete_measurable _),
      lintegral_map _ (toListTensor (items := items)) toListTensor_measurable
        (fun _ => Space.discrete_measurable _)]
  change lintegral (SFinite.ofProbability (meaning (@Examples.Domains.Cognition.Relational.Source.labels 1 items) labels_safe
      (input.2.2.2.2.1, input.2.2.2.2.2.1, ()))).val _ = _
  rw [hLhsMap, hPush, Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
  refine lintegral_congr _ fun z => ?_
  unfold ennrealIndicator ennrealPiecewise
  by_cases hMem : set z
  · simp [hMem, ENNReal.mul_one]
  · simp [hMem, ENNReal.mul_zero]

/-- Exact total mass (`Mass`) on unmodified `IRM2006.Model.model (sorts := 1)`. -/
@[macro_inline, trust_claim] def singleSortExactMass {items arity count : Nat}
    {X : Inference.Core.Law.QSpace.{0}}
    {encode : Hom X (environment (ModelCtx 1 items arity count))} :
    Inference.Exact.Law.Continuous.Law.IntegralAnswer encode
      (@IRM2006.Model.model 1 items arity count) (fun _ => ENNReal.one) :=
  let conc0 : Val (ModelCtx 1 items arity count) (.real .positive) :=
    ch% concentrations, _, _, _, _, _ ⊢ concentrations[0]
  let scalar : Val (ModelCtx 1 items arity count) (.real .nonneg) :=
    ch% shape, tuples, values, mask ⊢ singleSortExactMassVal conc0 shape tuples values mask
  have hConcPure : Core.Pure conc0 :=
    tensorIndex_pure' (var_pure' _ (tensor_total rfl)) rfl
  have hScalarPure : Core.Pure scalar :=
    singleSortExactMassVal_pure hConcPure
      (var_pure' _ rfl)
      (var_pure' _ (tensor_total (tensor_total rfl)))
      (var_pure' _ (tensor_total rfl))
      (var_pure' _ (tensor_total rfl))
  massOfScalar (@IRM2006.Model.model 1 items arity count) model_safe scalar hScalarPure fun x => by
    let inp := encode x
    let sort0 : Shape.Index [1] := (⟨0, Nat.zero_lt_one⟩, ())
    let θ := (inp.2.2.2.2.2.1.toFun sort0).val
    have hMassMap :
        SFinite.mass (space (.tensor [items] .nat))
            (meaning (@IRM2006.Model.model 1 items arity count) model_safe inp) =
          (((meaning (@IRM2006.Model.model 1 items arity count) model_safe inp).val.map
              (toListTensor (items := items)) toListTensor_measurable).map
            PitmanYor.canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _)) Set.univ := by
      rw [Measure.map_apply _ _ _ trivial, Measure.map_apply _ _ _ trivial, SFinite.mass_apply]
      rfl
    change SFinite.mass (space (.tensor [items] .nat))
      (meaning (@IRM2006.Model.model 1 items arity count) model_safe inp) =
      ENNReal.finite (meaning scalar (Safe.of_pure hScalarPure _) inp)
    rw [hMassMap, model_singleSort_canon_law inp, Measure.withDensity_apply _ _ trivial,
      Measure.restrict_univ,
      lintegral_pitmanYorPartition θ (inp.2.2.2.2.2.1.toFun sort0).property items,
      singleSortExactMassVal_apply hConcPure (var_pure' _ rfl)
        (var_pure' _ (tensor_total (tensor_total rfl)))
        (var_pure' _ (tensor_total rfl)) (var_pure' _ (tensor_total rfl)) inp]
    have hConcEval : (meaning conc0 (Safe.of_pure hConcPure _) inp).val = θ := by
      change (meaning (Phrase.tensorIndex (context := ModelCtx 1 items arity count)
        (.var (.tail (.tail (.tail (.tail (.tail .head))))))
        (Phrase.literal (.index [1]) (⟨0, Nat.zero_lt_one⟩, ())))
        (Safe.tensorIndex (Safe.var _) (Safe.literal _ _)) inp).val = θ
      rw [Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.literal _ _),
        Safe.Values.var_apply, Safe.Rules.literal_apply]
      rfl
    rw [hConcEval]
    simp only [Safe.Values.var_apply]
    rfl

end ExactSingleSort

section CanonicalSingleSort

/-- Context for canonical single-sort IRM inference (unpacked scalar concentration `θ`). -/
abbrev CanonSingleSortCtx (items arity count : Nat) : Ctx :=
  [.tensor [count] .bool, .tensor [count] .bool,
   .tensor [count] (.tensor [arity] (.index [items])),
   .real .positive, .real .positive]

/-- Canonical collapsed single-sort IRM model whose posterior equals the canonicalized
pushforward of `IRM2006.Model.model (sorts := 1)`. -/
def canonSingleSortModel {items arity count : Nat} :
    Code (CanonSingleSortCtx items arity count) .sfin (.list .nat) :=
  ch% concentration, shape, tuples, values, mask ⊢ do
    let labels ← lift (crpPriorCode (toReal concentration) 0 (rangePositionsCode items))
    score (relationEvidence shape (listToTensorCode items labels) tuples values mask)
    return labels

@[trust_claim] theorem canonSingleSortModel_safe {items arity count : Nat} :
    Safe (@canonSingleSortModel items arity count) Measure.Set.univ :=
  Safe.bind (Safe.lift (crpPriorCode_safe (unary_pure' _ (var_pure' _ rfl)) rfl
      (Safe.of_pure (rangePositionsCode_pure items) _)))
    (Safe.bind (Safe.score (relationEvidence_safe (Safe.var _)
        (listToTensorCode_safe items (Safe.var _)) (Safe.var _) (Safe.var _) (Safe.var _)))
      (Safe.ret (Safe.var _)))

/-- Reusable bridge from `CRP.crpPriorCode_law` to `decodeListMeasure`. -/
@[trust_claim] theorem crpPriorCode_decodeListMeasure {context : Ctx}
    (env : Carrier.Space.FirstOrderContext context)
    {θ d : Val context (.real .all)} {items : Val context (.list .nat)}
    (θPure : Core.Pure θ) (dPure : Core.Pure d) (itemsPure : Core.Pure items)
    (regime : ∀ input, InfinitePY (meaning θ (Safe.of_pure θPure _) input).val
      (meaning d (Safe.of_pure dPure _) input).val)
    (input : (environment context).Carrier) :
    decodeListMeasure (Laws.embed .prob (space (.list .nat))
        (meaning (crpPriorCode θ d items)
          (crpPriorCode_safe θPure dPure (Safe.of_pure itemsPure _)) input)) =
      pyPriorMeasure (meaning θ (Safe.of_pure θPure _) input).val
        (meaning d (Safe.of_pure dPure _) input).val (regime input)
        (FirstOrder.List.decode (element := .nat) (meaning items (Safe.of_pure itemsPure _) input)).length := by
  let ρ := FirstOrder.Values.toAtomicEnvironment env input
  have hBack : FirstOrder.Values.ofAtomicEnvironmentHom env ρ = input :=
    FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment env input
  have hθEval : ∀ ρ', (θ.eval Carrier.Base.base θPure ρ').val =
      (meaning θ (Safe.of_pure θPure _) (FirstOrder.Values.ofAtomicEnvironmentHom env ρ')).val := fun ρ' => by
    have h := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic env (.real .all) θ θPure
      (Safe.of_pure θPure _) ρ'
    exact (congrArg Subtype.val h).symm
  have hdEval : ∀ ρ', (d.eval Carrier.Base.base dPure ρ').val =
      (meaning d (Safe.of_pure dPure _) (FirstOrder.Values.ofAtomicEnvironmentHom env ρ')).val := fun ρ' => by
    have h := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic env (.real .all) d dPure
      (Safe.of_pure dPure _) ρ'
    exact (congrArg Subtype.val h).symm
  have hRegRho : ∀ ρ', InfinitePY (θ.eval Carrier.Base.base θPure ρ').val
      (d.eval Carrier.Base.base dPure ρ').val := fun ρ' => by
    rw [hθEval ρ', hdEval ρ']
    exact regime (FirstOrder.Values.ofAtomicEnvironmentHom env ρ')
  have hLaw := crpPriorCode_law env θPure dPure itemsPure hRegRho ρ
  have hInterp :
      let interp : Safe.FirstOrder.FirstOrderInterpretation env (.list .nat) (crpPriorCode θ d items) :=
        ⟨crpPriorCode_safe θPure dPure (Safe.of_pure itemsPure _)⟩
      ((interp.kernel ρ).map (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat)
          (Ch.Syntax.FirstOrder.list_decode_measurable .nat)).map id
          (positions_map_measurable (Space.discrete (List Nat)) id) =
        decodeListMeasure (Laws.embed .prob (space (.list .nat))
          (meaning (crpPriorCode θ d items)
            (crpPriorCode_safe θPure dPure (Safe.of_pure itemsPure _)) input)) := by
    intro interp
    unfold decodeListMeasure
    rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply, hBack,
      FirstOrder.Values.lawMeasure_eq .prob (.list .nat)]
    apply Measure.ext
    intro s _
    have hPre1 : (Space.discrete Nat).list.Measurable (Set.preimage id s) :=
      positions_map_measurable (Space.discrete (List Nat)) id trivial
    have hPre2 : (FirstOrder.list .nat).space.Measurable
        (Set.preimage (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat) (Set.preimage id s)) :=
      Ch.Syntax.FirstOrder.list_decode_measurable .nat hPre1
    have hL :
        ((((Laws.embed .prob (space (.list .nat))
            (meaning (crpPriorCode θ d items)
              (crpPriorCode_safe θPure dPure (Safe.of_pure itemsPure _)) input)).val.map
            (toAtomic (.list .nat)) (FirstOrder.Values.toAtomic_measurable (.list .nat))).map
            (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat)
            (Ch.Syntax.FirstOrder.list_decode_measurable .nat)).map id
            (positions_map_measurable (Space.discrete (List Nat)) id)) s =
        (Laws.embed .prob (space (.list .nat))
            (meaning (crpPriorCode θ d items)
              (crpPriorCode_safe θPure dPure (Safe.of_pure itemsPure _)) input)).val
          (Set.preimage (toAtomic (.list .nat))
            (Set.preimage (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat)
              (Set.preimage id s))) :=
      (Measure.map_apply _ _ _ trivial).trans
        ((Measure.map_apply _ _ _ hPre1).trans
          (Measure.map_apply _ _ _ hPre2))
    have hR :
        ((Laws.embed .prob (space (.list .nat))
            (meaning (crpPriorCode θ d items)
              (crpPriorCode_safe θPure dPure (Safe.of_pure itemsPure _)) input)).val.map
          (FirstOrder.List.decode (element := .nat))
          RePPL.Distributions.Stick.History.history_discrete_measurable) s =
        (Laws.embed .prob (space (.list .nat))
            (meaning (crpPriorCode θ d items)
              (crpPriorCode_safe θPure dPure (Safe.of_pure itemsPure _)) input)).val
          (Set.preimage (FirstOrder.List.decode (element := .nat)) s) :=
      Measure.map_apply _ _ _ trivial
    refine hL.trans (Eq.trans ?_ hR.symm)
    congr 1
    funext xs
    change s (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat (toAtomic (.list .nat) xs)) =
      s (FirstOrder.List.decode (element := .nat) xs)
    rw [Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode .nat xs]
    change s (List.map id (FirstOrder.List.decode (element := .nat) xs)) = _
    rw [List.map_id]
  have hLen : (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat
        (items.eval Carrier.Base.base itemsPure ρ)).length =
      (FirstOrder.List.decode (element := .nat) (meaning items (Safe.of_pure itemsPure _) input)).length := by
    have hEv := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic env (.list .nat) items itemsPure
      (Safe.of_pure itemsPure _) ρ
    rw [hBack] at hEv
    rw [← hEv, Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode .nat, List.length_map]
  rw [← hInterp, hLaw, hLen]
  have hθAt : (θ.eval Carrier.Base.base θPure ρ).val = (meaning θ (Safe.of_pure θPure _) input).val := by
    rw [hθEval ρ, hBack]
  have hdAt : (d.eval Carrier.Base.base dPure ρ).val = (meaning d (Safe.of_pure dPure _) input).val := by
    rw [hdEval ρ, hBack]
  simp only [hθAt, hdAt]

theorem canonSingleSortModel_posterior {items arity count : Nat}
    (input : (environment (CanonSingleSortCtx items arity count)).Carrier) :
    let θ := input.2.2.2.2.1.val
    let reg : InfinitePY θ Dedekind.zero := crp_infinitePY input.2.2.2.2.1.property
    decodeListMeasure (meaning (@canonSingleSortModel items arity count)
        canonSingleSortModel_safe input) =
      (pyPriorMeasure θ Dedekind.zero reg items).withDensity fun z =>
        relationEvidenceVal input.2.2.2.1 (listToTensor items z) input.2.2.1 input.2.1 input.1 := by
  intro θ reg
  let env : Carrier.Space.FirstOrderContext (CanonSingleSortCtx items arity count) :=
    ⟨.tensor [count] .bool, ⟨.tensor [count] .bool,
      ⟨.tensor [count] (.tensor [arity] (.index [items])),
        ⟨.real .positive, ⟨.real .positive, True.intro⟩⟩⟩⟩⟩
  let θAll : Val (CanonSingleSortCtx items arity count) (.real .all) :=
    ch% concentration, _, _, _, _ ⊢ toReal concentration
  let dZero : Val (CanonSingleSortCtx items arity count) (.real .all) := ch% 0
  let ev : Val (.list .nat :: CanonSingleSortCtx items arity count) (.real .nonneg) :=
    ch% shape, tuples, values, mask, labels ⊢
      relationEvidence shape (listToTensorCode items labels) tuples values mask
  have hPriorSafe := crpPriorCode_safe (θ := θAll) (d := dZero) (items := rangePositionsCode items)
    (unary_pure' _ (var_pure' _ realPos_total)) rfl (Safe.of_pure (rangePositionsCode_pure items) _)
  have hEvSafe : Safe ev Measure.Set.univ :=
    relationEvidence_safe (Safe.var _) (listToTensorCode_safe items (Safe.var _))
      (Safe.var _) (Safe.var _) (Safe.var _)
  have hTailSafe : Safe (Code.bind (.score ev) (.ret (.var (.tail .head)))) Measure.Set.univ :=
    Safe.bind (Safe.score hEvSafe) (Safe.ret (Safe.var _))
  have hPriorLaw := crpPriorCode_decodeListMeasure env (θ := θAll) (d := dZero)
    (items := rangePositionsCode items) (unary_pure' _ (var_pure' _ realPos_total)) rfl
    (rangePositionsCode_pure items)
    (fun inp => crp_widen_infinitePY (.tail (.tail (.tail (.tail .head)))) inp)
    input
  have hRangeLen : (FirstOrder.List.decode (element := .nat)
      (meaning (rangePositionsCode (context := CanonSingleSortCtx items arity count) items)
        (Safe.of_pure (rangePositionsCode_pure items) _) input)).length = items := by
    rw [rangePositionsCode_apply]
    exact List.length_range
  rw [hRangeLen] at hPriorLaw
  simp only [θAll, dZero, widen_var_val, lit_zero_all_val] at hPriorLaw
  have hBind := Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := Grade.join .sfin .prob)
    (.lift (crpPriorCode θAll dZero (rangePositionsCode items)))
    (Code.bind (.score ev) (.ret (.var (.tail .head)))) (Safe.bind (Safe.lift hPriorSafe) hTailSafe)
    (Safe.lift hPriorSafe) hTailSafe input
  have hTailVal : ∀ zEnc : (space (.list .nat)).Carrier,
      meaning (Code.bind (.score ev) (.ret (.var (.tail .head)))) hTailSafe (zEnc, input) =
        SFinite.scale (space (.list .nat))
          (ENNReal.finite (meaning ev hEvSafe (zEnc, input)), SFinite.pure (space (.list .nat)) zEnc) := by
    intro zEnc
    change Laws.embed (Grade.join .sfin .prob) (space (.list .nat))
      (meaning (Code.bind (.score ev) (.ret (.var (.tail .head)))) hTailSafe (zEnc, input)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ hTailSafe (Safe.score hEvSafe) (Safe.ret (Safe.var _)) (zEnc, input),
      Safe.Rules.score_apply _ (Safe.score hEvSafe) hEvSafe (zEnc, input),
      Space.Primitive.scoreValue_apply]
    change SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (SFinite.score (ENNReal.finite (meaning ev hEvSafe (zEnc, input))))) _ = _
    rw [SFinite.bind_map, SFinite.score_bind]
    apply congrArg (SFinite.scale (space (.list .nat)))
    refine Prod.ext rfl ?_
    change Laws.embed .prob (space (.list .nat))
      (meaning (Code.ret (context := .unit :: .list .nat :: CanonSingleSortCtx items arity count) (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), zEnc, input)) = _
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Space.Laws.embed_unit .prob,
      Safe.Values.var_apply]
    rfl
  apply Measure.ext
  intro set _
  unfold decodeListMeasure
  have hModelEq : meaning (@canonSingleSortModel items arity count) canonSingleSortModel_safe input =
      Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space (.list .nat))
        (meaning (Code.bind (.lift (crpPriorCode θAll dZero (rangePositionsCode items)))
          (Code.bind (.score ev) (.ret (.var (.tail .head)))))
          (Safe.bind (Safe.lift hPriorSafe) hTailSafe) input) := rfl
  rw [Measure.map_apply _ _ _ trivial, hModelEq, hBind, SFinite.bind_val,
    Measure.bind_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable set trivial)]
  have hLift : meaning (.lift (crpPriorCode θAll dZero (rangePositionsCode items)))
      (Safe.lift hPriorSafe) input =
      Laws.embed .prob (space (.list .nat))
        (meaning (crpPriorCode θAll dZero (rangePositionsCode items)) hPriorSafe input) :=
    meaning_lift _ hPriorSafe input
  change lintegral ((Laws.embed .sfin (space (.list .nat))).apply
    (meaning (.lift (crpPriorCode θAll dZero (rangePositionsCode items))) (Safe.lift hPriorSafe) input)).val _ = _
  rw [hLift]
  change lintegral (Laws.embed .prob (space (.list .nat))
    (meaning (crpPriorCode θAll dZero (rangePositionsCode items)) hPriorSafe input)).val _ = _
  have hIntegrand : ∀ zEnc : (space (.list .nat)).Carrier,
      (SFinite.toKernel (Hom.comp (Laws.embed (Grade.join .sfin .prob) (space (.list .nat)))
        (Hom.comp (meaning (Code.bind (.score ev) (.ret (.var (.tail .head)))) hTailSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ input)))) zEnc)
        (Set.preimage (FirstOrder.List.decode (element := .nat)) set) =
      ENNReal.mul (ENNReal.finite (meaning ev hEvSafe (zEnc, input)))
        (if set (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero) := by
    intro zEnc
    change (meaning _ hTailSafe (zEnc, input)).val _ = _
    rw [hTailVal zEnc, SFinite.scale_val, SFinite.pure_val,
      Measure.smul_apply_measurable _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable set trivial),
      Measure.dirac_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable set trivial)]
    rfl
  rw [lintegral_congr _ hIntegrand]
  have hMapEq :
      lintegral (Laws.embed .prob (space (.list .nat))
          (meaning (crpPriorCode θAll dZero (rangePositionsCode items)) hPriorSafe input)).val
        (fun zEnc => ENNReal.mul (ENNReal.finite (meaning ev hEvSafe (zEnc, input)))
          (if set (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero)) =
      lintegral (decodeListMeasure (Laws.embed .prob (space (.list .nat))
          (meaning (crpPriorCode θAll dZero (rangePositionsCode items)) hPriorSafe input)))
        (fun z => ENNReal.mul
          (ENNReal.finite (meaning ev hEvSafe (FirstOrder.List.encode (element := .nat) z, input)))
          (if set z then ENNReal.one else ENNReal.zero)) := by
    unfold decodeListMeasure
    rw [lintegral_map _ (FirstOrder.List.decode (element := .nat))
      RePPL.Distributions.Stick.History.history_discrete_measurable
      (fun _ => Space.discrete_measurable _)]
    refine lintegral_congr _ fun zEnc => ?_
    rw [FirstOrder.List.encode_decode]
  rw [hMapEq, hPriorLaw]
  have hLenAe : (pyPriorMeasure θ Dedekind.zero reg items).AE fun z => z.length = items := by
    have hNull : pyPriorMeasure θ Dedekind.zero reg items (fun z => ¬ (z.length = items)) = ENNReal.zero := by
      rw [← pitmanYorPartition_eq_pyPrior input.2.2.2.2.1.property items]
      unfold Probability.Measure.Stick.pitmanYorPartition
      rw [Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
      have hZero : ennrealIndicator (fun z => ¬ (z.length = items))
          (fun seating => if PitmanYor.Valid seating ∧ seating.length = items then
            ENNReal.ofReal (PitmanYor.seatingMass θ Dedekind.zero seating)
           else ENNReal.zero) = fun _ => ENNReal.zero := by
        funext z
        unfold ennrealIndicator ennrealPiecewise
        by_cases h : z.length = items <;> simp [h]
      rw [hZero, lintegral_zero]
    exact hNull
  rw [Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
  refine lintegral_congr_ae (hLenAe.mono fun z hLen => ?_)
  have hEvEq : ENNReal.finite (meaning ev hEvSafe (FirstOrder.List.encode (element := .nat) z, input)) =
      relationEvidenceVal input.2.2.2.1 (listToTensor items z) input.2.2.1 input.2.1 input.1 := by
    refine (relationEvidence_apply (context := .list .nat :: CanonSingleSortCtx items arity count)
      (Safe.var _) (listToTensorCode_safe items (Safe.var _))
      (Safe.var _) (Safe.var _) (Safe.var _) (FirstOrder.List.encode (element := .nat) z, input)).trans ?_
    rw [listToTensorCode_apply (context := .list .nat :: CanonSingleSortCtx items arity count)
      items (Safe.var _) (FirstOrder.List.encode (element := .nat) z, input)
      (by rw [Safe.Values.var_apply]; exact (congrArg List.length (FirstOrder.List.decode_encode (element := .nat) z)).trans hLen)]
    simp only [Safe.Values.var_apply]
    change relationEvidenceVal _ (listToTensor items (FirstOrder.List.decode (element := .nat) (FirstOrder.List.encode (element := .nat) z))) _ _ _ = _
    rw [FirstOrder.List.decode_encode]
    rfl
  dsimp only
  rw [hEvEq]
  unfold ennrealIndicator ennrealPiecewise
  by_cases hMem : set z
  · simp [hMem, ENNReal.mul_one]
  · simp [hMem, ENNReal.mul_zero]

/-- Unmodified `IRM2006.Model.model (sorts := 1)` canonicalized equals `canonSingleSortModel`. -/
@[trust_claim] theorem canonSingleSort_eq_model_map {items arity count : Nat}
    (input : (environment (ModelCtx 1 items arity count)).Carrier) :
    let sort0 : Shape.Index [1] := (⟨0, Nat.zero_lt_one⟩, ())
    let unpacked : (environment (CanonSingleSortCtx items arity count)).Carrier :=
      (input.1, input.2.1, input.2.2.1, input.2.2.2.1, input.2.2.2.2.2.1.toFun sort0, ())
    decodeListMeasure (meaning (@canonSingleSortModel items arity count)
        canonSingleSortModel_safe unpacked) =
      ((meaning (@IRM2006.Model.model 1 items arity count) model_safe input).val.map
        (toListTensor (items := items)) toListTensor_measurable).map
      PitmanYor.canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) := by
  intro sort0 unpacked
  rw [canonSingleSortModel_posterior unpacked, model_singleSort_canon_law input,
    pitmanYorPartition_eq_pyPrior (input.2.2.2.2.2.1.toFun sort0).property items]

/-- Checked collapsed CRP Gibbs sweep (`InvariantSampler`) for single-sort IRM (`IRM2006`). -/
@[macro_inline, trust_claim] def singleSortGibbs {items arity count : Nat}
    {X : Inference.Core.Law.QSpace.{0}}
    {encode : Hom X (environment (CanonSingleSortCtx items arity count))} :
    Inference.Core.Law.LawAnswer (invariantAt encode (.list .nat))
      (@canonSingleSortModel items arity count) :=
  let θAll : Val (CanonSingleSortCtx items arity count) (.real .all) :=
    ch% concentration, _, _, _, _ ⊢ toReal concentration
  let dZero : Val (CanonSingleSortCtx items arity count) (.real .all) := ch% 0
  let logLik : Val (.list .nat :: CanonSingleSortCtx items arity count) LogWeight :=
    ch% shape, tuples, values, mask, labels ⊢
      relationLogLik shape (listToTensorCode items labels) tuples values mask
  have hLogSafe : Safe logLik Measure.Set.univ :=
    relationLogLik_safe (Safe.var _) (listToTensorCode_safe items (Safe.var _))
      (Safe.var _) (Safe.var _) (Safe.var _)
  crpSweep canonSingleSortModel_safe (rangePositionsCode items)
    (Safe.of_pure (rangePositionsCode_pure items) _)
    θAll dZero (unary_pure' _ (var_pure' _ rfl)) rfl logLik hLogSafe
    (fun _ => items)
    (fun x => crp_widen_infinitePY (.tail (.tail (.tail (.tail .head)))) (encode x))
    (fun x => by
      change decodeListMeasure (meaning (@canonSingleSortModel items arity count)
        canonSingleSortModel_safe (encode x)) = _
      rw [canonSingleSortModel_posterior (encode x)]
      have hθEq : (meaning θAll (Safe.of_pure (unary_pure' _ (var_pure' _ rfl)) _) (encode x)).val =
          (encode x).2.2.2.2.1.val := widen_var_val _ (encode x)
      have hdEq : (meaning dZero (Safe.of_pure rfl _) (encode x)).val = Dedekind.zero :=
        lit_zero_all_val (encode x)
      have hPriorCongr :
          pyPriorMeasure (meaning θAll (Safe.of_pure (unary_pure' _ (var_pure' _ rfl)) _) (encode x)).val
            (meaning dZero (Safe.of_pure rfl _) (encode x)).val
            (crp_widen_infinitePY (.tail (.tail (.tail (.tail .head)))) (encode x)) items =
          pyPriorMeasure (encode x).2.2.2.2.1.val Dedekind.zero
            (crp_infinitePY (encode x).2.2.2.2.1.property) items := by
        simp only [hθEq, hdEq]
      rw [hPriorCongr]
      have hLenAe : (pyPriorMeasure (encode x).2.2.2.2.1.val Dedekind.zero
          (crp_infinitePY (encode x).2.2.2.2.1.property) items).AE
          fun z => z.length = items := by
        have hNull : pyPriorMeasure (encode x).2.2.2.2.1.val Dedekind.zero
            (crp_infinitePY (encode x).2.2.2.2.1.property) items
            (fun z => ¬ (z.length = items)) = ENNReal.zero := by
          rw [← pitmanYorPartition_eq_pyPrior (encode x).2.2.2.2.1.property items]
          unfold Probability.Measure.Stick.pitmanYorPartition
          rw [Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
          have hZero : ennrealIndicator (fun z => ¬ (z.length = items))
              (fun seating => if PitmanYor.Valid seating ∧ seating.length = items then
                ENNReal.ofReal (PitmanYor.seatingMass (encode x).2.2.2.2.1.val Dedekind.zero seating)
               else ENNReal.zero) = fun _ => ENNReal.zero := by
            funext z
            unfold ennrealIndicator ennrealPiecewise
            by_cases h : z.length = items <;> simp [h]
          rw [hZero, lintegral_zero]
        exact hNull
      apply Measure.ext
      intro s _
      rw [Measure.withDensity_apply _ _ trivial, Measure.withDensity_apply _ _ trivial,
        ← lintegral_indicator _ _ trivial, ← lintegral_indicator _ _ trivial]
      refine lintegral_congr_ae (hLenAe.mono fun z hLen => ?_)
      have hLogEq : ENNReal.finite (decodeLog (meaning logLik hLogSafe
            (FirstOrder.List.encode (element := .nat) z, encode x))) =
          relationEvidenceVal (encode x).2.2.2.1 (listToTensor items z)
            (encode x).2.2.1 (encode x).2.1 (encode x).1 := by
        refine (relationLogLik_apply (context := .list .nat :: CanonSingleSortCtx items arity count)
          (Safe.var _) (listToTensorCode_safe items (Safe.var _))
          (Safe.var _) (Safe.var _) (Safe.var _)
          (FirstOrder.List.encode (element := .nat) z, encode x)).trans ?_
        rw [listToTensorCode_apply (context := .list .nat :: CanonSingleSortCtx items arity count)
          items (Safe.var _)
          (FirstOrder.List.encode (element := .nat) z, encode x)
          (by rw [Safe.Values.var_apply]; exact (congrArg List.length (FirstOrder.List.decode_encode (element := .nat) z)).trans hLen)]
        simp only [Safe.Values.var_apply]
        change relationEvidenceVal _ (listToTensor items (FirstOrder.List.decode (element := .nat) (FirstOrder.List.encode (element := .nat) z))) _ _ _ = _
        rw [FirstOrder.List.decode_encode]
        rfl
      unfold ennrealIndicator ennrealPiecewise
      by_cases hS : s z
      · simp only [hS, ↓reduceIte, hLogEq]
      · simp only [hS, ↓reduceIte])

/-- Raw masked relation observation tuple `(mask, (entityTuple, value))` for streaming IBIS. -/
abbrev RawObsTy (items arity : Nat) : Ty :=
  .product .bool (.product (.tensor [arity] (.index [items])) .bool)

/-- Collapsed IBIS particle state: `(partition, (blockStatTable, observedHistory))`. -/
abbrev IbisStateTy (items arity : Nat) : Ty :=
  .product (.list .nat)
    (.product (StatTable (.tensor [arity] .nat) Shapes) (.list (RawObsTy items arity)))

/-- Context for sequential collapsed IBIS over streams of relation observation batches. -/
abbrev SingleSortIbisCtx (items arity : Nat) : Ctx :=
  [.list (.list (RawObsTy items arity)), .real .positive, .real .positive]

/-- Convert a list of raw masked observations under partition `part` into block-key entries. -/
@[reducible] def rawBatchEntries {context : Ctx} {items arity : Nat}
    (part : Val context (.tensor [items] .nat))
    (batch : Val context (.list (RawObsTy items arity))) :
    Val context (.list (RelationEntryTy arity)) :=
  ch% batch.map fun obs =>
    (obs.1, blockKeyAt part obs.2.1, obs.2.2)

theorem rawBatchEntries_safe {context : Ctx} {items arity : Nat}
    {part : Val context (.tensor [items] .nat)}
    {batch : Val context (.list (RawObsTy items arity))}
    (hp : Safe part Measure.Set.univ) (hb : Safe batch Measure.Set.univ) :
    Safe (rawBatchEntries part batch) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.listCons
      (Safe.pair (Safe.projectFirst (Safe.var _))
        (Safe.pair (blockKeyAt_safe (Safe.rename _ _ hp)
            (Safe.projectFirst (Safe.projectSecond (Safe.var _))))
          (Safe.projectSecond (Safe.projectSecond (Safe.var _)))))
      (Safe.var _))))
    Safe.listNil hb

noncomputable def mapRawObs {items arity : Nat}
    (part : (space (.tensor [items] .nat)).Carrier)
    (obs : List (space (RawObsTy items arity)).Carrier) :
    List (Bool × ((space (.tensor [arity] .nat)).Carrier × Bool)) :=
  obs.map fun r => (r.1, (blockKeyVal part r.2.1, r.2.2))

theorem rawBatchEntries_apply {context : Ctx} {items arity : Nat}
    {part : Val context (.tensor [items] .nat)}
    {batch : Val context (.list (RawObsTy items arity))}
    (hp : Safe part Measure.Set.univ) (hb : Safe batch Measure.Set.univ)
    (input : (environment context).Carrier) :
    FirstOrder.List.decode (element := RelationEntryTy arity)
        (meaning (rawBatchEntries part batch) (rawBatchEntries_safe hp hb) input) =
      mapRawObs (meaning part hp input)
        (FirstOrder.List.decode (element := RawObsTy items arity) (meaning batch hb input)) := by
  let hpW := Safe.rename _ (Renaming.shift [.list (RelationEntryTy arity), RawObsTy items arity]) hp
  let entrySafe := Safe.pair (Safe.projectFirst (Safe.var (.tail .head)))
    (Safe.pair (blockKeyAt_safe hpW (Safe.projectFirst (Safe.projectSecond (Safe.var (.tail .head)))))
      (Safe.projectSecond (Safe.projectSecond (Safe.var (.tail .head)))))
  let bodySafe := Safe.listCons entrySafe (Safe.var .head)
  change FirstOrder.List.decode (element := RelationEntryTy arity)
    (meaning (Phrase.listFold (.lam (.lam _)) Phrase.listNil batch)
      (Safe.listFold (Safe.lam (Safe.lam bodySafe)) Safe.listNil hb) input) = _
  rw [Safe.Values.listFold_apply _ _ batch (Safe.listFold (Safe.lam (Safe.lam bodySafe)) Safe.listNil hb)
    (Safe.lam (Safe.lam bodySafe)) Safe.listNil hb input]
  have hStep : ∀ (r : (space (RawObsTy items arity)).Carrier)
      (acc : (space (.list (RelationEntryTy arity))).Carrier),
      FirstOrder.List.decode (element := RelationEntryTy arity)
          (meaning _ (Safe.lam (Safe.lam bodySafe)) input r acc) =
        (r.1, (blockKeyVal (meaning part hp input) r.2.1, r.2.2)) ::
          FirstOrder.List.decode (element := RelationEntryTy arity) acc := by
    intro r acc
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam bodySafe)) (Safe.lam bodySafe) input r,
      Safe.Values.lam_apply _ (Safe.lam bodySafe) bodySafe (r, input) acc,
      Safe.Rules.listCons_apply _ _ bodySafe entrySafe (Safe.var _) (acc, r, input),
      FirstOrder.List.decode_encode, Safe.Values.var_apply]
    congr 1
    have hInnerPairSafe := Safe.pair (blockKeyAt_safe hpW (Safe.projectFirst (Safe.projectSecond (Safe.var (.tail .head)))))
      (Safe.projectSecond (Safe.projectSecond (Safe.var (.tail .head))))
    rw [Safe.Rules.pair_apply _ _ entrySafe (Safe.projectFirst (Safe.var (.tail .head))) hInnerPairSafe,
      Safe.Rules.pair_apply _ _ hInnerPairSafe
        (blockKeyAt_safe hpW (Safe.projectFirst (Safe.projectSecond (Safe.var (.tail .head)))))
        (Safe.projectSecond (Safe.projectSecond (Safe.var (.tail .head)))),
      Safe.Rules.projectFirst_apply _ _ (Safe.var (.tail .head)),
      Safe.Rules.projectSecond_apply _ _ (Safe.projectSecond (Safe.var (.tail .head))),
      Safe.Rules.projectSecond_apply _ _ (Safe.var (.tail .head)),
      blockKeyAt_apply hpW (Safe.projectFirst (Safe.projectSecond (Safe.var (.tail .head)))),
      Safe.Rules.projectFirst_apply _ _ (Safe.projectSecond (Safe.var (.tail .head))),
      Safe.Rules.projectSecond_apply _ _ (Safe.var (.tail .head)),
      Safe.Values.var_apply,
      rename2_at (a := RawObsTy items arity) (b := .list (RelationEntryTy arity)) hp input r acc]
    rfl
  induction FirstOrder.List.decode (element := RawObsTy items arity) (meaning batch hb input) with
  | nil => rw [List.foldr_nil, Safe.Rules.listNil_apply, FirstOrder.List.decode_encode]; rfl
  | cons r rs ih =>
      rw [List.foldr_cons, hStep r, ih]
      rfl

abbrev ibisPriorCode (items arity : Nat) :
    Code (SingleSortIbisCtx items arity) .prob (.list .nat) :=
  ch% concentration, _, _ ⊢ crpPriorCode (toReal concentration) 0 (rangePositionsCode items)

private theorem ibisPriorCode_safe {items arity : Nat} :
    Safe (ibisPriorCode items arity) Measure.Set.univ :=
  crpPriorCode_safe (unary_pure' _ (var_pure' _ realPos_total)) rfl
    (Safe.of_pure (rangePositionsCode_pure items) _)

/-- Initial particle sampler for single-sort collapsed IBIS. -/
def ibisInitCode {items arity : Nat} :
    Code (SingleSortIbisCtx items arity) .prob (IbisStateTy items arity) :=
  ch% shape, _ ⊢ do
    let labels ← ibisPriorCode items arity
    return (labels, statEmpty (shape, shape), [])

theorem ibisInitCode_safe {items arity : Nat} :
    Safe (@ibisInitCode items arity) Measure.Set.univ :=
  Safe.bind ibisPriorCode_safe
    (Safe.ret (Safe.pair (Safe.var _) (Safe.pair (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _))) Safe.listNil)))

/-- Deterministic collapsed sufficient-statistic batch update step `(nextState, batchEvidence)`. -/
def ibisStepVal {items arity : Nat} :
    Val (.list (RawObsTy items arity) :: IbisStateTy items arity :: SingleSortIbisCtx items arity)
      (.product (IbisStateTy items arity) (.real .nonneg)) :=
  let update := maskedStatFoldOps (.tensor [arity] .nat) coinEvidence coinUpdate
    (context := .list (RawObsTy items arity) :: IbisStateTy items arity :: SingleSortIbisCtx items arity)
    (ch% state, _ ⊢ state.2.1)
    (ch% state, batch ⊢ rawBatchEntries (listToTensorCode items state.1) batch)
  ch% state, batch ⊢ ((state.1, update.2, FirstOrder.Fold.append batch state.2.2), update.1)

theorem ibisStepVal_safe {items arity : Nat} :
    Safe (@ibisStepVal items arity) Measure.Set.univ := by
  unfold ibisStepVal
  exact Safe.pair
    (Safe.pair (Safe.projectFirst (Safe.var _))
      (Safe.pair (Safe.projectSecond (maskedStatFoldCode_safe (.tensor [arity] .nat) coinCell
          (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
          (rawBatchEntries_safe (listToTensorCode_safe items (Safe.projectFirst (Safe.var _))) (Safe.var _))))
        (Ch.Meaning.Fold.Laws.Fold.append_safe (Safe.var _) (Safe.projectSecond (Safe.projectSecond (Safe.var _))))))
    (Safe.projectFirst (maskedStatFoldCode_safe (.tensor [arity] .nat) coinCell
      (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
      (rawBatchEntries_safe (listToTensorCode_safe items (Safe.projectFirst (Safe.var _))) (Safe.var _))))

abbrev IbisHistCtx (items arity : Nat) : Ctx :=
  .list (RawObsTy items arity) :: .list (RawObsTy items arity) :: SingleSortIbisCtx items arity

@[reducible] def ibisExtractSubst {items arity : Nat} :
    Substitution (.list .nat :: IbisHistCtx items arity)
      (IbisStateTy items arity :: .list (RawObsTy items arity) :: SingleSortIbisCtx items arity) :=
  fun {_} v => match v with
    | .head => ch% state ⊢ state.1
    | .tail v' => match v' with
      | .head => ch% state ⊢ state.2.2
      | .tail w => .var (.tail w)

@[reducible] def ibisRebuildSubst {items arity : Nat} :
    Substitution (.list .nat :: IbisHistCtx items arity)
      (.list .nat :: IbisStateTy items arity :: .list (RawObsTy items arity) :: SingleSortIbisCtx items arity) :=
  fun {_} v => match v with
    | .head => ch% labels ⊢ labels
    | .tail v' => match v' with
      | .head => ch% state, _ ⊢ state.2.2
      | .tail w => .var (.tail (.tail w))

theorem ibisExtractSubst_tail_tail {items arity : Nat} {ty : Ty}
    (w : Var (.list (RawObsTy items arity) :: SingleSortIbisCtx items arity) ty) :
    @ibisExtractSubst items arity ty (.tail (.tail w)) = .var (.tail w) := rfl

theorem ibisRebuildSubst_tail_tail {items arity : Nat} {ty : Ty}
    (w : Var (.list (RawObsTy items arity) :: SingleSortIbisCtx items arity) ty) :
    @ibisRebuildSubst items arity ty (.tail (.tail w)) = .var (.tail (.tail w)) := rfl

theorem ibisExtractSubst_safe {items arity : Nat} :
    ∀ {ty : Ty} (v : Var (.list .nat :: IbisHistCtx items arity) ty),
      Safe (@ibisExtractSubst items arity ty v) Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var .head)
  | _, .tail .head => Safe.projectSecond (Safe.projectSecond (Safe.var .head))
  | _, .tail (.tail w) => Safe.var (.tail w)

theorem ibisRebuildSubst_safe {items arity : Nat} :
    ∀ {ty : Ty} (v : Var (.list .nat :: IbisHistCtx items arity) ty),
      Safe (@ibisRebuildSubst items arity ty v) Measure.Set.univ
  | _, .head => Safe.var .head
  | _, .tail .head => Safe.projectSecond (Safe.projectSecond (Safe.var (.tail .head)))
  | _, .tail (.tail w) => Safe.var (.tail (.tail w))

/-- Sequential collapsed IBIS target model folding observation batches from the prior. -/
def canonSingleSortIbisModel {items arity : Nat} :
    Code (SingleSortIbisCtx items arity) .sfin (IbisStateTy items arity) :=
  let initial := @ibisInitCode items arity
  let step := deterministicScoreStep (@ibisStepVal items arity)
  ch% batches ⊢ Code.foldM (lift initial) step batches

abbrev ibisHistθAll (items arity : Nat) : Val (IbisHistCtx items arity) (.real .all) :=
  ch% concentration, _, _, _, _ ⊢ toReal concentration

abbrev ibisHistDZero (items arity : Nat) : Val (IbisHistCtx items arity) (.real .all) :=
  ch% 0

abbrev ibisHistShape (items arity : Nat) :
    Val (.list .nat :: IbisHistCtx items arity) (.real .positive) := ch% shape, _, _, _, _ ⊢ shape

private abbrev ibisHistPriorCode (items arity : Nat) :
    Code (IbisHistCtx items arity) .prob (.list .nat) :=
  crpPriorCode (ibisHistθAll items arity) (ibisHistDZero items arity) (rangePositionsCode items)

private theorem ibisHistPriorCode_safe {items arity : Nat} :
    Safe (ibisHistPriorCode items arity) Measure.Set.univ :=
  crpPriorCode_safe (unary_pure' _ (var_pure' _ realPos_total)) rfl
    (Safe.of_pure (rangePositionsCode_pure items) _)

abbrev ibisHistEntries (items arity : Nat) :
    Val (.list .nat :: IbisHistCtx items arity) (.list (RelationEntryTy arity)) :=
  ch% history, labels ⊢ rawBatchEntries (listToTensorCode items labels) history

abbrev ibisHistStats (items arity : Nat) :
    Val (.list .nat :: IbisHistCtx items arity)
      (.product (.real .nonneg) (StatTable (.tensor [arity] .nat) Shapes)) :=
  blockStats (.tensor [arity] .nat) (ibisHistShape items arity) (ibisHistEntries items arity)

private theorem ibisHistStats_safe {items arity : Nat} :
    Safe (ibisHistStats items arity) Measure.Set.univ :=
  maskedStatFoldCode_safe (.tensor [arity] .nat) coinCell
    (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
    (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var _)) (Safe.var _))

private abbrev ibisHistEv (items arity : Nat) :
    Val (.list .nat :: IbisHistCtx items arity) (.real .nonneg) := ch% (ibisHistStats items arity).1

private theorem ibisHistEv_safe {items arity : Nat} :
    Safe (ibisHistEv items arity) Measure.Set.univ :=
  Safe.projectFirst ibisHistStats_safe

abbrev ibisHistLogLik (items arity : Nat) :
    Val (.list .nat :: IbisHistCtx items arity) LogWeight :=
  blockLogLik (.tensor [arity] .nat) (ibisHistShape items arity) (ibisHistEntries items arity)

private theorem ibisHistLogLik_safe {items arity : Nat} :
    Safe (ibisHistLogLik items arity) Measure.Set.univ :=
  Safe.projectFirst (maskedStatLogFoldCode_safe (.tensor [arity] .nat) coinCell
    (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
    (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var _)) (Safe.var _)))

abbrev ibisHistRebuild (items arity : Nat) :
    Val (.list .nat :: IbisHistCtx items arity) (StatTable (.tensor [arity] .nat) Shapes) :=
  ch% (ibisHistStats items arity).2

private theorem ibisHistRebuild_safe {items arity : Nat} :
    Safe (ibisHistRebuild items arity) Measure.Set.univ :=
  Safe.projectSecond ibisHistStats_safe

abbrev ibisHistSweep (items arity : Nat) :
    Code (.list .nat :: IbisHistCtx items arity) .prob (.list .nat) :=
  RePPL.Inference.MCMC.Invariant.Sweep.sweepProgram
    (crpSiteCode (ibisHistθAll items arity) (ibisHistDZero items arity) (ibisHistLogLik items arity))
    (rangePositionsCode items)

private theorem ibisHistSweep_safe {items arity : Nat} :
    Safe (ibisHistSweep items arity) Measure.Set.univ :=
  RePPL.Inference.MCMC.Invariant.Sweep.sweepProgram_safe
    (crpSiteCode_safe (unary_pure' _ (var_pure' _ realPos_total)) rfl ibisHistLogLik_safe)
    (Safe.of_pure (rangePositionsCode_pure items) _)

/-- Rejuvenation kernel for collapsed IBIS: runs a full collapsed CRP Gibbs sweep on the
prefix observations stored in `state.2.2`, then deterministically rebuilds `state.2.1`. -/
def ibisRefreshCode {items arity : Nat} :
    Code (IbisStateTy items arity :: .list (RawObsTy items arity) :: SingleSortIbisCtx items arity)
      .prob (IbisStateTy items arity) :=
  let sweep := (ibisHistSweep items arity).subst (@ibisExtractSubst items arity)
  let rebuild := (ibisHistRebuild items arity).subst (@ibisRebuildSubst items arity)
  ch% state ⊢ do
    let labels ← sweep
    return (labels, rebuild, state.2.2)

theorem ibisRefreshCode_safe {items arity : Nat} :
    Safe (@ibisRefreshCode items arity) Measure.Set.univ :=
  Safe.bind (Safe.subst _ (@ibisExtractSubst items arity) ibisExtractSubst_safe ibisHistSweep_safe)
    (Safe.ret (Safe.pair (Safe.var _)
      (Safe.pair (Safe.subst _ (@ibisRebuildSubst items arity) ibisRebuildSubst_safe ibisHistRebuild_safe)
        (Safe.projectSecond (Safe.projectSecond (Safe.var _))))))

private abbrev ibisHistScoreRet (items arity : Nat) :
    Code (.list .nat :: IbisHistCtx items arity) .sfin (.list .nat) :=
  ch% labels ⊢ do
    score (ibisHistEv items arity)
    return labels

private theorem ibisHistScoreRet_safe {items arity : Nat} :
    Safe (ibisHistScoreRet items arity) Measure.Set.univ :=
  Safe.bind (Safe.score ibisHistEv_safe) (Safe.ret (Safe.var _))

private abbrev ibisTargetCode (items arity : Nat) :
    Code (IbisHistCtx items arity) .sfin (.list .nat) :=
  ch% do
    let labels ← lift (ibisHistPriorCode items arity)
    score (ibisHistEv items arity)
    return labels

private theorem ibisTargetCode_safe {items arity : Nat} :
    Safe (ibisTargetCode items arity) Measure.Set.univ :=
  Safe.bind (Safe.lift ibisHistPriorCode_safe) ibisHistScoreRet_safe

private noncomputable def ibisFoldPrefix {items arity : Nat}
    (batches : List (space (.list (RawObsTy items arity))).Carrier) :
    List (space (RawObsTy items arity)).Carrier :=
  batches.foldl (fun acc b => FirstOrder.List.decode (element := RawObsTy items arity) b ++ acc) []

private noncomputable def ibisBuildState {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier)
    (batches : List (space (.list (RawObsTy items arity))).Carrier) :
    Hom (space (.list .nat)) (space (IbisStateTy items arity)) :=
  batches.foldl
    (fun prev b =>
      Hom.comp (Space.first _ _)
        (Hom.comp (meaning (@ibisStepVal items arity) ibisStepVal_safe)
          (Space.pair (Hom.constant _ _ b) (Space.pair prev (Hom.constant _ _ inp)))))
    (Space.pair (Hom.identity _)
      (Hom.constant _ _
        ((FirstOrder.List.encode [], (inp.2.1, inp.2.1)), FirstOrder.List.encode [])))

private noncomputable def ibisTargetZ {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier)
    (value : (space (.list (RawObsTy items arity))).Carrier)
    (histEnc : (space (.list (RawObsTy items arity))).Carrier) :
    SFinite.Law (space (.list .nat)) :=
  SFinite.bind
    (Laws.embed .prob (space (.list .nat))
      (meaning (ibisPriorCode items arity) ibisPriorCode_safe inp))
    (Hom.comp
      (meaning (ibisHistScoreRet items arity) ibisHistScoreRet_safe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (histEnc, value, inp))))

private theorem ibis_prior_enc {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier) :
    decodeListMeasure (Laws.embed .prob (space (.list .nat))
      (meaning (ibisPriorCode items arity) ibisPriorCode_safe inp)) =
      pyPriorMeasure inp.2.2.1.val Dedekind.zero (crp_infinitePY inp.2.2.1.property) items := by
  let rawObsFO : Ch.Syntax.FirstOrder (RawObsTy items arity) :=
    .product .bool (.product (.tensor [arity] (.index [items])) .bool)
  let envIbis : Carrier.Space.FirstOrderContext (SingleSortIbisCtx items arity) :=
    ⟨.list (.list rawObsFO), ⟨.real .positive, ⟨.real .positive, True.intro⟩⟩⟩
  have hL := crpPriorCode_decodeListMeasure envIbis
    (θ := .unary (.widen (d := .positive) (e := .all) rfl) (.var (.tail (.tail .head))))
    (d := .literal (.real .all) ⟨0, rfl⟩) (items := rangePositionsCode items)
    (unary_pure' _ (var_pure' _ realPos_total)) rfl (rangePositionsCode_pure items)
    (fun i => crp_widen_infinitePY (.tail (.tail .head)) i) inp
  rw [rangePositionsCode_apply, List.length_range] at hL
  have hθE : (meaning (.unary (.widen (d := .positive) (e := .all) rfl) (.var (.tail (.tail .head))))
      (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) inp).val = inp.2.2.1.val :=
    widen_var_val (.tail (.tail .head)) inp
  have hdE : (meaning (Val.literal (context := SingleSortIbisCtx items arity) (.real .all) ⟨0, rfl⟩)
      (Safe.of_pure rfl _) inp).val = Dedekind.zero := lit_zero_all_val inp
  simp only [hθE, hdE] at hL
  exact hL

private theorem ibis_scoreRet_apply {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier)
    (value hEnc : (space (.list (RawObsTy items arity))).Carrier)
    (zEnc : (space (.list .nat)).Carrier) :
    meaning (ibisHistScoreRet items arity) ibisHistScoreRet_safe (zEnc, hEnc, value, inp) =
      SFinite.scale (space (.list .nat))
        ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).evidenceOver
          (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier))
            (FirstOrder.List.decode (element := RawObsTy items arity) hEnc)))
          (emptyTableStat (inp.2.1, inp.2.1)),
         SFinite.pure (space (.list .nat)) zEnc) := by
  change Laws.embed (Grade.join .sfin .prob) (space (.list .nat))
    (meaning (ibisHistScoreRet items arity) ibisHistScoreRet_safe (zEnc, hEnc, value, inp)) = _
  rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _
      ibisHistScoreRet_safe (Safe.score ibisHistEv_safe) (Safe.ret (Safe.var _)) (zEnc, hEnc, value, inp),
    Safe.Rules.score_apply _ (Safe.score ibisHistEv_safe) ibisHistEv_safe (zEnc, hEnc, value, inp),
    Space.Primitive.scoreValue_apply]
  change SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
    (SFinite.score _)) _ = _
  have hFoldS := maskedStatFoldCode_safe (context := .list .nat :: IbisHistCtx items arity) (.tensor [arity] .nat) coinCell
    (Safe.pair Safe.listNil (Safe.pair (Safe.var (.tail (.tail (.tail (.tail .head))))) (Safe.var (.tail (.tail (.tail (.tail .head)))))))
    (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var .head)) (Safe.var (.tail .head)))
  rw [SFinite.bind_map, SFinite.score_bind, Safe.Rules.projectFirst_apply _ ibisHistEv_safe hFoldS]
  have hF := (maskedStatFoldCode_apply (.tensor [arity] .nat) (.real .unitInterval)
    coinCell coinCell_absorbs (statEmpty (.pair (ibisHistShape items arity) (ibisHistShape items arity)))
    (rawBatchEntries (listToTensorCode items (.var .head)) (.var (.tail .head)))
    (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
    (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var _)) (Safe.var _))
    (zEnc, hEnc, value, inp)).1
  have hInitE : liftStat (key := .tensor [arity] .nat) (value := .real .unitInterval)
      (meaning (statEmpty (.pair (ibisHistShape items arity) (ibisHistShape items arity)))
        (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
        (zEnc, hEnc, value, inp)) =
      emptyTableStat (key := .tensor [arity] .nat) (stat := Shapes) (inp.2.1, inp.2.1) := by
    rw [Safe.Rules.pair_apply _ _ _ Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)),
      Safe.Rules.listNil_apply, Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Values.var_apply]
    exact liftStat_empty _
  have hPEq : meaning (listToTensorCode (context := .list .nat :: IbisHistCtx items arity) items (.var .head))
      (listToTensorCode_safe items (Safe.var _)) (zEnc, hEnc, value, inp) =
      meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
        (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier) := by
    refine subst_at (listToTensorCode (context := [.list .nat]) items (.var .head))
      (listToTensorCode_safe items (Safe.var _))
      (fun {_} v => match v with | .head => .var .head)
      (fun {_} v => match v with | .head => Safe.var _) _ _ _ fun {_} v => by
        cases v with
        | head => exact Safe.Values.var_apply .head _ _
        | tail v => nomatch v
  rw [rawBatchEntries_apply (listToTensorCode_safe items (Safe.var .head)) (Safe.var (.tail .head)),
    hPEq, Safe.Values.var_apply, hInitE] at hF
  change SFinite.scale (space (.list .nat))
    (ENNReal.finite (meaning (maskedStatFoldCode (.tensor [arity] .nat) coinCell
        (statEmpty (.pair (ibisHistShape items arity) (ibisHistShape items arity)))
        (rawBatchEntries (listToTensorCode items (.var .head)) (.var (.tail .head)))) hFoldS
      (zEnc, hEnc, value, inp)).1, _) = _
  rw [hF]
  apply congrArg (SFinite.scale (space (.list .nat)))
  refine Prod.ext rfl ?_
  change Laws.embed .prob (space (.list .nat))
    (meaning (Code.ret (context := .unit :: .list .nat :: IbisHistCtx items arity) (.var (.tail .head)))
      (Safe.ret (Safe.var _)) ((), zEnc, hEnc, value, inp)) = _
  rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Safe.Values.var_apply]
  exact Space.Laws.embed_unit .prob zEnc

private theorem ibis_reached_nil {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier)
    (value : (space (.list (RawObsTy items arity))).Carrier) :
    Inference.SMC.Population.Fold.reached (Safe.lift (@ibisInitCode_safe items arity))
        (deterministicScoreStep_safe (@ibisStepVal_safe items arity)) inp [] =
      SFinite.map (ibisBuildState inp []) (ibisTargetZ inp value (FirstOrder.List.encode [])) ∧
    ∀ zEnc : (space (.list .nat)).Carrier,
      (ibisBuildState inp [] zEnc).1 = zEnc ∧
      (ibisBuildState inp [] zEnc).2.2 = FirstOrder.List.encode [] ∧
      (ibisBuildState inp [] zEnc).2.1 =
        maskedStatFoldSnd coinCell
          (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) [])
          (FirstOrder.List.encode [], (inp.2.1, inp.2.1)) ∧
      ∀ k, tableCell (.tensor [arity] .nat) (liftStat (value := .real .unitInterval) (ibisBuildState inp [] zEnc).2.1) k =
        tableCell (.tensor [arity] .nat)
          ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).movesAt
            (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
              (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) []))
            (emptyTableStat (inp.2.1, inp.2.1))) k := by
  refine ⟨?_, fun zEnc => ⟨rfl, rfl, rfl, fun k => by
    change tableCell (.tensor [arity] .nat)
      (liftStat (key := .tensor [arity] .nat) (value := .real .unitInterval)
        (FirstOrder.List.encode (element := .product (.tensor [arity] .nat) Shapes) [], (inp.2.1, inp.2.1))) k = _
    rw [liftStat_empty]
    rfl⟩⟩
  unfold Inference.SMC.Population.Fold.reached ibisTargetZ
  change SFinite.bind (meaning (.lift (@ibisInitCode items arity)) (Safe.lift ibisInitCode_safe) inp)
    (SFinite.unit (space (IbisStateTy items arity))) = _
  rw [SFinite.bind_unit, meaning_lift _ ibisInitCode_safe inp]
  let initVal : Val (.list .nat :: SingleSortIbisCtx items arity) (IbisStateTy items arity) :=
    ch% shape, _, labels ⊢ (labels, statEmpty (shape, shape), [])
  have hInitRetSafe : Safe (Code.ret initVal) Measure.Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.pair (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _))) Safe.listNil))
  have hInitBind : Laws.embed (Grade.join .prob .prob) (space (IbisStateTy items arity))
      (meaning (@ibisInitCode items arity) ibisInitCode_safe inp) =
    SFinite.bind (Laws.embed .prob (space (.list .nat))
      (meaning (ibisPriorCode items arity) ibisPriorCode_safe inp))
      (Hom.comp (Laws.embed .prob (space (IbisStateTy items arity)))
        (Hom.comp (meaning (Code.ret initVal) hInitRetSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ inp)))) :=
    Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob)
      (ibisPriorCode items arity) (Code.ret initVal) ibisInitCode_safe ibisPriorCode_safe hInitRetSafe inp
  change Laws.embed (Grade.join .prob .prob) (space (IbisStateTy items arity))
    (meaning (@ibisInitCode items arity) ibisInitCode_safe inp) = _
  rw [hInitBind, SFinite.map_bind]
  refine SFinite.bind_congr rfl fun zEnc => ?_
  change Laws.embed .prob (space (IbisStateTy items arity))
      (meaning (Code.ret initVal) hInitRetSafe (zEnc, inp)) =
    SFinite.map (ibisBuildState inp [])
      (meaning (ibisHistScoreRet items arity) ibisHistScoreRet_safe
        (zEnc, FirstOrder.List.encode [], value, inp))
  rw [Safe.Rules.ret_everywhere_of _ hInitRetSafe _, Space.Laws.embed_unit .prob,
    ibis_scoreRet_apply, FirstOrder.List.decode_encode]
  have hInitValEq : meaning initVal
      (Safe.pair (Safe.var _) (Safe.pair (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _))) Safe.listNil))
      (zEnc, inp) = ibisBuildState inp [] zEnc := by
    rw [Safe.Rules.pair_apply _ _ _ (Safe.var _)
        (Safe.pair (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _))) Safe.listNil),
      Safe.Rules.pair_apply _ _ _ (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _))) Safe.listNil,
      Safe.Rules.pair_apply _ _ _ Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)),
      Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Rules.listNil_apply, Safe.Rules.listNil_apply,
      Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  change SFinite.pure (space (IbisStateTy items arity))
      (meaning initVal (Safe.pair (Safe.var _) (Safe.pair (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _))) Safe.listNil)) (zEnc, inp)) =
    SFinite.map (ibisBuildState inp []) (SFinite.scale (space (.list .nat)) (ENNReal.one, SFinite.pure (space (.list .nat)) zEnc))
  rw [hInitValEq, SFinite.scale_one, SFinite.map_pure]

private theorem ibis_reached_snoc {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier)
    (value : (space (.list (RawObsTy items arity))).Carrier)
    (prev : List (space (.list (RawObsTy items arity))).Carrier)
    (b : (space (.list (RawObsTy items arity))).Carrier)
    (ihLaw : Inference.SMC.Population.Fold.reached (Safe.lift (@ibisInitCode_safe items arity))
        (deterministicScoreStep_safe (@ibisStepVal_safe items arity)) inp prev =
      SFinite.map (ibisBuildState inp prev) (ibisTargetZ inp value (FirstOrder.List.encode (ibisFoldPrefix prev))))
    (ihProp : ∀ zEnc : (space (.list .nat)).Carrier,
      (ibisBuildState inp prev zEnc).1 = zEnc ∧
      (ibisBuildState inp prev zEnc).2.2 = FirstOrder.List.encode (ibisFoldPrefix prev) ∧
      (ibisBuildState inp prev zEnc).2.1 =
        maskedStatFoldSnd coinCell
          (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix prev))
          (FirstOrder.List.encode [], (inp.2.1, inp.2.1)) ∧
      ∀ k, tableCell (.tensor [arity] .nat) (liftStat (value := .real .unitInterval) (ibisBuildState inp prev zEnc).2.1) k =
        tableCell (.tensor [arity] .nat)
          ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).movesAt
            (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
              (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix prev)))
            (emptyTableStat (inp.2.1, inp.2.1))) k) :
    Inference.SMC.Population.Fold.reached (Safe.lift (@ibisInitCode_safe items arity))
        (deterministicScoreStep_safe (@ibisStepVal_safe items arity)) inp (prev ++ [b]) =
      SFinite.map (ibisBuildState inp (prev ++ [b])) (ibisTargetZ inp value (FirstOrder.List.encode (ibisFoldPrefix (prev ++ [b])))) ∧
    ∀ zEnc : (space (.list .nat)).Carrier,
      (ibisBuildState inp (prev ++ [b]) zEnc).1 = zEnc ∧
      (ibisBuildState inp (prev ++ [b]) zEnc).2.2 = FirstOrder.List.encode (ibisFoldPrefix (prev ++ [b])) ∧
      (ibisBuildState inp (prev ++ [b]) zEnc).2.1 =
        maskedStatFoldSnd coinCell
          (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix (prev ++ [b])))
          (FirstOrder.List.encode [], (inp.2.1, inp.2.1)) ∧
      ∀ k, tableCell (.tensor [arity] .nat) (liftStat (value := .real .unitInterval) (ibisBuildState inp (prev ++ [b]) zEnc).2.1) k =
        tableCell (.tensor [arity] .nat)
          ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).movesAt
            (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
              (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix (prev ++ [b]))))
            (emptyTableStat (inp.2.1, inp.2.1))) k := by
  let shape := inp.2.1
  have hFoldApp : ibisFoldPrefix (prev ++ [b]) =
      FirstOrder.List.decode (element := RawObsTy items arity) b ++ ibisFoldPrefix prev := by
    simp only [ibisFoldPrefix, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hBuildStep : ∀ zEnc,
      ibisBuildState inp (prev ++ [b]) zEnc =
        (meaning (@ibisStepVal items arity) ibisStepVal_safe (b, ibisBuildState inp prev zEnc, inp)).1 := by
    intro zEnc
    simp only [ibisBuildState, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  have hStepEval : ∀ zEnc,
      let st := ibisBuildState inp prev zEnc
      let out := meaning (@ibisStepVal items arity) ibisStepVal_safe (b, st, inp)
      out.1.1 = zEnc ∧
      out.1.2.2 = FirstOrder.List.encode (element := RawObsTy items arity) (ibisFoldPrefix (prev ++ [b])) ∧
      out.1.2.1 =
        maskedStatFoldSnd coinCell
          (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix (prev ++ [b])))
          (FirstOrder.List.encode [], (shape, shape)) ∧
      ENNReal.finite out.2 =
        (coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).evidenceOver
          (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier))
            (FirstOrder.List.decode (element := RawObsTy items arity) b)))
          ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).movesAt
            (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
              (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix prev)))
            (emptyTableStat (shape, shape))) ∧
      ∀ k, tableCell (.tensor [arity] .nat) (liftStat (value := .real .unitInterval) out.1.2.1) k =
        tableCell (.tensor [arity] .nat)
          ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).movesAt
            (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
              (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix (prev ++ [b]))))
            (emptyTableStat (shape, shape))) k := by
    intro zEnc
    obtain ⟨hZ, hH, hTblExact, hTbl⟩ := ihProp zEnc
    have hCurTbl : meaning (Phrase.projectFirst (context := .list (RawObsTy items arity) :: IbisStateTy items arity :: SingleSortIbisCtx items arity)
          (.projectSecond (.var (.tail .head))))
        (Safe.projectFirst (Safe.projectSecond (Safe.var (.tail .head))))
        (b, ibisBuildState inp prev zEnc, inp) = (ibisBuildState inp prev zEnc).2.1 := by
      rw [Safe.Rules.projectFirst_apply _ _ (Safe.projectSecond (Safe.var _)),
        Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
      rfl
    have hStepFold := maskedStatFoldCode_apply (.tensor [arity] .nat) (.real .unitInterval)
      coinCell coinCell_absorbs
      (Phrase.projectFirst (.projectSecond (.var (.tail .head))))
      (rawBatchEntries (listToTensorCode items (.projectFirst (.var (.tail .head)))) (.var .head))
      (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
      (rawBatchEntries_safe (listToTensorCode_safe items (Safe.projectFirst (Safe.var _))) (Safe.var .head))
      (b, ibisBuildState inp prev zEnc, inp)
    have hStepSnd := maskedStatFoldCode_snd (.tensor [arity] .nat) coinCell
      (Phrase.projectFirst (.projectSecond (.var (.tail .head))))
      (rawBatchEntries (listToTensorCode items (.projectFirst (.var (.tail .head)))) (.var .head))
      (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
      (rawBatchEntries_safe (listToTensorCode_safe items (Safe.projectFirst (Safe.var _))) (Safe.var .head))
      (b, ibisBuildState inp prev zEnc, inp)
    have hPartEq : meaning (listToTensorCode items (.projectFirst (.var (.tail .head))))
        (listToTensorCode_safe items (Safe.projectFirst (Safe.var _)))
        (b, ibisBuildState inp prev zEnc, inp) =
        meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
          (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier) := by
      refine subst_at (listToTensorCode (context := [.list .nat]) items (.var .head))
        (listToTensorCode_safe items (Safe.var _))
        (fun {_} v => match v with | .head => .projectFirst (.var (.tail .head)))
        (fun {_} v => match v with | .head => Safe.projectFirst (Safe.var _))
        _ (b, ibisBuildState inp prev zEnc, inp) ((zEnc, ()) : (environment [.list .nat]).Carrier) fun {_} v => by
          cases v with
          | head =>
              change meaning (Phrase.projectFirst (context := .list (RawObsTy items arity) :: IbisStateTy items arity :: SingleSortIbisCtx items arity)
                  (.var (.tail .head)))
                (Safe.projectFirst (Safe.var (.tail .head))) (b, ibisBuildState inp prev zEnc, inp) = zEnc
              rw [Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply]
              exact hZ
          | tail v => nomatch v
    have hBatchEntries :
        FirstOrder.List.decode (meaning
          (rawBatchEntries (listToTensorCode items (.projectFirst (.var (.tail .head)))) (.var .head))
          (rawBatchEntries_safe (listToTensorCode_safe items (Safe.projectFirst (Safe.var _))) (Safe.var .head))
          (b, ibisBuildState inp prev zEnc, inp)) =
        mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
          (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier))
          (FirstOrder.List.decode (element := RawObsTy items arity) b) := by
      rw [rawBatchEntries_apply (listToTensorCode_safe items (Safe.projectFirst (Safe.var _))) (Safe.var .head),
        hPartEq, Safe.Values.var_apply]
      rfl
    have hBatchActive :
        activePairs (FirstOrder.List.decode (meaning
          (rawBatchEntries (listToTensorCode items (.projectFirst (.var (.tail .head)))) (.var .head))
          (rawBatchEntries_safe (listToTensorCode_safe items (Safe.projectFirst (Safe.var _))) (Safe.var .head))
          (b, ibisBuildState inp prev zEnc, inp))) =
        activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
          (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier))
          (FirstOrder.List.decode (element := RawObsTy items arity) b)) :=
      congrArg activePairs hBatchEntries
    have hOutUnpack :
        let out := meaning (@ibisStepVal items arity) ibisStepVal_safe (b, ibisBuildState inp prev zEnc, inp)
        out.1.1 = (ibisBuildState inp prev zEnc).1 ∧
        out.1.2.1 = meaning (.projectSecond (maskedStatFoldOps (.tensor [arity] .nat) coinEvidence coinUpdate
          (Phrase.projectFirst (.projectSecond (.var (.tail .head))))
          (rawBatchEntries (listToTensorCode items (.projectFirst (.var (.tail .head)))) (.var .head))))
          (Safe.projectSecond (maskedStatFoldCode_safe (.tensor [arity] .nat) coinCell
            (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
            (rawBatchEntries_safe (listToTensorCode_safe items (Safe.projectFirst (Safe.var _))) (Safe.var .head))))
          (b, ibisBuildState inp prev zEnc, inp) ∧
        out.1.2.2 = meaning (FirstOrder.Fold.append (.var .head) (.projectSecond (.projectSecond (.var (.tail .head)))))
          (Ch.Meaning.Fold.Laws.Fold.append_safe (Safe.var .head) (Safe.projectSecond (Safe.projectSecond (Safe.var _))))
          (b, ibisBuildState inp prev zEnc, inp) ∧
        out.2 = meaning (.projectFirst (maskedStatFoldOps (.tensor [arity] .nat) coinEvidence coinUpdate
          (Phrase.projectFirst (.projectSecond (.var (.tail .head))))
          (rawBatchEntries (listToTensorCode items (.projectFirst (.var (.tail .head)))) (.var .head))))
          (Safe.projectFirst (maskedStatFoldCode_safe (.tensor [arity] .nat) coinCell
            (Safe.projectFirst (Safe.projectSecond (Safe.var _)))
            (rawBatchEntries_safe (listToTensorCode_safe items (Safe.projectFirst (Safe.var _))) (Safe.var .head))))
          (b, ibisBuildState inp prev zEnc, inp) := by
      have hFoldSafe := maskedStatFoldCode_safe (context := .list (RawObsTy items arity) :: IbisStateTy items arity :: SingleSortIbisCtx items arity)
        (.tensor [arity] .nat) coinCell
        (Safe.projectFirst (Safe.projectSecond (Safe.var (.tail .head))))
        (rawBatchEntries_safe (listToTensorCode_safe items (Safe.projectFirst (Safe.var (.tail .head)))) (Safe.var .head))
      have hAppSafe := Ch.Meaning.Fold.Laws.Fold.append_safe
        (Safe.var (context := .list (RawObsTy items arity) :: IbisStateTy items arity :: SingleSortIbisCtx items arity) .head)
        (Safe.projectSecond (Safe.projectSecond (Safe.var (.tail .head))))
      have hStSafe : Safe (Phrase.pair (.projectFirst (.var (.tail .head)))
          (.pair (.projectSecond (maskedStatFoldOps (.tensor [arity] .nat) coinEvidence coinUpdate
            (.projectFirst (.projectSecond (.var (.tail .head))))
            (rawBatchEntries (listToTensorCode items (.projectFirst (.var (.tail .head)))) (.var .head))))
            (FirstOrder.Fold.append (.var .head) (.projectSecond (.projectSecond (.var (.tail .head)))))))
          Measure.Set.univ :=
        Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.pair (Safe.projectSecond hFoldSafe) hAppSafe)
      have hStepEq : meaning (@ibisStepVal items arity) ibisStepVal_safe (b, ibisBuildState inp prev zEnc, inp) =
          (meaning _ hStSafe (b, ibisBuildState inp prev zEnc, inp),
           meaning (.projectFirst _) (Safe.projectFirst hFoldSafe) (b, ibisBuildState inp prev zEnc, inp)) :=
        Safe.Rules.pair_apply _ _ ibisStepVal_safe hStSafe (Safe.projectFirst hFoldSafe) (b, ibisBuildState inp prev zEnc, inp)
      have hStEq : meaning _ hStSafe (b, ibisBuildState inp prev zEnc, inp) =
          ((ibisBuildState inp prev zEnc).1,
           (meaning (.projectSecond _) (Safe.projectSecond hFoldSafe) (b, ibisBuildState inp prev zEnc, inp),
            meaning _ hAppSafe (b, ibisBuildState inp prev zEnc, inp))) := by
        rw [Safe.Rules.pair_apply _ _ hStSafe (Safe.projectFirst (Safe.var _))
            (Safe.pair (Safe.projectSecond hFoldSafe) hAppSafe),
          Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply]
        exact Prod.ext rfl (Safe.Rules.pair_apply _ _ (Safe.pair (Safe.projectSecond hFoldSafe) hAppSafe)
          (Safe.projectSecond hFoldSafe) hAppSafe (b, ibisBuildState inp prev zEnc, inp))
      exact ⟨by rw [hStepEq, hStEq]; try rfl, by rw [hStepEq, hStEq]; try rfl,
        by rw [hStepEq, hStEq]; try rfl, by rw [hStepEq]; try rfl⟩
    obtain ⟨hOutZ, hOutTbl, hOutHist, hOutW⟩ := hOutUnpack
    refine ⟨hOutZ.trans hZ, ?_, ?_, ?_, ?_⟩
    · rw [hOutHist, Ch.Meaning.Fold.Laws.Fold.append_apply
          (Ch.Meaning.Fold.Laws.Fold.append_safe (Safe.var .head)
            (Safe.projectSecond (Safe.projectSecond (Safe.var (.tail .head)))))
          (Safe.var .head)
          (Safe.projectSecond (Safe.projectSecond (Safe.var (.tail .head))))
          (b, ibisBuildState inp prev zEnc, inp),
        Safe.Rules.projectSecond_apply _ _ (Safe.projectSecond (Safe.var _)),
        Safe.Rules.projectSecond_apply _ _ (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply]
      change FirstOrder.List.encode (element := RawObsTy items arity)
        (FirstOrder.List.decode b ++ FirstOrder.List.decode (ibisBuildState inp prev zEnc).2.2) = _
      rw [hH, FirstOrder.List.decode_encode, hFoldApp]
    · rw [hOutTbl, Safe.Rules.projectSecond_apply _ _ _]
      refine hStepSnd.trans ?_
      rw [hBatchEntries, hCurTbl, hTblExact, ← maskedStatFoldSnd_append]
      congr 1
      rw [hFoldApp]
      unfold mapRawObs
      rw [List.map_append]
    · rw [hOutW, Safe.Rules.projectFirst_apply _ _ _]
      have hW := hStepFold.1
      rw [hBatchActive, hCurTbl] at hW
      refine hW.trans ?_
      exact table_evidenceOver_congr (.tensor [arity] .nat) (.real .unitInterval) coinCell _ hTbl
    · intro k
      rw [hOutTbl, Safe.Rules.projectSecond_apply _ _ _]
      have hS := hStepFold.2 k
      rw [hBatchActive, hCurTbl] at hS
      refine hS.trans ?_
      have hRevApp : activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix (prev ++ [b]))) =
          activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier))
            (FirstOrder.List.decode (element := RawObsTy items arity) b)) ++
          activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix prev)) := by
        rw [hFoldApp]
        unfold mapRawObs activePairs
        rw [List.map_append, List.filter_append, List.map_append]
      have hRhsRev := coinTable_movesAt_reverse (.tensor [arity] .nat)
        (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
          (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix (prev ++ [b]))))
        (emptyTableStat (shape, shape)) k
      rw [← hRhsRev, hRevApp, List.reverse_append, movesAt_append]
      exact table_movesAt_congr (.tensor [arity] .nat) (.real .unitInterval) coinCell _
        (fun k' => (hTbl k').trans (coinTable_movesAt_reverse (.tensor [arity] .nat) _ _ k').symm) k
  refine ⟨?_, fun zEnc => by
    rw [hBuildStep zEnc]
    obtain ⟨h1, h2, h3, _, h5⟩ := hStepEval zEnc
    exact ⟨h1, h2, h3, h5⟩⟩
  unfold ibisTargetZ at ihLaw ⊢
  rw [← Inference.SMC.Population.Fold.reached_snoc, ihLaw, SFinite.bind_map, SFinite.map_bind,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun zEnc => ?_
  change SFinite.bind (meaning (ibisHistScoreRet items arity) ibisHistScoreRet_safe
      (zEnc, FirstOrder.List.encode (ibisFoldPrefix prev), value, inp)) _ =
    SFinite.map (ibisBuildState inp (prev ++ [b]))
      (meaning (ibisHistScoreRet items arity) ibisHistScoreRet_safe
        (zEnc, FirstOrder.List.encode (ibisFoldPrefix (prev ++ [b])), value, inp))
  rw [ibis_scoreRet_apply, ibis_scoreRet_apply,
    FirstOrder.List.decode_encode, FirstOrder.List.decode_encode,
    ← SFinite.scale_bind, SFinite.pure_bind, map_scale_pure']
  have hStepM :
      meaning (deterministicScoreStep (@ibisStepVal items arity))
        (deterministicScoreStep_safe ibisStepVal_safe) (b, ibisBuildState inp prev zEnc, inp) =
      SFinite.scale (space (IbisStateTy items arity))
        (ENNReal.finite (meaning (@ibisStepVal items arity) ibisStepVal_safe (b, ibisBuildState inp prev zEnc, inp)).2,
         SFinite.pure (space (IbisStateTy items arity)) (ibisBuildState inp (prev ++ [b]) zEnc)) := by
    rw [hBuildStep zEnc]
    change Laws.embed (Grade.join .sfin .prob) (space (IbisStateTy items arity))
      (meaning (Code.bind (.score (Phrase.projectSecond (@ibisStepVal items arity)))
        (.ret ((Phrase.projectFirst (@ibisStepVal items arity)).rename (Renaming.weaken .unit))))
        (Safe.bind (Safe.score (Safe.projectSecond ibisStepVal_safe))
          (Safe.ret (Safe.rename _ _ (Safe.projectFirst ibisStepVal_safe)))) (b, ibisBuildState inp prev zEnc, inp)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _
      (Safe.bind (Safe.score (Safe.projectSecond ibisStepVal_safe))
        (Safe.ret (Safe.rename _ _ (Safe.projectFirst ibisStepVal_safe))))
      (Safe.score (Safe.projectSecond ibisStepVal_safe))
      (Safe.ret (Safe.rename _ _ (Safe.projectFirst ibisStepVal_safe))) (b, ibisBuildState inp prev zEnc, inp),
      Safe.Rules.score_apply _ (Safe.score (Safe.projectSecond ibisStepVal_safe))
        (Safe.projectSecond ibisStepVal_safe) (b, ibisBuildState inp prev zEnc, inp),
      Space.Primitive.scoreValue_apply]
    change SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (SFinite.score _)) _ = _
    rw [SFinite.bind_map, SFinite.score_bind,
      Safe.Rules.projectSecond_apply _ _ ibisStepVal_safe]
    apply congrArg (SFinite.scale (space (IbisStateTy items arity)))
    refine Prod.ext rfl ?_
    change Laws.embed .prob (space (IbisStateTy items arity))
      (meaning (Code.ret (context := .unit :: .list (RawObsTy items arity) :: IbisStateTy items arity :: SingleSortIbisCtx items arity)
          ((Phrase.projectFirst (@ibisStepVal items arity)).rename (Renaming.weaken .unit)))
        (Safe.ret (Safe.rename _ _ (Safe.projectFirst ibisStepVal_safe))) ((), b, ibisBuildState inp prev zEnc, inp)) = _
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.rename _ _ (Safe.projectFirst ibisStepVal_safe)))
        (Safe.rename _ _ (Safe.projectFirst ibisStepVal_safe)),
      Space.Laws.embed_unit .prob,
      rename_at (Phrase.projectFirst (@ibisStepVal items arity)) (Safe.projectFirst ibisStepVal_safe)
        (Renaming.weaken .unit)
        (Safe.rename _ (Renaming.weaken .unit) (Safe.projectFirst ibisStepVal_safe))
        ((), b, ibisBuildState inp prev zEnc, inp) (b, ibisBuildState inp prev zEnc, inp) (fun _ => rfl),
      Safe.Rules.projectFirst_apply _ _ ibisStepVal_safe]
  change SFinite.scale _ (_, meaning (deterministicScoreStep _) _ (b, ibisBuildState inp prev zEnc, inp)) = _
  rw [hStepM, SFinite.scale_scale]
  obtain ⟨_, _, _, hWStep, _⟩ := hStepEval zEnc
  rw [hWStep]
  have hRevAct : activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
        (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix (prev ++ [b]))) =
      activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
        (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier))
        (FirstOrder.List.decode (element := RawObsTy items arity) b)) ++
      activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
        (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix prev)) := by
    rw [hFoldApp]
    unfold mapRawObs activePairs
    rw [List.map_append, List.filter_append, List.map_append]
  have hComb :
      (coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).evidenceOver
        (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
          (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier))
          (FirstOrder.List.decode (element := RawObsTy items arity) b)) ++
         activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
          (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix prev)))
        (emptyTableStat (shape, shape)) =
      ENNReal.mul
        ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).evidenceOver
          (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix prev)))
          (emptyTableStat (shape, shape)))
        ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).evidenceOver
          (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier))
            (FirstOrder.List.decode (element := RawObsTy items arity) b)))
          ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).movesAt
            (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
              (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix prev)))
            (emptyTableStat (shape, shape)))) := by
    rw [← evidenceOver_reverse (coinCell.table (.tensor [arity] .nat) (.real .unitInterval))
      (coinCell.table_absorbs (.tensor [arity] .nat) (.real .unitInterval) coinCell_absorbs),
      List.reverse_append, evidenceOver_append,
      evidenceOver_reverse (coinCell.table (.tensor [arity] .nat) (.real .unitInterval))
        (coinCell.table_absorbs (.tensor [arity] .nat) (.real .unitInterval) coinCell_absorbs)]
    congr 1
    refine (evidenceOver_reverse (coinCell.table (.tensor [arity] .nat) (.real .unitInterval))
      (coinCell.table_absorbs (.tensor [arity] .nat) (.real .unitInterval) coinCell_absorbs) _ _).trans ?_
    exact table_evidenceOver_congr (.tensor [arity] .nat) (.real .unitInterval) coinCell _
      (fun k => coinTable_movesAt_reverse (.tensor [arity] .nat) _ _ k)
  rw [hRevAct, hComb]

private theorem ibis_reached_graph {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier)
    (value : (space (.list (RawObsTy items arity))).Carrier)
    (bs : List (space (.list (RawObsTy items arity))).Carrier) :
    Inference.SMC.Population.Fold.reached (Safe.lift (@ibisInitCode_safe items arity))
        (deterministicScoreStep_safe (@ibisStepVal_safe items arity)) inp bs =
      SFinite.map (ibisBuildState inp bs) (ibisTargetZ inp value (FirstOrder.List.encode (ibisFoldPrefix bs))) ∧
    ∀ zEnc : (space (.list .nat)).Carrier,
      (ibisBuildState inp bs zEnc).1 = zEnc ∧
      (ibisBuildState inp bs zEnc).2.2 = FirstOrder.List.encode (ibisFoldPrefix bs) ∧
      (ibisBuildState inp bs zEnc).2.1 =
        maskedStatFoldSnd coinCell
          (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
            (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix bs))
          (FirstOrder.List.encode [], (inp.2.1, inp.2.1)) ∧
      ∀ k, tableCell (.tensor [arity] .nat) (liftStat (value := .real .unitInterval) (ibisBuildState inp bs zEnc).2.1) k =
        tableCell (.tensor [arity] .nat)
          ((coinCell.table (.tensor [arity] .nat) (.real .unitInterval)).movesAt
            (activePairs (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
              (listToTensorCode_safe items (Safe.var _)) ((zEnc, ()) : (environment [.list .nat]).Carrier)) (ibisFoldPrefix bs)))
            (emptyTableStat (inp.2.1, inp.2.1))) k := by
  induction bs using list_snoc_ind with
  | hNil => exact ibis_reached_nil inp value
  | hSnoc prev b ih => exact ibis_reached_snoc inp value prev b ih.1 ih.2

private theorem ibis_targetZ_post {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier)
    (value histEnc : (space (.list (RawObsTy items arity))).Carrier) :
    decodeListMeasure (ibisTargetZ inp value histEnc) =
      (pyPriorMeasure inp.2.2.1.val Dedekind.zero (crp_infinitePY inp.2.2.1.property) items).withDensity fun z =>
        ENNReal.finite (decodeLog (meaning (ibisHistLogLik items arity) ibisHistLogLik_safe
          (FirstOrder.List.encode (element := .nat) z, histEnc, value, inp))) := by
  apply Measure.ext
  intro set _
  unfold decodeListMeasure ibisTargetZ
  rw [Measure.map_apply _ _ _ trivial, SFinite.bind_val,
    Measure.bind_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable set trivial)]
  have hInt : ∀ zEnc,
      (SFinite.toKernel (Hom.comp (meaning (ibisHistScoreRet items arity) ibisHistScoreRet_safe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (histEnc, value, inp)))) zEnc)
        (Set.preimage (FirstOrder.List.decode (element := .nat)) set) =
        ENNReal.mul
          (ENNReal.finite (decodeLog (meaning (ibisHistLogLik items arity) ibisHistLogLik_safe (zEnc, histEnc, value, inp))))
          (if set (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero) := by
    intro zEnc
    change (Laws.embed (Grade.join .sfin .prob) (space (.list .nat))
      (meaning (ibisHistScoreRet items arity) ibisHistScoreRet_safe (zEnc, histEnc, value, inp))).val _ = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ ibisHistScoreRet_safe
        (Safe.score ibisHistEv_safe) (Safe.ret (Safe.var _)) _,
      Safe.Rules.score_apply _ (Safe.score ibisHistEv_safe) ibisHistEv_safe _, Space.Primitive.scoreValue_apply]
    change (SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (SFinite.score _)) _).val _ = _
    rw [SFinite.bind_map, SFinite.score_bind]
    have hF1 := (maskedStatFoldCode_apply (.tensor [arity] .nat) (.real .unitInterval)
      coinCell coinCell_absorbs (statEmpty (.pair (ibisHistShape items arity) (ibisHistShape items arity)))
      (rawBatchEntries (listToTensorCode items (.var .head)) (.var (.tail .head)))
      (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
      (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var _)) (Safe.var _))
      (zEnc, histEnc, value, inp)).1
    have hF2 := (maskedStatLogFoldCode_apply (.tensor [arity] .nat) (.real .unitInterval)
      coinCell coinCell_absorbs (statEmpty (.pair (ibisHistShape items arity) (ibisHistShape items arity)))
      (rawBatchEntries (listToTensorCode items (.var .head)) (.var (.tail .head)))
      (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
      (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var _)) (Safe.var _))
      (zEnc, histEnc, value, inp)).1
    have hFoldS := maskedStatFoldCode_safe (context := .list .nat :: IbisHistCtx items arity) (.tensor [arity] .nat) coinCell
      (Safe.pair Safe.listNil (Safe.pair (Safe.var (.tail (.tail (.tail (.tail .head))))) (Safe.var (.tail (.tail (.tail (.tail .head)))))))
      (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var .head)) (Safe.var (.tail .head)))
    have hLogFoldS := maskedStatLogFoldCode_safe (context := .list .nat :: IbisHistCtx items arity) (.tensor [arity] .nat) coinCell
      (Safe.pair Safe.listNil (Safe.pair (Safe.var (.tail (.tail (.tail (.tail .head))))) (Safe.var (.tail (.tail (.tail (.tail .head)))))))
      (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var .head)) (Safe.var (.tail .head)))
    have hW : ENNReal.finite (meaning (ibisHistEv items arity) ibisHistEv_safe (zEnc, histEnc, value, inp)) =
        ENNReal.finite (decodeLog (meaning (ibisHistLogLik items arity) ibisHistLogLik_safe (zEnc, histEnc, value, inp))) := by
      rw [Safe.Rules.projectFirst_apply _ ibisHistEv_safe hFoldS,
        Safe.Rules.projectFirst_apply _ ibisHistLogLik_safe hLogFoldS]
      exact hF1.trans hF2.symm
    rw [hW]
    have hRet : meaning (Code.ret (context := .unit :: .list .nat :: IbisHistCtx items arity) (.var (.tail .head))) (Safe.ret (Safe.var _))
        ((), zEnc, histEnc, value, inp) = Laws.unit .prob (space (.list .nat)) zEnc := by
      rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Safe.Values.var_apply]; rfl
    change (SFinite.scale _ (_, Laws.embed .prob (space (.list .nat)) (meaning (Code.ret (context := .unit :: .list .nat :: IbisHistCtx items arity) (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), zEnc, histEnc, value, inp)))).val _ = _
    rw [hRet, Space.Laws.embed_unit .prob, SFinite.scale_val, SFinite.pure_val,
      Measure.smul_apply_measurable _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable set trivial),
      Measure.dirac_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable set trivial)]
    rfl
  rw [lintegral_congr _ hInt]
  have hMap :
      lintegral (Laws.embed .prob (space (.list .nat))
          (meaning (ibisPriorCode items arity) ibisPriorCode_safe inp)).val
        (fun zEnc => ENNReal.mul
          (ENNReal.finite (decodeLog (meaning (ibisHistLogLik items arity) ibisHistLogLik_safe (zEnc, histEnc, value, inp))))
          (if set (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero)) =
      lintegral (decodeListMeasure (Laws.embed .prob (space (.list .nat))
          (meaning (ibisPriorCode items arity) ibisPriorCode_safe inp)))
        (fun z => ENNReal.mul
          (ENNReal.finite (decodeLog (meaning (ibisHistLogLik items arity) ibisHistLogLik_safe
            (FirstOrder.List.encode (element := .nat) z, histEnc, value, inp))))
          (if set z then ENNReal.one else ENNReal.zero)) := by
    unfold decodeListMeasure
    rw [lintegral_map _ (FirstOrder.List.decode (element := .nat))
      RePPL.Distributions.Stick.History.history_discrete_measurable
      (fun _ => Space.discrete_measurable _)]
    refine lintegral_congr _ fun zEnc => ?_
    rw [FirstOrder.List.encode_decode]
  rw [hMap, ibis_prior_enc inp, Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
  refine lintegral_congr _ fun z => by
    unfold ennrealIndicator ennrealPiecewise
    by_cases hMem : set z <;> simp [hMem, ENNReal.mul_one, ENNReal.mul_zero]

private theorem ibis_sweep_inv {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier)
    (value histEnc : (space (.list (RawObsTy items arity))).Carrier) :
    SFinite.bind (ibisTargetZ inp value histEnc)
      (sectionLaw (Hom.comp (Laws.embed .prob (space (.list .nat)))
        (meaning (ibisHistSweep items arity) ibisHistSweep_safe)) (histEnc, value, inp)) =
      ibisTargetZ inp value histEnc := by
  let ptX : Inference.Core.Law.QSpace.{0} := Space.terminal randomSource
  let ptEnc : Hom ptX (environment (IbisHistCtx items arity)) := Hom.constant _ _ (histEnc, value, inp)
  have hTargetCodeAt : meaning (ibisTargetCode items arity) ibisTargetCode_safe (ptEnc ()) =
      ibisTargetZ inp value histEnc := by
    change Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space (.list .nat))
      (meaning (ibisTargetCode items arity) ibisTargetCode_safe (histEnc, value, inp)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := Grade.join .sfin .prob)
        (.lift (ibisHistPriorCode items arity)) (ibisHistScoreRet items arity) ibisTargetCode_safe
        (Safe.lift ibisHistPriorCode_safe) ibisHistScoreRet_safe (histEnc, value, inp),
      meaning_lift (ibisHistPriorCode items arity) ibisHistPriorCode_safe (histEnc, value, inp)]
    unfold ibisTargetZ
    refine SFinite.bind_congr ?_ (fun _ => rfl)
    refine decodeListMeasure_injective ?_
    let rawObsFO : Ch.Syntax.FirstOrder (RawObsTy items arity) :=
      .product .bool (.product (.tensor [arity] (.index [items])) .bool)
    let envHist : Carrier.Space.FirstOrderContext (IbisHistCtx items arity) :=
      ⟨.list rawObsFO, ⟨.list rawObsFO, ⟨.list (.list rawObsFO), ⟨.real .positive, ⟨.real .positive, True.intro⟩⟩⟩⟩⟩
    have hLH := crpPriorCode_decodeListMeasure envHist
      (θ := ibisHistθAll items arity) (d := ibisHistDZero items arity)
      (items := rangePositionsCode items) (unary_pure' _ (var_pure' _ realPos_total)) rfl
      (rangePositionsCode_pure items)
      (fun i => crp_widen_infinitePY (.tail (.tail (.tail (.tail .head)))) i) (histEnc, value, inp)
    rw [rangePositionsCode_apply, List.length_range] at hLH
    have hθE : (meaning (ibisHistθAll items arity)
        (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) (histEnc, value, inp)).val = inp.2.2.1.val :=
      widen_var_val (.tail (.tail (.tail (.tail .head)))) (histEnc, value, inp)
    have hdE : (meaning (ibisHistDZero items arity) (Safe.of_pure rfl _) (histEnc, value, inp)).val = Dedekind.zero :=
      lit_zero_all_val (context := IbisHistCtx items arity) (histEnc, value, inp)
    simp only [hθE, hdE] at hLH
    exact hLH.trans (ibis_prior_enc inp).symm
  let ans := crpSweep (encode := ptEnc) (ibisTargetCode_safe (items := items) (arity := arity))
    (rangePositionsCode items) (Safe.of_pure (rangePositionsCode_pure items) _)
    (ibisHistθAll items arity) (ibisHistDZero items arity)
    (unary_pure' _ (var_pure' _ realPos_total)) rfl (ibisHistLogLik items arity) ibisHistLogLik_safe
    (fun _ => items)
    (fun _ => crp_widen_infinitePY (.tail (.tail (.tail (.tail .head)))) (ptEnc ()))
    (fun u => by
      cases u
      change decodeListMeasure (meaning (ibisTargetCode items arity) ibisTargetCode_safe (ptEnc ())) = _
      rw [hTargetCodeAt]
      have hθE : (meaning (ibisHistθAll items arity)
          (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) (ptEnc ())).val = inp.2.2.1.val :=
        widen_var_val (.tail (.tail (.tail (.tail .head)))) (ptEnc ())
      have hdE : (meaning (ibisHistDZero items arity) (Safe.of_pure rfl _) (ptEnc ())).val = Dedekind.zero :=
        lit_zero_all_val (ptEnc ())
      have hPC :
          pyPriorMeasure (meaning (ibisHistθAll items arity)
              (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) (ptEnc ())).val
            (meaning (ibisHistDZero items arity) (Safe.of_pure rfl _) (ptEnc ())).val
            (crp_widen_infinitePY (.tail (.tail (.tail (.tail .head)))) (ptEnc ())) items =
          pyPriorMeasure inp.2.2.1.val Dedekind.zero (crp_infinitePY inp.2.2.1.property) items := by
        simp only [hθE, hdE]
      rw [hPC]
      exact ibis_targetZ_post inp value histEnc)
  have hSat := ans.satisfaction ()
  obtain ⟨_, hEq⟩ := ans.realization
  rw [hEq, ans.target_of (Inference.Core.Law.lawDenotation (ibisTargetCode items arity) ibisTargetCode_safe)] at hSat
  change SFinite.bind (meaning (ibisTargetCode items arity) ibisTargetCode_safe (ptEnc ()))
    (sectionLaw (Hom.comp (Laws.embed .prob (space (.list .nat)))
      (meaning (ibisHistSweep items arity) ibisHistSweep_safe)) (histEnc, value, inp)) =
    meaning (ibisTargetCode items arity) ibisTargetCode_safe (ptEnc ()) at hSat
  rw [hTargetCodeAt] at hSat
  exact hSat

theorem ibis_refresh_inv {items arity : Nat}
    (inp : (environment (SingleSortIbisCtx items arity)).Carrier)
    (visited : List (space (.list (RawObsTy items arity))).Carrier)
    (value : (space (.list (RawObsTy items arity))).Carrier) :
    Ch.Meaning.Square.Carries.Invariant
      (Inference.SMC.Population.Fold.reached (Safe.lift (@ibisInitCode_safe items arity))
        (deterministicScoreStep_safe (@ibisStepVal_safe items arity)) inp (visited ++ [value]))
      (sectionLaw (Hom.comp (Laws.embed .prob (space (IbisStateTy items arity)))
        (meaning (@ibisRefreshCode items arity) ibisRefreshCode_safe)) (value, inp)) := by
  obtain ⟨hGraphLaw, hGraphProps⟩ := ibis_reached_graph inp value (visited ++ [value])
  let histList := ibisFoldPrefix (visited ++ [value])
  let histEnc := FirstOrder.List.encode (element := RawObsTy items arity) histList
  let rebGraph : Hom (space (.list .nat)) (space (IbisStateTy items arity)) :=
    Space.pair (Hom.identity (space (.list .nat)))
      (Space.pair
        (Hom.comp (meaning (ibisHistRebuild items arity) ibisHistRebuild_safe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (histEnc, value, inp))))
        (Hom.constant _ _ histEnc))
  have hRefreshAct : ∀ zEnc,
      sectionLaw (Hom.comp (Laws.embed .prob (space (IbisStateTy items arity)))
        (meaning (@ibisRefreshCode items arity) ibisRefreshCode_safe)) (value, inp)
        (ibisBuildState inp (visited ++ [value]) zEnc) =
      SFinite.map rebGraph
        (sectionLaw (Hom.comp (Laws.embed .prob (space (.list .nat)))
          (meaning (ibisHistSweep items arity) ibisHistSweep_safe)) (histEnc, value, inp) zEnc) := by
    intro zEnc
    obtain ⟨hZ, hH, _, _⟩ := hGraphProps zEnc
    have hSubSweepSafe := Safe.subst _ (@ibisExtractSubst items arity) ibisExtractSubst_safe
      (ibisHistSweep_safe (items := items) (arity := arity))
    have hRetRebSafe : Safe (Code.ret (context := .list .nat :: IbisStateTy items arity :: .list (RawObsTy items arity) :: SingleSortIbisCtx items arity)
        (.pair (.var .head) (.pair ((ibisHistRebuild items arity).subst (@ibisRebuildSubst items arity))
          (.projectSecond (.projectSecond (.var (.tail .head))))))) Measure.Set.univ :=
      Safe.ret (Safe.pair (Safe.var _)
        (Safe.pair (Safe.subst _ (@ibisRebuildSubst items arity) ibisRebuildSubst_safe ibisHistRebuild_safe)
          (Safe.projectSecond (Safe.projectSecond (Safe.var _)))))
    change Laws.embed (Grade.join .prob .prob) (space (IbisStateTy items arity))
      (meaning (Code.bind ((ibisHistSweep items arity).subst (@ibisExtractSubst items arity)) _)
        (Safe.bind hSubSweepSafe hRetRebSafe)
        (ibisBuildState inp (visited ++ [value]) zEnc, value, inp)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) _ _
      (Safe.bind hSubSweepSafe hRetRebSafe) hSubSweepSafe hRetRebSafe _]
    have hSub1 : meaning ((ibisHistSweep items arity).subst (@ibisExtractSubst items arity)) hSubSweepSafe
        (ibisBuildState inp (visited ++ [value]) zEnc, value, inp) =
        meaning (ibisHistSweep items arity) ibisHistSweep_safe (zEnc, histEnc, value, inp) := by
      refine subst_at (ibisHistSweep items arity) ibisHistSweep_safe (@ibisExtractSubst items arity) ibisExtractSubst_safe hSubSweepSafe
        (ibisBuildState inp (visited ++ [value]) zEnc, value, inp) (zEnc, histEnc, value, inp) fun {_} v => ?_
      cases v with
      | head =>
          change meaning (Phrase.projectFirst (context := IbisStateTy items arity :: .list (RawObsTy items arity) :: SingleSortIbisCtx items arity) (.var .head))
            (Safe.projectFirst (Safe.var .head)) (ibisBuildState inp (visited ++ [value]) zEnc, value, inp) = zEnc
          rw [Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply]
          exact hZ
      | tail v =>
          cases v with
          | head =>
              change meaning (Phrase.projectSecond (context := IbisStateTy items arity :: .list (RawObsTy items arity) :: SingleSortIbisCtx items arity)
                  (.projectSecond (.var .head)))
                (Safe.projectSecond (Safe.projectSecond (Safe.var .head)))
                (ibisBuildState inp (visited ++ [value]) zEnc, value, inp) = histEnc
              rw [Safe.Rules.projectSecond_apply _ _ (Safe.projectSecond (Safe.var _)),
                Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
              exact hH
          | tail w => exact Safe.Values.var_apply (.tail w) _ _
    rw [hSub1]
    have hCont :
        Hom.comp (Laws.embed .prob (space (IbisStateTy items arity)))
          (Hom.comp (meaning _ hRetRebSafe)
            (Space.pair (Hom.identity _)
              (Hom.constant _ _ (ibisBuildState inp (visited ++ [value]) zEnc, value, inp)))) =
        Hom.comp (SFinite.unit (space (IbisStateTy items arity))) rebGraph := by
      refine Hom.ext fun z' => ?_
      change Laws.embed .prob (space (IbisStateTy items arity)) (meaning _ hRetRebSafe
        (z', ibisBuildState inp (visited ++ [value]) zEnc, value, inp)) = _
      rw [Safe.Rules.ret_everywhere_of _ hRetRebSafe
          (Safe.pair (Safe.var _)
            (Safe.pair (Safe.subst _ (@ibisRebuildSubst items arity) ibisRebuildSubst_safe ibisHistRebuild_safe)
              (Safe.projectSecond (Safe.projectSecond (Safe.var _))))),
        Space.Laws.embed_unit .prob,
        Safe.Rules.pair_apply _ _ _ (Safe.var _)
          (Safe.pair (Safe.subst _ (@ibisRebuildSubst items arity) ibisRebuildSubst_safe ibisHistRebuild_safe)
            (Safe.projectSecond (Safe.projectSecond (Safe.var _)))),
        Safe.Rules.pair_apply _ _ _ (Safe.subst _ (@ibisRebuildSubst items arity) ibisRebuildSubst_safe ibisHistRebuild_safe)
          (Safe.projectSecond (Safe.projectSecond (Safe.var _))),
        Safe.Values.var_apply,
        Safe.Rules.projectSecond_apply _ _ (Safe.projectSecond (Safe.var _)),
        Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
      have hSub2 : meaning ((ibisHistRebuild items arity).subst (@ibisRebuildSubst items arity))
          (Safe.subst _ (@ibisRebuildSubst items arity) ibisRebuildSubst_safe ibisHistRebuild_safe)
          (z', ibisBuildState inp (visited ++ [value]) zEnc, value, inp) =
          meaning (ibisHistRebuild items arity) ibisHistRebuild_safe (z', histEnc, value, inp) := by
        refine subst_at (ibisHistRebuild items arity) ibisHistRebuild_safe (@ibisRebuildSubst items arity) ibisRebuildSubst_safe _
          (z', ibisBuildState inp (visited ++ [value]) zEnc, value, inp) (z', histEnc, value, inp) fun {_} v => ?_
        cases v with
        | head => exact Safe.Values.var_apply .head _ _
        | tail v =>
            cases v with
            | head =>
                change meaning (Phrase.projectSecond (context := .list .nat :: IbisStateTy items arity :: .list (RawObsTy items arity) :: SingleSortIbisCtx items arity)
                    (.projectSecond (.var (.tail .head))))
                  (Safe.projectSecond (Safe.projectSecond (Safe.var (.tail .head))))
                  (z', ibisBuildState inp (visited ++ [value]) zEnc, value, inp) = histEnc
                rw [Safe.Rules.projectSecond_apply _ _ (Safe.projectSecond (Safe.var _)),
                  Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
                exact hH
            | tail w => exact Safe.Values.var_apply (.tail (.tail w)) _ _
      change SFinite.pure (space (IbisStateTy items arity))
        (z', meaning ((ibisHistRebuild items arity).subst (@ibisRebuildSubst items arity)) _ _, (ibisBuildState inp (visited ++ [value]) zEnc).2.2) = _
      rw [hH, hSub2]
      rfl
    rw [hCont]
    exact (SFinite.bind_map _ _ _).symm.trans (SFinite.bind_unit _)
  have hBuildEqReb : ibisBuildState inp (visited ++ [value]) = rebGraph := by
    refine Hom.ext fun zEnc => ?_
    obtain ⟨hZ, hH, hTblExact, _⟩ := hGraphProps zEnc
    apply Prod.ext hZ
    apply Prod.ext _ hH
    change (ibisBuildState inp (visited ++ [value]) zEnc).2.1 =
      meaning (ibisHistRebuild items arity) ibisHistRebuild_safe (zEnc, histEnc, value, inp)
    rw [hTblExact]
    have hSndReb := maskedStatFoldCode_snd (.tensor [arity] .nat) coinCell
      (statEmpty (.pair (ibisHistShape items arity) (ibisHistShape items arity)))
      (rawBatchEntries (listToTensorCode items (.var .head)) (.var (.tail .head)))
      (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
      (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var .head)) (Safe.var (.tail .head)))
      (zEnc, histEnc, value, inp)
    have hPEq : meaning (listToTensorCode (context := .list .nat :: IbisHistCtx items arity) items (.var .head))
        (listToTensorCode_safe items (Safe.var .head)) ((zEnc, histEnc, value, inp) : (environment (.list .nat :: IbisHistCtx items arity)).Carrier) =
        meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
          (listToTensorCode_safe items (Safe.var .head)) ((zEnc, ()) : (environment [.list .nat]).Carrier) := by
      refine subst_at (listToTensorCode (context := [.list .nat]) items (.var .head))
        (listToTensorCode_safe items (Safe.var .head))
        (fun {_} v => match v with | .head => .var .head)
        (fun {_} v => match v with | .head => Safe.var .head) _ _ _ fun {_} v => by
          cases v with
          | head => exact Safe.Values.var_apply .head _ _
          | tail v => nomatch v
    rw [rawBatchEntries_apply (listToTensorCode_safe items (Safe.var .head)) (Safe.var (.tail .head)),
      hPEq, Safe.Values.var_apply,
      Safe.Rules.pair_apply _ _ _ Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)),
      Safe.Rules.listNil_apply, Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Values.var_apply] at hSndReb
    change (meaning (maskedStatFoldCode (.tensor [arity] .nat) coinCell
          (statEmpty (.pair (ibisHistShape items arity) (ibisHistShape items arity)))
          (rawBatchEntries (listToTensorCode items (.var .head)) (.var (.tail .head))))
          (maskedStatFoldCode_safe (.tensor [arity] .nat) coinCell
            (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
            (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var .head)) (Safe.var (.tail .head))))
        (zEnc, histEnc, value, inp)).2 =
      maskedStatFoldSnd coinCell
        (mapRawObs (meaning (listToTensorCode (context := [.list .nat]) items (.var .head))
          (listToTensorCode_safe items (Safe.var .head)) ((zEnc, ()) : (environment [.list .nat]).Carrier))
          (FirstOrder.List.decode (element := RawObsTy items arity) (FirstOrder.List.encode histList)))
        (FirstOrder.List.encode [], (inp.2.1, inp.2.1)) at hSndReb
    rw [FirstOrder.List.decode_encode] at hSndReb
    change _ = meaning (Phrase.projectSecond _) ibisHistRebuild_safe (zEnc, histEnc, value, inp)
    rw [Safe.Rules.projectSecond_apply _ ibisHistRebuild_safe
      (maskedStatFoldCode_safe (.tensor [arity] .nat) coinCell
        (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
        (rawBatchEntries_safe (listToTensorCode_safe items (Safe.var .head)) (Safe.var (.tail .head))))]
    exact hSndReb.symm
  unfold Ch.Meaning.Square.Carries.Invariant Ch.Meaning.Square.Carries.Carries
  rw [hGraphLaw, SFinite.bind_map]
  have hComp : Hom.comp
      (sectionLaw (Hom.comp (Laws.embed .prob (space (IbisStateTy items arity)))
        (meaning (@ibisRefreshCode items arity) ibisRefreshCode_safe)) (value, inp))
      (ibisBuildState inp (visited ++ [value])) =
    Hom.comp (SFinite.map rebGraph)
      (sectionLaw (Hom.comp (Laws.embed .prob (space (.list .nat)))
        (meaning (ibisHistSweep items arity) ibisHistSweep_safe)) (histEnc, value, inp)) :=
    Hom.ext fun zEnc => hRefreshAct zEnc
  rw [hComp, ← SFinite.map_bind, ibis_sweep_inv inp value histEnc, hBuildEqReb]

/-- Checked sequential collapsed IBIS (`WeightedSampler`) with adaptive ESS resampling
and collapsed CRP Gibbs rejuvenation for single-sort IRM (`IRM2006`). -/
@[macro_inline, trust_claim] def singleSortIbis {items arity particleCount : Nat}
    [NeZero particleCount]
    {X : Inference.Core.Law.QSpace.{0}}
    {encode : Hom X (environment (SingleSortIbisCtx items arity))}
    (threshold : Discrete.NNRat) :
    Inference.Core.Law.LawAnswer (weightedPopulationAt encode (IbisStateTy items arity) particleCount)
      (@canonSingleSortIbisModel items arity) :=
  batchIbisRefreshedAt threshold (@ibisInitCode items arity) ibisInitCode_safe
    (@ibisStepVal items arity) ibisStepVal_safe (ch% batches ⊢ batches) (Safe.var _)
    (@ibisRefreshCode items arity) ibisRefreshCode_safe fun x visited value _ _ =>
      ibis_refresh_inv (encode x) visited value

end CanonicalSingleSort

section BipartiteIRM

/-- Context for 2-sort bipartite IRM inference over `items₁` sort-0 and `items₂` sort-1 entities. -/
abbrev BipartiteCtx (items₁ items₂ count : Nat) : Ctx :=
  [.tensor [count] .bool, .tensor [count] .bool,
   .tensor [count] (.product (.index [items₁]) (.index [items₂])),
   .real .positive, .real .positive, .real .positive]

abbrev BipartiteEntryTy : Ty :=
  .product .bool (.product (.product .nat .nat) .bool)

/-- Collect masked `((z₁[i], z₂[j]), value)` entries for a 2-sort bipartite relation. -/
@[reducible] def bipartiteEntries {context : Ctx} {items₁ items₂ count : Nat}
    (z₁ : Val context (.list .nat))
    (z₂ : Val context (.list .nat))
    (pairs : Val context (.tensor [count] (.product (.index [items₁]) (.index [items₂]))))
    (values : Val context (.tensor [count] .bool))
    (mask : Val context (.tensor [count] .bool)) :
    Val context (.list BipartiteEntryTy) :=
  let left := listToTensorCode items₁ z₁
  let right := listToTensorCode items₂ z₂
  ch% (range count).map fun row =>
    (mask[row], (left[pairs[row].1], right[pairs[row].2]), values[row])

theorem bipartiteEntries_safe {context : Ctx} {items₁ items₂ count : Nat}
    {z₁ z₂ : Val context (.list .nat)}
    {pairs : Val context (.tensor [count] (.product (.index [items₁]) (.index [items₂])))}
    {values mask : Val context (.tensor [count] .bool)}
    (h₁ : Safe z₁ Measure.Set.univ) (h₂ : Safe z₂ Measure.Set.univ)
    (hp : Safe pairs Measure.Set.univ) (hv : Safe values Measure.Set.univ)
    (hm : Safe mask Measure.Set.univ) :
    Safe (bipartiteEntries z₁ z₂ pairs values mask) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.listCons
      (Safe.pair (Safe.tensorIndex (Safe.rename _ _ hm) (Safe.var _))
        (Safe.pair
          (Safe.pair
            (Safe.tensorIndex (Safe.rename _ _ (listToTensorCode_safe items₁ h₁))
              (Safe.projectFirst (Safe.tensorIndex (Safe.rename _ _ hp) (Safe.var _))))
            (Safe.tensorIndex (Safe.rename _ _ (listToTensorCode_safe items₂ h₂))
              (Safe.projectSecond (Safe.tensorIndex (Safe.rename _ _ hp) (Safe.var _)))))
          (Safe.tensorIndex (Safe.rename _ _ hv) (Safe.var _))))
      (Safe.var _))))
    Safe.listNil (Safe.nullary _)

/-- Collapsed 2-sort bipartite IRM target model over `(z₁, z₂) : List ℕ × List ℕ`. -/
def canonBipartiteModel {items₁ items₂ count : Nat} :
    Code (BipartiteCtx items₁ items₂ count) .sfin (.product (.list .nat) (.list .nat)) :=
  ch% leftConcentration, rightConcentration, shape, pairs, values, mask ⊢ do
    let left ← lift (crpPriorCode (toReal leftConcentration) 0 (rangePositionsCode items₁))
    let right ← lift (crpPriorCode (toReal rightConcentration) 0 (rangePositionsCode items₂))
    score (blockStats (.product .nat .nat) shape
      (bipartiteEntries left right pairs values mask)).1
    return (left, right)

@[trust_claim] theorem canonBipartiteModel_safe {items₁ items₂ count : Nat} :
    Safe (@canonBipartiteModel items₁ items₂ count) Measure.Set.univ :=
  Safe.bind (Safe.lift (crpPriorCode_safe (unary_pure' _ (var_pure' _ rfl)) rfl
      (Safe.of_pure (rangePositionsCode_pure items₁) _)))
    (Safe.bind (Safe.lift (crpPriorCode_safe (unary_pure' _ (var_pure' _ rfl)) rfl
        (Safe.of_pure (rangePositionsCode_pure items₂) _)))
      (Safe.bind (Safe.score (Safe.projectFirst (maskedStatFoldCode_safe (.product .nat .nat) coinCell
          (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
          (bipartiteEntries_safe (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _)))))
        (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))

abbrev BipartiteCondCtx (items₁ items₂ count : Nat) : Ctx :=
  .list .nat :: BipartiteCtx items₁ items₂ count

abbrev bipθ₁W (items₁ items₂ count : Nat) :
    Val (BipartiteCondCtx items₁ items₂ count) (.real .all) :=
  ch% leftConcentration, _, _, _, _, _, _ ⊢ toReal leftConcentration

abbrev bipθ₂W (items₁ items₂ count : Nat) :
    Val (BipartiteCondCtx items₁ items₂ count) (.real .all) :=
  ch% rightConcentration, _, _, _, _, _ ⊢ toReal rightConcentration

abbrev bipDZeroW (items₁ items₂ count : Nat) :
    Val (BipartiteCondCtx items₁ items₂ count) (.real .all) := ch% 0

abbrev bipShapeW (items₁ items₂ count : Nat) :
    Val (.list .nat :: BipartiteCondCtx items₁ items₂ count) (.real .positive) :=
  ch% shape, _, _, _, _, _ ⊢ shape

abbrev bipEv1 (items₁ items₂ count : Nat) :
    Val (.list .nat :: BipartiteCondCtx items₁ items₂ count) (.real .nonneg) :=
  ch% shape, pairs, values, mask, right, left ⊢
    (blockStats (.product .nat .nat) shape (bipartiteEntries left right pairs values mask)).1

abbrev bipLogLik1 (items₁ items₂ count : Nat) :
    Val (.list .nat :: BipartiteCondCtx items₁ items₂ count) LogWeight :=
  ch% shape, pairs, values, mask, right, left ⊢
    blockLogLik (.product .nat .nat) shape (bipartiteEntries left right pairs values mask)

abbrev bipEv2 (items₁ items₂ count : Nat) :
    Val (.list .nat :: BipartiteCondCtx items₁ items₂ count) (.real .nonneg) :=
  ch% shape, pairs, values, mask, left, right ⊢
    (blockStats (.product .nat .nat) shape (bipartiteEntries left right pairs values mask)).1

abbrev bipLogLik2 (items₁ items₂ count : Nat) :
    Val (.list .nat :: BipartiteCondCtx items₁ items₂ count) LogWeight :=
  ch% shape, pairs, values, mask, left, right ⊢
    blockLogLik (.product .nat .nat) shape (bipartiteEntries left right pairs values mask)

theorem bipEv1_safe {items₁ items₂ count : Nat} :
    Safe (bipEv1 items₁ items₂ count) Measure.Set.univ :=
  Safe.projectFirst (maskedStatFoldCode_safe (.product .nat .nat) coinCell
    (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
    (bipartiteEntries_safe (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _)))

theorem bipLogLik1_safe {items₁ items₂ count : Nat} :
    Safe (bipLogLik1 items₁ items₂ count) Measure.Set.univ :=
  Safe.projectFirst (maskedStatLogFoldCode_safe (.product .nat .nat) coinCell
    (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
    (bipartiteEntries_safe (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _)))

theorem bipEv2_safe {items₁ items₂ count : Nat} :
    Safe (bipEv2 items₁ items₂ count) Measure.Set.univ :=
  Safe.projectFirst (maskedStatFoldCode_safe (.product .nat .nat) coinCell
    (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
    (bipartiteEntries_safe (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _)))

theorem bipLogLik2_safe {items₁ items₂ count : Nat} :
    Safe (bipLogLik2 items₁ items₂ count) Measure.Set.univ :=
  Safe.projectFirst (maskedStatLogFoldCode_safe (.product .nat .nat) coinCell
    (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
    (bipartiteEntries_safe (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _)))

abbrev bipPrior1 (items₁ items₂ count : Nat) :
    Code (BipartiteCtx items₁ items₂ count) .prob (.list .nat) :=
  ch% leftConcentration, _, _, _, _, _ ⊢
    crpPriorCode (toReal leftConcentration) 0 (rangePositionsCode items₁)

abbrev bipPrior2 (items₁ items₂ count : Nat) :
    Code (BipartiteCtx items₁ items₂ count) .prob (.list .nat) :=
  ch% rightConcentration, _, _, _, _ ⊢
    crpPriorCode (toReal rightConcentration) 0 (rangePositionsCode items₂)

theorem bipPrior1_safe {items₁ items₂ count : Nat} :
    Safe (bipPrior1 items₁ items₂ count) Measure.Set.univ :=
  crpPriorCode_safe (unary_pure' _ (var_pure' _ realPos_total)) rfl
    (Safe.of_pure (rangePositionsCode_pure items₁) _)

theorem bipPrior2_safe {items₁ items₂ count : Nat} :
    Safe (bipPrior2 items₁ items₂ count) Measure.Set.univ :=
  crpPriorCode_safe (unary_pure' _ (var_pure' _ realPos_total)) rfl
    (Safe.of_pure (rangePositionsCode_pure items₂) _)

abbrev bipPrior1W (items₁ items₂ count : Nat) :
    Code (BipartiteCondCtx items₁ items₂ count) .prob (.list .nat) :=
  crpPriorCode (bipθ₁W items₁ items₂ count) (bipDZeroW items₁ items₂ count) (rangePositionsCode items₁)

abbrev bipPrior2W (items₁ items₂ count : Nat) :
    Code (BipartiteCondCtx items₁ items₂ count) .prob (.list .nat) :=
  crpPriorCode (bipθ₂W items₁ items₂ count) (bipDZeroW items₁ items₂ count) (rangePositionsCode items₂)

theorem bipPrior1W_safe {items₁ items₂ count : Nat} :
    Safe (bipPrior1W items₁ items₂ count) Measure.Set.univ :=
  crpPriorCode_safe (unary_pure' _ (var_pure' _ realPos_total)) rfl
    (Safe.of_pure (rangePositionsCode_pure items₁) _)

theorem bipPrior2W_safe {items₁ items₂ count : Nat} :
    Safe (bipPrior2W items₁ items₂ count) Measure.Set.univ :=
  crpPriorCode_safe (unary_pure' _ (var_pure' _ realPos_total)) rfl
    (Safe.of_pure (rangePositionsCode_pure items₂) _)

abbrev bipCondTarget1 (items₁ items₂ count : Nat) :
    Code (BipartiteCondCtx items₁ items₂ count) .sfin (.list .nat) :=
  ch% do
    let labels ← lift (bipPrior1W items₁ items₂ count)
    score (bipEv1 items₁ items₂ count)
    return labels

abbrev bipCondTarget2 (items₁ items₂ count : Nat) :
    Code (BipartiteCondCtx items₁ items₂ count) .sfin (.list .nat) :=
  ch% do
    let labels ← lift (bipPrior2W items₁ items₂ count)
    score (bipEv2 items₁ items₂ count)
    return labels

theorem bipCondTarget1_safe {items₁ items₂ count : Nat} :
    Safe (bipCondTarget1 items₁ items₂ count) Measure.Set.univ :=
  Safe.bind (Safe.lift bipPrior1W_safe) (Safe.bind (Safe.score bipEv1_safe) (Safe.ret (Safe.var _)))

theorem bipCondTarget2_safe {items₁ items₂ count : Nat} :
    Safe (bipCondTarget2 items₁ items₂ count) Measure.Set.univ :=
  Safe.bind (Safe.lift bipPrior2W_safe) (Safe.bind (Safe.score bipEv2_safe) (Safe.ret (Safe.var _)))

theorem bipCondTarget1_post {items₁ items₂ count : Nat}
    (cInp : (environment (BipartiteCondCtx items₁ items₂ count)).Carrier) :
    decodeListMeasure (meaning (bipCondTarget1 items₁ items₂ count) bipCondTarget1_safe cInp) =
      (pyPriorMeasure
        (meaning (bipθ₁W items₁ items₂ count) (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) cInp).val
        (meaning (bipDZeroW items₁ items₂ count) (Safe.of_pure rfl _) cInp).val
        (crp_widen_infinitePY (.tail (.tail (.tail (.tail (.tail (.tail .head)))))) cInp) items₁).withDensity
        fun z => ENNReal.finite (decodeLog (meaning (bipLogLik1 items₁ items₂ count) bipLogLik1_safe
          (FirstOrder.List.encode (element := .nat) z, cInp))) := by
  have hEnv1 : Carrier.Space.FirstOrderContext (BipartiteCondCtx items₁ items₂ count) :=
    ⟨.list .nat, ⟨.tensor [count] .bool, ⟨.tensor [count] .bool,
      ⟨.tensor [count] (.product (.index [items₁]) (.index [items₂])),
        ⟨.real .positive, ⟨.real .positive, ⟨.real .positive, True.intro⟩⟩⟩⟩⟩⟩⟩
  have hPrior := crpPriorCode_decodeListMeasure hEnv1 (θ := bipθ₁W items₁ items₂ count)
    (d := bipDZeroW items₁ items₂ count) (items := rangePositionsCode items₁)
    (unary_pure' _ (var_pure' _ realPos_total)) rfl (rangePositionsCode_pure items₁)
    (fun i => crp_widen_infinitePY (.tail (.tail (.tail (.tail (.tail (.tail .head)))))) i) cInp
  rw [rangePositionsCode_apply, List.length_range] at hPrior
  apply Measure.ext
  intro s _
  unfold decodeListMeasure
  have hTailSafe : Safe (Code.bind (.score (bipEv1 items₁ items₂ count)) (.ret (.var (.tail .head)))) Measure.Set.univ :=
    Safe.bind (Safe.score bipEv1_safe) (Safe.ret (Safe.var _))
  have hCond1Eq : meaning (bipCondTarget1 items₁ items₂ count) bipCondTarget1_safe cInp =
      Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space (.list .nat))
        (meaning (Code.bind (.lift (bipPrior1W items₁ items₂ count))
          (Code.bind (.score (bipEv1 items₁ items₂ count)) (.ret (.var (.tail .head)))))
          (Safe.bind (Safe.lift bipPrior1W_safe) hTailSafe) cInp) := rfl
  rw [Measure.map_apply _ _ _ trivial, hCond1Eq,
    Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := Grade.join .sfin .prob)
      (.lift (bipPrior1W items₁ items₂ count)) _ _ (Safe.lift bipPrior1W_safe) hTailSafe cInp,
    meaning_lift (bipPrior1W items₁ items₂ count) bipPrior1W_safe cInp]
  change (SFinite.bind (Laws.embed .prob (space (.list .nat))
    (meaning (bipPrior1W items₁ items₂ count) bipPrior1W_safe cInp)) _).val _ = _
  rw [SFinite.bind_val,
    Measure.bind_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable s trivial)]
  have hInt : ∀ zEnc,
      (SFinite.toKernel (Hom.comp (Laws.embed (Grade.join .sfin .prob) (space (.list .nat)))
        (Hom.comp (meaning (Code.bind (.score (bipEv1 items₁ items₂ count)) (.ret (.var (.tail .head)))) hTailSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ cInp)))) zEnc)
        (Set.preimage (FirstOrder.List.decode (element := .nat)) s) =
        ENNReal.mul (ENNReal.finite (decodeLog (meaning (bipLogLik1 items₁ items₂ count) bipLogLik1_safe (zEnc, cInp))))
          (if s (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero) := by
    intro zEnc
    change (Laws.embed (Grade.join .sfin .prob) (space (.list .nat))
      (meaning (Code.bind (.score (bipEv1 items₁ items₂ count)) (.ret (.var (.tail .head)))) hTailSafe (zEnc, cInp))).val _ = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ hTailSafe
        (Safe.score bipEv1_safe) (Safe.ret (Safe.var _)) (zEnc, cInp),
      Safe.Rules.score_apply _ (Safe.score bipEv1_safe) bipEv1_safe (zEnc, cInp), Space.Primitive.scoreValue_apply]
    change (SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (SFinite.score _)) _).val _ = _
    rw [SFinite.bind_map, SFinite.score_bind]
    have hF1 := (maskedStatFoldCode_apply (.product .nat .nat) (.real .unitInterval)
      coinCell coinCell_absorbs (statEmpty (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count)))
      (bipartiteEntries (.var .head) (.var (.tail .head))
        (.var (.tail (.tail (.tail (.tail .head)))))
        (.var (.tail (.tail (.tail .head))))
        (.var (.tail (.tail .head))))
      (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
      (bipartiteEntries_safe (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _))
      (zEnc, cInp)).1
    have hF2 := (maskedStatLogFoldCode_apply (.product .nat .nat) (.real .unitInterval)
      coinCell coinCell_absorbs (statEmpty (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count)))
      (bipartiteEntries (.var .head) (.var (.tail .head))
        (.var (.tail (.tail (.tail (.tail .head)))))
        (.var (.tail (.tail (.tail .head))))
        (.var (.tail (.tail .head))))
      (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
      (bipartiteEntries_safe (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _))
      (zEnc, cInp)).1
    have hWEq : ENNReal.finite (meaning (bipEv1 items₁ items₂ count) bipEv1_safe (zEnc, cInp)) =
        ENNReal.finite (decodeLog (meaning (bipLogLik1 items₁ items₂ count) bipLogLik1_safe (zEnc, cInp))) := by
      have hFoldS := maskedStatFoldCode_safe (.product .nat .nat) coinCell
        (Safe.pair Safe.listNil (Safe.pair
          (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.tail (.tail (.tail (.tail (.tail .head))))))
          (Safe.var (.tail (.tail (.tail (.tail (.tail .head))))))))
        (bipartiteEntries_safe (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) .head)
          (Safe.var (.tail .head))
          (Safe.var (.tail (.tail (.tail (.tail .head)))))
          (Safe.var (.tail (.tail (.tail .head))))
          (Safe.var (.tail (.tail .head))))
      have hLogFoldS := maskedStatLogFoldCode_safe (.product .nat .nat) coinCell
        (Safe.pair Safe.listNil (Safe.pair
          (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.tail (.tail (.tail (.tail (.tail .head))))))
          (Safe.var (.tail (.tail (.tail (.tail (.tail .head))))))))
        (bipartiteEntries_safe (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) .head)
          (Safe.var (.tail .head))
          (Safe.var (.tail (.tail (.tail (.tail .head)))))
          (Safe.var (.tail (.tail (.tail .head))))
          (Safe.var (.tail (.tail .head))))
      rw [Safe.Rules.projectFirst_apply _ bipEv1_safe hFoldS,
        Safe.Rules.projectFirst_apply _ bipLogLik1_safe hLogFoldS]
      exact hF1.trans hF2.symm
    rw [hWEq]
    have hRet : meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.var (.tail .head))) (Safe.ret (Safe.var _))
        ((), zEnc, cInp) = Laws.unit .prob (space (.list .nat)) zEnc := by
      rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Safe.Values.var_apply]; rfl
    change (SFinite.scale _ (_, Laws.embed .prob (space (.list .nat)) (meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), zEnc, cInp)))).val _ = _
    rw [hRet, Space.Laws.embed_unit .prob, SFinite.scale_val, SFinite.pure_val,
      Measure.smul_apply_measurable _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable s trivial),
      Measure.dirac_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable s trivial)]
    rfl
  rw [lintegral_congr _ hInt]
  have hMap :
      lintegral (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1W items₁ items₂ count) bipPrior1W_safe cInp)).val
        (fun zEnc => ENNReal.mul (ENNReal.finite (decodeLog (meaning (bipLogLik1 items₁ items₂ count) bipLogLik1_safe (zEnc, cInp))))
          (if s (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero)) =
      lintegral (decodeListMeasure (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1W items₁ items₂ count) bipPrior1W_safe cInp)))
        (fun z => ENNReal.mul (ENNReal.finite (decodeLog (meaning (bipLogLik1 items₁ items₂ count) bipLogLik1_safe (FirstOrder.List.encode z, cInp))))
          (if s z then ENNReal.one else ENNReal.zero)) := by
    unfold decodeListMeasure
    rw [lintegral_map _ (FirstOrder.List.decode (element := .nat))
      RePPL.Distributions.Stick.History.history_discrete_measurable
      (fun _ => Space.discrete_measurable _)]
    refine lintegral_congr _ fun zEnc => by rw [FirstOrder.List.encode_decode]
  change lintegral (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1W items₁ items₂ count) bipPrior1W_safe cInp)).val _ = _
  rw [hMap, hPrior, Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
  refine lintegral_congr _ fun z => by
    unfold ennrealIndicator ennrealPiecewise
    by_cases hMem : s z <;> simp [hMem, ENNReal.mul_one, ENNReal.mul_zero]

theorem bipCondTarget2_post {items₁ items₂ count : Nat}
    (cInp : (environment (BipartiteCondCtx items₁ items₂ count)).Carrier) :
    decodeListMeasure (meaning (bipCondTarget2 items₁ items₂ count) bipCondTarget2_safe cInp) =
      (pyPriorMeasure
        (meaning (bipθ₂W items₁ items₂ count) (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) cInp).val
        (meaning (bipDZeroW items₁ items₂ count) (Safe.of_pure rfl _) cInp).val
        (crp_widen_infinitePY (.tail (.tail (.tail (.tail (.tail .head))))) cInp) items₂).withDensity
        fun z => ENNReal.finite (decodeLog (meaning (bipLogLik2 items₁ items₂ count) bipLogLik2_safe
          (FirstOrder.List.encode (element := .nat) z, cInp))) := by
  have hEnv1 : Carrier.Space.FirstOrderContext (BipartiteCondCtx items₁ items₂ count) :=
    ⟨.list .nat, ⟨.tensor [count] .bool, ⟨.tensor [count] .bool,
      ⟨.tensor [count] (.product (.index [items₁]) (.index [items₂])),
        ⟨.real .positive, ⟨.real .positive, ⟨.real .positive, True.intro⟩⟩⟩⟩⟩⟩⟩
  have hPrior := crpPriorCode_decodeListMeasure hEnv1 (θ := bipθ₂W items₁ items₂ count)
    (d := bipDZeroW items₁ items₂ count) (items := rangePositionsCode items₂)
    (unary_pure' _ (var_pure' _ realPos_total)) rfl (rangePositionsCode_pure items₂)
    (fun i => crp_widen_infinitePY (.tail (.tail (.tail (.tail (.tail .head))))) i) cInp
  rw [rangePositionsCode_apply, List.length_range] at hPrior
  apply Measure.ext
  intro s _
  unfold decodeListMeasure
  have hTailSafe : Safe (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.var (.tail .head)))) Measure.Set.univ :=
    Safe.bind (Safe.score bipEv2_safe) (Safe.ret (Safe.var _))
  have hCond2Eq : meaning (bipCondTarget2 items₁ items₂ count) bipCondTarget2_safe cInp =
      Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space (.list .nat))
        (meaning (Code.bind (.lift (bipPrior2W items₁ items₂ count))
          (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.var (.tail .head)))))
          (Safe.bind (Safe.lift bipPrior2W_safe) hTailSafe) cInp) := rfl
  rw [Measure.map_apply _ _ _ trivial, hCond2Eq,
    Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := Grade.join .sfin .prob)
      (.lift (bipPrior2W items₁ items₂ count)) _ _ (Safe.lift bipPrior2W_safe) hTailSafe cInp,
    meaning_lift (bipPrior2W items₁ items₂ count) bipPrior2W_safe cInp]
  change (SFinite.bind (Laws.embed .prob (space (.list .nat))
    (meaning (bipPrior2W items₁ items₂ count) bipPrior2W_safe cInp)) _).val _ = _
  rw [SFinite.bind_val,
    Measure.bind_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable s trivial)]
  have hInt : ∀ zEnc,
      (SFinite.toKernel (Hom.comp (Laws.embed (Grade.join .sfin .prob) (space (.list .nat)))
        (Hom.comp (meaning (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.var (.tail .head)))) hTailSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ cInp)))) zEnc)
        (Set.preimage (FirstOrder.List.decode (element := .nat)) s) =
        ENNReal.mul (ENNReal.finite (decodeLog (meaning (bipLogLik2 items₁ items₂ count) bipLogLik2_safe (zEnc, cInp))))
          (if s (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero) := by
    intro zEnc
    change (Laws.embed (Grade.join .sfin .prob) (space (.list .nat))
      (meaning (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.var (.tail .head)))) hTailSafe (zEnc, cInp))).val _ = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ hTailSafe
        (Safe.score bipEv2_safe) (Safe.ret (Safe.var _)) (zEnc, cInp),
      Safe.Rules.score_apply _ (Safe.score bipEv2_safe) bipEv2_safe (zEnc, cInp), Space.Primitive.scoreValue_apply]
    change (SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (SFinite.score _)) _).val _ = _
    rw [SFinite.bind_map, SFinite.score_bind]
    have hF1 := (maskedStatFoldCode_apply (.product .nat .nat) (.real .unitInterval)
      coinCell coinCell_absorbs (statEmpty (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count)))
      (bipartiteEntries (.var (.tail .head)) (.var .head)
        (.var (.tail (.tail (.tail (.tail .head)))))
        (.var (.tail (.tail (.tail .head))))
        (.var (.tail (.tail .head))))
      (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
      (bipartiteEntries_safe (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _))
      (zEnc, cInp)).1
    have hF2 := (maskedStatLogFoldCode_apply (.product .nat .nat) (.real .unitInterval)
      coinCell coinCell_absorbs (statEmpty (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count)))
      (bipartiteEntries (.var (.tail .head)) (.var .head)
        (.var (.tail (.tail (.tail (.tail .head)))))
        (.var (.tail (.tail (.tail .head))))
        (.var (.tail (.tail .head))))
      (Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)))
      (bipartiteEntries_safe (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _) (Safe.var _))
      (zEnc, cInp)).1
    have hWEq : ENNReal.finite (meaning (bipEv2 items₁ items₂ count) bipEv2_safe (zEnc, cInp)) =
        ENNReal.finite (decodeLog (meaning (bipLogLik2 items₁ items₂ count) bipLogLik2_safe (zEnc, cInp))) := by
      have hFoldS := maskedStatFoldCode_safe (.product .nat .nat) coinCell
        (Safe.pair Safe.listNil (Safe.pair
          (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.tail (.tail (.tail (.tail (.tail .head))))))
          (Safe.var (.tail (.tail (.tail (.tail (.tail .head))))))))
        (bipartiteEntries_safe (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.tail .head))
          (Safe.var .head)
          (Safe.var (.tail (.tail (.tail (.tail .head)))))
          (Safe.var (.tail (.tail (.tail .head))))
          (Safe.var (.tail (.tail .head))))
      have hLogFoldS := maskedStatLogFoldCode_safe (.product .nat .nat) coinCell
        (Safe.pair Safe.listNil (Safe.pair
          (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.tail (.tail (.tail (.tail (.tail .head))))))
          (Safe.var (.tail (.tail (.tail (.tail (.tail .head))))))))
        (bipartiteEntries_safe (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.tail .head))
          (Safe.var .head)
          (Safe.var (.tail (.tail (.tail (.tail .head)))))
          (Safe.var (.tail (.tail (.tail .head))))
          (Safe.var (.tail (.tail .head))))
      rw [Safe.Rules.projectFirst_apply _ bipEv2_safe hFoldS,
        Safe.Rules.projectFirst_apply _ bipLogLik2_safe hLogFoldS]
      exact hF1.trans hF2.symm
    rw [hWEq]
    have hRet : meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.var (.tail .head))) (Safe.ret (Safe.var _))
        ((), zEnc, cInp) = Laws.unit .prob (space (.list .nat)) zEnc := by
      rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Safe.Values.var_apply]; rfl
    change (SFinite.scale _ (_, Laws.embed .prob (space (.list .nat)) (meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), zEnc, cInp)))).val _ = _
    rw [hRet, Space.Laws.embed_unit .prob, SFinite.scale_val, SFinite.pure_val,
      Measure.smul_apply_measurable _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable s trivial),
      Measure.dirac_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable s trivial)]
    rfl
  rw [lintegral_congr _ hInt]
  have hMap :
      lintegral (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior2W items₁ items₂ count) bipPrior2W_safe cInp)).val
        (fun zEnc => ENNReal.mul (ENNReal.finite (decodeLog (meaning (bipLogLik2 items₁ items₂ count) bipLogLik2_safe (zEnc, cInp))))
          (if s (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero)) =
      lintegral (decodeListMeasure (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior2W items₁ items₂ count) bipPrior2W_safe cInp)))
        (fun z => ENNReal.mul (ENNReal.finite (decodeLog (meaning (bipLogLik2 items₁ items₂ count) bipLogLik2_safe (FirstOrder.List.encode z, cInp))))
          (if s z then ENNReal.one else ENNReal.zero)) := by
    unfold decodeListMeasure
    rw [lintegral_map _ (FirstOrder.List.decode (element := .nat))
      RePPL.Distributions.Stick.History.history_discrete_measurable
      (fun _ => Space.discrete_measurable _)]
    refine lintegral_congr _ fun zEnc => by rw [FirstOrder.List.encode_decode]
  change lintegral (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior2W items₁ items₂ count) bipPrior2W_safe cInp)).val _ = _
  rw [hMap, hPrior, Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
  refine lintegral_congr _ fun z => by
    unfold ennrealIndicator ennrealPiecewise
    by_cases hMem : s z <;> simp [hMem, ENNReal.mul_one, ENNReal.mul_zero]

theorem bipartiteEntries_apply {context : Ctx} {items₁ items₂ count : Nat}
    {z₁ z₂ : Val context (.list .nat)}
    {pairs : Val context (.tensor [count] (.product (.index [items₁]) (.index [items₂])))}
    {values mask : Val context (.tensor [count] .bool)}
    (h₁ : Safe z₁ Measure.Set.univ) (h₂ : Safe z₂ Measure.Set.univ)
    (hp : Safe pairs Measure.Set.univ) (hv : Safe values Measure.Set.univ)
    (hm : Safe mask Measure.Set.univ)
    (input : (environment context).Carrier) :
    FirstOrder.List.decode (element := BipartiteEntryTy)
        (meaning (bipartiteEntries z₁ z₂ pairs values mask)
          (bipartiteEntries_safe h₁ h₂ hp hv hm) input) =
      (Shape.enumerate [count]).map fun row =>
        (meaning mask hm input row,
          (((meaning (listToTensorCode items₁ z₁) (listToTensorCode_safe items₁ h₁) input)
              (meaning pairs hp input row).1,
            (meaning (listToTensorCode items₂ z₂) (listToTensorCode_safe items₂ h₂) input)
              (meaning pairs hp input row).2),
           meaning values hv input row)) := by
  let t₁ := listToTensorCode items₁ z₁
  let t₂ := listToTensorCode items₂ z₂
  let underRow : Renaming context (.list BipartiteEntryTy :: .index [count] :: context) :=
    Renaming.shift [.list BipartiteEntryTy, .index [count]]
  let t₁W := Safe.rename _ underRow (listToTensorCode_safe items₁ h₁)
  let t₂W := Safe.rename _ underRow (listToTensorCode_safe items₂ h₂)
  let hpW := Safe.rename _ underRow hp
  let hvW := Safe.rename _ underRow hv
  let hmW := Safe.rename _ underRow hm
  let ijSafe := Safe.tensorIndex hpW (Safe.var (.tail .head : Var (.list BipartiteEntryTy :: .index [count] :: context) _))
  let entrySafe := Safe.pair (Safe.tensorIndex hmW (Safe.var (.tail .head)))
    (Safe.pair
      (Safe.pair (Safe.tensorIndex t₁W (Safe.projectFirst ijSafe))
        (Safe.tensorIndex t₂W (Safe.projectSecond ijSafe)))
      (Safe.tensorIndex hvW (Safe.var (.tail .head))))
  let stepSafe := Safe.lam (Safe.lam (Safe.listCons entrySafe (Safe.var .head)))
  change FirstOrder.List.decode
    (meaning (Phrase.listFold _ .listNil (.nullary (.positions [count])))
      (Safe.listFold stepSafe Safe.listNil (Safe.nullary _)) input) = _
  rw [Safe.Values.listFold_apply _ _ _ _ stepSafe Safe.listNil (Safe.nullary _) input,
    Safe.Rules.nullary_apply, Safe.Rules.listNil_apply]
  have hStep : ∀ (row : Shape.Index [count]) (acc : (space (.list BipartiteEntryTy)).Carrier),
      meaning _ stepSafe input row acc =
        FirstOrder.List.encode (element := BipartiteEntryTy)
          ((meaning mask hm input row,
            (((meaning t₁ (listToTensorCode_safe items₁ h₁) input) (meaning pairs hp input row).1,
              (meaning t₂ (listToTensorCode_safe items₂ h₂) input) (meaning pairs hp input row).2),
             meaning values hv input row)) ::
            FirstOrder.List.decode (element := BipartiteEntryTy) acc) := by
    intro row acc
    rw [Safe.Values.lam_apply _ stepSafe (Safe.lam (Safe.listCons entrySafe (Safe.var .head))) input row,
      Safe.Values.lam_apply _ (Safe.lam (Safe.listCons entrySafe (Safe.var .head)))
        (Safe.listCons entrySafe (Safe.var .head)) (row, input) acc,
      Safe.Rules.listCons_apply _ _ _ entrySafe (Safe.var .head),
      Safe.Rules.pair_apply _ _ entrySafe (Safe.tensorIndex hmW (Safe.var (.tail .head)))
        (Safe.pair (Safe.pair (Safe.tensorIndex t₁W (Safe.projectFirst ijSafe))
          (Safe.tensorIndex t₂W (Safe.projectSecond ijSafe))) (Safe.tensorIndex hvW (Safe.var (.tail .head)))),
      Safe.Rules.pair_apply _ _ _
        (Safe.pair (Safe.tensorIndex t₁W (Safe.projectFirst ijSafe))
          (Safe.tensorIndex t₂W (Safe.projectSecond ijSafe)))
        (Safe.tensorIndex hvW (Safe.var (.tail .head))),
      Safe.Rules.pair_apply _ _ _
        (Safe.tensorIndex t₁W (Safe.projectFirst ijSafe))
        (Safe.tensorIndex t₂W (Safe.projectSecond ijSafe)),
      Safe.Rules.tensorIndex_apply _ _ _ hmW (Safe.var (.tail .head)),
      Safe.Rules.tensorIndex_apply _ _ _ t₁W (Safe.projectFirst ijSafe),
      Safe.Rules.tensorIndex_apply _ _ _ t₂W (Safe.projectSecond ijSafe),
      Safe.Rules.tensorIndex_apply _ _ _ hvW (Safe.var (.tail .head)),
      Safe.Rules.projectFirst_apply _ _ ijSafe,
      Safe.Rules.projectSecond_apply _ _ ijSafe,
      Safe.Rules.tensorIndex_apply _ _ _ hpW (Safe.var (.tail .head)),
      Safe.Values.var_apply, Safe.Values.var_apply,
      rename2_at (a := .index [count]) (b := .list BipartiteEntryTy) hm input row acc,
      rename2_at (a := .index [count]) (b := .list BipartiteEntryTy) (listToTensorCode_safe items₁ h₁) input row acc,
      rename2_at (a := .index [count]) (b := .list BipartiteEntryTy) (listToTensorCode_safe items₂ h₂) input row acc,
      rename2_at (a := .index [count]) (b := .list BipartiteEntryTy) hp input row acc,
      rename2_at (a := .index [count]) (b := .list BipartiteEntryTy) hv input row acc]
    rfl
  have hFold : ∀ (rows : List (Shape.Index [count])),
      FirstOrder.List.decode (element := BipartiteEntryTy)
        (rows.foldr (fun row acc => meaning _ stepSafe input row acc)
          (FirstOrder.List.encode (element := BipartiteEntryTy) [])) =
        rows.map fun row =>
          (meaning mask hm input row,
            (((meaning t₁ (listToTensorCode_safe items₁ h₁) input) (meaning pairs hp input row).1,
              (meaning t₂ (listToTensorCode_safe items₂ h₂) input) (meaning pairs hp input row).2),
             meaning values hv input row)) := by
    intro rows
    induction rows with
    | nil => exact FirstOrder.List.decode_encode []
    | cons r rest ih =>
        rw [List.foldr_cons, hStep, FirstOrder.List.decode_encode, ih]
        rfl
  change FirstOrder.List.decode (element := BipartiteEntryTy)
    ((FirstOrder.List.decode (element := .index [count])
      (FirstOrder.List.encode (element := .index [count]) (Shape.enumerate [count]))).foldr _ _) = _
  rw [FirstOrder.List.decode_encode]
  exact hFold (Shape.enumerate [count])

private theorem bipEv_swap {items₁ items₂ count : Nat}
    (inp : (environment (BipartiteCtx items₁ items₂ count)).Carrier)
    (z₁ z₂ : (space (.list .nat)).Carrier) :
    meaning (bipEv2 items₁ items₂ count) bipEv2_safe (z₂, z₁, inp) =
      meaning (bipEv1 items₁ items₂ count) bipEv1_safe (z₁, z₂, inp) := by
  let hInitS : Safe (statEmpty (key := .product .nat .nat) (stat := Shapes)
      (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count))) Measure.Set.univ :=
    Safe.pair Safe.listNil (Safe.pair (Safe.var _) (Safe.var _))
  let hEnt1S := bipartiteEntries_safe
    (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) .head)
    (Safe.var (.tail .head))
    (Safe.var (.tail (.tail (.tail (.tail .head)))))
    (Safe.var (.tail (.tail (.tail .head))))
    (Safe.var (.tail (.tail .head)))
  let hEnt2S := bipartiteEntries_safe
    (Safe.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.tail .head))
    (Safe.var .head)
    (Safe.var (.tail (.tail (.tail (.tail .head)))))
    (Safe.var (.tail (.tail (.tail .head))))
    (Safe.var (.tail (.tail .head)))
  have h1 := (maskedStatFoldCode_apply (.product .nat .nat) (.real .unitInterval)
    coinCell coinCell_absorbs (statEmpty (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count)))
    (bipartiteEntries (.var (.tail .head)) (.var .head)
      (.var (.tail (.tail (.tail (.tail .head)))))
      (.var (.tail (.tail (.tail .head))))
      (.var (.tail (.tail .head))))
    hInitS hEnt2S (z₂, z₁, inp)).1
  have h2 := (maskedStatFoldCode_apply (.product .nat .nat) (.real .unitInterval)
    coinCell coinCell_absorbs (statEmpty (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count)))
    (bipartiteEntries (.var .head) (.var (.tail .head))
      (.var (.tail (.tail (.tail (.tail .head)))))
      (.var (.tail (.tail (.tail .head))))
      (.var (.tail (.tail .head))))
    hInitS hEnt1S (z₁, z₂, inp)).1
  have hSame : ENNReal.finite (meaning (bipEv2 items₁ items₂ count) bipEv2_safe (z₂, z₁, inp)) =
      ENNReal.finite (meaning (bipEv1 items₁ items₂ count) bipEv1_safe (z₁, z₂, inp)) := by
    have hFold1S := maskedStatFoldCode_safe (.product .nat .nat) coinCell hInitS hEnt1S
    have hFold2S := maskedStatFoldCode_safe (.product .nat .nat) coinCell hInitS hEnt2S
    rw [Safe.Rules.projectFirst_apply _ bipEv2_safe hFold2S,
      Safe.Rules.projectFirst_apply _ bipEv1_safe hFold1S]
    have hDecEq : FirstOrder.List.decode (element := BipartiteEntryTy)
        (meaning (bipartiteEntries (.var (.tail .head)) (.var .head)
          (.var (.tail (.tail (.tail (.tail .head)))))
          (.var (.tail (.tail (.tail .head))))
          (.var (.tail (.tail .head))))
        hEnt2S (z₂, z₁, inp)) =
      FirstOrder.List.decode (element := BipartiteEntryTy)
        (meaning (bipartiteEntries (.var .head) (.var (.tail .head))
          (.var (.tail (.tail (.tail (.tail .head)))))
          (.var (.tail (.tail (.tail .head))))
          (.var (.tail (.tail .head))))
        hEnt1S (z₁, z₂, inp)) := by
      rw [bipartiteEntries_apply (Safe.var (.tail .head)) (Safe.var .head)
            (Safe.var (.tail (.tail (.tail (.tail .head)))))
            (Safe.var (.tail (.tail (.tail .head))))
            (Safe.var (.tail (.tail .head))),
          bipartiteEntries_apply (Safe.var .head) (Safe.var (.tail .head))
            (Safe.var (.tail (.tail (.tail (.tail .head)))))
            (Safe.var (.tail (.tail (.tail .head))))
            (Safe.var (.tail (.tail .head)))]
      refine List.map_congr_left fun row _ => ?_
      have hMask :
          meaning (Val.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count)
            (.tail (.tail (.tail (.tail .head))))) (Safe.var _) (z₂, z₁, inp) =
          meaning (Val.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count)
            (.tail (.tail (.tail (.tail .head))))) (Safe.var _) (z₁, z₂, inp) := by
        rw [Safe.Values.var_apply, Safe.Values.var_apply]; rfl
      have hPairs :
          meaning (Val.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count)
            (.tail (.tail (.tail .head)))) (Safe.var _) (z₂, z₁, inp) =
          meaning (Val.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count)
            (.tail (.tail (.tail .head)))) (Safe.var _) (z₁, z₂, inp) := by
        rw [Safe.Values.var_apply, Safe.Values.var_apply]; rfl
      have hVals :
          meaning (Val.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count)
            (.tail (.tail .head))) (Safe.var _) (z₂, z₁, inp) =
          meaning (Val.var (context := .list .nat :: BipartiteCondCtx items₁ items₂ count)
            (.tail (.tail .head))) (Safe.var _) (z₁, z₂, inp) := by
        rw [Safe.Values.var_apply, Safe.Values.var_apply]; rfl
      have ht1 : ∀ i,
          meaning (listToTensorCode (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) items₁ (.var (.tail .head)))
            (listToTensorCode_safe items₁ (Safe.var _)) (z₂, z₁, inp) i =
          meaning (listToTensorCode (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) items₁ (.var .head))
            (listToTensorCode_safe items₁ (Safe.var _)) (z₁, z₂, inp) i := fun i => by
        rw [listToTensorCode_eval items₁ (Safe.var (.tail .head)),
          listToTensorCode_eval items₁ (Safe.var .head),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
      have ht2 : ∀ i,
          meaning (listToTensorCode (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) items₂ (.var .head))
            (listToTensorCode_safe items₂ (Safe.var _)) (z₂, z₁, inp) i =
          meaning (listToTensorCode (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) items₂ (.var (.tail .head)))
            (listToTensorCode_safe items₂ (Safe.var _)) (z₁, z₂, inp) i := fun i => by
        rw [listToTensorCode_eval items₂ (Safe.var .head),
          listToTensorCode_eval items₂ (Safe.var (.tail .head)),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
      rw [hMask, hPairs, hVals, ht1, ht2]
    have hInitAt : ∀ (a b : (space (.list .nat)).Carrier),
        meaning (statEmpty (key := .product .nat .nat) (stat := Shapes)
          (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count))) hInitS (a, b, inp) =
        (FirstOrder.List.encode (element := .product (.product .nat .nat) Shapes) [],
          (inp.2.2.2.1, inp.2.2.2.1)) := fun a b => by
      rw [Safe.Rules.pair_apply _ _ hInitS Safe.listNil (Safe.pair (Safe.var _) (Safe.var _)),
        Safe.Rules.listNil_apply,
        Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
        Safe.Values.var_apply]
      rfl
    have hInitEq := (hInitAt z₂ z₁).trans (hInitAt z₁ z₂).symm
    have hMid :
        (coinCell.table (.product .nat .nat) (.real .unitInterval)).evidenceOver
          (activePairs (FirstOrder.List.decode (element := BipartiteEntryTy)
            (meaning (bipartiteEntries (.var (.tail .head)) (.var .head)
              (.var (.tail (.tail (.tail (.tail .head)))))
              (.var (.tail (.tail (.tail .head))))
              (.var (.tail (.tail .head)))) hEnt2S (z₂, z₁, inp))))
          (liftStat (meaning (statEmpty (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count))) hInitS (z₂, z₁, inp))) =
        (coinCell.table (.product .nat .nat) (.real .unitInterval)).evidenceOver
          (activePairs (FirstOrder.List.decode (element := BipartiteEntryTy)
            (meaning (bipartiteEntries (.var .head) (.var (.tail .head))
              (.var (.tail (.tail (.tail (.tail .head)))))
              (.var (.tail (.tail (.tail .head))))
              (.var (.tail (.tail .head)))) hEnt1S (z₁, z₂, inp))))
          (liftStat (meaning (statEmpty (.pair (bipShapeW items₁ items₂ count) (bipShapeW items₁ items₂ count))) hInitS (z₁, z₂, inp))) := by
      rw [hDecEq, hInitEq]
    exact h1.trans (hMid.trans h2.symm)
  exact ENNReal.finite_injective hSame

theorem bipFst_disint {items₁ items₂ count : Nat}
    (inp : (environment (BipartiteCtx items₁ items₂ count)).Carrier)
    (z₂ : (space (.list .nat)).Carrier) :
    meaning (Code.bind (bipCondTarget1 items₁ items₂ count) (.ret (.pair (.var .head) (.var (.tail .head)))))
        (Safe.bind bipCondTarget1_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) (z₂, inp) =
      SFinite.map (Space.pair (Hom.identity _) (Hom.constant _ _ z₂))
        (meaning (bipCondTarget1 items₁ items₂ count) bipCondTarget1_safe (z₂, inp)) := by
  change Laws.embed (Grade.join .sfin .prob) (space (.product (.list .nat) (.list .nat)))
    (meaning (Code.bind (bipCondTarget1 items₁ items₂ count) (.ret (.pair (.var .head) (.var (.tail .head))))) _ (z₂, inp)) = _
  rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ bipCondTarget1_safe
    (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₂, inp)]
  have hCont :
      Hom.comp (Laws.embed .prob (space (.product (.list .nat) (.list .nat))))
        (Hom.comp (meaning (Code.ret (.pair (.var .head) (.var (.tail .head))))
            (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))))
          (Space.pair (Hom.identity _) (Hom.constant _ _ (z₂, inp)))) =
      Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (Hom.constant _ _ z₂)) := by
    refine Hom.ext fun z₁ => ?_
    change Laws.embed .prob _ (meaning (Code.ret (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var .head) (.var (.tail .head))))
      (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₁, z₂, inp)) = _
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (Safe.pair (Safe.var _) (Safe.var _)),
      Space.Laws.embed_unit .prob,
      Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  rw [hCont]
  exact (SFinite.bind_map _ _ _).symm.trans (SFinite.bind_unit _)

theorem bipFst_swap {items₁ items₂ count : Nat}
    (inp : (environment (BipartiteCtx items₁ items₂ count)).Carrier) :
    meaning (@canonBipartiteModel items₁ items₂ count) canonBipartiteModel_safe inp =
      SFinite.bind
        (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior2 items₁ items₂ count) bipPrior2_safe inp))
        (Hom.comp (meaning (Code.bind (bipCondTarget1 items₁ items₂ count) (.ret (.pair (.var .head) (.var (.tail .head)))))
          (Safe.bind bipCondTarget1_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))
          (Space.pair (Hom.identity _) (Hom.constant _ _ inp))) := by
  have hInnerSafe : Safe (Code.bind (.lift (bipPrior2W items₁ items₂ count))
      (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.pair (.var (.tail (.tail .head))) (.var (.tail .head)))))) Measure.Set.univ :=
    Safe.bind (Safe.lift bipPrior2W_safe)
      (Safe.bind (Safe.score bipEv2_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))))
  change Laws.embed (Grade.join .sfin .sfin) (space (.product (.list .nat) (.list .nat)))
    (meaning (Code.bind (.lift (bipPrior1 items₁ items₂ count)) _) (Safe.bind (Safe.lift bipPrior1_safe) hInnerSafe) inp) = _
  rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .sfin)
      (.lift (bipPrior1 items₁ items₂ count)) _ (Safe.bind (Safe.lift bipPrior1_safe) hInnerSafe)
      (Safe.lift bipPrior1_safe) hInnerSafe inp,
    meaning_lift (bipPrior1 items₁ items₂ count) bipPrior1_safe inp]
  change SFinite.bind (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1 items₁ items₂ count) bipPrior1_safe inp)) _ = _
  have hLHS : ∀ z₁,
      meaning (Code.bind (.lift (bipPrior2W items₁ items₂ count))
          (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.pair (.var (.tail (.tail .head))) (.var (.tail .head))))))
        hInnerSafe (z₁, inp) =
      SFinite.bind (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior2 items₁ items₂ count) bipPrior2_safe inp))
        (Hom.comp (meaning (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.pair (.var (.tail (.tail .head))) (.var (.tail .head)))))
          (Safe.bind (Safe.score bipEv2_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))
          (Space.pair (Hom.identity _) (Hom.constant _ _ (z₁, inp)))) := by
    intro z₁
    change Laws.embed (Grade.join .sfin .sfin) (space (.product (.list .nat) (.list .nat))) (meaning _ hInnerSafe (z₁, inp)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .sfin) _ _ hInnerSafe
        (Safe.lift bipPrior2W_safe)
        (Safe.bind (Safe.score bipEv2_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) (z₁, inp),
      meaning_lift (bipPrior2W items₁ items₂ count) bipPrior2W_safe (z₁, inp)]
    change SFinite.bind (Laws.embed .prob (space (.list .nat))
        (meaning (bipPrior2W items₁ items₂ count) bipPrior2W_safe (z₁, inp))) _ = _
    refine SFinite.bind_congr ?_ (fun _ => rfl)
    refine decodeListMeasure_injective ?_
    have hEnvB : Carrier.Space.FirstOrderContext (BipartiteCtx items₁ items₂ count) :=
      ⟨.tensor [count] .bool, ⟨.tensor [count] .bool,
        ⟨.tensor [count] (.product (.index [items₁]) (.index [items₂])),
          ⟨.real .positive, ⟨.real .positive, ⟨.real .positive, True.intro⟩⟩⟩⟩⟩⟩
    have hEnvC : Carrier.Space.FirstOrderContext (BipartiteCondCtx items₁ items₂ count) :=
      ⟨.list .nat, hEnvB⟩
    have hL1 := crpPriorCode_decodeListMeasure hEnvC (θ := bipθ₂W items₁ items₂ count)
      (d := bipDZeroW items₁ items₂ count) (items := rangePositionsCode items₂)
      (unary_pure' _ (var_pure' _ realPos_total)) rfl (rangePositionsCode_pure items₂)
      (fun i => crp_widen_infinitePY (.tail (.tail (.tail (.tail (.tail .head))))) i) (z₁, inp)
    have hL2 := crpPriorCode_decodeListMeasure hEnvB
      (θ := .unary (.widen (d := .positive) (e := .all) rfl) (.var (.tail (.tail (.tail (.tail .head))))))
      (d := .literal (.real .all) ⟨0, rfl⟩) (items := rangePositionsCode items₂)
      (unary_pure' _ (var_pure' _ realPos_total)) rfl (rangePositionsCode_pure items₂)
      (fun i => crp_widen_infinitePY (.tail (.tail (.tail (.tail .head)))) i) inp
    rw [rangePositionsCode_apply, List.length_range] at hL1 hL2
    have hθ1 : (meaning (bipθ₂W items₁ items₂ count) (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) (z₁, inp)).val = inp.2.2.2.2.1.val :=
      widen_var_val (.tail (.tail (.tail (.tail (.tail .head))))) (z₁, inp)
    have hθ2 : (meaning (.unary (.widen (d := .positive) (e := .all) rfl) (.var (.tail (.tail (.tail (.tail .head))))))
        (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) inp).val = inp.2.2.2.2.1.val :=
      widen_var_val (.tail (.tail (.tail (.tail .head)))) inp
    have hd1 : (meaning (bipDZeroW items₁ items₂ count) (Safe.of_pure rfl _) (z₁, inp)).val = Dedekind.zero :=
      lit_zero_all_val (context := BipartiteCondCtx items₁ items₂ count) (z₁, inp)
    have hd2 : (meaning (Val.literal (context := BipartiteCtx items₁ items₂ count) (.real .all) ⟨0, rfl⟩) (Safe.of_pure rfl _) inp).val = Dedekind.zero :=
      lit_zero_all_val inp
    simp only [hθ1, hd1] at hL1
    simp only [hθ2, hd2] at hL2
    exact hL1.trans hL2.symm
  have hRHS : ∀ z₂,
      meaning (Code.bind (bipCondTarget1 items₁ items₂ count) (.ret (.pair (.var .head) (.var (.tail .head)))))
        (Safe.bind bipCondTarget1_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) (z₂, inp) =
      SFinite.bind (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1 items₁ items₂ count) bipPrior1_safe inp))
        (Hom.comp (meaning (Code.bind (.score (bipEv1 items₁ items₂ count)) (.ret (.pair (.var (.tail .head)) (.var (.tail (.tail .head))))))
          (Safe.bind (Safe.score bipEv1_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))
          (Space.pair (Hom.identity _) (Hom.constant _ _ (z₂, inp)))) := by
    intro z₂
    change Laws.embed (Grade.join .sfin .prob) (space (.product (.list .nat) (.list .nat)))
      (meaning (Code.bind (bipCondTarget1 items₁ items₂ count) (.ret (.pair (.var .head) (.var (.tail .head)))))
        (Safe.bind bipCondTarget1_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) (z₂, inp)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ bipCondTarget1_safe
      (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₂, inp)]
    change SFinite.bind (Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space (.list .nat)) (meaning (bipCondTarget1 items₁ items₂ count) bipCondTarget1_safe (z₂, inp))) _ = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := Grade.join .sfin .prob) _ _ bipCondTarget1_safe (Safe.lift bipPrior1W_safe)
        (Safe.bind (Safe.score bipEv1_safe) (Safe.ret (Safe.var _))) (z₂, inp),
      meaning_lift (bipPrior1W items₁ items₂ count) bipPrior1W_safe (z₂, inp), SFinite.bind_assoc]
    change SFinite.bind (Laws.embed .prob (space (.list .nat))
        (meaning (bipPrior1W items₁ items₂ count) bipPrior1W_safe (z₂, inp))) _ = _
    refine SFinite.bind_congr ?_ fun z₁ => ?_
    · refine decodeListMeasure_injective ?_
      have hEnvB : Carrier.Space.FirstOrderContext (BipartiteCtx items₁ items₂ count) :=
        ⟨.tensor [count] .bool, ⟨.tensor [count] .bool,
          ⟨.tensor [count] (.product (.index [items₁]) (.index [items₂])),
            ⟨.real .positive, ⟨.real .positive, ⟨.real .positive, True.intro⟩⟩⟩⟩⟩⟩
      have hEnvC : Carrier.Space.FirstOrderContext (BipartiteCondCtx items₁ items₂ count) :=
        ⟨.list .nat, hEnvB⟩
      have hL1 := crpPriorCode_decodeListMeasure hEnvC (θ := bipθ₁W items₁ items₂ count)
        (d := bipDZeroW items₁ items₂ count) (items := rangePositionsCode items₁)
        (unary_pure' _ (var_pure' _ realPos_total)) rfl (rangePositionsCode_pure items₁)
        (fun i => crp_widen_infinitePY (.tail (.tail (.tail (.tail (.tail (.tail .head)))))) i) (z₂, inp)
      have hL2 := crpPriorCode_decodeListMeasure hEnvB
        (θ := .unary (.widen (d := .positive) (e := .all) rfl) (.var (.tail (.tail (.tail (.tail (.tail .head)))))))
        (d := .literal (.real .all) ⟨0, rfl⟩) (items := rangePositionsCode items₁)
        (unary_pure' _ (var_pure' _ realPos_total)) rfl (rangePositionsCode_pure items₁)
        (fun i => crp_widen_infinitePY (.tail (.tail (.tail (.tail (.tail .head))))) i) inp
      rw [rangePositionsCode_apply, List.length_range] at hL1 hL2
      have hθ1 : (meaning (bipθ₁W items₁ items₂ count) (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) (z₂, inp)).val = inp.2.2.2.2.2.1.val :=
        widen_var_val (.tail (.tail (.tail (.tail (.tail (.tail .head)))))) (z₂, inp)
      have hθ2 : (meaning (.unary (.widen (d := .positive) (e := .all) rfl) (.var (.tail (.tail (.tail (.tail (.tail .head)))))))
          (Safe.of_pure (unary_pure' _ (var_pure' _ realPos_total)) _) inp).val = inp.2.2.2.2.2.1.val :=
        widen_var_val (.tail (.tail (.tail (.tail (.tail .head))))) inp
      have hd1 : (meaning (bipDZeroW items₁ items₂ count) (Safe.of_pure rfl _) (z₂, inp)).val = Dedekind.zero :=
        lit_zero_all_val (context := BipartiteCondCtx items₁ items₂ count) (z₂, inp)
      have hd2 : (meaning (Val.literal (context := BipartiteCtx items₁ items₂ count) (.real .all) ⟨0, rfl⟩) (Safe.of_pure rfl _) inp).val = Dedekind.zero :=
        lit_zero_all_val inp
      simp only [hθ1, hd1] at hL1
      simp only [hθ2, hd2] at hL2
      exact hL1.trans hL2.symm
    · change SFinite.bind (Laws.embed (Grade.join .sfin .prob) (space (.list .nat))
          (meaning (Code.bind (.score (bipEv1 items₁ items₂ count)) (.ret (.var (.tail .head)))) _ (z₁, z₂, inp))) _ =
        Laws.embed (Grade.join .sfin .prob) (space (.product (.list .nat) (.list .nat)))
          (meaning (Code.bind (.score (bipEv1 items₁ items₂ count)) (.ret (.pair (.var (.tail .head)) (.var (.tail (.tail .head)))))) _ (z₁, z₂, inp))
      rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ (Safe.score bipEv1_safe) (Safe.ret (Safe.var _)) (z₁, z₂, inp),
        Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ (Safe.score bipEv1_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₁, z₂, inp),
        Safe.Rules.score_apply _ (Safe.score bipEv1_safe) bipEv1_safe (z₁, z₂, inp),
        Space.Primitive.scoreValue_apply]
      change SFinite.bind (SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
          (SFinite.score _)) _) _ =
        SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
          (SFinite.score _)) _
      rw [SFinite.bind_map, SFinite.bind_map, SFinite.score_bind, SFinite.score_bind,
        ← SFinite.scale_bind]
      apply congrArg (SFinite.scale (space (.product (.list .nat) (.list .nat))))
      refine Prod.ext rfl ?_
      have hR1 : meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), z₁, z₂, inp) =
          Laws.unit .prob (space (.list .nat)) z₁ := by
        rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Safe.Values.var_apply]; rfl
      have hR2 : meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var (.tail .head)) (.var (.tail (.tail .head)))))
          (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) ((), z₁, z₂, inp) =
          Laws.unit .prob (space (.product (.list .nat) (.list .nat))) (z₁, z₂) := by
        rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (Safe.pair (Safe.var _) (Safe.var _)),
          Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
          Safe.Values.var_apply, Safe.Values.var_apply]; rfl
      change SFinite.bind (Laws.embed .prob (space (.list .nat)) (meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), z₁, z₂, inp))) _ =
        Laws.embed .prob (space (.product (.list .nat) (.list .nat))) (meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var (.tail .head)) (.var (.tail (.tail .head))))) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) ((), z₁, z₂, inp))
      rw [hR1, hR2, Space.Laws.embed_unit .prob, Space.Laws.embed_unit .prob, SFinite.pure_bind]
      change Laws.embed .prob (space (.product (.list .nat) (.list .nat))) (meaning (Code.ret (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var .head) (.var (.tail .head)))) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₁, z₂, inp)) = _
      rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (Safe.pair (Safe.var _) (Safe.var _)),
        Space.Laws.embed_unit .prob,
        Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
        Safe.Values.var_apply, Safe.Values.var_apply]
      rfl
  have hFubini :
      SFinite.bind (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1 items₁ items₂ count) bipPrior1_safe inp))
        (Hom.comp (Laws.embed .sfin _)
          (Hom.comp (meaning (Code.bind (.lift (bipPrior2W items₁ items₂ count))
              (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.pair (.var (.tail (.tail .head))) (.var (.tail .head)))))) hInnerSafe)
            (Space.pair (Hom.identity _) (Hom.constant _ _ inp)))) =
      SFinite.bind
        (SFinite.product (space (.list .nat)) (space (.list .nat))
          (Laws.embed .prob _ (meaning (bipPrior1 items₁ items₂ count) bipPrior1_safe inp),
           Laws.embed .prob _ (meaning (bipPrior2 items₁ items₂ count) bipPrior2_safe inp)))
        (Hom.comp (meaning (Code.bind (.score (bipEv1 items₁ items₂ count)) (.ret (.pair (.var (.tail .head)) (.var (.tail (.tail .head))))))
            (Safe.bind (Safe.score bipEv1_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))
          (Space.pair (Space.first _ _) (Space.pair (Space.second _ _) (Hom.constant _ _ inp)))) := by
    rw [SFinite.product_apply, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun z₁ => ?_
    change meaning _ hInnerSafe (z₁, inp) = SFinite.bind (SFinite.strength _ _ (z₁, _)) _
    rw [hLHS z₁, SFinite.strength, SFinite.bind_map]
    refine SFinite.bind_congr rfl fun z₂ => ?_
    change Laws.embed (Grade.join .sfin .prob) (space (.product (.list .nat) (.list .nat)))
        (meaning (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.pair (.var (.tail (.tail .head))) (.var (.tail .head))))) _ (z₂, z₁, inp)) =
      Laws.embed (Grade.join .sfin .prob) (space (.product (.list .nat) (.list .nat)))
        (meaning (Code.bind (.score (bipEv1 items₁ items₂ count)) (.ret (.pair (.var (.tail .head)) (.var (.tail (.tail .head)))))) _ (z₁, z₂, inp))
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ (Safe.score bipEv2_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₂, z₁, inp),
      Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ (Safe.score bipEv1_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₁, z₂, inp),
      Safe.Rules.score_apply _ (Safe.score bipEv2_safe) bipEv2_safe (z₂, z₁, inp),
      Safe.Rules.score_apply _ (Safe.score bipEv1_safe) bipEv1_safe (z₁, z₂, inp),
      Space.Primitive.scoreValue_apply, Space.Primitive.scoreValue_apply]
    change SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
        (SFinite.score _)) _ =
      SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
        (SFinite.score _)) _
    rw [SFinite.bind_map, SFinite.bind_map, SFinite.score_bind, SFinite.score_bind,
      bipEv_swap inp z₁ z₂]
    apply congrArg (SFinite.scale (space (.product (.list .nat) (.list .nat))))
    refine Prod.ext rfl ?_
    change Laws.embed .prob (space (.product (.list .nat) (.list .nat)))
        (meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var (.tail (.tail .head))) (.var (.tail .head))))
          (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) ((), z₂, z₁, inp)) =
      Laws.embed .prob (space (.product (.list .nat) (.list .nat)))
        (meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var (.tail .head)) (.var (.tail (.tail .head)))))
          (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) ((), z₁, z₂, inp))
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (Safe.pair (Safe.var _) (Safe.var _)),
      Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (Safe.pair (Safe.var _) (Safe.var _)),
      Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  rw [hFubini, ← SFinite.product_swap
    (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior2 items₁ items₂ count) bipPrior2_safe inp))
    (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1 items₁ items₂ count) bipPrior1_safe inp))]
  rw [SFinite.bind_map, SFinite.product_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun z₂ => ?_
  change SFinite.bind (SFinite.strength _ _ (z₂, _)) _ =
    meaning (Code.bind (bipCondTarget1 items₁ items₂ count) (.ret (.pair (.var .head) (.var (.tail .head)))))
      (Safe.bind bipCondTarget1_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) (z₂, inp)
  rw [hRHS z₂, SFinite.strength, SFinite.bind_map]
  rfl

theorem bipSnd_disint {items₁ items₂ count : Nat}
    (inp : (environment (BipartiteCtx items₁ items₂ count)).Carrier)
    (z₁ : (space (.list .nat)).Carrier) :
    meaning (Code.bind (bipCondTarget2 items₁ items₂ count) (.ret (.pair (.var (.tail .head)) (.var .head))))
        (Safe.bind bipCondTarget2_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) (z₁, inp) =
      SFinite.map (Space.pair (Hom.constant _ _ z₁) (Hom.identity _))
        (meaning (bipCondTarget2 items₁ items₂ count) bipCondTarget2_safe (z₁, inp)) := by
  change Laws.embed (Grade.join .sfin .prob) (space (.product (.list .nat) (.list .nat)))
    (meaning (Code.bind (bipCondTarget2 items₁ items₂ count) (.ret (.pair (.var (.tail .head)) (.var .head)))) _ (z₁, inp)) = _
  rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ bipCondTarget2_safe
    (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₁, inp)]
  have hCont :
      Hom.comp (Laws.embed .prob (space (.product (.list .nat) (.list .nat))))
        (Hom.comp (meaning (Code.ret (.pair (.var (.tail .head)) (.var .head)))
            (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))))
          (Space.pair (Hom.identity _) (Hom.constant _ _ (z₁, inp)))) =
      Hom.comp (SFinite.unit _) (Space.pair (Hom.constant _ _ z₁) (Hom.identity _)) := by
    refine Hom.ext fun z₂ => ?_
    change Laws.embed .prob _ (meaning (Code.ret (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var (.tail .head)) (.var .head)))
      (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₂, z₁, inp)) = _
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (Safe.pair (Safe.var _) (Safe.var _)),
      Space.Laws.embed_unit .prob,
      Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  rw [hCont]
  exact (SFinite.bind_map _ _ _).symm.trans (SFinite.bind_unit _)

theorem bipSnd_factor {items₁ items₂ count : Nat}
    (inp : (environment (BipartiteCtx items₁ items₂ count)).Carrier) :
    meaning (@canonBipartiteModel items₁ items₂ count) canonBipartiteModel_safe inp =
      SFinite.bind
        (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1 items₁ items₂ count) bipPrior1_safe inp))
        (Hom.comp (meaning (Code.bind (bipCondTarget2 items₁ items₂ count) (.ret (.pair (.var (.tail .head)) (.var .head))))
          (Safe.bind bipCondTarget2_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))
          (Space.pair (Hom.identity _) (Hom.constant _ _ inp))) := by
  have hInnerSafe : Safe (Code.bind (.lift (bipPrior2W items₁ items₂ count))
      (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.pair (.var (.tail (.tail .head))) (.var (.tail .head)))))) Measure.Set.univ :=
    Safe.bind (Safe.lift bipPrior2W_safe)
      (Safe.bind (Safe.score bipEv2_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))))
  change Laws.embed (Grade.join .sfin .sfin) (space (.product (.list .nat) (.list .nat)))
    (meaning (Code.bind (.lift (bipPrior1 items₁ items₂ count)) _) (Safe.bind (Safe.lift bipPrior1_safe) hInnerSafe) inp) = _
  rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .sfin)
      (.lift (bipPrior1 items₁ items₂ count)) _ (Safe.bind (Safe.lift bipPrior1_safe) hInnerSafe)
      (Safe.lift bipPrior1_safe) hInnerSafe inp,
    meaning_lift (bipPrior1 items₁ items₂ count) bipPrior1_safe inp]
  change SFinite.bind (Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1 items₁ items₂ count) bipPrior1_safe inp)) _ = _
  refine SFinite.bind_congr rfl fun z₁ => ?_
  change Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space (.product (.list .nat) (.list .nat)))
      (meaning (Code.bind (.lift (bipPrior2W items₁ items₂ count))
        (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.pair (.var (.tail (.tail .head))) (.var (.tail .head)))))) hInnerSafe (z₁, inp)) =
    Laws.embed (Grade.join .sfin .prob) (space (.product (.list .nat) (.list .nat)))
      (meaning (Code.bind (bipCondTarget2 items₁ items₂ count) (.ret (.pair (.var (.tail .head)) (.var .head))))
        (Safe.bind bipCondTarget2_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) (z₁, inp))
  rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ bipCondTarget2_safe
    (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₁, inp)]
  change _ = SFinite.bind (Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space (.list .nat)) (meaning (bipCondTarget2 items₁ items₂ count) bipCondTarget2_safe (z₁, inp))) _
  rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := Grade.join .sfin .prob) _ _ bipCondTarget2_safe
      (Safe.lift bipPrior2W_safe) (Safe.bind (Safe.score bipEv2_safe) (Safe.ret (Safe.var _))) (z₁, inp),
    Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := Grade.join .sfin .prob) _ _ hInnerSafe
      (Safe.lift bipPrior2W_safe) (Safe.bind (Safe.score bipEv2_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))) (z₁, inp),
    meaning_lift (bipPrior2W items₁ items₂ count) bipPrior2W_safe (z₁, inp), SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun z₂ => ?_
  change Laws.embed (Grade.join .sfin .prob) (space (.product (.list .nat) (.list .nat)))
      (meaning (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.pair (.var (.tail (.tail .head))) (.var (.tail .head))))) _ (z₂, z₁, inp)) =
    SFinite.bind (Laws.embed (Grade.join .sfin .prob) (space (.list .nat))
      (meaning (Code.bind (.score (bipEv2 items₁ items₂ count)) (.ret (.var (.tail .head)))) _ (z₂, z₁, inp))) _
  rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ (Safe.score bipEv2_safe) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₂, z₁, inp),
    Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ _ (Safe.score bipEv2_safe) (Safe.ret (Safe.var _)) (z₂, z₁, inp),
    Safe.Rules.score_apply _ (Safe.score bipEv2_safe) bipEv2_safe (z₂, z₁, inp),
    Space.Primitive.scoreValue_apply]
  change SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (SFinite.score _)) _ =
    SFinite.bind (SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (SFinite.score _)) _) _
  rw [SFinite.bind_map, SFinite.bind_map, SFinite.score_bind, SFinite.score_bind,
    ← SFinite.scale_bind]
  apply congrArg (SFinite.scale (space (.product (.list .nat) (.list .nat))))
  refine Prod.ext rfl ?_
  have hR1 : meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), z₂, z₁, inp) =
      Laws.unit .prob (space (.list .nat)) z₂ := by
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Safe.Values.var_apply]; rfl
  have hR2 : meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var (.tail (.tail .head))) (.var (.tail .head))))
      (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) ((), z₂, z₁, inp) =
      Laws.unit .prob (space (.product (.list .nat) (.list .nat))) (z₁, z₂) := by
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (Safe.pair (Safe.var _) (Safe.var _)),
      Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply]; rfl
  change Laws.embed .prob (space (.product (.list .nat) (.list .nat)))
      (meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var (.tail (.tail .head))) (.var (.tail .head))))
        (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) ((), z₂, z₁, inp)) =
    SFinite.bind (Laws.embed .prob (space (.list .nat))
      (meaning (Code.ret (context := .unit :: .list .nat :: BipartiteCondCtx items₁ items₂ count) (.var (.tail .head)))
        (Safe.ret (Safe.var _)) ((), z₂, z₁, inp))) _
  rw [hR1, hR2, Space.Laws.embed_unit .prob, Space.Laws.embed_unit .prob, SFinite.pure_bind]
  change _ = Laws.embed .prob (space (.product (.list .nat) (.list .nat)))
    (meaning (Code.ret (context := .list .nat :: BipartiteCondCtx items₁ items₂ count) (.pair (.var (.tail .head)) (.var .head)))
      (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (z₂, z₁, inp))
  rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))) (Safe.pair (Safe.var _) (Safe.var _)),
    Space.Laws.embed_unit .prob,
    Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

/-- Checked 2-sort bipartite IRM Gibbs sweep composing per-sort `MCMC.CRP.crpSweep` kernels
via `MCMC.CRP.invariantFst`, `MCMC.CRP.invariantSnd`, and `MCMC.Sequence.invariantThen`. -/
@[macro_inline, trust_claim] def bipartiteGibbs {items₁ items₂ count : Nat}
    {X : Inference.Core.Law.QSpace.{0}}
    {encode : Hom X (environment (BipartiteCtx items₁ items₂ count))} :
    Inference.Core.Law.LawAnswer (invariantAt encode (.product (.list .nat) (.list .nat)))
      (@canonBipartiteModel items₁ items₂ count) :=
  let extEnc : Hom (Space.product (space (.list .nat)) X) (environment (BipartiteCondCtx items₁ items₂ count)) :=
    Space.pair (Space.first _ _) (Hom.comp encode (Space.second _ _))
  let condSweep1 := crpSweep (encode := extEnc) (bipCondTarget1_safe (items₁ := items₁) (items₂ := items₂) (count := count))
    (rangePositionsCode items₁) (Safe.of_pure (rangePositionsCode_pure items₁) _)
    (bipθ₁W items₁ items₂ count) (bipDZeroW items₁ items₂ count)
    (unary_pure' _ (var_pure' _ realPos_total)) rfl (bipLogLik1 items₁ items₂ count) bipLogLik1_safe
    (fun _ => items₁)
    (fun p => crp_widen_infinitePY (.tail (.tail (.tail (.tail (.tail (.tail .head)))))) (extEnc p))
    (fun p => bipCondTarget1_post (extEnc p))
  let condSweep2 := crpSweep (encode := extEnc) (bipCondTarget2_safe (items₁ := items₁) (items₂ := items₂) (count := count))
    (rangePositionsCode items₂) (Safe.of_pure (rangePositionsCode_pure items₂) _)
    (bipθ₂W items₁ items₂ count) (bipDZeroW items₁ items₂ count)
    (unary_pure' _ (var_pure' _ realPos_total)) rfl (bipLogLik2 items₁ items₂ count) bipLogLik2_safe
    (fun _ => items₂)
    (fun p => crp_widen_infinitePY (.tail (.tail (.tail (.tail (.tail .head))))) (extEnc p))
    (fun p => bipCondTarget2_post (extEnc p))
  let step1Safe : Safe condSweep1.exhibit Measure.Set.univ :=
    RePPL.Inference.MCMC.Invariant.Sweep.sweepProgram_safe
      (crpSiteCode_safe (unary_pure' _ (var_pure' _ realPos_total)) rfl bipLogLik1_safe)
      (Safe.of_pure (rangePositionsCode_pure items₁) _)
  let step2Safe : Safe condSweep2.exhibit Measure.Set.univ :=
    RePPL.Inference.MCMC.Invariant.Sweep.sweepProgram_safe
      (crpSiteCode_safe (unary_pure' _ (var_pure' _ realPos_total)) rfl bipLogLik2_safe)
      (Safe.of_pure (rangePositionsCode_pure items₂) _)
  let fstKernel := invariantFst (encode := encode) canonBipartiteModel_safe
    condSweep1.exhibit step1Safe
    (fun x => Laws.embed .prob (space (.list .nat)) (meaning (bipPrior2 items₁ items₂ count) bipPrior2_safe (encode x)))
    (fun x => Hom.comp (meaning (bipCondTarget1 items₁ items₂ count) bipCondTarget1_safe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (encode x))))
    (fun x => Hom.comp
      (meaning (Code.bind (bipCondTarget1 items₁ items₂ count) (.ret (.pair (.var .head) (.var (.tail .head)))))
        (Safe.bind bipCondTarget1_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))
      (Space.pair (Hom.identity _) (Hom.constant _ _ (encode x))))
    (fun x z₂ => bipFst_disint (encode x) z₂)
    (fun x => bipFst_swap (encode x))
    (fun x z₂ => by
      have hSat := condSweep1.satisfaction (z₂, x)
      obtain ⟨_, hEq⟩ := condSweep1.realization
      rw [hEq, condSweep1.target_of (Inference.Core.Law.lawDenotation (bipCondTarget1 items₁ items₂ count) bipCondTarget1_safe)] at hSat
      exact hSat)
  let sndKernel := invariantSnd (encode := encode) canonBipartiteModel_safe
    condSweep2.exhibit step2Safe
    (fun x => Laws.embed .prob (space (.list .nat)) (meaning (bipPrior1 items₁ items₂ count) bipPrior1_safe (encode x)))
    (fun x => Hom.comp (meaning (bipCondTarget2 items₁ items₂ count) bipCondTarget2_safe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (encode x))))
    (fun x => Hom.comp
      (meaning (Code.bind (bipCondTarget2 items₁ items₂ count) (.ret (.pair (.var (.tail .head)) (.var .head))))
        (Safe.bind bipCondTarget2_safe (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))
      (Space.pair (Hom.identity _) (Hom.constant _ _ (encode x))))
    (fun x z₁ => bipSnd_disint (encode x) z₁)
    (fun x => bipSnd_factor (encode x))
    (fun x z₁ => by
      have hSat := condSweep2.satisfaction (z₁, x)
      obtain ⟨_, hEq⟩ := condSweep2.realization
      rw [hEq, condSweep2.target_of (Inference.Core.Law.lawDenotation (bipCondTarget2 items₁ items₂ count) bipCondTarget2_safe)] at hSat
      exact hSat)
  invariantThen fstKernel sndKernel

end BipartiteIRM

end Examples.Papers.IRM2006.Inference

