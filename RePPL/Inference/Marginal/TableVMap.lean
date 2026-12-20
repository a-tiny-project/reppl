module
public import RePPL.Ch.Surface.Derived.List

import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.Type.WalkSimp
public import RePPL.Inference.MCMC.LogWeight
public import RePPL.Inference.Marginal.CellTable
public import RePPL.Inference.Marginal.Distributions.BetaBernoulli
public import RePPL.Inference.Marginal.Distributions.DirichletCategorical
public import RePPL.Inference.Exact.Law
public import RePPL.Ch.Meaning.Space.Tensor.Mass
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Ch.Surface.Derived.Complement
public import Probability.Analysis.Exponential
meta import RePPL.Inference.Core.Tactic.Options
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Analytic marginalization of memoized conjugate tables over lists and `vmap`

Any `CellFamily stat value obs` that absorbs observations (`F.Absorbs`) induces an
exact keyed table family (`F.table keyType valueEvidence`) over any `Key key`.
This module provides:

* Exchangeability (`evidenceOver_perm`, `evidenceOver_reverse`) and injective
  key-relabeling invariance (`table_evidenceOver_relabel`) of sequential predictive
  evidence.
* First-order executable λCh table folds (`statFoldCode`, `maskedStatFoldCode`) and
  log-space folds (`statLogFoldCode`, `maskedStatLogFoldCode`) over pure sufficient
  statistic caches `StatTable key stat` without dead value sum tags.
* General collapse laws (`mem_table_mass`, `mem_vmap_masked_mass`,
  `mem_vmap_masked_unit_law`, `massOfScalar`) connecting a memoized conjugate table
  scored inside a `vmap` of masked observations to its exact predictive evidence.
-/

set_option autoImplicit false
set_option reppl.derive.production true

namespace RePPL.Inference.Marginal.TableVMap

open RePPL RePPL.Ch Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.FirstOrder.MemoCache (keyedCacheTy KeyedCache)
open RePPL.Ch.Meaning.Memo.Cache.Keyed (overlay overlay_apply lookupAt_safe lookupAt_apply)
open RePPL.Inference.Marginal RePPL.Inference.Marginal.CellCode RePPL.Inference.Marginal.CellFamily

private theorem product_total {a b : Ty} (ha : a.total = true) (hb : b.total = true) :
    (Ty.product a b).total = true := by
  show (a.total && b.total) = true
  rw [ha, hb]
  rfl

private theorem sum_total {a b : Ty} (ha : a.total = true) (hb : b.total = true) :
    (Ty.sum a b).total = true := by
  show (a.total && b.total) = true
  rw [ha, hb]
  rfl

private theorem arrow_total {a b : Ty} (ha : a.total = true) (hb : b.total = true) :
    (Ty.arrow a b).total = true := by
  show (a.total && b.total) = true
  rw [ha, hb]
  rfl

private theorem list_fields_total (element : Ty) (elementTotal : element.total = true) :
    (Ch.Syntax.List.Declaration.fields element).total = true := by
  show (true && ((element.total && true) && true)) = true
  rw [elementTotal]
  rfl

private theorem listTy_total (element : Ty) (elementTotal : element.total = true) :
    (Ty.list element).total = true :=
  list_fields_total element elementTotal

private theorem pair_pure {context : Ctx} {a b : Ty} {left : Val context a} {right : Val context b}
    (hl : Core.Pure left) (hr : Core.Pure right) : Core.Pure (Phrase.pair left right) :=
  Bool.and_eq_true_iff.mpr ⟨hl, hr⟩

private theorem fst_pure {context : Ctx} {a b : Ty} {val : Val context (.product a b)}
    (ha : a.total = true) (hb : b.total = true) (hp : Core.Pure val) :
    Core.Pure (Phrase.projectFirst val) :=
  Bool.and_eq_true_iff.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨hb, hp⟩⟩

private theorem snd_pure {context : Ctx} {a b : Ty} {val : Val context (.product a b)}
    (ha : a.total = true) (hb : b.total = true) (hp : Core.Pure val) :
    Core.Pure (Phrase.projectSecond val) :=
  Bool.and_eq_true_iff.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨hb, hp⟩⟩

private theorem var_pure {context : Ctx} {ty : Ty} (v : Var context ty) (ht : ty.total = true) :
    Core.Pure (Phrase.var v) :=
  ht

private theorem lam_pure {context : Ctx} {a b : Ty} {body : Val (a :: context) b}
    (ha : a.total = true) (hb : b.total = true) (hp : Core.Pure body) :
    Core.Pure (Phrase.lam body) :=
  Bool.and_eq_true_iff.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨hb, hp⟩⟩

private theorem app_pure {context : Ctx} {a b : Ty} {fn : Val context (.arrow a b)}
    {arg : Val context a} (hf : Core.Pure fn) (hx : Core.Pure arg) :
    Core.Pure (Phrase.app fn arg) :=
  Bool.and_eq_true_iff.mpr ⟨hf, hx⟩

private theorem ite_pure {context : Ctx} {ty : Ty} {c : Val context .bool}
    {t e : Val context ty} (hc : Core.Pure c) (ht : Core.Pure t) (he : Core.Pure e) :
    Core.Pure (Phrase.ite c t e) :=
  Bool.and_eq_true_iff.mpr ⟨hc, Bool.and_eq_true_iff.mpr ⟨ht, he⟩⟩

private theorem inl_pure {context : Ctx} {a b : Ty} {v : Val context a}
    (ha : a.total = true) (hb : b.total = true) (hv : Core.Pure v) :
    Core.Pure (Phrase.inl (right := b) v) :=
  Bool.and_eq_true_iff.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨hb, hv⟩⟩

private theorem inr_pure {context : Ctx} {a b : Ty} {v : Val context b}
    (ha : a.total = true) (hb : b.total = true) (hv : Core.Pure v) :
    Core.Pure (Phrase.inr (left := a) v) :=
  Bool.and_eq_true_iff.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨hb, hv⟩⟩

private theorem sumCases_pure {context : Ctx} {a b r : Ty} {s : Val context (.sum a b)}
    {l : Val (a :: context) r} {ri : Val (b :: context) r}
    (hs : Core.Pure s) (hl : Core.Pure l) (hr : Core.Pure ri) :
    Core.Pure (Phrase.valueSumCases s l ri) :=
  Bool.and_eq_true_iff.mpr ⟨hs, Bool.and_eq_true_iff.mpr ⟨hl, hr⟩⟩

private theorem weaken_pure {context : Ctx} {ty bound : Ty} {v : Val context ty}
    (hv : Core.Pure v) : Core.Pure (v.weaken bound) :=
  (Phrase.admitted_rename _ _).trans hv

private theorem foldValue_pure_of {context : Ctx} {element result : Ty}
    {step : Val context (.arrow element (.arrow result result))}
    {initial : Val context result} {values : Val context (.list element)}
    (stepPure : Core.Pure step) (initialPure : Core.Pure initial) (valuesPure : Core.Pure values) :
    Core.Pure (Phrase.listFold step initial values) :=
  (Ch.Surface.Derived.List.foldValue_pure_iff step initial values).mpr
    ⟨stepPure, initialPure, valuesPure⟩

section Exchangeability

variable {key stat value obs : Ty}

@[trust_claim] theorem drawLaw_mass (F : CellFamily stat value obs)
    (statistic : (space stat).Carrier) :
    SFinite.mass (space value) (F.drawLaw statistic) = Real.ENNReal.one := by
  unfold DrawFamily.drawLaw
  exact (SFinite.ofProbability_probability _).univ_eq_one

private theorem likelihoodsAt_cons (F : CellFamily stat value obs)
    (observation : (space obs).Carrier) (rest : List (space obs).Carrier)
    (latent : (space value).Carrier) :
    F.likelihoodsAt (observation :: rest) latent =
      Real.ENNReal.mul (F.likelihoodAt observation latent) (F.likelihoodsAt rest latent) :=
  rfl

@[trust_claim] theorem likelihoodsAt_perm (F : CellFamily stat value obs) :
    ∀ {xs ys : List (space obs).Carrier}, xs.Perm ys →
      F.likelihoodsAt xs = F.likelihoodsAt ys
  | _, _, .nil => rfl
  | _, _, .cons _ h => by
      apply Hom.ext
      intro latent
      rw [likelihoodsAt_cons, likelihoodsAt_cons, likelihoodsAt_perm F h]
  | _, _, .swap _ _ _ => by
      apply Hom.ext
      intro latent
      simp only [likelihoodsAt_cons]
      rw [← Real.ENNReal.mul_assoc, Real.ENNReal.mul_comm (F.likelihoodAt _ latent),
        Real.ENNReal.mul_assoc]
  | _, _, .trans h₁ h₂ => (likelihoodsAt_perm F h₁).trans (likelihoodsAt_perm F h₂)

@[trust_claim] theorem evidenceOver_perm (F : CellFamily stat value obs) (absorbs : F.Absorbs)
    {xs ys : List (space obs).Carrier} (perm : xs.Perm ys) (statistic : (space stat).Carrier) :
    F.evidenceOver xs statistic = F.evidenceOver ys statistic := by
  have leftMass :
      SFinite.mass (space value) (SFinite.weight (F.likelihoodsAt xs) (F.drawLaw statistic)) =
        F.evidenceOver xs statistic := by
    rw [F.absorbs_sequence absorbs xs statistic, SFinite.mass_scale, drawLaw_mass,
      Real.ENNReal.mul_one]
  have rightMass :
      SFinite.mass (space value) (SFinite.weight (F.likelihoodsAt ys) (F.drawLaw statistic)) =
        F.evidenceOver ys statistic := by
    rw [F.absorbs_sequence absorbs ys statistic, SFinite.mass_scale, drawLaw_mass,
      Real.ENNReal.mul_one]
  rw [← leftMass, ← rightMass, likelihoodsAt_perm F perm]

@[trust_claim] theorem evidenceOver_reverse (F : CellFamily stat value obs) (absorbs : F.Absorbs)
    (xs : List (space obs).Carrier) (statistic : (space stat).Carrier) :
    F.evidenceOver xs.reverse statistic = F.evidenceOver xs statistic :=
  evidenceOver_perm F absorbs (List.reverse_perm xs) statistic

@[trust_claim] theorem movesAt_append (F : CellFamily stat value obs) :
    ∀ (xs ys : List (space obs).Carrier) (statistic : (space stat).Carrier),
      F.movesAt (xs ++ ys) statistic = F.movesAt ys (F.movesAt xs statistic)
  | [], _, _ => rfl
  | _ :: xs, ys, _ => movesAt_append F xs ys _

@[trust_claim] theorem evidenceOver_append (F : CellFamily stat value obs) :
    ∀ (xs ys : List (space obs).Carrier) (statistic : (space stat).Carrier),
      F.evidenceOver (xs ++ ys) statistic =
        Real.ENNReal.mul (F.evidenceOver xs statistic)
          (F.evidenceOver ys (F.movesAt xs statistic))
  | [], _, _ => (Real.ENNReal.one_mul _).symm
  | x :: xs, ys, statistic => by
      simp only [List.cons_append, CellFamily.evidenceOver, CellFamily.movesAt]
      rw [evidenceOver_append F xs ys _, Real.ENNReal.mul_assoc]

@[trust_claim] theorem table_evidenceOver_congr (keyType : Key key)
    (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs)
    [DecidableEq (space key).Carrier] :
    ∀ (xs : List (space (.product key obs)).Carrier)
      {s₁ s₂ : (space (TableStat key stat value)).Carrier},
      (∀ k, tableCell keyType s₁ k = tableCell keyType s₂ k) →
      (F.table keyType valueEvidence).evidenceOver xs s₁ =
        (F.table keyType valueEvidence).evidenceOver xs s₂
  | [], _, _, _ => rfl
  | ⟨at_, obs_⟩ :: rest, _, _, same => by
      simp only [CellFamily.evidenceOver]
      rw [F.table_weightAt_congr keyType valueEvidence same at_ obs_,
        table_evidenceOver_congr keyType valueEvidence F rest
          (F.table_moveAt_congr keyType valueEvidence same at_ obs_)]

@[trust_claim] theorem table_movesAt_congr (keyType : Key key)
    (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs)
    [DecidableEq (space key).Carrier] :
    ∀ (xs : List (space (.product key obs)).Carrier)
      {s₁ s₂ : (space (TableStat key stat value)).Carrier},
      (∀ k, tableCell keyType s₁ k = tableCell keyType s₂ k) →
      ∀ k, tableCell keyType ((F.table keyType valueEvidence).movesAt xs s₁) k =
        tableCell keyType ((F.table keyType valueEvidence).movesAt xs s₂) k := by
  intro xs s₁ s₂ same k
  rw [tableCell_movesAt, tableCell_movesAt, same k]

private theorem table_evidenceOver_relabel_aux (keyType : Key key)
    (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs)
    [DecidableEq (space key).Carrier]
    (f : (space key).Carrier → (space key).Carrier) :
    ∀ (xs : List (space (.product key obs)).Carrier)
      (s₁ s₂ : (space (TableStat key stat value)).Carrier),
      (∀ a ∈ xs, ∀ b ∈ xs, f a.1 = f b.1 → a.1 = b.1) →
      (∀ a ∈ xs, tableCell keyType s₂ (f a.1) = tableCell keyType s₁ a.1) →
      (F.table keyType valueEvidence).evidenceOver (xs.map fun p => (f p.1, p.2)) s₂ =
        (F.table keyType valueEvidence).evidenceOver xs s₁
  | [], _, _, _, _ => rfl
  | ⟨at_, obs_⟩ :: rest, s₁, s₂, inj, agree => by
      simp only [List.map_cons, CellFamily.evidenceOver]
      have here : tableCell keyType s₂ (f at_) = tableCell keyType s₁ at_ :=
        agree (at_, obs_) (List.mem_cons_self ..)
      have weightEq :
          (F.table keyType valueEvidence).weightAt (f at_, obs_) s₂ =
            (F.table keyType valueEvidence).weightAt (at_, obs_) s₁ := by
        rw [table_weightAt, table_weightAt, tableGet_apply, tableGet_apply, here]
      rw [weightEq]
      congr 1
      refine table_evidenceOver_relabel_aux keyType valueEvidence F f rest _ _
        (fun a ha b hb h => inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) h)
        fun a ha => ?_
      rw [table_moveAt, table_moveAt, tableGet_apply, tableGet_apply, here]
      by_cases same : a.1 = at_
      · rw [same, tableCell_write_same, tableCell_write_same]
      · have mappedNe : f a.1 ≠ f at_ := fun eq =>
          same (inj a (List.mem_cons_of_mem _ ha) (at_, obs_) (List.mem_cons_self ..) eq)
        rw [tableCell_write_other _ _ _ _ _ mappedNe, tableCell_write_other _ _ _ _ _ same]
        exact agree a (List.mem_cons_of_mem _ ha)

/-- Empty `TableStat` with uniform prior statistic across all keys. -/
noncomputable def emptyTableStat (prior : (space stat).Carrier) :
    (space (TableStat key stat value)).Carrier :=
  (FirstOrder.List.encode (element := .product key (.sum stat value)) [], prior)

theorem tableCell_emptyTableStat (keyType : Key key) [DecidableEq (space key).Carrier]
    (prior : (space stat).Carrier) (k : (space key).Carrier) :
    tableCell keyType (emptyTableStat (key := key) (value := value) prior) k = Sum.inl prior := by
  rw [tableCell, emptyTableStat, FirstOrder.List.decode_encode, KeyedStore.read_empty]
  rfl

/-- Predictive evidence of a conjugate table is invariant under any injective key relabeling. -/
@[trust_claim] theorem table_evidenceOver_relabel (keyType : Key key)
    (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs)
    [DecidableEq (space key).Carrier]
    (f : (space key).Carrier → (space key).Carrier)
    (xs : List (space (.product key obs)).Carrier)
    (prior : (space stat).Carrier)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a.1 = f b.1 → a.1 = b.1) :
    (F.table keyType valueEvidence).evidenceOver (xs.map fun p => (f p.1, p.2))
        (emptyTableStat prior) =
      (F.table keyType valueEvidence).evidenceOver xs (emptyTableStat prior) :=
  table_evidenceOver_relabel_aux keyType valueEvidence F f xs _ _ inj fun a _ => by
    rw [tableCell_emptyTableStat, tableCell_emptyTableStat]

end Exchangeability

section StatTable

variable {key stat value obs : Ty}

/-- Pure keyed sufficient-statistic table without dead latent-value sum tags. -/
abbrev StatTable (key stat : Ty) : Ty := .product (keyedCacheTy key stat) stat

/-- Empty pure statistic table with default prior statistic. -/
@[reducible] def statEmpty {context : Ctx} (prior : Val context stat) :
    Val context (StatTable key stat) := ch% ([], prior)

/-- Read the statistic stored at `at_`, falling back to the table's default prior. -/
@[reducible] def statRead {context : Ctx} (keyType : Key key)
    (table : Val context (StatTable key stat)) (at_ : Val context key) : Val context stat :=
  ch%
    match FirstOrder.MemoCache.Keyed.lookupAt keyType at_ table.1 with
    | inl found => found
    | inr _ => table.2

/-- Write a statistic `cell` at key `at_`, overwriting any previous entry for `at_`. -/
@[reducible] def statWrite {context : Ctx} (keyType : Key key)
    (at_ : Val context key) (cell : Val context stat)
    (table : Val context (StatTable key stat)) : Val context (StatTable key stat) :=
  ch% (KeyedStore.writeOver keyType at_ cell table.1, table.2)

theorem statRead_safe {context : Ctx} (keyType : Key key)
    {table : Val context (StatTable key stat)} {at_ : Val context key}
    (tableSafe : Safe table Measure.Set.univ) (atSafe : Safe at_ Measure.Set.univ) :
    Safe (statRead keyType table at_) Measure.Set.univ :=
  Safe.valueSumCases
    (lookupAt_safe keyType atSafe (Safe.projectFirst tableSafe))
    (Safe.var _)
    (Safe.rename _ _ (Safe.projectSecond tableSafe))

theorem statWrite_safe {context : Ctx} (keyType : Key key)
    {at_ : Val context key} {cell : Val context stat}
    {table : Val context (StatTable key stat)}
    (atSafe : Safe at_ Measure.Set.univ) (cellSafe : Safe cell Measure.Set.univ)
    (tableSafe : Safe table Measure.Set.univ) :
    Safe (statWrite keyType at_ cell table) Measure.Set.univ :=
  Safe.pair
    (KeyedStore.writeOver_safe keyType atSafe cellSafe (Safe.projectFirst tableSafe))
    (Safe.projectSecond tableSafe)

theorem keyEq_pure : {k : Ty} → (keyType : Key k) → {context : Ctx} →
    {left right : Val context k} → Core.Pure left → Core.Pure right →
    Core.Pure (Ch.Syntax.KeyCompare.keyEq keyType left right)
  | _, .unit, _, _, _, _, _ => rfl
  | _, .bool, _, _, _, leftPure, rightPure =>
      ite_pure leftPure rightPure (ite_pure rightPure rfl rfl)
  | _, .nat, _, _, _, leftPure, rightPure =>
      Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩
  | _, .index _, _, _, _, leftPure, rightPure =>
      Bool.and_eq_true_iff.mpr ⟨leftPure, rightPure⟩
  | _, .product l r, _, _, _, leftPure, rightPure =>
      Ch.Meaning.Memo.Keys.keyBound_pure (.product l r) leftPure rightPure
  | _, .sum l r, _, _, _, leftPure, rightPure =>
      Ch.Meaning.Memo.Keys.keyBound_pure (.sum l r) leftPure rightPure
  | _, .tensor s e, _, _, _, leftPure, rightPure =>
      Ch.Meaning.Memo.Keys.keyBound_pure (.tensor s e) leftPure rightPure
  | _, .data s ks, _, _, _, leftPure, rightPure =>
      Ch.Meaning.Memo.Keys.keyBound_pure (.data s ks) leftPure rightPure

theorem lookupAt_pure {context : Ctx} (keyType : Key key) {cell : Ty}
    {at_ : Val context key} {cache : Val context (keyedCacheTy key cell)}
    (cellTotal : cell.total = true) (atPure : Core.Pure at_) (cachePure : Core.Pure cache) :
    Core.Pure (FirstOrder.MemoCache.Keyed.lookupAt keyType at_ cache) := by
  have keyTotal : key.total = true := keyType.total
  have entryTotal : (Ty.product key cell).total = true := product_total keyTotal cellTotal
  have sumTotal : (Ty.sum cell .unit).total = true := sum_total cellTotal rfl
  have condPure : Core.Pure (Ch.Syntax.KeyCompare.keyEq keyType
      ((at_.weaken (.product key cell)).weaken (.sum cell .unit))
      (Phrase.projectFirst (Phrase.var (Var.tail Var.head)))) :=
    keyEq_pure keyType (weaken_pure (weaken_pure atPure))
      (fst_pure keyTotal cellTotal (var_pure (Var.tail Var.head) entryTotal))
  have stepPure : Core.Pure (Phrase.lam (Phrase.lam (Phrase.ite
      (Ch.Syntax.KeyCompare.keyEq keyType
        ((at_.weaken (.product key cell)).weaken (.sum cell .unit))
        (Phrase.projectFirst (Phrase.var (Var.tail Var.head))))
      (Phrase.inl (Phrase.projectSecond (Phrase.var (Var.tail Var.head))))
      (Phrase.var Var.head))) :
      Val context (.arrow (.product key cell) (.arrow (.sum cell .unit) (.sum cell .unit)))) :=
    lam_pure entryTotal (arrow_total sumTotal sumTotal)
      (lam_pure sumTotal sumTotal
        (ite_pure condPure
          (inl_pure cellTotal rfl (snd_pure keyTotal cellTotal (var_pure (Var.tail Var.head) entryTotal)))
          (var_pure Var.head sumTotal)))
  have initPure : Core.Pure (Phrase.inr (left := cell) (Phrase.unit (context := context))) :=
    inr_pure cellTotal rfl rfl
  exact foldValue_pure_of stepPure initPure cachePure

theorem statRead_pure {context : Ctx} (keyType : Key key)
    {table : Val context (StatTable key stat)} {at_ : Val context key}
    (statTotal : stat.total = true) (tablePure : Core.Pure table) (atPure : Core.Pure at_) :
    Core.Pure (statRead keyType table at_) := by
  have cacheTotal : (keyedCacheTy key stat).total = true :=
    listTy_total (.product key stat) (product_total keyType.total statTotal)
  exact sumCases_pure
    (lookupAt_pure keyType statTotal atPure (fst_pure cacheTotal statTotal tablePure))
    (var_pure _ statTotal)
    (weaken_pure (snd_pure cacheTotal statTotal tablePure))

theorem writeOver_pure {context : Ctx} (keyType : Key key) {cell : Ty}
    {at_ : Val context key} {c : Val context cell}
    {store : Val context (keyedCacheTy key cell)}
    (cellTotal : cell.total = true) (atPure : Core.Pure at_) (cPure : Core.Pure c)
    (storePure : Core.Pure store) :
    Core.Pure (KeyedStore.writeOver keyType at_ c store) := by
  have keyTotal : key.total = true := keyType.total
  have entryTotal : (Ty.product key cell).total = true := product_total keyTotal cellTotal
  have cacheTotal : (keyedCacheTy key cell).total = true := listTy_total _ entryTotal
  have condPure : Core.Pure (Ch.Syntax.KeyCompare.keyEq keyType
      (at_.rename (Renaming.skip (keyedCacheTy key cell) (Renaming.weaken (.product key cell))))
      (Phrase.projectFirst (Phrase.var (.tail .head)))) :=
    keyEq_pure keyType ((Phrase.admitted_rename _ _).trans atPure)
      (fst_pure keyTotal cellTotal (var_pure _ entryTotal))
  have consPure : Core.Pure (Phrase.listCons (.var (.tail .head)) (.var .head) :
      Val (keyedCacheTy key cell :: .product key cell :: context) (keyedCacheTy key cell)) :=
    (Ch.Surface.Derived.List.consValue_pure_iff _ _).mpr
      ⟨var_pure (Var.tail Var.head) entryTotal, var_pure Var.head cacheTotal⟩
  have dropPure : Core.Pure (KeyedStore.dropAt keyType at_ store) :=
    foldValue_pure_of
      (lam_pure entryTotal (arrow_total cacheTotal cacheTotal)
        (lam_pure cacheTotal cacheTotal (ite_pure condPure (var_pure Var.head cacheTotal) consPure)))
      (Ch.Surface.Derived.List.nilValue_pure entryTotal)
      storePure
  exact (Ch.Surface.Derived.List.consValue_pure_iff _ _).mpr
    ⟨pair_pure atPure cPure, dropPure⟩

theorem statWrite_pure {context : Ctx} (keyType : Key key)
    {at_ : Val context key} {cell : Val context stat}
    {table : Val context (StatTable key stat)}
    (statTotal : stat.total = true) (atPure : Core.Pure at_) (cellPure : Core.Pure cell)
    (tablePure : Core.Pure table) :
    Core.Pure (statWrite keyType at_ cell table) := by
  have cacheTotal : (keyedCacheTy key stat).total = true :=
    listTy_total (.product key stat) (product_total keyType.total statTotal)
  exact pair_pure
    (writeOver_pure keyType statTotal atPure cellPure (fst_pure cacheTotal statTotal tablePure))
    (snd_pure cacheTotal statTotal tablePure)

/-- Semantic lookup in a pure statistic table. -/
noncomputable def statCell [DecidableEq (space key).Carrier]
    (table : (space (StatTable key stat)).Carrier) (at_ : (space key).Carrier) :
    (space stat).Carrier :=
  Sum.elim id (fun _ => table.2)
    (FirstOrder.MemoCache.Keyed.cacheRead (FirstOrder.List.decode table.1) at_)

/-- Semantic overwrite in a pure statistic table. -/
noncomputable def statStore [DecidableEq (space key).Carrier] (at_ : (space key).Carrier)
    (table : (space (StatTable key stat)).Carrier) (cell : (space stat).Carrier) :
    (space (StatTable key stat)).Carrier :=
  (FirstOrder.List.encode (element := .product key stat)
    ((at_, cell) :: (FirstOrder.List.decode table.1).filter fun entry => entry.1 ≠ at_), table.2)

/-- Lift a pure statistic table into `TableStat key stat value` by tagging every cell `Sum.inl`. -/
noncomputable def liftStat (table : (space (StatTable key stat)).Carrier) :
    (space (TableStat key stat value)).Carrier :=
  (FirstOrder.List.encode (element := .product key (.sum stat value))
    ((FirstOrder.List.decode table.1).map fun entry => (entry.1, Sum.inl entry.2)), table.2)

private theorem cacheRead_map_inl [DecidableEq (space key).Carrier]
    (prior : (space stat).Carrier) (cache : KeyedCache key stat) (at_ : (space key).Carrier) :
    Sum.elim id (fun _ => Sum.inl (β := (space value).Carrier) prior)
        (FirstOrder.MemoCache.Keyed.cacheRead
          (cache.map fun entry => (entry.1, Sum.inl (β := (space value).Carrier) entry.2)) at_) =
      Sum.inl (Sum.elim id (fun _ => prior) (FirstOrder.MemoCache.Keyed.cacheRead cache at_)) := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.map_cons, FirstOrder.MemoCache.Keyed.cacheRead, List.foldr_cons]
      by_cases same : at_ = entry.1
      · simp [same]
      · simp only [ite_eq_right same]
        exact ih

theorem tableCell_liftStat (keyType : Key key) [DecidableEq (space key).Carrier]
    (table : (space (StatTable key stat)).Carrier) (at_ : (space key).Carrier) :
    tableCell keyType (liftStat (value := value) table) at_ =
      Sum.inl (statCell table at_) := by
  rw [tableCell, liftStat, FirstOrder.List.decode_encode, overlay_apply]
  exact cacheRead_map_inl (value := value) table.2 (FirstOrder.List.decode table.1) at_

theorem liftStat_empty (prior : (space stat).Carrier) :
    liftStat (key := key) (value := value)
      (FirstOrder.List.encode (element := .product key stat) [], prior) =
      emptyTableStat prior := by
  rw [liftStat, FirstOrder.List.decode_encode, emptyTableStat]
  rfl

theorem statCell_store_same [DecidableEq (space key).Carrier] (at_ : (space key).Carrier)
    (table : (space (StatTable key stat)).Carrier) (cell : (space stat).Carrier) :
    statCell (statStore at_ table cell) at_ = cell := by
  rw [statCell, statStore, FirstOrder.List.decode_encode]
  simp [FirstOrder.MemoCache.Keyed.cacheRead]

theorem statCell_store_other [DecidableEq (space key).Carrier] (at_ k : (space key).Carrier)
    (table : (space (StatTable key stat)).Carrier) (cell : (space stat).Carrier)
    (diff : k ≠ at_) :
    statCell (statStore at_ table cell) k = statCell table k := by
  rw [statCell, statStore, FirstOrder.List.decode_encode]
  show Sum.elim id (fun _ => table.2)
      (if k = at_ then Sum.inl cell
        else FirstOrder.MemoCache.Keyed.cacheRead
          ((FirstOrder.List.decode table.1).filter fun entry => entry.1 ≠ at_) k) = _
  rw [ite_eq_right diff, KeyedStore.cacheRead_filter (fun i => i ≠ at_) _ k (decide_eq_true diff)]
  rfl

theorem statRead_apply [DecidableEq (space key).Carrier] {context : Ctx} (keyType : Key key)
    (table : Val context (StatTable key stat)) (at_ : Val context key)
    (tableSafe : Safe table Measure.Set.univ) (atSafe : Safe at_ Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (statRead keyType table at_) (statRead_safe keyType tableSafe atSafe) input =
      statCell (meaning table tableSafe input) (meaning at_ atSafe input) := by
  have foundSafe := lookupAt_safe keyType atSafe (Safe.projectFirst tableSafe)
  refine (Safe.Values.valueSumCases_apply _ _ _ (statRead_safe keyType tableSafe atSafe)
    foundSafe (Safe.var _) (Safe.rename _ _ (Safe.projectSecond tableSafe)) input).trans ?_
  rw [Space.Operations.sumCases_apply,
    lookupAt_apply keyType at_ (.projectFirst table) foundSafe atSafe (Safe.projectFirst tableSafe),
    Safe.Rules.projectFirst_apply _ _ tableSafe]
  unfold statCell
  cases FirstOrder.MemoCache.Keyed.cacheRead
      (FirstOrder.List.decode (meaning table tableSafe input).1)
      (meaning at_ atSafe input) with
  | inl held =>
      exact Safe.Values.var_apply Var.head (Safe.var _) (held, input)
  | inr unitVal =>
      change meaning ((Phrase.projectSecond table).weaken .unit) _ (unitVal, input) = _
      rw [Safe.Meaning.weaken (bound := .unit) (Phrase.projectSecond table)
          (Safe.projectSecond tableSafe) _ unitVal input,
        Safe.Rules.projectSecond_apply _ _ tableSafe]
      rfl

theorem statWrite_apply [DecidableEq (space key).Carrier] {context : Ctx} (keyType : Key key)
    (at_ : Val context key) (cell : Val context stat) (table : Val context (StatTable key stat))
    (atSafe : Safe at_ Measure.Set.univ) (cellSafe : Safe cell Measure.Set.univ)
    (tableSafe : Safe table Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (statWrite keyType at_ cell table) (statWrite_safe keyType atSafe cellSafe tableSafe)
        input =
      statStore (meaning at_ atSafe input) (meaning table tableSafe input)
        (meaning cell cellSafe input) := by
  refine (Safe.Rules.pair_apply _ _ _
    (KeyedStore.writeOver_safe keyType atSafe cellSafe (Safe.projectFirst tableSafe))
    (Safe.projectSecond tableSafe) input).trans ?_
  rw [KeyedStore.writeOver_apply keyType atSafe cellSafe (Safe.projectFirst tableSafe),
    Safe.Rules.projectFirst_apply _ _ tableSafe,
    Safe.Rules.projectSecond_apply _ _ tableSafe]
  rfl

theorem tableCell_move_liftStat (keyType : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)
    (F : CellFamily stat value obs) [DecidableEq (space key).Carrier]
    (table : (space (StatTable key stat)).Carrier) (at_ : (space key).Carrier)
    (observation : (space obs).Carrier) (k : (space key).Carrier) :
    tableCell keyType
        (liftStat (value := value) (statStore at_ table (F.moveAt observation (statCell table at_))))
        k =
      tableCell keyType
        ((F.table keyType valueEvidence).moveAt (at_, observation) (liftStat table)) k := by
  rw [tableCell_liftStat, table_moveAt, tableGet_apply, tableCell_liftStat]
  by_cases here : k = at_
  · rw [here, statCell_store_same, tableCell_write_same]
    rfl
  · rw [statCell_store_other _ _ _ _ here, tableCell_write_other _ _ _ _ _ here,
      tableCell_liftStat]

theorem table_weightAt_liftStat (keyType : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)
    (F : CellFamily stat value obs) [DecidableEq (space key).Carrier]
    (table : (space (StatTable key stat)).Carrier) (at_ : (space key).Carrier)
    (observation : (space obs).Carrier) :
    (F.table keyType valueEvidence).weightAt (at_, observation) (liftStat table) =
      F.weightAt observation (statCell table at_) := by
  rw [table_weightAt, tableGet_apply, tableCell_liftStat]
  rfl

end StatTable

section TableFold

variable {key stat value obs : Ty}

/-- Substitution binding `statRead` and observation from `(acc, entry, context)`. -/
def statStepSubst {context : Ctx} {acc : Ty} (keyType : Key key)
    (readTable : Val (acc :: .product key obs :: context) (StatTable key stat)) :
    Substitution [stat, obs] (acc :: .product key obs :: context) :=
  (Assignment.cons (target := acc :: .product key obs :: context)
    (ch% entry, acc ⊢ statRead keyType readTable entry.1)
    (.cons (ch% entry, acc ⊢ entry.2) .nil)).substitution

theorem statStepSubst_safe {context : Ctx} {acc : Ty} (keyType : Key key)
    {readTable : Val (acc :: .product key obs :: context) (StatTable key stat)}
    (readSafe : Safe readTable Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      Safe (statStepSubst keyType readTable boundVar) Measure.Set.univ
  | _, .head => statRead_safe keyType readSafe (Safe.projectFirst (Safe.var _))
  | _, .tail .head => Safe.projectSecond (Safe.var _)

theorem statStepSubst_admits {context : Ctx} {acc : Ty} (keyType : Key key)
    {readTable : Val (acc :: .product key obs :: context) (StatTable key stat)}
    (statTotal : stat.total = true) (obsTotal : obs.total = true) (readPure : Core.Pure readTable) :
    Substitution.Admits (statStepSubst keyType readTable)
  | _, .head, _ =>
      statRead_pure keyType statTotal readPure
        (fst_pure keyType.total obsTotal (var_pure _ (product_total keyType.total obsTotal)))
  | _, .tail .head, _ =>
      snd_pure keyType.total obsTotal (var_pure _ (product_total keyType.total obsTotal))

/-- Computable direct `ℝ≥0 × StatTable` accumulator fold step from explicit `weight` and `move` terms. -/
@[reducible] def statStepOps {context : Ctx} (keyType : Key key)
    (weight : Val [stat, obs] (.real .nonneg)) (move : Val [stat, obs] stat) :
    Val (.product (.real .nonneg) (StatTable key stat) :: .product key obs :: context)
      (.product (.real .nonneg) (StatTable key stat)) :=
  ch% entry, acc ⊢
    (acc.1 * weight entry.2 (statRead keyType acc.2 entry.1),
      statWrite keyType entry.1 (move entry.2 (statRead keyType acc.2 entry.1)) acc.2)

/-- Computable direct `ℝ≥0 × StatTable` fold over a list of `(key, obs)` pairs. -/
@[reducible] def statFoldOps {context : Ctx} (keyType : Key key)
    (weight : Val [stat, obs] (.real .nonneg)) (move : Val [stat, obs] stat)
    (init : Val context (StatTable key stat))
    (pairs : Val context (.list (.product key obs))) :
    Val context (.product (.real .nonneg) (StatTable key stat)) :=
  ch% foldr (fun entry acc => statStepOps keyType weight move) (1, init) pairs

/-- Computable direct `ℝ≥0 × StatTable` fold over masked `(mask, (key, obs))` entries. -/
@[reducible] def maskedStatFoldOps {context : Ctx} (keyType : Key key)
    (weight : Val [stat, obs] (.real .nonneg)) (move : Val [stat, obs] stat)
    (init : Val context (StatTable key stat))
    (entries : Val context (.list (.product .bool (.product key obs)))) :
    Val context (.product (.real .nonneg) (StatTable key stat)) :=
  ch%
    foldr (fun entry acc =>
      if entry.1 then
        (fun (item : key × obs) (state : ℝ≥0 × StatTable key stat) =>
          statStepOps keyType weight move) entry.2 acc
      else acc) (1, init) entries

/-- Direct `ℝ≥0 × StatTable` accumulator fold step for one `(key, obs)` pair. -/
@[reducible] def statStepCode {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs) :
    Val (.product (.real .nonneg) (StatTable key stat) :: .product key obs :: context)
      (.product (.real .nonneg) (StatTable key stat)) :=
  statStepOps keyType F.weight F.move

/-- Direct `ℝ≥0 × StatTable` fold over a list of `(key, obs)` pairs. -/
@[reducible] def statFoldCode {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    (init : Val context (StatTable key stat))
    (pairs : Val context (.list (.product key obs))) :
    Val context (.product (.real .nonneg) (StatTable key stat)) :=
  statFoldOps keyType F.weight F.move init pairs

/-- Direct `ℝ≥0 × StatTable` fold over masked `(mask, (key, obs))` entries. -/
@[reducible] def maskedStatFoldCode {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    (init : Val context (StatTable key stat))
    (entries : Val context (.list (.product .bool (.product key obs)))) :
    Val context (.product (.real .nonneg) (StatTable key stat)) :=
  maskedStatFoldOps keyType F.weight F.move init entries

theorem statStepCode_safe {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs) :
    Safe (statStepCode (context := context) keyType F) Measure.Set.univ :=
  Safe.pair
    (Safe.binary _ (Safe.projectFirst (Safe.var _))
      (Safe.subst _ _ (statStepSubst_safe keyType (Safe.projectSecond (Safe.var _))) F.weightSafe))
    (statWrite_safe keyType (Safe.projectFirst (Safe.var _))
      (Safe.subst _ _ (statStepSubst_safe keyType (Safe.projectSecond (Safe.var _))) F.moveSafe)
      (Safe.projectSecond (Safe.var _)))

theorem statFoldCode_safe {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    {init : Val context (StatTable key stat)} {pairs : Val context (.list (.product key obs))}
    (initSafe : Safe init Measure.Set.univ) (pairsSafe : Safe pairs Measure.Set.univ) :
    Safe (statFoldCode keyType F init pairs) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (statStepCode_safe keyType F)))
    (Safe.pair (Safe.literal _ _) initSafe) pairsSafe

theorem maskedStatFoldCode_safe {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    {init : Val context (StatTable key stat)}
    {entries : Val context (.list (.product .bool (.product key obs)))}
    (initSafe : Safe init Measure.Set.univ) (entriesSafe : Safe entries Measure.Set.univ) :
    Safe (maskedStatFoldCode keyType F init entries) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.ite (Safe.projectFirst (Safe.var _))
      (Safe.app (Safe.app (Safe.lam (Safe.lam (statStepCode_safe keyType F)))
        (Safe.projectSecond (Safe.var _))) (Safe.var _))
      (Safe.var _))))
    (Safe.pair (Safe.literal _ _) initSafe) entriesSafe

theorem statStepCode_pure {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    (statTotal : stat.total = true) (obsTotal : obs.total = true)
    (weightPure : Core.Pure F.weight) (movePure : Core.Pure F.move) :
    Core.Pure (statStepCode (context := context) keyType F) := by
  have tblTotal : (StatTable key stat).total = true :=
    product_total (listTy_total _ (product_total keyType.total statTotal)) statTotal
  have accTotal : (Ty.product (.real .nonneg) (StatTable key stat)).total = true :=
    product_total rfl tblTotal
  have pairTotal : (Ty.product key obs).total = true := product_total keyType.total obsTotal
  have tblPure : Core.Pure (Phrase.projectSecond (Phrase.var Var.head) :
      Val (.product (.real .nonneg) (StatTable key stat) :: .product key obs :: context)
        (StatTable key stat)) :=
    snd_pure rfl tblTotal (var_pure _ accTotal)
  have admits : Substitution.Admits (statStepSubst keyType
      (Phrase.projectSecond (Phrase.var Var.head) :
        Val (.product (.real .nonneg) (StatTable key stat) :: .product key obs :: context)
          (StatTable key stat))) :=
    statStepSubst_admits keyType statTotal obsTotal tblPure
  have wPure : Core.Pure (F.weight.subst (statStepSubst keyType (.projectSecond (.var .head)))) :=
    Phrase.admitted_subst _ admits weightPure
  have mPure : Core.Pure (F.move.subst (statStepSubst keyType (.projectSecond (.var .head)))) :=
    Phrase.admitted_subst _ admits movePure
  have mulPure : Core.Pure (Phrase.binary (.mul (rfl : Domain.mulRow .nonneg .nonneg = some .nonneg))
      (Phrase.projectFirst (.var .head))
      (F.weight.subst (statStepSubst keyType (.projectSecond (.var .head)))) :
        Val (.product (.real .nonneg) (StatTable key stat) :: .product key obs :: context)
          (.real .nonneg)) := by
    simp [Core.Pure, Phrase.admitted, phrase_walk, tblTotal, accTotal, wPure]
    rfl
  have wrPure := statWrite_pure keyType statTotal
    (fst_pure keyType.total obsTotal (var_pure (.tail .head) pairTotal)) mPure tblPure
  exact pair_pure mulPure wrPure

theorem statFoldCode_pure {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    {init : Val context (StatTable key stat)} {pairs : Val context (.list (.product key obs))}
    (statTotal : stat.total = true) (obsTotal : obs.total = true)
    (weightPure : Core.Pure F.weight) (movePure : Core.Pure F.move)
    (initPure : Core.Pure init) (pairsPure : Core.Pure pairs) :
    Core.Pure (statFoldCode keyType F init pairs) := by
  have tblTotal : (StatTable key stat).total = true :=
    product_total (listTy_total _ (product_total keyType.total statTotal)) statTotal
  have pairTotal : (Ty.product key obs).total = true := product_total keyType.total obsTotal
  have accTotal : (Ty.product (.real .nonneg) (StatTable key stat)).total = true :=
    product_total rfl tblTotal
  exact foldValue_pure_of
    (lam_pure pairTotal (arrow_total accTotal accTotal)
      (lam_pure accTotal accTotal
        (statStepCode_pure keyType F statTotal obsTotal weightPure movePure)))
    (pair_pure rfl initPure) pairsPure

theorem maskedStatFoldCode_pure {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    {init : Val context (StatTable key stat)}
    {entries : Val context (.list (.product .bool (.product key obs)))}
    (statTotal : stat.total = true) (obsTotal : obs.total = true)
    (weightPure : Core.Pure F.weight) (movePure : Core.Pure F.move)
    (initPure : Core.Pure init) (entriesPure : Core.Pure entries) :
    Core.Pure (maskedStatFoldCode keyType F init entries) := by
  have tblTotal : (StatTable key stat).total = true :=
    product_total (listTy_total _ (product_total keyType.total statTotal)) statTotal
  have pairTotal : (Ty.product key obs).total = true := product_total keyType.total obsTotal
  have entryTotal : (Ty.product .bool (.product key obs)).total = true := product_total rfl pairTotal
  have accTotal : (Ty.product (.real .nonneg) (StatTable key stat)).total = true :=
    product_total rfl tblTotal
  have innerStep : Core.Pure (Phrase.lam (Phrase.lam (statStepCode
      (context := .product (.real .nonneg) (StatTable key stat) ::
        .product .bool (.product key obs) :: context) keyType F))) :=
    lam_pure pairTotal (arrow_total accTotal accTotal)
      (lam_pure accTotal accTotal
        (statStepCode_pure keyType F statTotal obsTotal weightPure movePure))
  exact foldValue_pure_of
    (lam_pure entryTotal (arrow_total accTotal accTotal)
      (lam_pure accTotal accTotal
        (ite_pure (fst_pure rfl pairTotal (var_pure _ entryTotal))
          (app_pure (app_pure innerStep (snd_pure rfl pairTotal (var_pure _ entryTotal)))
            (var_pure _ accTotal))
          (var_pure _ accTotal))))
    (pair_pure rfl initPure) entriesPure

private theorem statStepCode_apply [DecidableEq (space key).Carrier] {context : Ctx}
    (keyType : Key key) (F : CellFamily stat value obs)
    (input : (environment context).Carrier) (entry : (space (.product key obs)).Carrier)
    (acc : (space (.product (.real .nonneg) (StatTable key stat))).Carrier) :
    meaning (statStepCode keyType F) (statStepCode_safe keyType F) (acc, (entry, input)) =
      (Real.NNReal.mul acc.1
          (meaning F.weight F.weightSafe (statCell acc.2 entry.1, (entry.2, ()))),
        statStore entry.1 acc.2
          (meaning F.move F.moveSafe (statCell acc.2 entry.1, (entry.2, ())))) := by
  have tblSafe : Safe (Phrase.projectSecond (Phrase.var Var.head) :
      Val (.product (.real .nonneg) (StatTable key stat) :: .product key obs :: context)
        (StatTable key stat)) Measure.Set.univ := Safe.projectSecond (Safe.var _)
  have sImages : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      Safe (statStepSubst keyType (Phrase.projectSecond (Phrase.var Var.head)) boundVar)
        Measure.Set.univ :=
    statStepSubst_safe keyType tblSafe
  have agree : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      meaning (statStepSubst keyType (.projectSecond (.var .head)) boundVar) (sImages boundVar)
          (acc, (entry, input)) =
        lookup boundVar (statCell acc.2 entry.1, (entry.2, ()))
    | _, .head => by
        refine (statRead_apply keyType (.projectSecond (.var .head)) (.projectFirst (.var (.tail .head)))
          tblSafe (Safe.projectFirst (Safe.var _)) (acc, (entry, input))).trans ?_
        rw [Safe.Rules.projectSecond_apply _ _ (Safe.var _),
          Safe.Rules.projectFirst_apply _ _ (Safe.var _),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
    | _, .tail .head => by
        refine (Safe.Rules.projectSecond_apply (.var (.tail .head)) _ (Safe.var _)
          (acc, (entry, input))).trans ?_
        rw [Safe.Values.var_apply]
        rfl
  have wEq := subst_at F.weight F.weightSafe _ sImages (Safe.subst _ _ sImages F.weightSafe)
    (acc, (entry, input)) (statCell acc.2 entry.1, (entry.2, ())) agree
  have mEq := subst_at F.move F.moveSafe _ sImages (Safe.subst _ _ sImages F.moveSafe)
    (acc, (entry, input)) (statCell acc.2 entry.1, (entry.2, ())) agree
  refine (Safe.Rules.pair_apply _ _ _
    (Safe.binary _ (Safe.projectFirst (Safe.var _)) (Safe.subst _ _ sImages F.weightSafe))
    (statWrite_safe keyType (Safe.projectFirst (Safe.var _)) (Safe.subst _ _ sImages F.moveSafe) tblSafe)
    (acc, (entry, input))).trans ?_
  rw [Safe.Values.binary_apply _ _ _ _ (Safe.projectFirst (Safe.var _))
      (Safe.subst _ _ sImages F.weightSafe),
    Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply, wEq,
    statWrite_apply keyType _ _ _ (Safe.projectFirst (Safe.var _))
      (Safe.subst _ _ sImages F.moveSafe) tblSafe,
    Safe.Rules.projectFirst_apply _ _ (Safe.var _),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply, mEq]
  rfl

private theorem foldr_statStep [DecidableEq (space key).Carrier] (keyType : Key key)
    (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs) :
    ∀ (pairs : List (space (.product key obs)).Carrier)
      (init : (space (StatTable key stat)).Carrier),
      let step := fun (entry : (space (.product key obs)).Carrier)
          (acc : (space (.product (.real .nonneg) (StatTable key stat))).Carrier) =>
        (Real.NNReal.mul acc.1
            (meaning F.weight F.weightSafe (statCell acc.2 entry.1, (entry.2, ()))),
          statStore entry.1 acc.2
            (meaning F.move F.moveSafe (statCell acc.2 entry.1, (entry.2, ()))))
      let res := pairs.foldr step (Real.NNReal.one, init)
      Real.ENNReal.finite res.1 =
          (F.table keyType valueEvidence).evidenceOver pairs.reverse (liftStat init) ∧
        ∀ k, tableCell keyType (liftStat (value := value) res.2) k =
          tableCell keyType ((F.table keyType valueEvidence).movesAt pairs.reverse (liftStat init)) k
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | ⟨at_, obs_⟩ :: rest, init => by
      obtain ⟨ihW, ihS⟩ := foldr_statStep keyType valueEvidence F rest init
      simp only [List.foldr_cons, List.reverse_cons]
      constructor
      · rw [evidenceOver_append, ← ihW,
          ← table_evidenceOver_congr keyType valueEvidence F [(at_, obs_)] ihS]
        simp only [CellFamily.evidenceOver, Real.ENNReal.mul_one]
        rw [table_weightAt_liftStat]
        exact (Real.ENNReal.finite_mul_finite _ _).symm
      · intro k
        rw [movesAt_append]
        simp only [CellFamily.movesAt]
        refine (tableCell_move_liftStat keyType valueEvidence F _ at_ obs_ k).trans ?_
        exact F.table_moveAt_congr keyType valueEvidence ihS at_ obs_ k

/-- Direct `statFoldCode` computes exact `evidenceOver` (in `ENNReal`) and `movesAt` (cellwise). -/
@[trust_claim] theorem statFoldCode_apply [DecidableEq (space key).Carrier] {context : Ctx}
    (keyType : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)
    (F : CellFamily stat value obs) (absorbs : F.Absorbs)
    (init : Val context (StatTable key stat)) (pairs : Val context (.list (.product key obs)))
    (initSafe : Safe init Measure.Set.univ) (pairsSafe : Safe pairs Measure.Set.univ)
    (input : (environment context).Carrier) :
    let res := meaning (statFoldCode keyType F init pairs)
      (statFoldCode_safe keyType F initSafe pairsSafe) input
    let decoded := FirstOrder.List.decode (meaning pairs pairsSafe input)
    let initVal := meaning init initSafe input
    Real.ENNReal.finite res.1 =
        (F.table keyType valueEvidence).evidenceOver decoded (liftStat initVal) ∧
      ∀ k, tableCell keyType (liftStat (value := value) res.2) k =
        tableCell keyType
          ((F.table keyType valueEvidence).movesAt decoded.reverse (liftStat initVal)) k := by
  have stepSafe := statStepCode_safe (context := context) keyType F
  have initPairSafe : Safe (Phrase.pair (.literal (.real .nonneg) ⟨1, by decide⟩) init)
      Measure.Set.univ := Safe.pair (Safe.literal _ _) initSafe
  have evaluated : meaning (statFoldCode keyType F init pairs)
      (statFoldCode_safe keyType F initSafe pairsSafe) input = _ :=
    Safe.Values.listFold_apply _ _ pairs
      (statFoldCode_safe keyType F initSafe pairsSafe)
      (Safe.lam (Safe.lam stepSafe)) initPairSafe pairsSafe input
  have stepEq :
      (fun entry acc => meaning (.lam (.lam (statStepCode keyType F)))
          (Safe.lam (Safe.lam stepSafe)) input entry acc) =
        fun entry acc =>
          (Real.NNReal.mul acc.1
              (meaning F.weight F.weightSafe (statCell acc.2 entry.1, (entry.2, ()))),
            statStore entry.1 acc.2
              (meaning F.move F.moveSafe (statCell acc.2 entry.1, (entry.2, ())))) := by
    funext entry acc
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam stepSafe)) (Safe.lam stepSafe) input entry,
      Safe.Values.lam_apply _ (Safe.lam stepSafe) stepSafe (entry, input) acc]
    exact statStepCode_apply keyType F input entry acc
  have initEq : meaning (Phrase.pair (.literal (.real .nonneg) ⟨1, by decide⟩) init)
      initPairSafe input = (Real.NNReal.one, meaning init initSafe input) := by
    rw [Safe.Rules.pair_apply _ _ _ (Safe.literal _ _) initSafe, Safe.Rules.literal_apply]
    exact Prod.ext Real.NNReal.ofRat_one rfl
  rw [stepEq, initEq] at evaluated
  obtain ⟨wEq, sEq⟩ := foldr_statStep keyType valueEvidence F
    (FirstOrder.List.decode (meaning pairs pairsSafe input)) (meaning init initSafe input)
  refine ⟨?_, ?_⟩
  · change Real.ENNReal.finite (meaning (statFoldCode keyType F init pairs) _ input).1 = _
    rw [evaluated, wEq]
    exact evidenceOver_reverse (F.table keyType valueEvidence)
      (F.table_absorbs keyType valueEvidence absorbs) _ _
  · intro k
    change tableCell keyType (liftStat (meaning (statFoldCode keyType F init pairs) _ input).2) k = _
    rw [evaluated]
    exact sEq k

/-- Extract active `(key, obs)` pairs from masked `(mask, (key, obs))` entries. -/
def activePairs {α : Type} (entries : List (Bool × α)) : List α :=
  (entries.filter Prod.fst).map Prod.snd

private theorem activePairs_cons_false {α : Type} (a : α) (rest : List (Bool × α)) :
    activePairs ((false, a) :: rest) = activePairs rest :=
  rfl

private theorem activePairs_cons_true {α : Type} (a : α) (rest : List (Bool × α)) :
    activePairs ((true, a) :: rest) = a :: activePairs rest :=
  rfl

private theorem foldr_maskedStatStep [DecidableEq (space key).Carrier] (keyType : Key key)
    (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs) :
    ∀ (entries : List (Bool × (space (.product key obs)).Carrier))
      (init : (space (StatTable key stat)).Carrier),
      let step := fun (entry : Bool × (space (.product key obs)).Carrier)
          (acc : (space (.product (.real .nonneg) (StatTable key stat))).Carrier) =>
        cond entry.1
          (Real.NNReal.mul acc.1
              (meaning F.weight F.weightSafe (statCell acc.2 entry.2.1, (entry.2.2, ()))),
            statStore entry.2.1 acc.2
              (meaning F.move F.moveSafe (statCell acc.2 entry.2.1, (entry.2.2, ()))))
          acc
      let res := entries.foldr step (Real.NNReal.one, init)
      Real.ENNReal.finite res.1 =
          (F.table keyType valueEvidence).evidenceOver (activePairs entries).reverse (liftStat init) ∧
        ∀ k, tableCell keyType (liftStat (value := value) res.2) k =
          tableCell keyType
            ((F.table keyType valueEvidence).movesAt (activePairs entries).reverse (liftStat init)) k
  | [], _ => ⟨rfl, fun _ => rfl⟩
  | ⟨false, _⟩ :: rest, init => by
      simp only [List.foldr_cons, Bool.cond_false, activePairs_cons_false]
      exact foldr_maskedStatStep keyType valueEvidence F rest init
  | ⟨true, ⟨at_, obs_⟩⟩ :: rest, init => by
      obtain ⟨ihW, ihS⟩ := foldr_maskedStatStep keyType valueEvidence F rest init
      simp only [List.foldr_cons, Bool.cond_true, activePairs_cons_true, List.reverse_cons]
      constructor
      · rw [evidenceOver_append, ← ihW,
          ← table_evidenceOver_congr keyType valueEvidence F [(at_, obs_)] ihS]
        simp only [CellFamily.evidenceOver, Real.ENNReal.mul_one]
        rw [table_weightAt_liftStat]
        exact (Real.ENNReal.finite_mul_finite _ _).symm
      · intro k
        rw [movesAt_append]
        simp only [CellFamily.movesAt]
        refine (tableCell_move_liftStat keyType valueEvidence F _ at_ obs_ k).trans ?_
        exact F.table_moveAt_congr keyType valueEvidence ihS at_ obs_ k

/-- Masked `maskedStatFoldCode` computes exact `evidenceOver` and `movesAt` over active entries. -/
@[trust_claim] theorem maskedStatFoldCode_apply [DecidableEq (space key).Carrier] {context : Ctx}
    (keyType : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)
    (F : CellFamily stat value obs) (absorbs : F.Absorbs)
    (init : Val context (StatTable key stat))
    (entries : Val context (.list (.product .bool (.product key obs))))
    (initSafe : Safe init Measure.Set.univ) (entriesSafe : Safe entries Measure.Set.univ)
    (input : (environment context).Carrier) :
    let res := meaning (maskedStatFoldCode keyType F init entries)
      (maskedStatFoldCode_safe keyType F initSafe entriesSafe) input
    let active := activePairs (FirstOrder.List.decode (meaning entries entriesSafe input))
    let initVal := meaning init initSafe input
    Real.ENNReal.finite res.1 =
        (F.table keyType valueEvidence).evidenceOver active (liftStat initVal) ∧
      ∀ k, tableCell keyType (liftStat (value := value) res.2) k =
        tableCell keyType
          ((F.table keyType valueEvidence).movesAt active.reverse (liftStat initVal)) k := by
  have innerSafe := statStepCode_safe
    (context := .product (.real .nonneg) (StatTable key stat) ::
      .product .bool (.product key obs) :: context) keyType F
  have stepBodySafe : Safe (Phrase.ite (.projectFirst (.var (.tail .head)))
      (.app (.app (.lam (.lam (statStepCode keyType F)))
        (.projectSecond (.var (.tail .head)))) (.var .head)) (.var .head) :
      Val (.product (.real .nonneg) (StatTable key stat) ::
        .product .bool (.product key obs) :: context)
        (.product (.real .nonneg) (StatTable key stat))) Measure.Set.univ :=
    Safe.ite (Safe.projectFirst (Safe.var _))
      (Safe.app (Safe.app (Safe.lam (Safe.lam innerSafe))
        (Safe.projectSecond (Safe.var _))) (Safe.var _))
      (Safe.var _)
  have initPairSafe : Safe (Phrase.pair (.literal (.real .nonneg) ⟨1, by decide⟩) init)
      Measure.Set.univ := Safe.pair (Safe.literal _ _) initSafe
  have evaluated : meaning (maskedStatFoldCode keyType F init entries)
      (maskedStatFoldCode_safe keyType F initSafe entriesSafe) input = _ :=
    Safe.Values.listFold_apply _ _ entries
      (maskedStatFoldCode_safe keyType F initSafe entriesSafe)
      (Safe.lam (Safe.lam stepBodySafe)) initPairSafe entriesSafe input
  have stepEq :
      (fun entry acc => meaning _ (Safe.lam (Safe.lam stepBodySafe)) input entry acc) =
        fun entry acc => cond entry.1
          (Real.NNReal.mul acc.1
              (meaning F.weight F.weightSafe (statCell acc.2 entry.2.1, (entry.2.2, ()))),
            statStore entry.2.1 acc.2
              (meaning F.move F.moveSafe (statCell acc.2 entry.2.1, (entry.2.2, ()))))
          acc := by
    funext entry acc
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam stepBodySafe)) (Safe.lam stepBodySafe)
        input entry,
      Safe.Values.lam_apply _ (Safe.lam stepBodySafe) stepBodySafe (entry, input) acc,
      Safe.Values.ite_apply _ _ _ stepBodySafe (Safe.projectFirst (Safe.var _))
        (Safe.app (Safe.app (Safe.lam (Safe.lam innerSafe))
          (Safe.projectSecond (Safe.var _))) (Safe.var _))
        (Safe.var _),
      Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply,
      Safe.Values.app_apply _ _ _
        (Safe.app (Safe.lam (Safe.lam innerSafe)) (Safe.projectSecond (Safe.var _))) (Safe.var _),
      Safe.Values.app_apply _ _ _ (Safe.lam (Safe.lam innerSafe)) (Safe.projectSecond (Safe.var _)),
      Safe.Values.lam_apply _ (Safe.lam (Safe.lam innerSafe)) (Safe.lam innerSafe),
      Safe.Values.lam_apply _ (Safe.lam innerSafe) innerSafe,
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
    exact congrArg (fun branch => cond entry.1 branch acc)
      (statStepCode_apply
        (context := .product (.real .nonneg) (StatTable key stat) ::
          .product .bool (.product key obs) :: context)
        keyType F (acc, (entry, input)) entry.2 acc)
  have initEq : meaning (Phrase.pair (.literal (.real .nonneg) ⟨1, by decide⟩) init)
      initPairSafe input = (Real.NNReal.one, meaning init initSafe input) := by
    rw [Safe.Rules.pair_apply _ _ _ (Safe.literal _ _) initSafe, Safe.Rules.literal_apply]
    exact Prod.ext Real.NNReal.ofRat_one rfl
  rw [stepEq, initEq] at evaluated
  obtain ⟨wEq, sEq⟩ := foldr_maskedStatStep keyType valueEvidence F
    (FirstOrder.List.decode (meaning entries entriesSafe input)) (meaning init initSafe input)
  refine ⟨?_, ?_⟩
  · change Real.ENNReal.finite (meaning (maskedStatFoldCode keyType F init entries) _ input).1 = _
    rw [evaluated]
    exact wEq.trans (evidenceOver_reverse (F.table keyType valueEvidence)
      (F.table_absorbs keyType valueEvidence absorbs) _ _)
  · intro k
    change tableCell keyType
      (liftStat (meaning (maskedStatFoldCode keyType F init entries) _ input).2) k = _
    rw [evaluated]
    exact sEq k

/-- Pure semantic fold updating a `StatTable` over masked `(key, obs)` entries. -/
noncomputable def maskedStatFoldSnd [DecidableEq (space key).Carrier]
    (F : CellFamily stat value obs)
    (entries : List (Bool × (space (.product key obs)).Carrier))
    (init : (space (StatTable key stat)).Carrier) :
    (space (StatTable key stat)).Carrier :=
  entries.foldr
    (fun entry tbl => cond entry.1
      (statStore entry.2.1 tbl (meaning F.move F.moveSafe (statCell tbl entry.2.1, (entry.2.2, ()))))
      tbl)
    init

theorem maskedStatFoldSnd_append [DecidableEq (space key).Carrier]
    (F : CellFamily stat value obs)
    (left right : List (Bool × (space (.product key obs)).Carrier))
    (init : (space (StatTable key stat)).Carrier) :
    maskedStatFoldSnd F (left ++ right) init =
      maskedStatFoldSnd F left (maskedStatFoldSnd F right init) :=
  List.foldr_append

/-- Exact table component of `maskedStatFoldCode`, enabling exact composition across batches. -/
@[trust_claim] theorem maskedStatFoldCode_snd [DecidableEq (space key).Carrier] {context : Ctx}
    (keyType : Key key) (F : CellFamily stat value obs)
    (init : Val context (StatTable key stat))
    (entries : Val context (.list (.product .bool (.product key obs))))
    (initSafe : Safe init Measure.Set.univ) (entriesSafe : Safe entries Measure.Set.univ)
    (input : (environment context).Carrier) :
    (meaning (maskedStatFoldCode keyType F init entries)
        (maskedStatFoldCode_safe keyType F initSafe entriesSafe) input).2 =
      maskedStatFoldSnd F
        (FirstOrder.List.decode (meaning entries entriesSafe input))
        (meaning init initSafe input) := by
  have innerSafe := statStepCode_safe
    (context := .product (.real .nonneg) (StatTable key stat) ::
      .product .bool (.product key obs) :: context) keyType F
  have stepBodySafe : Safe (Phrase.ite (.projectFirst (.var (.tail .head)))
      (.app (.app (.lam (.lam (statStepCode keyType F)))
        (.projectSecond (.var (.tail .head)))) (.var .head)) (.var .head) :
      Val (.product (.real .nonneg) (StatTable key stat) ::
        .product .bool (.product key obs) :: context)
        (.product (.real .nonneg) (StatTable key stat))) Measure.Set.univ :=
    Safe.ite (Safe.projectFirst (Safe.var _))
      (Safe.app (Safe.app (Safe.lam (Safe.lam innerSafe))
        (Safe.projectSecond (Safe.var _))) (Safe.var _))
      (Safe.var _)
  have initPairSafe : Safe (Phrase.pair (.literal (.real .nonneg) ⟨1, by decide⟩) init)
      Measure.Set.univ := Safe.pair (Safe.literal _ _) initSafe
  have evaluated : meaning (maskedStatFoldCode keyType F init entries)
      (maskedStatFoldCode_safe keyType F initSafe entriesSafe) input = _ :=
    Safe.Values.listFold_apply _ _ entries
      (maskedStatFoldCode_safe keyType F initSafe entriesSafe)
      (Safe.lam (Safe.lam stepBodySafe)) initPairSafe entriesSafe input
  have stepEq :
      (fun entry acc => meaning _ (Safe.lam (Safe.lam stepBodySafe)) input entry acc) =
        fun entry acc => cond entry.1
          (Real.NNReal.mul acc.1
              (meaning F.weight F.weightSafe (statCell acc.2 entry.2.1, (entry.2.2, ()))),
            statStore entry.2.1 acc.2
              (meaning F.move F.moveSafe (statCell acc.2 entry.2.1, (entry.2.2, ()))))
          acc := by
    funext entry acc
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam stepBodySafe)) (Safe.lam stepBodySafe)
        input entry,
      Safe.Values.lam_apply _ (Safe.lam stepBodySafe) stepBodySafe (entry, input) acc,
      Safe.Values.ite_apply _ _ _ stepBodySafe (Safe.projectFirst (Safe.var _))
        (Safe.app (Safe.app (Safe.lam (Safe.lam innerSafe))
          (Safe.projectSecond (Safe.var _))) (Safe.var _))
        (Safe.var _),
      Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply,
      Safe.Values.app_apply _ _ _
        (Safe.app (Safe.lam (Safe.lam innerSafe)) (Safe.projectSecond (Safe.var _))) (Safe.var _),
      Safe.Values.app_apply _ _ _ (Safe.lam (Safe.lam innerSafe)) (Safe.projectSecond (Safe.var _)),
      Safe.Values.lam_apply _ (Safe.lam (Safe.lam innerSafe)) (Safe.lam innerSafe),
      Safe.Values.lam_apply _ (Safe.lam innerSafe) innerSafe,
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
    exact congrArg (fun branch => cond entry.1 branch acc)
      (statStepCode_apply
        (context := .product (.real .nonneg) (StatTable key stat) ::
          .product .bool (.product key obs) :: context)
        keyType F (acc, (entry, input)) entry.2 acc)
  have initEq : meaning (Phrase.pair (.literal (.real .nonneg) ⟨1, by decide⟩) init)
      initPairSafe input = (Real.NNReal.one, meaning init initSafe input) := by
    rw [Safe.Rules.pair_apply _ _ _ (Safe.literal _ _) initSafe, Safe.Rules.literal_apply]
    exact Prod.ext Real.NNReal.ofRat_one rfl
  rw [evaluated, stepEq, initEq]
  have hSnd : ∀ (es : List (Bool × (space (.product key obs)).Carrier))
      (w : Real.NNReal) (tbl : (space (StatTable key stat)).Carrier),
      (es.foldr (fun entry acc => cond entry.1
          (Real.NNReal.mul acc.1
              (meaning F.weight F.weightSafe (statCell acc.2 entry.2.1, (entry.2.2, ()))),
            statStore entry.2.1 acc.2
              (meaning F.move F.moveSafe (statCell acc.2 entry.2.1, (entry.2.2, ()))))
          acc) (w, tbl)).2 =
        maskedStatFoldSnd F es tbl := by
    intro es
    induction es with
    | nil => intro _ _; rfl
    | cons entry rest ih =>
        intro w tbl
        simp only [List.foldr_cons, maskedStatFoldSnd]
        cases entry.1
        · exact ih w tbl
        · exact congrArg (fun t => statStore entry.2.1 t
            (meaning F.move F.moveSafe (statCell t entry.2.1, (entry.2.2, ())))) (ih w tbl)
  exact hSnd _ _ _

end TableFold

section LogTableFold

open Probability.Real Probability.Real.Construction Probability.Analysis
open RePPL.Inference.MCMC.LogWeight

export RePPL.Inference.MCMC.LogWeight (
  LogWeight logWeightOne logWeightMul logWeightDecode decodeLog
  logWeightMul_safe logWeightDecode_safe logWeightMul_pure logWeightDecode_pure
  logWeightCombine logWeightCombine_safe logWeightCombine_pure logWeightCombine_apply
  decodeLog_one logWeightMul_apply logWeightDecode_apply
)

variable {key stat value obs : Ty}

/-- Computable log-space step over `(LogWeight × StatTable)` from explicit `weight` and `move` terms. -/
@[reducible] def statLogStepOps {context : Ctx} (keyType : Key key)
    (weight : Val [stat, obs] (.real .nonneg)) (move : Val [stat, obs] stat) :
    Val (.product LogWeight (StatTable key stat) :: .product key obs :: context)
      (.product LogWeight (StatTable key stat)) :=
  ch% entry, acc ⊢
    (logWeightMul acc.1 (weight entry.2 (statRead keyType acc.2 entry.1)),
      statWrite keyType entry.1 (move entry.2 (statRead keyType acc.2 entry.1)) acc.2)

/-- Computable log-space fold over a list of `(key, obs)` pairs returning `(LogWeight × StatTable)`. -/
@[reducible] def statLogFoldOps {context : Ctx} (keyType : Key key)
    (weight : Val [stat, obs] (.real .nonneg)) (move : Val [stat, obs] stat)
    (init : Val context (StatTable key stat))
    (pairs : Val context (.list (.product key obs))) :
    Val context (.product LogWeight (StatTable key stat)) :=
  ch% foldr (fun entry acc => statLogStepOps keyType weight move) (logWeightOne, init) pairs

/-- Computable log-space fold over masked `(mask, (key, obs))` entries returning `(LogWeight × StatTable)`. -/
@[reducible] def maskedStatLogFoldOps {context : Ctx} (keyType : Key key)
    (weight : Val [stat, obs] (.real .nonneg)) (move : Val [stat, obs] stat)
    (init : Val context (StatTable key stat))
    (entries : Val context (.list (.product .bool (.product key obs)))) :
    Val context (.product LogWeight (StatTable key stat)) :=
  ch%
    foldr (fun entry acc =>
      if entry.1 then
        (fun (item : key × obs) (state : LogWeight × StatTable key stat) =>
          statLogStepOps keyType weight move) entry.2 acc
      else acc) (logWeightOne, init) entries

/-- Log-space step over `(LogWeight × StatTable)` for one `(key, obs)` pair. -/
@[reducible] def statLogStepCode {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs) :
    Val (.product LogWeight (StatTable key stat) :: .product key obs :: context)
      (.product LogWeight (StatTable key stat)) :=
  statLogStepOps keyType F.weight F.move

/-- Log-space fold over a list of `(key, obs)` pairs returning `(LogWeight × StatTable)`. -/
@[reducible] def statLogFoldCode {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    (init : Val context (StatTable key stat))
    (pairs : Val context (.list (.product key obs))) :
    Val context (.product LogWeight (StatTable key stat)) :=
  statLogFoldOps keyType F.weight F.move init pairs

/-- Log-space fold over masked `(mask, (key, obs))` entries returning `(LogWeight × StatTable)`. -/
@[reducible] def maskedStatLogFoldCode {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    (init : Val context (StatTable key stat))
    (entries : Val context (.list (.product .bool (.product key obs)))) :
    Val context (.product LogWeight (StatTable key stat)) :=
  maskedStatLogFoldOps keyType F.weight F.move init entries

theorem statLogStepCode_safe {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs) :
    Safe (statLogStepCode (context := context) keyType F) Measure.Set.univ :=
  Safe.pair
    (logWeightMul_safe (Safe.projectFirst (Safe.var _))
      (Safe.subst _ _ (statStepSubst_safe keyType (Safe.projectSecond (Safe.var _))) F.weightSafe))
    (statWrite_safe keyType (Safe.projectFirst (Safe.var _))
      (Safe.subst _ _ (statStepSubst_safe keyType (Safe.projectSecond (Safe.var _))) F.moveSafe)
      (Safe.projectSecond (Safe.var _)))

theorem statLogFoldCode_safe {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    {init : Val context (StatTable key stat)} {pairs : Val context (.list (.product key obs))}
    (initSafe : Safe init Measure.Set.univ) (pairsSafe : Safe pairs Measure.Set.univ) :
    Safe (statLogFoldCode keyType F init pairs) Measure.Set.univ :=
  Safe.listFold (Safe.lam (Safe.lam (statLogStepCode_safe keyType F)))
    (Safe.pair (Safe.pair (Safe.bool false) (Safe.literal _ _)) initSafe) pairsSafe

theorem maskedStatLogFoldCode_safe {context : Ctx} (keyType : Key key)
    (F : CellFamily stat value obs) {init : Val context (StatTable key stat)}
    {entries : Val context (.list (.product .bool (.product key obs)))}
    (initSafe : Safe init Measure.Set.univ) (entriesSafe : Safe entries Measure.Set.univ) :
    Safe (maskedStatLogFoldCode keyType F init entries) Measure.Set.univ :=
  Safe.listFold
    (Safe.lam (Safe.lam (Safe.ite (Safe.projectFirst (Safe.var _))
      (Safe.app (Safe.app (Safe.lam (Safe.lam (statLogStepCode_safe keyType F)))
        (Safe.projectSecond (Safe.var _))) (Safe.var _))
      (Safe.var _))))
    (Safe.pair (Safe.pair (Safe.bool false) (Safe.literal _ _)) initSafe) entriesSafe

theorem statLogStepCode_pure {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    (statTotal : stat.total = true) (obsTotal : obs.total = true)
    (weightPure : Core.Pure F.weight) (movePure : Core.Pure F.move) :
    Core.Pure (statLogStepCode (context := context) keyType F) := by
  have tblTotal : (StatTable key stat).total = true :=
    product_total (listTy_total _ (product_total keyType.total statTotal)) statTotal
  have lwTotal : LogWeight.total = true := product_total rfl rfl
  have accTotal : (Ty.product LogWeight (StatTable key stat)).total = true :=
    product_total lwTotal tblTotal
  have pairTotal : (Ty.product key obs).total = true := product_total keyType.total obsTotal
  have tblPure : Core.Pure (Phrase.projectSecond (Phrase.var Var.head) :
      Val (.product LogWeight (StatTable key stat) :: .product key obs :: context)
        (StatTable key stat)) :=
    snd_pure lwTotal tblTotal (var_pure _ accTotal)
  have lwPure : Core.Pure (Phrase.projectFirst (Phrase.var Var.head) :
      Val (.product LogWeight (StatTable key stat) :: .product key obs :: context) LogWeight) :=
    fst_pure lwTotal tblTotal (var_pure _ accTotal)
  have admits : Substitution.Admits (statStepSubst keyType
      (Phrase.projectSecond (Phrase.var Var.head) :
        Val (.product LogWeight (StatTable key stat) :: .product key obs :: context)
          (StatTable key stat))) :=
    statStepSubst_admits keyType statTotal obsTotal tblPure
  have wPure : Core.Pure (F.weight.subst (statStepSubst keyType (.projectSecond (.var .head)))) :=
    Phrase.admitted_subst _ admits weightPure
  have mPure : Core.Pure (F.move.subst (statStepSubst keyType (.projectSecond (.var .head)))) :=
    Phrase.admitted_subst _ admits movePure
  exact pair_pure (logWeightMul_pure lwPure wPure)
    (statWrite_pure keyType statTotal
      (fst_pure keyType.total obsTotal (var_pure _ pairTotal)) mPure tblPure)

theorem statLogFoldCode_pure {context : Ctx} (keyType : Key key) (F : CellFamily stat value obs)
    {init : Val context (StatTable key stat)} {pairs : Val context (.list (.product key obs))}
    (statTotal : stat.total = true) (obsTotal : obs.total = true)
    (weightPure : Core.Pure F.weight) (movePure : Core.Pure F.move)
    (initPure : Core.Pure init) (pairsPure : Core.Pure pairs) :
    Core.Pure (statLogFoldCode keyType F init pairs) := by
  have tblTotal : (StatTable key stat).total = true :=
    product_total (listTy_total _ (product_total keyType.total statTotal)) statTotal
  have pairTotal : (Ty.product key obs).total = true := product_total keyType.total obsTotal
  have accTotal : (Ty.product LogWeight (StatTable key stat)).total = true :=
    product_total (product_total rfl rfl) tblTotal
  exact foldValue_pure_of
    (lam_pure pairTotal (arrow_total accTotal accTotal)
      (lam_pure accTotal accTotal
        (statLogStepCode_pure keyType F statTotal obsTotal weightPure movePure)))
    (pair_pure (pair_pure rfl rfl) initPure) pairsPure

theorem maskedStatLogFoldCode_pure {context : Ctx} (keyType : Key key)
    (F : CellFamily stat value obs) {init : Val context (StatTable key stat)}
    {entries : Val context (.list (.product .bool (.product key obs)))}
    (statTotal : stat.total = true) (obsTotal : obs.total = true)
    (weightPure : Core.Pure F.weight) (movePure : Core.Pure F.move)
    (initPure : Core.Pure init) (entriesPure : Core.Pure entries) :
    Core.Pure (maskedStatLogFoldCode keyType F init entries) := by
  have tblTotal : (StatTable key stat).total = true :=
    product_total (listTy_total _ (product_total keyType.total statTotal)) statTotal
  have pairTotal : (Ty.product key obs).total = true := product_total keyType.total obsTotal
  have entryTotal : (Ty.product .bool (.product key obs)).total = true := product_total rfl pairTotal
  have accTotal : (Ty.product LogWeight (StatTable key stat)).total = true :=
    product_total (product_total rfl rfl) tblTotal
  have innerStep : Core.Pure (Phrase.lam (Phrase.lam (statLogStepCode
      (context := .product LogWeight (StatTable key stat) ::
        .product .bool (.product key obs) :: context) keyType F))) :=
    lam_pure pairTotal (arrow_total accTotal accTotal)
      (lam_pure accTotal accTotal
        (statLogStepCode_pure keyType F statTotal obsTotal weightPure movePure))
  exact foldValue_pure_of
    (lam_pure entryTotal (arrow_total accTotal accTotal)
      (lam_pure accTotal accTotal
        (ite_pure (fst_pure rfl pairTotal (var_pure _ entryTotal))
          (app_pure (app_pure innerStep (snd_pure rfl pairTotal (var_pure _ entryTotal)))
            (var_pure _ accTotal))
          (var_pure _ accTotal))))
    (pair_pure (pair_pure rfl rfl) initPure) entriesPure

private theorem statLogStepCode_apply [DecidableEq (space key).Carrier] {context : Ctx}
    (keyType : Key key) (F : CellFamily stat value obs)
    (input : (environment context).Carrier) (entry : (space (.product key obs)).Carrier)
    (acc : (space (.product LogWeight (StatTable key stat))).Carrier) :
    let out := meaning (statLogStepCode keyType F) (statLogStepCode_safe keyType F)
      (acc, (entry, input))
    decodeLog out.1 =
        NNReal.mul (decodeLog acc.1)
          (meaning F.weight F.weightSafe (statCell acc.2 entry.1, (entry.2, ()))) ∧
      out.2 = statStore entry.1 acc.2
        (meaning F.move F.moveSafe (statCell acc.2 entry.1, (entry.2, ()))) := by
  have tblSafe : Safe (Phrase.projectSecond (Phrase.var Var.head) :
      Val (.product LogWeight (StatTable key stat) :: .product key obs :: context)
        (StatTable key stat)) Measure.Set.univ := Safe.projectSecond (Safe.var _)
  have sImages : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      Safe (statStepSubst keyType (Phrase.projectSecond (Phrase.var Var.head)) boundVar)
        Measure.Set.univ :=
    statStepSubst_safe keyType tblSafe
  have agree : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      meaning (statStepSubst keyType (.projectSecond (.var .head)) boundVar) (sImages boundVar)
          (acc, (entry, input)) =
        lookup boundVar (statCell acc.2 entry.1, (entry.2, ()))
    | _, .head => by
        refine (statRead_apply keyType (.projectSecond (.var .head)) (.projectFirst (.var (.tail .head)))
          tblSafe (Safe.projectFirst (Safe.var _)) (acc, (entry, input))).trans ?_
        rw [Safe.Rules.projectSecond_apply _ _ (Safe.var _),
          Safe.Rules.projectFirst_apply _ _ (Safe.var _),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl
    | _, .tail .head => by
        refine (Safe.Rules.projectSecond_apply (.var (.tail .head)) _ (Safe.var _)
          (acc, (entry, input))).trans ?_
        rw [Safe.Values.var_apply]
        rfl
  have wEq := subst_at F.weight F.weightSafe _ sImages (Safe.subst _ _ sImages F.weightSafe)
    (acc, (entry, input)) (statCell acc.2 entry.1, (entry.2, ())) agree
  have mEq := subst_at F.move F.moveSafe _ sImages (Safe.subst _ _ sImages F.moveSafe)
    (acc, (entry, input)) (statCell acc.2 entry.1, (entry.2, ())) agree
  have pairEq : meaning (statLogStepCode keyType F) (statLogStepCode_safe keyType F)
      (acc, (entry, input)) = _ :=
    Safe.Rules.pair_apply _ _ _
      (logWeightMul_safe (Safe.projectFirst (Safe.var _)) (Safe.subst _ _ sImages F.weightSafe))
      (statWrite_safe keyType (Safe.projectFirst (Safe.var _)) (Safe.subst _ _ sImages F.moveSafe) tblSafe)
      (acc, (entry, input))
  constructor
  · change decodeLog (meaning (statLogStepCode keyType F) _ (acc, (entry, input))).1 = _
    rw [pairEq]
    dsimp only
    rw [logWeightMul_apply _ _ (Safe.projectFirst (Safe.var _)) (Safe.subst _ _ sImages F.weightSafe),
      Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply, wEq]
    rfl
  · change (meaning (statLogStepCode keyType F) _ (acc, (entry, input))).2 = _
    rw [pairEq]
    dsimp only
    rw [statWrite_apply keyType _ _ _ (Safe.projectFirst (Safe.var _))
        (Safe.subst _ _ sImages F.moveSafe) tblSafe,
      Safe.Rules.projectFirst_apply _ _ (Safe.var _),
      Safe.Rules.projectSecond_apply _ _ (Safe.var _),
      Safe.Values.var_apply, Safe.Values.var_apply, mEq]
    rfl

private theorem foldr_maskedStatLogStep [DecidableEq (space key).Carrier] (keyType : Key key)
    (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs)
    (step : Bool × (space (.product key obs)).Carrier →
      (space (.product LogWeight (StatTable key stat))).Carrier →
      (space (.product LogWeight (StatTable key stat))).Carrier)
    (stepFalse : ∀ p acc, step (false, p) acc = acc)
    (stepTrue : ∀ p acc,
      decodeLog (step (true, p) acc).1 =
        NNReal.mul (decodeLog acc.1)
          (meaning F.weight F.weightSafe (statCell acc.2 p.1, (p.2, ()))) ∧
      (step (true, p) acc).2 =
        statStore p.1 acc.2 (meaning F.move F.moveSafe (statCell acc.2 p.1, (p.2, ())))) :
    ∀ (entries : List (Bool × (space (.product key obs)).Carrier))
      (init : (space (StatTable key stat)).Carrier),
      let start : (space (.product LogWeight (StatTable key stat))).Carrier :=
        ((false, Space.Values.literalPoint (place := .top) (.real .all) ⟨0, rfl⟩), init)
      let res := entries.foldr step start
      Real.ENNReal.finite (decodeLog res.1) =
          (F.table keyType valueEvidence).evidenceOver (activePairs entries).reverse (liftStat init) ∧
        ∀ k, tableCell keyType (liftStat (value := value) res.2) k =
          tableCell keyType
            ((F.table keyType valueEvidence).movesAt (activePairs entries).reverse (liftStat init)) k
  | [], _ => ⟨by simp only [List.foldr_nil]; exact congrArg Real.ENNReal.finite decodeLog_one,
      fun _ => rfl⟩
  | ⟨false, _⟩ :: rest, init => by
      simp only [List.foldr_cons, stepFalse, activePairs_cons_false]
      exact foldr_maskedStatLogStep keyType valueEvidence F step stepFalse stepTrue rest init
  | ⟨true, ⟨at_, obs_⟩⟩ :: rest, init => by
      obtain ⟨ihW, ihS⟩ :=
        foldr_maskedStatLogStep keyType valueEvidence F step stepFalse stepTrue rest init
      simp only [List.foldr_cons, activePairs_cons_true, List.reverse_cons]
      obtain ⟨hW, hS⟩ := stepTrue (at_, obs_) (rest.foldr step
        ((false, Space.Values.literalPoint (place := .top) (.real .all) ⟨0, rfl⟩), init))
      constructor
      · rw [hW, ← Real.ENNReal.finite_mul_finite, ihW, evidenceOver_append,
          ← table_evidenceOver_congr keyType valueEvidence F [(at_, obs_)] ihS]
        simp only [CellFamily.evidenceOver, Real.ENNReal.mul_one]
        rw [table_weightAt_liftStat]
        rfl
      · intro k
        rw [hS, movesAt_append]
        simp only [CellFamily.movesAt]
        refine (tableCell_move_liftStat keyType valueEvidence F _ at_ obs_ k).trans ?_
        exact F.table_moveAt_congr keyType valueEvidence ihS at_ obs_ k

/-- Log-space masked fold computes exact `evidenceOver` (after `decodeLog`) and `movesAt` (cellwise)
without intermediate `NNReal` underflow. -/
@[trust_claim] theorem maskedStatLogFoldCode_apply [DecidableEq (space key).Carrier] {context : Ctx}
    (keyType : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)
    (F : CellFamily stat value obs) (absorbs : F.Absorbs)
    (init : Val context (StatTable key stat))
    (entries : Val context (.list (.product .bool (.product key obs))))
    (initSafe : Safe init Measure.Set.univ) (entriesSafe : Safe entries Measure.Set.univ)
    (input : (environment context).Carrier) :
    let res := meaning (maskedStatLogFoldCode keyType F init entries)
      (maskedStatLogFoldCode_safe keyType F initSafe entriesSafe) input
    let active := activePairs (FirstOrder.List.decode (meaning entries entriesSafe input))
    let initVal := meaning init initSafe input
    Real.ENNReal.finite (decodeLog res.1) =
        (F.table keyType valueEvidence).evidenceOver active (liftStat initVal) ∧
      ∀ k, tableCell keyType (liftStat (value := value) res.2) k =
        tableCell keyType
          ((F.table keyType valueEvidence).movesAt active.reverse (liftStat initVal)) k := by
  have innerSafe := statLogStepCode_safe
    (context := .product LogWeight (StatTable key stat) ::
      .product .bool (.product key obs) :: context) keyType F
  have stepBodySafe : Safe (Phrase.ite (.projectFirst (.var (.tail .head)))
      (.app (.app (.lam (.lam (statLogStepCode keyType F)))
        (.projectSecond (.var (.tail .head)))) (.var .head)) (.var .head) :
      Val (.product LogWeight (StatTable key stat) ::
        .product .bool (.product key obs) :: context)
        (.product LogWeight (StatTable key stat))) Measure.Set.univ :=
    Safe.ite (Safe.projectFirst (Safe.var _))
      (Safe.app (Safe.app (Safe.lam (Safe.lam innerSafe))
        (Safe.projectSecond (Safe.var _))) (Safe.var _))
      (Safe.var _)
  have initPairSafe : Safe (Phrase.pair logWeightOne init) Measure.Set.univ :=
    Safe.pair (Safe.pair (Safe.bool false) (Safe.literal _ _)) initSafe
  have evaluated : meaning (maskedStatLogFoldCode keyType F init entries)
      (maskedStatLogFoldCode_safe keyType F initSafe entriesSafe) input = _ :=
    Safe.Values.listFold_apply _ _ entries
      (maskedStatLogFoldCode_safe keyType F initSafe entriesSafe)
      (Safe.lam (Safe.lam stepBodySafe)) initPairSafe entriesSafe input
  let stepFn := fun entry acc => meaning _ (Safe.lam (Safe.lam stepBodySafe)) input entry acc
  have stepEval : ∀ entry acc,
      stepFn entry acc = cond entry.1
        (meaning (statLogStepCode keyType F) innerSafe
          (acc, (entry.2, ((acc, (entry, input)) :
            (environment (.product LogWeight (StatTable key stat) ::
              .product .bool (.product key obs) :: context)).Carrier))))
        acc := by
    intro entry acc
    dsimp only [stepFn]
    rw [Safe.Values.lam_apply _ (Safe.lam (Safe.lam stepBodySafe)) (Safe.lam stepBodySafe)
        input entry,
      Safe.Values.lam_apply _ (Safe.lam stepBodySafe) stepBodySafe (entry, input) acc,
      Safe.Values.ite_apply _ _ _ stepBodySafe (Safe.projectFirst (Safe.var _))
        (Safe.app (Safe.app (Safe.lam (Safe.lam innerSafe))
          (Safe.projectSecond (Safe.var _))) (Safe.var _))
        (Safe.var _),
      Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply,
      Safe.Values.app_apply _ _ _
        (Safe.app (Safe.lam (Safe.lam innerSafe)) (Safe.projectSecond (Safe.var _))) (Safe.var _),
      Safe.Values.app_apply _ _ _ (Safe.lam (Safe.lam innerSafe)) (Safe.projectSecond (Safe.var _)),
      Safe.Values.lam_apply _ (Safe.lam (Safe.lam innerSafe)) (Safe.lam innerSafe),
      Safe.Values.lam_apply _ (Safe.lam innerSafe) innerSafe,
      Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
    rfl
  have initEq : meaning (Phrase.pair logWeightOne init) initPairSafe input =
      ((false, Space.Values.literalPoint (place := .top) (.real .all) ⟨0, rfl⟩),
        meaning init initSafe input) := by
    rw [Safe.Rules.pair_apply _ _ _ (Safe.pair (Safe.bool false) (Safe.literal _ _)) initSafe,
      Safe.Rules.pair_apply _ _ _ (Safe.bool false) (Safe.literal _ _),
      Safe.Rules.bool_apply, Safe.Rules.literal_apply]
  rw [initEq] at evaluated
  obtain ⟨wEq, sEq⟩ := foldr_maskedStatLogStep keyType valueEvidence F stepFn
    (fun p acc => by rw [stepEval]; rfl)
    (fun p acc => by
      rw [stepEval]
      exact statLogStepCode_apply
        (context := .product LogWeight (StatTable key stat) ::
          .product .bool (.product key obs) :: context)
        keyType F (acc, ((true, p), input)) p acc)
    (FirstOrder.List.decode (meaning entries entriesSafe input)) (meaning init initSafe input)
  refine ⟨?_, ?_⟩
  · change Real.ENNReal.finite (decodeLog (meaning (maskedStatLogFoldCode keyType F init entries) _ input).1) = _
    rw [evaluated, wEq]
    exact evidenceOver_reverse (F.table keyType valueEvidence)
      (F.table_absorbs keyType valueEvidence absorbs) _ _
  · intro k
    change tableCell keyType
      (liftStat (meaning (maskedStatLogFoldCode keyType F init entries) _ input).2) k = _
    rw [evaluated]
    exact sEq k

end LogTableFold

section MemVMapCollapse

variable {key stat value obs : Ty}

private theorem fold_product_masked (keyType : Key key)
    (valueEvidence : Ch.Syntax.FirstOrder value) (F : CellFamily stat value obs)
    (table : (space (.arrow key value)).Carrier) :
    ∀ {ι : Type} (lanes : List ι) (mask : ι → Bool) (keyOf : ι → (space key).Carrier)
      (obsOf : ι → (space obs).Carrier),
      lanes.foldr
          (fun l acc => Real.ENNReal.mul
            (if mask l then F.likelihoodAt (obsOf l) (table (keyOf l)) else Real.ENNReal.one) acc)
          Real.ENNReal.one =
        (F.table keyType valueEvidence).likelihoodsAt
          (activePairs (lanes.map fun l => (mask l, (keyOf l, obsOf l)))) table
  | _, [], _, _, _ => rfl
  | _, l :: rest, mask, keyOf, obsOf => by
      simp only [List.foldr_cons, List.map_cons, activePairs, List.filter_cons]
      cases hm : mask l
      · simp only [Bool.false_eq_true, ↓reduceIte, Real.ENNReal.one_mul]
        exact fold_product_masked keyType valueEvidence F table rest mask keyOf obsOf
      · simp only [↓reduceIte, List.map_cons]
        rw [likelihoodsAt_cons, table_likelihoodAt]
        congr 1
        exact fold_product_masked keyType valueEvidence F table rest mask keyOf obsOf

/-- Total mass of a `vmap` whose per-lane mass is a masked observation of a conjugate table. -/
@[trust_claim] theorem vmap_masked_mass {context : Ctx} {shape : Shape} {argument result : Ty}
    (keyType : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)
    (F : CellFamily stat value obs)
    (values : Val (.arrow key value :: context) (.tensor shape argument))
    (laneBody : Code (argument :: .arrow key value :: context) .sfin result)
    (vmapSafe : Safe (Code.vmap values laneBody) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ)
    (laneSafe : Safe laneBody Measure.Set.univ)
    (table : (space (.arrow key value)).Carrier) (input : (environment context).Carrier)
    (mask : Shape.Index shape → Bool)
    (keyOf : Shape.Index shape → (space key).Carrier)
    (obsOf : Shape.Index shape → (space obs).Carrier)
    (laneMass : ∀ l,
      SFinite.mass (space result)
          (meaning laneBody laneSafe (meaning values valuesSafe (table, input) l, table, input)) =
        if mask l then F.likelihoodAt (obsOf l) (table (keyOf l)) else Real.ENNReal.one) :
    SFinite.mass (space (.tensor shape result))
        (meaning (Code.vmap values laneBody) vmapSafe (table, input)) =
      (F.table keyType valueEvidence).likelihoodsAt
        (activePairs ((Shape.enumerate shape).map fun l => (mask l, (keyOf l, obsOf l)))) table := by
  rw [Safe.Values.vmap_apply values laneBody vmapSafe valuesSafe laneSafe (table, input)]
  change SFinite.mass _ (SFinite.map _ _) = _
  rw [SFinite.mass_map, Ch.Meaning.Space.Tensor.Laws.mass_product]
  unfold Shape.fold
  refine (congrArg (fun f => (Shape.enumerate shape).foldr (fun l acc => Real.ENNReal.mul (f l) acc)
      Real.ENNReal.one) (funext fun l => laneMass l)).trans ?_
  exact fold_product_masked keyType valueEvidence F table (Shape.enumerate shape) mask keyOf obsOf

/-- Total mass of `do let t ← mem keyType bodyDraw; body` when `bodyDraw` draws from `F.draw`
at `prior` (ignoring the key) and `body` has mass equal to `table.likelihoodsAt pairs`. -/
@[trust_claim] theorem mem_table_mass {context : Ctx} {result : Ty}
    (keyType : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)
    (F : CellFamily stat value obs) (absorbs : F.Absorbs)
    [DecidableEq (space key).Carrier]
    (bodyDraw : Code (key :: context) .prob value)
    (body : Code (.arrow key value :: context) .sfin result)
    (bindSafe : Safe (Code.bind (.mem keyType bodyDraw) body) Measure.Set.univ)
    (drawSafe : Safe bodyDraw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier)
    (prior : (space stat).Carrier)
    (pairs : List (space (.product key obs)).Carrier)
    (drawAgrees : ∀ k, meaning bodyDraw drawSafe (k, input) = F.drawProb prior)
    (bodyMass : ∀ table,
      SFinite.mass (space result) (meaning body bodySafe (table, input)) =
        (F.table keyType valueEvidence).likelihoodsAt pairs table) :
    SFinite.mass (space result)
        (Space.Monad.Laws.embed (Grade.join .prob .sfin) (space result)
          (meaning (Code.bind (.mem keyType bodyDraw) body) bindSafe input)) =
      (F.table keyType valueEvidence).evidenceOver pairs (emptyTableStat prior) := by
  have memSafe : Safe (Code.mem keyType bodyDraw) Measure.Set.univ :=
    Safe.mem_firstOrder keyType drawSafe valueEvidence
  have memLaw :
      Space.Monad.Laws.embed .prob _ (meaning (Code.mem keyType bodyDraw) memSafe input) =
        (F.table keyType valueEvidence).drawLaw (emptyTableStat prior) := by
    refine (TableLatent.mem_law keyType valueEvidence drawSafe F.drawProb
      (tableGet keyType) input (emptyTableStat prior, ()) fun k => ?_).trans
      (F.table_drawLaw keyType valueEvidence _).symm
    rw [drawAgrees k, tableGet_apply, tableCell_emptyTableStat]
    rfl
  rw [Safe.Meaning.bind_embed_everywhere (Code.mem keyType bodyDraw) body bindSafe memSafe bodySafe input,
    memLaw, SFinite.mass_bind]
  have massEq :
      (fun table => SFinite.mass (space result)
          (((Space.Monad.Laws.embed .sfin (space result)).comp
            ((meaning body bodySafe).comp
              (Space.pair (Hom.identity (space (.arrow key value)))
                (Hom.constant (space (.arrow key value)) (environment context) input)))) table)) =
        fun table => (F.table keyType valueEvidence).likelihoodsAt pairs table :=
    funext fun table => bodyMass table
  rw [massEq, ← SFinite.mass_weight, F.table_absorbs_sequence keyType valueEvidence absorbs,
    SFinite.mass_scale, drawLaw_mass, Real.ENNReal.mul_one]

private theorem unit_law_eq_scale_pure (law : SFinite.Law (space .unit)) :
    law = SFinite.scale (space .unit) (SFinite.mass (space .unit) law, SFinite.pure (space .unit) ()) := by
  have round : Hom.comp (Hom.constant (Space.terminal randomSource) (space .unit) ())
      (Space.terminate (space .unit)) = Hom.identity (space .unit) :=
    Hom.ext fun () => rfl
  have hId : (SFinite.map (Hom.identity (space .unit))).apply law = law :=
    congrArg (fun f => Hom.apply f law) (SFinite.map_id (space .unit))
  have hComp : (SFinite.map (Hom.comp (Hom.constant (Space.terminal randomSource) (space .unit) ())
      (Space.terminate (space .unit)))).apply law =
      (SFinite.map (Hom.constant (Space.terminal randomSource) (space .unit) ())).apply
        ((SFinite.map (Space.terminate (space .unit))).apply law) :=
    congrArg (fun f => Hom.apply f law)
      (SFinite.map_comp (Hom.constant (Space.terminal randomSource) (space .unit) ())
        (Space.terminate (space .unit)))
  calc law
    _ = (SFinite.map (Hom.identity (space .unit))).apply law := hId.symm
    _ = (SFinite.map (Hom.constant (Space.terminal randomSource) (space .unit) ())).apply
          ((SFinite.map (Space.terminate (space .unit))).apply law) := by
          rw [← round]; exact hComp
    _ = (SFinite.map (Hom.constant (Space.terminal randomSource) (space .unit) ())).apply
          (SFinite.score (SFinite.mass (space .unit) law)) := by
          rw [SFinite.discard]
    _ = SFinite.scale (space .unit) (SFinite.mass (space .unit) law, SFinite.pure (space .unit) ()) :=
          (SFinite.scale_pure _ _).symm

/-- A `Unit`-returning `mem` + conjugate-scoring program equals scaling `pure ()` by the evidence. -/
@[trust_claim] theorem mem_table_unit_law {context : Ctx}
    (keyType : Key key) (valueEvidence : Ch.Syntax.FirstOrder value)
    (F : CellFamily stat value obs) (absorbs : F.Absorbs)
    [DecidableEq (space key).Carrier]
    (bodyDraw : Code (key :: context) .prob value)
    (body : Code (.arrow key value :: context) .sfin .unit)
    (bindSafe : Safe (Code.bind (.mem keyType bodyDraw) body) Measure.Set.univ)
    (drawSafe : Safe bodyDraw Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier)
    (prior : (space stat).Carrier)
    (pairs : List (space (.product key obs)).Carrier)
    (drawAgrees : ∀ k, meaning bodyDraw drawSafe (k, input) = F.drawProb prior)
    (bodyMass : ∀ table,
      SFinite.mass (space .unit) (meaning body bodySafe (table, input)) =
        (F.table keyType valueEvidence).likelihoodsAt pairs table) :
    Space.Monad.Laws.embed (Grade.join .prob .sfin) (space .unit)
        (meaning (Code.bind (.mem keyType bodyDraw) body) bindSafe input) =
      SFinite.scale (space .unit)
        ((F.table keyType valueEvidence).evidenceOver pairs (emptyTableStat prior),
          SFinite.pure (space .unit) ()) := by
  rw [unit_law_eq_scale_pure (Space.Monad.Laws.embed (Grade.join .prob .sfin) (space .unit)
    (meaning (Code.bind (.mem keyType bodyDraw) body) bindSafe input))]
  exact congrArg (fun w => SFinite.scale (space .unit) (w, SFinite.pure (space .unit) ()))
    (mem_table_mass keyType valueEvidence F absorbs bodyDraw body bindSafe drawSafe bodySafe
      input prior pairs drawAgrees bodyMass)

/-- Construct a checked `Mass` (`IntegralAnswer ... (fun _ => 1)`) for any program whose total mass
matches an executable pure nonnegative λCh scalar. -/
@[macro_inline, trust_claim] def massOfScalar {context : Ctx} {grade : Grade} {result : Ty}
    {X : Inference.Core.Law.QSpace.{0}} {encode : Hom X (environment context)}
    (source : Code context grade result)
    (sourceSafe : Safe source Measure.Set.univ)
    (scalar : Val context (.real .nonneg))
    (scalarPure : Core.Pure scalar)
    (agrees : ∀ x,
      SFinite.mass (space result)
          (Space.Monad.Laws.embed grade (space result) (meaning source sourceSafe (encode x))) =
        Real.ENNReal.finite (meaning scalar (Safe.of_pure scalarPure _) (encode x))) :
    Inference.Exact.Law.Continuous.Law.IntegralAnswer encode source
      fun _ => Real.ENNReal.one where
  exhibit := ⟨scalar, scalarPure⟩
  holds := by
    refine ⟨_, fun x => Real.ENNReal.finite (meaning scalar (Safe.of_pure scalarPure _) (encode x)),
      Inference.Core.Law.lawDenotation source sourceSafe, fun x => ?_, fun _ => rfl⟩
    exact (Inference.Exact.Law.Continuous.Law.integral_one
      (Hom.comp (Hom.comp (Space.Monad.Laws.embed grade (space result)) (meaning source sourceSafe))
        encode) x).trans (agrees x)

/-- `BetaBernoulli.coinCell.likelihoodAt` matches scoring `rate` for `true` and `complement rate`
for `false` (as used in `Examples.Domains.Cognition.Relational.Source.observe`). -/
@[trust_claim] theorem coinLikelihood_eq_complement
    (rate : (space (.real .unitInterval)).Carrier) (observed : Bool) :
    Real.ENNReal.finite
        (if observed then
          Space.Operations.unaryValue (.widen (d := .unitInterval) (e := .nonneg) rfl) rate
        else
          Space.Operations.unaryValue (.widen (d := .unitInterval) (e := .nonneg) rfl)
            (meaning (RePPL.Ch.complement (.var .head))
              (Safe.of_pure (rfl : Core.Pure (RePPL.Ch.complement (context := [.real .unitInterval]) (.var .head))) _)
              ((rate, ()) : (environment [.real .unitInterval]).Carrier))) =
      Distributions.BetaBernoulli.coinCell.likelihoodAt observed rate := by
  have env1 : Ch.Carrier.Space.FirstOrderContext [.real .unitInterval] :=
    ⟨Ch.Syntax.FirstOrder.real .unitInterval, True.intro⟩
  have env2 : Ch.Carrier.Space.FirstOrderContext [.real .unitInterval, .bool] :=
    ⟨Ch.Syntax.FirstOrder.real .unitInterval, ⟨.bool, True.intro⟩⟩
  have compSafe : Safe (RePPL.Ch.complement (context := [.real .unitInterval]) (.var .head))
      Measure.Set.univ :=
    Safe.of_pure (rfl : Core.Pure (RePPL.Ch.complement (context := [.real .unitInterval]) (.var .head))) _
  have compVal :
      (meaning (RePPL.Ch.complement (.var .head)) compSafe
          ((rate, ()) : (environment [.real .unitInterval]).Carrier)).val =
        Real.Construction.Dedekind.sub Real.Construction.Dedekind.one rate.val := by
    have ev := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic env1
      (Ch.Syntax.FirstOrder.real .unitInterval)
      (RePPL.Ch.complement (.var .head)) rfl compSafe (rate, ())
    refine (congrArg Subtype.val ev).trans ?_
    simpa only [phrase_eval, Var.get] using
      RePPL.Ch.complement_eval (context := [.real .unitInterval]) (.var .head) rfl rfl (rate, ())
  cases observed with
  | true =>
      refine congrArg Real.ENNReal.finite (Real.NNReal.ext ?_)
      have ev := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning env2
        (.real .nonneg) Distributions.BetaBernoulli.coinLikelihood rfl
        Distributions.BetaBernoulli.coinLikelihood_safe
        ((rate, (true, ())) : (environment [.real .unitInterval, .bool]).Carrier)
      have readCoin : meaning Distributions.BetaBernoulli.coinLikelihood
          Distributions.BetaBernoulli.coinLikelihood_safe
          ((rate, (true, ())) : (environment [.real .unitInterval, .bool]).Carrier) =
          Real.NNReal.ofReal rate.val := by
        refine ev.trans ?_
        simp only [Distributions.BetaBernoulli.coinLikelihood, phrase_eval, Var.get, UnaryOp.eval]
        rfl
      show rate.val = Real.NNReal.toReal (meaning Distributions.BetaBernoulli.coinLikelihood
        Distributions.BetaBernoulli.coinLikelihood_safe
        ((rate, (true, ())) : (environment [.real .unitInterval, .bool]).Carrier))
      rw [readCoin, Real.NNReal.toReal_ofReal rate.property.1]
  | false =>
      refine congrArg Real.ENNReal.finite (Real.NNReal.ext ?_)
      have ev := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning env2
        (.real .nonneg) Distributions.BetaBernoulli.coinLikelihood rfl
        Distributions.BetaBernoulli.coinLikelihood_safe
        ((rate, (false, ())) : (environment [.real .unitInterval, .bool]).Carrier)
      have readCoin : meaning Distributions.BetaBernoulli.coinLikelihood
          Distributions.BetaBernoulli.coinLikelihood_safe
          ((rate, (false, ())) : (environment [.real .unitInterval, .bool]).Carrier) =
          Real.NNReal.ofReal
            (Real.Construction.Dedekind.sub Real.Construction.Dedekind.one rate.val) := by
        refine ev.trans ?_
        simp only [Distributions.BetaBernoulli.coinLikelihood, phrase_eval, Var.get, UnaryOp.eval,
          BinaryOp.eval]
        exact congrArg Real.NNReal.ofReal
          (congrArg (fun x => Real.Construction.Dedekind.sub x rate.val)
            Real.Construction.Dedekind.ofRat_one)
      change (meaning (RePPL.Ch.complement (.var .head)) _
        ((rate, ()) : (environment [.real .unitInterval]).Carrier)).val =
        Real.NNReal.toReal (meaning Distributions.BetaBernoulli.coinLikelihood
          Distributions.BetaBernoulli.coinLikelihood_safe
          ((rate, (false, ())) : (environment [.real .unitInterval, .bool]).Carrier))
      rw [compVal, readCoin, Real.NNReal.toReal_ofReal
        (Real.Construction.Dedekind.sub_nonnegative rate.property.2)]

end MemVMapCollapse

end RePPL.Inference.Marginal.TableVMap

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
