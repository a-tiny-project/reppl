module

public meta import RePPL.Ch.Syntax.Type.Glyph
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Syntax.Binding.Substitution
import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation

public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Data.Radix
public import RePPL.Ch.Carrier.Stock.Real
public import Probability.Measure.Exchangeable.Franchise.PitmanYor
meta import Trust.Claim

@[expose] public section

/-! # Compositional `RadixMap`-Backed Pitman-Yor Franchise Runtime

Provides small, orthogonal, Choir-lowerable `ch def` sufficient-statistic
primitives for hierarchical discounted Pitman-Yor (`HPYP`) and interpolated
Kneser-Ney (`KN-D`) models over persistent `RePPL.Ch.Data.RadixMap` tries.

Each context path `ctx : List ℕ` is ordered oldest-first so its suffixes form
the backoff chain from root (`[]`) down to deepest context (`ctx`). Every
lookup and update touches only the `O(D)` context suffixes along `ctx` in
`O(log K)` radix steps.

Architecture:
- **Sufficient-statistic store**: `CountPair := ℕ × ℕ` (`(C, M)` totals and
  `(c_k, m_k)` dish counts) stored sparsely in `Store := NodeMap × DishMap × ℕ`.
- **Single-restaurant Pitman-Yor arithmetic**: `stayMass`, `riseMass`, and
  `restaurantPredict`, proved exact against `Franchise.PitmanYor`
  (`stayMass_eval`, `riseMass_eval`, `restaurantPredict_eval`).
- **One compositional backoff fold**: `restaurantStep` + `backoffPredict`
  parameterized by an arbitrary depth-indexed schedule `paramsAt`, with
  `predict`, `predictByOrder`, `predictVector`, and `predictVectorByOrder` as
  thin specializations.
- **One compositional node-update primitive**: `applyNodeStep` + `updatePath`
  parameterized by admission and table-opening policies, yielding
  `addKneserNey`, `addSurpriseGatedKneserNey`, and stochastic `addHPYP` with
  zero duplicated `RadixMap` update logic, alongside exact retraction
  `removeKneserNey`.
- **Collapsed sequential sufficient-statistic folds and `Prob` sampling**:
  `advanceKneserNey`, `logAdvanceKneserNey`, `foldKneserNey`, and
  `samplePredictive`, matching the `DirichletCategorical` / `StatTable`
  collapsed fold pattern.
-/

set_option autoImplicit false

namespace RePPL.Distributions.PitmanYor.FranchiseRuntime

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Data RePPL.Ch.Data.RadixMap RePPL.Ch.Data.RadixKey
open RePPL.Ch.Carrier.Base
open Probability.Real Probability.Real.Construction
open Probability.Measure.Exchangeable.Franchise.PitmanYor
open scoped Probability.Real.Grind

/-! ### Sparse `RadixMap` Sufficient-Statistic Store & Wrappers -/

/-- `(customerCount, tableCount)` sufficient statistic stored at a node or dish key. -/
abbrev CountPair : Ty := ty% ℕ × ℕ

/-- Sparse map from encoded context bit-paths to restaurant totals `(C, M)`. -/
abbrev NodeMap : Ty := RadixMap CountPair

/-- Sparse map from encoded `(context, symbol)` bit-paths to dish counts `(c_k, m_k)`. -/
abbrev DishMap : Ty := RadixMap CountPair

/-- Sparse hierarchical Pitman-Yor sufficient-statistic store:
`(nodeTotals, dishCounts, materializedNodeCount)`. -/
abbrev Store : Ty := ty% NodeMap × DishMap × ℕ

export RePPL.Ch.Data (radixLookup? radixLookupD radixInsert radixErase)

/-- `ch def`-callable wrapper encoding a natural number in `width` bijective base-2 bits. -/
def encodeNat (width : Nat) : Val [.nat] (.list .bool) :=
  radixKey (RadixKey.natEncoding width)

/-- `ch def`-callable wrapper encoding an oldest-first natural context list as bits. -/
def encodeContext (symWidth : Nat) : Val [.list .nat] (.list .bool) :=
  radixKey (RadixKey.listEncoding (RadixKey.natEncoding symWidth))

/-- `ch def`-callable self-delimiting bit-path pairing encoder. -/
def encodeBitPair : Val [.list .bool, .list .bool] (.list .bool) :=
  (RadixKey.productEncoding RadixKey.bitsEncoding RadixKey.bitsEncoding).encode
    (ch% left, right ⊢ (left, right))

/-- `ch def`-callable finite vocabulary index encoder. -/
def encodeIndex (vocab : Nat) : Val [.index [vocab]] (.list .bool) :=
  radixKey (RadixKey.indexEncoding vocab)

/-- `ch def`-callable constant list of all indices `0, ..., n - 1` of shape `[n]`. -/
def indexPositions (n : Nat) : Val [] (.list (.index [n])) := ch% range n

/-- `ch def`-callable constant natural literal `n`. -/
def natConst (n : Nat) : Val [] .nat :=
  .nat n

/-- Convert a finite vocabulary index `Fin [vocab]` to its natural code `0..vocab-1`. -/
ch def indexToNat {vocab : Nat} (idx : Fin [vocab]) : ℕ :=
  (foldr (fun (slot : Fin [vocab]) => fun (state : ℕ × ℕ) =>
    let pos := state.2 - 1
    (if slot == idx then pos else state.1, pos)) ((0 : ℕ), natConst vocab) (indexPositions vocab)).1

/-- Empty sparse franchise store with zero materialized context nodes. -/
ch def emptyStore : Store := (RadixMap.empty, RadixMap.empty, (0 : ℕ))

/-- Look up `(C, M)` totals for an encoded context key, defaulting to `(0, 0)`. -/
ch def getNodeCounts (store : Store) (ctxBits : List 𝔹) : CountPair :=
  radixLookupD ((0 : ℕ), (0 : ℕ)) store.1 ctxBits

/-- Look up `(c_k, m_k)` counts for an encoded `(context, symbol)` key, defaulting to `(0, 0)`. -/
ch def getDishCounts (store : Store) (ctxBits : List 𝔹) (symBits : List 𝔹) : CountPair :=
  radixLookupD ((0 : ℕ), (0 : ℕ)) store.2.1 (encodeBitPair ctxBits symBits)

/-! ### Exact Single-Restaurant Discounted Pitman-Yor Arithmetic -/

/-- Single-restaurant stay weight `(c_k - d · m_k) / (C + θ)`, zero when `C = 0`. -/
@[trust_claim] ch def stayMass (d : ℝ) (θ : ℝ) (totalC : ℕ) (dishC : ℕ) (dishM : ℕ) : ℝ≥0 :=
  if totalC == 0 then toNNReal 0
  else
    match toNonzero? (toReal totalC + θ) with
    | inl _zero => toNNReal 0
    | inr divisor => toNNReal ((toReal dishC - d * toReal dishM) / divisor)

/-- Single-restaurant rise / backoff weight `(θ + d · M) / (C + θ)`, one when `C = 0`. -/
@[trust_claim] ch def riseMass (d : ℝ) (θ : ℝ) (totalC : ℕ) (totalM : ℕ) : ℝ≥0 :=
  if totalC == 0 then toNNReal 1
  else
    match toNonzero? (toReal totalC + θ) with
    | inl _zero => toNNReal 0
    | inr divisor => toNNReal ((θ + d * toReal totalM) / divisor)

/-- Exact single-restaurant Pitman-Yor predictive probability:
`stayMass d θ C c_k m_k + riseMass d θ C M * parentProb`. -/
@[trust_claim] ch def restaurantPredict (d : ℝ) (θ : ℝ) (totalC : ℕ) (totalM : ℕ)
    (dishC : ℕ) (dishM : ℕ) (parentProb : ℝ≥0) : ℝ≥0 :=
  stayMass d θ totalC dishC dishM + riseMass d θ totalC totalM * parentProb

theorem stayMass_pure : Pure stayMass := rfl

theorem riseMass_pure : Pure riseMass := rfl

theorem restaurantPredict_pure : Pure restaurantPredict := rfl

private theorem classifyNonzero_away {value : Dedekind.selection.Carrier}
    (away : value ≠ Dedekind.zero) : base.classify .nonzero value = .inr ⟨value, away⟩ :=
  classify_of_holds (holds := Domain.Holds .nonzero) away

/-- Carrier evaluation theorem: `stayMass` matches `Franchise.PitmanYor.stayWeight`
identically on every restaurant in the infinite-block Pitman-Yor regime. -/
@[trust_claim] theorem stayMass_eval {dimension : Nat} {θ d : Dedekind.selection.Carrier}
    (regime : Probability.Measure.Exchangeable.PitmanYor.InfinitePY θ d)
    {r : Restaurant dimension} (k : Fin (dimension + 1)) :
    (stayMass.eval base stayMass_pure ())
        (Carrier.Stock.Real.realLift d) (Carrier.Stock.Real.realLift θ)
        r.totalCustomersNat (r.customers k) (r.tables k) =
      NNReal.ofReal (stayWeight θ d r k) := by
  simp only [stayMass, phrase_eval, Var.get, BinaryOp.eval,
    Carrier.Stock.Real.realLift, Ty.share, LiteralForm.denote]
  by_cases empty : r.totalCustomersNat = 0
  · rw [empty]
    unfold stayWeight
    rw [ite_eq_left empty]
    rfl
  · have pos : 0 < r.totalCustomersNat := Nat.pos_of_ne_zero empty
    have denPos := denominator_pos_of_pos regime pos
    have denNe : base.add (base.rat (r.totalCustomersNat : Rat)) θ ≠ Dedekind.zero := by
      intro eq
      have eq' : r.totalCustomers + θ = 0 := by
        unfold Restaurant.totalCustomers
        rw [← Probability.Real.Grind.add_eq, ← Probability.Real.Grind.zero_eq]
        exact eq
      exact denPos.2 (eq' ▸ Dedekind.le_refl _)
    unfold stayWeight
    rw [ite_eq_right empty]
    split
    · next holds => exact absurd (Nat.eq_of_beq_eq_true holds) empty
    · simp only [UnaryOp.eval]
      have hCl := classifyNonzero_away denNe
      generalize base.classify .nonzero (base.add (base.rat (r.totalCustomersNat : Rat)) θ) = cls at hCl ⊢
      rw [hCl]
      apply NNReal.ext
      unfold Restaurant.totalCustomers
      rw [← Probability.Real.Grind.div_eq, ← Probability.Real.Grind.sub_eq,
        ← Probability.Real.Grind.mul_eq, ← Probability.Real.Grind.add_eq]
      rfl

/-- Carrier evaluation theorem: `riseMass` matches `Franchise.PitmanYor.riseWeight`
identically on every restaurant in the infinite-block Pitman-Yor regime. -/
@[trust_claim] theorem riseMass_eval {dimension : Nat} {θ d : Dedekind.selection.Carrier}
    (regime : Probability.Measure.Exchangeable.PitmanYor.InfinitePY θ d)
    (r : Restaurant dimension) :
    (riseMass.eval base riseMass_pure ())
        (Carrier.Stock.Real.realLift d) (Carrier.Stock.Real.realLift θ)
        r.totalCustomersNat r.totalTablesNat =
      NNReal.ofReal (riseWeight θ d r) := by
  simp only [riseMass, phrase_eval, Var.get, BinaryOp.eval,
    Carrier.Stock.Real.realLift, Ty.share, LiteralForm.denote]
  by_cases empty : r.totalCustomersNat = 0
  · rw [empty]
    unfold riseWeight
    rw [ite_eq_left empty]
    rfl
  · have pos : 0 < r.totalCustomersNat := Nat.pos_of_ne_zero empty
    have denPos := denominator_pos_of_pos regime pos
    have denNe : base.add (base.rat (r.totalCustomersNat : Rat)) θ ≠ Dedekind.zero := by
      intro eq
      have eq' : r.totalCustomers + θ = 0 := by
        unfold Restaurant.totalCustomers
        rw [← Probability.Real.Grind.add_eq, ← Probability.Real.Grind.zero_eq]
        exact eq
      exact denPos.2 (eq' ▸ Dedekind.le_refl _)
    unfold riseWeight
    rw [ite_eq_right empty]
    split
    · next holds => exact absurd (Nat.eq_of_beq_eq_true holds) empty
    · simp only [UnaryOp.eval]
      have hCl := classifyNonzero_away denNe
      generalize base.classify .nonzero (base.add (base.rat (r.totalCustomersNat : Rat)) θ) = cls at hCl ⊢
      rw [hCl]
      apply NNReal.ext
      unfold Restaurant.totalCustomers Restaurant.totalTables
      rw [← Probability.Real.Grind.div_eq, ← Probability.Real.Grind.mul_eq,
        ← Probability.Real.Grind.add_eq, ← Probability.Real.Grind.add_eq]
      rfl

/-- Carrier evaluation theorem: `restaurantPredict` matches
`Franchise.PitmanYor.restaurantPredictive` identically on every valid restaurant
in the infinite-block Pitman-Yor regime. -/
@[trust_claim] theorem restaurantPredict_eval {dimension : Nat}
    {θ d : Dedekind.selection.Carrier}
    (regime : Probability.Measure.Exchangeable.PitmanYor.InfinitePY θ d)
    {r : Restaurant dimension} (valid : r.Valid)
    (parentDist : Fin (dimension + 1) → Dedekind.selection.Carrier)
    (parentNonneg : ∀ j, (0 : Dedekind.selection.Carrier) ≤ parentDist j)
    (k : Fin (dimension + 1)) :
    (restaurantPredict.eval base restaurantPredict_pure ())
        (Carrier.Stock.Real.realLift d) (Carrier.Stock.Real.realLift θ)
        r.totalCustomersNat r.totalTablesNat (r.customers k) (r.tables k)
        (NNReal.ofReal (parentDist k)) =
      NNReal.ofReal (restaurantPredictive θ d r parentDist k) := by
  have stayNN := stayWeight_nonneg regime valid k
  have riseNN := riseWeight_nonneg regime valid
  have pNN := parentNonneg k
  have prodNN : Dedekind.le Dedekind.zero (Dedekind.mul (riseWeight θ d r) (parentDist k)) := by
    rw [← Probability.Real.Grind.zero_eq] at riseNN pNN
    exact Dedekind.mul_nonnegative riseNN pNN
  rw [← Probability.Real.Grind.zero_eq] at stayNN riseNN pNN
  have step : (restaurantPredict.eval base restaurantPredict_pure ())
        (Carrier.Stock.Real.realLift d) (Carrier.Stock.Real.realLift θ)
        r.totalCustomersNat r.totalTablesNat (r.customers k) (r.tables k)
        (NNReal.ofReal (parentDist k)) =
      NNReal.add
        ((stayMass.eval base stayMass_pure ())
          (Carrier.Stock.Real.realLift d) (Carrier.Stock.Real.realLift θ)
          r.totalCustomersNat (r.customers k) (r.tables k))
        (NNReal.mul
          ((riseMass.eval base riseMass_pure ())
            (Carrier.Stock.Real.realLift d) (Carrier.Stock.Real.realLift θ)
            r.totalCustomersNat r.totalTablesNat)
          (NNReal.ofReal (parentDist k))) := by
    simp only [restaurantPredict, phrase_eval, Var.get, BinaryOp.eval, Ty.share, Phrase.eval_rename]
    rfl
  rw [step, stayMass_eval regime k, riseMass_eval regime r]
  apply NNReal.ext
  unfold restaurantPredictive
  change Dedekind.add (NNReal.ofReal (stayWeight θ d r k)).toReal
      (Dedekind.mul (NNReal.ofReal (riseWeight θ d r)).toReal
        (NNReal.ofReal (parentDist k)).toReal) =
    (NNReal.ofReal (Dedekind.add (stayWeight θ d r k)
      (Dedekind.mul (riseWeight θ d r) (parentDist k)))).toReal
  rw [NNReal.toReal_ofReal stayNN, NNReal.toReal_ofReal riseNN,
    NNReal.toReal_ofReal pNN,
    NNReal.toReal_ofReal (Dedekind.add_nonnegative stayNN prodNN)]

/-! ### Bounded Context Sliding Window & Context Suffix Chain -/

/-- Length of a natural-number list. -/
ch def natListLen (xs : List ℕ) : ℕ :=
  foldr (fun (_x : ℕ) => fun (n : ℕ) => n + 1) 0 xs

/-- Advance an oldest-first sliding context window `ctx` of maximum order `maxOrder`
by appending `sym` at the most-recent end and dropping the oldest element when full. -/
ch def advanceContext (maxOrder : ℕ) (ctx : List ℕ) (sym : ℕ) : List ℕ :=
  if maxOrder == 0 then ([] : List ℕ)
  else
    let next := ctx ++ [sym]
    if natListLen ctx < maxOrder then next
    else
      match next with
      | [] => ([] : List ℕ)
      | _oldest :: kept => kept

/-- Build the root-to-deepest list of context suffixes of an oldest-first context `ctx`. -/
ch def rootToLeafContexts (ctx : List ℕ) : List (List ℕ) :=
  (foldr (fun (tok : ℕ) => fun (state : List ℕ × List (List ℕ)) =>
    let deeper := tok :: state.1
    (deeper, state.2 ++ [deeper])) (([] : List ℕ), [([] : List ℕ)]) ctx).2

/-! ### Compositional Backoff Fold & Predictors (`O(D · log K)` over `RadixMap`) -/

/-- Single restaurant backoff step: queries `(C, M)` and `(c_k, m_k)` at
`(ctxBits, symBits)` and interpolates with `parentProb`. -/
ch def restaurantStep (store : Store) (d : ℝ) (θ : ℝ) (ctxBits : List 𝔹) (symBits : List 𝔹)
    (parentProb : ℝ≥0) : ℝ≥0 :=
  let totals := getNodeCounts store ctxBits
  let dish := getDishCounts store ctxBits symBits
  restaurantPredict d θ totals.1 totals.2 dish.1 dish.2 parentProb

/-- Single compositional root-to-deepest backoff fold parameterized by a
depth-indexed `(d, θ)` schedule `paramsAt : Fin [maxOrder + 1] → ℝ × ℝ`. -/
ch def backoffPredict {symWidth maxOrder : Nat} (store : Store)
    (paramsAt : Fin [maxOrder + 1] → ℝ × ℝ) (baseProb : ℝ≥0)
    (ctx : List ℕ) (sym : ℕ) : ℝ≥0 :=
  let symBits := encodeNat symWidth sym
  let rootParams := paramsAt (0 : Fin [maxOrder + 1])
  let rootProb := restaurantStep store rootParams.1 rootParams.2
    (encodeContext symWidth ([] : List ℕ)) symBits baseProb
  (foldr (fun (tok : ℕ) => fun (state : List ℕ × ℝ≥0 × Fin [maxOrder + 1]) =>
    let nextCtx := tok :: state.1
    let nextDepth := match state.2.2 + 1 with | inl _ => state.2.2 | inr dIdx => dIdx
    let p := paramsAt nextDepth
    let nextProb := restaurantStep store p.1 p.2
      (encodeContext symWidth nextCtx) symBits state.2.1
    (nextCtx, nextProb, nextDepth))
    (([] : List ℕ), rootProb, (0 : Fin [maxOrder + 1])) ctx).2.1

/-- Hierarchical Pitman-Yor / Kneser-Ney prediction with uniform `(d, θ)`. -/
ch def predict {symWidth : Nat} (store : Store) (d : ℝ) (θ : ℝ) (baseProb : ℝ≥0)
    (ctx : List ℕ) (sym : ℕ) : ℝ≥0 :=
  backoffPredict (symWidth := symWidth) (maxOrder := 0) store
    (fun (_depth : Fin [1]) => (d, θ)) baseProb ctx sym

/-- Hierarchical Pitman-Yor / Kneser-Ney prediction with per-order `(discounts, strengths)`. -/
ch def predictByOrder {symWidth maxOrder : Nat} (store : Store)
    (discounts : ℝ^[maxOrder + 1]) (strengths : ℝ^[maxOrder + 1])
    (baseProb : ℝ≥0) (ctx : List ℕ) (sym : ℕ) : ℝ≥0 :=
  backoffPredict (symWidth := symWidth) store
    (fun (depth : Fin [maxOrder + 1]) => (discounts[depth], strengths[depth]))
    baseProb ctx sym

/-- Full predictive probability vector `P(ctx, ·) : ℝ≥0^[vocab]` with uniform `(d, θ)`. -/
ch def predictVector {symWidth vocab : Nat} (store : Store) (d : ℝ) (θ : ℝ)
    (baseVec : ℝ≥0^[vocab]) (ctx : List ℕ) : ℝ≥0^[vocab] :=
  ⟨(y : Fin [vocab]) ↦ predict (symWidth := symWidth) store d θ baseVec[y] ctx (indexToNat y)⟩

/-- Full predictive probability vector `P(ctx, ·) : ℝ≥0^[vocab]` with per-order parameters. -/
ch def predictVectorByOrder {symWidth maxOrder vocab : Nat} (store : Store)
    (discounts : ℝ^[maxOrder + 1]) (strengths : ℝ^[maxOrder + 1])
    (baseVec : ℝ≥0^[vocab]) (ctx : List ℕ) : ℝ≥0^[vocab] :=
  ⟨(y : Fin [vocab]) ↦
    predictByOrder (symWidth := symWidth) store discounts strengths baseVec[y] ctx (indexToNat y)⟩

/-! ### Compositional Sufficient-Statistic Node Update & Admission Policies -/

/-- Orthogonal single-node `RadixMap` sufficient-statistic update: if the node is
already materialized (`C > 0`) or `admitNewNode` holds, increments `C` and `c_k`
by `1` and increments `M` and `m_k` by `1` iff `openNewTable` holds, returning
`(updatedStore, propagateToParent)`. Unadmitted empty nodes are skipped while
continuing propagation to shallower contexts. -/
ch def applyNodeStep (store : Store) (ctxBits : List 𝔹) (symBits : List 𝔹)
    (admitNewNode : 𝔹) (openNewTable : 𝔹) : Store × 𝔹 :=
  let totals := getNodeCounts store ctxBits
  let alreadyOpen := 0 < totals.1
  if alreadyOpen || admitNewNode then
    let dishBits := encodeBitPair ctxBits symBits
    let dish := getDishCounts store ctxBits symBits
    let newNode : ℕ := if totals.1 == 0 then 1 else 0
    let dm : ℕ := if openNewTable then 1 else 0
    let nodes' := radixInsert store.1 ctxBits (totals.1 + 1, totals.2 + dm)
    let dishes' := radixInsert store.2.1 dishBits (dish.1 + 1, dish.2 + dm)
    ((nodes', dishes', store.2.2 + newNode), openNewTable)
  else
    (store, true)

/-- Compositional deepest-to-root path updater parameterized by an admission
policy `admitAt : Store → 𝔹` and table-opening policy `openAt : CountPair → 𝔹`
(receiving the dish's current `(c_k, m_k)` pair). -/
ch def updatePath {symWidth : Nat} (store : Store) (ctx : List ℕ) (sym : ℕ)
    (admitAt : Store → 𝔹) (openAt : CountPair → 𝔹) : Store :=
  let symBits := encodeNat symWidth sym
  (foldr (fun (nodeCtx : List ℕ) => fun (state : Store × 𝔹) =>
    if state.2 then
      let ctxBits := encodeContext symWidth nodeCtx
      let dish := getDishCounts state.1 ctxBits symBits
      applyNodeStep state.1 ctxBits symBits (admitAt state.1) (openAt dish)
    else state) (store, true) (rootToLeafContexts ctx)).1

/-- Exact interpolated Kneser-Ney online update (`m_k = 1_{c_k > 0}`): opens a
table and propagates continuation mass upward iff `c_k = 0`. -/
ch def addKneserNey {symWidth : Nat} (store : Store) (ctx : List ℕ) (sym : ℕ) : Store :=
  updatePath (symWidth := symWidth) store ctx sym
    (fun (_st : Store) => true)
    (fun (dish : CountPair) => dish.1 == 0)

/-- Surprise-gated interpolated Kneser-Ney online update: admits new context
nodes only when predictive surprisal `-log p > threshold` (equivalently
`p < exp(-threshold)`) and `materializedNodes < maxNodes` (`0` = unbounded). -/
ch def addSurpriseGatedKneserNey {symWidth : Nat} (store : Store) (d : ℝ) (θ : ℝ)
    (baseProb : ℝ≥0) (threshold : ℝ) (maxNodes : ℕ) (ctx : List ℕ) (sym : ℕ) : Store :=
  let pred := predict (symWidth := symWidth) store d θ baseProb ctx sym
  let cutoff : ℝ>0 := exp (-threshold)
  let surprised := toReal pred < toReal cutoff
  updatePath (symWidth := symWidth) store ctx sym
    (fun (st : Store) => surprised && (maxNodes == 0 || st.2.2 < maxNodes))
    (fun (dish : CountPair) => dish.1 == 0)

/-! ### Exact Customer Deletion / Retraction (`SMCP3` / Gibbs) -/

/-- One deepest-to-root retraction step for interpolated Kneser-Ney: decrements
`(c_k, C)`, erases empty entries from `RadixMap`, propagates removal upward
when `c_k = 1`, and accumulates the exact Pitman-Yor removal factor. -/
ch def knRemoveNode {symWidth : Nat} (d : ℝ) (θ : ℝ) (symBits : List 𝔹) (nodeCtx : List ℕ)
    (state : Store × 𝔹 × ℝ≥0) : Store × 𝔹 × ℝ≥0 :=
  if state.2.1 then
    let store := state.1
    let ctxBits := encodeContext symWidth nodeCtx
    let dishBits := encodeBitPair ctxBits symBits
    let totals := getNodeCounts store ctxBits
    let dish := getDishCounts store ctxBits symBits
    if dish.1 == 0 then
      (store, false, state.2.2)
    else if dish.1 == 1 then
      let newC := totals.1 - 1
      let newM := totals.2 - 1
      let nodes' := if newC == 0 then radixErase store.1 ctxBits
        else radixInsert store.1 ctxBits (newC, newM)
      let dishes' := radixErase store.2.1 dishBits
      let mat' : ℕ := if newC == 0 then store.2.2 - 1 else store.2.2
      ((nodes', dishes', mat'), true, state.2.2 * riseMass d θ newC newM)
    else
      let newC := totals.1 - 1
      let newDishC := dish.1 - 1
      let nodes' := radixInsert store.1 ctxBits (newC, totals.2)
      let dishes' := radixInsert store.2.1 dishBits (newDishC, dish.2)
      ((nodes', dishes', store.2.2), false, state.2.2 * stayMass d θ newC newDishC dish.2)
  else state

/-- Exact customer deletion / retraction for interpolated Kneser-Ney: removes one
occurrence of `sym` at `ctx` and returns `(updatedStore, inverseWeightRatio)`. -/
ch def removeKneserNey {symWidth : Nat} (store : Store) (d : ℝ) (θ : ℝ)
    (baseProb : ℝ≥0) (ctx : List ℕ) (sym : ℕ) : Store × ℝ≥0 :=
  let symBits := encodeNat symWidth sym
  let out := foldr (fun (nodeCtx : List ℕ) => fun (state : Store × 𝔹 × ℝ≥0) =>
    knRemoveNode (symWidth := symWidth) d θ symBits nodeCtx state)
    (store, true, toNNReal 1) (rootToLeafContexts ctx)
  (out.1, if out.2.1 then out.2.2 * baseProb else out.2.2)

/-! ### Collapsed Sequential Sufficient-Statistic Folds & Declarative `Prob` Operations -/

/-- One collapsed sufficient-statistic step advancing `(store, mass)` by a single
`(ctx, sym)` observation under interpolated Kneser-Ney. -/
ch def advanceKneserNey {symWidth : Nat} (d : ℝ) (θ : ℝ) (baseProb : ℝ≥0)
    (state : Store × ℝ≥0) (obs : List ℕ × ℕ) : Store × ℝ≥0 :=
  let prob := predict (symWidth := symWidth) state.1 d θ baseProb obs.1 obs.2
  (addKneserNey (symWidth := symWidth) state.1 obs.1 obs.2, state.2 * prob)

/-- One collapsed sufficient-statistic step accumulating `(store, logEvidence)`
for a single `(ctx, sym)` observation. -/
ch def logAdvanceKneserNey {symWidth : Nat} (d : ℝ) (θ : ℝ) (baseProb : ℝ≥0)
    (state : Store × ℝ) (obs : List ℕ × ℕ) : Store × ℝ :=
  let prob := predict (symWidth := symWidth) state.1 d θ baseProb obs.1 obs.2
  let lp := match toPositive? (toReal prob) with
    | inl _ => (0 : ℝ)
    | inr p => log p
  (addKneserNey (symWidth := symWidth) state.1 obs.1 obs.2, state.2 + lp)

/-- Sequential collapsed sufficient-statistic fold over a list of `(ctx, sym)`
observations, returning `(finalStore, totalLogEvidence)`. -/
ch def foldKneserNey {symWidth : Nat} (d : ℝ) (θ : ℝ) (baseProb : ℝ≥0)
    (init : Store) (observations : List (List ℕ × ℕ)) : Store × ℝ :=
  foldr (fun (obs : List ℕ × ℕ) => fun (st : Store × ℝ) =>
    logAdvanceKneserNey (symWidth := symWidth) d θ baseProb st obs)
    (init, (0 : ℝ)) observations

/-- One stochastic HPYP CRF seating step at a single level `(nodeCtx, parentProb)`,
reusing `applyNodeStep` to avoid duplicated `RadixMap` transitions. -/
ch def addHPYPStep {symWidth : Nat} (d : ℝ) (θ : ℝ) (symBits : List 𝔹)
    (entry : List ℕ × ℝ≥0) (loopState : Store × 𝔹) ⊢ Prob (Store × 𝔹) := do
  if loopState.2 then
    let curStore := loopState.1
    let ctxBits := encodeContext symWidth entry.1
    let totals := getNodeCounts curStore ctxBits
    let dish := getDishCounts curStore ctxBits symBits
    let wStay := stayMass d θ totals.1 dish.1 dish.2
    let wRise := riseMass d θ totals.1 totals.2 * entry.2
    let openProb : 𝕀 :=
      match toPositive? (toReal (wStay + wRise)) with
      | inl _zero => (1 : 𝕀)
      | inr totalW =>
          match toUnitInterval? (toReal wRise / totalW) with
          | inl _out => (1 : 𝕀)
          | inr unitP => unitP
    let u ← uniform
    let openNew := u < openProb
    return applyNodeStep curStore ctxBits symBits true openNew
  else
    return loopState

/-- Declarative stochastic HPYP CRF customer insertion (`Prob Store`) along the
backoff chain of oldest-first context `ctx`. -/
ch def addHPYP {symWidth : Nat} (store : Store) (d : ℝ) (θ : ℝ) (baseProb : ℝ≥0)
    (ctx : List ℕ) (sym : ℕ) ⊢ Prob Store := do
  let symBits := encodeNat symWidth sym
  let rootPred := restaurantStep store d θ (encodeContext symWidth ([] : List ℕ)) symBits baseProb
  let annotated := (foldr (fun (tok : ℕ) => fun (st : List ℕ × ℝ≥0 × List (List ℕ × ℝ≥0)) =>
    let nextCtx := tok :: st.1
    let nextPred := restaurantStep store d θ (encodeContext symWidth nextCtx) symBits st.2.1
    (nextCtx, nextPred, (nextCtx, st.2.1) :: st.2.2))
    (([] : List ℕ), rootPred, [(([] : List ℕ), baseProb)]) ctx).2.2
  let mut loopState : Store × 𝔹 := (store, true)
  for entry in annotated do
    let nextState ← addHPYPStep (symWidth := symWidth) d θ symBits entry loopState
    loopState := nextState
  return loopState.1

/-- Declarative `Prob` draw of the next finite symbol `Fin [vocab]` directly
from the collapsed hierarchical Pitman-Yor predictive vector. -/
ch def samplePredictive {symWidth vocab : Nat} [NeZero vocab] (store : Store)
    (d : ℝ) (θ : ℝ) (baseVec : ℝ≥0^[vocab]) (ctx : List ℕ) ⊢ Prob (Fin [vocab]) := do
  let probs := predictVector (symWidth := symWidth) store d θ baseVec ctx
  let total : ℝ≥0 := ∑ y : Fin [vocab], probs[y]
  let u ← uniform
  let target : ℝ := toReal u * toReal total
  let picked := (foldr (fun (slot : Fin [vocab]) => fun (st : ℝ × 𝔹 × Fin [vocab]) =>
    let nextCum := st.1 + toReal probs[slot]
    if st.2.1 then st
    else if target < nextCum then (nextCum, true, slot)
    else (nextCum, false, st.2.2)) ((0 : ℝ), false, (0 : Fin [vocab]))
    (indexPositions vocab)).2.2
  return picked

end RePPL.Distributions.PitmanYor.FranchiseRuntime
