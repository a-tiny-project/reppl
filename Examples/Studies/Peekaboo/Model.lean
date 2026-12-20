module

public import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Surface.Literal
public import RePPL.Ch.Surface.Derived.List
public import RePPL.Ch.Meaning.RecursiveMemo
public import RePPL.Distributions.Beta.Code
public import RePPL.Distributions.Beta.Unit
public import RePPL.Distributions.Categorical.Law
public import RePPL.Distributions.Dirichlet.Source
public import RePPL.Distributions.Gamma.Law
public import RePPL.Distributions.PitmanYor.Runtime
public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.Stick.Code
import RePPL.Ch.Syntax.EvalSimp
meta import RePPL.Ch.Surface
meta import RePPL.Ch.Surface.Notation
meta import RePPL.Distributions.Beta.Code
meta import RePPL.Distributions.Beta.Unit
meta import RePPL.Distributions.Dirichlet.Source
meta import RePPL.Distributions.Gamma.Law

/-! # Canonical Peekaboo v1 Model

Peekaboo predicts causal byte streams through a multi-timescale column state
backed by an extensional sorted relational store (`world`), a shared first-order
fragment grammar (`Query`) with cross-row library backoff, a sticky
regime-persistent row schedule (`schedule`), and single-leaf hierarchical
Pitman–Yor emission laws (`pitmanYorLaws`, `lawSticks`, `lawDishes`).

At column `t`, active rows `r = 1, ..., K_t` evaluate their scheduled queries in
an environment `[above, prev]` where `prev` is row `r`'s value from column
`t - 1` (or `unit` when inactive) and `above` is column `t - 1`'s emitted byte
at `r = 1` and `value(r - 1, t)` at `r > 1`. Column `t` emits `byte(t)` inside
the generative process from the leaf-to-root context `[v_{K_t}, ..., v_1]`, and
column `t + 1` reads `byte(t)` causally. Columns `≤ t - 2` are never read. -/

@[expose] public noncomputable section
set_option autoImplicit false

open RePPL Ch Ch.Syntax.Core Distributions

namespace Examples.Studies.Peekaboo.Model

/-- First-order latent and observed values carried by rows and relational cells. -/
ch data Value where
  | unit : Value
  | byte : ℕ → Value
  | entity : ℕ → ℕ → Value
  | pair : Value → Value → Value

/-- Finite first-order query fragments with de Bruijn environment bindings,
call-by-value `letIn` slot sharing, conditionals, structural combinators,
per-sort entity draws, and extensional `world` lookups. -/
ch data Query where
  | var : ℕ → Query
  | literal : ℕ → Query
  | draw : Query
  | drawEntity : ℕ → Query
  | lookup : ℕ → ℕ → Query → Query
  | choose : Query → Query
  | leftOf : Query → Query
  | rightOf : Query → Query
  | both : Query → Query → Query
  | same : Query → Query → Query
  | letIn : Query → Query → Query
  | when : Query → Query → Query → Query

open Examples.Studies.Peekaboo.Model.Value Examples.Studies.Peekaboo.Model.Query

/-- A row schedule entry: its query fragment and whether it terminates the column. -/
abbrev Entry : Ch.Syntax.Type.Ty := ty% Query × 𝔹

ch def labels over context {n : Nat} ⊢ ℕ^[n + 1] :=
  (fun lane : Fin (n + 1) => lane.val)

ch def index (bound : ℕ) ⊢ Prob ℕ := do
  let u ← uniform
  return natFloor (toReal u * (toReal bound + 1))

ch def posSucc (i : ℕ) ⊢ ℝ>0 :=
  match toPositive? (toReal i + 1) with
  | inl _ => (1 : ℝ>0)
  | inr positive => positive

ch def pairing (a : ℕ) (b : ℕ) ⊢ ℕ :=
  (a + b) * (a + b + 1) / 2 + b

/-- Injective Gödel numbering of `Value` into `ℕ`. -/
ch def encodeValue (v : Value) ⊢ ℕ :=
  fold v fun
    | unit => (0 : ℕ)
    | byte b => 1 + 4 * b
    | entity s id => 2 + 4 * pairing s id
    | pair a b => 3 + 4 * pairing a b

ch def leftValue (v : Value) ⊢ Value :=
  match v with
  | unit => unit
  | byte _ => unit
  | entity _ _ => unit
  | pair a _ => a

ch def rightValue (v : Value) ⊢ Value :=
  match v with
  | unit => unit
  | byte _ => unit
  | entity _ _ => unit
  | pair _ b => b

ch def truthy (v : Value) ⊢ 𝔹 :=
  match v with
  | unit => false
  | byte b => 0 < b
  | entity _ _ => true
  | pair _ _ => true

ch def byteOf (v : Value) ⊢ ℕ :=
  match v with
  | unit => 0
  | byte b => b
  | entity _ _ => 0
  | pair _ _ => 0

ch def nthValue (env : List Value) (idx : ℕ) ⊢ Value :=
  let total := env.length
  (foldr (fun (item : Value) => fun (state : Value × ℕ) =>
    if state.2 + 1 + idx == total then (item, state.2 + 1)
    else (state.1, state.2 + 1)) (unit, (0 : ℕ)) env).1

/-- Per-depth concentration parameters `α_r > 0`. -/
ch def strengths ⊢ Prob (ℕ → ℝ>0) :=
  mem (r : ℕ) ↦ Gamma.Code.gamma 1 1

/-- Per-depth discount parameters `d_r ∈ [0, 1]`. -/
ch def discounts ⊢ Prob (ℕ → 𝕀) :=
  mem (r : ℕ) ↦ Beta.Code.beta 1 2

/-- Per-depth positive discount pairs `(1 - d_r, d_r)` for stick-breaking tables. -/
ch def discountPairs ⊢ Prob (ℕ → ℝ>0^[2]) :=
  mem (r : ℕ) ↦ Dirichlet.Source.source 1 ⟨(lane : Fin [2]) ↦ (1 : ℝ>0)⟩

/-- Per-row regime switch probabilities `ρ_r ∈ [0, 1]` (persistence `1 - ρ_r`). -/
ch def switchRates ⊢ Prob (ℕ → 𝕀) :=
  mem (r : ℕ) ↦ Beta.Code.beta 1 3

/-- Per-sort Pitman–Yor stick-breaking weights `GEM(d_s, α_s)` for entity sorts. -/
ch def entitySticks (strength : ℕ → ℝ>0) (discount : ℕ → ℝ>0^[2]) ⊢ Prob ((ℕ × ℕ) → ℝ>0) :=
  mem (key : ℕ × ℕ) ↦
    Beta.Code.gammaRatio (discount key.1)[0] (strength key.1 + posSucc key.2 * (discount key.1)[1])

/-- Draw an entity from sort `sort`'s Pitman–Yor stick measure. -/
ch def sampleEntity (sticks : (ℕ × ℕ) → ℝ>0) (sort : ℕ) ⊢ Measure Value := do
  let id ← Stick.Code.search (fun (i : ℕ) => sticks (sort, i))
  lift (pure (entity sort id))

/-- Collapsed Pitman–Yor entity seating step assigning canonical sequential IDs `0, 1, ...`
on newly opened tables. -/
ch def canonicalEntityDraw (d : ℝ) (θ : ℝ) (sort : ℕ) (seating : List ℕ)
    ⊢ Prob (Value × List ℕ) := do
  let label ← categorical (PitmanYor.Runtime.seatWeights d θ seating)
  return (entity sort label, seating ++ [label])

/-- Exact Pitman–Yor Chinese restaurant urn per sort `(sort, customer)`, assigning
canonical sequential entity IDs `entity sort 0, entity sort 1, ...` as tables open. -/
ch def entityUrn (strength : ℕ → ℝ>0) (discount : ℕ → 𝕀)
    ⊢ Prob ((ℕ × ℕ) → Value × 𝔹 × ℕ) :=
  mem rec seat (key : ℕ × ℕ) by key.2 ↦ do
    if key.2 < 1 then
      return (entity key.1 0, true, (1 : ℕ))
    else
      let prev : Value × 𝔹 × ℕ :=
        (seat? (key.1, key.2 - 1)).getD (entity key.1 0, true, (1 : ℕ))
      let u ← uniform
      let draw := toReal u * (toReal key.2 + toReal (strength key.1))
      let j := natFloor draw
      if j < key.2 then
        let picked : Value × 𝔹 × ℕ :=
          (seat? (key.1, j)).getD (entity key.1 0, true, (1 : ℕ))
        let joinTable := if picked.2.1 then draw - toReal j < 1 - toReal (discount key.1) else true
        if joinTable then
          return (picked.1, false, prev.2.2)
        else
          return (entity key.1 prev.2.2, true, prev.2.2 + 1)
      else
        return (entity key.1 prev.2.2, true, prev.2.2 + 1)

/-- Memoized extensional sorted relational store `world(rel, sort, arg)` backed by
each sort's Pitman–Yor entity urn. -/
ch def world (urn : (ℕ × ℕ) → Value × 𝔹 × ℕ) ⊢ Prob ((ℕ × ℕ × Value) → Value) :=
  mem (key : ℕ × ℕ × Value) ↦
    pure (urn (key.2.1, 2 * pairing key.1 (encodeValue key.2.2))).1

/-- Invocation-indexed entity draws sharing each sort's Pitman–Yor urn with `world`. -/
ch def entityDraws (urn : (ℕ × ℕ) → Value × 𝔹 × ℕ) ⊢ Prob ((ℕ × ℕ) → Value) :=
  mem (key : ℕ × ℕ) ↦
    pure (urn (key.1, 2 * key.2 + 1)).1

/-- Invocation-indexed uniform byte draws for `Query.draw`. -/
ch def uniformDraws (top : ℕ) ⊢ Prob (ℕ → ℕ) :=
  mem (slot : ℕ) ↦ index top

/-- Subcritical first-order fragment grammar with DAG reuse of `earlier` fragments. -/
ch def grammar (top : ℕ) (sorts : ℕ) (relations : ℕ) (maxVars : ℕ)
    (earlier : ℕ → Query) (k : ℕ) (α : ℝ>0) ⊢ Measure Query :=
  fix () fun (state : Unit) (again : Unit → Thunk (Measure Query)) => do
    let u ← uniform
    let j := natFloor (toReal u * (toReal k + toReal α))
    let reuse := j < k
    if reuse then lift (pure (earlier j))
    else
      let leaf ← Prelude.Bernoulli.bernoulli (Surface.Literal.interval 2 3)
      if leaf then
        let kind ← index 3
        let v ← index maxVars
        let b ← index top
        let s ← index sorts
        lift (pure (
          if kind < 1 then var v
          else if kind < 2 then literal b
          else if kind < 3 then draw
          else drawEntity s))
      else
        let a ← force (again state)
        let unary ← Prelude.Bernoulli.bernoulli (Surface.Literal.interval 2 5)
        if unary then
          let ukind ← index 3
          let rel ← index relations
          let s ← index sorts
          lift (pure (
            if ukind < 1 then choose a
            else if ukind < 2 then leftOf a
            else if ukind < 3 then rightOf a
            else lookup rel s a))
        else
          let b ← force (again state)
          let ternary ← Prelude.Bernoulli.bernoulli (Surface.Literal.interval 1 4)
          if ternary then
            let c ← force (again state)
            lift (pure (when a b c))
          else
            let bkind ← index 2
            lift (pure (
              if bkind < 1 then both a b
              else if bkind < 2 then same a b
              else letIn a b))

/-- Promoted probability-grade Fragment Grammar adaptor draw (`Prob Query`). -/
ch def grammarProb (top : ℕ) (sorts : ℕ) (relations : ℕ) (maxVars : ℕ)
    (earlier : ℕ → Query) (k : ℕ) (α : ℝ>0) ⊢ Prob Query :=
  promote (grammar top sorts relations maxVars earlier k α)

/-- Shared cross-row library of reusable `Query` fragments. -/
ch def fragments (top : ℕ) (sorts : ℕ) (relations : ℕ) (maxVars : ℕ) (α : ℝ>0)
    ⊢ Prob (ℕ → Query) :=
  mem rec frag (k : ℕ) by k ↦
    grammarProb top sorts relations maxVars
      (fun (i : ℕ) => (frag? i).getD (var 0)) k α

/-- Per-row `(Query, last)` urns backing off to the shared fragment library. -/
ch def rowLibrary (frag : ℕ → Query) (α : ℝ>0) ⊢ Prob ((ℕ × ℕ) → Entry) :=
  mem rec entry (key : ℕ × ℕ) by key.2 ↦ do
    let u ← uniform
    let j := natFloor (toReal u * (toReal key.2 + toReal α))
    if j < key.2 then
      return entry (key.1, j)
    else
      let last ← Prelude.Bernoulli.bernoulli (Surface.Literal.interval 1 2)
      return (frag (pairing key.1 key.2), last)

/-- Sticky regime-persistent HDP-HMM schedule: row `r` at column `t` retains
`entry(r, t - 1)` with probability `1 - switchRate r` and draws from row `r`'s
library urn on switches. -/
ch def schedule (rowEntry : (ℕ × ℕ) → Entry) (switchRate : ℕ → 𝕀)
    ⊢ Prob ((ℕ × ℕ) → Entry × ℕ) :=
  mem rec active (key : ℕ × ℕ) by key.2 ↦ do
    if key.2 < 1 then
      return (rowEntry (key.1, 0), (1 : ℕ))
    else
      let prev := (active? (key.1, key.2 - 1)).getD (rowEntry (key.1, 0), (1 : ℕ))
      let switch ← Prelude.Bernoulli.bernoulli (switchRate key.1)
      if switch then
        return (rowEntry (key.1, prev.2), prev.2 + 1)
      else
        return prev

/-- Single-leaf hierarchical Pitman–Yor stick-breaking weights `GEM(d_r, α_r)` per context path. -/
ch def lawSticks (strength : ℕ → ℝ>0) (discount : ℕ → ℝ>0^[2])
    ⊢ Prob ((List Value × ℕ) → ℝ>0) :=
  mem (key : List Value × ℕ) ↦
    Beta.Code.gammaRatio (discount key.1.length)[0]
      (strength key.1.length + posSucc key.2 * (discount key.1.length)[1])

/-- Sample one symbol from the stick-breaking hierarchical Pitman–Yor law at `path`. -/
ch def sampleLaw {n : Nat} (base : ℝ>0^[n + 1])
    (sticks : (List Value × ℕ) → ℝ>0) (dish : (List Value × ℕ) → ℕ)
    (path : List Value) ⊢ Measure ℕ :=
  match path with
  | [] => lift do
    let lane ← categorical ⟨(j : Fin [n + 1]) ↦ toNNReal (toReal base[j])⟩
    return (labels (n := n))[lane]
  | _ :: _ => do
    let table ← Stick.Code.search (fun (k : ℕ) => sticks (path, k))
    lift (pure (dish (path, table)))

/-- Exact single-leaf hierarchical Pitman–Yor byte urns `PY(d_r, α_r, laws shallower)`
backing off leaf-to-root (`head :: shallower -> shallower -> []`). -/
ch def pitmanYorLaws {n : Nat} (base : ℝ>0^[n + 1]) (strength : ℕ → ℝ>0) (discount : ℕ → 𝕀)
    ⊢ Prob ((List Value × ℕ) → ℕ × 𝔹 × ℕ) :=
  mem rec seat (key : List Value × ℕ) by (key.1.length, key.2) ↦ do
    if key.1.length < 1 then
      let lane ← categorical ⟨(j : Fin [n + 1]) ↦ toNNReal (toReal base[j])⟩
      return ((labels (n := n))[lane], true, (1 : ℕ))
    else if key.2 < 1 then
      match key.1 with
      | [] =>
        let lane ← categorical ⟨(j : Fin [n + 1]) ↦ toNNReal (toReal base[j])⟩
        return ((labels (n := n))[lane], true, (1 : ℕ))
      | head :: shallower =>
        let parent : ℕ × 𝔹 × ℕ :=
          (seat? (shallower, encodeValue head)).getD ((0 : ℕ), true, (1 : ℕ))
        return (parent.1, true, (1 : ℕ))
    else
      let prev : ℕ × 𝔹 × ℕ :=
        (seat? (key.1, key.2 - 1)).getD ((0 : ℕ), true, (1 : ℕ))
      let depth := key.1.length
      let u ← uniform
      let draw := toReal u * (toReal key.2 + toReal (strength depth))
      let j := natFloor draw
      if j < key.2 then
        let picked : ℕ × 𝔹 × ℕ :=
          (seat? (key.1, j)).getD ((0 : ℕ), true, (1 : ℕ))
        let joinTable := if picked.2.1 then draw - toReal j < 1 - toReal (discount depth) else true
        if joinTable then
          return (picked.1, false, prev.2.2)
        else
          match key.1 with
          | [] => return (picked.1, false, prev.2.2)
          | head :: shallower =>
            let parent : ℕ × 𝔹 × ℕ :=
              (seat? (shallower, pairing (encodeValue head) prev.2.2)).getD ((0 : ℕ), true, (1 : ℕ))
            return (parent.1, true, prev.2.2 + 1)
      else
        match key.1 with
        | [] => return (prev.1, false, prev.2.2)
        | head :: shallower =>
          let parent : ℕ × 𝔹 × ℕ :=
            (seat? (shallower, pairing (encodeValue head) prev.2.2)).getD ((0 : ℕ), true, (1 : ℕ))
          return (parent.1, true, prev.2.2 + 1)

ch def lawDishOf (pyLaws : (List Value × ℕ) → ℕ × 𝔹 × ℕ) ⊢ (List Value × ℕ) → ℕ :=
  fun k => (pyLaws k).1

ch def zeroLawDish ⊢ (List Value × ℕ) → ℕ :=
  fun unused => (0 : ℕ)

ch def emptyFrag ⊢ ℕ → Query :=
  fun unused => var 0

/-- Special `d_r = 0` hierarchical Dirichlet byte laws `Dir(α_r · laws shallower)`. -/
ch def dirichletLaws {n : Nat} (base : ℝ>0^[n + 1]) (strength : ℕ → ℝ>0)
    ⊢ Prob (List Value → ℝ>0^[n + 1]) :=
  mem rec weights (path : List Value) by path.length ↦
    match path with
    | [] => pure base
    | _ :: shallower =>
      Dirichlet.Source.source n
        ⟨(lane : Fin [n + 1]) ↦ strength path.length * (weights shallower)[lane]⟩

/-- Structural catamorphism evaluator for `Query` in environment `env` (initialized
at `[above, prev]`), lazy in untaken `when` branches and sharing `letIn` slot draws
by value. -/
ch def evalQuery (uniformDrawTable : ℕ → ℕ) (entityDrawTable : (ℕ × ℕ) → Value)
    (worldTable : (ℕ × ℕ × Value) → Value) (lawDrawTable : (List Value × ℕ) → ℕ)
    (origin : ℕ) (q : Query) (env : List Value) (slot : ℕ) ⊢ Value × ℕ :=
  (fold q fun
    | var idx => fun (st : List Value × ℕ) => (nthValue st.1 idx, st.2 + 1)
    | literal b => fun (st : List Value × ℕ) => (byte b, st.2 + 1)
    | draw => fun (st : List Value × ℕ) =>
        (byte (uniformDrawTable (pairing origin st.2)), st.2 + 1)
    | drawEntity s => fun (st : List Value × ℕ) =>
        (entityDrawTable (s, pairing origin st.2), st.2 + 1)
    | lookup rel s arg => fun (st : List Value × ℕ) =>
        let first := arg (st.1, st.2 + 1)
        (worldTable (rel, s, first.1), first.2)
    | choose arg => fun (st : List Value × ℕ) =>
        let first := arg (st.1, st.2 + 1)
        (byte (lawDrawTable ([first.1], pairing origin st.2)), first.2)
    | leftOf arg => fun (st : List Value × ℕ) =>
        let first := arg (st.1, st.2 + 1)
        (leftValue first.1, first.2)
    | rightOf arg => fun (st : List Value × ℕ) =>
        let first := arg (st.1, st.2 + 1)
        (rightValue first.1, first.2)
    | both a b => fun (st : List Value × ℕ) =>
        let first := a (st.1, st.2 + 1)
        let second := b (st.1, first.2)
        (pair first.1 second.1, second.2)
    | same a b => fun (st : List Value × ℕ) =>
        let first := a (st.1, st.2 + 1)
        let second := b (st.1, first.2)
        (byte (if first.1 == second.1 then (1 : ℕ) else (0 : ℕ)), second.2)
    | letIn bound body => fun (st : List Value × ℕ) =>
        let first := bound (st.1, st.2 + 1)
        body (first.1 :: st.1, first.2)
    | when cond yes no => fun (st : List Value × ℕ) =>
        let first := cond (st.1, st.2 + 1)
        if truthy first.1 then yes (st.1, first.2) else no (st.1, first.2)) (env, slot)

ch def firstSub (q : Query) (env : List Value) ⊢ Unit ⊕ (Query × List Value) :=
  match q with
  | var _ => inl ()
  | literal _ => inl ()
  | draw => inl ()
  | drawEntity _ => inl ()
  | lookup _ _ arg => inr (arg, env)
  | choose arg => inr (arg, env)
  | leftOf arg => inr (arg, env)
  | rightOf arg => inr (arg, env)
  | both a _ => inr (a, env)
  | same a _ => inr (a, env)
  | letIn bound _ => inr (bound, env)
  | when cond _ _ => inr (cond, env)

ch def secondSub (q : Query) (env : List Value) (firstVal : Value)
    ⊢ Unit ⊕ (Query × List Value) :=
  match q with
  | var _ => inl ()
  | literal _ => inl ()
  | draw => inl ()
  | drawEntity _ => inl ()
  | lookup _ _ _ => inl ()
  | choose _ => inl ()
  | leftOf _ => inl ()
  | rightOf _ => inl ()
  | both _ b => inr (b, env)
  | same _ b => inr (b, env)
  | letIn _ body => inr (body, firstVal :: env)
  | when _ yes no => inr (if truthy firstVal then yes else no, env)

ch def isUniformDraw (q : Query) ⊢ 𝔹 :=
  match q with
  | var _ => false
  | literal _ => false
  | draw => true
  | drawEntity _ => false
  | lookup _ _ _ => false
  | choose _ => false
  | leftOf _ => false
  | rightOf _ => false
  | both _ _ => false
  | same _ _ => false
  | letIn _ _ => false
  | when _ _ _ => false

ch def isChooseDraw (q : Query) ⊢ 𝔹 :=
  match q with
  | var _ => false
  | literal _ => false
  | draw => false
  | drawEntity _ => false
  | lookup _ _ _ => false
  | choose _ => true
  | leftOf _ => false
  | rightOf _ => false
  | both _ _ => false
  | same _ _ => false
  | letIn _ _ => false
  | when _ _ _ => false

ch def finishPure (entityDrawTable : (ℕ × ℕ) → Value) (worldTable : (ℕ × ℕ × Value) → Value)
    (lawDrawTable : (List Value × ℕ) → ℕ) (origin : ℕ)
    (q : Query) (env : List Value) (firstVal : Value) (secondVal : Value) (hereSlot : ℕ)
    ⊢ Value :=
  match q with
  | var idx => nthValue env idx
  | literal b => byte b
  | draw => unit
  | drawEntity s => entityDrawTable (s, pairing origin hereSlot)
  | lookup rel s _ => worldTable (rel, s, firstVal)
  | choose _ => byte (lawDrawTable ([firstVal], pairing origin hereSlot))
  | leftOf _ => leftValue firstVal
  | rightOf _ => rightValue firstVal
  | both _ _ => pair firstVal secondVal
  | same _ _ => byte (if firstVal == secondVal then (1 : ℕ) else (0 : ℕ))
  | letIn _ _ => secondVal
  | when _ _ _ => secondVal

/-- Two-subcall recursive `Measure` evaluator for `Query` (CPS-promotable under `Accept.generative`). -/
ch def run (top : ℕ) (entityDrawTable : (ℕ × ℕ) → Value) (worldTable : (ℕ × ℕ × Value) → Value)
    (lawDrawTable : (List Value × ℕ) → ℕ) (origin : ℕ)
    (q : Query) (env : List Value) (slot : ℕ) ⊢ Measure (Value × ℕ) :=
  fix (q, env, slot)
    fun (st : Query × List Value × ℕ)
        (again : Query × List Value × ℕ → Thunk (Measure (Value × ℕ))) => do
      let curQ := st.1
      let curEnv := st.2.1
      let curSlot := st.2.2
      let firstOut ← (match firstSub curQ curEnv with
        | inl _ => lift (pure (unit, curSlot + 1))
        | inr sub => force (again (sub.1, sub.2, curSlot + 1)))
      let secondOut ← (match secondSub curQ curEnv firstOut.1 with
        | inl _ => lift (pure (unit, firstOut.2))
        | inr sub => force (again (sub.1, sub.2, firstOut.2)))
      if isUniformDraw curQ then
        let b ← lift (index top)
        lift (pure (byte b, secondOut.2))
      else
        lift (pure (finishPure entityDrawTable worldTable lawDrawTable origin
          curQ curEnv firstOut.1 secondOut.1 curSlot, secondOut.2))

/-- Evaluate a `Query` against explicit probability vectors `weights` (`d_r = 0`). -/
ch def runWeights {n : Nat} (weights : List Value → ℝ>0^[n + 1])
    (entityDrawTable : (ℕ × ℕ) → Value) (worldTable : (ℕ × ℕ × Value) → Value) (origin : ℕ)
    (q : Query) (env : List Value) (slot : ℕ) ⊢ Measure (Value × ℕ) :=
  fix (q, env, slot)
    fun (st : Query × List Value × ℕ)
        (again : Query × List Value × ℕ → Thunk (Measure (Value × ℕ))) => do
      let curQ := st.1
      let curEnv := st.2.1
      let curSlot := st.2.2
      let firstOut ← (match firstSub curQ curEnv with
        | inl _ => lift (pure (unit, curSlot + 1))
        | inr sub => force (again (sub.1, sub.2, curSlot + 1)))
      let secondOut ← (match secondSub curQ curEnv firstOut.1 with
        | inl _ => lift (pure (unit, firstOut.2))
        | inr sub => force (again (sub.1, sub.2, firstOut.2)))
      if isUniformDraw curQ then
        let lane ← lift (categorical ⟨(i : Fin [n + 1]) ↦ (1 : ℝ≥0)⟩)
        lift (pure (byte (labels (n := n))[lane], secondOut.2))
      else if isChooseDraw curQ then
        let lane ← lift (categorical ⟨(i : Fin [n + 1]) ↦ toNNReal (toReal (weights [firstOut.1])[i])⟩)
        lift (pure (byte (labels (n := n))[lane], secondOut.2))
      else
        lift (pure (finishPure entityDrawTable worldTable zeroLawDish origin
          curQ curEnv firstOut.1 secondOut.1 curSlot, secondOut.2))

/-- Collect column `t`'s leaf-to-root context path `[v_{K_t}, ..., v_1]`. -/
ch def column (active : (ℕ × ℕ) → Entry × ℕ) (value : (ℕ × ℕ) → Value)
    (t : ℕ) (r : ℕ) (path : List Value) ⊢ Measure (List Value) :=
  fix (r, path)
    fun (st : ℕ × List Value) (again : ℕ × List Value → Thunk (Measure (List Value))) =>
      if (active (st.1, t)).1.2 then lift (pure (value (st.1, t) :: st.2))
      else force (again (st.1 + 1, value (st.1, t) :: st.2))

/-- Causal generative column and byte table ordered by `(t, phase, r)`.
At `phase = 0`, active rows `r = 1, ..., K_t ≤ maxRows` evaluate in `[above, prev]`
where `above` at `r = 1` is column `t - 1`'s emitted byte `(t - 1, 1, 0)`. At
`phase = 1`, column `t` emits `byte(t)` from `lawDrawTable` along `[v_{K_t}, ..., v_1]`. -/
ch def stream (maxRows : ℕ) (active : (ℕ × ℕ) → Entry × ℕ)
    (uniformDrawTable : ℕ → ℕ) (entityDrawTable : (ℕ × ℕ) → Value)
    (worldTable : (ℕ × ℕ × Value) → Value) (lawDrawTable : (List Value × ℕ) → ℕ)
    ⊢ Prob ((ℕ × ℕ × ℕ) → 𝔹 × Value × List Value) :=
  mem rec cell (key : ℕ × ℕ × ℕ) by (key.1, key.2.1, key.2.2) ↦ do
    let t := key.1
    let phase := key.2.1
    let r := key.2.2
    if phase < 1 then
      if r < 1 then
        return (true, unit, ([] : List Value))
      else
        let below := (cell? (t, 0, r - 1)).getD (true, unit, ([] : List Value))
        if below.1 then
          let prevCell := if t < 1 then (false, unit, ([] : List Value))
            else (cell? (t - 1, 0, r)).getD (false, unit, ([] : List Value))
          let prev := prevCell.2.1
          let above := if r < 2 then
              (if t < 1 then unit
               else ((cell? (t - 1, 1, 0)).getD (false, unit, ([] : List Value))).2.1)
            else below.2.1
          let entryHere := (active (r, t)).1
          let out := evalQuery uniformDrawTable entityDrawTable worldTable lawDrawTable
            (pairing t r) entryHere.1 [above, prev] 0
          let keepGoing := if entryHere.2 then false else r < maxRows
          return (keepGoing, out.1, out.1 :: below.2.2)
        else
          return (false, unit, below.2.2)
    else
      let summary := (cell? (t, 0, maxRows)).getD (false, unit, ([] : List Value))
      let emitted := byte (lawDrawTable (summary.2.2, t))
      return (false, emitted, summary.2.2)

/-- Column value table when byte feedback is clamped to an observed prefix `observedAt`. -/
ch def clampedColumns (maxRows : ℕ) (active : (ℕ × ℕ) → Entry × ℕ)
    (uniformDrawTable : ℕ → ℕ) (entityDrawTable : (ℕ × ℕ) → Value)
    (worldTable : (ℕ × ℕ × Value) → Value) (lawDrawTable : (List Value × ℕ) → ℕ)
    (observedAt : ℕ → Value)
    ⊢ Prob ((ℕ × ℕ) → 𝔹 × Value × List Value) :=
  mem rec cell (key : ℕ × ℕ) by (key.1, key.2) ↦ do
    let t := key.1
    let r := key.2
    if r < 1 then
      return (true, unit, ([] : List Value))
    else
      let below := (cell? (t, r - 1)).getD (true, unit, ([] : List Value))
      if below.1 then
        let prevCell := if t < 1 then (false, unit, ([] : List Value))
          else (cell? (t - 1, r)).getD (false, unit, ([] : List Value))
        let prev := prevCell.2.1
        let above := if r < 2 then
            (if t < 1 then unit else observedAt (t - 1))
          else below.2.1
        let entryHere := (active (r, t)).1
        let out := evalQuery uniformDrawTable entityDrawTable worldTable lawDrawTable
          (pairing t r) entryHere.1 [above, prev] 0
        let keepGoing := if entryHere.2 then false else r < maxRows
        return (keepGoing, out.1, out.1 :: below.2.2)
      else
        return (false, unit, below.2.2)

ch def chance {n : Nat} (weights : ℝ>0^[n + 1]) (b : ℕ) ⊢ ℝ≥0 :=
  ∑ lane : Fin [n + 1], if (labels (n := n))[lane] == b then toNNReal (toReal weights[lane]) else 0

ch def uniformBytes ⊢ ℝ>0^[256] :=
  ⟨(lane : Fin [256]) ↦ (1/256 : ℝ>0)⟩

/-- Unconditioned generative Peekaboo v1 law over byte streams (`Prob (List ℕ)`). -/
ch def text {n : Nat} (base : ℝ>0^[n + 1]) (top : ℕ) (maxRows : ℕ)
    (sorts : ℕ) (relations : ℕ) (maxVars : ℕ)
    (αLib : ℝ>0) (αRow : ℝ>0) (times : List ℕ) ⊢ Prob (List ℕ) := do
  let lawStrength ← strengths
  let lawDiscount ← discounts
  let entStrength ← strengths
  let entDiscount ← discounts
  let switchRate ← switchRates
  let entUrn ← entityUrn entStrength entDiscount
  let worldTable ← world entUrn
  let entDraws ← entityDraws entUrn
  let uDraws ← uniformDraws top
  let pyLaws ← pitmanYorLaws base lawStrength lawDiscount
  let frag ← fragments top sorts relations maxVars αLib
  let rowEntry ← rowLibrary frag αRow
  let active ← schedule rowEntry switchRate
  let cell ← stream maxRows active uDraws entDraws worldTable (lawDishOf pyLaws)
  return times.map fun (t : ℕ) => byteOf (cell (t, 1, 0)).2.1

/-- Conditioned zero-particle-waste byte scoring under clamped causal byte feedback. -/
ch def observed {n : Nat} (base : ℝ>0^[n + 1]) (top : ℕ) (maxRows : ℕ)
    (sorts : ℕ) (relations : ℕ) (maxVars : ℕ)
    (αLib : ℝ>0) (αRow : ℝ>0) (bytes : List ℕ) ⊢ Measure Unit := do
  let lawStrength ← strengths
  let lawDiscount ← discounts
  let entStrength ← strengths
  let entDiscount ← discounts
  let switchRate ← switchRates
  let weights ← dirichletLaws base lawStrength
  let entUrn ← entityUrn entStrength entDiscount
  let worldTable ← world entUrn
  let entDraws ← entityDraws entUrn
  let uDraws ← uniformDraws top
  let pyLaws ← pitmanYorLaws base lawStrength lawDiscount
  let frag ← fragments top sorts relations maxVars αLib
  let rowEntry ← rowLibrary frag αRow
  let active ← schedule rowEntry switchRate
  let observedAt := fun (idx : ℕ) =>
    nthValue (bytes.map fun (b : ℕ) => byte b) idx
  let col ← clampedColumns maxRows active uDraws entDraws worldTable
    (lawDishOf pyLaws) observedAt
  let mut t : ℕ := 0
  for b in bytes do
    let path := (col (t, maxRows)).2.2
    score (chance (weights path) b)
    t := t + 1
  return ()

ch def byteText (αLib : ℝ>0) (αRow : ℝ>0) (times : List ℕ) ⊢ Prob (List ℕ) :=
  text uniformBytes 255 6 7 7 7 αLib αRow times

ch def byteObserved (αLib : ℝ>0) (αRow : ℝ>0) (bytes : List ℕ) ⊢ Measure Unit :=
  observed uniformBytes 255 6 7 7 7 αLib αRow bytes

end Examples.Studies.Peekaboo.Model
