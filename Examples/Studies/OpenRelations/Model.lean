module

public import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Surface.Literal
public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.PitmanYor.Runtime
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations.Model

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Distributions

abbrev Report := ty% {src : ℕ, rel : ℕ, left : ℕ, right : ℕ}
abbrev Prompt := ty% {src : ℕ, word : ℕ}
abbrev Scene := ty% {reports : List Report, prompts : List Prompt}
abbrev Edge := ty% {src : ℕ, rel : ℕ, dst : ℕ}
abbrev Graph := ty% List Edge
abbrev Hop := ty% {rel : ℕ, backward : 𝔹}
abbrev Path := ty% List Hop
abbrev Bound := ty% Option (List Unit)
abbrev Prior := ty% {shared : 𝔹, bound : Bound}
abbrev Lexicon := ty% List (ℕ × Path)
abbrev Support := ty% {pool : List ℕ, hits : List ℕ}

def ticks {Γ : Ctx} : Nat → Val Γ (.list .unit)
  | 0 => ch% []
  | n+1 => ch% () :: ticks n

ch def flip (p : 𝕀) ⊢ Prob 𝔹 := do
  let u ← uniform
  return u < p

ch def member (x : ℕ) (xs : List ℕ) ⊢ 𝔹 :=
  foldr (fun (y : ℕ) (found : 𝔹) => x == y || found) false xs

ch def insert (x : ℕ) (xs : List ℕ) ⊢ List ℕ :=
  if member x xs then xs else x :: xs

ch def entities (rs : List Report) ⊢ List ℕ :=
  foldr (fun (r : Report) (xs : List ℕ) => insert r.src (insert r.left (insert r.right xs))) [] rs

ch def primitives (rs : List Report) (seen : List ℕ) ⊢ List ℕ :=
  foldr (fun (r : Report) (xs : List ℕ) => insert r.rel xs) seen rs

ch def select (xs : List ℕ) (i : ℕ) ⊢ ℕ :=
  let state := foldr (fun (x : ℕ) (s : ℕ × ℕ) =>
    (s.1 - 1, if s.1 - 1 == i then x else s.2)) ((xs.length, 0) : ℕ × ℕ) xs
  state.2

ch def choose (xs : List ℕ) ⊢ Prob ℕ := do
  let i ← categorical (xs.map fun x => (1 : ℝ≥0))
  return select xs i

ch def resolve (rs : List Report) ⊢ Prob Graph := do
  let mut g : Graph := []
  for r in rs do
    let pick ← (if r.left == r.right then pure true else flip (1/2))
    let y := if pick then r.left else r.right
    g := {src := r.src, rel := r.rel, dst := y} :: g
  return g

ch def predecessors (g : Graph) (h : Hop) (ys : List ℕ) ⊢ List ℕ :=
  foldr (fun (e : Edge) (xs : List ℕ) =>
    let x := if h.backward then e.dst else e.src
    let y := if h.backward then e.src else e.dst
    if e.rel == h.rel && member y ys then x :: xs else xs) [] g

ch def holds (g : Graph) (path : Path) (x y : ℕ) ⊢ 𝔹 :=
  member x (foldr (fun (h : Hop) (zs : List ℕ) => predecessors g h zs) [y] path)

ch def hop (rels : List ℕ) ⊢ Prob Hop := do
  let r ← choose rels
  let d ← flip (1/2)
  return {rel := r, backward := d}

ch def nextUnit (state : List Unit) ⊢ Measure (List Unit ⊕ List Unit) := do
  let stop ← Code.flip (Surface.Literal.interval 1 2)
  match (if stop then inl () else inr () : Unit ⊕ Unit) with
  | inl done => do
    let result ← lift (pure state)
    return inr result
  | inr more => lift (pure (inl (() :: state)))

ch def openLength : Prob (List Unit) :=
  Code.stateLoop ([] : List Unit) fun state => nextUnit state

ch def lengthPrior (bound : Bound) ⊢ Prob (List Unit) :=
  match bound with
  | none => openLength
  | some extra => do
    let mut count : List Unit := []
    let mut growing := true
    for tick in extra do
      let more ← (if growing then flip (1/2) else pure false)
      growing := growing && more
      count := if growing then () :: count else count
    return count

ch def lookup (words : Lexicon) (w : ℕ) ⊢ Path :=
  foldr (fun (entry : ℕ × Path) (rest : Path) =>
    if entry.1 == w then entry.2 else rest) [] words

ch def program (prior : Prior) (rels : List ℕ) (words : Lexicon) (w : ℕ) ⊢ Prob Path := do
  let source ← (if prior.shared then choose (w :: words.map fun e => e.1) else pure w)
  let borrowed := lookup words source
  let steps ← (if borrowed.length == 0 then do
    let extra ← lengthPrior prior.bound
    return () :: extra
  else pure (borrowed.map fun h => ()))
  let mut path : Path := []
  for tick in steps do
    let step ← hop rels
    path := step :: path
  return path

ch def support (g : Graph) (xs : List ℕ) (x : ℕ) (path : Path) ⊢ Support :=
  let others := foldr (fun (y : ℕ) (ys : List ℕ) => if x == y then ys else y :: ys) [] xs
  let pool := if others.length == 0 then [x] else others
  let hits := foldr (fun (y : ℕ) (ys : List ℕ) =>
    if holds g path x y then y :: ys else ys) [] pool
  {pool := pool, hits := hits}

ch def uniformMass (xs : List ℕ) (x : ℕ) ⊢ ℝ≥0 :=
  match toNonzero? (toReal xs.length) with
  | inl _zero => 0
  | inr n => if member x xs then toNNReal (1 / n) else 0

ch def probability (s : Support) (y : ℕ) ⊢ ℝ≥0 :=
  let base := uniformMass s.pool y
  if s.hits.length == 0 then base
  else (1/8) * base + (7/8) * uniformMass s.hits y

ch def emit (s : Support) ⊢ Prob ℕ := do
  let i ← categorical (s.pool.map fun y => probability s y)
  return select s.pool i

ch def interpret (prior : Prior) (scenes : List Scene) ⊢ Prob (Lexicon × List Support) := do
  let mut words : Lexicon := []
  let mut rels : List ℕ := []
  let mut rows : List Support := []
  for scene in scenes do
    let g ← resolve scene.reports
    let xs := entities scene.reports
    rels := primitives scene.reports rels
    for q in scene.prompts do
      let old := lookup words q.word
      let fresh := old.length == 0
      let path ← (if fresh then program prior rels words q.word else pure old)
      words := if fresh then (q.word, path) :: words else words
      rows := support g xs q.src path :: rows
  return (words, rows)

ch def answers (prior : Prior) (scenes : List Scene) ⊢ Prob (List ℕ) := do
  let meaning ← interpret prior scenes
  let mut ys : List ℕ := []
  for row in meaning.2 do
    let y ← emit row
    ys := y :: ys
  return ys

ch def likelihood (seen : List ℕ) (rows : List Support) ⊢ ℝ≥0 :=
  let state := foldr (fun (s : Support) (t : List ℕ × ℝ≥0) =>
    match t.1 with
    | [] => (([] : List ℕ), (0 : ℝ≥0))
    | y :: ys => (ys, t.2 * probability s y)) ((seen, 1) : List ℕ × ℝ≥0) rows
  if state.1.length == 0 then state.2 else 0

ch def forecast (prior : Prior) (scenes : List Scene) (seen : List ℕ) (word : ℕ)
    ⊢ Measure (Path × ℕ) := do
  let meaning ← interpret prior scenes
  let event := match meaning.2 with
    | [] => (({pool := [], hits := []} : Support), (0 : ℝ≥0))
    | row :: rows => (row, likelihood seen rows)
  let y ← emit event.1
  score event.2
  return (lookup meaning.1 word, y)

end Examples.Studies.OpenRelations.Model
