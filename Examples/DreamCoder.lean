module

public import RePPL.Ch.Surface.Literal
public import RePPL.Distributions.Categorical.Law
public import RePPL.Distributions.Gamma.Law
public import RePPL.Distributions.Prelude.Bernoulli
meta import RePPL.Distributions.Gamma.Law
meta import RePPL.Inference.Derive.Production

/-! DreamCoder ([Ellis et al., PLDI 2021](https://arxiv.org/abs/2006.08381))
as Church programs. DreamCoder learns a library of functions from a set of
tasks. A task is a list of input-output examples, a program solves a task when
it reproduces every example, and the library's functions (its *inventions*)
make solutions short. Its generative model draws a library `D` and production
weights `θ`, then one program per task from a grammar over the primitives and
the inventions:

    J(D, θ) = P[D] P[θ] ∏ₓ Σ_ρ P[x | ρ] P[ρ | D, θ]

Programs here are arithmetic over ℝ, written as their tokens in prefix order:

    0 x   1 $0   2 $1   3 one   4 +   5 ×   6 −   7 f₀   8 f₁   9 f₂

Tokens below 4 are leaves, and every other token takes two arguments. An
invention fᵢ is λ$0 $1. bodyᵢ, a term over the primitives and the inventions
before it, and the library holds three.

Church has lists but no trees, and the grammar's recursion carries only the
unit state. So a program is a token list, and `run` evaluates it on a stack in
one right fold.

A node is a leaf with probability 2/3 and a binary token otherwise, and the
production weights choose only which leaf or which binary token. The grammar's
mass s then solves s = 2/3 + s²/3, whose least fixed point is 1, so every
weight vector gives a program that is finite almost surely, three nodes on
average. Here the leaf rate is fixed. A grammar whose weights also set it
loses mass whenever binary tokens outweigh leaves, as Dirichlet(1) weights over
the task grammar's lanes would with probability 15/16. `expression` is a
measure, the least fixed point of its recursion, and `promote` reads it as the
probability its mass makes it.

`recognition` is the recognition model Q_φ(ρ | x), and `fantasy` draws the
dreams that train it. Both draw from the same grammar, so they have the same
leaf rate. The requests that wake, abstraction sleep and dreaming
ask of these programs are not stated here. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.DreamCoder

open RePPL

open Ch Distributions Probability.Discrete

/-- The token code of each leaf lane: `x`, `$0`, `$1`, `one`. -/
ch def leafCodes : ℕ^[4] := [0, 1, 2, 3]

/-- The token code of each binary lane: `+`, `×`, `−`, f₀, f₁, f₂. -/
ch def binaryCodes : ℕ^[6] := [4, 5, 6, 7, 8, 9]

/-- `front` followed by `back`. -/
ch def append (front : List ℕ) (back : List ℕ) : List ℕ :=
  foldr (fun (head : ℕ) => fun (rest : List ℕ) => head :: rest) back front

/-- P[ρ | leaves, binaries]: DreamCoder's grammar, drawn top-down in prefix
order. A node is a leaf with probability 2/3, drawn by `leaves`, and otherwise a
binary token, drawn by `binaries`, over two subprograms. -/
ch def expression (leaves : ℝ≥0^[4]) (binaries : ℝ≥0^[6]) ⊢ Measure (List ℕ) := do
  let leaf ← Prelude.Bernoulli.bernoulli (Surface.Literal.interval 2 3)
  if leaf then
    let lane ← categorical leaves
    lift (pure [leafCodes[lane]])
  else
    let lane ← categorical binaries
    let left ← expression leaves binaries
    let right ← expression leaves binaries
    return binaryCodes[lane] :: append left right

/-- A leaf's value in an environment `(x, $0, $1)`. -/
ch def leaf (t : ℕ) (env : ℝ × ℝ × ℝ) : ℝ :=
  if t == 0 then env.1 else if t == 1 then env.2.1 else if t == 2 then env.2.2 else 1

/-- A binary token applied to its arguments, given the inventions' meanings. -/
ch def node (f : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) (t : ℕ) (l : ℝ) (r : ℝ) : ℝ :=
  if t == 4 then l + r
  else if t == 5 then l * r
  else if t == 6 then l - r
  else if t == 7 then f.1 l r
  else if t == 8 then f.2.1 l r
  else f.2.2 l r

/-- Run a prefix program right to left on a stack. A binary token that finds
fewer than two values replaces the stack with `[0]`, and a program that leaves
no value runs to zero. The grammar draws neither. -/
ch def run (f : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) (env : ℝ × ℝ × ℝ)
    (program : List ℕ) : ℝ :=
  let stack := foldr (fun (t : ℕ) => fun (stack : List ℝ) =>
    if t < 4 then leaf t env :: stack
    else match stack with
      | [] => [0]
      | l :: rest => match rest with
        | [] => [0]
        | r :: below => node f t l r :: below) ([] : List ℝ) program
  match stack with
  | [] => 0
  | top :: below => top

/-- The meaning of an invention slot no body reaches. -/
ch def unused : ℝ → ℝ → ℝ := fun (a : ℝ) => fun (b : ℝ) => 0

/-- The meanings of the three inventions, each over the ones before it. -/
ch def meanings (bodies : (List ℕ)^[3]) : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) :=
  let f₀ := fun (a : ℝ) => fun (b : ℝ) => run (unused, unused, unused) (0, a, b) bodies[0]
  let f₁ := fun (a : ℝ) => fun (b : ℝ) => run (f₀, unused, unused) (0, a, b) bodies[1]
  let f₂ := fun (a : ℝ) => fun (b : ℝ) => run (f₀, f₁, unused) (0, a, b) bodies[2]
  (f₀, f₁, f₂)

/-- Every invention body's leaf weights: `$0`, `$1` and `one`. -/
ch def bodyLeaves : ℝ≥0^[4] := [0, 1, 1, 1]

/-- Each invention body's binary weights: the arithmetic and the inventions
before it. -/
ch def bodyBinaries : (ℝ≥0^[6])^[3] :=
  [[1, 1, 1, 0, 0, 0],
   [1, 1, 1, 1, 0, 0],
   [1, 1, 1, 1, 1, 0]]

/-- The leaf lanes a task program may draw: `x` and `one`. Its binary tokens are
the arithmetic and every invention. Every class keeps a lane, so no mask zeroes
a class's weights, which `categorical` would read as uniform. -/
ch def taskLeafMask : ℝ≥0^[4] := [1, 0, 0, 1]

/-- P[D]: three invention bodies under a description-length grammar. -/
ch def library ⊢ Measure ((List ℕ)^[3]) :=
  vmap bodyBinaries (binaries ↦ expression bodyLeaves binaries)

/-- How close a program's output must come to an example's. -/
ch def tolerance : ℝ := 1/1000

/-- P[x | ρ]: one when the program reproduces every example, else zero. -/
ch def fit (bodies : (List ℕ)^[3]) (program : List ℕ) (examples : List (ℝ × ℝ)) : ℝ≥0 :=
  foldr (fun (point : ℝ × ℝ) => fun (rest : ℝ≥0) =>
    (if |run (meanings bodies) (point.1, 0, 0) program - point.2| < tolerance then 1
      else 0) * rest)
    1 examples

/-- Dirichlet(1) concentration, one per leaf lane. -/
ch def leafConcentration : ℝ>0^[4] := ⟨(lane : Fin [4]) ↦ 1⟩

/-- Dirichlet(1) concentration, one per binary lane. -/
ch def binaryConcentration : ℝ>0^[6] := ⟨(lane : Fin [6]) ↦ 1⟩

/-- One task given the library and the production weights θ, a leaf part and a
binary part: P[x | ρ] P[ρ | D, θ]. -/
ch def task (bodies : (List ℕ)^[3]) (θLeaves : ℝ>0^[4]) (θBinaries : ℝ>0^[6])
    (examples : List (ℝ × ℝ)) ⊢ Measure (List ℕ) := do
  let program ← expression ⟨lane ↦ taskLeafMask[lane] * toNNReal θLeaves[lane]⟩
    ⟨lane ↦ toNNReal θBinaries[lane]⟩
  score (fit bodies program examples)
  return program

/-- P[D] P[θ] ∏ₓ Σ_ρ P[x | ρ] P[ρ | D, θ]. Returns the library and each task's
program, last task first. Each lane of θ is a Gamma(1, 1) draw, and the
categorical normalizes each class's lanes, so the weights within a class are
Dirichlet(1). -/
ch def dreamcoder (tasks : List (List (ℝ × ℝ))) ⊢ Measure ((List ℕ)^[3] × List (List ℕ)) := do
  let bodies ← library
  let θLeaves ← vmap leafConcentration (α ↦ Gamma.Code.gamma α 1)
  let θBinaries ← vmap binaryConcentration (α ↦ Gamma.Code.gamma α 1)
  let mut solutions : List (List ℕ) := []
  for examples in tasks do
    let program ← task bodies θLeaves θBinaries examples
    solutions := program :: solutions
  return (bodies, solutions)

/-- Features of a task: the sums of its inputs and of its outputs. -/
ch def features (examples : List (ℝ × ℝ)) : ℝ × ℝ :=
  foldr (fun (point : ℝ × ℝ) => fun (sum : ℝ × ℝ) => (sum.1 + point.1, sum.2 + point.2))
    (0, 0) examples

/-- The recognition model Q_φ(ρ | x): the grammar, its weights within each class
read off the task by a log-linear layer. Dreaming fits φ. -/
ch def recognition (φLeaves : (ℝ^[3])^[4]) (φBinaries : (ℝ^[3])^[6])
    (examples : List (ℝ × ℝ)) ⊢ Prob (List ℕ) := do
  let s := features examples
  promote (expression
    ⟨lane ↦ taskLeafMask[lane] *
      toNNReal (exp (φLeaves[lane][0] + φLeaves[lane][1] * s.1 + φLeaves[lane][2] * s.2) : ℝ>0)⟩
    ⟨lane ↦
      toNNReal (exp (φBinaries[lane][0] + φBinaries[lane][1] * s.1 +
        φBinaries[lane][2] * s.2) : ℝ>0)⟩)

/-- A dream: a program from the prior, run on a task's inputs. -/
ch def fantasy (bodies : (List ℕ)^[3]) (θLeaves : ℝ>0^[4]) (θBinaries : ℝ>0^[6])
    (inputs : List ℝ) ⊢ Prob (List ℕ × List (ℝ × ℝ)) := do
  let program ← promote (expression ⟨lane ↦ taskLeafMask[lane] * toNNReal θLeaves[lane]⟩
    ⟨lane ↦ toNNReal θBinaries[lane]⟩)
  return (program, foldr (fun (x : ℝ) => fun (rest : List (ℝ × ℝ)) =>
    (x, run (meanings bodies) (x, 0, 0) program) :: rest) ([] : List (ℝ × ℝ)) inputs)

end Examples.DreamCoder
