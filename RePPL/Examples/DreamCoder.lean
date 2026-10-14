import RePPL.Ch.Surface.Notation
import RePPL.Distributions.Gamma.Realizer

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

Church has lists but no trees, and a recursion takes no argument. So a program
is a token list, and `run` evaluates it on a stack in one right fold. A grammar
whose binary tokens outweigh its leaves can grow without end, so `expression`
is a measure: its meaning is the least fixed point of its recursion, the
sub-probability of the finite programs, which is DreamCoder's prior.

`recognition` is the recognition model Q_φ(ρ | x), and `fantasy` draws the
dreams that train it. The requests that wake, abstraction sleep and dreaming
ask of these programs are not stated here. -/

set_option autoImplicit false

namespace RePPL.Examples.DreamCoder

open Ch Distributions Problib.Probability

/-- Each lane's token code. -/
def laneCode : Fin 10 → Nat := fun lane => lane.val

/-- The token code of each lane of a weight vector. -/
ch def codes : ℕ^[10] := laneCode

/-- `front` followed by `back`. -/
ch def append (front : List ℕ) (back : List ℕ) : List ℕ :=
  foldr (fun (head : ℕ) => fun (rest : List ℕ) => head :: rest) back front

/-- P[ρ | weights]: DreamCoder's grammar, drawn top-down in prefix order. -/
ch def expression (weights : ℝ≥0^[10]) ⊢ Measure (List ℕ) :=
  recur fun (again : Thunk (Measure (List ℕ))) => do
    let lane ← prim (Prim.categorical 10 inferInstance false) weights
    let t := codes[lane]
    if t < 4 then
      lift (pure [t])
    else
      let left ← force again
      let right ← force again
      return t :: append left right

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

/-- Body `i` reads `$0`, `$1`, `one`, the arithmetic and f₍<ᵢ₎. Leaves weigh 2,
so every body is finite almost surely. -/
def bodyLanes : Fin 3 → Fin 10 → NNRat := fun slot lane =>
  if lane.val = 0 ∨ 7 + slot.val ≤ lane.val then 0
  else if lane.val < 4 then ⟨2, by decide⟩ else 1

/-- Each invention body's production weights. -/
ch def bodyWeights : (ℝ≥0^[10])^[3] := bodyLanes

/-- A task program reads `x`, `one`, the arithmetic and every invention. -/
def taskLanes : Fin 10 → NNRat := fun lane =>
  if lane.val = 1 ∨ lane.val = 2 then 0 else 1

/-- The lanes a task program may draw. -/
ch def taskMask : ℝ≥0^[10] := taskLanes

/-- P[D]: three invention bodies under a description-length grammar. -/
ch def library ⊢ Measure ((List ℕ)^[3]) :=
  vmap bodyWeights fun (weights : ℝ≥0^[10]) => expression weights

/-- How close a program's output must come to an example's. -/
ch def tolerance : ℝ := (1/1000 : Rat)

/-- P[x | ρ]: one when the program reproduces every example, else zero. -/
ch def fit (bodies : (List ℕ)^[3]) (program : List ℕ) (examples : List (ℝ × ℝ)) : ℝ≥0 :=
  foldr (fun (point : ℝ × ℝ) => fun (rest : ℝ≥0) =>
    (if |run (meanings bodies) (point.1, 0, 0) program - point.2| < tolerance then 1 else 0) * rest)
    1 examples

/-- Dirichlet(1) concentration, one per lane. -/
ch def concentration : ℝ>0^[10] := ⟨(lane : Fin [10]) ↦ 1⟩

/-- One task given the library and the production weights: P[x | ρ] P[ρ | D, θ]. -/
ch def task (bodies : (List ℕ)^[3]) (θ : ℝ>0^[10]) (examples : List (ℝ × ℝ)) ⊢ Measure (List ℕ) := do
  let program ← expression ⟨lane ↦ taskMask[lane] * toNNReal θ[lane]⟩
  score (fit bodies program examples)
  return program

/-- P[D] P[θ] ∏ₓ Σ_ρ P[x | ρ] P[ρ | D, θ]. Returns the library and each task's
program, last task first. Each lane of θ is a Gamma(1, 1) draw, and the
categorical normalizes the lanes, so the production weights are Dirichlet(1). -/
ch def dreamcoder (tasks : List (List (ℝ × ℝ))) ⊢ Measure ((List ℕ)^[3] × List (List ℕ)) := do
  let bodies ← library
  let θ ← vmap concentration fun (α : ℝ>0) => Gamma.gamma α 1
  let mut solutions : List (List ℕ) := []
  for examples in tasks do
    let program ← task bodies θ examples
    solutions := program :: solutions
  return (bodies, solutions)

/-- Features of a task: the sums of its inputs and of its outputs. -/
ch def features (examples : List (ℝ × ℝ)) : ℝ × ℝ :=
  foldr (fun (point : ℝ × ℝ) => fun (sum : ℝ × ℝ) => (sum.1 + point.1, sum.2 + point.2))
    (0, 0) examples

/-- The recognition model Q_φ(ρ | x): the grammar, its weights read off the task
by a log-linear layer. Dreaming fits φ. -/
ch def recognition (φ : (ℝ^[3])^[10]) (examples : List (ℝ × ℝ)) ⊢ Prob (List ℕ) := do
  let s := features examples
  normalize (expression ⟨lane ↦ taskMask[lane] *
    toNNReal (exp (φ[lane][0] + φ[lane][1] * s.1 + φ[lane][2] * s.2) : ℝ>0)⟩)

/-- A dream: a program from the prior, run on a task's inputs. -/
ch def fantasy (bodies : (List ℕ)^[3]) (θ : ℝ>0^[10]) (inputs : List ℝ) ⊢
    Prob (List ℕ × List (ℝ × ℝ)) := do
  let program ← normalize (expression ⟨lane ↦ taskMask[lane] * toNNReal θ[lane]⟩)
  return (program, foldr (fun (x : ℝ) => fun (rest : List (ℝ × ℝ)) =>
    (x, run (meanings bodies) (x, 0, 0) program) :: rest) ([] : List (ℝ × ℝ)) inputs)

end RePPL.Examples.DreamCoder
