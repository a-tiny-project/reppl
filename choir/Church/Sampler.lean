import Church.Native
import RePPL.Choir.Lower

/-! A Church program run as a sampler: compiled from its code, called from a
seed, and its draws summarized as they come.

`compileClosed` and `compileOpen` lower a program, closed or in one argument,
and compile it through `compileAs`. A program with a guarded loop answers
`sum unit` around its value, `inl ()` when a loop exhausted, so a caller that
lowers loops names that signature.

`Program.fold` reseeds the generator, calls a program a fixed number of times
on one argument, and folds the answers. The argument is written once, and each
call passes back the answer and the workspace the last call answered, so the
loop allocates neither. `Program.foldLanes` is the same loop over raw words.

Three estimators take one draw at a time:

- `Mean`: a mean and its standard error `√(s² / n)`, by Welford's update.
- `Weighted`: a self-normalized mean `p̂ = Σ wᵢ fᵢ / Σ wᵢ` and its delta-method
  standard error `√(Σ wᵢ² (fᵢ - p̂)²) / Σ wᵢ`, kept centered so that shifting
  every value leaves the error alone.
- `Batches`: the mean of a correlated sequence, such as a Markov chain's
  states, and the standard error the spread of its batch means gives.
-/

set_option autoImplicit false

namespace RePPL.Church

open RePPL.Ch RePPL.Choir

/-- Lower a closed program, each guarded loop trying its attempt at most
`attempts` times, and compile it as a program of signature `s`: `.closed ty`
without a loop, and `⟨.unit, .sum .unit ty⟩` with one. -/
def compileClosed {ty : Ty} (code : ⊢ Prob ty) (attempts : Nat := 0)
    (s : Signature := .closed ty) (budget : UInt64 := defaultWorkspaceBudget)
    (lists : Option ListUse := none) : IO (Program s) := do
  let some module := lowerWithin attempts code
    | throw (IO.userError "the program is outside the fragment Choir lowers")
  compileAs s module budget lists

/-- Lower a program in one argument, each guarded loop trying its attempt at
most `attempts` times, and compile it as a program of signature `s`:
`⟨argument, ty⟩` without a loop, and `⟨argument, .sum .unit ty⟩` with one. -/
def compileOpen {argument ty : Ty} (code : [argument] ⊢ Prob ty) (attempts : Nat := 0)
    (s : Signature := ⟨argument, ty⟩) (budget : UInt64 := defaultWorkspaceBudget)
    (lists : Option ListUse := none) : IO (Program s) := do
  let some module := lowerWithinAt attempts code
    | throw (IO.userError "the program is outside the fragment Choir lowers")
  compileAs s module budget lists

/-- Reseed the generator, call `program` `count` times on the argument words
`arguments`, and fold each answer's words into the state. Each call passes back
the answer and the workspace the last call answered, so the loop allocates
neither while `step` keeps no reference to the words it is given. -/
def Program.foldLanes {s : Signature} {α : Type} (program : Program s) (arguments : ByteArray)
    (seed : UInt64) (count : Nat) (init : α) (step : α → ByteArray → IO α) : IO α := do
  reseed seed
  let mut answer : ByteArray := .empty
  let mut workspace ← program.workspace
  let mut state := init
  for _ in [0 : count] do
    (answer, workspace) ← program.callBuffers arguments answer workspace
    state ← step state answer
  return state

/-- Reseed the generator, call `program` `count` times on `argument`, and fold
each answer into the state. The argument is written once, under the program's
table of atoms, and each answer is read under the same names. -/
def Program.fold {s : Signature} {α : Type} (program : Program s) (argument : s.argument.Native)
    (seed : UInt64) (count : Nat) (init : α) (step : α → s.answer.Native → IO α) : IO α := do
  let words ← program.words argument
  program.foldLanes words.bytes seed count init fun state answer =>
    match s.answer.decode answer words.atoms program.lists with
    | .ok value => step state value
    | .error message => throw (IO.userError s!"the church runtime answered {message}")

/-- A mean of values taken one at a time, and its standard error. `squares` is
the sum of squared deviations from the running mean, by Welford's update. -/
structure Mean where
  count : Nat := 0
  value : Float := 0
  squares : Float := 0
  deriving Inhabited, Repr

namespace Mean

/-- Take one more value. -/
def push (mean : Mean) (x : Float) : Mean :=
  let count := mean.count + 1
  let delta := x - mean.value
  let value := mean.value + delta / count.toFloat
  { count, value, squares := mean.squares + delta * (x - value) }

/-- The sample variance `squares / (count - 1)`, infinite below two values,
which bound nothing. -/
def variance (mean : Mean) : Float :=
  if mean.count < 2 then 1 / 0 else mean.squares / (mean.count - 1).toFloat

/-- The standard error of the mean, `√(variance / count)`. -/
def error (mean : Mean) : Float :=
  Float.sqrt (mean.variance / mean.count.toFloat)

end Mean

/-- A self-normalized mean `p̂ = Σ wᵢ fᵢ / Σ wᵢ` of values `fᵢ` under weights
`wᵢ`, taken one pair at a time, and its delta-method standard error
`√(Σ wᵢ² (fᵢ - p̂)²) / Σ wᵢ`. Both are NaN until some weight is positive.

The state is centered, so the error survives a shift of every value by one
constant. The first positive row's value is the `origin`. `offset` is the
weighted mean's offset from it, `squaredOffset` is the offset of
`q = Σ wᵢ² fᵢ / Σ wᵢ²`, the mean under squared weights, and `spread` is
`Σ wᵢ² (fᵢ - q)²`. The error's spread about `p̂` is then
`spread + Σ wᵢ² (q - p̂)²`, since the cross term about `q` is zero. Raw sums
of `wᵢ² fᵢ²` would instead cancel to nothing once the values are large beside
their spread.

Weights are finite and nonnegative, as importance weights are. A zero weight
leaves the estimate as it was. -/
structure Weighted where
  /-- `Σ wᵢ`. -/
  sumW : Float := 0
  /-- `Σ wᵢ²`. -/
  sumW2 : Float := 0
  /-- The value of the first row with a positive weight. -/
  origin : Float := 0
  /-- `p̂ - origin`. -/
  offset : Float := 0
  /-- `q - origin`, for `q = Σ wᵢ² fᵢ / Σ wᵢ²`. -/
  squaredOffset : Float := 0
  /-- `Σ wᵢ² (fᵢ - q)²`. -/
  spread : Float := 0
  deriving Inhabited, Repr

namespace Weighted

/-- Take one more value under its weight. Each mean moves toward the new
value by the new row's share of its weights, and `spread` gains the new row's
term about the moved `q`. The coefficient `square · (sumW2 / sumW2')` meets
the distance before the distance is squared, so a small weight does not
overflow a large distance. -/
def push (estimate : Weighted) (weight value : Float) : Weighted :=
  if weight == 0 then estimate
  else if estimate.sumW == 0 then
    { sumW := weight, sumW2 := weight * weight, origin := value }
  else
    let square := weight * weight
    let distance := value - estimate.origin
    let sumW := estimate.sumW + weight
    let sumW2 := estimate.sumW2 + square
    let away := distance - estimate.squaredOffset
    { estimate with
      sumW := sumW, sumW2 := sumW2
      offset := estimate.offset + weight / sumW * (distance - estimate.offset)
      squaredOffset := estimate.squaredOffset + square / sumW2 * away
      spread := estimate.spread + away * (square * (estimate.sumW2 / sumW2)) * away }

/-- `p̂`. -/
def value (estimate : Weighted) : Float :=
  if estimate.sumW == 0 then 0 / 0 else estimate.origin + estimate.offset

/-- `√(Σ wᵢ² (fᵢ - p̂)²) / Σ wᵢ`, from the spread about `q` and the distance
from `q` to `p̂`. -/
def error (estimate : Weighted) : Float :=
  let between := estimate.squaredOffset - estimate.offset
  Float.sqrt (estimate.spread + estimate.sumW2 * between * between) / estimate.sumW

end Weighted

/-- The mean of a correlated sequence, such as a Markov chain's states, and its
batch-means standard error. Consecutive values form batches of `size`, at least
one, and the standard error of the batch means' mean stands for the
sequence's. A last batch short of `size` is left out. -/
structure Batches where
  size : Nat
  /-- The sum of the batch being filled. -/
  sum : Float := 0
  /-- How many values the batch being filled holds. -/
  filled : Nat := 0
  /-- The means of the batches filled. -/
  means : Mean := {}
  deriving Repr

namespace Batches

/-- Take one more value. -/
def push (batches : Batches) (x : Float) : Batches :=
  let sum := batches.sum + x
  let filled := batches.filled + 1
  if filled < batches.size then { batches with sum, filled }
  else { batches with sum := 0, filled := 0, means := batches.means.push (sum / filled.toFloat) }

/-- The mean of the batches filled. -/
def value (batches : Batches) : Float := batches.means.value

/-- The standard error of `value`, from the spread of the batch means. -/
def error (batches : Batches) : Float := batches.means.error

end Batches

end RePPL.Church
