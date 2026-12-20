module

public import RePPL.Api
public import Church.Native
public import Church.Hold
public import Church.Lists
public import RePPL.Choir.Lower
public import RePPL.Choir.Lower.Fusion.Default

public section

/-! A Church program run as a sampler: compiled from its code, called from a
seed, and its draws summarized as they come.

`compileClosed` and `compileOpen` lower a program, closed or in one argument,
and compile its module. `compileAt` takes a program over any context: its one
argument is the context packed, each parameter paired with the rest
(`packedTy`), so a caller passes `(first, second, …, ())`, and `exhausts`
names the wrapped answer. A program with a guarded loop answers `sum unit`
around its value, `inl ()` when a loop exhausted, so a caller that lowers
loops names that signature. A program whose literals are past the module's
bounds is compiled holding them outside its code (`Hold.compile`), at the same
signature.

`Program.fold` reseeds the generator, calls a program a fixed number of times
on one argument, and folds the answers. The argument is written once, and each
call passes back the answer and the workspace the last call answered, so the
loop allocates neither. `Program.foldLanes` is the same loop over raw words.
`Program.foldChain` is `fold` on a chain of its own instead of the process's
generator, so folds on distinct chains may run on any threads.
`Program.tally` counts a fold's answers by how each reads, the names the exact
law gives the same values.

Three estimators take one draw at a time:

- `Mean`: a mean and its standard error `√(s² / n)`, by Welford's update.
- `Weighted`: a self-normalized mean `p̂ = Σ wᵢ fᵢ / Σ wᵢ` and its delta-method
  standard error `√(Σ wᵢ² (fᵢ - p̂)²) / Σ wᵢ`, kept centered so that shifting
  every value leaves the error alone.
- `Batches`: the mean of a correlated sequence, such as a Markov chain's
  states, and the standard error the spread of its batch means gives.
-/

set_option autoImplicit false

namespace Church.Sampler

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Choir.Dialect RePPL.Choir.Dialect.Limits RePPL.Choir.Lower

private unsafe def ptrAddrOfUnsafe {α : Type} (value : @& α) : USize := ptrAddrUnsafe value

@[implemented_by ptrAddrOfUnsafe]
private opaque ptrAddrOf {α : Type} (value : @& α) : USize

private structure CompileKey where
  kind : UInt8
  codePtr : USize
  context : Syntax.Core.Ctx
  ty : Ty
  attempts : Loops
  signature : Signature
  budget : UInt64
  data : Option DataPolicy
  closureFrameBytes : Option Nat
  closureHeapBytes : Option Nat
  route : ChurchRuntime.CompileRoute
  deriving DecidableEq

private structure CachedEntry where
  key : CompileKey
  keptCode : Σ (ctx : Syntax.Core.Ctx) (ty : Ty), Syntax.Core.Code ctx .prob ty
  prepared : Hold.Prepared key.signature
  program? : Option (Native.Program key.signature)

private initialize compileCache : IO.Ref (Array CachedEntry) ← IO.mkRef #[]

private def compileCached {context : Syntax.Core.Ctx} {ty : Ty} (kind : UInt8)
    (code : context ⊢ Prob ty) (attempts : Loops) (s : Signature) (budget : UInt64)
    (data : Option DataPolicy) (closureFrameBytes : Option Nat) (closureHeapBytes : Option Nat)
    (route : ChurchRuntime.CompileRoute) (build : Unit → IO (Hold.Prepared s)) :
    IO (Native.Program s) := do
  let codePtr := ptrAddrOf code
  let key : CompileKey := {
    kind, codePtr, context, ty, attempts, signature := s, budget, data,
    closureFrameBytes, closureHeapBytes, route
  }
  let cacheProgram := (← ChurchRuntime.capacity).programs == 0
  let entries ← compileCache.get
  if let some found := entries.find? (fun entry => entry.key == key) then
    if same : found.key.signature = s then
      if cacheProgram then
        if let some program := found.program? then
          return same ▸ program
      return ← (same ▸ found.prepared).compile budget route
  let prepared ← build ()
  let program ← prepared.compile budget route
  let entry : CachedEntry := {
    key
    keptCode := ⟨context, ty, code⟩
    prepared
    program? := if cacheProgram then some program else none
  }
  compileCache.modify fun arr =>
    let base := if arr.size ≥ 64 then arr.extract 1 arr.size else arr
    base.push entry
  return program

/-- Lower a closed probability-graded `λCh` program (`⊢ Prob ty`) with loop
policy `attempts` and compile it to an executable `Native.Program s` (native
machine code or browser WebAssembly).

**Obligations.** Default signature is `.closed ty`; when the lowered module
contains state loops, declared-data allocations, or positions, supply
`s := ⟨.unit, .sum .unit ty⟩` and a `DataPolicy` via `data` for declared data.

**Surface spelling.** `let prog ← Church.Sampler.compileClosed mySampler 128`. -/
def compileClosed {ty : Ty} (code : ⊢ Prob ty) (attempts : Loops := 0) (s : Signature := .closed ty)
    (budget : UInt64 := Native.defaultWorkspaceBudget) (data : Option DataPolicy := none)
    (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none)
    (route : ChurchRuntime.CompileRoute := .automatic) :
    IO (Native.Program s) :=
  compileCached 0 code attempts s budget data closureFrameBytes closureHeapBytes route fun _ =>
    Hold.prepare code attempts s data (fun _ => lowerWithinResult attempts code)
      closureFrameBytes closureHeapBytes

/-- Lower a single-argument probability-graded `λCh` program
(`[argument] ⊢ Prob ty`) with loop policy `attempts` and compile it to an
executable `Native.Program s`.

**Obligations.** Default signature is `⟨argument, ty⟩`; supply
`s := ⟨argument, .sum .unit ty⟩` whenever the lowered entry has exhaustion
sites (`regionLoops = true`), and pass `data` whenever declared data is used.

**Surface spelling.** `let prog ← Church.Sampler.compileOpen exactAt 128`. -/
def compileOpen {argument ty : Ty} (code : [argument] ⊢ Prob ty) (attempts : Loops := 0)
    (s : Signature := ⟨argument, ty⟩) (budget : UInt64 := Native.defaultWorkspaceBudget)
    (data : Option DataPolicy := none) (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none)
    (route : ChurchRuntime.CompileRoute := .automatic) : IO (Native.Program s) :=
  compileCached 1 code attempts s budget data closureFrameBytes closureHeapBytes route fun _ =>
    Hold.prepare code attempts s data (fun _ => lowerWithinAtResult attempts code)
      closureFrameBytes closureHeapBytes

/-- The parameters of `context` paired onto `rest`, in the order they were
declared: a context lists its last parameter first. -/
@[expose] def packedOnto : Syntax.Core.Ctx → Ty → Ty
  | [], rest => rest
  | last :: earlier, rest => packedOnto earlier (.product last rest)

/-- A context's parameters as one type: each parameter paired with the ones
declared after it, ending in `Unit`. For `(a : ℝ) (ys : List ℝ)` it is
`ℝ × List ℝ × Unit`. -/
@[expose] def packedTy (context : Syntax.Core.Ctx) : Ty := packedOnto context .unit

/-- What a packed value holds past the parameters of `context`. -/
@[expose] def pastParameters {target : Syntax.Core.Ctx} {rest : Ty} : (context : Syntax.Core.Ctx) →
    Syntax.Core.Val target (packedOnto context rest) → Syntax.Core.Val target rest
  | [], packed => packed
  | _ :: earlier, packed => .projectSecond (pastParameters earlier packed)

/-- Each parameter of a context, read off a value that packs them. -/
@[expose] def unpack {target : Syntax.Core.Ctx} {rest : Ty} : (context : Syntax.Core.Ctx) →
    Syntax.Core.Val target (packedOnto context rest) → Syntax.Binding.Substitution context target
  | _ :: earlier, packed, _, .head => .projectFirst (pastParameters earlier packed)
  | _ :: earlier, packed, _, .tail parameter => unpack earlier packed parameter

/-- What a compiled program answers: its value, or, when its loops and data
operations may exhaust, `inl ()` on exhaustion and `inr` of its value. -/
@[expose, reducible] def answerTy : Bool → Ty → Ty
  | false, ty => ty
  | true, ty => .sum .unit ty

/-- Lower and compile a probability-graded `λCh` program over any multi-parameter
context (`context ⊢ Prob ty`) by packing all parameters into a single nested
tuple argument `(first, second, …, ())`.

**Obligations.** Set `exhausts := true` whenever the lowered program contains
state loops, lists, or positions (wrapping the result as `Unit ⊕ ty`, where
`.inl ()` signals exhaustion and `.inr v` holds the draw), and supply `data`
when the program allocates declared data.

**Surface spelling.**
`let prog ← compileAt exactAt 128 (exhausts := true) (data := some ⟨1 <<< 16, none⟩)`. -/
def compileAt {context : Syntax.Core.Ctx} {ty : Ty} (code : context ⊢ Prob ty) (attempts : Loops := 0)
    (exhausts : Bool := false) (budget : UInt64 := Native.defaultWorkspaceBudget)
    (data : Option DataPolicy := none) (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none)
    (route : ChurchRuntime.CompileRoute := .automatic) :
    IO (Native.Program ⟨packedTy context, answerTy exhausts ty⟩) :=
  let s : Signature := ⟨packedTy context, answerTy exhausts ty⟩
  compileCached 2 code attempts s budget data closureFrameBytes closureHeapBytes route fun _ =>
    let packed := code.subst (unpack (rest := .unit) context (.var .head))
    Hold.prepare packed attempts s data (fun _ => lowerWithinAtResult attempts packed)
      closureFrameBytes closureHeapBytes

/-- Low-level sampling loop reseeding the process RNG with `seed`, invoking
`program` `count` times on raw encoded argument bytes `arguments` while reusing
uniquely referenced answer and workspace buffers across calls, and folding each
raw answer buffer through `step`.

**Obligations.** `arguments` must match `s.argument.lanes * 8` bytes; `step`
must not retain references to the reused answer buffer across iterations.

**Surface spelling.** `prog.foldLanes argBytes 42 10000 init step`. -/
def _root_.Church.Native.Program.foldLanes {s : Signature} {α : Type} (program : Native.Program s)
    (arguments : ByteArray) (seed : UInt64) (count : Nat) (init : α) (step : α → ByteArray → IO α) :
    IO α := do
  ChurchRuntime.reseed seed
  let mut answer : ByteArray := .empty
  let mut workspace ← program.workspace
  let mut state := init
  for _ in [0 : count] do
    (answer, workspace) ← program.callBuffers arguments answer workspace
    state ← step state answer
  return state

/-- High-level sampling loop reseeding the process RNG with `seed`, calling
`program` `count` times on typed `argument`, and folding each decoded answer
into `init` via `step`.

**Obligations.** Encodes `argument` once under the program's atom table and
reuses answer and workspace buffers. A decoding failure raises an `IO` error.

**Surface spelling.** `derived.fold (noise, ()) 1 32 #[] fun acc ans => ...`. -/
def _root_.Church.Native.Program.fold {s : Signature} {α : Type} (program : Native.Program s)
    (argument : s.argument.Native) (seed : UInt64) (count : Nat) (init : α)
    (step : α → s.answer.Native → IO α) : IO α := do
  if s.argument.declared || s.answer.declared then
    ChurchRuntime.reseed seed
    let (words, segment) ← program.carried argument
    let mut answer : ByteArray := .empty
    let mut workspace ← program.workspaceFor segment
    let mut state := init
    for _ in [0 : count] do
      (answer, workspace) ← program.callCarriedBuffers words.bytes segment answer workspace
      let value ← if s.answer.declared then
        program.readCarried answer workspace words.atoms
      else
        match s.answer.decode answer words.atoms with
        | .ok value => pure value
        | .error message => throw (IO.userError s!"the church runtime answered {message}")
      state ← step state value
    return state
  let words ← program.words argument
  program.foldLanes words.bytes seed count init fun state answer =>
    match s.answer.decode answer words.atoms with
    | .ok value => step state value
    | .error message => throw (IO.userError s!"the church runtime answered {message}")

/-- Thread-safe sampling loop calling `program` `count` times on `argument`
using explicit `chain : ChainState` instead of the global RNG, returning the
final folded state paired with the advanced `ChainState`.

**Obligations.** Distinct concurrent tasks must start from distinct chains (e.g.
`seedChain seed 0`, `seedChain seed 1`); sharing one chain value replays the
same random stream. As with `callChain`, inspect the action with `toBaseIO`
to recover the state on a stop. If `step` throws, the stop holds the buffers
and chain from the completed draw.

**Surface spelling.** `let (est, chain) ← prog.foldChain arg chain 10000 {} step`. -/
def _root_.Church.Native.Program.foldChain {s : Signature} {α : Type} (program : Native.Program s)
    (argument : s.argument.Native) (chain : Native.ChainState) (count : Nat) (init : α)
    (step : α → s.answer.Native → IO α) : ChurchRuntime.ChainIO (α × Native.ChainState) := do
  let (words, segment, workspace) ← ChurchRuntime.ChainIO.before (program.prepare argument)
  let mut answer : ByteArray := .empty
  let mut workspace := workspace
  let mut chain := chain
  let mut state := init
  for _ in [0 : count] do
    (answer, workspace, chain) ← program.callChainCarriedBuffers words.bytes segment answer workspace chain
    state ← chain.observe answer workspace do
      let value ← if s.answer.declared then
        program.readCarried answer workspace words.atoms
      else
        match s.answer.decode answer words.atoms with
        | .ok value => pure value
        | .error message => throw (IO.userError s!"the church runtime answered {message}")
      step state value
  return (state, chain)

/-- How a native answer reads on an axis. It is the reading the exact law gives
the same value, so a tally of draws and the law's masses share their names: a
Boolean and a number by their digits, an atom by its name, a pair as
`(first, second)`. A type whose values have no such reading gives none. -/
def _root_.RePPL.Ch.Syntax.Type.Ty.reading? : (ty : Ty) → ty.Native → Option String
  | .unit, _ => some "()"
  | .bool, (value : Bool) => some (toString value)
  | .nat, (value : UInt64) => some (toString value)
  | .atom, (value : String) => some value
  | .product left right, ((first, second) : left.Native × right.Native) => do
      return s!"({← left.reading? first}, {← right.reading? second})"
  | _, _ => none

/-- Reseed the generator, draw `count` answers at `argument`, and count them by
reading, in the order the readings first came up. An answer whose type has no
reading is an error. -/
def _root_.Church.Native.Program.tally {s : Signature} (program : Native.Program s)
    (argument : s.argument.Native) (count : Nat) (seed : UInt64 := 42) :
    IO (Array (String × Nat)) :=
  program.fold argument seed count #[] fun seen value => do
    let some name := s.answer.reading? value
      | throw (IO.userError "the church runtime answered a value that has no reading")
    match seen.findIdx? (·.1 == name) with
    | some index => return seen.modify index fun row => (row.1, row.2 + 1)
    | none => return seen.push (name, 1)

/-- Online Welford accumulator computing the sample mean (`value`) and standard
error (`error`) of unweighted scalar draws in constant memory.

**Obligations.** Interpreting `error` as a standard error assumes independent,
identically distributed finite-variance draws; the accumulator checks neither
independence nor finiteness of inputs.

**Surface spelling.** Fold with `({} : Church.Sampler.Mean)` and `m.push x`,
then read `m.value` and `m.error`. -/
structure Mean where
  /-- The number of observations. -/
  count : Nat := 0
  /-- The running mean. -/
  value : Float := 0
  /-- The sum of squared deviations from the running mean. -/
  squares : Float := 0
  scale : Float := 1
  scaledSquares : Float := 0
  deriving Inhabited, Repr

private def binaryScale (x : Float) : Float := (1 : Float).scaleB (x.frExp.2 - 1)

namespace Mean

/-- Incorporate one new unweighted scalar observation `x` into a running `Mean`
accumulator using Welford's numerically stable recurrence.

**Obligations.** `x` must be a finite `Float`; NaN or infinite inputs propagate
into subsequent state.

**Surface spelling.** `mean.push x`. -/
def push (mean : Mean) (x : Float) : Mean :=
  let count := mean.count + 1
  let delta := x - mean.value
  let value := mean.value + delta / count.toFloat
  let scale :=
    if mean.count != 0 && delta != 0 && delta.isFinite &&
        (mean.scaledSquares == 0 || delta.abs >= 2 * mean.scale) then
      binaryScale delta
    else mean.scale
  let ratio := if mean.scaledSquares == 0 then 1 else mean.scale / scale
  let scaledSquares := mean.scaledSquares * ratio * ratio + (delta / scale) * ((x - value) / scale)
  { count, value, squares := scaledSquares * scale * scale, scale, scaledSquares }

private def scaledVariance (mean : Mean) : Float :=
  if mean.count < 2 then 1 / 0 else mean.scaledSquares / (mean.count - 1).toFloat

/-- The sample variance `squares / (count - 1)`, infinite below two values,
which bound nothing. -/
def variance (mean : Mean) : Float :=
  mean.scaledVariance * mean.scale * mean.scale

/-- Estimated standard error `√(variance / count)` of the running sample mean,
returning infinity when fewer than two observations have been recorded.

**Obligations.** Valid only under `Mean`'s i.i.d. finite-variance assumptions;
for correlated Markov-chain draws use `Batches.error`.

**Surface spelling.** `mean.error`. -/
def error (mean : Mean) : Float := Float.sqrt (mean.scaledVariance / mean.count.toFloat) * mean.scale

end Mean

/-- Online centered accumulator for a self-normalized importance-weighted mean
`p̂ = Σ wᵢ fᵢ / Σ wᵢ` and its delta-method standard error
`√(Σ wᵢ² (fᵢ - p̂)²) / Σ wᵢ`, invariant to constant shifts in `fᵢ`.

For a positive maximum weight `w`, the accumulator divides weights by
`scale = 2^⌊log₂ w⌋`. The largest scaled weight lies in `[1, 2)`, and
the scale cancels in both ratios. The scaled and unscaled recurrences
agree bit for bit while both stay in the normal range.
A much smaller weight or its square can underflow after scaling, so a
tiny standard error can round to zero.

**Obligations.** Inputs must have finite nonnegative weights and finite values
(zero weights are ignored; both `value` and `error` are `NaN` until at least
one positive weight arrives). Interpreting `error` requires i.i.d. pairs with
finite second moments.

**Surface spelling.** Fold weighted sampler outputs with
`({} : Church.Sampler.Weighted)` and `est.push w f`, then read `est.value` and
`est.error`. -/
structure Weighted where
  scaledW : Float := 0
  scaledW2 : Float := 0
  /-- The value of the first row with a positive weight. -/
  origin : Float := 0
  /-- `p̂ - origin`. -/
  offset : Float := 0
  /-- `q - origin`, for `q = Σ wᵢ² fᵢ / Σ wᵢ²`. -/
  squaredOffset : Float := 0
  scaledSpread : Float := 0
  scale : Float := 0
  deriving Inhabited, Repr

namespace Weighted

/-- `Σ wᵢ`. -/
def sumW (estimate : Weighted) : Float := estimate.scaledW * estimate.scale

/-- `Σ wᵢ²`. -/
def sumW2 (estimate : Weighted) : Float := estimate.scaledW2 * estimate.scale * estimate.scale

/-- `Σ wᵢ² (fᵢ - q)²`. -/
def spread (estimate : Weighted) : Float := estimate.scaledSpread * estimate.scale * estimate.scale

private def rescale (estimate : Weighted) (scale : Float) : Weighted :=
  if scale == estimate.scale then estimate
  else
    let ratio := estimate.scale / scale
    { estimate with
      scaledW := estimate.scaledW * ratio
      scaledW2 := estimate.scaledW2 * ratio * ratio
      scaledSpread := estimate.scaledSpread * ratio * ratio
      scale }

/-- Incorporate one weighted sample `(weight, value)` into a `Weighted`
estimator, updating the centered mean, squared-weight mean, and spread without
catastrophic cancellation.

**Obligations.** `weight` must be finite and nonnegative and `value` finite;
a zero weight leaves `estimate` unchanged.

**Surface spelling.** `est.push w x`. -/
def push (estimate : Weighted) (weight value : Float) : Weighted :=
  if weight == 0 then estimate
  else
    let scale := if weight >= 2 * estimate.scale then binaryScale weight else estimate.scale
    let share := weight / scale
    let square := share * share
    if estimate.scale == 0 then
      { scaledW := share, scaledW2 := square, origin := value, scale }
    else
      let estimate := estimate.rescale scale
      let distance := value - estimate.origin
      let scaledW := estimate.scaledW + share
      let scaledW2 := estimate.scaledW2 + square
      let away := distance - estimate.squaredOffset
      { estimate with
        scaledW, scaledW2
        offset := estimate.offset + share / scaledW * (distance - estimate.offset)
        squaredOffset := estimate.squaredOffset + square / scaledW2 * away
        scaledSpread := estimate.scaledSpread + away * (square * (estimate.scaledW2 / scaledW2)) * away }

/-- Self-normalized weighted mean `p̂ = Σ wᵢ fᵢ / Σ wᵢ` reconstructed from the
centered `origin + offset` representation.

**Obligations.** Returns `NaN` if no positive weight has been pushed.

**Surface spelling.** `est.value`. -/
def value (estimate : Weighted) : Float :=
  if estimate.scale == 0 then 0 / 0 else estimate.origin + estimate.offset

/-- Delta-method estimated standard error `√(Σ wᵢ² (fᵢ - p̂)²) / Σ wᵢ` of the
self-normalized weighted mean.

**Obligations.** Returns `NaN` with zero total weight and `0` after a single
positive observation; requires i.i.d. weighted draws with finite second moments.

**Surface spelling.** `est.error`. -/
def error (estimate : Weighted) : Float :=
  let between := estimate.squaredOffset - estimate.offset
  Float.sqrt (estimate.scaledSpread + estimate.scaledW2 * between * between) / estimate.scaledW

end Weighted

/-- Online batch-means accumulator grouping consecutive draws into non-overlapping
batches of length `size` and passing complete batch means into `Mean`, for
estimating means and standard errors of correlated chains (such as MCMC).

**Obligations.** Incomplete trailing batches are omitted; `size` must be chosen
large enough relative to the chain's mixing time for batch means to be
approximately uncorrelated (`size = 1` reduces to `Mean`).

**Surface spelling.** Initialize with `({ size := 64 } : Church.Sampler.Batches)`,
fold with `b.push x`, and read `b.value` and `b.error`. -/
structure Batches where
  /-- The number of observations per complete batch. -/
  size : Nat
  /-- The sum of the batch being filled. -/
  sum : Float := 0
  /-- How many values the batch being filled holds. -/
  filled : Nat := 0
  /-- The means of the batches filled. -/
  means : Mean := {}
  deriving Repr

namespace Batches

/-- Append one scalar draw `x` to the current batch, flushing the completed
batch mean into `means` whenever `filled` reaches `size`.

**Obligations.** `size` should be positive and `x` finite.

**Surface spelling.** `batches.push x`. -/
def push (batches : Batches) (x : Float) : Batches :=
  let sum := batches.sum + x
  let filled := batches.filled + 1
  if filled < batches.size then { batches with sum, filled }
  else { batches with sum := 0, filled := 0, means := batches.means.push (sum / filled.toFloat) }

/-- The mean of the batches filled. -/
def value (batches : Batches) : Float := batches.means.value

/-- Estimated standard error of `value` computed from the spread of completed
batch means (`batches.means.error`).

**Obligations.** Returns infinity until at least two full batches have been
completed; relies on `Batches`'s mixing and batch-size assumptions.

**Surface spelling.** `batches.error`. -/
def error (batches : Batches) : Float := batches.means.error

end Batches

end Church.Sampler

attribute [api execution]
  Church.Sampler.compileClosed
  Church.Sampler.compileOpen
  Church.Sampler.compileAt
  Church.Native.Program.fold
  Church.Native.Program.foldLanes
  Church.Native.Program.foldChain
  Church.Sampler.Mean
  Church.Sampler.Mean.push
  Church.Sampler.Mean.error
  Church.Sampler.Weighted
  Church.Sampler.Weighted.push
  Church.Sampler.Weighted.value
  Church.Sampler.Weighted.error
  Church.Sampler.Batches
  Church.Sampler.Batches.push
  Church.Sampler.Batches.error
