module

public import RePPL.Api
public import Church.Native
public import Church.Hold
public import Church.Lists
public import RePPL.Choir.Lower
public import RePPL.Choir.Lower.Fusion.Default

public section

/-! We can compile a probabilistic program once and draw from it many times.
Use `compileClosed` for a closed term, `compileOpen` for a term with one free
variable, or `compileAt` for a term with several parameters. In the last case
we pass the parameters together as `(first, second, …, ())`. If the literals
are too large to fit in the module, `Hold` stores them separately and
preserves the calling convention.

Some programs can exhaust a resource while producing a draw. For example, we
can bound the number of times a sampler tries to satisfy a predicate. In this
case the result distinguishes `.inl ()` for exhaustion from `.inr x` for a
draw of `x`.

`Program.fold` lets us compute a statistic without storing all the draws. We
supply an initial value and an update to apply after each call. We can count
discrete outcomes with `Program.tally`, or use one of three estimators.

- `Mean` estimates the mean and its standard error from independent draws.
- `Weighted` estimates a mean from importance weights and values.
- `Batches` estimates the standard error from the variation among batch means,
  e.g. for draws from a Markov chain.

Use `Program.foldLanes` to work with the encoded answers or
`Program.foldChain` to carry the state of the random number generator
explicitly. -/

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

/-- Compile a closed sampler. For example, `Church.Sampler.compileClosed
mySampler 128` allows 128 attempts. The default signature is `.closed ty`.

If a state loop, a data allocation or a position can exhaust a resource, use
`s := ⟨.unit, .sum .unit ty⟩` so the caller can distinguish exhaustion from a
draw. Supply a `DataPolicy` in `data` for declared data. -/
def compileClosed {ty : Ty} (code : ⊢ Prob ty) (attempts : Loops := 0) (s : Signature := .closed ty)
    (budget : UInt64 := Native.defaultWorkspaceBudget) (data : Option DataPolicy := none)
    (closureFrameBytes : Option Nat := none) (closureHeapBytes : Option Nat := none)
    (route : ChurchRuntime.CompileRoute := .automatic) :
    IO (Native.Program s) :=
  compileCached 0 code attempts s budget data closureFrameBytes closureHeapBytes route fun _ =>
    Hold.prepare code attempts s data (fun _ => lowerWithinResult attempts code)
      closureFrameBytes closureHeapBytes

/-- Compile a sampler with one parameter of type `argument`. By default the
program returns a value of type `ty`. If `regionLoops` is true, use `s :=
⟨argument, .sum .unit ty⟩` to account for exhaustion. Supply `data` for
declared data. -/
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

/-- Compile a sampler with an arbitrary context of parameters. We pass them as
a single argument of type `packedTy context`, pairing each parameter with the
remaining parameters and ending with `()`.

Set `exhausts := true` for state loops, lists or positions. The program then
returns `.inl ()` on exhaustion and `.inr x` on a draw of `x`. Supply `data`
when the program allocates declared data. -/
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

/-- Seed the process generator with `seed` and call `program` on the same
encoded argument `count` times. Starting with `init`, apply `step` to the
current state and the bytes of each answer.

Supply `s.argument.lanes * 8` bytes. To reuse the answer buffer on the next
call, avoid retaining a reference to it in `step`. -/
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

/-- Seed the process generator and draw `count` samples at `argument`.
Starting with `init`, apply `step` to the current state and each draw in turn.
We encode the argument once and reuse the answer and workspace buffers. If we
cannot decode an answer we raise an `IO` error. -/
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

/-- Draw `count` samples at `argument` using the generator state in `chain`.
Return the result of folding `step` over the samples together with the updated
chain.

For concurrent folds, give each task its own stream, e.g. `seedChain seed 0`
and `seedChain seed 1`. Reusing the same initial chain replays the stream. On
a stop, inspect the result with `toBaseIO`. If `step` throws, the stop retains
the buffers and generator state from the completed draw. -/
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

/-- A running estimate of the mean and its standard error. Welford's
recurrence lets us update both in constant space. The standard error assumes
independent, identically distributed draws with finite variance. -/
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

/-- Update the mean and sum of squared deviations with one finite observation
`x`. A nonfinite input can affect every subsequent estimate. -/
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

/-- The estimated standard error `√(variance / count)` of the sample mean
under the assumptions of `Mean`. We return infinity until we have two
observations. For correlated draws from a Markov chain see `Batches.error`. -/
def error (mean : Mean) : Float := Float.sqrt (mean.scaledVariance / mean.count.toFloat) * mean.scale

end Mean

/-- A running estimate of the self-normalized importance sampling mean `p̂ = Σ
wᵢ fᵢ / Σ wᵢ` and its standard error. Use `est.push w f` for each draw, then
read `est.value` and `est.error`. Supply finite values and finite nonnegative
weights. Both estimates are `NaN` until a draw has positive weight.

We center the values so that adding a constant to every value leaves the
standard error unchanged. We also divide the weights by the largest power of
two no greater than the largest positive weight so far. This factor cancels in
both estimates and keeps the largest scaled weight in `[1, 2)`. The two
recurrences agree bit for bit while the operations stay in the normal range. A
small scaled weight or its square can underflow, in which case a small
standard error can round to zero. -/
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

/-- Update the estimate with one finite value and a finite nonnegative weight.
A draw with zero weight leaves the estimate unchanged. -/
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

/-- The weighted mean `Σ wᵢ fᵢ / Σ wᵢ`, or `NaN` if no weight is positive. -/
def value (estimate : Weighted) : Float :=
  if estimate.scale == 0 then 0 / 0 else estimate.origin + estimate.offset

/-- The delta method gives the estimated standard error `√(Σ wᵢ² (fᵢ - p̂)²) /
Σ wᵢ` for independent, identically distributed draws with finite second
moments of the weight and weighted value.

With no positive weights the estimate is `NaN`. With only one positive weight
the formula gives zero, even though we have no information about variation
across draws. -/
def error (estimate : Weighted) : Float :=
  let between := estimate.squaredOffset - estimate.offset
  Float.sqrt (estimate.scaledSpread + estimate.scaledW2 * between * between) / estimate.scaledW

end Weighted

/-- For a Markov chain we can estimate the standard error of a mean by
grouping consecutive draws into batches. We apply `Mean` to the means of the
complete, nonoverlapping batches. An incomplete final batch contributes to
neither estimate.

Choose a positive `size` large enough relative to the mixing time of the chain
that successive batch means are approximately uncorrelated. For `size = 1` we
recover `Mean`. -/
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

/-- Add the finite observation `x` to the current batch. After `size`
observations, record their mean and start a new batch. -/
def push (batches : Batches) (x : Float) : Batches :=
  let sum := batches.sum + x
  let filled := batches.filled + 1
  if filled < batches.size then { batches with sum, filled }
  else { batches with sum := 0, filled := 0, means := batches.means.push (sum / filled.toFloat) }

/-- The mean of the batches filled. -/
def value (batches : Batches) : Float := batches.means.value

/-- The estimated standard error of the mean across complete batches, under
the assumptions of `Batches`. We return infinity until we have two complete
batches. -/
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
