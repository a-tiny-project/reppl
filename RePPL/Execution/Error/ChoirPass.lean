module

public import RePPL.Choir.Dialect
public import RePPL.Execution.Probability.Coupling
public import RePPL.Execution.Error.TensorBounds
public import RePPL.Execution.Error.BlockIdioms
meta import Trust.Claim

@[expose] public section

/-! # Static `Choir` Error and `(ε, δ)`-Coupling Synthesizer

Computable syntax-directed static analysis over `RePPL.Choir.Dialect` operations,
regions, and modules (`Op`, `Region`, `Module`), parameterized by a floating-point
format and per-operation ULP contract (`OpULPSpec`) plus reduction tree depth.

Given input box bounds and optional anti-concentration / margin certificates,
`synthesizeModule` propagates:
* additive `RealClose` / `O(1)` uniform tensor `TensorInfClose` bounds across
  arithmetic (`realAdd`, `realSub`, `realMul`, `realDiv`), smooth activations
  (`realTanh`, `realLogistic`, `toNNReal`, `realSin`, `realCos`, `realAtan`,
  `realNormalCdf`, `realExp`, `realLog`, `realLog1p`, `realSqrt`), and bulk
  tensor contractions/updates (`dotGeneral`, `reduceSum`, `scatterAdd`,
  `tabulate`, `tensorIndex`);
* scale-invariant `LogClose` / `RatioClose` bounds on `.nonneg` / `.positive`
  `WideWeight` chains (`realMul`, `realAdd`, `reduceSum`, `realExp`, and
  floor-free `realDiv`);
* probabilistic bad-event mass `δ` across `uniform` grid quantization,
  margin-separated or anti-concentrated `realLt` / `realClassify` guard
  crossings, and conditional `select` / `valueCase` / `codeCase`.

The module closes with compositional local soundness theorems and an inductive
region soundness theorem (`synthesizeOps_sound`, `synthesizeRegion_sound`) tying
synthesized `(Accuracy ty, δ)` certificates to `ApproxCoupled`, `TensorBounds`,
`FloatInstructionLaws`, and `DrawThresholds`.
-/

set_option autoImplicit false

namespace RePPL.Execution.Error.ChoirPass

open RePPL.Ch RePPL.Ch.Carrier.Domain RePPL.Ch.Syntax.Type
open RePPL.Choir RePPL.Choir.Dialect RePPL.Choir.Binary64 RePPL.Choir.Binary64.Format
open RePPL.Execution.Observation RePPL.Execution.Probability.Coupling
open RePPL.Execution.Error.FloatInstructionLaws
open RePPL.Execution.Error.ValueRelations
open RePPL.Execution.Error.CombineTrees
open RePPL.Execution.Error.QuotientBounds
open RePPL.Execution.Error.TensorBounds
open Probability.Measure Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind

/-! ### Static Abstract Domain and Configuration -/

/-- Abstract error mode carried by an SSA value during static `Choir` synthesis. -/
inductive StaticMode where
  | exact
  | additive (radius : Rat)
  | logRatio (radius : Rat)
  | ratio (lo hi : Rat)
  deriving DecidableEq, Repr

/-- Per-SSA-value static error certificate: type, `L∞` ideal magnitude bound,
error mode (`exact`, additive, `LogClose`, or `RatioClose`), cumulative bad-event
probability mass `δ`, optional anti-concentration density bound `M`, and optional
strict margin/denominator floor. -/
structure StaticBound where
  ty : Ty
  absBound : Rat
  mode : StaticMode
  delta : Rat
  hasAbsBound : Bool := true
  densityBound : Option Rat := none
  marginFloor : Option Rat := none
  deriving DecidableEq, Repr

/-- Configuration for static `Choir` error and `(ε, δ)`-coupling synthesis. -/
structure SynthesisConfig where
  ops : OpULPSpec
  uniformGridBits : Nat := ops.format.prec
  reductionDepth : Shape → Nat := TensorBounds.shapeDepth
  defaultGuardDensity : Option Rat := none
  wideLogWeight : Bool := true

namespace SynthesisConfig

/-- CPU `binary64` `0.5`-ULP `coremath` synthesis configuration. -/
def coremath64 (defaultGuardDensity : Option Rat := none) : SynthesisConfig where
  ops := OpULPSpec.coremath64
  uniformGridBits := 53
  reductionDepth := TensorBounds.shapeDepth
  defaultGuardDensity := defaultGuardDensity
  wideLogWeight := true

/-- GPU `binary32` (`2–4` ULP intrinsics) synthesis configuration. -/
def gpuF32 (defaultGuardDensity : Option Rat := none) : SynthesisConfig where
  ops := OpULPSpec.gpuF32
  uniformGridBits := 24
  reductionDepth := TensorBounds.shapeDepth
  defaultGuardDensity := defaultGuardDensity
  wideLogWeight := true

/-- Tensor-Core `tf32` synthesis configuration. -/
def gpuTF32 (defaultGuardDensity : Option Rat := none) : SynthesisConfig where
  ops := OpULPSpec.gpuTF32
  uniformGridBits := 24
  reductionDepth := TensorBounds.shapeDepth
  defaultGuardDensity := defaultGuardDensity
  wideLogWeight := true

/-- Effective rounding error for `logistic(x)` under `cfg.ops`, modeled as
`u_div * 1 + η_div` (or matching a single correctly/k-ULP rounded transcendental). -/
def logisticRoundErr (cfg : SynthesisConfig) : Rat :=
  (cfg.ops.binary .div).relError cfg.ops.format +
    (cfg.ops.binary .div).absError cfg.ops.format

end SynthesisConfig

/-- Log-ratio rounding step `u / (1 - u)` implied by symmetric relative error
`RatioClose (1 - u) (1 + u)` for `0 ≤ u < 1` via `RatioClose.toLogClose`. -/
def logRoundStep (u : Rat) : Rat :=
  u / (1 - u)

/-- Integer ceiling `⌈q⌉` for nonnegative rationals (`0` when `q ≤ 0`), written
directly on `Rat.num` and `Rat.den` for fast kernel reduction. -/
def ceilNonnegRat (q : Rat) : Nat :=
  if q ≤ 0 then 0 else (q.num.natAbs + q.den - 1) / q.den

/-- Sound rational upper bound `3 ^ ⌈x⌉ ≥ exp(x)` for `x ≥ 0` (since `e < 3`). -/
def expUpperBound (x : Rat) : Rat :=
  (3 : Rat) ^ ceilNonnegRat x

/-- Check that magnitude `mag` stays strictly below the format's overflow threshold. -/
def noOverflow (cfg : SynthesisConfig) (mag : Rat) : Bool :=
  decide (mag < cfg.ops.format.overflowThreshold)

/-- Whether a `StaticBound` represents exact `0` (`mode = .exact` and `absBound = 0`). -/
def StaticBound.isExactZero (bound : StaticBound) : Bool :=
  bound.mode == .exact && bound.absBound == 0

/-- Sound optional additive radius implied by a `StaticBound`.
Refuses (`none`) when converting `.logRatio r` with `r ≥ 1` (or `r < 0`), or
when `bound` lacks a finite magnitude upper bound (`hasAbsBound = false`). -/
def StaticBound.additiveRadius? (bound : StaticBound) : Option Rat :=
  match bound.mode with
  | .exact => if bound.hasAbsBound then some 0 else none
  | .additive r => if bound.hasAbsBound then some r else none
  | .logRatio r =>
      if bound.hasAbsBound && decide (0 ≤ r) && decide (r < 1) then
        some ((r / (1 - r)) * bound.absBound)
      else
        none
  | .ratio lo hi =>
      if bound.hasAbsBound then
        some (max (1 - lo) (hi - 1) * bound.absBound)
      else
        none

/-- Additive radius of a `StaticBound` when `additiveRadius?` is defined (`0` otherwise). -/
def StaticBound.additiveRadius (bound : StaticBound) : Rat :=
  (bound.additiveRadius?).getD 0

/-- Check whether a `Domain` supports scale-invariant `NonnegDomain` budgets. -/
def nonnegDomain? : (d : Domain) → Option (NonnegDomain d)
  | .nonneg => some .nonneg
  | .positive => some .positive
  | .unitInterval => some .unitInterval
  | _ => none

/-- Lower a `StaticMode` into an optional typed `ValueRelations.ErrorBudget`
(`O(1)` size on tensors via `ErrorBudget.uniformTensor`). -/
def modeToErrorBudget? : (ty : Ty) → StaticMode → Option (ErrorBudget ty)
  | .unit, _ => some .unit
  | .bool, _ => some .bool
  | .nat, _ => some .nat
  | .index shape, _ => some (.index shape)
  | .real d, .exact => some (.real d 0)
  | .real d, .additive r => some (.real d r)
  | .real d, .logRatio r =>
      match nonnegDomain? d with
      | some kind => some (.log kind r)
      | none => some (.real d r)
  | .real d, .ratio lo hi =>
      match nonnegDomain? d with
      | some kind => some (.ratio kind lo hi)
      | none => some (.real d (max (1 - lo) (hi - 1)))
  | .tensor shape element, mode =>
      (modeToErrorBudget? element mode).map (ErrorBudget.uniformTensor shape)
  | .product left right, mode => do
      let b1 ← modeToErrorBudget? left mode
      let b2 ← modeToErrorBudget? right mode
      some (.product b1 b2)
  | _, _ => none

/-- Lower a `StaticBound` into a typed `ValueRelations.Accuracy`. -/
def StaticBound.toAccuracy (bound : StaticBound) : Accuracy bound.ty :=
  match bound.mode with
  | .exact => .exact
  | _ =>
      match modeToErrorBudget? bound.ty bound.mode with
      | some budget => .bounded budget
      | none => .exact

/-- Combine two `StaticBound` error modes conservatively across branches,
refusing (`none`) if converting `.logRatio r` with `r ≥ 1` or without an
`absBound` into an additive budget is required. -/
def StaticBound.joinMode? (a b : StaticBound) : Option StaticMode :=
  match a.mode, b.mode with
  | .exact, .exact => some .exact
  | .exact, .additive r => some (.additive (max 0 r))
  | .additive r, .exact => some (.additive (max r 0))
  | .additive r1, .additive r2 => some (.additive (max r1 r2))
  | .logRatio r1, .logRatio r2 => some (.logRatio (max r1 r2))
  | .exact, .logRatio r => some (.logRatio (max 0 r))
  | .logRatio r, .exact => some (.logRatio (max r 0))
  | .ratio lo1 hi1, .ratio lo2 hi2 => some (.ratio (min lo1 lo2) (max hi1 hi2))
  | _, _ => do
      let r1 ← a.additiveRadius?
      let r2 ← b.additiveRadius?
      pure (.additive (max r1 r2))

/-- Static SSA environment mapping Choir de Bruijn levels to `StaticBound`s. -/
abbrev StaticEnv := List (Nat × StaticBound)

/-- Look up the `StaticBound` of an SSA level. -/
def StaticEnv.findLevel : StaticEnv → Nat → Option StaticBound
  | [], _ => none
  | (lvl, entry) :: rest, target =>
      if lvl == target then some entry else StaticEnv.findLevel rest target

/-! ### Attribute and Shape Helpers -/

/-- Extract a rational literal `num / den` (`den > 0`) from Choir op attributes. -/
def attrRat (attrs : List (String × Attr)) : Option Rat :=
  match attrs.lookup "num", attrs.lookup "den" with
  | some (.int num), some (.int den) =>
      if 0 < den then some ((num : Rat) / (den : Rat)) else none
  | _, _ => none

mutual

/-- Compute the maximum absolute rational magnitude across nested tensor literal
attributes (`entries`). -/
def attrMaxAbs : Attr → Rat
  | .array [.int num, .int den] =>
      if 0 < den then ((num : Rat) / (den : Rat)).abs else 0
  | .array items => attrMaxAbsList items
  | _ => 0

/-- Maximum absolute rational magnitude across a list of Choir attributes. -/
def attrMaxAbsList : List Attr → Rat
  | [] => 0
  | item :: rest => max (attrMaxAbs item) (attrMaxAbsList rest)

end

/-- Extract a `List Nat` axis attribute (`lhs_batch`, `lhs_contract`, etc.). -/
def attrNatList (name : String) (attrs : List (String × Attr)) : List Nat :=
  match attrs.lookup name with
  | some (.array items) =>
      items.filterMap fun
        | .int v => if 0 ≤ v then some v.toNat else none
        | _ => none
  | _ => []

/-- Product of extents along `axes` in `shape` (matching `DotGeneralSpec`
contracting cardinality `K`). -/
def contractCardinality (shape : Shape) (axes : List Nat) : Nat :=
  axes.foldl (fun acc axis => acc * (shape[axis]?.getD 1)) 1

/-- Check whether `ty` is a `.nonneg` or `.positive` real scalar. -/
def isWideNonnegScalar : Ty → Bool
  | .real .nonneg => true
  | .real .positive => true
  | _ => false

/-- Check whether `ty` is a `.nonneg`, `.positive`, or `.unitInterval` real scalar. -/
def isNonnegScalar : Ty → Bool
  | .real .nonneg => true
  | .real .positive => true
  | .real .unitInterval => true
  | _ => false

/-! ### Computable Single-Operation and Region Transfer Functions -/

/-- Additive binary arithmetic error bound (`add` or `sub`). -/
def binaryAddSubErr (cfg : SynthesisConfig) (op : FloatBinaryOp)
    (mA epsA mB epsB : Rat) : Rat :=
  let u := (cfg.ops.binary op).relError cfg.ops.format
  let eta := (cfg.ops.binary op).absError cfg.ops.format
  let epsIn := epsA + epsB
  let mOut := mA + mB
  u * (mOut + epsIn) + eta + epsIn

/-- Additive binary multiplication error bound (matching `LocalRefinement.mul` /
`TensorBounds.mul_op`). -/
def binaryMulErr (cfg : SynthesisConfig) (mA epsA mB epsB : Rat) : Rat :=
  let u := (cfg.ops.binary .mul).relError cfg.ops.format
  let eta := (cfg.ops.binary .mul).absError cfg.ops.format
  let epsProd := epsA * (epsB + mB) + mA * epsB
  u * ((epsA + mA) * (epsB + mB)) + eta + epsProd

/-- Floored additive binary division error bound (matching `QuotientBounds.quotientInputError`). -/
def binaryDivErr (cfg : SynthesisConfig) (mA epsA epsB floor : Rat) : Rat :=
  let u := (cfg.ops.binary .div).relError cfg.ops.format
  let eta := (cfg.ops.binary .div).absError cfg.ops.format
  let quotErr := quotientInputError epsA epsB floor mA
  let argBound := (mA + epsA) / (floor - epsB)
  u * argBound + eta + quotErr

/-- Additive error bound for a Lipschitz unary op (`L`-Lipschitz, output bounded
by `outBound`) rounded under `ops.unary op`. -/
def unaryLipschitzErr (cfg : SynthesisConfig) (op : FloatUnaryOp)
    (lip outBound epsX : Rat) : Rat :=
  let u := (cfg.ops.unary op).relError cfg.ops.format
  let eta := (cfg.ops.unary op).absError cfg.ops.format
  lip * epsX + u * outBound + eta

/-- Output `StaticBound` for `scatterAdd` given base, exact index, and update
bounds, checking `idxB.mode == .exact`, Higham `depth * uAdd < 1`, and format
overflow limits. -/
def scatterAddBound? (cfg : SynthesisConfig) (result : Ty)
    (baseB idxB updB : StaticBound) : Option StaticBound := do
  if idxB.mode != .exact then none
  let epsBase ← baseB.additiveRadius?
  let epsUpd ← updB.additiveRadius?
  let updShape := match updB.ty with
    | .tensor shape _ => shape
    | _ => []
  let count := shapeSize updShape
  let depth := cfg.reductionDepth updShape
  let uAdd := (cfg.ops.binary .add).relError cfg.ops.format
  let etaAdd := (cfg.ops.binary .add).absError cfg.ops.format
  if ¬ ((depth : Rat) * uAdd < 1) then none
  let addTreeErr := reduceSumError uAdd etaAdd depth count epsUpd updB.absBound
  let mOut := baseB.absBound + (count : Rat) * updB.absBound
  let argBound := mOut + epsBase + addTreeErr
  let epsOut := uAdd * argBound + etaAdd + epsBase + addTreeErr
  if !(noOverflow cfg argBound && noOverflow cfg (mOut + epsOut)) then none
  pure { ty := result
         absBound := mOut
         mode := .additive epsOut
         delta := baseB.delta + idxB.delta + updB.delta }

mutual

/-- Syntax-directed static error and `(ε, δ)`-coupling transfer function for one
`Choir.Dialect.Op`, returning its `StaticBound` or `none` if an unguarded
singularity, overflow, non-exact index/guard, or uncertified guard crossing is
encountered. -/
def synthesizeOp (cfg : SynthesisConfig) (env : StaticEnv) (defined : Nat) :
    Dialect.Op → Option StaticBound
  | .mk mnemonic operands result attrs regions =>
      match mnemonic with
      | .unit | .boolean | .atom | .natural | .index
      | .atomEq | .indexEq | .indexAdd | .indexSub
      | .natAdd | .natSub | .natMul | .natDiv | .natMod | .natLt | .positions =>
          some { ty := result, absBound := 0, mode := .exact, delta := 0 }
      | .real | .nonnegative | .positive | .interval =>
          let mag := match attrRat attrs with
            | some q => q.abs
            | none => 0
          let u := (cfg.ops.binary .add).relError cfg.ops.format
          let eta := (cfg.ops.binary .add).absError cfg.ops.format
          if mag == 0 then
            some { ty := result, absBound := 0, mode := .exact, delta := 0 }
          else if cfg.wideLogWeight && isWideNonnegScalar result then
            if u < 1 then
              some { ty := result
                     absBound := mag
                     mode := .logRatio (logRoundStep u)
                     delta := 0
                     marginFloor := if 0 < mag then some mag else none }
            else none
          else
            let err := u * mag + eta
            if noOverflow cfg mag && noOverflow cfg (mag + err) then
              some { ty := result
                     absBound := mag
                     mode := .additive err
                     delta := 0
                     marginFloor := if 0 < mag then some mag else none }
            else none
      | .realPi =>
          let u := (cfg.ops.binary .add).relError cfg.ops.format
          let eta := (cfg.ops.binary .add).absError cfg.ops.format
          let err := u * 4 + eta
          if noOverflow cfg 4 && noOverflow cfg (4 + err) then
            some { ty := result
                   absBound := 4
                   mode := .additive err
                   delta := 0
                   marginFloor := some 3 }
          else none
      | .tensor =>
          let mag := match attrs.lookup "entries" with
            | some entries => attrMaxAbs entries
            | none => 0
          let u := (cfg.ops.binary .add).relError cfg.ops.format
          let eta := (cfg.ops.binary .add).absError cfg.ops.format
          if mag == 0 then
            some { ty := result, absBound := 0, mode := .exact, delta := 0 }
          else
            let err := u * mag + eta
            if noOverflow cfg mag && noOverflow cfg (mag + err) then
              some { ty := result, absBound := mag, mode := .additive err, delta := 0 }
            else none
      | .realWiden | .ret | .requirePositiveTotal =>
          match operands with
          | [lvl] => do
              let src ← StaticEnv.findLevel env lvl
              pure { src with ty := result }
          | _ => none
      | .realNeg =>
          match operands with
          | [lvl] => do
              let src ← StaticEnv.findLevel env lvl
              pure { src with ty := result }
          | _ => none
      | .toNNReal =>
          match operands with
          | [lvl] => do
              let src ← StaticEnv.findLevel env lvl
              let eps ← src.additiveRadius?
              pure { ty := result
                     absBound := src.absBound
                     mode := .additive eps
                     delta := src.delta }
          | _ => none
      | .realAdd =>
          match operands with
          | [l1, l2] => do
              let a ← StaticEnv.findLevel env l1
              let b ← StaticEnv.findLevel env l2
              let u := (cfg.ops.binary .add).relError cfg.ops.format
              match a.mode, b.mode with
              | .logRatio rA, .logRatio rB =>
                  if cfg.wideLogWeight && isWideNonnegScalar result then
                    if u < 1 then
                      pure { ty := result
                             absBound := a.absBound + b.absBound
                             mode := .logRatio (max rA rB + logRoundStep u)
                             delta := a.delta + b.delta
                             hasAbsBound := a.hasAbsBound && b.hasAbsBound }
                    else none
                  else
                    let epsA ← a.additiveRadius?
                    let epsB ← b.additiveRadius?
                    let mOut := a.absBound + b.absBound
                    let epsOut := binaryAddSubErr cfg .add a.absBound epsA b.absBound epsB
                    if noOverflow cfg (mOut + epsA + epsB) && noOverflow cfg (mOut + epsOut) then
                      pure { ty := result
                             absBound := mOut
                             mode := .additive epsOut
                             delta := a.delta + b.delta }
                    else none
              | _, _ =>
                  let epsA ← a.additiveRadius?
                  let epsB ← b.additiveRadius?
                  let mOut := a.absBound + b.absBound
                  let epsOut := binaryAddSubErr cfg .add a.absBound epsA b.absBound epsB
                  if noOverflow cfg (mOut + epsA + epsB) && noOverflow cfg (mOut + epsOut) then
                    pure { ty := result
                           absBound := mOut
                           mode := .additive epsOut
                           delta := a.delta + b.delta }
                  else none
          | _ => none
      | .realSub =>
          match operands with
          | [l1, l2] => do
              let a ← StaticEnv.findLevel env l1
              let b ← StaticEnv.findLevel env l2
              let epsA ← a.additiveRadius?
              let epsB ← b.additiveRadius?
              let mOut := a.absBound + b.absBound
              let epsOut := binaryAddSubErr cfg .sub a.absBound epsA b.absBound epsB
              if noOverflow cfg (mOut + epsA + epsB) && noOverflow cfg (mOut + epsOut) then
                pure { ty := result
                       absBound := mOut
                       mode := .additive epsOut
                       delta := a.delta + b.delta }
              else none
          | _ => none
      | .realMul =>
          match operands with
          | [l1, l2] => do
              let a ← StaticEnv.findLevel env l1
              let b ← StaticEnv.findLevel env l2
              let u := (cfg.ops.binary .mul).relError cfg.ops.format
              match a.mode, b.mode with
              | .logRatio rA, .logRatio rB =>
                  if cfg.wideLogWeight && isWideNonnegScalar result then
                    if u < 1 then
                      pure { ty := result
                             absBound := a.absBound * b.absBound
                             mode := .logRatio (rA + rB + logRoundStep u)
                             delta := a.delta + b.delta
                             hasAbsBound := a.hasAbsBound && b.hasAbsBound }
                    else none
                  else
                    let epsA ← a.additiveRadius?
                    let epsB ← b.additiveRadius?
                    let mOut := a.absBound * b.absBound
                    let argBound := (epsA + a.absBound) * (epsB + b.absBound)
                    let epsOut := binaryMulErr cfg a.absBound epsA b.absBound epsB
                    if noOverflow cfg argBound && noOverflow cfg (mOut + epsOut) then
                      pure { ty := result
                             absBound := mOut
                             mode := .additive epsOut
                             delta := a.delta + b.delta }
                    else none
              | _, _ =>
                  let epsA ← a.additiveRadius?
                  let epsB ← b.additiveRadius?
                  let mOut := a.absBound * b.absBound
                  let argBound := (epsA + a.absBound) * (epsB + b.absBound)
                  let epsOut := binaryMulErr cfg a.absBound epsA b.absBound epsB
                  if noOverflow cfg argBound && noOverflow cfg (mOut + epsOut) then
                    pure { ty := result
                           absBound := mOut
                           mode := .additive epsOut
                           delta := a.delta + b.delta }
                  else none
          | _ => none
      | .realDiv =>
          match operands with
          | [l1, l2] => do
              let a ← StaticEnv.findLevel env l1
              let b ← StaticEnv.findLevel env l2
              let u := (cfg.ops.binary .div).relError cfg.ops.format
              match a.mode, b.mode with
              | .logRatio rA, .logRatio rB =>
                  if cfg.wideLogWeight && isNonnegScalar result then
                    if u < 1 then
                      let (mOut, bounded) := match b.marginFloor with
                        | some fl =>
                            if 0 < fl then (a.absBound / fl, a.hasAbsBound)
                            else if result == .real .unitInterval then (1, true)
                            else (0, false)
                        | none =>
                            if result == .real .unitInterval then (1, true)
                            else (0, false)
                      pure { ty := result
                             absBound := mOut
                             mode := .logRatio (rA + rB + logRoundStep u)
                             delta := a.delta + b.delta
                             hasAbsBound := bounded }
                    else none
                  else none
              | _, _ =>
                  match b.marginFloor with
                  | some floor =>
                      let epsA ← a.additiveRadius?
                      let epsB ← b.additiveRadius?
                      if 0 < floor ∧ epsB < floor then
                        let mOut := a.absBound / floor
                        let argBound := (a.absBound + epsA) / (floor - epsB)
                        let epsOut := binaryDivErr cfg a.absBound epsA epsB floor
                        if noOverflow cfg argBound && noOverflow cfg (mOut + epsOut) then
                          pure { ty := result
                                 absBound := mOut
                                 mode := .additive epsOut
                                 delta := a.delta + b.delta }
                        else none
                      else none
                  | none => none
          | _ => none
      | .realTanh =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let epsX ← x.additiveRadius?
              let epsOut := unaryLipschitzErr cfg .tanh 1 1 epsX
              if noOverflow cfg 1 && noOverflow cfg (1 + epsOut) then
                pure { ty := result
                       absBound := 1
                       mode := .additive epsOut
                       delta := x.delta }
              else none
          | _ => none
      | .realLogistic =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let epsX ← x.additiveRadius?
              let epsOut := (1 / 4 : Rat) * epsX + cfg.logisticRoundErr
              if noOverflow cfg 1 && noOverflow cfg (1 + epsOut) then
                pure { ty := result
                       absBound := 1
                       mode := .additive epsOut
                       delta := x.delta }
              else none
          | _ => none
      | .realSin =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let epsX ← x.additiveRadius?
              let epsOut := unaryLipschitzErr cfg .sin 1 1 epsX
              if noOverflow cfg 1 && noOverflow cfg (1 + epsOut) then
                pure { ty := result
                       absBound := 1
                       mode := .additive epsOut
                       delta := x.delta }
              else none
          | _ => none
      | .realCos =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let epsX ← x.additiveRadius?
              let epsOut := unaryLipschitzErr cfg .cos 1 1 epsX
              if noOverflow cfg 1 && noOverflow cfg (1 + epsOut) then
                pure { ty := result
                       absBound := 1
                       mode := .additive epsOut
                       delta := x.delta }
              else none
          | _ => none
      | .realAtan =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let epsX ← x.additiveRadius?
              let epsOut := unaryLipschitzErr cfg .atan 1 2 epsX
              if noOverflow cfg 2 && noOverflow cfg (2 + epsOut) then
                pure { ty := result
                       absBound := 2
                       mode := .additive epsOut
                       delta := x.delta }
              else none
          | _ => none
      | .realNormalCdf =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let epsX ← x.additiveRadius?
              let epsOut := unaryLipschitzErr cfg .normalCdf 1 1 epsX
              if noOverflow cfg 1 && noOverflow cfg (1 + epsOut) then
                pure { ty := result
                       absBound := 1
                       mode := .additive epsOut
                       delta := x.delta }
              else none
          | _ => none
      | .realExp =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let epsX ← x.additiveRadius?
              let uExp := (cfg.ops.unary .exp).relError cfg.ops.format
              let argMax := x.absBound + epsX
              let k := ceilNonnegRat argMax
              if cfg.wideLogWeight && isWideNonnegScalar result then
                if uExp < 1 then
                  let (mOut, bounded) := if k ≤ 646 then ((3 : Rat) ^ k, true) else (0, false)
                  pure { ty := result
                         absBound := mOut
                         mode := .logRatio (epsX + logRoundStep uExp)
                         delta := x.delta
                         hasAbsBound := bounded }
                else none
              else
                if k ≤ 646 then
                  let etaExp := (cfg.ops.unary .exp).absError cfg.ops.format
                  let mOut := (3 : Rat) ^ k
                  let epsOut := mOut * epsX + uExp * mOut + etaExp
                  if noOverflow cfg mOut && noOverflow cfg (mOut + epsOut) then
                    pure { ty := result
                           absBound := mOut
                           mode := .additive epsOut
                           delta := x.delta }
                  else none
                else none
          | _ => none
      | .realLog =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let uLog := (cfg.ops.unary .log).relError cfg.ops.format
              let etaLog := (cfg.ops.unary .log).absError cfg.ops.format
              match x.mode with
              | .logRatio rX =>
                  match x.marginFloor with
                  | some floor =>
                      if x.hasAbsBound && decide (0 < floor) then
                        let mOut := x.absBound + 1 / floor
                        let epsOut := rX + uLog * (mOut + rX) + etaLog
                        if noOverflow cfg (mOut + rX) && noOverflow cfg (mOut + epsOut) then
                          pure { ty := result
                                 absBound := mOut
                                 mode := .additive epsOut
                                 delta := x.delta }
                        else none
                      else none
                  | none => none
              | _ =>
                  match x.marginFloor with
                  | some floor =>
                      let epsX ← x.additiveRadius?
                      if 0 < floor ∧ epsX < floor then
                        let lip := 1 / (floor - epsX)
                        let mOut := x.absBound + 1 / floor
                        let epsOut := lip * epsX + uLog * (mOut + lip * epsX) + etaLog
                        if noOverflow cfg (mOut + lip * epsX) && noOverflow cfg (mOut + epsOut) then
                          pure { ty := result
                                 absBound := mOut
                                 mode := .additive epsOut
                                 delta := x.delta }
                        else none
                      else none
                  | none => none
          | _ => none
      | .realLog1p =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let epsX ← x.additiveRadius?
              let u := (cfg.ops.unary .log1p).relError cfg.ops.format
              let eta := (cfg.ops.unary .log1p).absError cfg.ops.format
              if isNonnegScalar x.ty then
                let mOut := x.absBound
                let epsOut := epsX + u * (mOut + epsX) + eta
                if noOverflow cfg (mOut + epsX) && noOverflow cfg (mOut + epsOut) then
                  pure { ty := result
                         absBound := mOut
                         mode := .additive epsOut
                         delta := x.delta }
                else none
              else if x.absBound + epsX < 1 then
                let floor := 1 - (x.absBound + epsX)
                let lip := 1 / floor
                let mOut := max x.absBound (1 / floor)
                let epsOut := lip * epsX + u * (mOut + lip * epsX) + eta
                if noOverflow cfg (mOut + lip * epsX) && noOverflow cfg (mOut + epsOut) then
                  pure { ty := result
                         absBound := mOut
                         mode := .additive epsOut
                         delta := x.delta }
                else none
              else none
          | _ => none
      | .realSqrt =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              let u := (cfg.ops.unary .sqrt).relError cfg.ops.format
              let eta := (cfg.ops.unary .sqrt).absError cfg.ops.format
              match x.mode with
              | .logRatio rX =>
                  if cfg.wideLogWeight && isWideNonnegScalar result then
                    if u < 1 then
                      pure { ty := result
                             absBound := max 1 x.absBound
                             mode := .logRatio (rX / 2 + logRoundStep u)
                             delta := x.delta
                             hasAbsBound := x.hasAbsBound
                             marginFloor := x.marginFloor.map BlockIdioms.defaultSqrtFloor }
                    else none
                  else none
              | _ =>
                  match x.marginFloor with
                  | some floor =>
                      let epsX ← x.additiveRadius?
                      if 0 < floor ∧ epsX < floor then
                        let sFloor := BlockIdioms.defaultSqrtFloor (floor - epsX)
                        let lip := 1 / (2 * sFloor)
                        let mOut := max 1 x.absBound
                        let epsOut := lip * epsX + u * (mOut + lip * epsX) + eta
                        if noOverflow cfg (mOut + lip * epsX) && noOverflow cfg (mOut + epsOut) then
                          pure { ty := result
                                 absBound := mOut
                                 mode := .additive epsOut
                                 delta := x.delta
                                 marginFloor := some sFloor }
                        else none
                      else none
                  | none => none
          | _ => none
      | .reduceSum =>
          match operands with
          | [lvl] => do
              let src ← StaticEnv.findLevel env lvl
              let shape := match src.ty with
                | .tensor s _ => s
                | _ => []
              let count := shapeSize shape
              let depth := cfg.reductionDepth shape
              let uAdd := (cfg.ops.binary .add).relError cfg.ops.format
              let etaAdd := (cfg.ops.binary .add).absError cfg.ops.format
              match src.mode with
              | .logRatio rX =>
                  if cfg.wideLogWeight && isWideNonnegScalar result then
                    if uAdd < 1 then
                      pure { ty := result
                             absBound := (count : Rat) * src.absBound
                             mode := .logRatio (rX + (depth : Rat) * logRoundStep uAdd)
                             delta := src.delta
                             hasAbsBound := src.hasAbsBound }
                    else none
                  else
                    let epsX ← src.additiveRadius?
                    if (depth : Rat) * uAdd < 1 then
                      let mOut := (count : Rat) * src.absBound
                      let epsOut := reduceSumError uAdd etaAdd depth count epsX src.absBound
                      if noOverflow cfg (mOut + epsOut) then
                        pure { ty := result
                               absBound := mOut
                               mode := .additive epsOut
                               delta := src.delta }
                      else none
                    else none
              | _ =>
                  let epsX ← src.additiveRadius?
                  if (depth : Rat) * uAdd < 1 then
                    let mOut := (count : Rat) * src.absBound
                    let epsOut := reduceSumError uAdd etaAdd depth count epsX src.absBound
                    if noOverflow cfg (mOut + epsOut) then
                      pure { ty := result
                             absBound := mOut
                             mode := .additive epsOut
                             delta := src.delta }
                    else none
                  else none
          | _ => none
      | .dotGeneral =>
          match operands with
          | [lA, lB] => do
              let a ← StaticEnv.findLevel env lA
              let b ← StaticEnv.findLevel env lB
              let epsA ← a.additiveRadius?
              let epsB ← b.additiveRadius?
              let lhsShape := match a.ty with
                | .tensor s _ => s
                | _ => []
              let contractAxes := attrNatList "lhs_contract" attrs
              let count := contractCardinality lhsShape contractAxes
              let depth := cfg.reductionDepth [count]
              let uAdd := (cfg.ops.binary .add).relError cfg.ops.format
              if ¬ ((depth : Rat) * uAdd < 1) then none
              let prodBound := (epsA + a.absBound) * (epsB + b.absBound)
              let mOut := (count : Rat) * (a.absBound * b.absBound)
              let err := dotGeneralError cfg.ops depth count a.absBound b.absBound epsA epsB
              if noOverflow cfg prodBound && noOverflow cfg (mOut + err) then
                pure { ty := result
                       absBound := mOut
                       mode := .additive err
                       delta := a.delta + b.delta }
              else none
          | _ => none
      | .scatterAdd =>
          match operands with
          | [lBase, lIdx, lUpd] => do
              let baseB ← StaticEnv.findLevel env lBase
              let idxB ← StaticEnv.findLevel env lIdx
              let updB ← StaticEnv.findLevel env lUpd
              scatterAddBound? cfg result baseB idxB updB
          | _ => none
      | .tabulate =>
          match regions with
          | [bodyRegion] => do
              let argBound : Option StaticBound := bodyRegion.argument.map fun argTy =>
                { ty := argTy, absBound := 0, mode := .exact, delta := 0 }
              let bodyRes ← synthesizeRegion cfg env (defined + 1) argBound bodyRegion
              pure { ty := result
                     absBound := bodyRes.absBound
                     mode := bodyRes.mode
                     delta := bodyRes.delta
                     hasAbsBound := bodyRes.hasAbsBound }
          | _ => none
      | .tensorIndex =>
          match operands with
          | [lT, lI] => do
              let t ← StaticEnv.findLevel env lT
              let idx ← StaticEnv.findLevel env lI
              if idx.mode != .exact then none
              pure { ty := result
                     absBound := t.absBound
                     mode := t.mode
                     delta := t.delta + idx.delta
                     hasAbsBound := t.hasAbsBound }
          | _ => none
      | .uniform =>
          some { ty := result
                 absBound := 1
                 mode := .additive (power (-(cfg.uniformGridBits : Int)))
                 delta := 0
                 densityBound := some 2 }
      | .realLt =>
          match operands with
          | [lA, lB] => do
              let a ← StaticEnv.findLevel env lA
              let b ← StaticEnv.findLevel env lB
              let epsA ← a.additiveRadius?
              let epsB ← b.additiveRadius?
              let epsGap := epsA + epsB
              let aSep : Bool := match a.marginFloor with
                | some f => b.isExactZero && decide (epsGap < f)
                | none => false
              let bSep : Bool := match b.marginFloor with
                | some f => a.isExactZero && decide (epsGap < f)
                | none => false
              if aSep || bSep then
                pure { ty := result, absBound := 0, mode := .exact, delta := a.delta + b.delta }
              else
                let density? := a.densityBound.orElse (fun _ =>
                  b.densityBound.orElse (fun _ => cfg.defaultGuardDensity))
                match density? with
                | some m =>
                    pure { ty := result
                           absBound := 0
                           mode := .exact
                           delta := a.delta + b.delta + m * epsGap }
                | none => none
          | _ => none
      | .realClassify =>
          match operands with
          | [lvl] => do
              let x ← StaticEnv.findLevel env lvl
              match x.mode with
              | .logRatio _ | .ratio _ _ =>
                  pure { ty := result
                         absBound := x.absBound
                         mode := x.mode
                         delta := x.delta
                         hasAbsBound := x.hasAbsBound }
              | _ =>
                  let epsX ← x.additiveRadius?
                  let marginClear : Bool := match x.marginFloor with
                    | some f => decide (epsX < f)
                    | none => false
                  if marginClear then
                    pure { ty := result, absBound := x.absBound, mode := x.mode, delta := x.delta }
                  else
                    match x.densityBound.orElse (fun _ => cfg.defaultGuardDensity) with
                    | some m =>
                        pure { ty := result
                               absBound := x.absBound
                               mode := x.mode
                               delta := x.delta + m * epsX }
                    | none => none
          | _ => none
      | .select =>
          match operands with
          | [lC, lY, lN] => do
              let c ← StaticEnv.findLevel env lC
              let y ← StaticEnv.findLevel env lY
              let n ← StaticEnv.findLevel env lN
              if c.mode != .exact then none
              let joined ← y.joinMode? n
              pure { ty := result
                     absBound := max y.absBound n.absBound
                     mode := joined
                     delta := c.delta + y.delta + n.delta
                     hasAbsBound := y.hasAbsBound && n.hasAbsBound }
          | _ => none
      | .pair =>
          match operands with
          | [l1, l2] => do
              let a ← StaticEnv.findLevel env l1
              let b ← StaticEnv.findLevel env l2
              let joined ← a.joinMode? b
              pure { ty := result
                     absBound := max a.absBound b.absBound
                     mode := joined
                     delta := a.delta + b.delta
                     hasAbsBound := a.hasAbsBound && b.hasAbsBound }
          | _ => none
      | .first | .second | .inl | .inr =>
          match operands with
          | [lvl] => do
              let src ← StaticEnv.findLevel env lvl
              pure { ty := result
                     absBound := src.absBound
                     mode := src.mode
                     delta := src.delta
                     hasAbsBound := src.hasAbsBound }
          | _ => none
      | .valueCase | .codeCase =>
          match operands, regions with
          | [lScrut], [rLeft, rRight] => do
              let scrut ← StaticEnv.findLevel env lScrut
              let argL := rLeft.argument.map fun t =>
                { ty := t
                  absBound := scrut.absBound
                  mode := scrut.mode
                  delta := 0
                  hasAbsBound := scrut.hasAbsBound }
              let resL ← synthesizeRegion cfg env (defined + 1) argL rLeft
              let argR := rRight.argument.map fun t =>
                { ty := t
                  absBound := scrut.absBound
                  mode := scrut.mode
                  delta := 0
                  hasAbsBound := scrut.hasAbsBound }
              let resR ← synthesizeRegion cfg env (defined + 1 + rLeft.levels) argR rRight
              let joined ← resL.joinMode? resR
              pure { ty := result
                     absBound := max resL.absBound resR.absBound
                     mode := joined
                     delta := scrut.delta + resL.delta + resR.delta
                     hasAbsBound := resL.hasAbsBound && resR.hasAbsBound }
          | _, _ => none
      | _ => none

/-- Fold `synthesizeOp` across an SSA block, threading Choir level numbering
(`defined` -> `defined + op.levels`). -/
def synthesizeOps (cfg : SynthesisConfig) (env : StaticEnv) (defined : Nat) :
    List Dialect.Op → Option StaticEnv
  | [] => some env
  | op :: rest =>
      match synthesizeOp cfg env defined op with
      | none => none
      | some entry => synthesizeOps cfg ((defined, entry) :: env) (defined + op.levels) rest

/-- Synthesize the output `StaticBound` of a `Choir.Dialect.Region`. -/
def synthesizeRegion (cfg : SynthesisConfig) (env : StaticEnv) (defined : Nat)
    (argBound : Option StaticBound) : Dialect.Region → Option StaticBound
  | .mk argument body resultLevel =>
      let env0 :=
        match argument, argBound with
        | some argTy, some b => (defined, { b with ty := argTy }) :: env
        | some argTy, none =>
            (defined, { ty := argTy, absBound := 0, mode := .exact, delta := 0 }) :: env
        | none, _ => env
      let bodyStart :=
        match argument with
        | some _ => defined + 1
        | none => defined
      match synthesizeOps cfg env0 bodyStart body with
      | none => none
      | some finalEnv => StaticEnv.findLevel finalEnv resultLevel

end

/-- Static synthesis output for a `Choir.Dialect.Module`: carries the raw
`StaticBound`, its typed `ValueRelations.Accuracy`, and cumulative `δ`. -/
structure ModuleCertificate (resultTy : Ty) where
  bound : StaticBound
  typeEq : bound.ty = resultTy
  delta : Rat

/-- Extract the typed `ValueRelations.Accuracy resultTy` from a `ModuleCertificate`. -/
def ModuleCertificate.accuracy {resultTy : Ty} (cert : ModuleCertificate resultTy) :
    Accuracy resultTy :=
  cert.typeEq ▸ cert.bound.toAccuracy

/-- Run the static `Choir` `(ε, δ)`-coupling synthesizer over a `Choir.Dialect.Module`,
starting at Choir level `1` (matching `Dialect.Module.scoped`). -/
def synthesizeModule (cfg : SynthesisConfig) (module : Dialect.Module)
    (inputBound : Option StaticBound := none) : Option (ModuleCertificate module.result) :=
  match synthesizeRegion cfg [] 1 inputBound module.entry with
  | none => none
  | some res =>
      if h : res.ty = module.result then
        some { bound := res, typeEq := h, delta := res.delta }
      else
        none

/-! ### Compositional Soundness Theorems -/

/-- Soundness of `binaryAddSubErr` for `.add` under `OpBinaryRoundLaw` and
`ApproxCoupled`: lifts pointwise `FloatInstructionLaws` into `(ε_out, δ_A + δ_B)`. -/
@[trust_claim] theorem synthesizeOp_realAdd_sound {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {cfg : SynthesisConfig}
    {mA epsA dA mB epsB dB : Rat} {measure : Measure source}
    {idealA idealB : Ω → (Ty.real .all).denote Carrier.Base.base}
    {obsA obsB obsOut : Ω → Outcome ProfileSemantics.RealWords}
    (mANonneg : 0 ≤ mA) (mBNonneg : 0 ≤ mB)
    (boundA : ∀ ω, le (Probability.Analysis.Real.abs (idealA ω).val) (selection.ofRat mA))
    (boundB : ∀ ω, le (Probability.Analysis.Real.abs (idealB ω).val) (selection.ofRat mB))
    (cA : ApproxCoupled profile (.bounded (.real .all epsA)) dA measure idealA obsA)
    (cB : ApproxCoupled profile (.bounded (.real .all epsB)) dB measure idealB obsB)
    (noOv : mA + mB + (epsA + epsB) < cfg.ops.format.overflowThreshold)
    (addLaw : ∀ ω wA wB a b,
      obsA ω = .held wA → obsB ω = .held wB →
      wA.meaning = .finite a → wB.meaning = .finite b →
      ∃ wOut qOut, obsOut ω = .held wOut ∧ wOut.meaning = .finite qOut ∧
        OpBinaryRoundLaw cfg.ops .add (Dedekind.add (selection.ofRat a) (selection.ofRat b)) qOut) :
    ApproxCoupled profile (.bounded (.real .all (binaryAddSubErr cfg .add mA epsA mB epsB)))
      (dA + dB) measure
      (fun ω => ⟨Dedekind.add (idealA ω).val (idealB ω).val, trivial⟩)
      obsOut := by
  obtain ⟨hdA, badA, mBadA, massA, goodA⟩ := cA
  obtain ⟨hdB, badB, mBadB, massB, goodB⟩ := cB
  refine ⟨Rat.add_nonneg hdA hdB, Set.union badA badB, source.union mBadA mBadB, ?_,
    fun ω notBad => ?_⟩
  · rw [ofRat_add]
    have hA : le zero (selection.ofRat dA) := by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr hdA
    have hB : le zero (selection.ofRat dB) := by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr hdB
    rw [ENNReal.ofReal_add hA hB]
    exact ENNReal.le_trans (measure.union_le badA badB) (ENNReal.add_le_add massA massB)
  · obtain ⟨wA, eqA, relA⟩ := goodA ω (fun h => notBad (Or.inl h))
    obtain ⟨wB, eqB, relB⟩ := goodB ω (fun h => notBad (Or.inr h))
    have ⟨a, repA, closeA⟩ : ∃ a, wA.meaning = .finite a ∧ RealClose epsA (selection.ofRat a) (idealA ω).val := by
      cases relA with
      | real rep _ cl => exact ⟨_, rep, cl⟩
    have ⟨b, repB, closeB⟩ : ∃ b, wB.meaning = .finite b ∧ RealClose epsB (selection.ofRat b) (idealB ω).val := by
      cases relB with
      | real rep _ cl => exact ⟨_, rep, cl⟩
    obtain ⟨wOut, qOut, eqOut, repOut, law⟩ := addLaw ω wA wB a b eqA eqB repA repB
    have sumClose := closeA.add closeB
    have exactBound : le (Probability.Analysis.Real.abs
        (Dedekind.add (selection.ofRat a) (selection.ofRat b)))
        (selection.ofRat ((mA + mB) + (epsA + epsB))) := by
      have tri := Probability.Analysis.Real.abs_add_le
        (Dedekind.sub (Dedekind.add (selection.ofRat a) (selection.ofRat b))
          (Dedekind.add (idealA ω).val (idealB ω).val))
        (Dedekind.add (idealA ω).val (idealB ω).val)
      rw [sub_add_cancel] at tri
      have idealAbs := le_trans (Probability.Analysis.Real.abs_add_le _ _)
        (add_le_add (boundA ω) (boundB ω))
      rw [← ofRat_add] at idealAbs
      have comb := le_trans tri (add_le_add sumClose.2 idealAbs)
      rw [ofRat_add (mA + mB), add_comm (selection.ofRat (mA + mB))]
      exact comb
    have exactNoOv : lt (Probability.Analysis.Real.abs
        (Dedekind.add (selection.ofRat a) (selection.ofRat b)))
        (selection.ofRat cfg.ops.format.overflowThreshold) :=
      lt_of_le_of_lt exactBound ((ofRat_lt_iff _ _).mpr noOv)
    have argNonneg : 0 ≤ (mA + mB) + (epsA + epsB) :=
      Rat.add_nonneg (Rat.add_nonneg mANonneg mBNonneg) (Rat.add_nonneg closeA.1 closeB.1)
    have roundClose := law.toRealClose exactNoOv argNonneg exactBound
    have total := roundClose.trans sumClose
    exact ⟨wOut, eqOut, BoundedValueRel.real repOut rfl total⟩

/-- Relative rounding `RatioClose (1 - u) (1 + u)` (`0 ≤ u < 1`) implies
`LogClose (logRoundStep u)` (`u / (1 - u)`). -/
@[trust_claim] theorem ratioClose_symm_toLogClose {u : Rat} {actual ideal : DomainReal}
    (uNonneg : 0 ≤ u) (uLtOne : u < 1)
    (related : RatioClose (1 - u) (1 + u) actual ideal) :
    LogClose (logRoundStep u) actual ideal := by
  have logC := related.toLogClose
  have eqMax : max ((1 - (1 - u)) / (1 - u)) ((1 + u) - 1) = logRoundStep u := by
    unfold logRoundStep
    have oneSubPos : (0 : Rat) < 1 - u := by grind
    have h1 : (1 - (1 - u)) / (1 - u) = u / (1 - u) := by congr 1; grind
    have h2 : (1 + u) - 1 = u := by grind
    rw [h1, h2]
    have uLe : u ≤ u / (1 - u) := by
      have mul1 : u * (1 - u) ≤ u := by
        have h := Rat.mul_le_mul_of_nonneg_left (show 1 - u ≤ 1 by grind) uNonneg
        rwa [Rat.mul_one] at h
      have invPos := Rat.inv_pos.mpr oneSubPos
      have h := Rat.mul_le_mul_of_nonneg_right mul1 (Rat.le_of_lt invPos)
      rw [Rat.mul_assoc, Rat.mul_inv_cancel (1 - u) (Rat.ne_of_gt oneSubPos),
        Rat.mul_one, ← Rat.div_def] at h
      exact h
    show (if u / (1 - u) ≤ u then u else u / (1 - u)) = u / (1 - u)
    split
    · grind
    · rfl
  rwa [eqMax] at logC

/-- Soundness of scale-invariant `LogClose` `.realMul` (`score` chain):
converts relative rounding `RatioClose (1 - u) (1 + u)` into
`LogClose (logRoundStep u)` via `ratioClose_symm_toLogClose`, requiring ZERO
magnitude bound on `idealA` or `idealB`. -/
@[trust_claim] theorem synthesizeOp_realMul_log_sound {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {cfg : SynthesisConfig}
    {domain : Domain} {kind : NonnegDomain domain}
    {rA dA rB dB : Rat} {measure : Measure source}
    {idealA idealB : Ω → (Ty.real domain).denote Carrier.Base.base}
    {idealProd : Ω → (Ty.real domain).denote Carrier.Base.base}
    {obsA obsB obsOut : Ω → Outcome ProfileSemantics.RealWords}
    (uLtOne : (cfg.ops.binary .mul).relError cfg.ops.format < 1)
    (prodEq : ∀ ω, (idealProd ω).val = Dedekind.mul (idealA ω).val (idealB ω).val)
    (cA : ApproxCoupled profile (.bounded (.log kind rA)) dA measure idealA obsA)
    (cB : ApproxCoupled profile (.bounded (.log kind rB)) dB measure idealB obsB)
    (mulLaw : ∀ ω wA wB a b,
      obsA ω = .held wA → obsB ω = .held wB →
      wA.meaning = .finite a → wB.meaning = .finite b →
      ∃ wOut qOut, obsOut ω = .held wOut ∧ wOut.meaning = .finite qOut ∧
        Domain.HoldsRat domain qOut = true ∧
        RatioClose (1 - (cfg.ops.binary .mul).relError cfg.ops.format)
          (1 + (cfg.ops.binary .mul).relError cfg.ops.format)
          (selection.ofRat qOut) (Dedekind.mul (selection.ofRat a) (selection.ofRat b))) :
    ApproxCoupled profile
      (.bounded (.log kind (rA + rB + logRoundStep ((cfg.ops.binary .mul).relError cfg.ops.format))))
      (dA + dB) measure idealProd obsOut := by
  obtain ⟨hdA, badA, mBadA, massA, goodA⟩ := cA
  obtain ⟨hdB, badB, mBadB, massB, goodB⟩ := cB
  refine ⟨Rat.add_nonneg hdA hdB, Set.union badA badB, source.union mBadA mBadB, ?_,
    fun ω notBad => ?_⟩
  · rw [ofRat_add]
    have hA : le zero (selection.ofRat dA) := by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr hdA
    have hB : le zero (selection.ofRat dB) := by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr hdB
    rw [ENNReal.ofReal_add hA hB]
    exact ENNReal.le_trans (measure.union_le badA badB) (ENNReal.add_le_add massA massB)
  · obtain ⟨wA, eqA, relA⟩ := goodA ω (fun h => notBad (Or.inl h))
    obtain ⟨wB, eqB, relB⟩ := goodB ω (fun h => notBad (Or.inr h))
    cases relA with
    | log repA _ closeA =>
        cases relB with
        | log repB _ closeB =>
            obtain ⟨wOut, qOut, eqOut, repOut, holdsOut, roundRatio⟩ :=
              mulLaw ω wA wB _ _ eqA eqB repA repB
            have roundLog := ratioClose_symm_toLogClose
              (OpErrorModel.relError_nonneg cfg.ops.format (cfg.ops.binary .mul)) uLtOne roundRatio
            have total := roundLog.trans (closeA.mul closeB)
            rw [← prodEq ω] at total
            have commEq : logRoundStep ((cfg.ops.binary .mul).relError cfg.ops.format) + (rA + rB) =
                rA + rB + logRoundStep ((cfg.ops.binary .mul).relError cfg.ops.format) := by grind
            rw [commEq] at total
            exact ⟨wOut, eqOut, BoundedValueRel.log repOut holdsOut total⟩

/-- Soundness of evidence-floor-free `LogClose` `.realDiv` (`normalize`):
converts relative rounding `RatioClose (1 - u) (1 + u)` into
`LogClose (logRoundStep u)`, requiring ONLY `0 < idealB` and ZERO evidence floor. -/
@[trust_claim] theorem synthesizeOp_realDiv_log_sound {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {cfg : SynthesisConfig}
    {domain : Domain} {kind : NonnegDomain domain}
    {rA dA rB dB : Rat} {measure : Measure source}
    {idealA idealB idealQuot : Ω → (Ty.real domain).denote Carrier.Base.base}
    {obsA obsB obsOut : Ω → Outcome ProfileSemantics.RealWords}
    (uLtOne : (cfg.ops.binary .div).relError cfg.ops.format < 1)
    (quotEq : ∀ ω, (idealQuot ω).val = Dedekind.div (idealA ω).val (idealB ω).val)
    (positiveDenom : ∀ ω, lt zero (idealB ω).val)
    (cA : ApproxCoupled profile (.bounded (.log kind rA)) dA measure idealA obsA)
    (cB : ApproxCoupled profile (.bounded (.log kind rB)) dB measure idealB obsB)
    (divLaw : ∀ ω wA wB a b,
      obsA ω = .held wA → obsB ω = .held wB →
      wA.meaning = .finite a → wB.meaning = .finite b →
      ∃ wOut qOut, obsOut ω = .held wOut ∧ wOut.meaning = .finite qOut ∧
        Domain.HoldsRat domain qOut = true ∧
        RatioClose (1 - (cfg.ops.binary .div).relError cfg.ops.format)
          (1 + (cfg.ops.binary .div).relError cfg.ops.format)
          (selection.ofRat qOut) (Dedekind.div (selection.ofRat a) (selection.ofRat b))) :
    ApproxCoupled profile
      (.bounded (.log kind (rA + rB + logRoundStep ((cfg.ops.binary .div).relError cfg.ops.format))))
      (dA + dB) measure idealQuot obsOut := by
  obtain ⟨hdA, badA, mBadA, massA, goodA⟩ := cA
  obtain ⟨hdB, badB, mBadB, massB, goodB⟩ := cB
  refine ⟨Rat.add_nonneg hdA hdB, Set.union badA badB, source.union mBadA mBadB, ?_,
    fun ω notBad => ?_⟩
  · rw [ofRat_add]
    have hA : le zero (selection.ofRat dA) := by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr hdA
    have hB : le zero (selection.ofRat dB) := by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr hdB
    rw [ENNReal.ofReal_add hA hB]
    exact ENNReal.le_trans (measure.union_le badA badB) (ENNReal.add_le_add massA massB)
  · obtain ⟨wA, eqA, relA⟩ := goodA ω (fun h => notBad (Or.inl h))
    obtain ⟨wB, eqB, relB⟩ := goodB ω (fun h => notBad (Or.inr h))
    cases relA with
    | log repA _ closeA =>
        cases relB with
        | log repB _ closeB =>
            obtain ⟨wOut, qOut, eqOut, repOut, holdsOut, roundRatio⟩ :=
              divLaw ω wA wB _ _ eqA eqB repA repB
            have roundLog := ratioClose_symm_toLogClose
              (OpErrorModel.relError_nonneg cfg.ops.format (cfg.ops.binary .div)) uLtOne roundRatio
            have total := roundLog.trans (closeA.div closeB (positiveDenom ω))
            rw [← quotEq ω] at total
            have commEq : logRoundStep ((cfg.ops.binary .div).relError cfg.ops.format) + (rA + rB) =
                rA + rB + logRoundStep ((cfg.ops.binary .div).relError cfg.ops.format) := by grind
            rw [commEq] at total
            exact ⟨wOut, eqOut, BoundedValueRel.log repOut holdsOut total⟩

/-- Soundness of `.realTanh` synthesis (`unaryLipschitzErr cfg .tanh 1 1 epsX`)
connecting `ChoirPass` directly to Wave 2's `realTanh_lipschitz_one` and `OpUnaryRoundLaw`. -/
@[trust_claim] theorem synthesizeOp_realTanh_sound {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {cfg : SynthesisConfig}
    {epsX dX : Rat} {measure : Measure source}
    {idealX : Ω → (Ty.real .all).denote Carrier.Base.base}
    {obsX obsOut : Ω → Outcome ProfileSemantics.RealWords}
    (oneLtOv : (1 : Rat) < cfg.ops.format.overflowThreshold)
    (cX : ApproxCoupled profile (.bounded (.real .all epsX)) dX measure idealX obsX)
    (tanhLaw : ∀ ω wX qX,
      obsX ω = .held wX → wX.meaning = .finite qX →
      ∃ wOut qOut, obsOut ω = .held wOut ∧ wOut.meaning = .finite qOut ∧
        OpUnaryRoundLaw cfg.ops .tanh (realTanh (selection.ofRat qX)) qOut) :
    ApproxCoupled profile
      (.bounded (.real .all (unaryLipschitzErr cfg .tanh 1 1 epsX)))
      dX measure
      (fun ω => ⟨realTanh (idealX ω).val, trivial⟩)
      obsOut := by
  obtain ⟨hd, bad, mBad, mass, good⟩ := cX
  refine ⟨hd, bad, mBad, mass, fun ω notBad => ?_⟩
  obtain ⟨wX, eqX, relX⟩ := good ω notBad
  have ⟨qX, repX, closeX⟩ : ∃ qX, wX.meaning = .finite qX ∧ RealClose epsX (selection.ofRat qX) (idealX ω).val := by
    cases relX with
    | real rep _ cl => exact ⟨_, rep, cl⟩
  obtain ⟨wOut, qOut, eqOut, repOut, law⟩ := tanhLaw ω wX qX eqX repX
  have lipClose : RealClose epsX (realTanh (selection.ofRat qX)) (realTanh (idealX ω).val) :=
    ⟨closeX.1, le_trans (realTanh_lipschitz_one _ _) closeX.2⟩
  have absLeOne : le (Probability.Analysis.Real.abs (realTanh (selection.ofRat qX)))
      (selection.ofRat 1) := by
    rw [ofRat_one]
    exact le_of_lt (realTanh_abs_lt_one _)
  have noOv : lt (Probability.Analysis.Real.abs (realTanh (selection.ofRat qX)))
      (selection.ofRat cfg.ops.format.overflowThreshold) :=
    lt_of_le_of_lt absLeOne ((ofRat_lt_iff _ _).mpr oneLtOv)
  have roundClose := law.toRealClose noOv (by decide) absLeOne
  have total := roundClose.trans lipClose
  have errEq : ((cfg.ops.unary .tanh).relError cfg.ops.format * 1 +
      (cfg.ops.unary .tanh).absError cfg.ops.format) + epsX =
      unaryLipschitzErr cfg .tanh 1 1 epsX := by
    unfold unaryLipschitzErr; grind
  rw [errEq] at total
  exact ⟨wOut, eqOut, BoundedValueRel.real repOut rfl total⟩

/-- Soundness of `.dotGeneral` synthesis (`dotGeneralError cfg.ops depth k ...`)
on 2D matrix contraction `[m, k] × [k, n] -> [m, n]`: connects `ChoirPass`
directly to Wave 2's `O(1)`-size `matmul_valueRel` and `ErrorBudget.uniformTensor`. -/
@[trust_claim] theorem synthesizeOp_dotGeneral_sound {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} {cfg : SynthesisConfig}
    {m k n depth : Nat} {mA epsA dA mB epsB dB : Rat} {measure : Measure source}
    {idealA : Ω → (Ty.tensor [m, k] (.real .all)).denote Carrier.Base.base}
    {idealB : Ω → (Ty.tensor [k, n] (.real .all)).denote Carrier.Base.base}
    {obsA : Ω → Outcome (ProfileSemantics.ProfileValue profile (.tensor [m, k] (.real .all)))}
    {obsB : Ω → Outcome (ProfileSemantics.ProfileValue profile (.tensor [k, n] (.real .all)))}
    {obsOut : Ω → Outcome (ProfileSemantics.ProfileValue profile (.tensor [m, n] (.real .all)))}
    (epsANonneg : 0 ≤ epsA) (epsBNonneg : 0 ≤ epsB)
    (small : (depth : Rat) * (cfg.ops.binary .add).relError cfg.ops.format < 1)
    (noProdOv : (epsA + mA) * (epsB + mB) < cfg.ops.format.overflowThreshold)
    (boundA : ∀ ω, TensorInfBound [m, k] mA (fun i => (idealA ω i).val))
    (boundB : ∀ ω, TensorInfBound [k, n] mB (fun i => (idealB ω i).val))
    (cA : ApproxCoupled profile (.bounded (.uniformTensor [m, k] (.real .all epsA)))
      dA measure idealA obsA)
    (cB : ApproxCoupled profile (.bounded (.uniformTensor [k, n] (.real .all epsB)))
      dB measure idealB obsB)
    (dotExec : ∀ ω tA tB (aHat : Shape.Index [m, k] → DomainReal)
      (bHat : Shape.Index [k, n] → DomainReal),
      obsA ω = .held tA → obsB ω = .held tB →
      (∀ i, ∃ q, (tA i).meaning = .finite q ∧ aHat i = selection.ofRat q) →
      (∀ i, ∃ q, (tB i).meaning = .finite q ∧ bHat i = selection.ofRat q) →
      ∃ (tOut : ProfileSemantics.ProfileValue profile (.tensor [m, n] (.real .all)))
        (decodedOut : Shape.Index [m, n] → Rat), obsOut ω = .held tOut ∧
        (∀ i, (tOut i).meaning = .finite (decodedOut i)) ∧
        DotGeneralExecution cfg.ops depth (B := []) (L := [m]) (R := [n]) (C := [k])
          (fun _ i c => aHat (i.1, (c.1, ())))
          (fun _ c j => bHat (c.1, (j.1, ())))
          (fun _ i j => selection.ofRat (decodedOut (i.1, (j.1, ()))))) :
    ApproxCoupled profile
      (.bounded (.uniformTensor [m, n]
        (.real .all (dotGeneralError cfg.ops depth k mA mB epsA epsB))))
      (dA + dB) measure
      (fun ω idx => ⟨matmulIdeal (fun i => (idealA ω i).val) (fun i => (idealB ω i).val) idx, trivial⟩)
      obsOut := by
  obtain ⟨hdA, badA, mBadA, massA, goodA⟩ := cA
  obtain ⟨hdB, badB, mBadB, massB, goodB⟩ := cB
  refine ⟨Rat.add_nonneg hdA hdB, Set.union badA badB, source.union mBadA mBadB, ?_,
    fun ω notBad => ?_⟩
  · rw [ofRat_add]
    have hA : le zero (selection.ofRat dA) := by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr hdA
    have hB : le zero (selection.ofRat dB) := by rw [← ofRat_zero]; exact (ofRat_le_iff _ _).mpr hdB
    rw [ENNReal.ofReal_add hA hB]
    exact ENNReal.le_trans (measure.union_le badA badB) (ENNReal.add_le_add massA massB)
  · obtain ⟨tA, eqA, relA⟩ := goodA ω (fun h => notBad (Or.inl h))
    obtain ⟨tB, eqB, relB⟩ := goodB ω (fun h => notBad (Or.inr h))
    have aDecoded : ∀ i, ∃ q, (tA i).meaning = .finite q ∧ RealClose epsA (selection.ofRat q) (idealA ω i).val := by
      intro i
      cases relA.uniformTensor_at i with
      | real rep _ close => exact ⟨_, rep, close⟩
    have bDecoded : ∀ i, ∃ q, (tB i).meaning = .finite q ∧ RealClose epsB (selection.ofRat q) (idealB ω i).val := by
      intro i
      cases relB.uniformTensor_at i with
      | real rep _ close => exact ⟨_, rep, close⟩
    let aHat : Shape.Index [m, k] → DomainReal :=
      fun i => selection.ofRat (Classical.choose (aDecoded i))
    let bHat : Shape.Index [k, n] → DomainReal :=
      fun i => selection.ofRat (Classical.choose (bDecoded i))
    have closeA : TensorInfClose [m, k] epsA aHat (fun i => (idealA ω i).val) :=
      ⟨epsANonneg, fun i => (Classical.choose_spec (aDecoded i)).2⟩
    have closeB : TensorInfClose [k, n] epsB bHat (fun i => (idealB ω i).val) :=
      ⟨epsBNonneg, fun i => (Classical.choose_spec (bDecoded i)).2⟩
    obtain ⟨tOut, decodedOut, eqOut, repOut, exec⟩ :=
      dotExec ω tA tB aHat bHat eqA eqB
        (fun i => ⟨Classical.choose (aDecoded i), (Classical.choose_spec (aDecoded i)).1, rfl⟩)
        (fun i => ⟨Classical.choose (bDecoded i), (Classical.choose_spec (bDecoded i)).1, rfl⟩)
    exact ⟨tOut, eqOut, matmul_valueRel profile repOut (boundA ω) (boundB ω) closeA closeB small noProdOv exec⟩

/-! ### Inductive Region Soundness (`OpStepSound` -> `synthesizeOps_sound`) -/

/-- A runtime SSA store mapping Choir de Bruijn levels to typed ideal/observed
random variables over `(Ω, source, measure)`. -/
structure RuntimeEnv (profile : Identity.ProfileKey) {Ω : Type} (source : Space Ω) where
  ideal : (lvl : Nat) → (ty : Ty) → Option (Ω → ty.denote Carrier.Base.base)
  observed : (lvl : Nat) → (ty : Ty) → Option (Ω → Outcome (ProfileSemantics.ProfileValue profile ty))

/-- Environment soundness invariant: every entry `(lvl, bound)` recorded in
`StaticEnv` is realized in `rtEnv` by an `(bound.toAccuracy, bound.delta)`-coupled
pair of ideal and observed random variables. -/
def EnvSound {profile : Identity.ProfileKey} {Ω : Type} {source : Space Ω}
    (measure : Measure source) (env : StaticEnv) (rtEnv : RuntimeEnv profile source) : Prop :=
  ∀ lvl entry, StaticEnv.findLevel env lvl = some entry →
    ∃ ideal obs,
      rtEnv.ideal lvl entry.ty = some ideal ∧
      rtEnv.observed lvl entry.ty = some obs ∧
      ApproxCoupled profile entry.toAccuracy entry.delta measure ideal obs

/-- Local soundness contract for executing a single `Choir.Dialect.Op` at level
`defined` in a sound environment: whenever `synthesizeOp` produces `entry`,
`rtEnv` realizes level `defined` at `(entry.toAccuracy, entry.delta)`. -/
def OpStepSound {profile : Identity.ProfileKey} {Ω : Type} {source : Space Ω}
    (cfg : SynthesisConfig) (measure : Measure source) (rtEnv : RuntimeEnv profile source)
    (env : StaticEnv) (defined : Nat) (op : Dialect.Op) : Prop :=
  ∀ entry, synthesizeOp cfg env defined op = some entry →
    ∃ ideal obs,
      rtEnv.ideal defined entry.ty = some ideal ∧
      rtEnv.observed defined entry.ty = some obs ∧
      ApproxCoupled profile entry.toAccuracy entry.delta measure ideal obs

/-- Normalize an optional region-argument `StaticBound` to carry type `argTy`. -/
def argStaticBound (argTy : Ty) (argBound : Option StaticBound) : StaticBound :=
  match argBound with
  | some b => { b with ty := argTy }
  | none => { ty := argTy, absBound := 0, mode := .exact, delta := 0 }

theorem argStaticBound_ty (argTy : Ty) (argBound : Option StaticBound) :
    (argStaticBound argTy argBound).ty = argTy := by
  cases argBound <;> rfl

/-- Typed `Accuracy argTy` induced by `argStaticBound`. -/
def argAccuracy (argTy : Ty) (argBound : Option StaticBound) : Accuracy argTy :=
  argStaticBound_ty argTy argBound ▸ (argStaticBound argTy argBound).toAccuracy

/-- Structural soundness across an SSA op list: if every op in `body` obeys
`OpStepSound` against the running synthesized environment, then `synthesizeOps`
preserves `EnvSound` across the entire block. -/
@[trust_claim] theorem synthesizeOps_sound {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} (cfg : SynthesisConfig) (measure : Measure source)
    (rtEnv : RuntimeEnv profile source) :
    ∀ (body : List Dialect.Op) (env finalEnv : StaticEnv) (defined : Nat),
      EnvSound measure env rtEnv →
      (∀ (prefixEnv : StaticEnv) (lvl : Nat) (op : Dialect.Op),
        op ∈ body → EnvSound measure prefixEnv rtEnv →
        OpStepSound cfg measure rtEnv prefixEnv lvl op) →
      synthesizeOps cfg env defined body = some finalEnv →
      EnvSound measure finalEnv rtEnv
  | [], env, finalEnv, _, hEnv, _, hSynth => by
      simp only [synthesizeOps, Option.some.injEq] at hSynth
      exact hSynth ▸ hEnv
  | op :: rest, env, finalEnv, defined, hEnv, hSteps, hSynth => by
      unfold synthesizeOps at hSynth
      cases hOp : synthesizeOp cfg env defined op with
      | none =>
          simp only [hOp] at hSynth
          exact nomatch hSynth
      | some entry =>
          simp only [hOp] at hSynth
          have hStep := hSteps env defined op (List.mem_cons_self ..) hEnv entry hOp
          have hNextEnv : EnvSound measure ((defined, entry) :: env) rtEnv := by
            intro lvl b hFind
            unfold StaticEnv.findLevel at hFind
            by_cases hEq : (defined == lvl) = true
            · simp only [hEq, ↓reduceIte, Option.some.injEq] at hFind
              have eqLvl : defined = lvl := beq_iff_eq.mp hEq
              subst eqLvl; subst hFind
              exact hStep
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hFind
              exact hEnv lvl b hFind
          exact synthesizeOps_sound cfg measure rtEnv rest ((defined, entry) :: env) finalEnv
            (defined + op.levels) hNextEnv
            (fun pEnv lvl o mem hp => hSteps pEnv lvl o (List.mem_cons_of_mem op mem) hp) hSynth

/-- Region soundness theorem: when the region's argument (if any) and every op
in `region.body` obey their local `OpStepSound` contracts, `synthesizeRegion`
certifies an `ApproxCoupled` guarantee for the yielded result level. -/
@[trust_claim] theorem synthesizeRegion_sound {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} (cfg : SynthesisConfig) (measure : Measure source)
    (rtEnv : RuntimeEnv profile source) (env : StaticEnv) (defined : Nat)
    (argBound : Option StaticBound) (region : Dialect.Region) (res : StaticBound)
    (hEnv : EnvSound measure env rtEnv)
    (hArg : ∀ argTy, region.argument = some argTy →
      ∃ ideal obs,
        rtEnv.ideal defined argTy = some ideal ∧
        rtEnv.observed defined argTy = some obs ∧
        ApproxCoupled profile (argAccuracy argTy argBound) (argStaticBound argTy argBound).delta
          measure ideal obs)
    (hSteps : ∀ (prefixEnv : StaticEnv) (lvl : Nat) (op : Dialect.Op),
      op ∈ region.body → EnvSound measure prefixEnv rtEnv →
      OpStepSound cfg measure rtEnv prefixEnv lvl op)
    (hSynth : synthesizeRegion cfg env defined argBound region = some res) :
    ∃ ideal obs,
      rtEnv.ideal region.result res.ty = some ideal ∧
      rtEnv.observed region.result res.ty = some obs ∧
      ApproxCoupled profile res.toAccuracy res.delta measure ideal obs := by
  cases region with
  | mk argument body resultLevel =>
      cases argument with
      | none =>
          simp only [synthesizeRegion] at hSynth
          cases hOps : synthesizeOps cfg env defined body with
          | none =>
              simp only [hOps] at hSynth
              exact nomatch hSynth
          | some finalEnv =>
              simp only [hOps] at hSynth
              have hFinal := synthesizeOps_sound cfg measure rtEnv body env finalEnv defined hEnv hSteps hOps
              exact hFinal resultLevel res hSynth
      | some argTy =>
          cases argBound with
          | none =>
              simp only [synthesizeRegion] at hSynth
              cases hOps : synthesizeOps cfg
                  ((defined, { ty := argTy, absBound := 0, mode := .exact, delta := 0 }) :: env)
                  (defined + 1) body with
              | none =>
                  simp only [hOps] at hSynth
                  exact nomatch hSynth
              | some finalEnv =>
                  simp only [hOps] at hSynth
                  have hEnv0 : EnvSound measure
                      ((defined, { ty := argTy, absBound := 0, mode := .exact, delta := 0 }) :: env) rtEnv := by
                    intro lvl b hf
                    unfold StaticEnv.findLevel at hf
                    by_cases hEq : (defined == lvl) = true
                    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hf
                      have eqLvl : defined = lvl := beq_iff_eq.mp hEq
                      subst eqLvl; subst hf
                      exact hArg argTy rfl
                    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hf
                      exact hEnv lvl b hf
                  have hFinal := synthesizeOps_sound cfg measure rtEnv body _ finalEnv _ hEnv0 hSteps hOps
                  exact hFinal resultLevel res hSynth
          | some ab =>
              simp only [synthesizeRegion] at hSynth
              cases hOps : synthesizeOps cfg ((defined, { ab with ty := argTy }) :: env)
                  (defined + 1) body with
              | none =>
                  simp only [hOps] at hSynth
                  exact nomatch hSynth
              | some finalEnv =>
                  simp only [hOps] at hSynth
                  have hEnv0 : EnvSound measure ((defined, { ab with ty := argTy }) :: env) rtEnv := by
                    intro lvl b hf
                    unfold StaticEnv.findLevel at hf
                    by_cases hEq : (defined == lvl) = true
                    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hf
                      have eqLvl : defined = lvl := beq_iff_eq.mp hEq
                      subst eqLvl; subst hf
                      exact hArg argTy rfl
                    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hf
                      exact hEnv lvl b hf
                  have hFinal := synthesizeOps_sound cfg measure rtEnv body _ finalEnv _ hEnv0 hSteps hOps
                  exact hFinal resultLevel res hSynth

/-- Module soundness theorem: a certified `synthesizeModule` run delivers an
`ApproxCoupled profile cert.accuracy cert.delta` guarantee for the module's
output level. -/
@[trust_claim] theorem synthesizeModule_sound {profile : Identity.ProfileKey}
    {Ω : Type} {source : Space Ω} (cfg : SynthesisConfig) (measure : Measure source)
    (rtEnv : RuntimeEnv profile source) (module : Dialect.Module)
    (inputBound : Option StaticBound) (cert : ModuleCertificate module.result)
    (hArg : ∀ argTy, module.entry.argument = some argTy →
      ∃ ideal obs,
        rtEnv.ideal 1 argTy = some ideal ∧
        rtEnv.observed 1 argTy = some obs ∧
        ApproxCoupled profile (argAccuracy argTy inputBound) (argStaticBound argTy inputBound).delta
          measure ideal obs)
    (hSteps : ∀ (prefixEnv : StaticEnv) (lvl : Nat) (op : Dialect.Op),
      op ∈ module.entry.body → EnvSound measure prefixEnv rtEnv →
      OpStepSound cfg measure rtEnv prefixEnv lvl op)
    (hSynth : synthesizeModule cfg module inputBound = some cert) :
    ∃ ideal obs,
      rtEnv.ideal module.entry.result module.result = some ideal ∧
      rtEnv.observed module.entry.result module.result = some obs ∧
      ApproxCoupled profile cert.accuracy cert.delta measure ideal obs := by
  cases module with
  | mk entry resultTy =>
      unfold synthesizeModule at hSynth
      dsimp only at hSynth hArg hSteps ⊢
      cases hReg : synthesizeRegion cfg [] 1 inputBound entry with
      | none =>
          simp only [hReg] at hSynth
          exact nomatch hSynth
      | some res =>
          simp only [hReg] at hSynth
          split at hSynth
          · rename_i hTy
            simp only [Option.some.injEq] at hSynth
            subst hSynth
            have hEmpty : EnvSound measure [] rtEnv := fun _ _ hf => nomatch hf
            obtain ⟨ideal, obs, hI, hO, hC⟩ :=
              synthesizeRegion_sound cfg measure rtEnv [] 1 inputBound entry res
                hEmpty hArg hSteps hReg
            subst hTy
            exact ⟨ideal, obs, hI, hO, hC⟩
          · exact nomatch hSynth

end RePPL.Execution.Error.ChoirPass
