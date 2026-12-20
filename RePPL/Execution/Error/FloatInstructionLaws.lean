module

public import RePPL.Execution.Error.InstructionLaws
public import Probability.Analysis.Real.Absolute
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.FloatInstructionLaws

open RePPL.Choir.Binary64
open Probability.Real.Construction.Dedekind

abbrev Real := selection.Carrier

def FiniteRoundingGuard (exact : Real) : Prop :=
  ∃ lower upper : Rat,
    Polar.FiniteValue lower ∧
      Polar.FiniteValue upper ∧
      le (selection.ofRat lower) exact ∧
      le exact (selection.ofRat upper)

/-- Format-parameterized finite-range guard: `exact` lies between two finite
values of `spec`. -/
def FloatRoundingGuard (spec : Format.FloatSpec) (exact : Real) : Prop :=
  ∃ lower upper : Rat,
    spec.FiniteValue lower ∧
      spec.FiniteValue upper ∧
      le (selection.ofRat lower) exact ∧
      le exact (selection.ofRat upper)

/-- Format-parameterized finite nearest-rounding law. -/
def RoundFinite (spec : Format.FloatSpec) (exact : Real) (rounded : Rat) : Prop :=
  FloatRoundingGuard spec exact ∧ spec.Nearest exact rounded

theorem FloatRoundingGuard.abs_le_maxFinite {spec : Format.FloatSpec} {exact : Real}
    (guard : FloatRoundingGuard spec exact) :
    le (Probability.Analysis.Real.abs exact) (selection.ofRat spec.maxFinite) := by
  obtain ⟨lower, upper, lowerFin, upperFin, lowerLe, upperGe⟩ := guard
  apply Probability.Analysis.Real.abs_le.mpr
  have lowerAbs := Format.FloatSpec.finite_abs_le_maxFinite lowerFin
  have upperAbs := Format.FloatSpec.finite_abs_le_maxFinite upperFin
  have negLowerLe : -spec.maxFinite ≤ lower := by
    by_cases h : 0 ≤ lower
    · have pos := spec.maxFinite_pos; grind
    · have nonneg : 0 ≤ -lower := by grind
      rw [← Rat.abs_neg, Rat.abs_of_nonneg nonneg] at lowerAbs
      grind
  have upperLeMax : upper ≤ spec.maxFinite := by
    by_cases h : 0 ≤ upper
    · rwa [Rat.abs_of_nonneg h] at upperAbs
    · have pos := spec.maxFinite_pos; grind
  constructor
  · rw [← ofRat_neg]
    exact le_trans ((ofRat_le_iff _ _).mpr negLowerLe) lowerLe
  · exact le_trans upperGe ((ofRat_le_iff _ _).mpr upperLeMax)

theorem RoundFinite.of_exact {spec : Format.FloatSpec} {value : Rat}
    (finite : spec.FiniteValue value) : RoundFinite spec (selection.ofRat value) value :=
  ⟨⟨value, value, finite, finite, le_refl _, le_refl _⟩, Format.FloatSpec.nearest_self finite⟩

@[trust_claim] theorem RoundFinite.exact {spec : Format.FloatSpec} {value rounded : Rat}
    (law : RoundFinite spec (selection.ofRat value) rounded) (finite : spec.FiniteValue value) :
    rounded = value :=
  law.2.exact finite

theorem RoundFinite.enclosure {spec : Format.FloatSpec} {exact : Real} {rounded : Rat}
    (law : RoundFinite spec exact rounded) {lower upper : Rat}
    (lowerFinite : spec.FiniteValue lower) (upperFinite : spec.FiniteValue upper)
    (lowerBound : le (selection.ofRat lower) exact) (upperBound : le exact (selection.ofRat upper)) :
    lower ≤ rounded ∧ rounded ≤ upper :=
  ⟨(ofRat_le_iff _ _).mp (law.2.lower lowerFinite lowerBound),
    (ofRat_le_iff _ _).mp (law.2.upper upperFinite upperBound)⟩

@[trust_claim] theorem RoundFinite.withinULP {spec : Format.FloatSpec} {exact : Real}
    {rounded : Rat} (law : RoundFinite spec exact rounded) :
    spec.WithinULP (1 / 2) exact rounded :=
  Format.FloatSpec.WithinULP.of_nearest law.2 law.1.abs_le_maxFinite

/-- Binary floating-point operations covered by `OpULPSpec`. -/
inductive FloatBinaryOp where
  | add
  | sub
  | mul
  | div
  deriving DecidableEq, Repr

/-- Unary floating-point operations covered by `OpULPSpec`. -/
inductive FloatUnaryOp where
  | sqrt
  | exp
  | log
  | log1p
  | sin
  | cos
  | atan
  | tanh
  | normalCdf
  deriving DecidableEq, Repr

/-- Per-operation accuracy contract: either a `k`-ULP bound under the format's
`FloatSpec` (including `0.5`-ULP `coremath` and `k`-ULP GPU intrinsics) or an
explicit `(delta, eta)` relative/subnormal error pair. -/
inductive OpErrorModel where
  | ulp (bound : Rat) (nonneg : 0 ≤ bound)
  | relAbs (rel abs : Rat) (rel_nonneg : 0 ≤ rel) (abs_nonneg : 0 ≤ abs)

namespace OpErrorModel

/-- Correct nearest rounding (`0.5` ULP). -/
def halfUlp : OpErrorModel := .ulp (1 / 2) (by decide +kernel)

/-- Relative error coefficient `delta` induced by `model` under `spec`. -/
def relError (spec : Format.FloatSpec) : OpErrorModel → Rat
  | .ulp bound _ => bound * spec.machineEpsilon
  | .relAbs rel _ _ _ => rel

/-- Additive subnormal/underflow floor `eta` induced by `model` under `spec`. -/
def absError (spec : Format.FloatSpec) : OpErrorModel → Rat
  | .ulp bound _ => spec.underflowFloor bound
  | .relAbs _ abs _ _ => abs

theorem relError_nonneg (spec : Format.FloatSpec) (model : OpErrorModel) :
    0 ≤ model.relError spec := by
  cases model with
  | ulp bound nonneg => exact Rat.mul_nonneg nonneg (Rat.le_of_lt spec.machineEpsilon_pos)
  | relAbs _ _ relNonneg _ => exact relNonneg

theorem absError_nonneg (spec : Format.FloatSpec) (model : OpErrorModel) :
    0 ≤ model.absError spec := by
  cases model with
  | ulp bound nonneg => exact spec.underflowFloor_nonneg nonneg
  | relAbs _ _ _ absNonneg => exact absNonneg

/-- Exact semantic meaning of `model` for a finite output `rounded` approximating `exact`. -/
def Holds (spec : Format.FloatSpec) (model : OpErrorModel) (exact : Real) (rounded : Rat) : Prop :=
  match model with
  | .ulp bound _ => spec.WithinULP bound exact rounded
  | .relAbs rel abs _ _ =>
      spec.FiniteValue rounded ∧
        le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
          (add (mul (selection.ofRat rel) (Probability.Analysis.Real.abs exact))
            (selection.ofRat abs))

@[trust_claim] theorem Holds.of_nearest {spec : Format.FloatSpec} {exact : Real} {rounded : Rat}
    (nearest : spec.Nearest exact rounded)
    (bounded : le (Probability.Analysis.Real.abs exact) (selection.ofRat spec.maxFinite)) :
    halfUlp.Holds spec exact rounded :=
  Format.FloatSpec.WithinULP.of_nearest nearest bounded

@[trust_claim] theorem Holds.of_roundFinite {spec : Format.FloatSpec} {exact : Real} {rounded : Rat}
    (law : RoundFinite spec exact rounded) : halfUlp.Holds spec exact rounded :=
  law.withinULP

@[trust_claim] theorem Holds.relAbs_bound {spec : Format.FloatSpec} {model : OpErrorModel}
    {exact : Real} {rounded : Rat} (holds : model.Holds spec exact rounded)
    (noOverflow : lt (Probability.Analysis.Real.abs exact)
      (selection.ofRat spec.overflowThreshold)) :
    le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
      (add (mul (selection.ofRat (model.relError spec))
          (Probability.Analysis.Real.abs exact))
        (selection.ofRat (model.absError spec))) := by
  cases model with
  | ulp bound _ => exact Format.FloatSpec.WithinULP.relAbs_bound holds noOverflow
  | relAbs _ _ _ _ => exact holds.2

@[trust_claim] theorem Holds.normal_rel_bound {spec : Format.FloatSpec} {bound : Rat}
    {nonneg : 0 ≤ bound} {exact : Real} {rounded : Rat}
    (holds : (OpErrorModel.ulp bound nonneg).Holds spec exact rounded)
    (normal : le (selection.ofRat spec.minNormal) (Probability.Analysis.Real.abs exact))
    (noOverflow : lt (Probability.Analysis.Real.abs exact)
      (selection.ofRat spec.overflowThreshold)) :
    le (Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact))
      (mul (selection.ofRat (bound * spec.machineEpsilon))
        (Probability.Analysis.Real.abs exact)) :=
  Format.FloatSpec.WithinULP.normal_rel_bound holds normal noOverflow

end OpErrorModel

/-- Complete floating-point operation accuracy specification for a backend/profile:
a radix-2 `FloatSpec` paired with per-operation error models for binary and unary
operations (`0.5`-ULP `coremath` as well as `k`-ULP GPU intrinsics). -/
structure OpULPSpec where
  format : Format.FloatSpec
  binary : FloatBinaryOp → OpErrorModel
  unary : FloatUnaryOp → OpErrorModel

namespace OpULPSpec

/-- Correctly rounded (`0.5`-ULP) contract for every operation in `spec` (e.g. `coremath`). -/
def coremath (spec : Format.FloatSpec) : OpULPSpec where
  format := spec
  binary := fun _ => OpErrorModel.halfUlp
  unary := fun _ => OpErrorModel.halfUlp

def coremath64 : OpULPSpec := coremath Format.FloatSpec.binary64

def coremath32 : OpULPSpec := coremath Format.FloatSpec.binary32

/-- Representative GPU binary32 intrinsic contract (`flushPermitted`, `0.5`-ULP
arithmetic, `2`-ULP `div`/`sqrt`/`exp`/`log`/`sin`/`cos`, `3`-ULP
`log1p`/`atan`/`tanh`/`normalCdf`). -/
def gpuF32 : OpULPSpec where
  format := Format.FloatSpec.binary32Flush
  binary
    | .add | .sub | .mul => OpErrorModel.halfUlp
    | .div => .ulp 2 (by decide)
  unary
    | .sqrt | .exp | .log | .sin | .cos => .ulp 2 (by decide)
    | .log1p | .atan | .tanh | .normalCdf => .ulp 3 (by decide)

def gpuF16 : OpULPSpec := { gpuF32 with format := Format.FloatSpec.binary16Flush }

def gpuTF32 : OpULPSpec := { gpuF32 with format := Format.FloatSpec.tf32Flush }

end OpULPSpec

/-- Operation-indexed binary rounding law under `ops`. -/
def OpBinaryRoundLaw (ops : OpULPSpec) (op : FloatBinaryOp) (exactResult : Real)
    (rounded : Rat) : Prop :=
  (ops.binary op).Holds ops.format exactResult rounded

/-- Operation-indexed unary rounding law under `ops`. -/
def OpUnaryRoundLaw (ops : OpULPSpec) (op : FloatUnaryOp) (exactResult : Real)
    (rounded : Rat) : Prop :=
  (ops.unary op).Holds ops.format exactResult rounded

def EvenTie (exact : Real) (rounded : Rat) (bits : UInt64) : Prop :=
  ∀ (otherBits : UInt64) (other : Rat),
    Word.meaning otherBits = .finite other →
      other ≠ rounded →
      Probability.Analysis.Real.abs (sub (selection.ofRat other) exact) =
        Probability.Analysis.Real.abs (sub (selection.ofRat rounded) exact) →
      bits.toNat % 2 = 0

def Round64Finite (exact : Real) (bits : UInt64) : Prop :=
  FiniteRoundingGuard exact ∧
    ∃ rounded : Rat,
      Word.meaning bits = .finite rounded ∧ Polar.Nearest exact rounded ∧ EvenTie exact rounded bits

theorem nearest_self {value : Rat} (finite : Polar.FiniteValue value) :
    Polar.Nearest (selection.ofRat value) value := by
  refine ⟨finite, ?_⟩
  intro candidate _
  rw [sub_self, Probability.Analysis.Real.abs_zero]
  exact Probability.Analysis.Real.abs_nonnegative _

theorem evenTie_self (value : Rat) (bits : UInt64) :
    EvenTie (selection.ofRat value) value bits := by
  intro otherBits other _ different distance
  have zero : Probability.Analysis.Real.abs (sub (selection.ofRat other) (selection.ofRat value)) =
      zero := by simpa only [sub_self, Probability.Analysis.Real.abs_zero] using distance
  have equal := congrArg (fun difference => add difference (selection.ofRat value))
    (Probability.Analysis.Real.abs_eq_zero_iff.mp zero)
  rw [sub_add_cancel, zero_add] at equal
  exact False.elim (different (ofRat_injective equal))

theorem Round64Finite.of_exact {bits : UInt64} {value : Rat}
    (decoded : Word.meaning bits = .finite value) : Round64Finite (selection.ofRat value) bits := by
  have finite := Word.finite_value decoded
  exact ⟨⟨value, value, finite, finite, le_refl _, le_refl _⟩, value, decoded, nearest_self finite,
    evenTie_self value bits⟩

@[trust_claim] theorem Round64Finite.exact {bits : UInt64} {value : Rat}
    (law : Round64Finite (selection.ofRat value) bits) (finite : Polar.FiniteValue value) :
    Word.meaning bits = .finite value := by
  obtain ⟨_, rounded, decoded, nearest, _⟩ := law
  rw [nearest.exact finite] at decoded
  exact decoded

theorem Round64Finite.enclosure {bits : UInt64} {exact : Real} (law : Round64Finite exact bits)
    {lower upper : Rat} (lowerFinite : Polar.FiniteValue lower)
    (upperFinite : Polar.FiniteValue upper) (lowerBound : le (selection.ofRat lower) exact)
    (upperBound : le exact (selection.ofRat upper)) :
    ∃ rounded : Rat, Word.meaning bits = .finite rounded ∧ lower ≤ rounded ∧ rounded ≤ upper := by
  obtain ⟨_, rounded, decoded, nearest, _⟩ := law
  exact ⟨rounded, decoded, (ofRat_le_iff _ _).mp (nearest.lower lowerFinite lowerBound),
    (ofRat_le_iff _ _).mp (nearest.upper upperFinite upperBound)⟩

def LiteralDecodeLaw (literal : Rat) (bits : UInt64) : Prop :=
  Round64Finite (selection.ofRat literal) bits

theorem LiteralDecodeLaw.exact {literal : Rat} {bits : UInt64} (law : LiteralDecodeLaw literal bits)
    (finite : Polar.FiniteValue literal) : Word.meaning bits = .finite literal :=
  Round64Finite.exact law finite

inductive F64Binary where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

def F64Binary.exact : F64Binary → Rat → Rat → Rat
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

def F64Binary.negativeZero (operation : F64Binary) (leftValue rightValue : Rat)
    (left right : UInt64) : Prop :=
  match operation with
  | .mul => ¬ (Word.negative left ↔ Word.negative right)
  | .add =>
      leftValue + rightValue < 0 ∨
        (leftValue + rightValue = 0 ∧ Word.negative left ∧ Word.negative right)
  | .sub =>
      leftValue - rightValue < 0 ∨
        (leftValue - rightValue = 0 ∧ Word.negative left ∧ ¬ Word.negative right)

def ZeroSignLaw (operation : F64Binary) (leftValue rightValue : Rat) (left right output : UInt64) :
    Prop :=
  Word.meaning output = .finite 0 →
    (Word.negative output ↔ operation.negativeZero leftValue rightValue left right)

theorem ZeroSignLaw.of_nonzero {operation : F64Binary} {a b value : Rat}
    {left right output : UInt64} (decoded : Word.meaning output = .finite value)
    (nonzero : value ≠ 0) : ZeroSignLaw operation a b left right output := by
  intro zero
  exact False.elim (nonzero (Polar.Value.finite.inj (decoded.symm.trans zero)))

def StrictF64Law (operation : F64Binary) (left right output : UInt64) : Prop :=
  ∃ leftValue rightValue : Rat,
    Word.meaning left = .finite leftValue ∧
      Word.meaning right = .finite rightValue ∧
      Round64Finite (selection.ofRat (operation.exact leftValue rightValue)) output ∧
      ZeroSignLaw operation leftValue rightValue left right output

theorem StrictF64Law.of_exact {operation : F64Binary} {left right output : UInt64} {a b : Rat}
    (leftDecoded : Word.meaning left = .finite a) (rightDecoded : Word.meaning right = .finite b)
    (outputDecoded : Word.meaning output = .finite (operation.exact a b))
    (sign : ZeroSignLaw operation a b left right output) :
    StrictF64Law operation left right output :=
  ⟨a, b, leftDecoded, rightDecoded, Round64Finite.of_exact outputDecoded, sign⟩

@[trust_claim] theorem StrictF64Law.exact {operation : F64Binary} {left right output : UInt64}
    (law : StrictF64Law operation left right output) {leftValue rightValue : Rat}
    (leftDecoded : Word.meaning left = .finite leftValue)
    (rightDecoded : Word.meaning right = .finite rightValue)
    (finite : Polar.FiniteValue (operation.exact leftValue rightValue)) :
    Word.meaning output = .finite (operation.exact leftValue rightValue) := by
  obtain ⟨a, b, leftRead, rightRead, rounding, _⟩ := law
  have leftSame := Polar.Value.finite.inj (leftRead.symm.trans leftDecoded)
  have rightSame := Polar.Value.finite.inj (rightRead.symm.trans rightDecoded)
  subst a
  subst b
  exact rounding.exact finite

theorem StrictF64Law.enclosure {operation : F64Binary} {left right output : UInt64}
    (law : StrictF64Law operation left right output) {leftValue rightValue : Rat}
    (leftDecoded : Word.meaning left = .finite leftValue)
    (rightDecoded : Word.meaning right = .finite rightValue) {lower upper : Rat}
    (lowerFinite : Polar.FiniteValue lower) (upperFinite : Polar.FiniteValue upper)
    (lowerBound : lower ≤ operation.exact leftValue rightValue)
    (upperBound : operation.exact leftValue rightValue ≤ upper) :
    ∃ rounded : Rat, Word.meaning output = .finite rounded ∧ lower ≤ rounded ∧ rounded ≤ upper := by
  obtain ⟨a, b, leftRead, rightRead, rounding, _⟩ := law
  have leftSame := Polar.Value.finite.inj (leftRead.symm.trans leftDecoded)
  have rightSame := Polar.Value.finite.inj (rightRead.symm.trans rightDecoded)
  subst a
  subst b
  exact rounding.enclosure lowerFinite upperFinite ((ofRat_le_iff _ _).mpr lowerBound)
    ((ofRat_le_iff _ _).mpr upperBound)

inductive Comparison where
  | less
  | lessEqual
  | equal
  deriving DecidableEq, Repr

def Comparison.holds : Comparison → Rat → Rat → Prop
  | .less => (· < ·)
  | .lessEqual => (· ≤ ·)
  | .equal => (· = ·)

instance (comparison : Comparison) (left right : Rat) :
    Decidable (comparison.holds left right) := by
  cases comparison <;> unfold Comparison.holds <;> infer_instance

def F64CompareLaw (comparison : Comparison) (left right : UInt64) (output : Bool) : Prop :=
  ∃ a b : Rat,
    Word.meaning left = .finite a ∧
      Word.meaning right = .finite b ∧
      output = decide (comparison.holds a b)

theorem F64CompareLaw.correct {comparison : Comparison} {left right : UInt64} {output : Bool}
    (law : F64CompareLaw comparison left right output) {a b : Rat}
    (leftDecoded : Word.meaning left = .finite a) (rightDecoded : Word.meaning right = .finite b) :
    output = true ↔ comparison.holds a b := by
  obtain ⟨first, second, leftRead, rightRead, decision⟩ := law
  have firstSame := Polar.Value.finite.inj (leftRead.symm.trans leftDecoded)
  have secondSame := Polar.Value.finite.inj (rightRead.symm.trans rightDecoded)
  subst first
  subst second
  rw [decision]
  exact decide_eq_true_iff

def UniformDecodeLaw {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    (event : Primitive.PrimitiveEvent key) (bits : UInt64) : Prop :=
  Word.meaning bits = .finite ((Word.uniformCount event.word : Rat) / 2 ^ 53)

@[trust_claim] theorem uniform_of_local_laws {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} (event : Primitive.PrimitiveEvent key)
    {converted scale output : UInt64}
    (conversion : LiteralDecodeLaw (Word.uniformCount event.word : Rat) converted)
    (scaleLiteral : LiteralDecodeLaw (Polar.power (-53)) scale)
    (multiply : StrictF64Law .mul converted scale output) : UniformDecodeLaw event output := by
  have countFinite : Polar.FiniteValue (Word.uniformCount event.word : Rat) := by
    dsimp only [Polar.FiniteValue, Format.FloatSpec.FiniteValue, Format.FloatSpec.binary64]
    refine ⟨Word.uniformCount event.word, 0, ?_, by decide, by decide, ?_⟩
    · simpa only [Int.natAbs_natCast] using Word.uniformCount_lt event.word
    · simp [Format.power, Rat.intCast_natCast]
  have convertedRead := conversion.exact countFinite
  have scaleRead := scaleLiteral.exact (Polar.finite_power (-53) (by decide) (by decide))
  have form : (Word.uniformCount event.word : Rat) * Polar.power (-53) =
      (Word.uniformCount event.word : Rat) / 2 ^ 53 := by simp [Format.power, Rat.div_def]
  have finite : Polar.FiniteValue
      (F64Binary.mul.exact (Word.uniformCount event.word) (Polar.power (-53))) := by
    change Polar.FiniteValue ((Word.uniformCount event.word : Rat) * Polar.power (-53))
    rw [form]
    exact (Polar.grid_finite ⟨Word.uniformCount event.word, Word.uniformCount_lt event.word, rfl⟩).1
  have outputRead := multiply.exact convertedRead scaleRead finite
  change Word.meaning output = .finite ((Word.uniformCount event.word : Rat) / 2 ^ 53)
  simpa only [F64Binary.exact, form] using outputRead

def F64Binary.toFloatBinaryOp : F64Binary → FloatBinaryOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

theorem Round64Finite.toRoundFinite {exact : Real} {bits : UInt64}
    (law : Round64Finite exact bits) :
    ∃ rounded : Rat,
      Word.meaning bits = .finite rounded ∧ RoundFinite Format.FloatSpec.binary64 exact rounded := by
  obtain ⟨guard, rounded, decoded, nearest, _⟩ := law
  exact ⟨rounded, decoded, guard, nearest⟩

@[trust_claim] theorem Round64Finite.toOpModel {exact : Real} {bits : UInt64}
    (law : Round64Finite exact bits) :
    ∃ rounded : Rat,
      Word.meaning bits = .finite rounded ∧
        OpErrorModel.halfUlp.Holds Format.FloatSpec.binary64 exact rounded := by
  obtain ⟨rounded, decoded, rf⟩ := law.toRoundFinite
  exact ⟨rounded, decoded, OpErrorModel.Holds.of_roundFinite rf⟩

@[trust_claim] theorem StrictF64Law.toOpBinaryRoundLaw {operation : F64Binary}
    {left right output : UInt64} (law : StrictF64Law operation left right output)
    {leftValue rightValue : Rat} (leftDecoded : Word.meaning left = .finite leftValue)
    (rightDecoded : Word.meaning right = .finite rightValue) :
    ∃ rounded : Rat,
      Word.meaning output = .finite rounded ∧
        OpBinaryRoundLaw OpULPSpec.coremath64 operation.toFloatBinaryOp
          (selection.ofRat (operation.exact leftValue rightValue)) rounded := by
  obtain ⟨a, b, leftRead, rightRead, rounding, _⟩ := law
  have leftSame := Polar.Value.finite.inj (leftRead.symm.trans leftDecoded)
  have rightSame := Polar.Value.finite.inj (rightRead.symm.trans rightDecoded)
  subst a
  subst b
  exact rounding.toOpModel

end RePPL.Execution.Error.FloatInstructionLaws
