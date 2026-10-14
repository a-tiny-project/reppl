import RePPL.Ag.Table
import RePPL.Ag.Value
import Problib.Inference.Generative
import Problib.Real.Grind
import RePPL.Ch.Finite.Threshold
import RePPL.Ch.Substitution
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Exact normalization of finite Boolean tables.

A Boolean table is the term evaluator's: each row weighs its value by a
nonnegative term. `boolWeights` sums the weights at `false` and at `true`, and
`tableThreshold` is the weight at `true` over the two together, a term in the
unit interval. Where the weights are rational literals, the term arithmetic
folds them, so the threshold is the rational literal the weights give.

`finiteCompile` delivers `Code.flip` at a threshold that is a rational literal.
A threshold that is a real term has no `flip`, and the compiler refuses it with
one line that names `deriveSample`, which samples a term table by cutting one
Uniform draw at its running totals.

`commonWeights` presents two rational weights over one common denominator for
printing. The threshold and the mass do not pass through it.

The `Table` namespace keeps the same constructions over `Ag.Table`, whose
weights are nonnegative rationals, for the properly weighted row samplers that
still read rational rows. -/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch
open Problib.Probability
open Problib.Real.Construction

/-! ### Term tables -/

/-- The total weight at `false` and at `true`. -/
def boolWeights (table : Finite.Table Bool) : Finite.NNTerm × Finite.NNTerm :=
  table.weights.foldr
    (fun row sums =>
      if row.1 then (sums.1, Finite.NNTerm.add row.2 sums.2)
      else (Finite.NNTerm.add row.2 sums.1, sums.2))
    (Finite.NNTerm.zero, Finite.NNTerm.zero)

/-- A nonnegative weight over itself plus a nonnegative weight is at most one,
and it is zero where the sum is zero. -/
private theorem fraction_le_one {onFalse onTrue : Finite.Term}
    (falseNonnegative : Dedekind.le Dedekind.zero onFalse.denote)
    (trueNonnegative : Dedekind.le Dedekind.zero onTrue.denote) :
    Dedekind.le (Dedekind.div onTrue.denote (Dedekind.add onFalse.denote onTrue.denote))
      Dedekind.one := by
  by_cases zero : Dedekind.add onFalse.denote onTrue.denote = Dedekind.zero
  · rw [zero, Dedekind.div_zero]
    real_grind
  · have positive : Dedekind.lt Dedekind.zero (Dedekind.add onFalse.denote onTrue.denote) := by
      real_grind
    rw [← Dedekind.div_self zero]
    exact Dedekind.div_le_div_right positive (by real_grind)

/-- The probability of `true` among a table's two Boolean weights, zero at a
zero total. The answer constructor separately requires `PositiveMass`. -/
def tableThreshold (table : Finite.Table Bool) : Finite.UnitTerm :=
  ⟨Finite.Term.quotient (boolWeights table).2.val
      (Finite.Term.sum (boolWeights table).1.val (boolWeights table).2.val), by
    rw [Finite.Term.denote_quotient, Finite.Term.denote_sum]
    exact ⟨Dedekind.div_nonnegative (boolWeights table).2.property
        (Dedekind.add_nonnegative (boolWeights table).1.property (boolWeights table).2.property),
      fraction_le_one (boolWeights table).1.property (boolWeights table).2.property⟩⟩

/-- One less a unit-interval term. -/
def complement (threshold : Finite.UnitTerm) : Finite.NNTerm :=
  ⟨Finite.Term.difference (.rat 1) threshold.val, by
    rw [Finite.Term.denote_difference, Finite.Term.denote_rat, Dedekind.ofRat_one]
    have atMostOne := threshold.property.2
    real_grind⟩

/-- The two-row Boolean table of a Uniform threshold. -/
def bernoulli (threshold : Finite.UnitTerm) : Finite.Table Bool :=
  ⟨[(false, complement threshold), (true, threshold.toNNTerm)]⟩

/-- At a literal, the Bernoulli table is the table the evaluator gives `flip`. -/
@[trust_claim] theorem bernoulli_literal (threshold : IntervalLiteral) :
    bernoulli (Finite.base.intervalLiteral threshold) =
      Finite.Table.ofFinite (Finite.thresholdMeasure threshold) :=
  rfl

/-- A unit-interval term read as the interval literal it is, where it is a
rational literal. -/
def unitLiteral? : Finite.UnitTerm → Option IntervalLiteral
  | ⟨.rat value, bounds⟩ => some
      ⟨⟨value, (Dedekind.ofRat_le_iff 0 value).mp (Dedekind.ofRat_zero ▸ bounds.1)⟩,
        (Dedekind.ofRat_le_iff value 1).mp (Dedekind.ofRat_one ▸ bounds.2)⟩
  | _ => none

@[trust_claim] theorem unitLiteral?_spec {threshold : Finite.UnitTerm} {literal : IntervalLiteral}
    (found : unitLiteral? threshold = some literal) :
    threshold = Finite.base.intervalLiteral literal := by
  match threshold, found with
  | ⟨.rat _, _⟩, found => cases found; rfl

/-- Positive total mass, as the evaluator decides it: exactly the tables it
normalizes. A total of zero, or one whose sign is undecided, has none. -/
def PositiveMass {α : Type} (table : Finite.Table α) : Prop :=
  table.total.positive? = some true

instance {α : Type} (table : Finite.Table α) : Decidable (PositiveMass table) :=
  inferInstanceAs (Decidable (table.total.positive? = some true))

/-- A table divided by its total. -/
def normalized {α : Type} (table : Finite.Table α) : Finite.Table α :=
  table.divide table.total

@[trust_claim] theorem PositiveMass.normalize? {α : Type} {table : Finite.Table α}
    (positive : PositiveMass table) : table.normalize? = some (normalized table) := by
  unfold Finite.Table.normalize?
  rw [show table.total.positive? = some true from positive]
  rfl

/-- Compile a Boolean table to a Uniform threshold. A threshold that is a real
term rather than a rational literal refuses. -/
def finiteCompile (table : Finite.Table Bool) : Except String (⊢ Prob 𝔹) :=
  match unitLiteral? (tableThreshold table) with
  | some threshold => .ok (Ch.Code.flip threshold)
  | none => .error "the threshold is a real term, not a rational literal, so it compiles to no \
      flip; deriveSample samples a real threshold"

/-- The code a compiling table compiles to. -/
def compiledCode {table : Finite.Table Bool}
    (compiled : (finiteCompile table).toOption.isSome = true) : ⊢ Prob 𝔹 :=
  (finiteCompile table).toOption.get compiled

@[trust_claim] theorem finiteCompile_compiledCode {table : Finite.Table Bool}
    (compiled : (finiteCompile table).toOption.isSome = true) :
    finiteCompile table = .ok (compiledCode compiled) := by
  unfold compiledCode
  revert compiled
  generalize finiteCompile table = result
  cases result with
  | error => intro compiled; cases compiled
  | ok code => intro _; rfl

/-- Compiled code is a flip at the table's threshold, read as a literal. -/
@[trust_claim] theorem finiteCompile_flip {table : Finite.Table Bool} {code : ⊢ Prob 𝔹}
    (compiled : finiteCompile table = .ok code) :
    ∃ threshold, unitLiteral? (tableThreshold table) = some threshold ∧
      code = Ch.Code.flip threshold := by
  unfold finiteCompile at compiled
  split at compiled
  · rename_i threshold found
    cases compiled
    exact ⟨threshold, found, rfl⟩
  · cases compiled

@[trust_claim] theorem finiteCompile_runnable {table : Finite.Table Bool} {code : ⊢ Prob 𝔹}
    (compiled : finiteCompile table = .ok code) : Ch.Runnable code := by
  obtain ⟨threshold, _, rfl⟩ := finiteCompile_flip compiled
  exact Ch.Runnable.flip [] threshold

/-- A table whose threshold term is a rational literal compiles to `flip` at
that literal. A concrete table shows the premise by `decide +kernel`. -/
@[trust_claim] theorem finiteCompile_literal {table : Finite.Table Bool} {threshold : IntervalLiteral}
    (literal : (tableThreshold table).val = .rat threshold.value.val) :
    finiteCompile table = .ok (Ch.Code.flip threshold) := by
  unfold finiteCompile
  revert literal
  generalize tableThreshold table = unit
  obtain ⟨term, bounds⟩ := unit
  intro literal
  change term = _ at literal
  subst literal
  rfl

/-! ### Printing -/

/-- Two numerators over one common denominator. No reduction to lowest terms is
required. -/
structure CommonWeights where
  onFalse : Nat
  onTrue : Nat
  denominator : Nat
  deriving DecidableEq, Repr

/-- Cross-multiply two exact weights onto the product of their denominators. -/
def commonPair (onFalse onTrue : NNRat) : CommonWeights where
  onFalse := (onTrue : Rat).den * (onFalse : Rat).num.toNat
  onTrue := (onFalse : Rat).den * (onTrue : Rat).num.toNat
  denominator := (onFalse : Rat).den * (onTrue : Rat).den

/-- The two Boolean weights over one denominator, where both are rational
literals. -/
def commonWeights (table : Finite.Table Bool) : Option CommonWeights := do
  let onFalse ← (boolWeights table).1.rational?
  let onTrue ← (boolWeights table).2.rational?
  return commonPair onFalse onTrue

def CommonWeights.total (weights : CommonWeights) : Nat :=
  weights.onFalse + weights.onTrue

def CommonWeights.mass (weights : CommonWeights) : NNRat :=
  ⟨Rat.divInt weights.total weights.denominator,
    Rat.divInt_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)⟩

/-! ### Rational tables -/

namespace Table

/-- The total weight at `false` and at `true`. -/
def boolWeights : Table Bool → NNRat × NNRat
  | .nil => (0, 0)
  | .cons value weight rest =>
      if value then ((boolWeights rest).1, weight + (boolWeights rest).2)
      else (weight + (boolWeights rest).1, (boolWeights rest).2)

/-- The total Boolean mass of a table. -/
def boolMass (table : Table Bool) : NNRat :=
  (boolWeights table).1 + (boolWeights table).2

@[trust_claim] theorem fraction_bound (onFalse onTrue : NNRat) (total : onFalse + onTrue ≠ 0) :
    ((onTrue * NNRat.inverse (onFalse + onTrue) total : NNRat) : Rat) ≤ 1 := by
  have below : (onTrue : Rat) ≤ ((onFalse + onTrue : NNRat) : Rat) := by
    have step := (Rat.add_le_add_right (c := (onTrue : Rat))).mpr onFalse.nonnegative
    simpa [NNRat.val_add, Rat.zero_add] using step
  have scaled := Rat.mul_le_mul_of_nonneg_right below
    (NNRat.inverse (onFalse + onTrue) total).nonnegative
  rw [← NNRat.val_mul, ← NNRat.val_mul, NNRat.mul_inverse_self] at scaled
  exact scaled

/-- The probability of `true` among two weights, zero at zero total. -/
def fraction (onFalse onTrue : NNRat) : IntervalLiteral :=
  if total : onFalse + onTrue = 0 then
    ⟨0, by decide⟩
  else
    ⟨onTrue * NNRat.inverse (onFalse + onTrue) total, fraction_bound onFalse onTrue total⟩

def boolThreshold (table : Table Bool) : IntervalLiteral :=
  fraction (boolWeights table).1 (boolWeights table).2

def flipCode (table : Table Bool) : ⊢ Prob 𝔹 :=
  Ch.Code.flip (boolThreshold table)

@[trust_claim] theorem flipCode_runnable (table : Table Bool) : Ch.Runnable (flipCode table) :=
  Ch.Runnable.flip [] (boolThreshold table)

/-- Positive total mass. A zero table has no positive-mass evidence. -/
def PositiveMass (table : Table Bool) : Prop :=
  0 < ((boolMass table : NNRat) : Rat)

@[trust_claim] theorem PositiveMass.ne_zero {table : Table Bool} (positive : PositiveMass table) :
    boolMass table ≠ 0 := by
  intro zero
  rw [PositiveMass, zero] at positive
  exact Rat.lt_irrefl positive

/-- The two-row Boolean table of a Uniform threshold. -/
def bernoulli (threshold : IntervalLiteral) : Table Bool :=
  .cons false (Finite.IntervalLiteral.complement threshold) (.cons true threshold.value .nil)

end Table

end RePPL.Ag
