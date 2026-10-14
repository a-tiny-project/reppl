import RePPL.Ag.Normalization
import RePPL.Ch.Finite.Integral
import Trust.Claim

/-! Exact laws for Boolean weights and the common-denominator printing path.

Over a term table every law is stated at the reals the terms name. A Boolean
table integrates through its two Boolean weights, so a table divided by its
positive total and the Bernoulli table at its threshold integrate every weight
to the same real.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch
open Problib.Probability
open Problib.Real.Construction

/-! ### Term tables -/

private theorem zero_denote : Finite.NNTerm.zero.val.denote = Dedekind.zero := by
  show (Finite.Term.rat 0).denote = _
  rw [Finite.Term.denote_rat, Dedekind.ofRat_zero]

private theorem add_denote (left right : Finite.NNTerm) :
    (Finite.NNTerm.add left right).val.denote = Dedekind.add left.val.denote right.val.denote :=
  Finite.Term.denote_sum left.val right.val

private theorem mul_denote (left right : Finite.NNTerm) :
    (Finite.NNTerm.mul left right).val.denote = Dedekind.mul left.val.denote right.val.denote :=
  Finite.Term.denote_product left.val right.val

private theorem div_denote (left right : Finite.NNTerm) :
    (Finite.NNTerm.div left right).val.denote = Dedekind.div left.val.denote right.val.denote :=
  Finite.Term.denote_quotient left.val right.val

private theorem boolWeights_false (mass : Finite.NNTerm) (rest : List (Bool × Finite.NNTerm)) :
    boolWeights ⟨(false, mass) :: rest⟩ =
      (Finite.NNTerm.add mass (boolWeights ⟨rest⟩).1, (boolWeights ⟨rest⟩).2) :=
  rfl

private theorem boolWeights_true (mass : Finite.NNTerm) (rest : List (Bool × Finite.NNTerm)) :
    boolWeights ⟨(true, mass) :: rest⟩ =
      ((boolWeights ⟨rest⟩).1, Finite.NNTerm.add mass (boolWeights ⟨rest⟩).2) :=
  rfl

/-- The total of a Boolean table is the sum of its two Boolean weights. -/
@[trust_claim] theorem boolWeights_total (table : Finite.Table Bool) :
    table.total.val.denote =
      Dedekind.add (boolWeights table).1.val.denote (boolWeights table).2.val.denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil =>
      show Finite.NNTerm.zero.val.denote =
        Dedekind.add Finite.NNTerm.zero.val.denote Finite.NNTerm.zero.val.denote
      rw [zero_denote]
      real_grind
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      change (Finite.NNTerm.add mass (Finite.Table.mk rest).total).val.denote = _
      rw [add_denote, induction]
      cases value
      · simp only [boolWeights_false, add_denote]
        real_grind
      · simp only [boolWeights_true, add_denote]
        real_grind

/-- A Boolean integral reads only the two Boolean weights. -/
@[trust_claim] theorem boolWeights_integral (weight : Bool → Finite.NNTerm) (table : Finite.Table Bool) :
    (table.integral weight).val.denote =
      Dedekind.add (Dedekind.mul (boolWeights table).1.val.denote (weight false).val.denote)
        (Dedekind.mul (boolWeights table).2.val.denote (weight true).val.denote) := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil =>
      show Finite.NNTerm.zero.val.denote =
        Dedekind.add (Dedekind.mul Finite.NNTerm.zero.val.denote (weight false).val.denote)
          (Dedekind.mul Finite.NNTerm.zero.val.denote (weight true).val.denote)
      rw [zero_denote]
      real_grind
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      change (Finite.NNTerm.add (Finite.NNTerm.mul mass (weight value))
        ((Finite.Table.mk rest).integral weight)).val.denote = _
      rw [add_denote, mul_denote, induction]
      cases value
      · simp only [boolWeights_false, add_denote]
        real_grind
      · simp only [boolWeights_true, add_denote]
        real_grind

/-- Dividing a table divides each integral. -/
@[trust_claim] theorem integral_divide {α : Type} (table : Finite.Table α) (divisor : Finite.NNTerm)
    (weight : α → Finite.NNTerm) :
    ((table.divide divisor).integral weight).val.denote =
      Dedekind.div (table.integral weight).val.denote divisor.val.denote := by
  obtain ⟨rows⟩ := table
  induction rows with
  | nil =>
      show Finite.NNTerm.zero.val.denote = Dedekind.div Finite.NNTerm.zero.val.denote _
      rw [zero_denote, Dedekind.zero_div]
  | cons row rest induction =>
      obtain ⟨value, mass⟩ := row
      change (Finite.NNTerm.add (Finite.NNTerm.mul (Finite.NNTerm.div mass divisor) (weight value))
          ((Finite.Table.mk rest).divide divisor |>.integral weight)).val.denote =
        Dedekind.div (Finite.NNTerm.add (Finite.NNTerm.mul mass (weight value))
          ((Finite.Table.mk rest).integral weight)).val.denote divisor.val.denote
      simp only [add_denote, mul_denote, div_denote, induction]
      real_grind

/-- A positive Boolean table divided by its total integrates every weight as
the Bernoulli table at its threshold does. The two tables differ as lists: the
normalized table keeps every row, and the Bernoulli table has two. -/
@[trust_claim] theorem normalized_bernoulli (table : Finite.Table Bool) (positive : PositiveMass table)
    (weight : Bool → Finite.NNTerm) :
    ((normalized table).integral weight).val.denote =
      ((bernoulli (tableThreshold table)).integral weight).val.denote := by
  have totalPositive : Dedekind.lt Dedekind.zero table.total.val.denote :=
    (Finite.NNTerm.positive?_sound positive).mp rfl
  rw [boolWeights_total] at totalPositive
  have total := boolWeights_total table
  rw [normalized, integral_divide, boolWeights_integral, total]
  change _ = (Finite.Term.sum
      (Finite.Term.product (Finite.Term.difference (.rat 1) (tableThreshold table).val)
        (weight false).val)
      (Finite.Term.sum (Finite.Term.product (tableThreshold table).val (weight true).val)
        (.rat 0))).denote
  simp only [Finite.Term.denote_sum, Finite.Term.denote_product, Finite.Term.denote_difference,
    Finite.Term.denote_rat, Dedekind.ofRat_one, Dedekind.ofRat_zero, tableThreshold,
    Finite.Term.denote_quotient]
  real_grind

/-- The printed common weights carry the exact Boolean mass. -/
@[trust_claim] theorem commonPair_mass (onFalse onTrue : NNRat) :
    (commonPair onFalse onTrue).mass = onFalse + onTrue := by
  apply NNRat.ext
  have numerator : ∀ value : NNRat, (((value : Rat).num.toNat : Nat) : Int) = (value : Rat).num :=
    fun value => Int.toNat_of_nonneg (Rat.num_nonneg.mpr value.nonnegative)
  have denominator : ∀ value : NNRat, (((value : Rat).den : Nat) : Int) ≠ 0 :=
    fun value => Int.ofNat_ne_zero.mpr (value : Rat).den_nz
  change Rat.divInt ((commonPair onFalse onTrue).onFalse + (commonPair onFalse onTrue).onTrue : Nat)
      (commonPair onFalse onTrue).denominator = (onFalse : Rat) + (onTrue : Rat)
  conv => rhs; rw [← Rat.num_divInt_den (onFalse : Rat), ← Rat.num_divInt_den (onTrue : Rat)]
  rw [Rat.divInt_add_divInt _ _ (denominator onFalse) (denominator onTrue)]
  simp only [commonPair, Int.natCast_add, Int.natCast_mul, numerator]
  rw [Int.mul_comm ((onTrue : Rat).den : Int) (onFalse : Rat).num,
    Int.mul_comm ((onFalse : Rat).den : Int) (onTrue : Rat).num]

/-- Printed common weights carry the table's exact total. -/
@[trust_claim] theorem commonWeights_mass {table : Finite.Table Bool} {weights : CommonWeights}
    (printed : commonWeights table = some weights) :
    table.total.val.denote = (Finite.Term.rat weights.mass.val).denote := by
  simp only [commonWeights, Option.bind_eq_bind, Option.pure_def] at printed
  cases onFalse : (boolWeights table).1.rational? with
  | none => rw [onFalse] at printed; cases printed
  | some falseWeight =>
      cases onTrue : (boolWeights table).2.rational? with
      | none => rw [onFalse, onTrue] at printed; cases printed
      | some trueWeight =>
          rw [onFalse, onTrue] at printed
          cases printed
          rw [boolWeights_total, Finite.NNTerm.rational?_spec onFalse,
            Finite.NNTerm.rational?_spec onTrue, commonPair_mass]
          exact (Finite.Term.denote_sum (.rat falseWeight.val) (.rat trueWeight.val)).symm

/-! ### Rational tables -/

namespace Table

/-- One row adds its weight to the total of the two Boolean weights. -/
@[trust_claim] theorem bool_step_mass (value : Bool) (weight onFalse onTrue : NNRat) :
    (if value then (onFalse, weight + onTrue) else (weight + onFalse, onTrue)).1 +
        (if value then (onFalse, weight + onTrue) else (weight + onFalse, onTrue)).2 =
      weight + (onFalse + onTrue) := by
  cases value
  · exact NNRat.add_assoc weight onFalse onTrue
  · exact NNRat.add_left_comm onFalse weight onTrue

/-- The two Boolean weights sum to the table mass. -/
@[trust_claim] theorem boolWeights_mass (table : Table Bool) :
    (boolWeights table).1 + (boolWeights table).2 = table.mass := by
  induction table with
  | nil => exact NNRat.add_zero 0
  | cons value weight rest induction =>
      change (boolWeights (.cons value weight rest)).1 + (boolWeights (.cons value weight rest)).2 =
        weight * 1 + rest.mass
      rw [NNRat.mul_one, ← induction]
      exact bool_step_mass value weight (boolWeights rest).1 (boolWeights rest).2

@[trust_claim] theorem boolMass_correct (table : Table Bool) : boolMass table = table.mass :=
  boolWeights_mass table

/-- A Boolean integral reads only the two Boolean weights. -/
@[trust_claim] theorem boolWeights_integral (function : Bool → NNRat) (table : Table Bool) :
    table.integral function =
      (boolWeights table).1 * function false + (boolWeights table).2 * function true := by
  induction table with
  | nil => simp [Table.integral, boolWeights]
  | cons value weight rest induction =>
      change weight * function value + rest.integral function = _
      rw [induction]
      cases value
      · simp only [boolWeights, Bool.false_eq_true, ite_false]
        rw [NNRat.add_mul, NNRat.add_assoc]
      · simp only [boolWeights, ite_true]
        rw [NNRat.add_mul, NNRat.add_left_comm]

@[trust_claim] theorem PositiveMass.total_ne_zero {rows : Table Bool} (positive : PositiveMass rows) :
    rows.toMeasure.total ≠ 0 := by
  rw [← Table.mass_toMeasure, ← boolMass_correct]
  exact positive.ne_zero

/-- Normalizing a table with positive mass gives the two-row Bernoulli table at
its threshold, up to `≈ₘ`. The normalized table keeps every row. -/
@[trust_claim] theorem normalize_bernoulli (rows : Table Bool) (positive : PositiveMass rows) :
    (FinitePMF.normalize rows.toMeasure positive.total_ne_zero).measure ≈ₘ
      (bernoulli (boolThreshold rows)).toMeasure := by
  intro integrand
  have weightsTotal : rows.toMeasure.total = (boolWeights rows).1 + (boolWeights rows).2 := by
    rw [← Table.mass_toMeasure, ← boolMass_correct]
    rfl
  have nonzero : (boolWeights rows).1 + (boolWeights rows).2 ≠ 0 :=
    weightsTotal ▸ positive.total_ne_zero
  have cancel : (((boolWeights rows).1 : Rat) + ((boolWeights rows).2 : Rat)) *
      (((boolWeights rows).1 : Rat) + ((boolWeights rows).2 : Rat))⁻¹ = 1 :=
    Rat.mul_inv_cancel _ (NNRat.val_ne_zero_of_ne_zero nonzero)
  simp only [FinitePMF.normalize]
  rw [FiniteMeasure.integral_scale, ← Table.integral_toMeasure, boolWeights_integral,
    ← Table.integral_toMeasure]
  simp only [bernoulli, Table.integral, boolThreshold, fraction, dite_eq_right nonzero]
  apply NNRat.ext
  have complement : ∀ literal : IntervalLiteral,
      ((Finite.IntervalLiteral.complement literal : NNRat) : Rat) = 1 - (literal.value : Rat) :=
    fun _ => rfl
  simp only [NNRat.val_add, NNRat.val_mul, NNRat.val_inverse, complement, weightsTotal,
    NNRat.val_zero]
  grind

end Table

end RePPL.Ag
