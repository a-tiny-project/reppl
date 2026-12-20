module

public import RePPL.Ch.Exact.Term
public import Probability.Measure.Real.Interval
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Draw

open RePPL.Ch.Exact.Term RePPL.Ch.Exact
open Probability.Real Probability.Real.Construction
open scoped Probability.Real.AC

structure Affine where
  slope : Term
  offset : Term
deriving DecidableEq, Repr

namespace Affine

def constant (value : Term) : Affine := ⟨.rat 0, value⟩

def draw : Affine := ⟨.rat 1, .rat 0⟩

noncomputable def denote (value : Affine) (sample : Probability.Measure.Real.Carrier) :
    Probability.Measure.Real.Carrier :=
  Dedekind.add (Dedekind.mul sample value.slope.denote) value.offset.denote

def add (left right : Affine) : Affine :=
  ⟨Term.sum left.slope right.slope, Term.sum left.offset right.offset⟩

def sub (left right : Affine) : Affine :=
  ⟨Term.difference left.slope right.slope, Term.difference left.offset right.offset⟩

def neg (value : Affine) : Affine := ⟨Term.negation value.slope, Term.negation value.offset⟩

def scale (value : Affine) (factor : Term) : Affine :=
  ⟨Term.product value.slope factor, Term.product value.offset factor⟩

def divide (value : Affine) (divisor : NonzeroTerm) : Affine :=
  ⟨Term.quotient value.slope divisor, Term.quotient value.offset divisor⟩

def constant? (value : Affine) : Option Term :=
  if Term.le? value.slope (.rat 0) = some true then
    if Term.le? (.rat 0) value.slope = some true then some value.offset else none
  else none

def mul? (left right : Affine) : Option Affine :=
  match left.constant? with
  | some factor => some (right.scale factor)
  | none => right.constant?.map left.scale

def div? (left right : Affine) : Option Affine := do
  let divisor ← right.constant?
  match NonzeroTerm.classify divisor with
  | .inl _ => none
  | .inr divisor => pure (left.divide divisor)

theorem denote_constant (value : Term) (sample : Probability.Measure.Real.Carrier) :
    (constant value).denote sample = value.denote := by
  simp only [denote, constant, Term.denote_rat, Dedekind.ofRat_zero, Dedekind.mul_zero,
    Dedekind.zero_add]

theorem denote_draw (sample : Probability.Measure.Real.Carrier) : draw.denote sample = sample := by
  simp only [denote, draw, Term.denote_rat, Dedekind.ofRat_zero, Dedekind.ofRat_one,
    Dedekind.mul_one, Dedekind.add_zero]

theorem denote_add (left right : Affine) (sample : Probability.Measure.Real.Carrier) :
    (left.add right).denote sample = Dedekind.add (left.denote sample) (right.denote sample) := by
  simp only [denote, add, Term.denote_sum, Dedekind.mul_add]
  ac_rfl

theorem denote_sub (left right : Affine) (sample : Probability.Measure.Real.Carrier) :
    (left.sub right).denote sample = Dedekind.sub (left.denote sample) (right.denote sample) := by
  simp only [denote, sub, Term.denote_difference, Dedekind.sub_eq_add_neg, Dedekind.mul_add,
    Dedekind.mul_neg, Dedekind.neg_add]
  ac_rfl

theorem denote_neg (value : Affine) (sample : Probability.Measure.Real.Carrier) :
    value.neg.denote sample = Dedekind.neg (value.denote sample) := by
  simp only [denote, neg, Term.denote_negation, Dedekind.mul_neg, Dedekind.neg_add]

theorem denote_scale (value : Affine) (factor : Term) (sample : Probability.Measure.Real.Carrier) :
    (value.scale factor).denote sample = Dedekind.mul (value.denote sample) factor.denote := by
  simp only [denote, scale, Term.denote_product, Dedekind.add_mul, Dedekind.mul_assoc]

theorem denote_divide (value : Affine) (divisor : NonzeroTerm)
    (sample : Probability.Measure.Real.Carrier) :
    (value.divide divisor).denote sample =
      Dedekind.div (value.denote sample) divisor.val.denote := by
  simp only [denote, divide, Term.denote_quotient, Dedekind.add_div, Dedekind.mul_div_assoc]

theorem constant?_sound {value : Affine} {constant : Term} (found : value.constant? = some constant)
    (sample : Probability.Measure.Real.Carrier) : value.denote sample = constant.denote := by
  unfold constant? at found
  split at found
  · rename_i below
    split at found
    · rename_i above
      cases found
      have low := (Term.le?_sound below).mp rfl
      have high := (Term.le?_sound above).mp rfl
      rw [Term.denote_rat, Dedekind.ofRat_zero] at low high
      have zero := Dedekind.le_antisymm low high
      simp only [denote, zero, Dedekind.mul_zero, Dedekind.zero_add]
    · cases found
  · cases found

theorem mul?_sound {left right product : Affine} (found : left.mul? right = some product)
    (sample : Probability.Measure.Real.Carrier) :
    product.denote sample = Dedekind.mul (left.denote sample) (right.denote sample) := by
  unfold mul? at found
  split at found
  · rename_i factor read
    cases found
    rw [denote_scale, constant?_sound read, Dedekind.mul_comm]
  · obtain ⟨factor, read, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [denote_scale, constant?_sound read]

theorem div?_sound {left right quotient : Affine} (found : left.div? right = some quotient)
    (sample : Probability.Measure.Real.Carrier) :
    quotient.denote sample = Dedekind.div (left.denote sample) (right.denote sample) := by
  unfold div? at found
  obtain ⟨divisor, read, divided⟩ := Option.bind_eq_some_iff.mp found
  split at divided
  · cases divided
  · rename_i refined classified
    cases divided
    rw [denote_divide, constant?_sound read, NonzeroTerm.classify_val classified]

end Affine

inductive Affine.Cut where
  | below (threshold : Term)
  | above (threshold : Term)
  | constant (value : Bool)
deriving DecidableEq, Repr

namespace Cut

noncomputable def _root_.RePPL.Choir.Semantics.Draw.Affine.Cut.holds :
    Affine.Cut → Probability.Measure.Real.Carrier → Bool
  | .below threshold, sample => open Classical in decide (Dedekind.lt sample threshold.denote)
  | .above threshold, sample => open Classical in decide (Dedekind.lt threshold.denote sample)
  | .constant value, _ => value

def _root_.RePPL.Choir.Semantics.Draw.Affine.Cut.scaled? (scale bound : Term) : Option Affine.Cut :=
  match above : Term.lt? (.rat 0) scale with
  | some true => some (.below (Term.quotient bound (NonzeroTerm.ofAbove above)))
  | some false =>
      match below : Term.lt? scale (.rat 0) with
      | some true => some (.above (Term.quotient bound (NonzeroTerm.ofBelow below)))
      | some false => (Term.lt? (.rat 0) bound).map .constant
      | none => none
  | none => none

private theorem _root_.RePPL.Choir.Semantics.Draw.Affine.Cut.mul_lt_mul_positive_right_iff
    {left right factor : Probability.Measure.Real.Carrier}
    (positive : Dedekind.lt Dedekind.zero factor) :
    Dedekind.lt (Dedekind.mul left factor) (Dedekind.mul right factor) ↔
      Dedekind.lt left right := by
  constructor
  · intro scaled
    refine ⟨?_, fun reverse => scaled.2 (Dedekind.mul_le_mul_nonnegative_right reverse positive.1)⟩
    rcases Dedekind.le_total left right with ordered | reverse
    · exact ordered
    · exact False.elim (scaled.2 (Dedekind.mul_le_mul_nonnegative_right reverse positive.1))
  · exact fun less => Dedekind.mul_lt_mul_positive_right less positive

private theorem _root_.RePPL.Choir.Semantics.Draw.Affine.Cut.mul_lt_mul_negative_right_iff
    {left right factor : Probability.Measure.Real.Carrier}
    (negative : Dedekind.lt factor Dedekind.zero) :
    Dedekind.lt (Dedekind.mul left factor) (Dedekind.mul right factor) ↔
      Dedekind.lt right left := by
  rw [← Dedekind.neg_lt_neg_iff, ← Dedekind.mul_neg, ← Dedekind.mul_neg]
  exact Affine.Cut.mul_lt_mul_positive_right_iff (Dedekind.neg_positive_of_negative negative)

private theorem _root_.RePPL.Choir.Semantics.Draw.Affine.Cut.lt_zero_sound {term : Term}
    {answer : Bool} (decided : Term.lt? (.rat 0) term = some answer) :
    answer = true ↔ Dedekind.lt Dedekind.zero term.denote := by
  have sound := Term.lt?_sound _ _ answer decided
  rwa [Term.denote_rat, Dedekind.ofRat_zero] at sound

private theorem _root_.RePPL.Choir.Semantics.Draw.Affine.Cut.lt_zero_sound' {term : Term}
    {answer : Bool} (decided : Term.lt? term (.rat 0) = some answer) :
    answer = true ↔ Dedekind.lt term.denote Dedekind.zero := by
  have sound := Term.lt?_sound _ _ answer decided
  rwa [Term.denote_rat, Dedekind.ofRat_zero] at sound

theorem _root_.RePPL.Choir.Semantics.Draw.Affine.Cut.scaled?_sound {scale bound : Term}
    {cut : Affine.Cut} (found : Affine.Cut.scaled? scale bound = some cut)
    (sample : Probability.Measure.Real.Carrier) :
    cut.holds sample = true ↔ Dedekind.lt (Dedekind.mul sample scale.denote) bound.denote := by
  classical
  unfold Affine.Cut.scaled? at found
  split at found
  · rename_i positiveFound
    cases found
    simp only [Affine.Cut.holds, decide_eq_true_eq, Term.denote_quotient]
    have positive := (Affine.Cut.lt_zero_sound positiveFound).mp rfl
    have nonzero : scale.denote ≠ Dedekind.zero := fun zero =>
      Dedekind.lt_irrefl _ (zero ▸ positive)
    change Dedekind.lt sample (Dedekind.div bound.denote scale.denote) ↔ _
    conv => rhs; rw [← Dedekind.div_mul_cancel bound.denote nonzero]
    exact (Affine.Cut.mul_lt_mul_positive_right_iff positive).symm
  · rename_i positiveFound
    have notPositive : ¬Dedekind.lt Dedekind.zero scale.denote := fun strict =>
      Bool.false_ne_true ((Affine.Cut.lt_zero_sound positiveFound).mpr strict)
    split at found
    · rename_i negativeFound
      cases found
      simp only [Affine.Cut.holds, decide_eq_true_eq, Term.denote_quotient]
      have negative := (Affine.Cut.lt_zero_sound' negativeFound).mp rfl
      have nonzero : scale.denote ≠ Dedekind.zero := fun zero =>
        Dedekind.lt_irrefl _ (zero ▸ negative)
      change Dedekind.lt (Dedekind.div bound.denote scale.denote) sample ↔ _
      conv => rhs; rw [← Dedekind.div_mul_cancel bound.denote nonzero]
      exact (Affine.Cut.mul_lt_mul_negative_right_iff negative).symm
    · rename_i negativeFound
      have notNegative : ¬Dedekind.lt scale.denote Dedekind.zero := fun strict =>
        Bool.false_ne_true ((Affine.Cut.lt_zero_sound' negativeFound).mpr strict)
      obtain ⟨answer, decided, rfl⟩ := Option.map_eq_some_iff.mp found
      have zero : scale.denote = Dedekind.zero :=
        Dedekind.le_antisymm (Probability.Measure.Real.not_lt_iff_le.mp notPositive)
          (Probability.Measure.Real.not_lt_iff_le.mp notNegative)
      simp only [Affine.Cut.holds, zero, Dedekind.mul_zero]
      exact Affine.Cut.lt_zero_sound decided
    · cases found
  · cases found

end Cut

namespace Affine

def compare? (left right : Affine) : Option Cut :=
  Cut.scaled? (Term.difference left.slope right.slope) (Term.difference right.offset left.offset)

theorem compare?_sound {left right : Affine} {cut : Cut} (found : left.compare? right = some cut)
    (sample : Probability.Measure.Real.Carrier) :
    cut.holds sample = true ↔ Dedekind.lt (left.denote sample) (right.denote sample) := by
  have comparison := Cut.scaled?_sound found sample
  rw [Term.denote_difference, Term.denote_difference, Dedekind.mul_sub,
    Probability.Measure.Real.lt_sub_iff_add_lt] at comparison
  have translated := Dedekind.add_lt_add_right_iff
    (left := Dedekind.add left.offset.denote
      (Dedekind.sub (Dedekind.mul sample left.slope.denote)
        (Dedekind.mul sample right.slope.denote)))
    (right := right.offset.denote) (shift := Dedekind.mul sample right.slope.denote)
  have cancel : Dedekind.add
        (Dedekind.add left.offset.denote
          (Dedekind.sub (Dedekind.mul sample left.slope.denote)
            (Dedekind.mul sample right.slope.denote)))
        (Dedekind.mul sample right.slope.denote) = left.denote sample := by
    rw [Dedekind.add_assoc, Dedekind.sub_add_cancel, denote, Dedekind.add_comm]
  rw [cancel, Dedekind.add_comm right.offset.denote] at translated
  exact comparison.trans translated.symm

end Affine

end RePPL.Choir.Semantics.Draw

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
