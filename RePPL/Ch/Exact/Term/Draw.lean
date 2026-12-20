module

public import RePPL.Ch.Exact.Term.Converge
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Finite.Term

open Probability.Real Probability.Measure.Real Probability.Real.Construction
open Probability.Analysis.Enclosure

def _root_.RePPL.Ch.Exact.Term.Reads (u : Carrier) (prefixes : Nat → Int) : Prop :=
  ∀ bits,
    Dedekind.le (Dedekind.selection.ofRat ((prefixes bits : Rat) / 2 ^ bits)) u ∧
      Dedekind.lt u (Dedekind.selection.ofRat (((prefixes bits + 1 : Int) : Rat) / 2 ^ bits))

def _root_.RePPL.Ch.Exact.Term.drawStep (cut : Exact.Term) (prefixes : Nat → Int) (bits : Nat) :
    Option Bool :=
  match Exact.Term.Expression.encloseAt bits cut.expression with
  | none => none
  | some enclosure =>
      if ((prefixes bits + 1 : Int) : Rat) / 2 ^ bits ≤ enclosure.lo then some true
      else if enclosure.hi ≤ (prefixes bits : Rat) / 2 ^ bits then some false
      else none

def _root_.RePPL.Ch.Exact.Term.drawFrom (cut : Exact.Term) (prefixes : Nat → Int) (bits : Nat) :
    Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
      match Exact.Term.drawStep cut prefixes bits with
      | some below => some below
      | none => drawFrom cut prefixes (bits + 1) fuel

def _root_.RePPL.Ch.Exact.Term.drawBelow (cut : Exact.Term) (prefixes : Nat → Int) (fuel : Nat) :
    Option Bool :=
  Exact.Term.drawFrom cut prefixes 0 fuel

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.drawStep_sound {cut : Exact.Term}
    {prefixes : Nat → Int} {u : Carrier} (reads : Exact.Term.Reads u prefixes) {bits : Nat}
    {below : Bool} (decided : Exact.Term.drawStep cut prefixes bits = some below) :
    (below = true ↔ Dedekind.lt u cut.denote) := by
  unfold Exact.Term.drawStep at decided
  split at decided
  · cases decided
  · rename_i enclosure found
    have member := Exact.Term.Expression.encloseAt_sound bits cut.expression found
    have interval := reads bits
    split at decided
    · rename_i before
      cases decided
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      exact Dedekind.lt_of_lt_of_le interval.2
        (Dedekind.le_trans ((Dedekind.ofRat_le_iff _ _).mpr before) member.1)
    · split at decided
      · rename_i _ after
        cases decided
        refine ⟨nofun, fun strict => ?_⟩
        exact (Dedekind.not_le_of_lt strict
          (Dedekind.le_trans member.2
            (Dedekind.le_trans ((Dedekind.ofRat_le_iff _ _).mpr after) interval.1))).elim
      · cases decided

theorem _root_.RePPL.Ch.Exact.Term.drawFrom_sound {cut : Exact.Term} {prefixes : Nat → Int}
    {u : Carrier} (reads : Exact.Term.Reads u prefixes) :
    (bits fuel : Nat) →
      {below : Bool} →
      Exact.Term.drawFrom cut prefixes bits fuel = some below →
      (below = true ↔ Dedekind.lt u cut.denote)
  | _, 0, _, decided => by cases decided
  | bits, fuel + 1, below, decided => by
      unfold Exact.Term.drawFrom at decided
      split at decided
      · rename_i answer found
        cases decided
        exact Exact.Term.drawStep_sound reads found
      · exact drawFrom_sound reads (bits + 1) fuel decided

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.drawBelow_sound {cut : Exact.Term}
    {prefixes : Nat → Int} {u : Carrier} (reads : Exact.Term.Reads u prefixes) {fuel : Nat}
    {below : Bool} (decided : Exact.Term.drawBelow cut prefixes fuel = some below) :
    (below = true ↔ Dedekind.lt u cut.denote) :=
  Exact.Term.drawFrom_sound reads 0 fuel decided

theorem _root_.RePPL.Ch.Exact.Term.drawFrom_more {cut : Exact.Term} {prefixes : Nat → Int} :
    (bits fuel extra : Nat) →
      {below : Bool} →
      Exact.Term.drawFrom cut prefixes bits fuel = some below →
      Exact.Term.drawFrom cut prefixes bits (fuel + extra) = some below
  | _, 0, _, _, decided => by cases decided
  | bits, fuel + 1, extra, below, decided => by
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      cases found : Exact.Term.drawStep cut prefixes bits with
      | some answer =>
          simp only [Exact.Term.drawFrom, found] at decided ⊢
          exact decided
      | none =>
          simp only [Exact.Term.drawFrom, found] at decided ⊢
          exact drawFrom_more (bits + 1) fuel extra decided

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.drawBelow_more {cut : Exact.Term}
    {prefixes : Nat → Int} {fuel more : Nat} {below : Bool}
    (decided : Exact.Term.drawBelow cut prefixes fuel = some below) (enough : fuel ≤ more) :
    Exact.Term.drawBelow cut prefixes more = some below := by
  have := Exact.Term.drawFrom_more 0 fuel (more - fuel) decided
  rwa [Nat.add_sub_cancel' enough] at this

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.drawFrom_reaches {cut : Exact.Term}
    {prefixes : Nat → Int} {answer : Bool} :
    (start fuel bits : Nat) →
      Exact.Term.drawStep cut prefixes bits = some answer →
      start ≤ bits →
      bits < start + fuel →
      ∃ below, Exact.Term.drawFrom cut prefixes start fuel = some below
  | _, 0, _, _, low, high => absurd high (by omega)
  | start, fuel + 1, bits, decided, low, high => by
      cases found : Exact.Term.drawStep cut prefixes start with
      | some below => exact ⟨below, by simp only [Exact.Term.drawFrom, found]⟩
      | none =>
          by_cases here : start = bits
          · subst here
            rw [found] at decided
            cases decided
          · obtain ⟨below, drawn⟩ :=
              drawFrom_reaches (start + 1) fuel bits decided (by omega) (by omega)
            exact ⟨below, by simp only [Exact.Term.drawFrom, found]; exact drawn⟩

private theorem _root_.RePPL.Ch.Exact.Term.two_power (bits : Nat) :
    (2 : Rat) ^ bits = scale bits := by
  unfold scale
  exact_mod_cast rfl

private theorem _root_.RePPL.Ch.Exact.Term.drawStep_separates {cut : Exact.Term}
    {prefixes : Nat → Int} {u : Carrier} (reads : Exact.Term.Reads u prefixes) {low high : Rat}
    {bits : Nat} {enclosure : Interval}
    (found : Exact.Term.Expression.encloseAt bits cut.expression = some enclosure)
    (narrow : enclosure.width < (high - low) / 2) (fine : 1 / scale bits < (high - low) / 2)
    (side : (Dedekind.lt u (Dedekind.selection.ofRat low) ∧
        Dedekind.lt (Dedekind.selection.ofRat high) cut.denote) ∨
      (Dedekind.lt cut.denote (Dedekind.selection.ofRat low) ∧
        Dedekind.lt (Dedekind.selection.ofRat high) u)) :
    ∃ answer, Exact.Term.drawStep cut prefixes bits = some answer := by
  have inside := Exact.Term.Expression.encloseAt_sound bits cut.expression found
  have interval := reads bits
  have ordered := enclosure.ordered
  rw [Exact.Term.two_power] at interval
  unfold Exact.Term.drawStep
  rw [found]
  dsimp only
  rw [Exact.Term.two_power]
  have cast : (((prefixes bits + 1 : Int) : Rat)) = (prefixes bits : Rat) + 1 := by push_cast; rfl
  rw [cast]
  have split : ((prefixes bits : Rat) + 1) / scale bits =
      (prefixes bits : Rat) / scale bits + 1 / scale bits := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.one_mul]
  rw [split]
  rcases side with ⟨drawBelowLow, highBelowCut⟩ | ⟨cutBelowLow, highBelowDraw⟩
  · have start : (prefixes bits : Rat) / scale bits < low :=
      (Dedekind.ofRat_lt_iff _ _).mp (Dedekind.lt_of_le_of_lt interval.1 drawBelowLow)
    have top : high < enclosure.hi :=
      (Dedekind.ofRat_lt_iff _ _).mp (Dedekind.lt_of_lt_of_le highBelowCut inside.2)
    unfold Interval.width at narrow
    exact ⟨true, by rw [ite_eq_left (by grind)]⟩
  · have bottom : enclosure.lo < low :=
      (Dedekind.ofRat_lt_iff _ _).mp (Dedekind.lt_of_le_of_lt inside.1 cutBelowLow)
    rw [cast, split] at interval
    have finish : high < (prefixes bits : Rat) / scale bits + 1 / scale bits :=
      (Dedekind.ofRat_lt_iff _ _).mp (Dedekind.lt_trans highBelowDraw interval.2)
    unfold Interval.width at narrow
    by_cases first : (prefixes bits : Rat) / scale bits + 1 / scale bits ≤ enclosure.lo
    · exact ⟨true, by rw [ite_eq_left first]⟩
    · exact ⟨false, by rw [ite_eq_right first, ite_eq_left (by grind)]⟩

@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.drawBelow_answers {cut : Exact.Term}
    (regular : cut.expression.Regular) {prefixes : Nat → Int} {u : Carrier}
    (reads : Exact.Term.Reads u prefixes) (apart : u ≠ cut.denote) :
    ∃ fuel below, Exact.Term.drawBelow cut prefixes fuel = some below := by
  have separated : ∃ low high : Rat,
      low < high ∧
        ((Dedekind.lt u (Dedekind.selection.ofRat low) ∧
            Dedekind.lt (Dedekind.selection.ofRat high) cut.denote) ∨
          (Dedekind.lt cut.denote (Dedekind.selection.ofRat low) ∧
            Dedekind.lt (Dedekind.selection.ofRat high) u)) := by
    rcases Dedekind.le_total u cut.denote with below | above
    · have strict : Dedekind.lt u cut.denote := Dedekind.lt_of_not_le fun reverse =>
        apart (Dedekind.le_antisymm below reverse)
      obtain ⟨low, drawLow, lowCut⟩ := Dedekind.exists_rational_between strict
      obtain ⟨high, lowHigh, highCut⟩ := Dedekind.exists_rational_between lowCut
      exact ⟨low, high, (Dedekind.ofRat_lt_iff _ _).mp lowHigh, .inl ⟨drawLow, highCut⟩⟩
    · have strict : Dedekind.lt cut.denote u := Dedekind.lt_of_not_le fun reverse =>
        apart (Dedekind.le_antisymm reverse above)
      obtain ⟨low, cutLow, lowDraw⟩ := Dedekind.exists_rational_between strict
      obtain ⟨high, lowHigh, highDraw⟩ := Dedekind.exists_rational_between lowDraw
      exact ⟨low, high, (Dedekind.ofRat_lt_iff _ _).mp lowHigh, .inr ⟨cutLow, highDraw⟩⟩
  obtain ⟨low, high, between, side⟩ := separated
  have gap : 0 < (high - low) / 2 := by
    rw [Rat.div_def]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (by decide))
  obtain ⟨bits, holds⟩ :=
    (Exact.Term.Expression.encloseAt_converges cut.expression regular _ gap).and
      (Exact.Term.Expression.grid_small 1 gap)
  obtain ⟨⟨enclosure, found, narrow⟩, fine⟩ := holds bits (Nat.le_refl _)
  obtain ⟨answer, decided⟩ := Exact.Term.drawStep_separates reads found narrow fine side
  obtain ⟨below, drawn⟩ := Exact.Term.drawFrom_reaches 0 (bits + 1) bits decided (Nat.zero_le _) (by omega)
  exact ⟨bits + 1, below, drawn⟩

end RePPL.Ch.Finite.Term

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
