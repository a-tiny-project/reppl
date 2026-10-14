import RePPL.Ch.Finite.Converge
import Trust.Claim

/-! # Drawing below a term

A sampler's cut is a term, an exact real. A Uniform draw `u` is compared with
it without ever being written down: the draw is read through its dyadic
prefixes, `⌊2^k u⌋` at each precision `k`, and the cut through its enclosure
at the same precision. The comparison answers as soon as the two intervals
separate, so it reads only as many bits of the draw as the cut needs.

An answer is the comparison of the reals: `drawBelow_sound`. A draw that
equals its cut never separates, and the fuel bounds the bits read. At a
`Regular` cut every other draw separates within some fuel,
`drawBelow_answers`, since the cut's enclosures shrink to it.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite.Term

open Problib.Real Problib.Measure.Real Problib.Real.Construction
open Problib.Analysis.Enclosure

/-- `prefixes` reads `u` at every precision: `u` lies in the dyadic interval
`[prefixes k / 2^k, (prefixes k + 1) / 2^k)`, so `prefixes k = ⌊2^k u⌋`. -/
def Reads (u : Carrier) (prefixes : Nat → Int) : Prop :=
  ∀ bits, Dedekind.le (Dedekind.selection.ofRat ((prefixes bits : Rat) / 2 ^ bits)) u ∧
    Dedekind.lt u (Dedekind.selection.ofRat (((prefixes bits + 1 : Int) : Rat) / 2 ^ bits))

/-- Compare the draw with a cut at one precision: below when the draw's
dyadic interval ends at or before the cut's enclosure begins, not below when
the enclosure ends at or before the interval begins. -/
def drawStep (cut : Term) (prefixes : Nat → Int) (bits : Nat) : Option Bool :=
  match encloseAt bits cut with
  | none => none
  | some enclosure =>
      if ((prefixes bits + 1 : Int) : Rat) / 2 ^ bits ≤ enclosure.lo then some true
      else if enclosure.hi ≤ (prefixes bits : Rat) / 2 ^ bits then some false
      else none

/-- Compare at precision `bits`, then at each finer one, for `fuel` steps. -/
def drawFrom (cut : Term) (prefixes : Nat → Int) (bits : Nat) : Nat → Option Bool
  | 0 => none
  | fuel + 1 =>
      match drawStep cut prefixes bits with
      | some below => some below
      | none => drawFrom cut prefixes (bits + 1) fuel

/-- Whether the draw read by `prefixes` lies below the cut, decided within
`fuel` precisions. -/
def drawBelow (cut : Term) (prefixes : Nat → Int) (fuel : Nat) : Option Bool :=
  drawFrom cut prefixes 0 fuel

@[trust_claim] theorem drawStep_sound {cut : Term} {prefixes : Nat → Int} {u : Carrier}
    (reads : Reads u prefixes) {bits : Nat} {below : Bool}
    (decided : drawStep cut prefixes bits = some below) :
    (below = true ↔ Dedekind.lt u cut.denote) := by
  unfold drawStep at decided
  split at decided
  · cases decided
  · rename_i enclosure found
    have member := encloseAt_sound bits cut found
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
        exact (Dedekind.not_le_of_lt strict (Dedekind.le_trans member.2
          (Dedekind.le_trans ((Dedekind.ofRat_le_iff _ _).mpr after) interval.1))).elim
      · cases decided

theorem drawFrom_sound {cut : Term} {prefixes : Nat → Int} {u : Carrier}
    (reads : Reads u prefixes) : (bits fuel : Nat) → {below : Bool} →
    drawFrom cut prefixes bits fuel = some below → (below = true ↔ Dedekind.lt u cut.denote)
  | _, 0, _, decided => by cases decided
  | bits, fuel + 1, below, decided => by
      unfold drawFrom at decided
      split at decided
      · rename_i answer found
        cases decided
        exact drawStep_sound reads found
      · exact drawFrom_sound reads (bits + 1) fuel decided

/-- A decided draw is the comparison of the draw with the cut's real. -/
@[trust_claim] theorem drawBelow_sound {cut : Term} {prefixes : Nat → Int} {u : Carrier}
    (reads : Reads u prefixes) {fuel : Nat} {below : Bool}
    (decided : drawBelow cut prefixes fuel = some below) :
    (below = true ↔ Dedekind.lt u cut.denote) :=
  drawFrom_sound reads 0 fuel decided

/-! ### Termination -/

/-- More fuel keeps an answer. -/
theorem drawFrom_more {cut : Term} {prefixes : Nat → Int} :
    (bits fuel extra : Nat) → {below : Bool} → drawFrom cut prefixes bits fuel = some below →
    drawFrom cut prefixes bits (fuel + extra) = some below
  | _, 0, _, _, decided => by cases decided
  | bits, fuel + 1, extra, below, decided => by
      rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega]
      cases found : drawStep cut prefixes bits with
      | some answer =>
          simp only [drawFrom, found] at decided ⊢
          exact decided
      | none =>
          simp only [drawFrom, found] at decided ⊢
          exact drawFrom_more (bits + 1) fuel extra decided

@[trust_claim] theorem drawBelow_more {cut : Term} {prefixes : Nat → Int} {fuel more : Nat} {below : Bool}
    (decided : drawBelow cut prefixes fuel = some below) (enough : fuel ≤ more) :
    drawBelow cut prefixes more = some below := by
  have := drawFrom_more 0 fuel (more - fuel) decided
  rwa [Nat.add_sub_cancel' enough] at this

/-- A step that answers within the fuel's range makes the draw answer. -/
@[trust_claim] theorem drawFrom_reaches {cut : Term} {prefixes : Nat → Int} {answer : Bool} :
    (start fuel bits : Nat) → drawStep cut prefixes bits = some answer → start ≤ bits →
    bits < start + fuel → ∃ below, drawFrom cut prefixes start fuel = some below
  | _, 0, _, _, low, high => absurd high (by omega)
  | start, fuel + 1, bits, decided, low, high => by
      cases found : drawStep cut prefixes start with
      | some below => exact ⟨below, by simp only [drawFrom, found]⟩
      | none =>
          by_cases here : start = bits
          · subst here
            rw [found] at decided
            cases decided
          · obtain ⟨below, drawn⟩ :=
              drawFrom_reaches (start + 1) fuel bits decided (by omega) (by omega)
            exact ⟨below, by simp only [drawFrom, found]; exact drawn⟩

private theorem two_power (bits : Nat) : (2 : Rat) ^ bits = scale bits := by
  unfold scale
  exact_mod_cast rfl

/-- The step at precision `bits` answers once the cut's enclosure there is
narrower than half the gap between two rationals that separate the draw from
the cut, and the draw's dyadic interval is too. -/
private theorem drawStep_separates {cut : Term} {prefixes : Nat → Int} {u : Carrier}
    (reads : Reads u prefixes) {low high : Rat} {bits : Nat}
    {enclosure : Interval} (found : encloseAt bits cut = some enclosure)
    (narrow : enclosure.width < (high - low) / 2)
    (fine : 1 / scale bits < (high - low) / 2)
    (side : (Dedekind.lt u (Dedekind.selection.ofRat low) ∧
        Dedekind.lt (Dedekind.selection.ofRat high) cut.denote) ∨
      (Dedekind.lt cut.denote (Dedekind.selection.ofRat low) ∧
        Dedekind.lt (Dedekind.selection.ofRat high) u)) :
    ∃ answer, drawStep cut prefixes bits = some answer := by
  have inside := encloseAt_sound bits cut found
  have interval := reads bits
  have ordered := enclosure.ordered
  rw [two_power] at interval
  unfold drawStep
  rw [found]
  dsimp only
  rw [two_power]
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

/-- At a regular cut, a draw that is not the cut is compared within some fuel. -/
@[trust_claim] theorem drawBelow_answers {cut : Term} (regular : Regular cut) {prefixes : Nat → Int}
    {u : Carrier} (reads : Reads u prefixes) (apart : u ≠ cut.denote) :
    ∃ fuel below, drawBelow cut prefixes fuel = some below := by
  have separated : ∃ low high : Rat, low < high ∧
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
    (encloseAt_converges cut regular _ gap).and (grid_small 1 gap)
  obtain ⟨⟨enclosure, found, narrow⟩, fine⟩ := holds bits (Nat.le_refl _)
  obtain ⟨answer, decided⟩ := drawStep_separates reads found narrow fine side
  obtain ⟨below, drawn⟩ := drawFrom_reaches 0 (bits + 1) bits decided (Nat.zero_le _) (by omega)
  exact ⟨bits + 1, below, drawn⟩

end RePPL.Ch.Finite.Term
