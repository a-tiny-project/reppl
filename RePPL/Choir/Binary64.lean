module

public import RePPL.Choir.Lower.Fragment
meta import Trust.Claim

@[expose] public section

/-! The binary64 facts a realizer certificate rests on.

The native backend's subtraction is binary64 with round-to-nearest-even
(support-contract fact 2). Lean does not model the rounding. `Subtraction` states
the two consequences the certified casts use as hypotheses: a difference the
format holds is computed exactly, and two different numbers never subtract to
zero. Every native uniform lies on the grid `G = {k · 2⁻⁵³ : 0 ≤ k < 2⁵³}`
(support-contract fact 1), and each `CastRule` holds at every grid point under
those two hypotheses.
-/

set_option autoImplicit false

namespace RePPL.Choir.Binary64

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Choir.Dialect RePPL.Choir.Dialect.Limits RePPL.Choir.Dialect.Signature RePPL.Choir.Lower.Fragment RePPL.Choir.Lower RePPL.Choir.Lower.Fusion

/-- `value` is `m · 2⁻ᵉ` with `|m| ≤ 2⁵³` and `e ≤ 1074`, and so a binary64
number. -/
def Representable (value : Rat) : Prop :=
  ∃ (significand : Int) (exponent : Nat),
    significand.natAbs ≤ 2 ^ 53 ∧ exponent ≤ 1074 ∧ value = significand / 2 ^ exponent

/-- `value` is a native uniform: `k · 2⁻⁵³` with `0 ≤ k < 2⁵³`. -/
def Grid (value : Rat) : Prop := ∃ count : Nat, count < 2 ^ 53 ∧ value = count / 2 ^ 53

/-- The native subtraction, as the certified casts read it. -/
structure Subtraction where
  /-- The subtraction the conversion emits. -/
  sub : Rat → Rat → Rat
  /-- A difference the format holds is not rounded. -/
  sub_exact : ∀ minuend subtrahend, Representable minuend → Representable subtrahend →
    Representable (minuend - subtrahend) → sub minuend subtrahend = minuend - subtrahend
  /-- With gradual underflow, only equal numbers subtract to zero. -/
  sub_ne_zero : ∀ minuend subtrahend, Representable minuend → Representable subtrahend →
    minuend ≠ subtrahend → sub minuend subtrahend ≠ 0

theorem representable_of_dyadic53 {value : Rat} (dyadic : Dyadic53 value = true) :
    Representable value := by
  simp only [Dyadic53, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at dyadic
  obtain ⟨⟨power, small⟩, bounded⟩ := dyadic
  refine ⟨value.num, value.den.log2, bounded, small, ?_⟩
  have denominator : ((value.den : Nat) : Rat) = 2 ^ value.den.log2 := by
    generalize value.den.log2 = exponent at power
    rw [power]
    simp
  rw [← denominator, ← Rat.mkRat_eq_div, Rat.mkRat_self]

theorem grid_representable {value : Rat} (grid : Grid value) : Representable value := by
  obtain ⟨count, small, rfl⟩ := grid
  exact ⟨count, 53, by omega, by omega, by rw [Rat.intCast_natCast]⟩

/-- A value off the grid is no native uniform. -/
theorem grid_ne_of_offGrid {offset : Rat} (off : OnGrid offset = false) {value : Rat}
    (grid : Grid value) : value ≠ offset := by
  obtain ⟨count, small, rfl⟩ := grid
  intro same
  subst same
  have scaled : (count : Rat) / 2 ^ 53 * 2 ^ 53 = count := by grind
  have below : (count : Rat) < 2 ^ 53 := by exact_mod_cast small
  have nonnegative : (0 : Rat) ≤ count / 2 ^ 53 := by grind
  have belowOne : (count : Rat) / 2 ^ 53 < 1 := by grind
  simp [OnGrid, scaled, nonnegative, belowOne] at off

/-- `1 − u` is positive at every grid point `u`: it is `(2⁵³ − k) · 2⁻⁵³`, which
the format holds, so the subtraction is exact. -/
theorem one_sub_grid_pos (model : Subtraction) {value : Rat} (grid : Grid value) :
    0 < model.sub 1 value := by
  obtain ⟨count, small, rfl⟩ := grid
  have difference : (1 : Rat) - count / 2 ^ 53 = ((2 ^ 53 - count : Int) : Rat) / 2 ^ 53 := by
    push_cast
    grind
  rw [model.sub_exact 1 _ ⟨1, 0,
        by decide,
        by decide,
        by grind⟩ (grid_representable ⟨count, small, rfl⟩) ⟨_, 53, by omega, by omega, difference⟩]
  have below : (count : Rat) < 2 ^ 53 := by exact_mod_cast small
  grind

/-- `u − c` is nonzero at every grid point `u` when `c` is a binary64 number off
the grid. -/
theorem off_grid_nonzero (model : Subtraction) {offset value : Rat}
    (dyadic : Dyadic53 offset = true) (off : OnGrid offset = false) (grid : Grid value) :
    model.sub value offset ≠ 0 :=
  model.sub_ne_zero value offset (grid_representable grid) (representable_of_dyadic53 dyadic)
    (grid_ne_of_offGrid off grid)

/-- The side conditions `castRule?` checks before it names a rule. -/
def _root_.RePPL.Choir.Lower.Fragment.CastRule.Admitted : CastRule → Bool
  | .oneSubGrid => true
  | .offGrid offset => Dyadic53 offset && !OnGrid offset

/-- What a rule promises at a grid draw `value`: the cast's argument, computed
in binary64, lies in the cast's domain. -/
def _root_.RePPL.Choir.Lower.Fragment.CastRule.Holds (model : Subtraction) : CastRule → Rat → Prop
  | .oneSubGrid, value => 0 < model.sub 1 value
  | .offGrid offset, value => model.sub value offset ≠ 0

/-- Every offset `offGrid?` names has the off-grid rule's side conditions. -/
theorem offGrid?_admitted {context : Ctx} {judgment : Judgment} {draws : List Bool}
    (phrase : Phrase context judgment) {offset : Rat}
    (found : offGrid? draws phrase = some offset) : (CastRule.offGrid offset).Admitted = true := by
  cases phrase with
  | binary op drawn offset =>
      rw [offGrid?_binary] at found
      repeat' split at found
      all_goals (try cases found)
      all_goals simp_all [CastRule.Admitted]
  | _ => cases found

/-- Every rule `castRule?` names has its side conditions. -/
theorem castRule?_admitted {context : Ctx} {judgment : Judgment} {draws : List Bool}
    (phrase : Phrase context judgment) {rule : CastRule}
    (found : castRule? draws phrase = some rule) : rule.Admitted = true := by
  cases phrase with
  | unary op argument =>
      rw [castRule?_unary] at found
      split at found
      · split at found
        · cases found
          rfl
        · cases found
      · split at found
        · obtain ⟨offset, named, rfl⟩ := Option.map_eq_some_iff.mp found
          exact offGrid?_admitted _ named
        · cases found
  | _ => cases found

/-- Every admitted rule's cast succeeds at every grid draw. -/
@[trust_claim] theorem _root_.RePPL.Choir.Lower.Fragment.CastRule.sound (model : Subtraction) :
    (rule : CastRule) → rule.Admitted = true → ∀ {value : Rat}, Grid value → rule.Holds model value
  | .oneSubGrid, _, _, grid => one_sub_grid_pos model grid
  | .offGrid _, admitted, _, grid => by
      simp only [CastRule.Admitted, Bool.and_eq_true, Bool.not_eq_true'] at admitted
      exact off_grid_nonzero model admitted.1 admitted.2 grid

/-- What the realizer certificate checks of each `fail` on the `sfin` spine: it
is the failing arm of a case whose cast names an admitted rule, or it sits in a
bind the polar certificate recognizes. `draws` marks grid draws, as `Realized`
reads them. -/
def Guarded (draws : List Bool) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Prop
  | _, _, .bind source body =>
      PolarCertificate.check (.bind source body) = true ∨
        (Guarded draws source ∧ Guarded (DrawsGrid source :: draws) body)
  | _, _, .sumCases scrutinee onLeft onRight =>
      ((IsFail onLeft = true ∧
            ∃ rule, castRule? draws scrutinee = some rule ∧ rule.Admitted = true) ∨
          Guarded (false :: draws) onLeft) ∧ Guarded (false :: draws) onRight
  | _, _, .vmap _ body => Guarded (false :: draws) body
  | _, _, .fix _ body => Guarded (false :: false :: draws) body
  | _, _, .foldM initial step _ => Guarded draws initial ∧ Guarded (false :: false :: draws) step
  | _, _, .fail => False
  | _, _, _ => True

/-- A realized phrase is guarded: every `fail` its certificate passes is a cast's
failing arm under an admitted rule, or lies in a recognized polar spine. -/
theorem _root_.RePPL.Choir.Lower.Fragment.Realized.guarded {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ draws, Realized draws phrase = true → Guarded draws phrase := by
  induction phrase with
  | bind source body sourceIH bodyIH =>
      intro draws realized
      simp only [realized_step, Bool.or_eq_true, Bool.and_eq_true] at realized
      rcases realized with polar | ⟨first, rest⟩
      · exact Or.inl polar
      · exact Or.inr ⟨sourceIH _ first, bodyIH _ rest⟩
  | sumCases scrutinee onLeft onRight _ leftIH rightIH =>
      intro draws realized
      simp only [realized_step, Bool.or_eq_true, Bool.and_eq_true,
        Option.isSome_iff_exists] at realized
      obtain ⟨left, right⟩ := realized
      refine ⟨?_, rightIH _ right⟩
      rcases left with ⟨failed, rule, found⟩ | realizedLeft
      · exact Or.inl ⟨failed, rule, found, castRule?_admitted scrutinee found⟩
      · exact Or.inr (leftIH _ realizedLeft)
  | vmap values body _ bodyIH =>
      intro draws realized
      exact bodyIH _ (by simpa only [realized_step] using realized)
  | fix init body _ bodyIH =>
      intro draws realized
      exact bodyIH _ (by simpa only [realized_step] using realized)
  | foldM initial step rows initialIH stepIH _ =>
      intro draws realized
      simp only [realized_step, Bool.and_eq_true] at realized
      exact ⟨initialIH _ realized.1, stepIH _ realized.2⟩
  | fail => intro draws realized; simp [realized_step] at realized
  | _ => intro _ _; trivial

end RePPL.Choir.Binary64
