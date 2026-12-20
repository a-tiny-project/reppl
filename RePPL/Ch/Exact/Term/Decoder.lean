module
meta import Trust.Claim

public import RePPL.Ch.Exact.Term.Draw
public import Probability.Measure.Uniform

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Term.Decoder

open Probability.Real Probability.Measure Probability.Measure.Real Probability.Real.Construction

noncomputable def pick {α : Type} (sample : Carrier) : List (α × Term) → α → α
  | [], last => last
  | step :: rest, last =>
      @ite _ (Dedekind.lt sample step.2.denote) (Classical.propDecidable _) step.1
        (pick sample rest last)

def draw {α : Type} (prefixes : Nat → Int) (fuel : Nat) : List (α × Term) → α → Option α
  | [], last => some last
  | step :: rest, last =>
      match Term.drawBelow step.2 prefixes fuel with
      | some true => some step.1
      | some false => draw prefixes fuel rest last
      | none => none

@[trust_claim] theorem draw_sound {α : Type} {prefixes : Nat → Int} {sample : Carrier}
    (reads : Term.Reads sample prefixes) (fuel : Nat) :
    (steps : List (α × Term)) →
      (last : α) →
      {output : α} →
      draw prefixes fuel steps last = some output →
      output = pick sample steps last
  | [], _, _, drawn => (Option.some.inj drawn).symm
  | step :: rest, last, output, drawn => by
      unfold draw at drawn
      split at drawn
      · rename_i below
        cases drawn
        exact (ite_eq_left ((Term.drawBelow_sound reads below).mp rfl)).symm
      · rename_i above
        rw [draw_sound reads fuel rest last drawn]
        exact (ite_eq_right fun strict =>
          Bool.false_ne_true ((Term.drawBelow_sound reads above).mpr strict)).symm
      · cases drawn

@[trust_claim] theorem draw_more {α : Type} {prefixes : Nat → Int} {fuel more : Nat}
    (enough : fuel ≤ more) :
    (steps : List (α × Term)) →
      (last : α) →
      {output : α} →
      draw prefixes fuel steps last = some output →
      draw prefixes more steps last = some output
  | [], _, _, drawn => drawn
  | step :: rest, last, output, drawn => by
      unfold draw at drawn ⊢
      cases decided : Term.drawBelow step.2 prefixes fuel with
      | none => rw [decided] at drawn; cases drawn
      | some below =>
          rw [Term.drawBelow_more decided enough]
          rw [decided] at drawn
          cases below with
          | true => exact drawn
          | false => exact draw_more enough rest last drawn

@[trust_claim] theorem draw_answers {α : Type} {prefixes : Nat → Int} {sample : Carrier}
    (reads : Term.Reads sample prefixes) :
    (steps : List (α × Term)) →
      (last : α) →
      (∀ step ∈ steps, step.2.expression.Regular) →
      (∀ step ∈ steps, sample ≠ step.2.denote) →
      ∃ fuel, draw prefixes fuel steps last = some (pick sample steps last)
  | [], last, _, _ => ⟨0, rfl⟩
  | step :: rest, last, regular, apart => by
      obtain ⟨first, below, decided⟩ := Term.drawBelow_answers (regular step (.head _)) reads
        (apart step (.head _))
      obtain ⟨second, drawn⟩ := draw_answers reads rest last
        (fun other member => regular other (.tail _ member))
        (fun other member => apart other (.tail _ member))
      have answers : draw prefixes (max first second) (step :: rest) last ≠ none := by
        unfold draw
        rw [Term.drawBelow_more decided (Nat.le_max_left _ _)]
        cases below with
        | true => exact Option.some_ne_none _
        | false =>
            rw [draw_more (Nat.le_max_right _ _) rest last drawn]
            exact Option.some_ne_none _
      obtain ⟨output, found⟩ := Option.ne_none_iff_exists'.mp answers
      exact ⟨max first second,
        found.trans (congrArg some (draw_sound reads _ (step :: rest) last found))⟩

theorem level_null (threshold : Carrier) :
    uniform01.NullSet (fun sample : UnitInterval => sample.val = threshold) := by
  by_cases inside : unitSet threshold
  · apply Measure.NullSet.mono
      (show uniform01.NullSet (Set.singleton ⟨_, inside⟩) from uniform01_singleton _)
    intro sample level
    exact Subtype.ext level
  · apply uniform01.null_empty.mono
    intro sample level
    exact inside (level ▸ sample.property)

@[trust_claim] theorem cuts_null :
    (cuts : List Term) → uniform01.NullSet fun sample : UnitInterval =>
      ∃ cut ∈ cuts, sample.val = cut.denote
  | [] => uniform01.null_empty.mono fun _ ⟨_, member, _⟩ => nomatch member
  | cut :: rest => by
      apply (Measure.NullSet.union (level_null cut.denote) (cuts_null rest)).mono
      intro sample ⟨other, member, level⟩
      rcases List.mem_cons.mp member with same | later
      · subst same
        exact .inl level
      · exact .inr ⟨other, later, level⟩

@[trust_claim] theorem draw_law {α β : Type} (steps : List (α × Term)) (last : α)
    (regular : ∀ step ∈ steps, step.2.expression.Regular) (space : Space β) (output : α → β)
    (target : Measure space)
    (law : ∀ region : Set β,
      space.Measurable region →
        uniform01 (fun sample => region (output (pick sample.val steps last))) = target region) :
    uniform01.NullSet
        (fun sample : UnitInterval => ∃ cut ∈ steps.map Prod.snd, sample.val = cut.denote) ∧
      (∀ (sample : UnitInterval) (prefixes : Nat → Int),
        Term.Reads sample.val prefixes →
          (∀ cut ∈ steps.map Prod.snd, sample.val ≠ cut.denote) →
          ∃ fuel, draw prefixes fuel steps last = some (pick sample.val steps last)) ∧
      (∀ (sample : UnitInterval) (prefixes : Nat → Int),
        Term.Reads sample.val prefixes →
          ∀ fuel value,
            draw prefixes fuel steps last = some value → value = pick sample.val steps last) ∧
      (∀ region : Set β,
        space.Measurable region →
          uniform01 (fun sample => region (output (pick sample.val steps last))) = target region) :=
  ⟨cuts_null _,
    fun _ _ reads apart =>
      draw_answers reads steps last regular fun step member =>
        apart step.2 (List.mem_map.mpr ⟨step, member, rfl⟩),
    fun _ _ reads _ _ drawn => draw_sound reads _ steps last drawn, law⟩

end RePPL.Ch.Exact.Term.Decoder
