module

public import RePPL.Inference.Marginal.Frame.Point

@[expose] public section

set_option autoImplicit false

/-!
# Reads restated

Two frames with the same cells are the same where their reads agree at every
latent and residual (`same_of_reads`). `Reads.Agree` builds that agreement one
read at a time: a read is kept, or replaced by a value with the same meaning.

`same_of_ret_reads` removes a head cell that returns a value of its statistic
and restates the reads at once. A chain whose conditional is a return leaves
reads of the old latent written through that value, and a later rule that
reads the frame by its syntax wants them written on the cell that remains.
-/

namespace RePPL.Inference.Marginal.Frame.Restate

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Δ L : Ctx} {T : Ty}

/-- Reads that agree: each value of the second means what the first's does. -/
inductive Agree : {Γ : Ctx} → Reads Δ L Γ → Reads Δ L Γ → Prop
  | refl {Γ : Ctx} (reads : Reads Δ L Γ) : Agree reads reads
  | cons {A : Ty} {Γ : Ctx} {value value' : Val (L ++ Δ) A} {rest rest' : Reads Δ L Γ}
      (defined : Safe value Measure.Set.univ → Safe value' Measure.Set.univ)
      (same : ∀ (safe : Safe value Measure.Set.univ) (safe' : Safe value' Measure.Set.univ)
        (latent : (environment L).Carrier) (residual : (environment Δ).Carrier),
        Safe.Meaning.meaning value safe (joinOf (Γ₀ := Δ) L (latent, residual)) =
          Safe.Meaning.meaning value' safe' (joinOf (Γ₀ := Δ) L (latent, residual))) :
      Agree rest rest' → Agree (.cons value rest) (.cons value' rest')

theorem Agree.defined : {Γ : Ctx} → {reads reads' : Reads Δ L Γ} → Agree reads reads' →
    reads.Defined → reads'.Defined
  | _, _, _, .refl _, safe => safe
  | _, _, _, .cons defined _ rest, safe => ⟨defined safe.1, rest.defined safe.2⟩

theorem Agree.env : {Γ : Ctx} → {reads reads' : Reads Δ L Γ} → Agree reads reads' →
    (safe : reads.Defined) → (safe' : reads'.Defined) →
    (point : (Space.product (environment L) (environment Δ)).Carrier) →
    reads.env safe point = reads'.env safe' point
  | _, _, _, .refl _, _, _, _ => rfl
  | _, _, _, .cons _ same rest, safe, safe', point =>
      Prod.ext (same safe.1 safe'.1 point.1 point.2) (rest.env safe.2 safe'.2 point)

/-- Replacing a frame's reads with reads that agree with them preserves the
frame. -/
theorem same_of_reads {cells : Cells Δ L} {reads reads' : Reads Δ L Γ} (agree : Agree reads reads') :
    Frame.Same (⟨L, cells, reads⟩ : Frame Δ Γ) ⟨L, cells, reads'⟩ := by
  intro safe
  have safe' : Frame.Defined (⟨L, cells, reads'⟩ : Frame Δ Γ) := ⟨safe.cells, agree.defined safe.reads⟩
  refine ⟨safe', fun residual => ?_⟩
  rw [Drawn.entry_apply, Drawn.entry_apply]
  exact SFinite.bind_congr rfl fun latent =>
    congrArg (SFinite.pure _) (agree.env safe.reads safe'.reads (latent, residual))

/-- The first projection of a pair means its first part. -/
theorem first_of_pair {context : Ctx} {A B : Ty} {first : Val context A} {second : Val context B}
    (safe : Safe (Phrase.projectFirst (Phrase.pair first second)) Measure.Set.univ)
    (safe' : Safe first Measure.Set.univ) (input : (environment context).Carrier) :
    Safe.Meaning.meaning (Phrase.projectFirst (Phrase.pair first second)) safe input =
      Safe.Meaning.meaning first safe' input :=
  (Safe.Rules.projectFirst_apply _ safe (Safe.projectFirst_child safe) input).trans
    (congrArg Prod.fst (Safe.Rules.pair_apply first second (Safe.projectFirst_child safe) safe'
      (Safe.pair_second (Safe.projectFirst_child safe)) input))

/-- The second projection of a pair means its second part. -/
theorem second_of_pair {context : Ctx} {A B : Ty} {first : Val context A} {second : Val context B}
    (safe : Safe (Phrase.projectSecond (Phrase.pair first second)) Measure.Set.univ)
    (safe' : Safe second Measure.Set.univ) (input : (environment context).Carrier) :
    Safe.Meaning.meaning (Phrase.projectSecond (Phrase.pair first second)) safe input =
      Safe.Meaning.meaning second safe' input :=
  (Safe.Rules.projectSecond_apply _ safe (Safe.projectSecond_child safe) input).trans
    (congrArg Prod.snd (Safe.Rules.pair_apply first second (Safe.projectSecond_child safe)
      (Safe.pair_first (Safe.projectSecond_child safe)) safe' input))

/-- The first projection of a value that means a pair means the pair's first
part. -/
theorem first_to {context : Ctx} {A B : Ty} {inner : Val context (.product A B)}
    {first : Val context A} {second : Val context B}
    (pairSafe : Safe (Phrase.pair first second) Measure.Set.univ)
    (means : ∀ (safe : Safe inner Measure.Set.univ) (input : (environment context).Carrier),
      Safe.Meaning.meaning inner safe input = Safe.Meaning.meaning (Phrase.pair first second) pairSafe input)
    (safe : Safe (Phrase.projectFirst inner) Measure.Set.univ)
    (safe' : Safe first Measure.Set.univ) (input : (environment context).Carrier) :
    Safe.Meaning.meaning (Phrase.projectFirst inner) safe input =
      Safe.Meaning.meaning first safe' input :=
  (Safe.Rules.projectFirst_apply _ safe (Safe.projectFirst_child safe) input).trans
    ((congrArg Prod.fst (means _ input)).trans
      (congrArg Prod.fst (Safe.Rules.pair_apply first second pairSafe safe'
        (Safe.pair_second pairSafe) input)))

/-- The second projection of a value that means a pair means the pair's second
part. -/
theorem second_to {context : Ctx} {A B : Ty} {inner : Val context (.product A B)}
    {first : Val context A} {second : Val context B}
    (pairSafe : Safe (Phrase.pair first second) Measure.Set.univ)
    (means : ∀ (safe : Safe inner Measure.Set.univ) (input : (environment context).Carrier),
      Safe.Meaning.meaning inner safe input = Safe.Meaning.meaning (Phrase.pair first second) pairSafe input)
    (safe : Safe (Phrase.projectSecond inner) Measure.Set.univ)
    (safe' : Safe second Measure.Set.univ) (input : (environment context).Carrier) :
    Safe.Meaning.meaning (Phrase.projectSecond inner) safe input =
      Safe.Meaning.meaning second safe' input :=
  (Safe.Rules.projectSecond_apply _ safe (Safe.projectSecond_child safe) input).trans
    ((congrArg Prod.snd (means _ input)).trans
      (congrArg Prod.snd (Safe.Rules.pair_apply first second pairSafe (Safe.pair_first pairSafe)
        safe' input)))

/-- A value under `settled` means the value at the point's meaning. -/
theorem meaning_settled {point : Val (L ++ Δ) T} (pointSafe : Safe point Measure.Set.univ) {A : Ty}
    (value : Val (T :: (L ++ Δ)) A) (safe : Safe value Measure.Set.univ)
    (settledSafe : Safe (value.subst (Point.settled point)) Measure.Set.univ)
    (input : (environment (L ++ Δ)).Carrier) :
    Safe.Meaning.meaning (value.subst (Point.settled point)) settledSafe input =
      Safe.Meaning.meaning value safe (Safe.Meaning.meaning point pointSafe input, input) :=
  Safe.Meaning.subst_at value safe (Point.settled point) (Point.settled_safe pointSafe) settledSafe _ _ fun
    | .head => rfl
    | .tail _ => Safe.Values.var_apply _ _ _

/-- If the head cell returns a function of its statistic, remove it and use
any reads that agree with the original reads at that value. -/
theorem same_of_ret_reads {cell : Cell Δ L T} {rest : Cells Δ L} {reads : Reads Δ (T :: L) Γ}
    (result : Val [cell.stat] T) (resultSafe : Safe result Measure.Set.univ)
    (returns : cell.family.draw = Phrase.ret result) {reads' : Reads Δ L Γ}
    (agree : Agree (Point.settle (Point.pointOf cell result) reads) reads') :
    Frame.Same (⟨T :: L, .cons cell rest, reads⟩ : Frame Δ Γ) ⟨L, rest, reads'⟩ :=
  (Point.same_of_ret result resultSafe returns).trans (same_of_reads agree)

end RePPL.Inference.Marginal.Frame.Restate
