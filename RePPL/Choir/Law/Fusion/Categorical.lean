module

public import RePPL.Choir.Lower.Fusion.Categorical
public import RePPL.Inference.Exact.Integration.Categorical.Sound
public import RePPL.Choir.Law.Fusion
meta import Trust.Claim

@[expose] public section

/-! # The categorical fusion is lawful

The native categorical operation reads the weights' slot through the categorical
kernel, and the code beneath the weights draws that kernel at them
(`beneath_law`), so every reading of the fusion is lawful (`fusion_lawful`).
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Fusion.Categorical

open Probability
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Safe.Meaning RePPL.Choir RePPL.Choir.Lower.Fusion RePPL.Choir.Lower

theorem fused_lawful {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    {body : Code (bound :: context) grade result}
    (tail : Distributions.Categorical.Code.Tail body) : Fused.Lawful body ⟨.categorical, []⟩ := by
  obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
  obtain rfl := eq_of_heq same
  haveI := nonzero
  refine ⟨Categorical.beneath_lowered,
    QuasiBorel.Hom.comp (Laws.widenLeft .prob .sfin _) (categoricalValue count), ?_, ?_⟩
  · intro slots next level
    simp only [Fused.op, Law.opLaw.eq_def]
    rw [dite_eq_left (NeZero.ne count)]
    first
      | rfl
      | (congr 1; funext table; exact QuasiBorel.Hom.ext fun _ => rfl)
  · intro safe point
    obtain ⟨weights, rest⟩ := point
    show Laws.embed .prob _ (meaning Distributions.Categorical.Code.beneath safe (weights, rest)) =
      Laws.embed .prob _ (categoricalValue count weights)
    rw [Inference.Exact.Integration.Categorical.Sound.beneath_law safe weights rest]

/-- Wherever the categorical fusion reads a body, its operation has the law of
the bind it lowers. -/
@[trust_claim] theorem fusion_lawful : Categorical.fusion.Lawful := by
  unfold Fusion.Lawful
  intro context bound grade result body fused found
  change Option.map _ (Distributions.Categorical.Code.tail? body) = some fused at found
  obtain ⟨tail, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact fused_lawful tail

/-- The categorical fusion alone is lawful. -/
theorem fusionsLawful : @Fusions.Lawful Categorical.fusions :=
  Fusions.Lawful.singleton fusion_lawful

end RePPL.Choir.Law.Fusion.Categorical
