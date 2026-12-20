module

public import RePPL.Inference.Marginal.Frame.HeadCell

@[expose] public section

set_option autoImplicit false

/-!
# A head cell that nothing reads

`same_of_unread` puts a cell at the head of a frame whose reads do not read
it: a cell's law is a probability, so drawing it and reading nothing of it
changes no entry. A program's first draw into a family that only grows starts
from such a cell: the network of no nodes.
-/

namespace RePPL.Inference.Marginal.Frame.Unread

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.HeadCell (entry_head)

variable {Γ Δ L : Ctx} {T : Ty}

/-- UNREAD. A frame is the same with one more cell at its head that its reads
do not read. -/
theorem same_of_unread (cell : Cell Δ L T) {rest : Cells Δ L} {reads : Reads Δ L Γ}
    (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ) :
    Frame.Same (⟨L, rest, reads⟩ : Frame Δ Γ) ⟨T :: L, .cons cell rest, reads.grow T⟩ := by
  intro safe
  have grown : (reads.grow T).Defined := Reads.safe_rename _ _ reads safe.reads
  have safe' : Frame.Defined (⟨T :: L, .cons cell rest, reads.grow T⟩ : Frame Δ Γ) :=
    ⟨⟨placeSafe, statisticSafe, safe.cells⟩, grown⟩
  refine ⟨safe', fun residual => ?_⟩
  rw [entry_head safe' residual, Drawn.entry_apply]
  refine SFinite.bind_congr rfl fun latent => ?_
  rw [SFinite.bindContext_apply]
  have mass : SFinite.mass (space T) (cell.kernel placeSafe statisticSafe (residual, latent)) =
      Real.ENNReal.one := law_mass _ _ _
  refine Eq.symm ((SFinite.bind_congr rfl fun value => ?_ :
    _ = SFinite.bind (cell.kernel placeSafe statisticSafe (residual, latent))
      (Hom.constant _ _ (SFinite.pure _ (reads.env safe.reads (latent, residual))))).trans ?_)
  · exact congrArg (SFinite.pure _)
      (Reads.env_rename (Δ' := Δ) (L' := T :: L) (L := L) (Renaming.weaken T) id (value, latent) residual latent residual
        (fun _ => rfl) (fun _ => rfl) reads safe.reads grown)
  · rw [SFinite.bind_const, mass, SFinite.scale_one]
    rfl

end RePPL.Inference.Marginal.Frame.Unread
